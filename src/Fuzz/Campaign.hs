{- |
Module      : Fuzz.Campaign
Description : The fuzzing loop: formula, solver, proof variants, checkers, comparison
Copyright   : (c) Elias Werner and Tobias Philipp, 2017
License     : BSD-3-Clause
Maintainer  : Tobias Philipp
Stability   : experimental

One case of a campaign:

  1. generate a random formula and run the solver; satisfiable formulas are counted (and their model is checked)
     and skipped;
  2. for an unsatisfiable formula, check three kinds of variants: the proof of the solver, mutants of it (one
     mutation each), and the proof with a random share of the clauses of the formula dropped, for which the solver
     decides whether the smaller formula is satisfiable;
  3. run every checker under test and the reference of its semantics on each variant and compare the verdicts.

A disagreement, a checker that fails (crash, timeout, no verdict), and a checker that accepts a formula that the
solver found satisfiable (with a checked model) are problems; their files are written to the keep directory. A
disagreement of an operational checker with the reference is not a problem if the tiebreak agrees with the checker
(drat-trim, for example, tries other pivots when RAT fails on the first literal); it is counted and kept, too.
-}
module Fuzz.Campaign
  ( Options (..)
  , Resolved (..)
  , Report
  , runCampaign
  , problemCount
  ) where

import Control.Monad (unless, when)
import qualified Data.ByteString.Char8 as B
import Data.IORef (IORef, modifyIORef', newIORef, readIORef)
import qualified Data.Map.Strict as Map
import System.Directory (createDirectoryIfMissing)
import System.FilePath ((</>))
import System.IO (hFlush, hPutStrLn, stderr)
import System.Random (StdGen, mkStdGen, uniformR)

import Fuzz.Config (Command, Semantics (..), Target (..))
import Fuzz.Generator (FormulaShape, randomFormula, randomMutation, renderFormula)
import Fuzz.Mutation (MutationKind, Proof, applyMutation, fromProofLines, renderProof)
import Fuzz.Process (SolverAnswer (..), Verdict (..), checkerVerdict, runCommand, solverAnswer)
import SAT.Dimacs (Literal, parseDRAT)

data Options = Options
  { optCases       :: Int            -- ^ unsatisfiable formulas to test
  , optSeed        :: Int
  , optMutants     :: Int            -- ^ mutants per proof
  , optShape       :: FormulaShape
  , optKinds       :: [MutationKind]
  , optTautologies :: Bool           -- ^ mutations may create tautologies
  , optTimeout     :: Int            -- ^ seconds per process
  , optKeep        :: FilePath       -- ^ directory for the files of problems
  , optWorkDir     :: FilePath       -- ^ directory for the files of the current case
  }

data Resolved = Resolved
  { solver    :: Command
  , reference :: Command
  , specified :: Command
  , tiebreak  :: Maybe Command   -- ^ decides disagreements of operational checkers with the reference
  , checkers  :: [(Target, Command)]
  }

-- | Counters by name.
type Report = Map.Map String Int

problemCount :: Report -> Int
problemCount r = sum [ n | (k, n) <- Map.toList r, any (`elem` words k) ["disagreements", "failures", "UNSOUND"] ]

data Variant = Variant
  { variantName     :: String
  , variantVars     :: Int
  , variantFormula  :: [[Literal]]
  , variantProof    :: Proof
  , variantSat      :: Bool     -- ^ the solver found a model of the formula (checked)
  }

data Env = Env
  { envOptions  :: Options
  , envResolved :: Resolved
  , envReport   :: IORef Report
  }

count :: Env -> String -> IO ()
count env k = modifyIORef' (envReport env) (Map.insertWith (+) k 1)

formulaFile, proofFile, scratchProofFile :: Env -> FilePath
formulaFile env = optWorkDir (envOptions env) </> "formula.cnf"
proofFile env = optWorkDir (envOptions env) </> "proof.drat"
scratchProofFile env = optWorkDir (envOptions env) </> "solver-proof.drat"

-- | Run until the requested number of unsatisfiable formulas has been tested, or until ten times as many formulas
-- have been generated.
runCampaign :: Options -> Resolved -> IO Report
runCampaign opts res = do
  createDirectoryIfMissing True (optWorkDir opts)
  ref <- newIORef Map.empty
  let env = Env opts res ref
      maxFormulas = 10 * optCases opts
      loop g tested generated
        | tested >= optCases opts || generated >= maxFormulas = return ()
        | otherwise = do
            (unsat, g') <- runCase env generated g
            when (unsat && (tested + 1) `mod` progressEvery == 0) $ do
              hPutStrLn stderr ("c " ++ show (tested + 1) ++ " unsatisfiable formulas tested")
              hFlush stderr
            loop g' (if unsat then tested + 1 else tested) (generated + 1)
  loop (mkStdGen (optSeed opts)) (0 :: Int) (0 :: Int)
  readIORef ref
  where
    progressEvery = 10

-- | One formula. Returns whether it was unsatisfiable (and so tested).
runCase :: Env -> Int -> StdGen -> IO (Bool, StdGen)
runCase env caseNo g0 = do
  let opts = envOptions env
      ((nv, cls), g1) = randomFormula (optShape opts) g0
  count env "formulas generated"
  answer <- solve env nv cls (proofFile env)
  case answer of
    SolverFailed e -> count env "solver failures" >> warn ("solver: " ++ e) >> return (False, g1)
    Satisfiable model -> do
      count env "formulas satisfiable (skipped)"
      unless (satisfies model cls) $ count env "solver failures (wrong model)"
      return (False, g1)
    Unsatisfiable -> do
      count env "formulas unsatisfiable (tested)"
      text <- B.readFile (proofFile env)
      case parseDRAT text of
        Left e -> count env "solver failures (unreadable proof)" >> warn e >> return (True, g1)
        Right ls -> do
          let proof = fromProofLines ls
          let (mutants, g2) = makeMutants opts nv cls proof g1
          (dropped, g3) <- dropClauses env nv cls proof g2
          let original = Variant "original proof" nv cls proof False
          mapM_ (checkVariant env caseNo) (zip [0 ..] (original : mutants ++ dropped))
          return (True, g3)
  where
    warn = hPutStrLn stderr . ("c warning: " ++)

solve :: Env -> Int -> [[Literal]] -> FilePath -> IO SolverAnswer
solve env nv cls proofPath = do
  B.writeFile (formulaFile env) (renderFormula nv cls)
  r <- runCommand (optTimeout (envOptions env)) (solver (envResolved env)) (formulaFile env) proofPath
  return (solverAnswer r)

satisfies :: [Literal] -> [[Literal]] -> Bool
satisfies model = all (any (`elem` model))

-- | Up to 'optMutants' mutants of the proof, one random mutation each (fewer if no mutation applies).
makeMutants :: Options -> Int -> [[Literal]] -> Proof -> StdGen -> ([Variant], StdGen)
makeMutants opts nv cls proof g0 = go (optMutants opts) g0
  where
    taut = optTautologies opts
    go n g
      | n <= 0 = ([], g)
      | otherwise = case randomMutation taut nv (optKinds opts) proof g of
          (Just m, g') | Just p <- applyMutation taut m proof ->
            let (rest, g'') = go (n - 1) g' in (Variant ("mutant: " ++ show m) nv cls p False : rest, g'')
          (_, g') -> go (n - 1) g'

-- | The formula with a random share of its clauses dropped ('minDropShare' to 'maxDropShare', at least one), decided
-- by the solver, and the original proof. If the smaller formula is satisfiable, no checker may accept.
dropClauses :: Env -> Int -> [[Literal]] -> Proof -> StdGen -> IO ([Variant], StdGen)
dropClauses env nv cls proof g0 = do
  let (share, g1) = uniformR (minDropShare, maxDropShare) g0
      k = max 1 (round (share * fromIntegral (length cls)))
      (dropped, g2) = distinctIndices k (length cls) [] g1
      smaller = [ c | (i, c) <- zip [0 :: Int ..] cls, i `notElem` dropped ]
  answer <- solve env nv smaller (scratchProofFile env)
  let variant sat = [Variant ("formula without " ++ show k ++ " clauses") nv smaller proof sat]
  case answer of
    Satisfiable model | satisfies model smaller -> do
      count env "variants with a satisfiable formula"
      return (variant True, g2)
    Unsatisfiable -> return (variant False, g2)
    _ -> count env "solver failures" >> return ([], g2)

minDropShare, maxDropShare :: Double
minDropShare = 0.05
maxDropShare = 0.3

distinctIndices :: Int -> Int -> [Int] -> StdGen -> ([Int], StdGen)
distinctIndices k n acc g
  | length acc >= min k n = (acc, g)
  | otherwise = let (i, g') = uniformR (0, n - 1) g
                in distinctIndices k n (if i `elem` acc then acc else i : acc) g'

-- | Run the references and the checkers on one variant and compare.
checkVariant :: Env -> Int -> (Int, Variant) -> IO ()
checkVariant env caseNo (vno, v) = do
  let res = envResolved env
      opts = envOptions env
  B.writeFile (formulaFile env) (renderFormula (variantVars v) (variantFormula v))
  B.writeFile (proofFile env) (renderProof (variantProof v))
  count env "variants checked"
  let needs s = any ((== s) . targetSemantics . fst) (checkers res)
      run cmd = checkerVerdict <$> runCommand (optTimeout opts) cmd (formulaFile env) (proofFile env)
  operational <- if needs Operational then Just <$> run (reference res) else return Nothing
  specifiedV <- if needs Specified then Just <$> run (specified res) else return Nothing
  mapM_ (countReference "reference") operational
  mapM_ (countReference "reference-specified") specifiedV
  mapM_ (checkTarget operational specifiedV) (checkers res)
  where
    countReference name verdict = do
      count env (name ++ ": " ++ verdictName verdict)
      when (verdict == Accepted && variantSat v) $ count env (name ++ ": accepted a satisfiable formula")
    checkTarget operational specifiedV (t, cmd) = do
      got <- checkerVerdict <$> runCommand (optTimeout (envOptions env)) cmd (formulaFile env) (proofFile env)
      let want = if targetSemantics t == Operational then operational else specifiedV
          name = targetName t
      count env (name ++ ": " ++ verdictName got)
      case (got, want) of
        (Failed e, _) -> problem name ("failures: " ++ e) got want
        (_, Just w@(Failed _)) -> count env (name ++ ": reference failed") >> keep name "reference failed" got (Just w)
        (_, Just w) | w /= got -> do
          confirmed <- tiebreakAgrees t got
          if confirmed
            then do
              count env (name ++ ": differences from the reference, checker confirmed by the tiebreak")
              keep name "difference from the reference, checker confirmed by the tiebreak" got want
            else problem name "disagreements" got want
        _ -> return ()
      when (got == Accepted && variantSat v) $ problem name "UNSOUND: accepted a satisfiable formula" got want
    tiebreakAgrees t got = case (targetSemantics t, tiebreak (envResolved env)) of
      (Operational, Just cmd) -> do
        v' <- checkerVerdict <$> runCommand (optTimeout (envOptions env)) cmd (formulaFile env) (proofFile env)
        return (v' == got)
      _ -> return False
    problem name what got want = do
      count env (name ++ ": " ++ takeWhile (/= ':') what)
      keep name what got want
    keep name what got want = do
      let dir = optKeep (envOptions env)
          stem = dir </> ("case" ++ show caseNo ++ "-" ++ show vno ++ "-" ++ name)
      createDirectoryIfMissing True dir
      formulaText <- B.readFile (formulaFile env)
      B.writeFile (stem ++ ".cnf") formulaText
      B.writeFile (stem ++ ".drat") (renderProof (variantProof v))
      writeFile (stem ++ ".txt") (unlines [ what, variantName v, "checker: " ++ show got, "reference: " ++ show want ])

verdictName :: Verdict -> String
verdictName Accepted   = "accepted"
verdictName Rejected   = "rejected"
verdictName (Failed _) = "failed"
