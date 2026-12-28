{-# LANGUAGE BangPatterns #-}
{- |
Module      : DRAT.Checker
Description : Forward checking of DRAT refutations with two watched literals
Copyright   : (c) Walter Forkel and Tobias Philipp, 2017
License     : BSD-3-Clause
Maintainer  : Tobias Philipp
Stability   : experimental

The tuned DRAT checker. It reads the proof forward. An added clause @C@ is
accepted if it is an AT (asymmetric tautology, checked by unit propagation) w.r.t. the current formula, or RAT upon
its first literal @p@: every resolvent of @C@ with a clause that contains @-p@ is an AT. A deletion removes one copy
of the clause (compared as a set of literals); deleting a clause that is not there has no effect.

Acceptance is that of drat-trim: the proof is accepted as soon as unit propagation refutes the formula (the empty
clause is an AT w.r.t. it), also before the first step, and the rest of the proof is not read. A proof that ends
without this, or that has a step that is neither AT nor RAT, is rejected.

Literals that unit propagation derives at the top level stay true when the clause that implied them is deleted later,
as in drat-trim. This is sound: it is the same as adding each of them as an AT unit clause before the deletion. So
deleting a unit clause has no effect, and a RAT check upon a literal that is false at the top level fails (the unit
clause of its complement is a resolution candidate, and the resolvent is the clause without the pivot, which is not an
AT since the clause itself is not).

Data structures: all clauses of the formula and of the proof are numbered and stored once; unit
propagation uses two watched literals per clause; the candidates of a RAT
check come from static occurrence lists over all clauses, filtered by an activity flag; the assignment is one byte per
literal. A check assigns literals on top of the top-level assignment and undoes exactly the literals it assigned.
-}
module DRAT.Checker
  ( Verdict (..)
  , Evidence (..)
  , Failure (..)
  , isVerified
  , describeVerdict
  , checkProof
  , verifyBytes
  ) where

import Control.Monad (forM_)
import Control.Monad.Primitive (PrimMonad, PrimState)
import Control.Monad.ST (ST, runST)
import qualified Data.ByteString.Char8 as B
import Data.List (sort)
import qualified Data.Map.Strict as Map
import Data.Primitive.MutVar (MutVar, modifyMutVar', newMutVar, readMutVar, writeMutVar)
import qualified Data.Vector as V
import qualified Data.Vector.Mutable as VM
import qualified Data.Vector.Unboxed as U
import qualified Data.Vector.Unboxed.Mutable as M
import Data.Word (Word8)

import SAT.Dimacs (Formula (..), Literal, Operation (..), ProofLine (..), parseCNF, parseDRAT)

-- ========================================================================== --
-- Verdicts
-- ========================================================================== --

data Evidence
  = FormulaRefutedByUP       -- ^ unit propagation refutes the formula itself
  | ConflictAfterLine !Int   -- ^ the proof line after which unit propagation refutes the formula
  deriving (Eq, Show)

data Failure
  = StepRejected !Int String -- ^ proof line and reason
  | ProofEndsWithoutConflict
  deriving (Eq, Show)

data Verdict = Verified !Evidence | NotVerified !Failure
  deriving (Eq, Show)

isVerified :: Verdict -> Bool
isVerified (Verified _)    = True
isVerified (NotVerified _) = False

describeVerdict :: Verdict -> String
describeVerdict (Verified FormulaRefutedByUP) = "the formula is refuted by unit propagation"
describeVerdict (Verified (ConflictAfterLine n)) =
  "after line " ++ show n ++ " the formula is refuted by unit propagation"
describeVerdict (NotVerified (StepRejected n why)) = "line " ++ show n ++ ": the clause is not an AT, " ++ why
describeVerdict (NotVerified ProofEndsWithoutConflict) =
  "the proof ends, but unit propagation does not refute the formula"

-- ========================================================================== --
-- Literals and the assignment
-- ========================================================================== --

type ClauseId = Int

-- | Index of a literal in the per-literal vectors: @2v@ for @v@ and @2v+1@ for @-v@.
literalIndex :: Literal -> Int
literalIndex lit
  | lit > 0   = 2 * lit
  | otherwise = (-2) * lit + 1

valueUnknown, valueFalse, valueTrue :: Word8
valueUnknown = 0
valueFalse = 1
valueTrue = 2

-- ========================================================================== --
-- Checker state
-- ========================================================================== --

data Checker m = Checker
  { clauses     :: !(V.Vector (U.Vector Literal))
    -- ^ all clauses: those of the formula, then the added clauses of the proof, in their order
  , occurrences :: V.Vector [ClauseId]
    -- ^ per literal, the clauses that contain it (built on the first RAT check)
  , active      :: !(M.MVector (PrimState m) Bool)        -- ^ whether a clause is in the current formula
  , watchA      :: !(M.MVector (PrimState m) Literal)     -- ^ first watched literal of each clause
  , watchB      :: !(M.MVector (PrimState m) Literal)     -- ^ second watched literal of each clause
  , watchLists  :: !(VM.MVector (PrimState m) [ClauseId])
    -- ^ per literal, the clauses that watch it (deleted clauses are removed lazily)
  , values      :: !(M.MVector (PrimState m) Word8)       -- ^ per literal: unknown, false or true
  , copies      :: !(MutVar (PrimState m) (Map.Map [Literal] [ClauseId]))
    -- ^ the active clauses, keyed by their sorted literals, for deletions
  , logLine     :: String -> m ()
  }

newChecker :: PrimMonad m => (String -> m ()) -> Int -> V.Vector (U.Vector Literal) -> m (Checker m)
newChecker logger numVars cls = do
  let numLits = 2 * (numVars + 1)
      n = V.length cls
  act <- M.replicate n False
  wa <- M.replicate n 0
  wb <- M.replicate n 0
  wl <- VM.replicate numLits []
  vs <- M.replicate numLits valueUnknown
  cp <- newMutVar Map.empty
  let occ = V.accum (flip (:)) (V.replicate numLits [])
              [ (literalIndex l, i) | (i, c) <- zip [0 ..] (V.toList cls), l <- U.toList c ]
  return Checker { clauses = cls, occurrences = occ, active = act, watchA = wa, watchB = wb, watchLists = wl
                 , values = vs, copies = cp, logLine = logger }

clauseOf :: Checker m -> ClauseId -> U.Vector Literal
clauseOf st i = clauses st V.! i

valueOf :: PrimMonad m => Checker m -> Literal -> m Word8
valueOf st l = M.read (values st) (literalIndex l)

isFalse :: PrimMonad m => Checker m -> Literal -> m Bool
isFalse st l = (== valueFalse) <$> valueOf st l

makeTrue :: PrimMonad m => Checker m -> Literal -> m ()
makeTrue st l = do
  M.write (values st) (literalIndex l) valueTrue
  M.write (values st) (literalIndex (negate l)) valueFalse

makeUnknown :: PrimMonad m => Checker m -> Literal -> m ()
makeUnknown st l = do
  M.write (values st) (literalIndex l) valueUnknown
  M.write (values st) (literalIndex (negate l)) valueUnknown

-- ========================================================================== --
-- Clauses under the assignment
-- ========================================================================== --

data ClauseState
  = Satisfied
  | Falsified
  | Unit !Literal              -- ^ exactly one literal is not false, and it is unassigned
  | Open !Literal !Literal     -- ^ two unassigned literals (the first two found)

-- | Scan a clause; stops at a true literal or at the second unassigned literal.
clauseState :: PrimMonad m => Checker m -> U.Vector Literal -> m ClauseState
clauseState st c = go 0 Nothing
  where
    go !k found
      | k == U.length c = return (maybe Falsified Unit found)
      | otherwise = do
          let l = c U.! k
          v <- valueOf st l
          if v == valueTrue then return Satisfied
          else if v == valueFalse then go (k + 1) found
          else case found of
            Nothing -> go (k + 1) (Just l)
            Just u  -> return (Open u l)

-- ========================================================================== --
-- Watches and unit propagation
-- ========================================================================== --

-- | Watch two literals of a clause that is not watched yet.
watchClause :: PrimMonad m => Checker m -> ClauseId -> Literal -> Literal -> m ()
watchClause st i a b = do
  M.write (watchA st) i a
  M.write (watchB st) i b
  forM_ [a, b] $ \l -> VM.modify (watchLists st) (i :) (literalIndex l)

-- | Replace the watched literal @old@ of a clause by @new@.
moveWatch :: PrimMonad m => Checker m -> ClauseId -> Literal -> Literal -> m ()
moveWatch st i old new = do
  a <- M.read (watchA st) i
  if a == old then M.write (watchA st) i new else M.write (watchB st) i new
  VM.modify (watchLists st) (i :) (literalIndex new)

data Propagation = Conflict | NoConflict
  deriving (Eq, Show)

-- | Make the literals true and propagate. Returns whether a conflict was found and the literals that were assigned
-- (only those that were unassigned before), so that the caller can undo them.
assume :: PrimMonad m => Checker m -> [Literal] -> m (Propagation, [Literal])
assume st = go []
  where
    go assigned [] = propagate st assigned assigned
    go assigned (l : ls) = do
      v <- valueOf st l
      if v == valueTrue then go assigned ls
      else if v == valueFalse then return (Conflict, assigned)
      else makeTrue st l >> go (l : assigned) ls

-- | Propagate the queued literals, which are already true. @assigned@ collects all literals made true.
--
-- Two watched literals: every active clause with at least two literals is in the watch lists of exactly its two
-- watched literals (deleted clauses are dropped from a list when it is visited). When a watched literal @f@ becomes
-- false, the clause keeps its other watch @w@ and looks for another literal that is not false; if there is none, the
-- clause is unit (@w@ unassigned) or falsified (@w@ false). A watch only moves to a literal that is not false, so
-- after a check is undone every clause that is not satisfied at the top level watches two literals that are not
-- false at the top level.
propagate :: PrimMonad m => Checker m -> [Literal] -> [Literal] -> m (Propagation, [Literal])
propagate _ [] assigned = return (NoConflict, assigned)
propagate st (l : queue) assigned = do
  let f = negate l
  ws <- VM.read (watchLists st) (literalIndex f)
  VM.write (watchLists st) (literalIndex f) []
  visit f ws [] queue assigned
  where
    -- @kept@ collects the clauses that still watch @f@; nothing else is added to its list meanwhile, as it is false
    keep f kept = VM.modify (watchLists st) (kept ++) (literalIndex f)
    visit f [] kept q acc = keep f kept >> propagate st q acc
    visit f (i : is) kept q acc = do
      act <- M.read (active st) i
      if not act then visit f is kept q acc else do
        a <- M.read (watchA st) i
        b <- M.read (watchB st) i
        let w = if a == f then b else a
        wv <- valueOf st w
        if wv == valueTrue then visit f is (i : kept) q acc else do
          replacement <- findReplacement st (clauseOf st i) f w
          case replacement of
            Just r -> moveWatch st i f r >> visit f is kept q acc
            Nothing
              | wv == valueFalse -> keep f (i : kept ++ is) >> return (Conflict, acc)
              | otherwise        -> makeTrue st w >> visit f is (i : kept) (w : q) (w : acc)

-- | A literal of the clause other than the two watched ones that is not false.
findReplacement :: PrimMonad m => Checker m -> U.Vector Literal -> Literal -> Literal -> m (Maybe Literal)
findReplacement st c f w = go 0
  where
    go !k
      | k == U.length c = return Nothing
      | otherwise = do
          let l = c U.! k
          v <- valueOf st l
          if l /= f && l /= w && v /= valueFalse then return (Just l) else go (k + 1)

undo :: PrimMonad m => Checker m -> [Literal] -> m ()
undo st = mapM_ (makeUnknown st)

-- | Whether the clause is an AT w.r.t. the current formula; the assignment is restored.
isAT :: PrimMonad m => Checker m -> [Literal] -> m Bool
isAT st c = do
  (r, assigned) <- assume st (map negate c)
  undo st assigned
  return (r == Conflict)

-- | Whether the clause is RAT upon its first literal: @Right@ the pivot, or @Left@ the reason why not.
checkRAT :: PrimMonad m => Checker m -> [Literal] -> m (Either String Literal)
checkRAT _ [] = return (Left "and the empty clause is not RAT")
checkRAT st c@(p : _) = do
  pivotFalse <- isFalse st p
  if pivotFalse
    then return (Left ("and not RAT upon " ++ show p ++ ": the literal is false at the top level, so the resolvent "
                       ++ "with the unit clause " ++ show [negate p] ++ " is not an AT"))
    else go (occurrences st V.! literalIndex (negate p))
  where
    go [] = return (Right p)
    go (i : is) = do
      let d = U.toList (clauseOf st i)
      relevant <- isCandidate i d
      ok <- if relevant then isAT st (filter (/= p) c ++ filter (/= negate p) d) else return True
      if ok then go is
        else return (Left ("and not RAT upon " ++ show p ++ ": the resolvent with " ++ show d ++ " is not an AT"))
    -- Only clauses of the current formula count. A clause that is satisfied at the top level is skipped: the
    -- resolvent contains its true literal and is an AT.
    isCandidate i d = do
      act <- M.read (active st) i
      vs <- mapM (valueOf st) d
      return (act && valueTrue `notElem` vs)

-- ========================================================================== --
-- Adding and deleting clauses
-- ========================================================================== --

sortedKey :: U.Vector Literal -> [Literal]
sortedKey = sort . U.toList

-- | Mark a clause as part of the formula, without watches.
register :: PrimMonad m => Checker m -> ClauseId -> m ()
register st i = do
  M.write (active st) i True
  modifyMutVar' (copies st) (Map.insertWith (++) (sortedKey (clauseOf st i)) [i])

-- | Make an added clause part of the formula at the top level and propagate. Returns 'Conflict' if the formula
-- becomes inconsistent under unit propagation.
insertClause :: PrimMonad m => Checker m -> ClauseId -> m Propagation
insertClause st i = do
  let c = clauseOf st i
  register st i
  case U.toList c of
    []  -> return Conflict
    [l] -> fst <$> assume st [l]
    (l1 : l2 : _) -> do
      s <- clauseState st c
      case s of
        Open a b  -> watchClause st i a b >> return NoConflict
        Satisfied -> watchClause st i l1 l2 >> return NoConflict
        Falsified -> watchClause st i l1 l2 >> return Conflict
        Unit u    -> do
          watchClause st i u (if u == l1 then l2 else l1)
          fst <$> assume st [u]

-- | Remove one copy of the clause; returns False if there is none.
deleteClause :: PrimMonad m => Checker m -> [Literal] -> m Bool
deleteClause st c = do
  m <- readMutVar (copies st)
  case Map.lookup (sort c) m of
    Just (i : rest) -> do
      M.write (active st) i False
      writeMutVar (copies st) (if null rest then Map.delete (sort c) m else Map.insert (sort c) rest m)
      return True
    _ -> return False

-- ========================================================================== --
-- Checking a proof
-- ========================================================================== --

data Step
  = AddStep !Int !ClauseId     -- ^ proof line and the number of the added clause
  | DeleteStep !Int [Literal]  -- ^ proof line and the clause

checkSteps :: PrimMonad m => Checker m -> [Step] -> m Verdict
checkSteps _ [] = return (NotVerified ProofEndsWithoutConflict)
checkSteps st (DeleteStep n c : rest) = do
  found <- deleteClause st c
  logLine st ("line " ++ show n ++ ": delete " ++ show c ++ (if found then "" else " (not in the formula, ignored)"))
  checkSteps st rest
checkSteps st (AddStep n i : rest) = do
  let c = U.toList (clauseOf st i)
      say what = logLine st ("line " ++ show n ++ ": add " ++ show c ++ " " ++ what)
  at <- isAT st c
  justified <- if at then return (Right "(AT)") else fmap (\p -> "(RAT upon " ++ show p ++ ")") <$> checkRAT st c
  case justified of
    Left why -> return (NotVerified (StepRejected n why))
    Right rule -> do
      say rule
      r <- insertClause st i
      if r == Conflict then return (Verified (ConflictAfterLine n)) else checkSteps st rest

-- | Check a parsed proof against a parsed formula.
checkProof :: PrimMonad m => (String -> m ()) -> Formula -> [ProofLine] -> m Verdict
{-# SPECIALISE checkProof :: (String -> IO ()) -> Formula -> [ProofLine] -> IO Verdict #-}
{-# SPECIALISE checkProof :: (String -> ST s ()) -> Formula -> [ProofLine] -> ST s Verdict #-}
checkProof logger f proof = do
  let formulaCls = formulaClauses f
      numFormula = length formulaCls
      added = [ clauseLiterals l | l <- proof, operation l == Add ]
      allCls = V.fromList (map U.fromList (formulaCls ++ added))
      numVars = maximum (headerVariables f : map abs (concat formulaCls ++ concatMap clauseLiterals proof))
      steps = numberSteps numFormula proof
  st <- newChecker logger numVars allCls
  conflict <- insertFormula st numFormula
  if conflict then return (Verified FormulaRefutedByUP) else checkSteps st steps

-- | Insert the clauses of the formula, then propagate its unit clauses. True if the formula is refuted.
insertFormula :: PrimMonad m => Checker m -> Int -> m Bool
insertFormula st numFormula = do
  let ids = [0 .. numFormula - 1]
      cls = map (clauseOf st) ids
  forM_ ids $ \i -> do
    register st i
    case U.toList (clauseOf st i) of
      (l1 : l2 : _) -> watchClause st i l1 l2
      _             -> return ()
  if any U.null cls then return True else do
    (r, _) <- assume st [ l | c <- cls, [l] <- [U.toList c] ]
    return (r == Conflict)

numberSteps :: Int -> [ProofLine] -> [Step]
numberSteps = go
  where
    go _ [] = []
    go !next (l : ls) = case operation l of
      Add    -> AddStep (lineNumber l) next : go (next + 1) ls
      Delete -> DeleteStep (lineNumber l) (clauseLiterals l) : go next ls

-- | Parse and check; @Left@ is a parse error.
verifyBytes :: B.ByteString -> B.ByteString -> Either String Verdict
verifyBytes cnf drat = do
  f <- either (Left . ("formula: " ++)) Right (parseCNF cnf)
  p <- either (Left . ("proof: " ++)) Right (parseDRAT drat)
  return (runST (checkProof (\_ -> return ()) f p))
