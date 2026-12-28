-- | drat-fuzzer: differential fuzzing of the DRAT checkers.
module Main (main) where

import Control.Monad (when)
import qualified Data.Map.Strict as Map
import System.Directory (getTemporaryDirectory)
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.FilePath ((</>))
import System.IO (hPutStr, hPutStrLn, stderr)
import Text.Read (readMaybe)

import Fuzz.Campaign (Options (..), Report, Resolved (..), problemCount, runCampaign)
import Fuzz.Config (Command (..), Config (..), Target (..), parseConfig, resolveCommand)
import Fuzz.Generator (FormulaShape (..), defaultShape)
import Fuzz.Mutation (MutationKind, allKinds)

usage :: String
usage = unlines
  [ "usage: drat-fuzzer [OPTIONS]"
  , ""
  , "Generates random formulas, lets the solver refute them, mutates the proofs and compares the verdicts of the"
  , "checkers under test with a reference checker (see fuzzer/fuzzer.conf)."
  , ""
  , "  --config FILE     configuration (default fuzzer/fuzzer.conf)"
  , "  --cases N         number of unsatisfiable formulas to test (default 100)"
  , "  --seed N          seed of the random generator (default 1); a run is reproducible from it"
  , "  --mutants N       mutants per proof (default 8)"
  , "  --vars MIN:MAX    number of variables of the formulas (default 8:30)"
  , "  --target NAME     test only this checker of the configuration (repeatable; default all)"
  , "  --timeout SEC     time limit per process (default 30)"
  , "  --keep DIR        where the files of problems are written (default fuzz-problems)"
  , "  --tautologies     mutations may create tautological clauses"
  , ""
  , "Exit code 0: no problem, 1: a disagreement, a failing checker, or an accepted satisfiable formula,"
  , "2: usage or configuration error." ]

data Args = Args
  { argConfig  :: FilePath
  , argTargets :: [String]
  , argOptions :: FilePath -> Options   -- ^ given the work directory
  }

defaults :: Args
defaults = Args "fuzzer/fuzzer.conf" [] $ \work -> Options
  { optCases = 100, optSeed = 1, optMutants = 8, optShape = defaultShape, optKinds = allKinds :: [MutationKind]
  , optTautologies = False, optTimeout = 30, optKeep = "fuzz-problems", optWorkDir = work }

parseArgs :: [String] -> Args -> Either String Args
parseArgs [] a = Right a
parseArgs ("--tautologies" : rest) a = parseArgs rest (modify a (\o -> o { optTautologies = True }))
parseArgs (flag : value : rest) a = case flag of
  "--config"  -> parseArgs rest a { argConfig = value }
  "--target"  -> parseArgs rest a { argTargets = argTargets a ++ [value] }
  "--keep"    -> parseArgs rest (modify a (\o -> o { optKeep = value }))
  "--cases"   -> number (\n o -> o { optCases = n })
  "--seed"    -> number (\n o -> o { optSeed = n })
  "--mutants" -> number (\n o -> o { optMutants = n })
  "--timeout" -> number (\n o -> o { optTimeout = n })
  "--vars"    -> case break (== ':') value of
    (lo, ':' : hi) | Just l <- readMaybe lo, Just h <- readMaybe hi, 1 <= l, l <= h ->
      parseArgs rest (modify a (\o -> o { optShape = (optShape o) { minVars = l, maxVars = h } }))
    _ -> Left ("--vars expects MIN:MAX, got " ++ value)
  _ -> Left ("unknown option " ++ flag)
  where
    number set = case readMaybe value of
      Just n | n >= 0 -> parseArgs rest (modify a (set n))
      _               -> Left (flag ++ " expects a number, got " ++ value)
parseArgs [flag] _ = Left ("unknown option or missing value: " ++ flag)

modify :: Args -> (Options -> Options) -> Args
modify a f = a { argOptions = f . argOptions a }

failWith :: String -> IO a
failWith msg = hPutStrLn stderr ("c error: " ++ msg) >> exitWith (ExitFailure 2)

resolveOrFail :: String -> [Command] -> IO Command
resolveOrFail what cmds = do
  r <- resolveCommand cmds
  maybe (failWith ("no program found for " ++ what ++ ": " ++ unwords (map program cmds))) return r

main :: IO ()
main = do
  args <- getArgs
  if any (`elem` ["-h", "--help"]) args then putStr usage else do
    a <- either (\e -> hPutStr stderr usage >> failWith e) return (parseArgs args defaults)
    cfgText <- readFile (argConfig a)
    cfg <- either (failWith . ((argConfig a ++ ": ") ++)) return (parseConfig cfgText)
    let chosen = [ t | t <- targets cfg, null (argTargets a) || targetName t `elem` argTargets a ]
    when (null chosen) $ failWith "no checker under test"
    s <- resolveOrFail "solver" (solverCommand cfg)
    r <- resolveOrFail "reference" (referenceCommand cfg)
    rs <- resolveOrFail "reference-specified" (specifiedCommand cfg)
    tb <- if null (tiebreakCommand cfg) then return Nothing else Just <$> resolveOrFail "tiebreak" (tiebreakCommand cfg)
    ts <- mapM (\t -> (,) t <$> resolveOrFail (targetName t) (targetCommand t)) chosen
    tmp <- getTemporaryDirectory
    let opts = argOptions a (tmp </> ("drat-fuzzer-" ++ show (optSeed (argOptions a ""))))
    putStrLn ("c seed " ++ show (optSeed opts) ++ ", " ++ show (optCases opts) ++ " unsatisfiable formulas, "
              ++ show (optMutants opts) ++ " mutants each")
    putStrLn ("c solver: " ++ describe s)
    putStrLn ("c reference: " ++ describe r)
    putStrLn ("c reference-specified: " ++ describe rs)
    mapM_ (putStrLn . ("c tiebreak: " ++) . describe) tb
    mapM_ (\(t, c) -> putStrLn ("c " ++ targetName t ++ " (" ++ show (targetSemantics t) ++ "): " ++ describe c)) ts
    report <- runCampaign opts (Resolved s r rs tb ts)
    printReport report
    exitWith (if problemCount report == 0 then ExitSuccess else ExitFailure 1)
  where
    describe c = unwords (program c : arguments c)

printReport :: Report -> IO ()
printReport report = do
  let width = maximum (0 : map length (Map.keys report))
  mapM_ (\(k, n) -> putStrLn (k ++ replicate (width + 2 - length k) ' ' ++ show n)) (Map.toList report)
  putStrLn ("problems" ++ replicate (width - 6) ' ' ++ show (problemCount report))
