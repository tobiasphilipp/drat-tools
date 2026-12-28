{- |
Module      : Fuzz.Process
Description : Running the solver and the checkers with a time limit
Copyright   : (c) Elias Werner and Tobias Philipp, 2017
License     : BSD-3-Clause
Maintainer  : Tobias Philipp
Stability   : experimental
-}
module Fuzz.Process
  ( RunResult (..)
  , Verdict (..)
  , SolverAnswer (..)
  , runCommand
  , checkerVerdict
  , solverAnswer
  ) where

import Control.Exception (IOException, try)
import System.Exit (ExitCode (..))
import System.Process (proc, readCreateProcessWithExitCode)
import System.Timeout (timeout)
import Text.Read (readMaybe)

import Fuzz.Config (Command, instantiate)
import SAT.Dimacs (Literal)

data RunResult
  = Finished ExitCode String   -- ^ exit code and standard output
  | TimedOut
  | CouldNotRun String
  deriving (Eq, Show)

-- | Run a command on a formula and a proof file. The process is killed when the time limit (seconds) is over.
runCommand :: Int -> Command -> FilePath -> FilePath -> IO RunResult
runCommand seconds cmd formula proofFile = do
  let (p, args) = instantiate cmd formula proofFile
  r <- try (timeout (seconds * microsecondsPerSecond) (readCreateProcessWithExitCode (proc p args) ""))
         :: IO (Either IOException (Maybe (ExitCode, String, String)))
  return $ case r of
    Left e                       -> CouldNotRun (show e)
    Right Nothing                -> TimedOut
    Right (Just (code, out, _))  -> Finished code out
  where
    microsecondsPerSecond = 1000000

data Verdict = Accepted | Rejected | Failed String
  deriving (Eq, Show)

-- | The verdict from the @s@ line, as printed by drat-trim and by the checkers of this package (drat-trim ends its
-- lines with @\\n\\r@, so carriage returns are dropped). drat-trim prints
-- @s DERIVATION@ for a correct derivation that does not refute the formula, and @s TRIVIAL UNSAT@ if the formula is
-- refuted by unit propagation.
checkerVerdict :: RunResult -> Verdict
checkerVerdict (Finished code out) = case filter ((== "s ") . take 2) (lines (filter (/= '\r') out)) of
  ["s VERIFIED"]      -> Accepted
  ["s TRIVIAL UNSAT"] -> Accepted
  ["s NOT VERIFIED"]  -> Rejected
  ["s DERIVATION"]    -> Rejected
  _                   -> Failed ("no verdict, " ++ show code ++ ": " ++ lastChars out)
checkerVerdict TimedOut        = Failed "timeout"
checkerVerdict (CouldNotRun e) = Failed e

lastChars :: String -> String
lastChars s = reverse (take 200 (reverse s))

data SolverAnswer
  = Satisfiable [Literal]   -- ^ with the model printed on the @v@ lines
  | Unsatisfiable
  | SolverFailed String
  deriving (Eq, Show)

-- | The answer of a solver that follows the SAT competition conventions (exit code 10 or 20, @v@ lines).
solverAnswer :: RunResult -> SolverAnswer
solverAnswer (Finished (ExitFailure 10) out) =
  Satisfiable [ l | ('v' : ' ' : rest) <- lines out, w <- words rest, Just l <- [readMaybe w], l /= 0 ]
solverAnswer (Finished (ExitFailure 20) _) = Unsatisfiable
solverAnswer (Finished code out) = SolverFailed (show code ++ ": " ++ lastChars out)
solverAnswer TimedOut = SolverFailed "timeout"
solverAnswer (CouldNotRun e) = SolverFailed e
