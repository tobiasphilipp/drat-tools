{- |
Module      : SAT.CommandLine
Description : The common command line of the checkers
Copyright   : (c) Tobias Philipp, 2026
License     : BSD-3-Clause
Maintainer  : Tobias Philipp
Stability   : experimental

All checkers take @[flags] FORMULA PROOF@, print a comment line with the reason and then @s VERIFIED@ or
@s NOT VERIFIED@, like drat-trim. Exit code 0: verified, 1: not verified, 2: usage, read or parse error.
-}
module SAT.CommandLine
  ( CheckerInterface (..)
  , Outcome (..)
  , checkerMain
  , exitNotVerified
  , exitUsage
  ) where

import Control.Exception (IOException, try)
import qualified Data.ByteString.Char8 as B
import Data.List (isPrefixOf, partition)
import System.Environment (getArgs, getProgName)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hPutStr, hPutStrLn, stderr)

-- | The verdict of a checker and the reason, printed as a comment line.
data Outcome = Outcome
  { outcomeVerified :: Bool
  , outcomeReason   :: String
  }

data CheckerInterface = CheckerInterface
  { usageLines :: [String]  -- ^ after the line @usage: <program> ...@, which is generated
  , usageArgs  :: String    -- ^ e.g. @"[--verbose] FORMULA.cnf PROOF.drat"@
  , knownFlags :: [String]  -- ^ accepted flags besides @-h@ and @--help@
  , runCheck   :: [String] -> (String -> IO ()) -> B.ByteString -> B.ByteString -> IO (Either String Outcome)
    -- ^ flags given, verbose logger, formula text, proof text; @Left@ is a parse error
  }

exitNotVerified, exitUsage :: ExitCode
exitNotVerified = ExitFailure 1
exitUsage = ExitFailure 2

usage :: CheckerInterface -> IO String
usage ci = do
  prog <- getProgName
  return (unlines (("usage: " ++ prog ++ " " ++ usageArgs ci) : "" : usageLines ci))

failWith :: String -> IO a
failWith msg = hPutStrLn stderr ("c error: " ++ msg) >> exitWith exitUsage

readInput :: FilePath -> IO B.ByteString
readInput path = do
  r <- try (B.readFile path) :: IO (Either IOException B.ByteString)
  either (failWith . show) return r

checkerMain :: CheckerInterface -> IO ()
checkerMain ci = do
  args <- getArgs
  let (flags, files) = partition ("-" `isPrefixOf`) args
      unknown = filter (`notElem` ("-h" : "--help" : knownFlags ci)) flags
      verbose = any (`elem` ["-v", "--verbose"]) flags
      logger = if verbose then hPutStrLn stderr . ("c " ++) else const (return ())
  if any (`elem` ["-h", "--help"]) flags then usage ci >>= putStr else
    case (unknown, files) of
      ([], [cnfPath, proofPath]) -> do
        cnfText <- readInput cnfPath
        proofText <- readInput proofPath
        result <- runCheck ci flags logger cnfText proofText
        case result of
          Left err -> failWith err
          Right (Outcome ok reason) -> do
            putStrLn ("c " ++ reason)
            if ok then putStrLn "s VERIFIED" else putStrLn "s NOT VERIFIED" >> exitWith exitNotVerified
      _ -> do
        usage ci >>= hPutStr stderr
        exitWith exitUsage
