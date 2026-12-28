{- |
Module      : Fuzz.Config
Description : Configuration of the fuzzer: solver, references and checkers under test
Copyright   : (c) Elias Werner and Tobias Philipp, 2017
License     : BSD-3-Clause
Maintainer  : Tobias Philipp
Stability   : experimental

A configuration file has one entry per line; @#@ starts a comment.

> solver              = COMMAND
> reference           = COMMAND [| COMMAND ...]
> reference-specified = COMMAND [| COMMAND ...]
> tiebreak            = COMMAND [| COMMAND ...]     (optional)
> target NAME SEMANTICS = COMMAND

A command is split at spaces; the words @{formula}@ and @{proof}@ are replaced by the file names. Of several
commands separated by @|@ the first whose program is found is used. SEMANTICS is @operational@ (compared with
@reference@, the semantics of drat-trim) or @specified@ (compared with @reference-specified@, the semantics of the
Rocq checker). If @tiebreak@ is given, it decides a disagreement between an operational checker and @reference@: a
disagreement where the tiebreak agrees with the checker is reported, but it is not counted as a problem.
-}
module Fuzz.Config
  ( Command (..)
  , Semantics (..)
  , Target (..)
  , Config (..)
  , parseConfig
  , resolveCommand
  , instantiate
  ) where

import Control.Exception (IOException, try)
import Data.Char (isSpace)
import Data.List (isInfixOf)
import System.Directory (doesFileExist, findExecutable)
import System.Exit (ExitCode (..))
import System.Process (readProcessWithExitCode)

data Command = Command
  { program   :: FilePath
  , arguments :: [String]   -- ^ may contain @{formula}@ and @{proof}@
  } deriving (Eq, Show)

data Semantics = Operational | Specified
  deriving (Eq, Show)

data Target = Target
  { targetName      :: String
  , targetSemantics :: Semantics
  , targetCommand   :: [Command]   -- ^ alternatives
  } deriving (Eq, Show)

data Config = Config
  { solverCommand     :: [Command]
  , referenceCommand  :: [Command]
  , specifiedCommand  :: [Command]
  , tiebreakCommand   :: [Command]   -- ^ empty if not configured
  , targets           :: [Target]
  } deriving (Eq, Show)

trim :: String -> String
trim = f . f where f = reverse . dropWhile isSpace

-- | Parse a configuration; @Left@ names the line that is wrong or the entry that is missing.
parseConfig :: String -> Either String Config
parseConfig text = do
  entries <- mapM entry [ (n, l) | (n, raw) <- zip [1 :: Int ..] (lines text)
                                 , let l = trim (takeWhile (/= '#') raw), not (null l) ]
  let lookupKey k = [ cmds | (k', cmds) <- entries, k' == k ]
      single k = case lookupKey k of
        [cmds] -> Right cmds
        []     -> Left ("missing entry '" ++ k ++ "'")
        _      -> Left ("entry '" ++ k ++ "' appears more than once")
  s <- single "solver"
  r <- single "reference"
  rs <- single "reference-specified"
  ts <- sequence [ target k cmds | (k, cmds) <- entries, take 1 (words k) == ["target"] ]
  tb <- case lookupKey "tiebreak" of
    []     -> Right []
    [cmds] -> Right cmds
    _      -> Left "entry 'tiebreak' appears more than once"
  Right Config { solverCommand = s, referenceCommand = r, specifiedCommand = rs, tiebreakCommand = tb, targets = ts }
  where
    entry (n, l) = case break (== '=') l of
      (key, '=' : rhs) | not (null (words rhs)) -> Right (unwords (words key), alternatives rhs)
      _ -> Left ("line " ++ show n ++ ": expected KEY = COMMAND")
    alternatives rhs = [ Command p as | alt <- splitOn '|' rhs, (p : as) <- [words alt] ]
    target k cmds = case words k of
      ["target", name, "operational"] -> Right (Target name Operational cmds)
      ["target", name, "specified"]   -> Right (Target name Specified cmds)
      _ -> Left ("expected 'target NAME operational|specified', got '" ++ k ++ "'")

splitOn :: Char -> String -> [String]
splitOn c s = case break (== c) s of
  (a, _ : rest) -> a : splitOn c rest
  (a, [])       -> [a]

-- | The first alternative whose program exists, with its program resolved to a path. Programs that are neither a
-- path nor on PATH are looked up with @cabal list-bin@, so the checkers of this package are found without
-- installing them.
resolveCommand :: [Command] -> IO (Maybe Command)
resolveCommand [] = return Nothing
resolveCommand (c : cs) = do
  found <- resolveProgram (program c)
  case found of
    Just path -> return (Just c { program = path })
    Nothing   -> resolveCommand cs

resolveProgram :: FilePath -> IO (Maybe FilePath)
resolveProgram p
  | "/" `isInfixOf` p = do
      exists <- doesFileExist p
      return (if exists then Just p else Nothing)
  | otherwise = do
      onPath <- findExecutable p
      case onPath of
        Just path -> return (Just path)
        Nothing   -> cabalListBin p

cabalListBin :: String -> IO (Maybe FilePath)
cabalListBin name = do
  r <- try (readProcessWithExitCode "cabal" ["list-bin", "-v0", name] "")
         :: IO (Either IOException (ExitCode, String, String))
  case r of
    Right (ExitSuccess, out, _) | [path] <- lines out -> do
      exists <- doesFileExist path
      return (if exists then Just path else Nothing)
    _ -> return Nothing

-- | The program and its arguments for the given formula and proof files.
instantiate :: Command -> FilePath -> FilePath -> (FilePath, [String])
instantiate c formula proof = (program c, map fill (arguments c))
  where
    fill "{formula}" = formula
    fill "{proof}"   = proof
    fill a           = a
