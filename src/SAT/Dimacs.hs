{-# LANGUAGE OverloadedStrings #-}
{- |
Module      : SAT.Dimacs
Description : Parsers for DIMACS CNF formulas and DRAT proofs
Copyright   : (c) Tobias Philipp and Walter Forkel, 2016
License     : BSD-3-Clause
Maintainer  : Tobias Philipp
Stability   : experimental

The parsers shared by the checkers.

A CNF file is a header @p cnf V C@ followed by clauses, each a list of non-zero literals ended by @0@; clauses may
span lines. A DRAT file has no header and one step per line,

> [d] <literals> 0

where a leading @d@ marks a deletion. In both files, lines whose first word starts with @c@ are comments. Repeated
literals in a clause are dropped, keeping the first occurrence, so that the first literal of a proof line stays the
literal on which a RAT clause is checked. Proofs are read as text.
-}
module SAT.Dimacs
  ( Literal
  , Formula (..)
  , Operation (..)
  , ProofLine (..)
  , parseCNF
  , parseDRAT
  , maxLiteralMagnitude
  ) where

import qualified Data.ByteString.Char8 as B
import Data.Containers.ListUtils (nubOrd)

type Literal = Int

data Formula = Formula
  { headerVariables :: !Int
  , headerClauses   :: !Int
  , formulaClauses  :: [[Literal]]
  } deriving (Eq, Show)

data Operation = Add | Delete
  deriving (Eq, Show)

data ProofLine = ProofLine
  { lineNumber     :: !Int        -- ^ line in the proof file, counted from 1
  , operation      :: !Operation
  , clauseLiterals :: [Literal]
  } deriving (Eq, Show)

-- | Variables above this bound are rejected, so that the vectors of the checkers stay small.
maxLiteralMagnitude :: Int
maxLiteralMagnitude = 2 ^ (24 :: Int)

-- | Numbered lines that are neither empty nor comments, split into words.
contentLines :: B.ByteString -> [(Int, [B.ByteString])]
contentLines s =
  [ (n, ws) | (n, l) <- zip [1 ..] (B.lines s), let ws = B.words l, not (null ws), not (isComment ws) ]
  where
    isComment (w : _) = "c" `B.isPrefixOf` w
    isComment []      = False

at :: Int -> String -> String
at n msg = "line " ++ show n ++ ": " ++ msg

readNumber :: Int -> B.ByteString -> Either String Int
readNumber n w = case B.readInt w of
  Just (v, rest) | B.null rest -> Right v
  _                            -> Left (at n ("not an integer: " ++ B.unpack w))

readNatural :: Int -> B.ByteString -> Either String Int
readNatural n w = do
  v <- readNumber n w
  if v < 0 then Left (at n ("negative number: " ++ show v)) else Right v

readLiteral :: Int -> B.ByteString -> Either String Int
readLiteral n w = do
  v <- readNumber n w
  if v < negate maxLiteralMagnitude || v > maxLiteralMagnitude
    then Left (at n ("literal out of range: " ++ show v))
    else Right v

-- | Parse a formula in DIMACS CNF format.
parseCNF :: B.ByteString -> Either String Formula
parseCNF s = case contentLines s of
  [] -> Left "no header line 'p cnf <variables> <clauses>' found"
  ((n, hdr) : rest) -> do
    (nv, nc) <- case hdr of
      ["p", "cnf", a, b] -> (,) <$> readNatural n a <*> readNatural n b
      _                  -> Left (at n "expected the header 'p cnf <variables> <clauses>'")
    lits <- concat <$> mapM (\(ln, ws) -> mapM (readLiteral ln) ws) rest
    cls <- splitClauses [] lits
    Right Formula { headerVariables = nv, headerClauses = nc, formulaClauses = cls }
  where
    splitClauses [] []         = Right []
    splitClauses _ []          = Left "the last clause of the formula is not ended by 0"
    splitClauses acc (0 : ls)  = (nubOrd (reverse acc) :) <$> splitClauses [] ls
    splitClauses acc (l : ls)  = splitClauses (l : acc) ls

splitOperation :: [B.ByteString] -> (Operation, [B.ByteString])
splitOperation ("d" : r) = (Delete, r)
splitOperation ws        = (Add, ws)

-- | The literals of a proof line, which must end with its only 0.
clauseLine :: Int -> Operation -> [B.ByteString] -> Either String ProofLine
clauseLine n op lw = do
  xs <- mapM (readLiteral n) lw
  case reverse xs of
    (0 : rs) | 0 `notElem` rs ->
      Right ProofLine { lineNumber = n, operation = op, clauseLiterals = nubOrd (reverse rs) }
    _ -> Left (at n "a proof line must end with 0 and contain no other 0")

-- | Parse a proof in DRAT text format.
parseDRAT :: B.ByteString -> Either String [ProofLine]
parseDRAT s
  | B.any isBinary s = Left "this looks like binary DRAT, which is not supported; write the proof as text"
  | otherwise        = mapM (\(n, ws) -> let (op, lw) = splitOperation ws in clauseLine n op lw) (contentLines s)
  where
    isBinary ch = ch == '\0' || ch > '\DEL'
