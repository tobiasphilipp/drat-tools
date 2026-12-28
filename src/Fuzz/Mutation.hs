{- |
Module      : Fuzz.Mutation
Description : Mutations of DRAT proofs for the fuzzer
Copyright   : (c) Elias Werner and Tobias Philipp, 2017
License     : BSD-3-Clause
Maintainer  : Tobias Philipp
Stability   : experimental

A mutation is a value that names the lines and literals it changes, so that it can be printed, replayed and tested.
'applyMutation' applies it or returns 'Nothing' if it does not apply to the proof (wrong kind of line, index out of
range, or no change). 'mutations' lists every mutation that applies, so that random choice never loops.

Besides removing proof lines and adding literals, the mutations target the parts of DRAT that a checker can get
wrong: deletions, the order of lemmas, the RAT pivot (the first literal), and the empty clause at the end.
-}
module Fuzz.Mutation
  ( Step (..)
  , Proof
  , Mutation (..)
  , MutationKind (..)
  , allKinds
  , kindOf
  , applyMutation
  , mutations
  , renderProof
  , fromProofLines
  ) where

import qualified Data.ByteString.Char8 as B

import SAT.Dimacs (Literal, Operation (..), ProofLine (..))

data Step = Step
  { stepOperation :: Operation
  , stepLiterals  :: [Literal]
  } deriving (Eq, Show)

type Proof = [Step]

-- | Indices count proof steps and literals from 0.
data Mutation
  = RemoveLine !Int                -- ^ drop an added clause
  | AddLiteral !Int !Literal       -- ^ append a literal to an added clause
  | RemoveLiteral !Int !Int        -- ^ drop a literal of an added clause
  | FlipSign !Int !Int             -- ^ negate a literal of any step
  | DropDeletion !Int              -- ^ drop a deletion
  | SwapLemmas !Int !Int           -- ^ exchange two different added clauses
  | MovePivot !Int !Int            -- ^ exchange the first literal of an added clause with another one
  | TruncateBeforeEmpty !Int       -- ^ cut the proof this many steps before its first empty clause
  deriving (Eq, Show)

data MutationKind
  = KRemoveLine | KAddLiteral | KRemoveLiteral | KFlipSign | KDropDeletion | KSwapLemmas | KMovePivot
  | KTruncateBeforeEmpty
  deriving (Eq, Ord, Show, Enum, Bounded)

allKinds :: [MutationKind]
allKinds = [minBound .. maxBound]

kindOf :: Mutation -> MutationKind
kindOf m = case m of
  RemoveLine _          -> KRemoveLine
  AddLiteral _ _        -> KAddLiteral
  RemoveLiteral _ _     -> KRemoveLiteral
  FlipSign _ _          -> KFlipSign
  DropDeletion _        -> KDropDeletion
  SwapLemmas _ _        -> KSwapLemmas
  MovePivot _ _         -> KMovePivot
  TruncateBeforeEmpty _ -> KTruncateBeforeEmpty

-- | How many steps before the empty clause 'TruncateBeforeEmpty' may cut.
maxTruncation :: Int
maxTruncation = 2

isAddition :: Step -> Bool
isAddition s = stepOperation s == Add

-- | The element at an index, if there is one.
elementAt :: [a] -> Int -> Maybe a
elementAt xs i
  | i < 0     = Nothing
  | otherwise = case drop i xs of
      (x : _) -> Just x
      []      -> Nothing

stepAt :: Proof -> Int -> Maybe Step
stepAt = elementAt

replaceAt :: Int -> a -> [a] -> [a]
replaceAt i x xs = take i xs ++ [x] ++ drop (i + 1) xs

removeAt :: Int -> [a] -> [a]
removeAt i xs = take i xs ++ drop (i + 1) xs

validLiteralIndex :: Step -> Int -> Bool
validLiteralIndex s k = k >= 0 && k < length (stepLiterals s)

-- | Whether a literal may be added to a clause: not 0, not in it, and (unless tautologies are allowed) its complement
-- is not in it either.
canAdd :: Bool -> [Literal] -> Literal -> Bool
canAdd tautologies c l = l /= 0 && l `notElem` c && (tautologies || negate l `notElem` c)

-- | Apply a mutation; 'Nothing' if it does not apply or would not change the proof. The flag allows tautologies.
applyMutation :: Bool -> Mutation -> Proof -> Maybe Proof
applyMutation tautologies m p = case m of
  RemoveLine i -> do
    s <- stepAt p i
    ensure (isAddition s)
    Just (removeAt i p)
  AddLiteral i l -> do
    s <- stepAt p i
    ensure (isAddition s && canAdd tautologies (stepLiterals s) l)
    Just (replaceAt i s { stepLiterals = stepLiterals s ++ [l] } p)
  RemoveLiteral i k -> do
    s <- stepAt p i
    ensure (isAddition s && validLiteralIndex s k)
    Just (replaceAt i s { stepLiterals = removeAt k (stepLiterals s) } p)
  FlipSign i k -> do
    s <- stepAt p i
    let ls = stepLiterals s
    flipped <- negate <$> elementAt ls k
    ensure (tautologies || flipped `notElem` ls)
    Just (replaceAt i s { stepLiterals = replaceAt k flipped ls } p)
  DropDeletion i -> do
    s <- stepAt p i
    ensure (not (isAddition s))
    Just (removeAt i p)
  SwapLemmas i j -> do
    s <- stepAt p i
    t <- stepAt p j
    ensure (i < j && isAddition s && isAddition t && s /= t)
    Just (replaceAt j s (replaceAt i t p))
  MovePivot i k -> do
    s <- stepAt p i
    let ls = stepLiterals s
    pivot <- elementAt ls 0
    other <- elementAt ls k
    ensure (isAddition s && k > 0 && other /= pivot)
    Just (replaceAt i s { stepLiterals = replaceAt 0 other (replaceAt k pivot ls) } p)
  TruncateBeforeEmpty d -> do
    e <- firstEmpty p
    ensure (d >= 0 && d <= maxTruncation)
    Just (take (max 0 (e - d)) p)
  where
    ensure b = if b then Just () else Nothing

firstEmpty :: Proof -> Maybe Int
firstEmpty p = case [ i | (i, s) <- zip [0 ..] p, isAddition s, null (stepLiterals s) ] of
  (i : _) -> Just i
  []      -> Nothing

-- | All mutations of the given kind that apply to the proof, for literals over variables @1..numVars+1@ (one fresh
-- variable). Swaps are limited to lemmas at most 'maxSwapDistance' additions apart, to keep the list short.
mutations :: Bool -> Int -> MutationKind -> Proof -> [Mutation]
mutations tautologies numVars kind p = case kind of
  KRemoveLine          -> [ RemoveLine i | (i, _) <- additions ]
  KAddLiteral          -> [ AddLiteral i l | (i, s) <- additions, v <- [1 .. numVars + 1], l <- [v, negate v]
                                           , canAdd tautologies (stepLiterals s) l ]
  KRemoveLiteral       -> [ RemoveLiteral i k | (i, s) <- additions, k <- positions s ]
  KFlipSign            -> [ FlipSign i k | (i, s) <- indexed, (k, l) <- zip [0 ..] (stepLiterals s)
                                         , tautologies || negate l `notElem` stepLiterals s ]
  KDropDeletion        -> [ DropDeletion i | (i, s) <- indexed, not (isAddition s) ]
  KSwapLemmas          -> [ SwapLemmas i j | ((i, s) : later) <- tails' additions
                                           , (j, t) <- take maxSwapDistance later, s /= t ]
  KMovePivot           -> [ MovePivot i k | (i, s) <- additions, (k, l) <- drop 1 (zip [0 ..] (stepLiterals s))
                                          , Just l /= firstLiteral s ]
  KTruncateBeforeEmpty -> [ TruncateBeforeEmpty d | Just _ <- [firstEmpty p], d <- [0 .. maxTruncation] ]
  where
    indexed = zip [0 ..] p
    additions = filter (isAddition . snd) indexed
    positions s = [0 .. length (stepLiterals s) - 1]
    firstLiteral s = case stepLiterals s of
      (l : _) -> Just l
      []      -> Nothing
    tails' xs = case xs of
      [] -> []
      (_ : rest) -> xs : tails' rest

-- | How far apart two swapped lemmas may be, counted in additions.
maxSwapDistance :: Int
maxSwapDistance = 10

-- | The proof in DRAT text format, one step per line.
renderProof :: Proof -> B.ByteString
renderProof = B.unlines . map line
  where
    line (Step op ls) = B.unwords ([B.pack "d" | op == Delete] ++ map (B.pack . show) (ls ++ [0]))

fromProofLines :: [ProofLine] -> Proof
fromProofLines = map (\l -> Step (operation l) (clauseLiterals l))
