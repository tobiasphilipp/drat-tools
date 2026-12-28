{- |
Module      : Fuzz.Generator
Description : Random formulas and random mutations for the fuzzer
Copyright   : (c) Elias Werner and Tobias Philipp, 2017
License     : BSD-3-Clause
Maintainer  : Tobias Philipp
Stability   : experimental

A small random k-CNF generator. All randomness comes from one seeded 'StdGen', so a run is reproducible from its seed.
-}
module Fuzz.Generator
  ( FormulaShape (..)
  , defaultShape
  , randomFormula
  , randomMutation
  , renderFormula
  ) where

import qualified Data.ByteString.Char8 as B
import System.Random (RandomGen, uniformR)

import Fuzz.Mutation (Mutation, MutationKind, Proof, mutations)
import SAT.Dimacs (Literal)

data FormulaShape = FormulaShape
  { minVars     :: Int
  , maxVars     :: Int
  , minRatio    :: Double   -- ^ clauses per variable
  , maxRatio    :: Double
  , binaryShare :: Double   -- ^ probability that a clause has two literals instead of three
  } deriving (Show)

-- | Around the satisfiability threshold of random 3-CNF (about 4.27), so that roughly half of the formulas are
-- unsatisfiable and the proofs stay short.
defaultShape :: FormulaShape
defaultShape = FormulaShape { minVars = 8, maxVars = 30, minRatio = 4.0, maxRatio = 6.0, binaryShare = 0.1 }

-- | A random formula: the number of variables and the clauses, each with distinct variables.
randomFormula :: RandomGen g => FormulaShape -> g -> ((Int, [[Literal]]), g)
randomFormula shape g0 =
  let (nv, g1) = uniformR (minVars shape, maxVars shape) g0
      (ratio, g2) = uniformR (minRatio shape, maxRatio shape) g1
      nc = round (ratio * fromIntegral nv) :: Int
      (cls, g3) = times nc (randomClause nv) g2
  in ((nv, cls), g3)
  where
    randomClause nv g =
      let (r, g') = uniformR (0, 1 :: Double) g
          k = if r < binaryShare shape then 2 else 3
      in distinctLiterals nv (min k nv) [] g'

distinctLiterals :: RandomGen g => Int -> Int -> [Literal] -> g -> ([Literal], g)
distinctLiterals nv k acc g
  | length acc == k = (acc, g)
  | otherwise =
      let (v, g1) = uniformR (1, nv) g
          (positive, g2) = uniformR (False, True) g1
          l = if positive then v else negate v
      in if v `elem` map abs acc then distinctLiterals nv k acc g2 else distinctLiterals nv k (l : acc) g2

times :: RandomGen g => Int -> (g -> (a, g)) -> g -> ([a], g)
times n f g
  | n <= 0 = ([], g)
  | otherwise = let (x, g1) = f g
                    (xs, g2) = times (n - 1) f g1
                in (x : xs, g2)

-- | Pick one of the kinds that apply, uniformly, then one of its mutations, uniformly. 'Nothing' if none applies.
randomMutation :: RandomGen g => Bool -> Int -> [MutationKind] -> Proof -> g -> (Maybe Mutation, g)
randomMutation tautologies numVars kinds p g0 =
  case [ ms | k <- kinds, let ms = mutations tautologies numVars k p, not (null ms) ] of
    [] -> (Nothing, g0)
    groups -> case pick groups g0 of
      (Just ms, g1) -> pick ms g1
      (Nothing, g1) -> (Nothing, g1)

-- | A uniformly chosen element; 'Nothing' for the empty list.
pick :: RandomGen g => [a] -> g -> (Maybe a, g)
pick [] g = (Nothing, g)
pick xs g =
  let (i, g') = uniformR (0, length xs - 1) g
  in (case drop i xs of
        (x : _) -> Just x
        []      -> Nothing, g')

renderFormula :: Int -> [[Literal]] -> B.ByteString
renderFormula nv cls =
  B.unlines (B.pack ("p cnf " ++ show nv ++ " " ++ show (length cls))
             : [ B.unwords (map (B.pack . show) (c ++ [0])) | c <- cls ])
