{- |
Module      : DRAT.Verified
Description : Driver for the DRAT checker extracted from Rocq
Copyright   : (c) Tobias Philipp and Walter Forkel, 2017
License     : BSD-3-Clause
Maintainer  : Tobias Philipp
Stability   : experimental

Runs @check_a_rat_refutation@ of DRATChecker.v, extracted to "DRAT.Verified.Extracted". Its theorem
@check_rat_implies_unsat@ says: if it returns true for a formula and a labeled clause list, the formula is
unsatisfiable. The trusted part is therefore the extraction, GHC, the parser in "SAT.Dimacs" and 'toRocqFormula'.
The proof is not trusted: the theorem holds for every labeled clause list.

The Rocq semantics: every added clause must be an AT or RAT upon its first literal w.r.t. the formula before it, a
deletion removes every copy of the clause that is equal to it as a list, and the proof is accepted if all additions
pass and the empty clause is in the final formula. Since deletions compare lists, 'toRocqProof' replaces a deletion by
one deletion for each literal order in which a clause with these literals occurred before (in the formula or as an
addition). This only changes which clauses are deleted, so the theorem still applies, and it makes deletion compare
clauses as sets, as in drat-trim.
-}
module DRAT.Verified
  ( checkRefutation
  , toRocqFormula
  , toRocqProof
  , verifyBytes
  ) where

import qualified Data.ByteString.Char8 as B
import Data.List (sort)
import qualified Data.Map.Strict as Map

import qualified DRAT.Verified.Extracted as X
import SAT.Dimacs (Formula (..), Literal, Operation (..), ProofLine (..), parseCNF, parseDRAT)

toRocqLiteral :: Literal -> X.Literal
toRocqLiteral l
  | l > 0     = X.Litp l
  | otherwise = X.Litn (negate l)

-- | The formula as a Rocq formula: the same clauses in the same order.
toRocqFormula :: Formula -> X.Formula
toRocqFormula = map (map toRocqLiteral) . formulaClauses

-- | The proof as a Rocq labeled clause list (last step first), with deletions expanded to all literal orders of the
-- clause seen before.
toRocqProof :: Formula -> [ProofLine] -> X.Labeled_clause_list
toRocqProof f proof = concat (snd (foldl' step (initialOrders, []) proof))  -- last step first
  where
    initialOrders = foldl' (flip remember) Map.empty (formulaClauses f)
    step (orders, acc) l = case operation l of
      Add    -> (remember (clauseLiterals l) orders, [(X.Add, rocq (clauseLiterals l))] : acc)
      Delete -> (orders, [ (X.Del, rocq c) | c <- Map.findWithDefault [clauseLiterals l] (key l) orders ] : acc)
    key = sort . clauseLiterals
    rocq = map toRocqLiteral

-- | Record the literal order of a clause under its sorted literals.
remember :: [Literal] -> Map.Map [Literal] [[Literal]] -> Map.Map [Literal] [[Literal]]
remember c = Map.alter (Just . maybe [c] (\cs -> if c `elem` cs then cs else c : cs)) (sort c)

-- | Run the extracted checker.
checkRefutation :: Formula -> [ProofLine] -> Bool
checkRefutation f proof = X.check_a_rat_refutation (toRocqFormula f) (toRocqProof f proof)

-- | Parse and check; @Left@ is a parse error.
verifyBytes :: B.ByteString -> B.ByteString -> Either String Bool
verifyBytes cnf drat = do
  f <- either (Left . ("formula: " ++)) Right (parseCNF cnf)
  p <- either (Left . ("proof: " ++)) Right (parseDRAT drat)
  return (checkRefutation f p)
