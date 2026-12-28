-- | drat-verified: the DRAT checker extracted from the Rocq proof in DRATChecker.v.
module Main (main) where

import DRAT.Verified (verifyBytes)
import SAT.CommandLine (CheckerInterface (..), Outcome (..), checkerMain)

main :: IO ()
main = checkerMain CheckerInterface
  { usageArgs = "FORMULA.cnf PROOF.drat"
  , usageLines =
      [ "Checks that PROOF.drat is a DRAT refutation of FORMULA.cnf with the checker extracted from Rocq"
      , "(specified semantics: deletions of unit clauses take effect, the empty clause must be added)."
      , "It is slow (lists, Peano-style variable comparison) and meant for small proofs."
      , "Exit code 0: s VERIFIED, 1: s NOT VERIFIED, 2: usage or parse error." ]
  , knownFlags = []
  , runCheck = \_ _ cnfText proofText -> return (outcome <$> verifyBytes cnfText proofText)
  }
  where
    outcome True = Outcome True "check_a_rat_refutation returns true, so the formula is unsatisfiable"
    outcome False = Outcome False "check_a_rat_refutation returns false"
