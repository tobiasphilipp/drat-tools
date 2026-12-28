-- | drat-checker: the tuned forward DRAT checker (two watched literals).
module Main (main) where

import DRAT.Checker (checkProof, describeVerdict, isVerified)
import SAT.CommandLine (CheckerInterface (..), Outcome (..), checkerMain)
import SAT.Dimacs (parseCNF, parseDRAT)

main :: IO ()
main = checkerMain CheckerInterface
  { usageArgs = "[--verbose] FORMULA.cnf PROOF.drat"
  , usageLines =
      [ "Checks that PROOF.drat is a DRAT refutation of FORMULA.cnf (forward checking, drat-trim semantics)."
      , "Exit code 0: s VERIFIED, 1: s NOT VERIFIED, 2: usage or parse error."
      , "--verbose, -v  print every proof step to standard error" ]
  , knownFlags = ["-v", "--verbose"]
  , runCheck = \_ logger cnfText proofText ->
      case (,) <$> labelled "formula: " (parseCNF cnfText) <*> labelled "proof: " (parseDRAT proofText) of
        Left err -> return (Left err)
        Right (formula, proof) -> do
          verdict <- checkProof logger formula proof
          return (Right (Outcome (isVerified verdict) (describeVerdict verdict)))
  }
  where
    labelled p = either (Left . (p ++)) Right
