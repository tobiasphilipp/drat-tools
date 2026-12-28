{-# LANGUAGE OverloadedStrings #-}
-- | Tests of the DRAT parser, the tuned checker (drat-checker) and the extracted checker (drat-verified).
module DRATSpec (tests) where

import qualified Data.ByteString.Char8 as B
import Test.HUnit

import qualified DRAT.Checker as Tuned
import qualified DRAT.Verified as Verified
import SAT.Dimacs (Operation (..), ProofLine (..), parseDRAT)

tests :: IO Test
tests = do
  files <- fileTests
  return ("DRAT" ~: TestList [parserTests, tunedTests, verifiedTests, files])

parserTests :: Test
parserTests = "DRAT parser" ~: TestList
  [ "steps, comments and line numbers" ~:
      fmap (map (\l -> (lineNumber l, operation l, clauseLiterals l))) (parseDRAT "c x\n1 2 0\n\nd 2 1 0\n0\n")
        ~?= Right [(2, Add, [1, 2]), (4, Delete, [2, 1]), (5, Add, [])]
  , "repeated literals are dropped, the first stays first" ~:
      fmap (map clauseLiterals) (parseDRAT "-3 1 -3 1 0\n") ~?= Right [[-3, 1]]
  , "missing 0" ~: isLeft (parseDRAT "1 2\n") ~? "accepted a line without 0"
  , "0 inside a line" ~: isLeft (parseDRAT "1 0 2 0\n") ~? "accepted two clauses on one line"
  , "not a number" ~: isLeft (parseDRAT "1 x 0\n") ~? "accepted a word"
  , "binary DRAT" ~: isLeft (parseDRAT "a\x02\x04\0") ~? "accepted binary DRAT"
  ]
  where
    isLeft = either (const True) (const False)

-- | Four clauses over two variables: unsatisfiable, not refuted by unit propagation.
full2 :: B.ByteString
full2 = "p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n"

-- | Satisfiable; @1 0@ is neither an AT nor RAT w.r.t. it.
twoClauses :: B.ByteString
twoClauses = "p cnf 2 2\n1 2 0\n-1 -2 0\n"

tuned :: B.ByteString -> B.ByteString -> Either String Tuned.Verdict
tuned = Tuned.verifyBytes

tunedTests :: Test
tunedTests = "drat-checker" ~: TestList
  [ "AT lemma, conflict after it" ~: tuned full2 "1 0\n0\n" ~?= Right (Tuned.Verified (Tuned.ConflictAfterLine 1))
  , "formula refuted by unit propagation" ~:
      tuned "p cnf 1 2\n1 0\n-1 0\n" "" ~?= Right (Tuned.Verified Tuned.FormulaRefutedByUP)
  , "empty proof" ~: tuned full2 "" ~?= Right (Tuned.NotVerified Tuned.ProofEndsWithoutConflict)
  , "lemma that is neither AT nor RAT" ~: rejectedAt (tuned twoClauses "1 0\n") 1
  , "empty clause that is not an AT" ~: rejectedAt (tuned full2 "0\n") 1
  , "RAT upon a fresh variable, then RAT with a tautological resolvent" ~:
      tuned "p cnf 2 2\n1 2 0\n-1 -2 0\n" "3 1 0\n-3 -1 0\n" ~?=
        Right (Tuned.NotVerified Tuned.ProofEndsWithoutConflict)
  , "RAT upon a literal that is false at the top level" ~:
      rejectedAt (tuned "p cnf 3 2\n-1 0\n2 3 0\n" "1 2 0\n") 1
  , "deleting a unit clause has no effect" ~:
      rejectedAt (tuned "p cnf 2 2\n1 0\n-1 2 0\n" "d 1 0\nd -1 2 0\n-2 0\n") 3
  , "deletion compares clauses as sets" ~:
      rejectedAt (tuned "p cnf 4 4\n1 2 0\n-1 3 0\n-2 3 0\n-3 -4 0\n" "d 2 1 0\n3 0\n") 2
  , "a deleted clause is no RAT candidate" ~:
      tuned twoClauses "d -1 -2 0\n1 0\n" ~?= Right (Tuned.NotVerified Tuned.ProofEndsWithoutConflict)
  , "a clause added later is no RAT candidate" ~: rejectedAt (tuned "p cnf 3 1\n1 2 0\n" "1 0\n-1 3 0\n") 2
  , "RAT only upon the first literal (drat-trim would also try 3)" ~:
      rejectedAt (tuned "p cnf 3 1\n-1 2 0\n" "1 3 0\n") 1
  , "the same lemma with the pivot first" ~:
      fmap lineOf (tuned "p cnf 3 1\n-1 2 0\n" "3 1 0\n") ~?= Right Nothing
  , "variables beyond the header" ~:
      tuned full2 "7 1 0\n-7 1 0\n1 0\n0\n" ~?= Right (Tuned.Verified (Tuned.ConflictAfterLine 3))
    -- regressions: a checker with these bugs accepts the first case (satisfiable formula) and crashes on the others
  , "regression: the first lemma is not active from the start" ~:
      rejectedAt (tuned "p cnf 2 2\n-1 0\n-2 0\n" "1 2 0\n0\n") 1
  , "regression: RAT check in a proof with the empty clause" ~:
      tuned "p cnf 4 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n" "1 2 0\n3 4 0\n1 0\n0\n" ~?=
        Right (Tuned.Verified (Tuned.ConflictAfterLine 3))
  , "regression: a variable beyond the header" ~:
      tuned full2 "3 4 0\n1 0\n0\n" ~?= Right (Tuned.Verified (Tuned.ConflictAfterLine 2))
  , "regression: refutation without an explicit empty clause" ~:
      tuned full2 "1 0\n" ~?= Right (Tuned.Verified (Tuned.ConflictAfterLine 1))
  ]
  where
    rejectedAt r n = fmap lineOf r ~?= Right (Just (n :: Int))
    lineOf (Tuned.NotVerified (Tuned.StepRejected n _)) = Just n
    lineOf _ = Nothing

verifiedTests :: Test
verifiedTests = "drat-verified" ~: TestList
  [ "refutation with the empty clause" ~: Verified.verifyBytes full2 "1 0\n0\n" ~?= Right True
  , "the empty clause must be added" ~: Verified.verifyBytes full2 "1 0\n" ~?= Right False
  , "lemma that is neither AT nor RAT" ~: Verified.verifyBytes twoClauses "1 0\n0\n" ~?= Right False
  , "RAT upon a fresh variable" ~: Verified.verifyBytes full2 "3 1 0\n-3 -1 0\n1 0\n0\n" ~?= Right True
  , "a deleted unit clause is gone (specified semantics)" ~:
      Verified.verifyBytes "p cnf 1 2\n1 0\n-1 0\n" "d 1 0\n0\n" ~?= Right False
  , "deletion with the literals in another order takes effect" ~:
      Verified.verifyBytes deletionFormula "d 2 1 0\n0\n" ~?= Right False
  , "deletion in the same order" ~: Verified.verifyBytes deletionFormula "d 1 2 0\n0\n" ~?= Right False
  , "no deletion" ~: Verified.verifyBytes deletionFormula "0\n" ~?= Right True
  , "a satisfiable formula with a refutation of a broken checker" ~:
      Verified.verifyBytes "p cnf 2 2\n-1 0\n-2 0\n" "1 2 0\n0\n" ~?= Right False
  ]
  where
    -- refuted by unit propagation only with the clause (1 2)
    deletionFormula = "p cnf 4 5\n1 2 0\n-1 3 0\n-3 0\n-2 4 0\n-4 0\n"

fileTests :: IO Test
fileTests = do
  cnf <- B.readFile "data/drat/manthey-w18-b7.cnf"
  drat <- B.readFile "data/drat/manthey-w18-b7.drat"
  c1 <- B.readFile "data/drat/first-lemma.cnf"
  p1 <- B.readFile "data/drat/first-lemma.drat"
  return $ "example files" ~: TestList
    [ "manthey-w18-b7 (6916 deletions)" ~: fmap Tuned.isVerified (tuned cnf drat) ~?= Right True
    , "first-lemma (satisfiable)" ~: fmap Tuned.isVerified (tuned c1 p1) ~?= Right False
    ]
