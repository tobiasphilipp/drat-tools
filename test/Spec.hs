module Main (main) where

import Control.Monad (unless)
import qualified Data.ByteString.Char8 as B
import System.Exit (exitFailure)
import Test.HUnit

import qualified DRATSpec
import qualified FuzzSpec
import SAT.Dimacs (Formula (..), parseCNF)

main :: IO ()
main = do
  dratTests <- DRATSpec.tests
  fuzzTests <- FuzzSpec.tests
  result <- runTestTT (TestList [parserTests, dratTests, fuzzTests])
  unless (errors result == 0 && failures result == 0) exitFailure

isLeft' :: Either a b -> Bool
isLeft' = either (const True) (const False)

parserTests :: Test
parserTests = "CNF parser" ~: TestList
  [ "clauses may span lines, comments are skipped" ~:
      fmap formulaClauses (parseCNF (B.pack "c x\np cnf 3 2\n1 2\n 0 -3\nc y\n 0\n")) ~?= Right [[1, 2], [-3]]
  , "repeated literals are dropped, the first literal stays first" ~:
      fmap formulaClauses (parseCNF (B.pack "p cnf 3 1\n2 1 2 0\n")) ~?= Right [[2, 1]]
  , "missing header" ~: isLeft' (parseCNF (B.pack "1 2 0\n")) ~?= True
  , "unterminated clause" ~: isLeft' (parseCNF (B.pack "p cnf 2 1\n1 2\n")) ~?= True
  , "not a number" ~: isLeft' (parseCNF (B.pack "p cnf 2 1\n1 x 0\n")) ~?= True
  ]
