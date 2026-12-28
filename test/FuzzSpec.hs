-- | Properties of the mutations and the formula generator of the fuzzer.
module FuzzSpec (tests) where

import Data.List (nub)
import System.Random (mkStdGen)
import Test.HUnit
import Test.QuickCheck

import Fuzz.Generator (FormulaShape (..), defaultShape, randomFormula)
import Fuzz.Mutation
import SAT.Dimacs (Operation (..), parseDRAT)

numVars :: Int
numVars = 5

-- | Small proofs: mostly additions, clauses with distinct literals over 'numVars' variables, sometimes empty.
genProof :: Gen Proof
genProof = listOf (Step <$> frequency [(4, pure Add), (1, pure Delete)] <*> genClause)
  where
    genClause = do
      vs <- sublistOf [1 .. numVars]
      mapM (\v -> elements [v, negate v]) vs >>= shuffle

forAllMutations :: Bool -> (Proof -> Mutation -> Proof -> Property) -> Property
forAllMutations taut prop = forAll genProof $ \p ->
  conjoin [ maybe (counterexample (show m ++ " does not apply") False) (prop p m) (applyMutation taut m p)
          | k <- allKinds, m <- mutations taut numVars k p ]

-- | Every listed mutation applies, changes the proof, keeps the clauses free of repeated literals and 0, and
-- the mutated proof survives printing and parsing.
prop_mutationsValid :: Property
prop_mutationsValid = forAllMutations False $ \p m p' ->
  counterexample (show m) $
    p' /= p
      .&&. all (\s -> nub (stepLiterals s) == stepLiterals s && 0 `notElem` stepLiterals s) p'
      .&&. fmap fromProofLines (parseDRAT (renderProof p')) === Right p'

prop_mutationsChangeWithTautologies :: Property
prop_mutationsChangeWithTautologies = forAllMutations True $ \p m p' -> counterexample (show m) (p' /= p)

-- | Each kind is offered whenever a proof has the lines it needs.
prop_kindsOffered :: Property
prop_kindsOffered = forAll genProof $ \p ->
  let offered k = not (null (mutations False numVars k p))
      adds = [ s | s <- p, stepOperation s == Add ]
  in conjoin
       [ offered KRemoveLine === not (null adds)
       , offered KDropDeletion === any ((== Delete) . stepOperation) p
       , offered KTruncateBeforeEmpty === any (null . stepLiterals) adds ]

prop_formulaShape :: Int -> Property
prop_formulaShape seed =
  let ((nv, cls), _) = randomFormula defaultShape (mkStdGen seed)
      ratio = fromIntegral (length cls) / fromIntegral nv :: Double
  in conjoin
       [ property (nv >= minVars defaultShape && nv <= maxVars defaultShape)
       , property (ratio >= minRatio defaultShape - 0.1 && ratio <= maxRatio defaultShape + 0.1)
       , property (all (\c -> length c `elem` [2, 3] && length (nub (map abs c)) == length c) cls)
       , property (all (all (\l -> l /= 0 && abs l <= nv)) cls)
       , randomFormula defaultShape (mkStdGen seed) `sameFormula` (nv, cls) ]
  where
    sameFormula ((nv, cls), _) x = (nv, cls) === x

tests :: IO Test
tests = do
  rs <- mapM (\(name, p) -> (,) name <$> quickCheckWithResult stdArgs { chatty = False } p)
          [ ("mutations are valid and change the proof", prop_mutationsValid)
          , ("mutations change the proof, tautologies allowed", prop_mutationsChangeWithTautologies)
          , ("mutation kinds are offered", prop_kindsOffered)
          , ("random formulas have the requested shape", property prop_formulaShape) ]
  return ("fuzzer" ~: TestList [ name ~: assertBool (output r) (isSuccess r) | (name, r) <- rs ])
