module Main (main) where

import Test.Hspec
import Test.QuickCheck (generate)

import Syntax.Syntax
import Semantics.State
import Semantics.CostModel
import Semantics.Interpreter
import PBT.Shrinker
import PBT.Adversarial

import Data.Aeson (eitherDecode)
import qualified Data.ByteString.Lazy.Char8 as BL
import Analysis.Calibration (Observation(..))
import Analysis.Trend (Trend(..))
import Analysis.Orchestrator (AnalysisReport(..), Verdict(..))
import Report.Json
import Report.Verdict (verdictLabel)

divisionStmt :: Stmt
divisionStmt =
  While (Le (Var "m") (Var "r"))
    (Seq (Assign "r" (Sub (Var "r") (Var "m")))
         (Assign "q" (Add (Var "q") (Num 1))))

halvingStmt :: Stmt
halvingStmt =
  While (Gt (Var "m") (Num 1))
    (Assign "m" (Div (Var "m") (Num 2)))

main :: IO ()
main = hspec $ do
  describe "Semantics.Interpreter (alignment with Lean)" $ do
    it "computes the exact cost 11 * (n / m) + 3 for Division" $ do
      let n = 23
          m = 4
          st0 = fromVars [("n", n), ("m", m), ("r", n), ("q", 0)]
          res = evalStmt unitModel 10000 divisionStmt st0
      fmap finalCost res `shouldBe` Right (11 * (n `quot` m) + 3)
      fmap (getVar "q" . finalState) res `shouldBe` Right (n `quot` m)
      fmap (getVar "r" . finalState) res `shouldBe` Right (n `rem` m)

    it "computes the exact cost 7 * floor(log2 n) + 3 for Halving" $ do
      let n = 64
          st0 = fromVars [("m", n)]
          res = evalStmt unitModel 10000 halvingStmt st0
      fmap finalCost res `shouldBe` Right (7 * 6 + 3)

    it "immediately stops when the budget K is exceeded" $ do
      let st0 = fromVars [("n", 100), ("m", 1), ("r", 100), ("q", 0)]
          res = evalStmt unitModel 50 divisionStmt st0
      res `shouldBe` Left (BudgetExceeded 51)
    
    it "hill climbing finds the worst case, m = 1, in the division, while the shrinker preserves support" $ do
      let spec = Spec "division" "n"
                   [ GenAssign "n" (Var "n")
                   , GenChoose "m" (Num 1) (Add (Var "n") (Num 1))
                   , GenAssign "r" (Var "n")
                   , GenAssign "q" (Num 0)
                   ] Lin (Just (11.0, 3))
          prog = Program spec divisionStmt
      case transferSeed spec 32 (fromVars [("m", 20)]) of
        Nothing -> expectationFailure "transferSeed returned Nothing"
        Just (st0, env0) -> do
          res <- generate $
            hillClimbProg unitModel 10000 prog 32 env0 30 (st0, 11 * (32 `quot` 20) + 3)
          case res of
            Right (worstSt, worstCost) -> do
              getVar "m" worstSt `shouldBe` 1
              worstCost `shouldBe` 11 * 32 + 3
              let ce = shrinkCounterexample spec 3
                         (\nVal s -> case evalStmt unitModel 10000 divisionStmt s of
                                       Right r | finalCost r > 11 * nVal -> Just (finalCost r)
                                       _ -> Nothing)
                         (Counterexample 32 worstSt worstCost)
              ceSize ce `shouldBe` 3
              getVar "m" (ceState ce) `shouldBe` 1
            Left err -> expectationFailure (show err)
  describe "Report.Json (DTO serialization)" $ do
    it "decodes a minimal VerifyRequest JSON with optional fields omitted" $ do
      let raw = BL.pack "{\"source\":\"program test\\n\",\"samples\":25}"
      case eitherDecode raw :: Either String VerifyRequest of
        Left err -> expectationFailure err
        Right req -> do
          reqSource req   `shouldBe` "program test\n"
          reqSamples req  `shouldBe` Just 25
          reqAdvSteps req `shouldBe` Nothing
          reqSlack req    `shouldBe` Nothing
          reqNMax req     `shouldBe` Nothing

    it "round-trips VerifyResponse for a BoundViolated report" $ do
      let ce  = Counterexample 4 (fromVars [("n", 4), ("m", 1), ("r", 4)]) 47
          rep = AnalysisReport
                  { repProgramName  = "division"
                  , repAnnotated    = Lin
                  , repConstant     = 11.0
                  , repN0           = 4
                  , repCalibrated   = False
                  , repObservations = [Observation 2 25 12.5]
                  , repTrend        = TooFewPoints
                  , repVerdict      = BoundViolated 11.0 4 ce
                  }
          encoded = encodeReport rep
      case eitherDecode encoded :: Either String VerifyResponse of
        Left err -> expectationFailure err
        Right res -> do
          resOk res          `shouldBe` True
          resExitCode res    `shouldBe` 1
          resVerdict res     `shouldBe` verdictLabel (BoundViolated 11.0 4 ce)
          resProgramName res `shouldBe` "division"
          resAnnotation res  `shouldBe` "O(Lin)"
          resCalibrated res  `shouldBe` False
          fmap dtoCeSize (resWitness res) `shouldBe` Just 4
          fmap dtoCeCost (resWitness res) `shouldBe` Just 47

    it "encodes input errors with ok=false and exitCode=4" $ do
      case eitherDecode (encodeError 4 "bad input") :: Either String VerifyResponse of
        Left err -> expectationFailure err
        Right res -> do
          resOk res       `shouldBe` False
          resExitCode res `shouldBe` 4
          resMessage res  `shouldBe` "bad input"