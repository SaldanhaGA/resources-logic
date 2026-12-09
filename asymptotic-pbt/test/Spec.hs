module Main (main) where

import Test.Hspec
import Syntax.Syntax
import Semantics.State
import Semantics.CostModel
import Semantics.Interpreter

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
      res `shouldBe` Left (BudgetExceeded 58)
