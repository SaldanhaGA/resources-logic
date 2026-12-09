module Semantics.Interpreter
  ( EvalError(..)
  , EvalResult(..)
  , aval
  , bval
  , tacost
  , tbcost
  , evalStmt
  , runProgram
  ) where

import Syntax.Syntax
import Semantics.State
import Semantics.CostModel

data EvalError
  = BudgetExceeded Int
  | DivisionByZero
  deriving (Eq, Show)

data EvalResult = EvalResult
  { finalCost  :: Int
  , finalState :: State
  } deriving (Eq, Show)

toNat :: Int -> Int
toNat x = max 0 x

aval :: AExp -> State -> Either EvalError Int
aval (Num n) _             = Right n
aval (Var x) st            = Right (getVar x st)
aval (ArrAccess x a) st    = do
  idx <- aval a st
  Right (getArr x idx st)
aval (Add a1 a2) st        = (+) <$> aval a1 st <*> aval a2 st
aval (Sub a1 a2) st        = (-) <$> aval a1 st <*> aval a2 st
aval (Mul a1 a2) st        = (*) <$> aval a1 st <*> aval a2 st
aval (Div a1 a2) st        = do
  v1 <- aval a1 st
  v2 <- aval a2 st
  if v2 == 0
    then Left DivisionByZero
    else Right (v1 `quot` v2)
aval (Pow a1 a2) st        = do
  v1 <- aval a1 st
  v2 <- aval a2 st
  Right (v1 ^ toNat v2)
aval (Sum x lo hi body) st = do
  vLo <- aval lo st
  vHi <- aval hi st
  let count = toNat (vHi + 1 - vLo)
  sumAux vLo count 0
  where
    sumAux _ 0 acc = Right acc
    sumAux curr k acc = do
      v <- aval body (setVar x curr st)
      sumAux (curr + 1) (k - 1) (acc + v)

bval :: BExp -> State -> Either EvalError Bool
bval BTrue _        = Right True
bval BFalse _       = Right False
bval (Eq a1 a2) st  = (==) <$> aval a1 st <*> aval a2 st
bval (Ne a1 a2) st  = (/=) <$> aval a1 st <*> aval a2 st
bval (Lt a1 a2) st  = (<)  <$> aval a1 st <*> aval a2 st
bval (Gt a1 a2) st  = (>)  <$> aval a1 st <*> aval a2 st
bval (Le a1 a2) st  = (<=) <$> aval a1 st <*> aval a2 st
bval (Ge a1 a2) st  = (>=) <$> aval a1 st <*> aval a2 st
bval (Not b) st     = not  <$> bval b st
bval (And b1 b2) st = do
  v1 <- bval b1 st
  if not v1 then Right False else bval b2 st
bval (Or b1 b2) st  = do
  v1 <- bval b1 st
  if v1 then Right True else bval b2 st

tacost :: CostModel -> AExp -> State -> Either EvalError Int
tacost cm (Num _) _             = Right (cst cm)
tacost cm (Var _) _             = Right (var cm)
tacost cm (ArrAccess _ a) st    = (+ array cm) <$> tacost cm a st
tacost cm (Add a1 a2) st        = (\c1 c2 -> c1 + c2 + add cm) <$> tacost cm a1 st <*> tacost cm a2 st
tacost cm (Sub a1 a2) st        = (\c1 c2 -> c1 + c2 + sub cm) <$> tacost cm a1 st <*> tacost cm a2 st
tacost cm (Mul a1 a2) st        = (\c1 c2 -> c1 + c2 + mul cm) <$> tacost cm a1 st <*> tacost cm a2 st
tacost cm (Div a1 a2) st        = (\c1 c2 -> c1 + c2 + divCost cm) <$> tacost cm a1 st <*> tacost cm a2 st
tacost cm (Pow a1 a2) st        = (\c1 c2 -> c1 + c2 + pow cm) <$> tacost cm a1 st <*> tacost cm a2 st
tacost cm (Sum _ lo hi body) st = do
  vLo <- aval lo st
  vHi <- aval hi st
  cBody <- tacost cm body st
  Right (toNat (vHi - vLo) * cBody)

tbcost :: CostModel -> BExp -> State -> Either EvalError Int
tbcost cm BTrue _        = Right (bool cm)
tbcost cm BFalse _       = Right (bool cm)
tbcost cm (Eq a1 a2) st  = (\c1 c2 -> c1 + c2 + eq cm) <$> tacost cm a1 st <*> tacost cm a2 st
tbcost cm (Ne a1 a2) st  = (\c1 c2 -> c1 + c2 + ne cm) <$> tacost cm a1 st <*> tacost cm a2 st
tbcost cm (Lt a1 a2) st  = (\c1 c2 -> c1 + c2 + lt cm) <$> tacost cm a1 st <*> tacost cm a2 st
tbcost cm (Gt a1 a2) st  = (\c1 c2 -> c1 + c2 + gt cm) <$> tacost cm a1 st <*> tacost cm a2 st
tbcost cm (Le a1 a2) st  = (\c1 c2 -> c1 + c2 + le cm) <$> tacost cm a1 st <*> tacost cm a2 st
tbcost cm (Ge a1 a2) st  = (\c1 c2 -> c1 + c2 + ge cm) <$> tacost cm a1 st <*> tacost cm a2 st
tbcost cm (Not b) st     = (+ neg cm) <$> tbcost cm b st
tbcost cm (And b1 b2) st = (\c1 c2 -> c1 + c2 + andCost cm) <$> tbcost cm b1 st <*> tbcost cm b2 st
tbcost cm (Or b1 b2) st  = (\c1 c2 -> c1 + c2 + orCost cm) <$> tbcost cm b1 st <*> tbcost cm b2 st

addCost :: Int -> Int -> Int -> Either EvalError Int
addCost cap acc delta =
  let total = acc + delta
  in if total > cap then Left (BudgetExceeded total) else Right total

evalStmt :: CostModel -> Int -> Stmt -> State -> Either EvalError EvalResult
evalStmt cm cap stmt st0 = go stmt st0 0
  where
    go Skip st acc = do
      acc' <- addCost cap acc (skip cm)
      Right (EvalResult acc' st)

    go (Assign x a) st acc = do
      ca <- tacost cm a st
      acc' <- addCost cap acc (ca + assignV cm)
      val <- aval a st
      Right (EvalResult acc' (setVar x val st))

    go (ArrAssign x a1 a2) st acc = do
      ca1 <- tacost cm a1 st
      ca2 <- tacost cm a2 st
      acc' <- addCost cap acc (ca1 + ca2 + assignA cm)
      idx <- aval a1 st
      val <- aval a2 st
      Right (EvalResult acc' (setArr x idx val st))

    go (Seq s1 s2) st acc = do
      EvalResult acc1 st1 <- go s1 st acc
      go s2 st1 acc1

    go (If cond thn els) st acc = do
      cb <- tbcost cm cond st
      acc' <- addCost cap acc cb
      b <- bval cond st
      if b
        then go thn st acc'
        else go els st acc'

    go loop@(While cond body) st acc = do
      cb <- tbcost cm cond st
      acc' <- addCost cap acc cb
      b <- bval cond st
      if b
        then do
          EvalResult acc'' st' <- go body st acc'
          go loop st' acc''
        else Right (EvalResult acc' st)

runProgram :: CostModel -> Int -> Program -> State -> Either EvalError EvalResult
runProgram cm cap prog = evalStmt cm cap (progBody prog)