module PBT.Adversarial
  ( hillClimbProg
  , transferSeed
  ) where

import qualified Data.Map.Strict as Map
import Test.QuickCheck (Gen, chooseInt, elements, vectorOf)

import Syntax.Syntax
import Semantics.State
import Semantics.CostModel (CostModel)
import Semantics.Interpreter (aval, evalStmt, EvalError(..), EvalResult(..))
import PBT.Generator

mutateOnce :: Spec -> Int -> SupportEnv -> State -> Gen State
mutateOnce spec nVal env st = do
  let freeVars = [ (v, dom) | (v, dom) <- Map.toList env, not (isFixed dom) ]
  if null freeVars
    then pure st
    else do
      (v, dom) <- elements freeVars
      cand <- mutateDom v dom
      pure $ case rebuild cand of
        Just (st', env') | inSupport env' st' -> st'
        _ -> st
  where
    isFixed (FixedVar _) = True
    isFixed _            = False

    rebuild s = go (inputGens spec) (setVar (sizeParam spec) nVal s) Map.empty
      where
        go [] acc e = Just (acc, e)
        go (GenAssign x expr : gs) acc e =
          case aval expr acc of
            Right val -> go gs (setVar x val acc) (Map.insert x (FixedVar val) e)
            Left _    -> Nothing
        go (GenChoose x loE hiE : gs) acc e =
          case (aval loE acc, aval hiE acc) of
            (Right lo, Right hi) | lo <= hi ->
              let cur = max lo (min hi (getVar x acc))
              in go gs (setVar x cur acc) (Map.insert x (RangeVar lo hi) e)
            _ -> Nothing
        go (GenArray a lenE loE hiE : gs) acc e =
          case (aval lenE acc, aval loE acc, aval hiE acc) of
            (Right len, Right lo, Right hi) | len >= 0 && lo <= hi ->
              let acc' = foldr (\i s' ->
                           let cur = max lo (min hi (getArr a i s'))
                           in setArr a i cur s') acc [0 .. len - 1]
              in go gs acc' (Map.insert a (RangeArr len lo hi) e)
            _ -> Nothing

    mutateDom _ (FixedVar _) = pure st
    mutateDom v (RangeVar lo hi) = do
      let cur = getVar v st
      delta <- elements [-1, 1, -2, 2, (hi - lo) `quot` 2, -((hi - lo) `quot` 2)]
      choice <- elements [lo, hi, max lo (min hi (cur + delta))]
      pure (setVar v choice st)

    mutateDom arrName (RangeArr len lo hi)
      | len <= 0  = pure st
      | otherwise = do
          op <- chooseInt (0, 3)
          case op of
            0 -> do
              idx <- chooseInt (0, len - 1)
              val <- elements [lo, hi, max lo (min hi (getArr arrName idx st + 1))
                                     , max lo (min hi (getArr arrName idx st - 1))]
              pure (setArr arrName idx val st)
            1 -> do
              i <- chooseInt (0, len - 1)
              j <- chooseInt (0, len - 1)
              let vi = getArr arrName i st
                  vj = getArr arrName j st
              pure (setArr arrName j vi (setArr arrName i vj st))
            2 -> do
              let vals = quickSort [ getArr arrName i st | i <- [0 .. len - 1] ]
              pure (foldr (\(i, val) s -> setArr arrName i val s) st (zip [0..] vals))
            _ -> do
              let vals = reverse [ getArr arrName i st | i <- [0 .. len - 1] ]
              pure (foldr (\(i, val) s -> setArr arrName i val s) st (zip [0..] vals))

    quickSort []     = []
    quickSort (p:xs) = quickSort [x | x <- xs, x <= p] ++ [p] ++ quickSort [x | x <- xs, x > p]

hillClimbProg :: CostModel -> Int -> Program -> Int -> SupportEnv -> Int -> (State, Int) -> Gen (Either EvalError (State, Int))
hillClimbProg cm cap prog nVal env steps (st0, cost0) = go steps st0 cost0
  where
    spec = progSpec prog
    body = progBody prog

    go 0 bestSt bestCost = pure (Right (bestSt, bestCost))
    go k bestSt bestCost = do
      cands <- vectorOf 4 (mutateOnce spec nVal env bestSt)
      case evalBest cands bestSt bestCost of
        Left err                 -> pure (Left err)
        Right (nextSt, nextCost) -> go (k - 1) nextSt nextCost

    evalBest [] bSt bCost = Right (bSt, bCost)
    evalBest (c:cs) bSt bCost =
      case evalStmt cm cap body c of
        Left err -> Left err
        Right res ->
          if finalCost res > bCost
            then evalBest cs c (finalCost res)
            else evalBest cs bSt bCost

transferSeed :: Spec -> Int -> State -> Maybe (State, SupportEnv)
transferSeed spec nextN prevWorst = go (inputGens spec) (setVar (sizeParam spec) nextN prevWorst) Map.empty
  where
    go [] st env = Just (st, env)
    go (GenAssign v expr : gs) st env =
      case aval expr st of
        Right val -> go gs (setVar v val st) (Map.insert v (FixedVar val) env)
        Left _    -> Nothing
    go (GenChoose v loE hiE : gs) st env =
      case (aval loE st, aval hiE st) of
        (Right lo, Right hi) | lo <= hi ->
          let cur = max lo (min hi (getVar v st))
          in go gs (setVar v cur st) (Map.insert v (RangeVar lo hi) env)
        _ -> Nothing
    go (GenArray a lenE loE hiE : gs) st env =
      case (aval lenE st, aval loE st, aval hiE st) of
        (Right len, Right lo, Right hi) | len >= 0 && lo <= hi ->
          let st' = foldr (\i s ->
                      let cur = max lo (min hi (getArr a i s))
                      in setArr a i cur s) st [0 .. len - 1]
          in go gs st' (Map.insert a (RangeArr len lo hi) env)
        _ -> Nothing