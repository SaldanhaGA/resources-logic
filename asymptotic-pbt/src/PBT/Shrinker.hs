module PBT.Shrinker
  ( Counterexample(..)
  , shrinkContent
  , shrinkCounterexample
  ) where

import qualified Data.Map.Strict as Map

import Syntax.Syntax
import Semantics.Interpreter (aval)
import Semantics.State
import PBT.Generator

data Counterexample = Counterexample
  { ceSize  :: Int
  , ceState :: State
  , ceCost  :: Int
  } deriving (Eq, Show)

shrinkIntInRange :: Int -> Int -> Int -> [Int]
shrinkIntInRange lo hi x =
  filter (\v -> v >= lo && v <= hi && v /= x) candidates
  where
    target = if lo <= 0 && 0 <= hi then 0 else lo
    diffs  = iterate (`quot` 2) (x - target)
    steps  = takeWhile (/= 0) diffs
    candidates = target : [x - d | d <- steps] ++ [x - 1, x + 1]

recomputeDeterministic :: Var -> Int -> [InputGen] -> State -> Maybe (State, SupportEnv)
recomputeDeterministic sizeVar nVal gens st0 = go gens (setVar sizeVar nVal st0) Map.empty
  where
    go [] st env = Just (st, env)
    go (g:gs) st env = case g of
      GenAssign v expr ->
        case aval expr st of
          Left _    -> Nothing
          Right val -> go gs (setVar v val st) (Map.insert v (FixedVar val) env)
      GenChoose v loExp hiExp ->
        case (aval loExp st, aval hiExp st) of
          (Right lo, Right hi) ->
            let cur = getVar v st
                clamped = max lo (min hi cur)
            in if lo > hi
                 then Nothing
                 else go gs (setVar v clamped st) (Map.insert v (RangeVar lo hi) env)
          _ -> Nothing
      GenArray arrName lenExp loExp hiExp ->
        case (aval lenExp st, aval loExp st, aval hiExp st) of
          (Right len, Right lo, Right hi) ->
            if len < 0 || lo > hi
              then Nothing
              else
                let st' = foldr (\i s ->
                            let cur = getArr arrName i s
                                clamped = max lo (min hi cur)
                            in setArr arrName i clamped s) st [0 .. len - 1]
                in go gs st' (Map.insert arrName (RangeArr len lo hi) env)
          _ -> Nothing

shrinkContentOnce :: Spec -> Int -> SupportEnv -> State -> [State]
shrinkContentOnce spec nVal env st =
  [ st'
  | (v, dom) <- Map.toList env
  , cand <- shrinkDom v dom
  , Just (st', env') <- [recomputeDeterministic (sizeParam spec) nVal (inputGens spec) cand]
  , inSupport env' st'
  ]
  where
    shrinkDom _ (FixedVar _) = []
    shrinkDom v (RangeVar lo hi) =
      [ setVar v val st | val <- shrinkIntInRange lo hi (getVar v st) ]
    shrinkDom arrName (RangeArr len lo hi) =
      [ setArr arrName idx val st
      | idx <- [0 .. len - 1]
      , val <- shrinkIntInRange lo hi (getArr arrName idx st)
      ]

shrinkContent :: Spec -> Int -> SupportEnv -> (State -> Maybe Int) -> State -> Int -> (State, Int)
shrinkContent spec nVal env checkFail st0 cost0 = loop st0 cost0
  where
    loop st c =
      case firstFailing (shrinkContentOnce spec nVal env st) of
        Nothing           -> (st, c)
        Just (st', cost') -> loop st' cost'

    firstFailing [] = Nothing
    firstFailing (s:ss) =
      case checkFail s of
        Just c' -> Just (s, c')
        Nothing -> firstFailing ss

shrinkCounterexample :: Spec -> Int -> (Int -> State -> Maybe Int) -> Counterexample -> Counterexample
shrinkCounterexample spec n0 checkFail ce0 =
  let (nMin, stMin, costMin) = shrinkSize (ceSize ce0) (ceState ce0) (ceCost ce0)
  in case recomputeDeterministic (sizeParam spec) nMin (inputGens spec) stMin of
       Nothing -> Counterexample nMin stMin costMin
       Just (stValid, envValid) ->
         let (stFinal, costFinal) = shrinkContent spec nMin envValid (checkFail nMin) stValid costMin
         in Counterexample nMin stFinal costFinal
  where
    shrinkSize n st c =
      let sizeCands = filter (\n' -> n' >= n0 && n' < n)
                        (n0 : takeWhile (< n) (iterate (* 2) (max 1 n0)) ++ [n - 1])
      in case trySizes sizeCands st of
           Nothing               -> (n, st, c)
           Just (n', st', cost') -> shrinkSize n' st' cost'

    trySizes [] _ = Nothing
    trySizes (n':ns) st =
      case recomputeDeterministic (sizeParam spec) n' (inputGens spec) st of
        Just (st', _) ->
          case checkFail n' st' of
            Just c' -> Just (n', st', c')
            Nothing -> trySizes ns st
        Nothing -> trySizes ns st