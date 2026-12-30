module PBT.Generator
  ( SupportDomain(..)
  , SupportEnv
  , GenError(..)
  , resolveSupport
  , genStateFromSupport
  , genStructuredStates
  , inSupport
  , generateInputs
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Test.QuickCheck (Gen, chooseInt, frequency, vectorOf)

import Syntax.Syntax
import Semantics.State
import Semantics.Interpreter (aval, EvalError)

data GenError
  = EvalFailure EvalError
  | EmptyRange Var Int Int
  | NegativeArrayLength Var Int
  deriving (Eq, Show)

data SupportDomain
  = FixedVar Int
  | RangeVar Int Int
  | RangeArr Int Int Int
  deriving (Eq, Show)

type SupportEnv = Map Var SupportDomain

genStateFromSupport :: Var -> Int -> [InputGen] -> Gen (Either GenError (State, SupportEnv))
genStateFromSupport sizeVar nVal gens = go gens (setVar sizeVar nVal emptyState) Map.empty
  where
    go [] st env = pure (Right (st, env))
    go (g:gs) st env = case g of
      GenAssign v expr ->
        case aval expr st of
          Left err  -> pure (Left (EvalFailure err))
          Right val ->
            let st'  = setVar v val st
                env' = Map.insert v (FixedVar val) env
            in go gs st' env'

      GenChoose v loExp hiExp ->
        case (aval loExp st, aval hiExp st) of
          (Left err, _) -> pure (Left (EvalFailure err))
          (_, Left err) -> pure (Left (EvalFailure err))
          (Right lo, Right hi)
            | lo > hi   -> pure (Left (EmptyRange v lo hi))
            | otherwise -> do
                val <- chooseInt (lo, hi)
                let st'  = setVar v val st
                    env' = Map.insert v (RangeVar lo hi) env
                go gs st' env'

      GenArray arrName lenExp loExp hiExp ->
        case (aval lenExp st, aval loExp st, aval hiExp st) of
          (Left err, _, _) -> pure (Left (EvalFailure err))
          (_, Left err, _) -> pure (Left (EvalFailure err))
          (_, _, Left err) -> pure (Left (EvalFailure err))
          (Right len, Right lo, Right hi)
            | len < 0   -> pure (Left (NegativeArrayLength arrName len))
            | lo > hi   -> pure (Left (EmptyRange arrName lo hi))
            | otherwise -> do
                elems <- vectorOf len (chooseInt (lo, hi))
                let st'  = foldr (\(idx, val) s -> setArr arrName idx val s) st (zip [0..] elems)
                    env' = Map.insert arrName (RangeArr len lo hi) env
                go gs st' env'

resolveSupport :: Var -> Int -> [InputGen] -> Gen (Either GenError SupportEnv)
resolveSupport sizeVar nVal gens = fmap snd <$> genStateFromSupport sizeVar nVal gens

genStructuredStates :: SupportEnv -> [State]
genStructuredStates env =
  [ buildWith (\_ lo _ -> lo)
  , buildWith (\_ _ hi -> hi)
  , buildWith (\i lo hi -> min hi (lo + i))
  , buildWith (\i lo hi -> max lo (hi - i))
  , buildWith (\i lo hi -> if even i then lo else hi)
  ]
  where
    buildWith :: (Int -> Int -> Int -> Int) -> State
    buildWith f = Map.foldlWithKey' step emptyState env
      where
        step st v dom = case dom of
          FixedVar val       -> setVar v val st
          RangeVar lo hi     -> setVar v (f 0 lo hi) st
          RangeArr len lo hi ->
            foldr (\i s -> setArr v i (f i lo hi) s) st [0 .. len - 1]

inSupport :: SupportEnv -> State -> Bool
inSupport env st = all check (Map.toList env)
  where
    check (v, FixedVar val)       = getVar v st == val
    check (v, RangeVar lo hi)     = let x = getVar v st in x >= lo && x <= hi
    check (v, RangeArr len lo hi) =
      all (\i -> let x = getArr v i st in x >= lo && x <= hi) [0 .. len - 1]

generateInputs :: Var -> Int -> [InputGen] -> Int -> Gen (Either GenError [(State, SupportEnv)])
generateInputs sizeVar nVal gens numSamples = do
  firstRes <- genStateFromSupport sizeVar nVal gens
  case firstRes of
    Left err -> pure (Left err)
    Right (st0, env0) -> do
      let structured = [(s, env0) | s <- genStructuredStates env0, inSupport env0 s]
          remaining  = max 0 (numSamples - length structured)
      randoms <- vectorOf remaining (biasedSample sizeVar nVal gens)
      case sequence randoms of
        Left err -> pure (Left err)
        Right rs -> pure (Right ((st0, env0) : structured ++ rs))
  where
    biasedSample sv nv gs = do
      res <- genStateFromSupport sv nv gs
      case res of
        Left err -> pure (Left err)
        Right (st, env) -> frequency
          [ (4, pure (Right (st, env)))
          , (1, pure (Right (head (genStructuredStates env), env)))
          ]