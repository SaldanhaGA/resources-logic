module Semantics.State
  ( Loc(..)
  , State(..)
  , emptyState
  , fromVars
  , getLoc
  , setLoc
  , getVar
  , setVar
  , getArr
  , setArr
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Syntax.Syntax (Var)

data Loc
  = LocVar Var
  | LocArr Var Int
  deriving (Eq, Ord, Show)

newtype State = State { unState :: Map Loc Int }
  deriving (Eq, Show)

emptyState :: State
emptyState = State Map.empty

fromVars :: [(Var, Int)] -> State
fromVars = foldr (\(k, v) st -> setVar k v st) emptyState

getLoc :: Loc -> State -> Int
getLoc l (State m) = Map.findWithDefault 0 l m

setLoc :: Loc -> Int -> State -> State
setLoc l v (State m)
  | v == 0    = State (Map.delete l m)
  | otherwise = State (Map.insert l v m)

getVar :: Var -> State -> Int
getVar x = getLoc (LocVar x)

setVar :: Var -> Int -> State -> State
setVar x = setLoc (LocVar x)

getArr :: Var -> Int -> State -> Int
getArr x idx = getLoc (LocArr x idx)

setArr :: Var -> Int -> Int -> State -> State
setArr x idx = setLoc (LocArr x idx)