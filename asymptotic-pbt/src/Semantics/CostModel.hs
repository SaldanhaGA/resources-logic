{-# LANGUAGE DeriveGeneric #-}

module Semantics.CostModel where

import GHC.Generics (Generic)

data CostModel = CostModel
  { cst     :: Int
  , var     :: Int
  , array   :: Int
  , add     :: Int
  , sub     :: Int
  , mul     :: Int
  , divCost :: Int
  , pow     :: Int
  , bool    :: Int
  , eq      :: Int
  , ne      :: Int
  , lt      :: Int
  , gt      :: Int
  , le      :: Int
  , ge      :: Int
  , neg     :: Int
  , andCost :: Int
  , orCost  :: Int
  , skip    :: Int
  , assignV :: Int
  , assignA :: Int
  } deriving (Eq, Show, Generic)

unitModel :: CostModel
unitModel = CostModel
  { cst = 1, var = 1, array = 1
  , add = 1, sub = 1, mul = 1, divCost = 1, pow = 1
  , bool = 1, eq = 1, ne = 1, lt = 1, gt = 1, le = 1, ge = 1
  , neg = 1, andCost = 1, orCost = 1
  , skip = 1, assignV = 1, assignA = 1
  }