{-# LANGUAGE OverloadedStrings #-}

module Semantics.CostModel
  ( CostModel(..)
  , unitModel
  , validateCostModel
  , loadCostModel
  ) where

import Data.Aeson (FromJSON(..), ToJSON(..), (.:?), (.!=), (.=), object, withObject, eitherDecodeFileStrict')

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
  } deriving (Eq, Show)

unitModel :: CostModel
unitModel = CostModel
  { cst = 1, var = 1, array = 1
  , add = 1, sub = 1, mul = 1, divCost = 1, pow = 1
  , bool = 1, eq = 1, ne = 1, lt = 1, gt = 1, le = 1, ge = 1
  , neg = 1, andCost = 1, orCost = 1
  , skip = 1, assignV = 1, assignA = 1
  }

instance FromJSON CostModel where
  parseJSON = withObject "CostModel" $ \v -> do
    cm <- CostModel
      <$> v .:? "cst"     .!= 1
      <*> v .:? "var"     .!= 1
      <*> v .:? "array"   .!= 1
      <*> v .:? "add"     .!= 1
      <*> v .:? "sub"     .!= 1
      <*> v .:? "mul"     .!= 1
      <*> v .:? "div"     .!= 1
      <*> v .:? "pow"     .!= 1
      <*> v .:? "bool"    .!= 1
      <*> v .:? "eq"      .!= 1
      <*> v .:? "ne"      .!= 1
      <*> v .:? "lt"      .!= 1
      <*> v .:? "gt"      .!= 1
      <*> v .:? "le"      .!= 1
      <*> v .:? "ge"      .!= 1
      <*> v .:? "neg"     .!= 1
      <*> v .:? "and"     .!= 1
      <*> v .:? "or"      .!= 1
      <*> v .:? "skip"    .!= 1
      <*> v .:? "assignV" .!= 1
      <*> v .:? "assignA" .!= 1
    case validateCostModel cm of
      Left err -> fail err
      Right ok -> pure ok

instance ToJSON CostModel where
  toJSON cm = object
    [ "cst"     .= cst cm
    , "var"     .= var cm
    , "array"   .= array cm
    , "add"     .= add cm
    , "sub"     .= sub cm
    , "mul"     .= mul cm
    , "div"     .= divCost cm
    , "pow"     .= pow cm
    , "bool"    .= bool cm
    , "eq"      .= eq cm
    , "ne"      .= ne cm
    , "lt"      .= lt cm
    , "gt"      .= gt cm
    , "le"      .= le cm
    , "ge"      .= ge cm
    , "neg"     .= neg cm
    , "and"     .= andCost cm
    , "or"      .= orCost cm
    , "skip"    .= skip cm
    , "assignV" .= assignV cm
    , "assignA" .= assignA cm
    ]

validateCostModel :: CostModel -> Either String CostModel
validateCostModel cm
  | any (< 0) weights = Left "CostModel contains negative operation weights"
  | otherwise         = Right cm
  where
    weights =
      [ cst cm
      , var cm
      , array cm
      , add cm
      , sub cm
      , mul cm
      , divCost cm
      , pow cm
      , bool cm
      , eq cm
      , ne cm
      , lt cm
      , gt cm
      , le cm
      , ge cm
      , neg cm
      , andCost cm
      , orCost cm
      , skip cm
      , assignV cm
      , assignA cm
      ]

loadCostModel :: FilePath -> IO (Either String CostModel)
loadCostModel = eitherDecodeFileStrict'