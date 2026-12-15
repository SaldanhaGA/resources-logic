module Analysis.Calibration
  ( Observation(..)
  , computeRatio
  , calibrateConstant
  ) where

import Syntax.Syntax (Growth)
import Analysis.Schedule (growthValue)

data Observation = Observation
  { obsSize  :: Int
  , obsCost  :: Int
  , obsRatio :: Double
  } deriving (Eq, Show)

computeRatio :: Growth -> Int -> Int -> Double
computeRatio g n cost =
  let gv = max 1e-9 (growthValue g n)
  in fromIntegral cost / gv

calibrateConstant :: Double -> [Observation] -> Double
calibrateConstant slack obs
  | null obs  = 1.0
  | otherwise =
      let cHat = maximum (map obsRatio obs)
      in max 1.0 (slack * cHat)