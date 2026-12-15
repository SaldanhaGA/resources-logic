module Analysis.Schedule
  ( Schedule(..)
  , growthValue
  , defaultMaxSize
  , buildSchedule
  ) where

import Syntax.Syntax (Growth(..))

data Schedule = Schedule
  { calSizes :: [Int]
  , valSizes :: [Int]
  } deriving (Eq, Show)

growthValue :: Growth -> Int -> Double
growthValue g nInt =
  let n = fromIntegral (max 1 nInt) :: Double
  in case g of
       Const  -> 1.0
       Log    -> logBase 2 n
       Lin    -> n
       NLogN  -> n * logBase 2 n
       Poly k -> n ** fromIntegral k
       Exp    -> 2.0 ** n

defaultMaxSize :: Growth -> Int
defaultMaxSize Const    = 2 ^ (20 :: Int)
defaultMaxSize Log      = 2 ^ (20 :: Int)
defaultMaxSize Lin      = 2 ^ (14 :: Int)
defaultMaxSize NLogN    = 2 ^ (13 :: Int)
defaultMaxSize (Poly 2) = 2 ^ (10 :: Int)
defaultMaxSize (Poly _) = 2 ^ (7 :: Int)
defaultMaxSize Exp      = 20

buildSchedule :: Growth -> Int -> Maybe Int -> Int -> Maybe Int -> Schedule
buildSchedule g nMinRaw mMax nCal mFixedN0 =
  let nMin = max 2 nMinRaw
      nMax = maybe (defaultMaxSize g) id mMax
      rawSeq = case g of
        Exp -> [nMin, nMin + 2 .. max nMin nMax]
        _   -> takeWhile (<= max nMin nMax) (iterate (* 2) nMin)
      allSizes = if length rawSeq < 2
                   then [nMin, nMin * 2]
                   else rawSeq
  in case mFixedN0 of
       Just n0 ->
         let (cals, vals) = span (< n0) allSizes
         in if null vals
              then Schedule (init allSizes) [last allSizes]
              else Schedule cals vals
       Nothing ->
         let (cals, vals) = span (<= nCal) allSizes
         in case (cals, vals) of
              ([], x:xs) -> Schedule [x] xs
              (xs, [])   -> Schedule (init xs) [last xs]
              _          -> Schedule cals vals