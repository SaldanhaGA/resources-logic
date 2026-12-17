module Analysis.Trend
  ( Point
  , TrendConfig(..)
  , defaultTrendConfig
  , Trend(..)
  , fitError
  , bestFit
  , empiricalExponent
  , mannKendall
  , analyzeTrend
  ) where

import Syntax.Syntax (Growth(..))
import Analysis.Schedule (growthValue)

type Point = (Double, Double) -- (n_i, M(n_i)), com n_i em N_val

data TrendConfig = TrendConfig
  { alpha          :: Double  -- nível de significância (0,05)
  , expTol         :: Double  -- tolerância no expoente (0,25)
  , minRatioGrowth :: Double  -- crescimento mínimo da razão (0,1)
  , minPoints      :: Int     -- mínimo de pontos de validação (4)
  } deriving (Eq, Show)

defaultTrendConfig :: TrendConfig
defaultTrendConfig = TrendConfig
  { alpha          = 0.05
  , expTol         = 0.25
  , minRatioGrowth = 0.1
  , minPoints      = 4
  }

data Trend
  = Above Growth
  | Inconclusive
  | Consistent
  | TooFewPoints
  deriving (Eq, Show)

-- Classes candidatas, em ordem crescente de dominância.
candidates :: [Growth]
candidates = [Const, Log, Lin, NLogN, Poly 2, Poly 3, Exp]

polyExponent :: Growth -> Maybe Double
polyExponent Const    = Just 0.0
polyExponent Log      = Just 0.0
polyExponent Lin      = Just 1.0
polyExponent NLogN    = Just 1.0
polyExponent (Poly k) = Just (fromIntegral k)
polyExponent Exp      = Nothing

mean :: [Double] -> Double
mean xs
  | null xs   = 0.0
  | otherwise = sum xs / fromIntegral (length xs)

leastSquares :: [Double] -> [Double] -> (Double, Double)
leastSquares xs ys =
  let mx  = mean xs
      my  = mean ys
      num = sum [ (x - mx) * (y - my) | (x, y) <- zip xs ys ]
      den = sum [ (x - mx) ** 2 | x <- xs ]
      a   = if den == 0 then 0 else num / den
      b   = my - a * mx
  in (a, b)

-- Erro relativo do ajuste M(n) ~ a * h(n) + b, com a >= 0.
fitError :: [Point] -> Growth -> Double
fitError pts h
  | h == Const = relErr (const (mean ms))
  | a < 0      = 1 / 0              -- não descreve crescimento na classe
  | otherwise  = relErr (\x -> a * x + b)
  where
    hs     = [ growthValue h (round n) | (n, _) <- pts ]
    ms     = map snd pts
    (a, b) = leastSquares hs ms
    relErr f = sqrt (mean [ ((f x - m) / max 1e-9 m) ** 2 | (x, m) <- zip hs ms ])

nearlyEqual :: Double -> Double -> Bool
nearlyEqual e1 e2 = abs (e1 - e2) <= 0.02 * max 1.0 (min e1 e2)

-- Classe de melhor ajuste: entre as de erro praticamente mínimo,
-- a primeira na ordem de dominância, isto é, a de crescimento mais lento.
bestFit :: [Point] -> Growth
bestFit pts =
  case [ h | (h, e) <- errs, nearlyEqual e eMin ] of
    (h:_) -> h
    []    -> Lin
  where
    errs = [ (h, fitError pts h) | h <- candidates ]
    eMin = minimum (map snd errs)

-- Expoente empírico: inclinação de log M(n) contra log n.
empiricalExponent :: [Point] -> Double
empiricalExponent pts =
  fst (leastSquares [ log (max 1 n) | (n, _) <- pts ] [ log (max 1 m) | (_, m) <- pts ])

tieCorrection :: [Double] -> Double
tieCorrection rs = sum [ t * (t - 1) * (2 * t + 5) | t <- groupSizes rs, t > 1 ]
  where
    groupSizes [] = []
    groupSizes (x:xs) =
      let same = length (filter (\y -> abs (y - x) < 1e-12) (x:xs))
          rest = filter (\y -> abs (y - x) >= 1e-12) xs
      in fromIntegral same : groupSizes rest

-- Phi(z) (aproximação de Abramowitz & Stegun)
phi :: Double -> Double
phi z = 0.5 * (1.0 + erfApprox (z / sqrt 2.0))
  where
    erfApprox x =
      let sign = if x < 0 then -1.0 else 1.0
          ax   = abs x
          t    = 1.0 / (1.0 + 0.3275911 * ax)
          poly = (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t - 0.284496736) * t + 0.254829592) * t
      in sign * (1.0 - poly * exp (-(ax * ax)))

-- P-valor unilateral do teste de Mann-Kendall para tendência crescente.
mannKendall :: [Double] -> Double
mannKendall rs
  | m < 2     = 1.0
  | v <= 0    = 1.0
  | otherwise = 1.0 - phi z
  where
    m   = fromIntegral (length rs) :: Double
    idx = zip [(1 :: Int) ..] rs
    s   = sum [ signum (rj - ri) | (i, ri) <- idx, (j, rj) <- idx, i < j ]
    v   = (m * (m - 1) * (2 * m + 5) - tieCorrection rs) / 18.0
    z | s > 0     = (s - 1.0) / sqrt v          -- correção de continuidade
      | s < 0     = (s + 1.0) / sqrt v
      | otherwise = 0.0

-- Combina os critérios de forma e de razão sobre os pontos de validação.
analyzeTrend :: TrendConfig -> Growth -> [Point] -> Trend
analyzeTrend cfg g pts
  | length pts < minPoints cfg = TooFewPoints
  | shape && ratioUp           = Above hStar
  | shape || ratioUp           = Inconclusive
  | otherwise                  = Consistent
  where
    rs    = [ m / max 1e-9 (growthValue g (round n)) | (n, m) <- pts ]      -- razões r(n_i)
    rho   = last rs / max 1e-9 (head rs)                                    -- crescimento da razão
    p     = mannKendall rs
    hStar = bestFit pts
    shapeClass = g < hStar
    shapeExponent = case polyExponent g of
      Just e  -> empiricalExponent pts > e + expTol cfg
      Nothing -> False
    shape   = shapeClass || shapeExponent
    ratioUp = p < alpha cfg && rho >= 1.0 + minRatioGrowth cfg