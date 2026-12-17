{-# LANGUAGE OverloadedStrings #-}
module Report.Json
  ( VerifyRequest(..)
  , ObservationDTO(..)
  , CounterexampleDTO(..)
  , VerifyResponse(..)
  , toVerifyResponse
  , encodeReport
  , encodeError
  ) where

import Data.Aeson
  ( FromJSON(..)
  , ToJSON(..)
  , (.:)
  , (.:?)
  , (.=)
  , encode
  , object
  , withObject
  )
import qualified Data.ByteString.Lazy as BL
import qualified Data.Map.Strict as Map
import System.Exit (ExitCode(..))

import Semantics.State (Loc(..), State(..))
import Semantics.CostModel (CostModel)
import PBT.Shrinker (Counterexample(..))
import Analysis.Calibration (Observation(..))
import Analysis.Orchestrator (AnalysisReport(..), Verdict(..))
import Report.Verdict (verdictExitCode, verdictLabel)

-- | Requisição enviada pela interface web (ou CLI JSON)
data VerifyRequest = VerifyRequest
  { reqSource    :: String
  , reqCostModel :: Maybe CostModel
  , reqSamples   :: Maybe Int
  , reqAdvSteps  :: Maybe Int
  , reqSlack     :: Maybe Double
  , reqNMax      :: Maybe Int
  } deriving (Show)

instance FromJSON VerifyRequest where
  parseJSON = withObject "VerifyRequest" $ \o ->
    VerifyRequest
      <$> o .:  "source"
      <*> o .:? "costModel"
      <*> o .:? "samples"
      <*> o .:? "advSteps"
      <*> o .:? "slack"
      <*> o .:? "nMax"

-- | DTO de uma observação (n, M(n), M(n)/g(n))
data ObservationDTO = ObservationDTO
  { dtoSize  :: Int
  , dtoCost  :: Int
  , dtoRatio :: Double
  } deriving (Eq, Show)

instance ToJSON ObservationDTO where
  toJSON o = object
    [ "size"  .= dtoSize o
    , "cost"  .= dtoCost o
    , "ratio" .= dtoRatio o
    ]

instance FromJSON ObservationDTO where
  parseJSON = withObject "ObservationDTO" $ \o ->
    ObservationDTO
      <$> o .: "size"
      <*> o .: "cost"
      <*> o .: "ratio"

-- | DTO do contraexemplo reduzido
data CounterexampleDTO = CounterexampleDTO
  { dtoCeSize  :: Int
  , dtoCeCost  :: Int
  , dtoCeState :: Map.Map String Int
  } deriving (Eq, Show)

instance ToJSON CounterexampleDTO where
  toJSON ce = object
    [ "size"  .= dtoCeSize ce
    , "cost"  .= dtoCeCost ce
    , "state" .= dtoCeState ce
    ]

instance FromJSON CounterexampleDTO where
  parseJSON = withObject "CounterexampleDTO" $ \o ->
    CounterexampleDTO
      <$> o .: "size"
      <*> o .: "cost"
      <*> o .: "state"

-- | Resposta padronizada da verificação para consumo no Web Worker / UI
data VerifyResponse = VerifyResponse
  { resOk           :: Bool
  , resExitCode     :: Int
  , resVerdict      :: String
  , resProgramName  :: String
  , resAnnotation   :: String
  , resConstant     :: Double
  , resN0           :: Int
  , resCalibrated   :: Bool
  , resObservations :: [ObservationDTO]
  , resWitness      :: Maybe CounterexampleDTO
  , resDiagnosis    :: Maybe String
  , resMessage      :: String
  } deriving (Eq, Show)

instance ToJSON VerifyResponse where
  toJSON r = object
    [ "ok"           .= resOk r
    , "exitCode"     .= resExitCode r
    , "verdict"      .= resVerdict r
    , "programName"  .= resProgramName r
    , "annotation"   .= resAnnotation r
    , "constant"     .= resConstant r
    , "n0"           .= resN0 r
    , "calibrated"   .= resCalibrated r
    , "observations" .= resObservations r
    , "witness"      .= resWitness r
    , "diagnosis"    .= resDiagnosis r
    , "message"      .= resMessage r
    ]

instance FromJSON VerifyResponse where
  parseJSON = withObject "VerifyResponse" $ \o ->
    VerifyResponse
      <$> o .:  "ok"
      <*> o .:  "exitCode"
      <*> o .:  "verdict"
      <*> o .:  "programName"
      <*> o .:  "annotation"
      <*> o .:  "constant"
      <*> o .:  "n0"
      <*> o .:  "calibrated"
      <*> o .:  "observations"
      <*> o .:? "witness"
      <*> o .:? "diagnosis"
      <*> o .:  "message"

-- | Converte ExitCode do Report.Verdict para inteiro (0..4)
exitCodeToInt :: ExitCode -> Int
exitCodeToInt ExitSuccess     = 0
exitCodeToInt (ExitFailure k) = k

-- | Converte o State interno em mapa string -> inteiro legível em JSON
stateToMap :: State -> Map.Map String Int
stateToMap (State m) = Map.fromList [ (showLoc k, v) | (k, v) <- Map.toList m ]
  where
    showLoc (LocVar x)   = x
    showLoc (LocArr a i) = a ++ "[" ++ show i ++ "]"

toCounterexampleDTO :: Counterexample -> CounterexampleDTO
toCounterexampleDTO ce = CounterexampleDTO
  { dtoCeSize  = ceSize ce
  , dtoCeCost  = ceCost ce
  , dtoCeState = stateToMap (ceState ce)
  }

toObservationDTO :: Observation -> ObservationDTO
toObservationDTO o = ObservationDTO
  { dtoSize  = obsSize o
  , dtoCost  = obsCost o
  , dtoRatio = obsRatio o
  }

-- | Converte AnalysisReport em VerifyResponse reutilizando Report.Verdict
toVerifyResponse :: AnalysisReport -> VerifyResponse
toVerifyResponse rep =
  let v    = repVerdict rep
      code = exitCodeToInt (verdictExitCode v)
      lbl  = verdictLabel v
      (witness, diag, msg) = case v of
        InputError err ->
          (Nothing, Nothing, err)
        NonTermination ce ->
          ( Just (toCounterexampleDTO ce)
          , Nothing
          , "Execution exceeded global cost cap; probable non-termination."
          )
        BoundViolated _ n0 ce ->
          ( Just (toCounterexampleDTO ce)
          , Nothing
          , "Refutes the concrete bound from n0=" ++ show n0 ++ ", but does not prove T is not in O(g)."
          )
        TrendAbove hStar ->
          ( Nothing
          , Just ("O(" ++ show hStar ++ ")")
          , "Statistical evidence of growth above the annotated complexity class, not a formal proof."
          )
        InconclusiveVerdict ->
          ( Nothing
          , Nothing
          , "Only one trend criterion signaled growth; no concrete bound violation was observed."
          )
        ConsistentVerdict ->
          ( Nothing
          , Nothing
          , "Bound not refuted on tested inputs and no trend above g detected. This does NOT prove T belongs to O(g)."
          )
  in VerifyResponse
       { resOk           = True
       , resExitCode     = code
       , resVerdict      = lbl
       , resProgramName  = repProgramName rep
       , resAnnotation   = "O(" ++ show (repAnnotated rep) ++ ")"
       , resConstant     = repConstant rep
       , resN0           = repN0 rep
       , resCalibrated   = repCalibrated rep
       , resObservations = map toObservationDTO (repObservations rep)
       , resWitness      = witness
       , resDiagnosis    = diag
       , resMessage      = msg
       }

-- | Serializa um AnalysisReport diretamente para JSON
encodeReport :: AnalysisReport -> BL.ByteString
encodeReport = encode . toVerifyResponse

-- | Serializa um erro léxico, sintático ou de requisição JSON
encodeError :: Int -> String -> BL.ByteString
encodeError code msg = encode VerifyResponse
  { resOk           = False
  , resExitCode     = code
  , resVerdict      = "erro de entrada"
  , resProgramName  = ""
  , resAnnotation   = ""
  , resConstant     = 0
  , resN0           = 0
  , resCalibrated   = False
  , resObservations = []
  , resWitness      = Nothing
  , resDiagnosis    = Nothing
  , resMessage      = msg
  }