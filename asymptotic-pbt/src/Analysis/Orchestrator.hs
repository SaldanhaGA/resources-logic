module Analysis.Orchestrator
  ( RunConfig(..)
  , defaultRunConfig
  , Verdict(..)
  , AnalysisReport(..)
  , verifyProgram
  ) where

import Test.QuickCheck (Gen)

import Syntax.Syntax
import Semantics.State
import Semantics.CostModel (CostModel)
import Semantics.Interpreter
import PBT.Generator
import PBT.Shrinker
import PBT.Adversarial
import Analysis.Schedule
import Analysis.Calibration
import Analysis.Trend

data RunConfig = RunConfig
  { cfgGlobalCap     :: Int
  , cfgSamplesPerN   :: Int
  , cfgAdvSteps      :: Int
  , cfgSlack         :: Double
  , cfgNMin          :: Int
  , cfgNMax          :: Maybe Int
  , cfgNCal          :: Int
  , cfgTrend         :: TrendConfig
  } deriving (Eq, Show)

defaultRunConfig :: RunConfig
defaultRunConfig = RunConfig
  { cfgGlobalCap   = 100000000
  , cfgSamplesPerN = 50
  , cfgAdvSteps    = 25
  , cfgSlack       = 2.0
  , cfgNMin        = 2
  , cfgNMax        = Nothing
  , cfgNCal        = 16
  , cfgTrend       = defaultTrendConfig
  }

data Verdict
  = InputError String
  | NonTermination Counterexample
  | BoundViolated Double Int Counterexample
  | TrendAbove Growth
  | InconclusiveVerdict
  | ConsistentVerdict
  deriving (Eq, Show)

data AnalysisReport = AnalysisReport
  { repProgramName   :: String
  , repAnnotated     :: Growth
  , repConstant      :: Double
  , repN0            :: Int
  , repCalibrated    :: Bool
  , repObservations  :: [Observation]
  , repTrend         :: Trend
  , repVerdict       :: Verdict
  } deriving (Eq, Show)

measureSize :: CostModel -> Int -> Program -> Int -> Int -> Int -> Maybe State -> Gen (Either (Either GenError (EvalError, State)) (Int, State))
measureSize cm cap prog nVal samples advSteps mPrevWorst = do
  let spec = progSpec prog
      body = progBody prog
  genRes <- generateInputs (sizeParam spec) nVal (inputGens spec) samples
  case genRes of
    Left gErr -> pure (Left (Left gErr))
    Right pairs -> do
      let transferred = case mPrevWorst of
            Nothing -> []
            Just pw -> maybe [] (:[]) (transferSeed spec nVal pw)
          allPairs = transferred ++ pairs
      case evalAll body allPairs (-1) emptyState of
        Left (eErr, badSt) -> pure (Left (Right (eErr, badSt)))
        Right (bestCost, bestSt, env0) ->
          if advSteps <= 0
            then pure (Right (bestCost, bestSt))
            else do
              advRes <- hillClimbProg cm cap prog nVal env0 advSteps (bestSt, bestCost)
              case advRes of
                Left eErr          -> pure (Left (Right (eErr, bestSt)))
                Right (wSt, wCost) -> pure (Right (wCost, wSt))
  where
    evalAll _ [] bCost bSt = Right (bCost, bSt, undefined)
    evalAll b ((st, env):rest) bCost bSt =
      case evalStmt cm cap b st of
        Left err -> Left (err, st)
        Right res ->
          let (nc, ns) = if finalCost res > bCost
                           then (finalCost res, st)
                           else (bCost, bSt)
          in case rest of
               [] -> Right (nc, ns, env)
               _  -> evalAll b rest nc ns

verifyProgram :: CostModel -> RunConfig -> Program -> Gen AnalysisReport
verifyProgram cm cfg prog = do
  let sched = buildSchedule growth (cfgNMin cfg) (cfgNMax cfg) (cfgNCal cfg) (fmap snd (constBound spec))
      n0    = head (valSizes sched)
  calRes <- runPhase (cfgGlobalCap cfg) (calSizes sched) Nothing []
  case calRes of
    Left (Left gErr) ->
      pure (mkEmptyReport 0 n0 False (InputError (show gErr)))
    Left (Right (DivisionByZero, _)) ->
      pure (mkEmptyReport 0 n0 False (InputError "Division by zero during execution"))
    Left (Right (BudgetExceeded c, badSt)) ->
      let ce = shrinkCounterexample spec (cfgNMin cfg) (checkNonTerm (cfgGlobalCap cfg)) (Counterexample (head (calSizes sched)) badSt c)
      in pure (mkEmptyReport 0 n0 False (NonTermination ce))
    Right (calObs, lastWorstCal) -> do
      let (cBound, wasCalibrated) = case constBound spec of
            Just (cFixed, _) -> (cFixed, False)
            Nothing          -> (calibrateConstant (cfgSlack cfg) calObs, True)
      valRes <- runValPhase cBound (valSizes sched) lastWorstCal []
      case valRes of
        Left (Left gErr) ->
          pure (AnalysisReport (progName spec) growth cBound n0 wasCalibrated calObs TooFewPoints (InputError (show gErr)))
        Left (Right (DivisionByZero, _, _)) ->
          pure (AnalysisReport (progName spec) growth cBound n0 wasCalibrated calObs TooFewPoints (InputError "Division by zero"))
        Left (Right (BudgetExceeded c, badSt, nFail)) -> do
          let limitAtN = ceiling (cBound * growthValue growth nFail)
          if limitAtN < cfgGlobalCap cfg && c > limitAtN
            then do
              let ce = shrinkCounterexample spec n0 (checkViolation cBound) (Counterexample nFail badSt c)
              pure (AnalysisReport (progName spec) growth cBound n0 wasCalibrated calObs TooFewPoints (BoundViolated cBound n0 ce))
            else do
              let ce = shrinkCounterexample spec n0 (checkNonTerm (cfgGlobalCap cfg)) (Counterexample nFail badSt c)
              pure (AnalysisReport (progName spec) growth cBound n0 wasCalibrated calObs TooFewPoints (NonTermination ce))
        Right valObs -> do
          let pts   = [ (fromIntegral (obsSize o), fromIntegral (obsCost o)) | o <- valObs ]
              trend = analyzeTrend (cfgTrend cfg) growth pts
              verdict = case trend of
                Above hStar  -> TrendAbove hStar
                Inconclusive -> InconclusiveVerdict
                _            -> ConsistentVerdict
          pure (AnalysisReport (progName spec) growth cBound n0 wasCalibrated (calObs ++ valObs) trend verdict)
  where
    spec   = progSpec prog
    body   = progBody prog
    growth = complexity spec

    mkEmptyReport c n0 cal v =
      AnalysisReport (progName spec) growth c n0 cal [] TooFewPoints v

    runPhase _ [] mPrev acc = pure (Right (reverse acc, mPrev))
    runPhase cap (n:ns) mPrev acc = do
      res <- measureSize cm cap prog n (cfgSamplesPerN cfg) (cfgAdvSteps cfg) mPrev
      case res of
        Left err -> pure (Left err)
        Right (mCost, wSt) ->
          let obs = Observation n mCost (computeRatio growth n mCost)
          in runPhase cap ns (Just wSt) (obs : acc)

    runValPhase _ [] _ acc = pure (Right (reverse acc))
    runValPhase cBound (n:ns) mPrev acc = do
      let limitCap = min (cfgGlobalCap cfg) (floor (cBound * growthValue growth n))
      res <- measureSize cm limitCap prog n (cfgSamplesPerN cfg) (cfgAdvSteps cfg) mPrev
      case res of
        Left (Left gErr)        -> pure (Left (Left gErr))
        Left (Right (eErr, st)) -> pure (Left (Right (eErr, st, n)))
        Right (mCost, wSt) ->
          let obs = Observation n mCost (computeRatio growth n mCost)
          in runValPhase cBound ns (Just wSt) (obs : acc)

    checkNonTerm gCap _ st =
      case evalStmt cm gCap body st of
        Left (BudgetExceeded c) -> Just c
        _                       -> Nothing

    checkViolation cBound nVal st =
      let lim = floor (cBound * growthValue growth nVal)
      in case evalStmt cm lim body st of
           Left (BudgetExceeded c) -> Just c
           Right r | finalCost r > lim -> Just (finalCost r)
           _ -> Nothing