module Report.Formatter
  ( formatReport
  , formatCSV
  ) where

import qualified Data.Map.Strict as Map
import Text.Printf (printf)

import Semantics.State (Loc(..), State(..))
import PBT.Shrinker (Counterexample(..))
import Analysis.Calibration (Observation(..))
import Analysis.Orchestrator
import Report.Verdict

formatState :: State -> String
formatState (State m) =
  unwords [ showLoc k ++ "=" ++ show v | (k, v) <- Map.toList m ]
  where
    showLoc (LocVar x)   = x
    showLoc (LocArr a i) = a ++ "[" ++ show i ++ "]"

formatReport :: AnalysisReport -> String
formatReport rep = unlines $
  [ "=== asymptotic-pbt Report ==="
  , "Program   : " ++ repProgramName rep
  , "Annotation: O(" ++ show (repAnnotated rep) ++ ")"
  , printf "Bound     : c = %.4f (from n0 = %d, %s)"
      (repConstant rep)
      (repN0 rep)
      (if repCalibrated rep then "calibrated" else "fixed")
  , ""
  , "n\t\tM(n)\t\tM(n)/g(n)"
  , "--------------------------------------------"
  ] ++
  [ printf "%d\t\t%d\t\t%.4f" (obsSize o) (obsCost o) (obsRatio o)
  | o <- repObservations rep
  ] ++
  [ ""
  , "Verdict   : " ++ verdictLabel (repVerdict rep)
  ] ++ details (repVerdict rep)
  where
    details (InputError msg) =
      [ "Details   : " ++ msg ]
    details (NonTermination ce) =
      [ "Witness   : n = " ++ show (ceSize ce) ++ ", cost >= " ++ show (ceCost ce)
      , "State     : " ++ formatState (ceState ce)
      ]
    details (BoundViolated c n0 ce) =
      [ printf "Witness   : n = %d (>= %d), cost = %d > %.4f * g(%d)"
          (ceSize ce) n0 (ceCost ce) c (ceSize ce)
      , "State     : " ++ formatState (ceState ce)
      , "Note      : Refutes the concrete bound B(c, n0), but does not prove that T is not in O(g)."
      ]
    details (TrendAbove hStar) =
      [ "Diagnosis : Statistically detected growth above the annotation (best fit: O(" ++ show hStar ++ "))."
      , "Note      : Statistical evidence of a trend, not a formal proof."
      ]
    details InconclusiveVerdict =
      [ "Note      : Only one of the trend criteria detected growth; no violation of the concrete bound was found."]
    details ConsistentVerdict =
      [ "Caveat    : The concrete bound B(c, n0) was not refuted for the tested inputs, and no"
      , "            trend above g was detected. This does NOT prove that T belongs to O(g), since"
      , "            finite observations cannot establish asymptotic quantifiers, and the worst case"
      , "            may not have been reached."
      ]

formatCSV :: AnalysisReport -> String
formatCSV rep = unlines $ "n,M_n,ratio" :
  [ printf "%d,%d,%.6f" (obsSize o) (obsCost o) (obsRatio o)
  | o <- repObservations rep
  ]
