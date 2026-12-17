module Report.Verdict
  ( verdictExitCode
  , verdictLabel
  ) where

import System.Exit (ExitCode(..))
import Analysis.Orchestrator (Verdict(..))

verdictExitCode :: Verdict -> ExitCode
verdictExitCode ConsistentVerdict    = ExitSuccess
verdictExitCode InconclusiveVerdict  = ExitSuccess
verdictExitCode (BoundViolated {})   = ExitFailure 1
verdictExitCode (TrendAbove _)       = ExitFailure 2
verdictExitCode (NonTermination _)   = ExitFailure 3
verdictExitCode (InputError _)       = ExitFailure 4

verdictLabel :: Verdict -> String
verdictLabel ConsistentVerdict    = "consistent"
verdictLabel InconclusiveVerdict  = "inconclusive"
verdictLabel (BoundViolated {})   = "bound violated"
verdictLabel (TrendAbove _)       = "trend above g"
verdictLabel (NonTermination _)   = "non-termination"
verdictLabel (InputError _)       = "input error"
