module Main (main) where

import Options.Applicative
import System.Exit (exitWith, ExitCode(..))
import System.IO (hPutStrLn, stderr)
import Test.QuickCheck (generate)

import Lexer.Lexer (lexer)
import Parser.Parser (parseProgram)
import Semantics.CostModel (unitModel, loadCostModel)
import Analysis.Orchestrator
import Report.Formatter (formatReport, formatCSV)
import Report.Verdict (verdictExitCode)

data CLIOptions = CLIOptions
  { optFile      :: FilePath
  , optCostFile  :: Maybe FilePath
  , optSamples   :: Int
  , optAdvSteps  :: Int
  , optSlack     :: Double
  , optNMax      :: Maybe Int
  , optCSV       :: Bool
  }

cliParser :: Parser CLIOptions
cliParser = CLIOptions
  <$> argument str (metavar "FILE" <> help "Annotated program (.prog)")
  <*> optional (strOption (long "cost-model" <> short 'c' <> metavar "JSON" <> help "JSON file containing cost model weights"))
  <*> option auto (long "samples" <> short 's' <> value 50 <> showDefault <> help "Number of samples per input size n")
  <*> option auto (long "adv-steps" <> short 'a' <> value 25 <> showDefault <> help "Number of adversarial search steps per n")
  <*> option auto (long "slack" <> value 2.0 <> showDefault <> help "Slack factor s used in calibration")
  <*> optional (option auto (long "n-max" <> metavar "INT" <> help "Maximum input size n_max"))
  <*> switch (long "csv" <> help "Prints the observation table in CSV format")

main :: IO ()
main = do
  opts <- execParser (info (cliParser <**> helper)
            (fullDesc <> progDesc "Empirical verification of asymptotic complexity using PBT"))
  cm <- loadModel (optCostFile opts)
  src <- readFile (optFile opts)
  case lexer src of
    Left lexErr -> do
      hPutStrLn stderr ("Lexical error: " ++ lexErr)
      exitWith (ExitFailure 4)
    Right toks ->
      case parseProgram (optFile opts) toks of
        Left parseErr -> do
          hPutStrLn stderr ("Syntax error: " ++ show parseErr)
          exitWith (ExitFailure 4)
        Right prog -> do
          let cfg = defaultRunConfig
                { cfgSamplesPerN = optSamples opts
                , cfgAdvSteps    = optAdvSteps opts
                , cfgSlack       = optSlack opts
                , cfgNMax        = optNMax opts
                }
          rep <- generate (verifyProgram cm cfg prog)
          if optCSV opts
            then putStr (formatCSV rep)
            else putStr (formatReport rep)
          exitWith (verdictExitCode (repVerdict rep))
  where
    loadModel Nothing = pure unitModel
    loadModel (Just path) = do
      res <- loadCostModel path
      case res of
        Left err -> do
          hPutStrLn stderr ("Error in JSON cost model: " ++ err)
          exitWith (ExitFailure 4)
        Right m -> pure m
