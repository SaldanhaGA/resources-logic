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
  <$> argument str (metavar "FILE" <> help "Programa anotado (.prog)")
  <*> optional (strOption (long "cost-model" <> short 'c' <> metavar "JSON" <> help "Arquivo JSON com pesos do modelo de custo"))
  <*> option auto (long "samples" <> short 's' <> value 50 <> showDefault <> help "Amostras por tamanho n")
  <*> option auto (long "adv-steps" <> short 'a' <> value 25 <> showDefault <> help "Passos de busca adversarial por n")
  <*> option auto (long "slack" <> value 2.0 <> showDefault <> help "Fator de folga s na calibracao")
  <*> optional (option auto (long "n-max" <> metavar "INT" <> help "Tamanho maximo n_max"))
  <*> switch (long "csv" <> help "Imprime tabela de observacoes em formato CSV")

main :: IO ()
main = do
  opts <- execParser (info (cliParser <**> helper)
            (fullDesc <> progDesc "Verificacao empirica de complexidade assintotica com PBT"))
  cm <- loadModel (optCostFile opts)
  src <- readFile (optFile opts)
  case lexer src of
    Left lexErr -> do
      hPutStrLn stderr ("Erro lexico: " ++ lexErr)
      exitWith (ExitFailure 4)
    Right toks ->
      case parseProgram (optFile opts) toks of
        Left parseErr -> do
          hPutStrLn stderr ("Erro sintatico: " ++ show parseErr)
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
          hPutStrLn stderr ("Erro no modelo de custo JSON: " ++ err)
          exitWith (ExitFailure 4)
        Right m -> pure m