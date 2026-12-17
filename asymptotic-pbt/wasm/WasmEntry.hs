{-# LANGUAGE ForeignFunctionInterface #-}
module WasmEntry (verifyJson) where

import GHC.Wasm.Prim (JSString, fromJSString, toJSString)
import Data.Aeson (eitherDecodeStrict, encode)
import qualified Data.ByteString.Lazy.Char8 as BL
import qualified Data.ByteString.Char8 as B
import Test.QuickCheck (generate)

import Lexer.Lexer (lexer)
import Parser.Parser (parseProgram)
import Semantics.CostModel (unitModel)
import Analysis.Orchestrator
import Report.Json (VerifyRequest(..), encodeReport, encodeError)

foreign export javascript "verifyJson"
  verifyJson :: JSString -> IO JSString

verifyJson :: JSString -> IO JSString
verifyJson input = do
  let bs = B.pack (fromJSString input)
  case eitherDecodeStrict bs of
    Left err -> pure (toJSString (BL.unpack (encodeError 4 ("Invalid JSON: " ++ err))))
    Right req ->
      case lexer (reqSource req) of
        Left lexErr -> pure (toJSString (BL.unpack (encodeError 4 ("Lexical error: " ++ lexErr))))
        Right toks ->
          case parseProgram "web.prog" toks of
            Left parseErr -> pure (toJSString (BL.unpack (encodeError 4 (show parseErr))))
            Right prog -> do
              let cm  = maybe unitModel id (reqCostModel req)
                  cfg = defaultRunConfig
                    { cfgSamplesPerN = maybe 50 id (reqSamples req)
                    , cfgAdvSteps    = maybe 25 id (reqAdvSteps req)
                    , cfgSlack       = maybe 2.0 id (reqSlack req)
                    , cfgNMax        = reqNMax req
                    }
              rep <- generate (verifyProgram cm cfg prog)
              pure (toJSString (BL.unpack (encodeReport rep)))
