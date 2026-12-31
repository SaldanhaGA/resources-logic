import { WASI, OpenFile, File, ConsoleStdout } from "https://esm.sh/@bjorn3/browser_wasi_shim";
import ghc_wasm_jsffi from "./ghc_wasm_jsffi.js";

let exportsPromise = null;

async function initWasm() {
  const wasi = new WASI(
    [],
    [],
    [
      new OpenFile(new File([])),
      ConsoleStdout.lineBuffered((msg) => console.log("[wasm]", msg)),
      ConsoleStdout.lineBuffered((msg) => console.warn("[wasm:stderr]", msg)),
    ]
  );

  const instanceExports = {};
  const { instance } = await WebAssembly.instantiateStreaming(
    fetch("./asymptotic-pbt-wasm.wasm"),
    {
      wasi_snapshot_preview1: wasi.wasiImport,
      ghc_wasm_jsffi: ghc_wasm_jsffi(instanceExports),
    }
  );

  Object.assign(instanceExports, instance.exports);
  wasi.initialize(instance);
  if (typeof instance.exports.hs_init === "function") {
    instance.exports.hs_init(0, 0);
  }
  return instance.exports;
}

self.onmessage = async (event) => {
  const { id, payload } = event.data;
  try {
    if (!exportsPromise) {
      self.postMessage({ type: "status", text: "Initializing WebAssembly runtime..." });
      exportsPromise = initWasm();
    }
    const exports = await exportsPromise;
    self.postMessage({ type: "status", text: "Running verification..." });

    const rawResponse = await exports.verifyJson(JSON.stringify(payload));
    const parsed = JSON.parse(rawResponse);
    self.postMessage({ type: "result", id, data: parsed });
  } catch (err) {
    self.postMessage({
      type: "error",
      id,
      error: err instanceof Error ? err.message : String(err),
    });
  }
};
