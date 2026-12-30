const EXAMPLES = {
  custom: "",
  "div-consistent": `program division
size n
inputs {
  n := n;
  m := choose [1 .. n + 1];
  r := n;
  q := 0;
}
complexity O(n)
constant 12 from 3
while (m <= r) do {
  r := r - m;
  q := q + 1
}`,

  "div-violated": `program division
size n
inputs {
  n := n;
  m := choose [1 .. n + 1];
  r := n;
  q := 0;
}
complexity O(n)
constant 11 from 3
while (m <= r) do {
  r := r - m;
  q := q + 1
}`,

  "div-trend": `program division
size n
inputs {
  n := n;
  m := choose [1 .. n + 1];
  r := n;
  q := 0;
}
complexity O(1)
constant 100000 from 3
while (m <= r) do {
  r := r - m;
  q := q + 1
}`,

  "div-calibrated": `program division
size n
inputs {
  n := n;
  m := choose [1 .. n + 1];
  r := n;
  q := 0;
}
complexity O(n)
while (m <= r) do {
  r := r - m;
  q := q + 1
}`,

  halving: `program halving
size n
inputs {
  m := n;
}
complexity O(log n)
constant 12 from 2
while (m > 1) do {
  m := m / 2
}`,

  nlogn: `program nlogn
size n
inputs {
  n := n;
  i := 0;
  m := 0;
}
complexity O(n log n)
constant 20 from 4
while (i < n) do {
  m := n;
  while (m > 1) do {
    m := m / 2
  };
  i := i + 1
}`,

  nested: `program nested
size n
inputs {
  n := n;
  i := 0;
  j := 0;
}
complexity O(n^2)
constant 20 from 2
while (i < n) do {
  j := 0;
  while (j < n) do {
    j := j + 1
  };
  i := i + 1
}`,

  "quadratic-sum": `program quadraticSum
size n
inputs {
  n := n;
  s := 0;
  i := 0;
  k := 0;
}
complexity O(n^2)
constant 20 from 2
while (i < n) do {
  k := 0;
  while (k < n) do {
    s := s + 1;
    k := k + 1
  };
  i := i + 1
}`,

  "range-filter": `program rangeFilter
size n
inputs {
  n := n;
  i := 0;
  j := 0;
  l := choose [0 .. n];
  u := choose [l .. n];
  x := choose [0 .. n];
}
complexity O(n)
constant 28 from 2
while (i < n) do {
  if (l <= x && x <= u) then {
    j := j + 1
  } else {
    j := j + 0
  };
  i := i + 1
}`,

  sequential: `program sequential
size n
inputs {
  n := n;
  i := 0;
  j := 0;
}
complexity O(n)
constant 20 from 2
while (i < n) do {
  i := i + 1
};
j := 0;
while (j < n) do {
  j := j + 1
}`,
};

const els = {
  status: document.getElementById("status"),
  exampleSelect: document.getElementById("example-select"),
  sourceEditor: document.getElementById("source-editor"),
  samples: document.getElementById("param-samples"),
  advSteps: document.getElementById("param-adv"),
  slack: document.getElementById("param-slack"),
  nMax: document.getElementById("param-nmax"),
  cmFile: document.getElementById("cost-model-file"),
  cmJson: document.getElementById("cost-model-json"),
  downloadCmBtn: document.getElementById("download-cm-btn"),
  runBtn: document.getElementById("run-btn"),
  csvBtn: document.getElementById("csv-btn"),
  outTitle: document.getElementById("out-title"),
  outMeta: document.getElementById("out-meta"),
  outBadge: document.getElementById("out-badge"),
  outMessage: document.getElementById("out-message"),
  outWitness: document.getElementById("out-witness"),
  chartWrap: document.getElementById("chart-wrap"),
  chart: document.getElementById("loglog-chart"),
  tableWrap: document.getElementById("table-wrap"),
  tbody: document.getElementById("obs-tbody"),
};

els.sourceEditor.value = EXAMPLES[els.exampleSelect.value] ?? "";

els.exampleSelect.addEventListener("change", () => {
  els.sourceEditor.value = EXAMPLES[els.exampleSelect.value] ?? "";
});

const DEFAULT_COST_MODEL = {
  cst: 1,
  var: 1,
  array: 1,
  add: 1,
  sub: 1,
  mul: 1,
  divCost: 1,
  pow: 1,
  bool: 1,
  eq: 1,
  ne: 1,
  lt: 1,
  gt: 1,
  le: 1,
  ge: 1,
  neg: 1,
  andCost: 1,
  orCost: 1,
  skip: 1,
  assignV: 1,
  assignA: 1,
};

els.cmFile.addEventListener("change", async (e) => {
  const file = e.target.files?.[0];
  if (!file) return;
  els.cmJson.value = await file.text();
});

els.downloadCmBtn.addEventListener("click", () => {
  const raw = els.cmJson.value.trim();

  let formatted;
  if (raw.length === 0) {
    formatted = JSON.stringify(DEFAULT_COST_MODEL, null, 2) + "\n";
  } else {
    try {
      formatted = JSON.stringify(JSON.parse(raw), null, 2) + "\n";
    } catch (err) {
      renderError(`CostModel JSON inválido: ${err.message}`);
      return;
    }
  }

  const blob = new Blob([formatted], { type: "application/json;charset=utf-8" });
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url;
  a.download = raw.length === 0 ? "unit-cost-model.json" : "cost-model.json";
  a.click();
  URL.revokeObjectURL(url);
});

const worker = new Worker("./worker.js", { type: "module" });
let reqCounter = 0;
let lastReport = null;

worker.onmessage = (event) => {
  const msg = event.data;
  if (msg.type === "status") {
    els.status.textContent = msg.text;
    return;
  }
  els.runBtn.disabled = false;
  if (msg.type === "error") {
    els.status.textContent = "Erro no Worker";
    renderError(msg.error);
    return;
  }
  els.status.textContent = `Concluído (exit code ${msg.data.exitCode})`;
  renderReport(msg.data);
};

els.runBtn.addEventListener("click", () => {
  let costModel = null;
  const cmRaw = els.cmJson.value.trim();
  if (cmRaw.length > 0) {
    try {
      costModel = JSON.parse(cmRaw);
    } catch (err) {
      renderError(`CostModel JSON inválido: ${err.message}`);
      return;
    }
  }

  const nMaxRaw = els.nMax.value.trim();
  const payload = {
    source: els.sourceEditor.value,
    costModel,
    samples: Number(els.samples.value) || 50,
    advSteps: Number(els.advSteps.value),
    slack: Number(els.slack.value) || 2.0,
    nMax: nMaxRaw ? Number(nMaxRaw) : null,
  };

  els.runBtn.disabled = true;
  els.status.textContent = "Enviando para o Web Worker...";
  worker.postMessage({ id: ++reqCounter, payload });
});

els.csvBtn.addEventListener("click", () => {
  if (!lastReport || !lastReport.observations.length) return;
  const lines = ["n,M_n,ratio"];
  for (const o of lastReport.observations) {
    lines.push(`${o.size},${o.cost},${o.ratio.toFixed(6)}`);
  }
  const blob = new Blob([lines.join("\n") + "\n"], { type: "text/csv;charset=utf-8" });
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url;
  a.download = `${lastReport.programName || "report"}.csv`;
  a.click();
  URL.revokeObjectURL(url);
});

function badgeClass(exitCode, verdict) {
  if (exitCode === 0 && verdict === "consistente") return "badge-ok";
  if (exitCode === 0 || exitCode === 2) return "badge-warn";
  return "badge-err";
}

function growthValue(annotation, n) {
  const x = Math.max(1, n);
  if (annotation === "O(Const)") return 1;
  if (annotation === "O(Log)") return Math.log2(x);
  if (annotation === "O(Lin)") return x;
  if (annotation === "O(NLogN)") return x * Math.log2(x);
  if (annotation === "O(Exp)") return Math.pow(2, x);
  const poly = annotation.match(/O\(Poly\s+(\d+)\)/);
  if (poly) return Math.pow(x, Number(poly[1]));
  return x;
}

function renderError(message) {
  lastReport = null;
  els.csvBtn.disabled = true;
  els.outTitle.textContent = "Falha na execução";
  els.outMeta.textContent = "";
  els.outBadge.textContent = "erro";
  els.outBadge.className = "badge badge-err";
  els.outMessage.innerHTML = `<strong>Detalhes</strong>${escapeHtml(message)}`;
  els.outMessage.classList.remove("hidden");
  els.outWitness.classList.add("hidden");
  els.chartWrap.classList.add("hidden");
  els.tableWrap.classList.add("hidden");
}

function renderReport(rep) {
  lastReport = rep;
  els.outTitle.textContent = rep.programName || "Programa";
  els.outMeta.textContent = rep.ok
    ? `${rep.annotation} · c = ${rep.constant.toFixed(4)} (n0 = ${rep.n0}, ${rep.calibrated ? "calibrado" : "fixado"})`
    : "Erro de entrada / parse";

  els.outBadge.textContent = rep.verdict;
  els.outBadge.className = `badge ${badgeClass(rep.exitCode, rep.verdict)}`;

  const diagText = rep.diagnosis ? ` (melhor ajuste: ${rep.diagnosis})` : "";
  const msgTitle = rep.verdict === "consistente" ? "Ressalva lógica" : "Diagnóstico / Nota";
  els.outMessage.innerHTML = `<strong>${msgTitle}</strong>${escapeHtml(rep.message + diagText)}`;
  els.outMessage.classList.remove("hidden");

  if (rep.witness) {
    const statePairs = Object.entries(rep.witness.state || {})
      .map(([k, v]) => `${k}=${v}`)
      .join(", ");
    els.outWitness.innerHTML =
      `<strong>Contraexemplo reduzido</strong>` +
      `n = ${rep.witness.size}, custo = ${rep.witness.cost}` +
      (statePairs ? ` · estado: <code>${escapeHtml(statePairs)}</code>` : "");
    els.outWitness.classList.remove("hidden");
  } else {
    els.outWitness.classList.add("hidden");
  }

  const obs = rep.observations || [];
  els.csvBtn.disabled = obs.length === 0;

  if (obs.length > 0) {
    els.tbody.innerHTML = obs
      .map(
        (o) =>
          `<tr><td>${o.size}</td><td>${o.cost}</td><td>${o.ratio.toFixed(4)}</td></tr>`
      )
      .join("");
    els.tableWrap.classList.remove("hidden");
    renderLogLogChart(obs, rep.annotation, rep.constant);
    els.chartWrap.classList.remove("hidden");
  } else {
    els.tableWrap.classList.add("hidden");
    els.chartWrap.classList.add("hidden");
  }
}

function renderLogLogChart(obs, annotation, constant) {
  const svg = els.chart;
  const W = 560, H = 300;
  const pad = { top: 20, right: 20, bottom: 42, left: 62 };
  const innerW = W - pad.left - pad.right;
  const innerH = H - pad.top - pad.bottom;

  const points = obs.map((o) => ({
    n: o.size,
    m: Math.max(1e-9, o.cost),
    bound: Math.max(1e-9, constant * growthValue(annotation, o.size)),
  }));

  const logXs = points.map((p) => Math.log10(p.n));
  const logYs = points.flatMap((p) => [Math.log10(p.m), Math.log10(p.bound)]);

  const minX = Math.min(...logXs);
  const maxX = Math.max(...logXs) === minX ? minX + 1 : Math.max(...logXs);
  const minY = Math.floor(Math.min(...logYs) * 10) / 10;
  const maxY = Math.ceil(Math.max(...logYs) * 10) / 10 === minY
    ? minY + 1
    : Math.ceil(Math.max(...logYs) * 10) / 10;

  const sx = (n) => pad.left + ((Math.log10(n) - minX) / (maxX - minX)) * innerW;
  const sy = (y) => pad.top + innerH - ((Math.log10(y) - minY) / (maxY - minY)) * innerH;

  const mPath = points
    .map((p, i) => `${i === 0 ? "M" : "L"} ${sx(p.n).toFixed(1)} ${sy(p.m).toFixed(1)}`)
    .join(" ");
  const bPath = points
    .map((p, i) => `${i === 0 ? "M" : "L"} ${sx(p.n).toFixed(1)} ${sy(p.bound).toFixed(1)}`)
    .join(" ");

  const formatXTicks = (n) => {
    const exp = Math.log2(n);
    if (Number.isInteger(exp) && exp >= 0) {
      return `2<tspan dy="-4" font-size="7">${exp}</tspan>`;
    }
    return n >= 1000 ? n.toExponential(0) : `${n}`;
  };

  const minSpacing = 22;
  const stride = Math.max(1, Math.ceil((points.length * minSpacing) / innerW));

  const xTicks = points
    .filter((_, i) => i % stride === 0 || i === points.length - 1)
    .map((p) => {
      const x = sx(p.n).toFixed(1);
      return `<text x="${x}" y="${H - 22}" text-anchor="middle" font-size="9.5" fill="#656d76">${formatXTicks(p.n)}</text>`;
    })
    .join("");

  const yTickSteps = 4;
  let yTicks = "";
  for (let i = 0; i <= yTickSteps; i++) {
    const val = minY + (i / yTickSteps) * (maxY - minY);
    const yPos = pad.top + innerH - (i / yTickSteps) * innerH;
    const label = Math.pow(10, val) >= 1000
      ? Math.pow(10, val).toExponential(1)
      : Math.pow(10, val).toFixed(0);
    yTicks += `<line x1="${pad.left}" y1="${yPos.toFixed(1)}" x2="${W - pad.right}" y2="${yPos.toFixed(1)}" stroke="#eef1f4" />`;
    yTicks += `<text x="${pad.left - 8}" y="${(yPos + 3).toFixed(1)}" text-anchor="end" font-size="10" fill="#656d76">${label}</text>`;
  }

  const dots = points
    .map(
      (p) =>
        `<circle cx="${sx(p.n).toFixed(1)}" cy="${sy(p.m).toFixed(1)}" r="3.5" fill="#0969da"><title>n=${p.n}, M(n)=${p.m}, c·g(n)=${p.bound.toFixed(2)}</title></circle>`
    )
    .join("");

  svg.innerHTML = `
    ${yTicks}
    <line x1="${pad.left}" y1="${pad.top}" x2="${pad.left}" y2="${H - pad.bottom}" stroke="#8c959f" />
    <line x1="${pad.left}" y1="${H - pad.bottom}" x2="${W - pad.right}" y2="${H - pad.bottom}" stroke="#8c959f" />
    <path d="${bPath}" fill="none" stroke="#cf222e" stroke-width="2" stroke-dasharray="6 4" />
    <path d="${mPath}" fill="none" stroke="#0969da" stroke-width="2" />
    ${dots}
    ${xTicks}
    <text x="${pad.left + innerW / 2}" y="${H - 6}" text-anchor="middle" font-size="11" fill="#1f2328">n (escala log, potências de 2)</text>
    <text x="14" y="${pad.top + innerH / 2}" text-anchor="middle" font-size="11" fill="#1f2328" transform="rotate(-90 14 ${pad.top + innerH / 2})">Custo (escala log)</text>
  `;
}

function escapeHtml(str) {
  return String(str)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;");
}