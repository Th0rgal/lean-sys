#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RUNS="${RUNS:-5}"
ITERS="${ITERS:-20000}"
WORK_ROOT="${WAVE3_BENCH_WORK:-${TMPDIR:-/tmp}/lean-sys-wave3-ab}"
REF_DIR="$WORK_ROOT/reference"
OUT="${1:-$ROOT_DIR/bench/wave3-results.jsonl}"
SUMMARY="${OUT%.jsonl}.summary.json"

cd "$ROOT_DIR"
SANDBOXED_ALLOW_RAW_LAKE=1 LEAN_NUM_THREADS=2 lake build

rm -rf "$REF_DIR"
mkdir -p "$REF_DIR" "$(dirname "$OUT")"
tar --exclude='./.git' --exclude='./.lake' -C "$ROOT_DIR" -cf - . | tar -C "$REF_DIR" -xf -
python3 - "$REF_DIR/LeanSys/Wave3.lean" <<'PY'
from pathlib import Path
import sys

path = Path(sys.argv[1])
source = path.read_text()
needle = "@[csimp] theorem"
count = source.count(needle)
if count != 4:
    raise SystemExit(f"expected 4 csimp declarations, found {count}")
path.write_text(source.replace(needle, "theorem"))
PY

(
  cd "$REF_DIR"
  SANDBOXED_ALLOW_RAW_LAKE=1 LEAN_NUM_THREADS=2 lake build
)

OPT_BIN="$ROOT_DIR/.lake/build/bin/lean-sys-core"
REF_BIN="$REF_DIR/.lake/build/bin/lean-sys-core"
: > "$OUT"
for _ in $(seq 1 "$RUNS"); do
  LEAN_NUM_THREADS=1 LEAN_SYS_WAVE3_REFERENCE_BUILD=1 "$REF_BIN" wave3-bench ref "$ITERS" >> "$OUT"
  LEAN_NUM_THREADS=1 "$OPT_BIN" wave3-bench opt "$ITERS" >> "$OUT"
done

python3 - "$OUT" "$SUMMARY" "$RUNS" "$ITERS" <<'PY'
from pathlib import Path
import json
import statistics
import sys

out = Path(sys.argv[1])
summary_path = Path(sys.argv[2])
runs = int(sys.argv[3])
iters = int(sys.argv[4])
rows = [json.loads(line) for line in out.read_text().splitlines() if line.strip()]
if len(rows) != 2 * runs:
    raise SystemExit(f"expected {2 * runs} rows, found {len(rows)}")
metrics = ["bloom_probe_mask", "read_word64_le", "xxh64_slice", "scan_json_quote"]
units = {
    "bloom_probe_mask": "probes_per_s",
    "read_word64_le": "bytes_per_s",
    "xxh64_slice": "mb_per_s",
    "scan_json_quote": "mb_per_s",
}
pairs = []
for run in range(runs):
    ref = rows[2 * run]
    opt = rows[2 * run + 1]
    if ref["arm"] != "ref" or opt["arm"] != "opt":
        raise SystemExit(f"run {run + 1}: arm order mismatch")
    if ref["iters"] != iters or opt["iters"] != iters:
        raise SystemExit(f"run {run + 1}: iteration mismatch")
    for row in (ref, opt):
        if not row["ok"] or row["error_count"] != 0:
            raise SystemExit(f"run {run + 1}: failed {row['arm']} arm")
        for metric in metrics:
            if row[metric]["error_count"] != 0:
                raise SystemExit(f"run {run + 1}: {row['arm']} {metric} error")
    if ref["checksum"] != opt["checksum"]:
        raise SystemExit(f"run {run + 1}: aggregate checksum mismatch")
    pair = {"run": run + 1, "checksum": ref["checksum"], "metrics": {}}
    for metric in metrics:
        if ref[metric]["checksum"] != opt[metric]["checksum"]:
            raise SystemExit(f"run {run + 1}: {metric} checksum mismatch")
        if ref[metric]["work_units"] != opt[metric]["work_units"]:
            raise SystemExit(f"run {run + 1}: {metric} work_units mismatch")
        if opt[metric][units[metric]] < ref[metric][units[metric]]:
            raise SystemExit(f"run {run + 1}: {metric} optimized arm is slower")
        pair["metrics"][metric] = {
            "ref": ref[metric][units[metric]],
            "opt": opt[metric][units[metric]],
            "speedup": opt[metric][units[metric]] / ref[metric][units[metric]],
        }
    pairs.append(pair)
summary = {
    "ok": True,
    "runs": runs,
    "iters": iters,
    "thread_count": 1,
    "checksum": rows[0]["checksum"],
    "median": {},
    "pairs": pairs,
}
for metric in metrics:
    ref_values = [pair["metrics"][metric]["ref"] for pair in pairs]
    opt_values = [pair["metrics"][metric]["opt"] for pair in pairs]
    ref_median = statistics.median(ref_values)
    opt_median = statistics.median(opt_values)
    summary["median"][metric] = {
        "unit": units[metric],
        "ref": ref_median,
        "opt": opt_median,
        "speedup": opt_median / ref_median,
    }
summary_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
print(json.dumps(summary, indent=2, sort_keys=True))
PY
