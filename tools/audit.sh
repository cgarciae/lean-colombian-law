#!/usr/bin/env bash
# Trust-minimization audit for lean-colombian-law:
#   1. Rejects sorry, native_decide, custom axioms, @[extern, or implemented_by in CoLaw/*.lean.
#   2. Runs `lake env lean Audit.lean` and fails if any theorem rests on anything beyond
#      Lean's three standard axioms (propext, Classical.choice, Quot.sound).
set -euo pipefail
cd "$(dirname "$0")/.."

export PATH="$HOME/.elan/bin:$PATH"
LAKE="${LAKE:-lake}"

python3 - <<'PY'
import re
from pathlib import Path

bad = []
for p in sorted(Path("CoLaw").glob("*.lean")) + [Path("Audit.lean")]:
    if not p.exists():
        continue
    code = re.sub(r"`[^`\n]*`", "", p.read_text("utf-8"))
    code = re.sub(r"/-.*?-/", "", code, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    if re.search(r"\bsorry\b|\bnative_decide\b|^\s*axiom\s|@\[extern|\bimplemented_by\b", code, re.M):
        bad.append(str(p))
if bad:
    raise SystemExit(f"Forbidden construct found in: {bad}")
print("[1/2] Static scan clean: zero sorry, native_decide, custom axiom, @[extern, implemented_by.")
PY

out=$("$LAKE" env lean Audit.lean)
echo "$out"
extra=$(echo "$out" | tr '\n' ' ' | grep -oE '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' | sort -u | grep -v '^$' | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' || true)
if [ -n "$extra" ]; then
  echo "Unexpected axioms detected: $extra" >&2
  exit 1
fi
echo "[2/2] Axiom audit passed: all audited theorems depend only on Lean's standard axioms."
