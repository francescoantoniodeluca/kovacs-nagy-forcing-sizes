#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
exec lake env bash -eu -o pipefail -c '
  [[ "$(lean --version)" == *"version 4.33.1,"* ]]
  src="$PWD/Forcing.lean"
  out=$(mktemp -d)
  trap '\''rm -rf -- "$out"'\'' EXIT
  search="$out"
  IFS=: read -ra paths <<< "$LEAN_PATH"
  for p in "${paths[@]}"; do
    [[ -z "$p" ]] || search="$search:$(realpath -m "$p")"
  done
  export LEAN_PATH="$search"
  cp "$src" "$out/"
  cd "$out"
  lean -DwarningAsError=true -o Forcing.olean Forcing.lean
  leanchecker -v Forcing
  lean --stdin <<EOS | tee signature.txt
import Forcing
open Filter Topology
example (h : KovacsNagy.CGS.SourceBoolean) (k t : ℕ) (ht : t ≤ 2^k) :
    Tendsto (fun n => KovacsNagy.rho n k t) atTop (𝓝 1) :=
  KovacsNagy.CGS.kovacs_nagy_of_source h k t ht
#print KovacsNagy.Forces
#print KovacsNagy.rho
#print KovacsNagy.CGS.SourceBoolean
#print axioms KovacsNagy.CGS.kovacs_nagy_of_source
EOS
  python3 - <<"PYTHON"
from pathlib import Path
import re
name = "KovacsNagy.CGS.kovacs_nagy_of_source"
text = Path("signature.txt").read_text()
match = re.search(re.escape(chr(39) + name + chr(39)) + r" depends on axioms: \[(.*?)\]", text)
if match is None or set(match.group(1).split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit("Unexpected axiom report")
print("Signature, kernel replay and axiom check passed.")
PYTHON
'
