#!/usr/bin/env bash
# Run from the repository root after fetching the pinned dependencies.
set -euo pipefail
cd "$(dirname "$0")/../lean"
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
# Lake supplies the dependency search path. Our new objects come first.
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
lean --version | tee "$out/version.txt"
grep -Fq 'version 4.33.1,' "$out/version.txt"
rev=$(git -C .lake/packages/mathlib rev-parse HEAD)
echo "mathlib $rev"
test "$rev" = 0df444a360eaa60ab8c11dca51a86af692955474
for m in Contact Exchange Average Visibility Scale Plateau Resources Lucky Recovery Transfer Packing Select Letters Arena Maximum Program Integral Routes Transit Layered LinearFlow Recording Channels Protocol Automaton Portal FiniteLaw ThinLabels Pure Conclusion Subroll Stopping Observe Dynamic; do
  if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|partial_fixpoint|sorryAx)\b' "$m.lean"; then
    echo "Disallowed placeholder or declaration in $m" >&2; exit 1
  fi
  echo "Checking $m"
  lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean" | tee "$out/$m.txt"
  expect=$(grep -c '^#print axioms ' "$m.lean" || true)
  actual=$(grep -Ec "^'[^']+' (does not depend on any axioms|depends on axioms: \[((propext, )?(Classical\.choice, )?Quot\.sound|propext|Classical\.choice|propext, Classical\.choice)\])$" "$out/$m.txt" || true)
  test "$expect" = "$actual"
done
test "$(grep -hE 'depends on axioms:|does not depend on any axioms' "$out"/*.txt | wc -l)" = 91
for th in charge contacts isolate Dist.lucky Packing.letter Recovery.transfer Levels.upgrade Network.Program.expand Levels.launch Levels.level_step Levels.threshold Levels.cutoff Levels.FiniteDP.cutoff; do
  grep -Fq "'Cutoff.$th' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.txt
done
echo "PASS: 34 modules; 91 axiom reports; fresh local objects."
