#!/bin/bash
# Planted test of ir_stub.sh on a 3-module Lake project (toolchain of the repo, default v4.36.0). PASS needs:
# after ir_stub, `lake build --no-build` says up to date and a new downstream module builds WITHOUT rebuilding the
# stubbed modules; plant: a removed .c must make --no-build fail (so the up-to-date check really looks at ir/).
set -u
TC=${TC:-leanprover/lean4:v4.36.0}; W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; H=$(cd "$(dirname "$0")" && pwd)
mk() { mkdir -p $1/T; cd $1; echo "$TC" > lean-toolchain
  printf 'name = "T"\ndefaultTargets = ["T"]\n[[lean_lib]]\nname = "T"\n' > lakefile.toml
  echo 'def a : Nat := 41' > T/A.lean; printf 'import T.A\ntheorem b : a + 1 = 42 := by decide\n' > T/B.lean
  printf 'import T.B\n' > T.lean; lake build >/dev/null 2>&1 || { echo "base build failed"; echo FAIL; exit 1; }; cd - >/dev/null; }
ok=1
mk $W/p; out=$(bash $H/ir_stub.sh $W/p); echo "$out"; [[ $out == "IRSTUB "[1-9]* ]] || ok=0
[ "$(stat -c %s $W/p/.lake/build/ir/T/A.c)" = 0 ] || ok=0
(cd $W/p && lake build --no-build 2>&1 | grep -q "up-to-date") || { echo "no-build not up to date after stub"; ok=0; }
printf 'import T.B\ntheorem c : a + 2 = 43 := by decide\n' > $W/p/T/C.lean; printf 'import T.B\nimport T.C\n' > $W/p/T.lean
log=$(cd $W/p && lake build 2>&1); grep -q "Built T.C" <<<"$log" || { echo "C not built"; ok=0; }
grep -qE "Built T\.(A|B)\b" <<<"$log" && { echo "stubbed module rebuilt"; ok=0; }
mk $W/q; rm -f $W/q/.lake/build/ir/T/A.c
(cd $W/q && lake build --no-build >/dev/null 2>&1) && (cd $W/q && lake build --no-build 2>&1 | grep -q "up-to-date") && { echo "plant not caught"; ok=0; }
[ $ok = 1 ] && echo PASS || echo FAIL
