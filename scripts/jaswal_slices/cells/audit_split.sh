#!/usr/bin/env bash
# Axiom audit of a built (split) cell: `cell` and `cellAt` of MODULE may depend on propext, Classical.choice and
# Quot.sound only. The verdict is the set comparison below, never lean's exit code (#print axioms exits 0 on sorryAx).
# Prints the sha256 of every file of the cell (MODULE.lean and MODULE_*.lean) so the verdict is bound to the bytes.
# usage: audit_split.sh MODULE NAMESPACE      exit 0 = PASS
set -u; cd "$(dirname "$0")/../../.."; M=$1; N=$2; f=${M//.//}
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
printf 'import %s\n#print axioms %s.cell\n#print axioms %s.cellAt\n' "$M" "$N" "$N" > "$t/Ax.lean"
lake env lean "$t/Ax.lean" > "$t/out" 2>&1
n=$(grep -c "depends on axioms" "$t/out")
ax=$(tr '\n' ' ' < "$t/out" | grep -o 'depends on axioms: \[[^]]*\]' | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | sort -u | grep .)
bad=$(echo "$ax" | grep -vxE 'propext|Classical\.choice|Quot\.sound')
for x in "$f".lean "$f"_*.lean; do [ -f "$x" ] && sha256sum "$x"; done
if [ "$n" = 2 ] && [ -z "$bad" ]; then echo "AUDIT PASS $M axioms: $(echo $ax)"; exit 0; fi
echo "AUDIT FAIL $M (statements found: $n of 2; axioms: $(echo $ax))"; grep -i "error" "$t/out" | head -3; exit 1
