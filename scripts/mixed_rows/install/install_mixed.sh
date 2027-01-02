#!/usr/bin/env bash
# Install the spot VM's mixedA/mixedB build outputs (vmq-1231, gate PASS at c22526abff) into a checkout
# of #1012 that has merged #1709, and check that Lake replays them without rebuilding.
#
#   bash scripts/mixed_rows/install/install_mixed.sh OLEAN_TAR [REPLAY_TAR]
#
# Run from the repository root, with lake on PATH and vm.max_map_count >= 1048576.
#   OLEAN_TAR   mixed-oleans.tar.zst (the 3012 files of OLEANS.sha256: .olean/.olean.private/.olean.server + .hash)
#   REPLAY_TAR  optional: the other Lake artifacts of the same 502 modules (.ilean, .ir, .ir.sig, .trace with their
#               .hash files, ir/*.c.hash and ir/*.c, which may be empty), with its own SHA256SUMS inside.
#               Without it Lake reports the rows out of date (tested: .olean* alone is not enough for
#               `lake build --no-build`), and the script stops after the hash checks; the oleans can then
#               still be used with the `lake env lean -o` method.
# Never overwrites an existing file: a file already present with other bytes is listed and fails the run.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); PIN=c22526abffcb93a9b795e6b1734512c0464dc650
fail(){ echo "FAIL: $*"; echo "INSTALL RESULT: FAIL"; exit 1; }
OT=${1:?usage: install_mixed.sh OLEAN_TAR [REPLAY_TAR]}; RT=${2:-}
command -v lake >/dev/null || fail "lake not on PATH"
echo "install_mixed.sh sha256 $(sha256sum "$0" | cut -c1-16)  HEAD $(git rev-parse HEAD)  $(date -u +%FT%TZ)"

# 0. stage the row sources first (sha256-bound, refuses to overwrite tracked files); the closure walk reads them
bash scripts/mixed_rows/stage_mixed_rows.sh || fail "stage"
# 1. the tree: contains the pinned commit, and the import closure (in this tree) of the 502 recorded modules, plus the
#    toolchain and the Mathlib pin, have the pinned bytes. (The VM also built the hypotheses file's closure, but the tar
#    only ships these 502 modules, so only their own closure matters.)
git merge-base --is-ancestor $PIN HEAD || fail "HEAD does not contain $PIN"
paths=$(python3 -I - "$here/OLEANS.sha256" <<'PY'
import os, re, sys
todo = [l.split()[1][len('.lake/build/lib/lean/'):-len('.olean')] for l in open(sys.argv[1]) if l.rstrip().endswith('.olean')]
seen = set()
while todo:
    m = todo.pop()
    f = m + '.lean'
    if m in seen or not os.path.isfile(f): continue
    seen.add(m)
    for line in open(f, encoding='utf-8'):
        r = re.match(r'\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', line)
        if r: todo.append(r.group(1).replace('.', '/'))
print(len(seen), file=sys.stderr)
print('\n'.join(sorted(s + '.lean' for s in seen)))
PY
)
n=$(echo "$paths" | wc -l); [ "$n" -ge 502 ] || fail "closure walk found only $n files"
d=$(git diff --name-only $PIN -- $paths lean-toolchain lake-manifest.json lakefile.toml lakefile.lean | wc -l)
[ "$d" = 0 ] && echo "1 import closure of the 502 modules ($n files) + toolchain/manifest = $PIN bytes: OK" || fail "$d files differ from $PIN: $(git diff --name-only $PIN -- $paths lean-toolchain lake-manifest.json | head -5)"
[ -z "$(git status --porcelain --untracked-files=no)" ] || fail "tracked tree not clean"


# 3. the archives
read -r want_sha want_size < "$here/TAR.sha256"
[ "$(stat -c %s "$OT")" = "$want_size" ] || fail "olean tar size $(stat -c %s "$OT") != $want_size"
[ "$(sha256sum "$OT" | cut -d' ' -f1)" = "$want_sha" ] || fail "olean tar sha256 differs"
echo "3 olean tar size + sha256 = VM record: OK"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
case "$OT" in *.zst) tar -I zstd -xf "$OT" -C "$T";; *) tar -xzf "$OT" -C "$T";; esac || fail "untar"
rec=$(find "$T" -name OLEANS.sha256 | head -1); [ -n "$rec" ] || fail "no OLEANS.sha256 in the tar"
cmp -s "$rec" "$here/OLEANS.sha256" || fail "tar's OLEANS.sha256 differs from the committed record"
# The listed paths are relative to the directory that holds them, which need not be the record's own directory
# (the VM's tar has the record under work/gate_out/ and the files at the tar root): walk up from the record to $T.
findroot(){ local list=$1 top=$2 f d; f=$(awk '$2 != "OLEANS.sha256" && $2 != "SHA256SUMS" {print $2; exit}' "$list")
  d=$(dirname "$list"); while :; do [ -f "$d/$f" ] && { echo "$d"; return 0; }; [ "$d" = "$top" ] && return 1; d=$(dirname "$d"); done; }
root=$(findroot "$rec" "$T") || fail "no directory under the tar holds the record's first file"
(cd "$root" && sha256sum --quiet -c "$rec") || fail "olean hashes"
lists=("$rec"); roots=("$root")
echo "3 $(wc -l < "$rec") olean files match the record: OK"
if [ -n "$RT" ]; then
  R2=$T/replay; mkdir -p "$R2"
  case "$RT" in *.zst) tar -I zstd -xf "$RT" -C "$R2";; *) tar -xzf "$RT" -C "$R2";; esac || fail "untar replay"
  s2=$(find "$R2" -name SHA256SUMS | head -1); [ -n "$s2" ] || fail "no SHA256SUMS in the replay tar"
  r2=$(findroot "$s2" "$R2") || fail "no directory under the replay tar holds its first file"
  (cd "$r2" && sha256sum --quiet -c "$s2") || fail "replay hashes"
  echo "3 $(wc -l < "$s2") replay files match their SHA256SUMS: OK"
  lists+=("$s2"); roots+=("$r2")
fi

# 4. install, no overwrite. A file already present with other bytes fails the run, except a non-.olean* artifact
#    (.c, .trace, .ilean, .ir ...) of a module whose local .olean* files all equal the VM's: that module was already
#    built here from the same sources, so its local artifacts are kept (they match the local traces) and listed.
new=0; same=0; clash=""; kept=""
for i in "${!lists[@]}"; do L=${lists[$i]}; src=${roots[$i]}
  while read -r h f; do case "$f" in OLEANS.sha256|SHA256SUMS) continue;; esac
    if [ -e "$f" ]; then
      if cmp -s "$src/$f" "$f"; then same=$((same+1))
      else
        case "$f" in *.olean|*.olean.*) clash="$clash $f";;
          *) m=${f#.lake/build/lib/lean/}; m=${m#.lake/build/ir/}; m=${m%%.*}; ok=1
             for x in olean olean.hash olean.private olean.private.hash olean.server olean.server.hash; do
               g=.lake/build/lib/lean/$m.$x; [ -e "$g" ] && [ -e "${roots[0]}/$g" ] && cmp -s "$g" "${roots[0]}/$g" || ok=0; done
             [ $ok = 1 ] && kept="$kept $f" || clash="$clash $f";;
        esac
      fi
    else mkdir -p "$(dirname "$f")"; cp -p "$src/$f" "$f"; new=$((new+1)); fi
  done < "$L"
done
echo "4 installed $new files, $same already identical, $(echo $kept | wc -w) local artifacts kept (module oleans identical):$(echo $kept | head -c 400)"
[ -z "$clash" ] || fail "present with other bytes (not overwritten):$(echo $clash | head -c 600)"

# 5. Lake replays the two test twins without building anything
P=MathlibExtTest.Geometry.SpherePackingDimensionFour.Reduction
lake build --no-build $P.MixedA $P.MixedB > "$T/nb.log" 2>&1; r=$?
if [ $r != 0 ]; then
  [ -n "$RT" ] && fail "lake --no-build exit $r even with the replay tar: $(grep -m3 error "$T/nb.log")"
  echo "5 lake --no-build exit $r: the .olean files alone do not replay (expected without REPLAY_TAR)."
  echo "INSTALL RESULT: OLEANS INSTALLED, NOT REPLAYABLE (get the replay tar, or use lake env lean -o)"; exit 2
fi
echo "5 lake --no-build of both test twins: exit 0, nothing to rebuild: OK"
# plant: append a comment to one staged row source; --no-build must go red, then restore it byte-identical.
# (Hiding an .olean.hash is NOT a plant: Lake recomputes it and stays green, tested.)
pf=MathlibExt/Geometry/SpherePackingDimensionFour/Reduction/MixedB30/Row.lean
h0=$(sha256sum "$pf"); cp -p "$pf" "$T/plant.lean"; echo "-- plant" >> "$pf"
lake build --no-build $P.MixedB >/dev/null 2>&1; pr=$?; cp -p "$T/plant.lean" "$pf"
[ "$(sha256sum "$pf")" = "$h0" ] || fail "plant restore"
[ $pr != 0 ] && echo "5 PLANT comment appended to MixedB30/Row.lean: --no-build exit $pr: RED-OK" || fail "plant not caught"
lake build --no-build $P.MixedA $P.MixedB >/dev/null 2>&1 || fail "not green after plant restore"

# 6. re-elaborate the two test twins here (their #guard_msgs pin the 3 standard axioms)
for t in MixedA MixedB; do
  lake env lean MathlibExtTest/Geometry/SpherePackingDimensionFour/Reduction/$t.lean > "$T/$t.log" 2>&1; r=$?
  { [ $r = 0 ] && ! grep -q "error" "$T/$t.log"; } || fail "$t twin: exit $r $(grep -m2 error "$T/$t.log")"
  echo "6 lake env lean $t twin: exit 0, no error (axiom pins hold)"
done
echo "INSTALL RESULT: PASS"
