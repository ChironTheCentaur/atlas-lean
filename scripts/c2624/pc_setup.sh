#!/bin/bash
# pc_setup.sh: set up the c2624 sign-test run in WSL (idempotent; rerun after a restart).
# Layout under H (default /root/c2624w): atlas-lean checkout of the tools branch (its MathlibExtTest tree also
# receives the generated piece modules), venv H/d4env (python-flint 0.8.0), deposit at H/dep, run dir H/run.
# Needs: git, curl, python3 with venv, unzip, gh (authenticated) for the deposit download.
set -eu
H=${C2624_HOME:-/root/c2624w}; BR=claude/project-thread-71n0jt
URL=https://github.com/chironthecentaur/atlas-lean
ZIPSHA=48ee4eb047ff624a0fef64f8f987696c36b30c901d5fb7dd92d3039d80fa9580   # sha256 of release v1 Downloads.zip (= BB7-real-fields/inputs.sha256)
mkdir -p $H; cd $H
[ -x $HOME/.elan/bin/lake ] || curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH
git -C atlas-lean rev-parse HEAD >/dev/null 2>&1 || git clone --depth 1 --branch $BR $URL atlas-lean
cd atlas-lean && lake exe cache get && lake build MathlibExt.RingTheory.MvPolynomial.PackedBernstein && cd $H
if ! [ -f dep/sphere-packing-dimension-4-data/MANIFEST.tsv ]; then
  [ -f Downloads.zip ] || gh release download v1 -R chironthecentaur/jaswal-sp4-data -p Downloads.zip
  echo "$ZIPSHA  Downloads.zip" | sha256sum -c -
  mkdir -p dep/z && (cd dep/z && unzip -qo $H/Downloads.zip) && (cd dep && unzip -qo z/sphere-packing-dimension-4-data.zip)
fi
[ -x d4env/bin/python ] || { python3 -m venv d4env && d4env/bin/pip install -q python-flint==0.8.0; }
mkdir -p run
echo SETUP OK
