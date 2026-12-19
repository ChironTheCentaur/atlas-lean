#!/bin/bash
# pc_setup.sh: set up the c2725 chart batch in WSL on Sky's PC (idempotent; rerun after a restart).
# Layout under H (default /root/c2725w): atlas-lean checkout of the tools branch, results branch checkout,
# R = H/run (tools/, done/, fail/, gen/, logs/), venv H/d4env, Jaswal deposit at H/src/data.
# The deposit zip must be at H/Downloads.zip first (gh release download, see HANDOFF.md).
set -eu
H=${C2725_HOME:-/root/c2725w}; BR=claude/project-thread-750zaj; RES=claude/project-thread-750zaj-pc
URL=https://github.com/chironthecentaur/atlas-lean
mkdir -p $H; cd $H
[ -x $HOME/.elan/bin/lake ] || curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH=$HOME/.elan/bin:$PATH
git -C atlas-lean rev-parse HEAD >/dev/null 2>&1 || git clone --depth 1 --branch $BR $URL atlas-lean
cd atlas-lean; lake exe cache get
lake build MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Data.F27_25 \
  MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.TripleEx \
  MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Triples.C2725.Common \
  MathlibExt.RingTheory.MvPolynomial.PackedBernsteinHomBig
cd $H
mkdir -p run/done run/fail run/gen run/logs; rm -rf run/tools; cp -r atlas-lean/scripts/c2725 run/tools
# results branch: one commit per finished chart (done marker + tarball of its modules)
if ! git -C results rev-parse HEAD >/dev/null 2>&1; then
  git clone --depth 1 --branch $BR $URL results && (cd results && git checkout -B $RES)
fi
# finished charts already published (by this PC or the cloud) are skipped
cp -n results/c2725-results/* run/done/ 2>/dev/null || true
if ! [ -f src/data/sphere-packing-dimension-4-data/certificates/pairs/27-25/two_class.json ]; then
  mkdir -p dep/dl/d src/data
  (cd dep/dl && unzip -qo $H/Downloads.zip && cd d && unzip -qo ../sphere-packing-dimension-4-data.zip)
  ln -sfn $H/dep/dl/d/sphere-packing-dimension-4-data src/data/sphere-packing-dimension-4-data
fi
[ -x d4env/bin/python ] || { python3 -m venv d4env && d4env/bin/pip install -q python-flint==0.8.0; }
echo SETUP OK
