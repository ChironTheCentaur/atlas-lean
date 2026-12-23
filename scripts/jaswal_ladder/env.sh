# scripts/jaswal_ladder/env.sh : paths. Override any of them in the environment before running.
: ${KIT:=$(cd $(dirname ${BASH_SOURCE[0]}) && pwd)}                 # this folder
: ${ATLAS:=$(cd $KIT/../.. && pwd)}                                 # the atlas-lean checkout holding this folder
: ${DEP:=$HOME/dep/sphere-packing-dimension-4-data}                 # unzipped zenodo 25255648 deposit (Downloads.zip)
: ${GEN:=$KIT/generators}                                           # pinned copy of the shared FastFEx generators
: ${RUNS:=$HOME/jaswal-ladder-runs}                                 # state + checkpoints: must survive a restart
export KIT ATLAS DEP GEN RUNS PATH=$HOME/.elan/bin:$PATH
LPKG=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder
LDIR=$ATLAS/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder
