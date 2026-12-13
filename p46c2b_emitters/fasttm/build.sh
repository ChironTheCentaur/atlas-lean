#!/usr/bin/env bash
# Build the fasttm GMP extension next to this script. Needs gcc, libgmp-dev, Python headers.
set -euo pipefail
cd "$(dirname "$0")"
PYINC=$(python3 -c "import sysconfig; print(sysconfig.get_paths()['include'])")
SUF=$(python3 -c "import sysconfig; print(sysconfig.get_config_var('EXT_SUFFIX'))")
gcc -O2 -shared -fPIC -I"$PYINC" -o tmp_fasttm.so fasttm.c -lgmp
mv tmp_fasttm.so "fasttm$SUF"   # mv, not -o in place: a running emitter keeps the old inode
echo "built fasttm$SUF"
