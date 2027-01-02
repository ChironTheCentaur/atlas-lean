#!/bin/bash
# install_c241.sh : wrapper. Same arguments as install_c241.py (see its docstring). Example, dry run first:
#   bash scripts/jaswal_t2d_cut/c241/install_c241.sh --atl $PWD --save D:/c241/save --replay D:/c241/replay --dry-run
exec python3 -I "$(dirname "$0")/install_c241.py" "$@"
