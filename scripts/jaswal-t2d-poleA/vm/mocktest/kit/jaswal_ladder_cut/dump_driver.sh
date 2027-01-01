F=$1; T=$2; O=$LCUT_ROOT/dump/$F/$T; mkdir -p $O
printf "T${T}_000_jn_c0\tOK\tx\nT${T}_00m_j0_c0\tOK\tx\nT${T}_0mm_j01_c0\tOK\tx\nT${T}_mmm_j012_c0\tOK\tx\nT${T}_0h0_jn_c0\tOK\tx\n" | gzip > $O/c000.tsv.gz
echo DUMP_DONE $F $T cells=5
