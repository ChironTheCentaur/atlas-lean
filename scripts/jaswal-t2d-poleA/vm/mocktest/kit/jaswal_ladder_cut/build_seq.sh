f=$(echo $1 | tr . /); mkdir -p $ATLAS/.lake/build/lib/lean/$(dirname $f); touch $ATLAS/.lake/build/lib/lean/$f.olean; echo "$1 rc=0 1s peak=0MB"; echo "BUILT $1" >> $MOCKLOG
