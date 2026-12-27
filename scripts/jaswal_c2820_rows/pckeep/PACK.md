# Pack step for PC_KEEP cells (required: the assembly needs every cell's build outputs)

`big_rerun_pk.sh` writes a ledger record and moves the batch tar (the cell's sources), but not the built outputs
(.olean/.ilean/.c), and its `purge.py` deletes those outputs once the cell's sources are over 3 h old. The assembly
(`assemble_c2820.sh`) takes every cell's outputs from `c2820/out/<file>/<type>/<cid>.tgz` on a branch, as the 951
rebuilt cells have them. So each PC_KEEP cell you built also needs its pack pushed.

When your pk list has ended (the runner idle, so that only one process uses your jsd checkout), run the ordinary
share driver over the cells you built:

```
cd <your ATLAS checkout (837y4h)>
# one line "FILE TYPE CID" per cell your runner finished OK (its ledger record exists), e.g. from the CELL/OK lines
printf '%s\n' "F28_20_m6 000 T000_mmm_j013_c1" > /home/user/wb/pk_done.txt
ATL=$PWD JSD=<your jaswal-sp4-data checkout, on your branch> SHARE=/home/user/wb/pk_done.txt W=/home/user/w/pkpack \
  bash <kit>/scripts/jaswal_c2820_rows/run_share_2820.sh > /home/user/w/pkpack.log 2>&1
```

It reads the records and batch tars from the project folder (`BB7-rootb/c2820/ledger`, `batches/MOVED.txt`), as
for a share. For a cell whose outputs are still on disk, `restore_2820.py` finds the top module up to date
(`lake build --no-build`) and only packs it: seconds. For a cell already purged, it rebuilds from the sha-checked
sources first (the cell's own build time). For a three-free cell over ~1 h, don't run it: tell the c2820 thread, and
it goes to the PC. The last line is `SHARE DONE CENSUS ... {'OK': n}`; report it with the tip, as for a share.
A restart: rerun the same command (finished packs on the branch are skipped).
