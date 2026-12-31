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

## A pack over 100 MB (three-free cells: ~190 MB)

GitHub refuses a file over 100 MB (GH001), and the share driver would retry that push without end. If your pack is
over 95 MB, or push_err.log shows GH001: stop the driver (your pids), drop its unpushed local commit
(`git reset --hard @{u}` in your jsd checkout, after checking that only that commit is ahead), and ship the tgz from
`$W/pack/<F>/<T>/<cid>.tgz` in parts:

```
bash <kit>/scripts/jaswal_c2820_rows/pckeep/ship_big.sh $W/pack/F/T/CID.tgz F T CID <your jsd checkout>
```

It writes 90 MB parts + SHA256SUMS.parts + a SHA256SUMS line (the PC's layout, which gather_2820.py joins and checks),
checks the rejoin against the tgz, commits, pushes and reads back; last line `SHIPPED F T CID <sha256> parts=n tip=...`.
Tested 2026-12-27 against a local origin: a 200 MB pack beside a whole tgz -> GATHER PASS, joined bytes identical,
a rerun is a no-op; one byte changed in a part -> GATHER FAIL (BAD part sha).

## From 12-28: packs go to the overflow repo (jaswal-sp4-data is near its size quota)
Do not push new packs to jaswal-sp4-data. Attach ChironTheCentaur/jaswal-sp4-data-5 to your session (add_repo, push
access), then for each finished cell:
1. `ATL=$PWD JSD=<jsd checkout> LIST=<cells file> LOCAL=/home/user/w/pkpack bash <kit>/scripts/jaswal_c2820_rows/final/pack_local.sh`
   (no rebuild, no push; last line PACKED ...; keep purge.py a no-op until this is done)
2. `bash <kit>/scripts/jaswal_c2820_rows/pckeep/ship_ovf.sh /home/user/w/pkpack/<F>/<T>/<CID>.tgz <F> <T> <CID>`
   Builds one parentless branch c2820/<F>_<T>_<CID> in an empty git init (never clone that repo), splits over 95 MB,
   pushes, reads back every blob sha via gh api, and appends the location to BB7-rootb/c2820/OVERFLOW.txt.
   Last line SHIPPED ...; REFUSED means that branch already holds something else (branches there cannot be deleted).
   Check OVERFLOW.txt before shipping: a rerun with the same tgz is a no-op, but a repacked tgz is not byte-identical
   (tar/gzip times), so it is REFUSED; the recorded first ship stands and nothing needs redoing.
final_2820.sh then needs `OVERFLOW="ovf5=https://github.com/ChironTheCentaur/jaswal-sp4-data-5.git"` and each
OVERFLOW.txt branch in BRANCHES as `ovf5:<branch>`.
Tested on a local bare repo: a 1-file and a 200 MB (3-part) pack shipped; a rerun is a no-op; a different pack for the
same branch is REFUSED; gather_2820.py over ovf5:<branch> gives GATHER PASS with bytes equal to both tgz files.
