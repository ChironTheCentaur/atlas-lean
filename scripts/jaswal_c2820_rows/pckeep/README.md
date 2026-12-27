# The 37 PC_KEEP cells of c2820, built in the cloud (2026-12-27)

The PC never built them (jsd 837y4h `c2820_big/PC_KEEP.txt`, 37 lines; disjoint from the 951-record ledger, union 988).
Lists (lines `FILE TYPE CID [EGROUP]`), set-checked: their union equals PC_KEEP.txt, no cell twice.

| lists | cells | what | settings | expected |
|---|---|---|---|---|
| pk_mmm_1..7 | 14 | type-000 three-free `T000_mmm` | EGROUP 2.1e8 in the list, 14 GB swap | sibling m7 T000_mmm_j012_c0: 9,466 s, peak 13.7 GB + 7 GB swap, longest module 3,238 s (HANDOFF_C2820_MMM.md) |
| pk_box_1..4 | 11 | full-box `*_000_jn` | `R2820_MAXBOXES=3000000` | UNMEASURED: search passes 200k boxes; sibling m8 T011_000_jn_c0 built 347 s at 5.0 GB |
| pk_tight_1..4 | 12 | near-tight `.big` (did not close at 60k boxes) | `R2820_MAXBOXES=3000000` | UNMEASURED; siblings in other files 300-1,100 s at 5-7 GB |

Setup and run as in `BB7-rootb/HANDOFF_C2820_MMM.md` (atlas-lean 837y4h at b8650dfd2+, 14 GB swapfile, your own
jaswal-sp4-data branch checked out at /home/user/jsd), but run this runner, from this kit:

```
cd /home/user/atlas-lean   # the 837y4h checkout
R2820_MAXBOXES=3000000 nohup bash <kit>/scripts/jaswal_c2820_rows/pckeep/big_rerun_pk.sh <kit>/scripts/jaswal_c2820_rows/pckeep/pk_<list>.txt /home/user/jsd >> /home/user/wb/run.log 2>&1 &
```
(R2820_MAXBOXES only matters for box/tight lists.) `big_rerun_pk.sh` = 837y4h `big_rerun.sh` plus the box cap and a
`CELL ...` line per cell; the generator kit is `$ATLAS/scripts/jaswal_rootb_cut`. Each finished cell is a ledger record in
the project folder (`BB7-rootb/c2820/ledger/<writer>.jsonl`) and a batch tar on your branch (MOVED.txt line). Report
OK/FAIL counts, your branch and tip, your writer id. A FAIL or a 137 on every try: report it with its log, it goes to
the PC. A box/tight search over 1 h: report it (restart rule).
