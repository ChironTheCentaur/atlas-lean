# c2820 final assembly runbook (PC)

Start when every one of the 988 cut-table cells has a ledger record (BB7-rootb/c2820/ledger) and its packed outputs
are either on a jaswal-sp4-data branch (c2820/out/...) or built in a PC tree.

1. **PC-local cells** (built by the PC_KEEP lanes, not pushed). In each tree that built some, with the lanes run
   with `R2820_NOPURGE=1` so nothing was purged:
   `ATL=<that tree> JSD=<jsd clone> LIST=<its cells: "file type cid" lines> LOCAL=/home/user/wb/c2820local bash pack_local.sh`
   Last line must be `PACKED ...`. All trees can pack into the same LOCAL dir. (Cells whose packs are already pushed
   need nothing here.)
2. **Assembly checkout**: atlas-lean at claude/project-thread-837y4h (or a descendant), engine B, a clean `.lake`
   is fine (every cell output comes from the packs).
3. **Run** (restart-safe; rerun the same command after a restart, it keeps finished gathers and batches):
   `ATL=<assembly checkout> JSD=<jsd clone> W=/home/user/wb/c2820final LOCAL=/home/user/wb/c2820local bash final_2820.sh`
   Default BRANCHES: 837y4h x78xs6 9703wc xrdmyh 73y8fc cspgu2 sgoqlv cvsse3 3l9asu b79ewx xoblxi kg25kq
   pc-results-c2820pc2 pc-results-c2820mmm (short names get the claude/project-thread- prefix). Add any other branch a
   pack went to. Overflow repos (jaswal-sp4-data near its size quota, 12-28): `OVERFLOW="ovf1=<clone url> ..."` and
   their branches in BRANCHES as `ovf1:<branch>`; every pack location is listed in BB7-rootb/c2820/PCKEEP_STATUS.md.
4. **Result**: last line `FINAL PASS rows-sha <digest>` or `FINAL FAIL <step>`. Logs in W: final.log, gather.log,
   batches.log, assemble.log (assemble_c2820.sh: census vs the 12 cut tables, restore, 12 Rows builds, axiom audit
   with the RowsPlant sorry plant; its own last line PASS is required). Report the 12 Rows sha256 lines of
   assemble.log and the audit lines.

Disk: OUT holds every pack (~tens of GB) and ATL's build dir gets them all extracted; check `df` first.

## Tests (scripted, both red and green)
* `test_final.sh` (steps L, G, M, B with STOP=assemble, synthetic 4-cell ledger, local bare origin): green and rerun
  green end `FINAL STOPPED`; a cell on no branch, a LOCAL pack missing, a truncated branch pack -> `FINAL FAIL gather`
  (the gather census names the missing key / the bad pack); a LOCAL pack not in the ledger and a duplicate ledger
  record -> `FINAL FAIL ledger`; a junk LOCAL pack -> `FINAL FAIL merge`; a batch with no MOVED line ->
  `FINAL FAIL batches`; a pack only in an overflow repo is found as `ovf:<branch>` and missed (`FINAL FAIL gather`)
  when that branch is not named. 12/12 as expected, 2026-12-28.
* `pack_local.sh` on a real cell (m6 111 T111_000_jn_c0, built in an isolated root by ../pckeep/test_phase.sh):
  PACKED, 75 members; with one of its .olean files removed: PACK FAIL and no pack written.
* NOT ATTACKED here: step A (assemble_c2820.sh) end to end, which needs all 988 cells; its census and the
  RowsPlant sorry plant are its own red checks, and they run inside every real run.
