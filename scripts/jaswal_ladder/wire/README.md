# The chart sources of the Jaswal ladder

**A checkout of this repository alone proves only the version with the 18 ladder inputs**:
`Ladder.Capstone.thm_cases_of_ladder_triples`, whose hypothesis `LadderInputs` has one field per ladder
file. `Ladder.Capstone.thm_cases_of_ladder`, which has no ladder input, needs the chart sources. They are
6.7 GB of generated Lean text in about 37,000 files, so they are kept outside git as archives (about 2.2 GB
packed). `finished.txt` pins the sha256 of every archive.

One chart is in git as a readable example, and the default build checks it:
`MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder/F23_8/T011_c19.lean`
(213 boxes, about 90 kB, under a minute to build). It is one of the 104 charts of the ladder file for 23
inner points, `m = 8`, and proves nothing about the others. Step 2 of `gate_wire.sh` compares it, like
every other chart, with the pinned archive.

## Rebuilding the version without ladder inputs

1. `python3 -I wire.py unpack F ARCHIVE`, for every archive in `finished.txt`. It checks the sha256 first.
2. `python3 -I wire.py gen` writes `Ladder/Wired/` and `Ladder/CapstoneWired.lean` (copies are in `lean/`).
3. Build the charts, one or two modules at a time; the largest need up to about 28 GB of memory and swap. Then run
   `gate_wire.sh OUT ARCHDIR`.

Git ignores the unpacked charts and the wired modules, so a checkout without the archives still builds.
