# FastFEx generators (box charts) — thread "Prove Jaswal cases c2824 and c2724"

Written 2026-12-23 in a cloud container, against atlas-lean PR 902 head `0d300c81ff`
(`antigravity/bb7-t2a-r3b`) merged with PR 869 (`claude/project-thread-1w43qq` @ a8b486410).
PR 898/902's own generators were not available, so these reproduce their module formats.
Every number in a generated module is read from Lean (`#eval`) or from the deposit JSON; every
emitted fact is re-checked by `decide +kernel` when the module builds.

| script | makes | format of |
|---|---|---|
| gen_data_chord.py | `Data/<m>.lean` (FileTab rows, ubar, upP, upT, cC) | PR 898 `T2a/Data` |
| gen_psd_chord.py | `Psd/<m>.lean` (Q/F PSD, rounded congruence) | PR 898 `T2a/Psd` |
| gen_pairs_box.py | `Pairs/P<m>.lean` (PairBound per pair, box) | PR 898 `T2a/Pairs` |
| gen_systems_chord.py | `Systems.lean` (statement systems, hh, hn, file caps b/w) | new |
| gen_tab_fex.py | `Triples/<m>/Tab.lean` (FastTab, matches, L*, flow_sym, bQ_cast) | PR 902 `Tab` |
| gen_chart_fex.py | one canonical chart module `T<ttt>_cNN.lean` | PR 902 `M` (mono) / `C` (piece split) |
| gen_dispatch.py | `T<ttt>.lean`: `bound : TripleBound ...` from canonical charts by symmetry | PR 902 `T000` |

`gen_chart_fex.py --mode auto` uses a monolithic `bindFEx` chart when the grid has at most
`--mono-max` (4000) coefficients, otherwise PR 902's piece split (`chartFExPieces`, one
`bindFExScaled` per piece on its native grid, `elevSumOK` to the chart grid). Tree search is a
bit-exact Python model of `PackedBernstein.check`. Plants: `--plant field|leaf|gram`.
`example_gen_chart.sh` shows the arguments for one T2b file.

## Kill test (2026-12-23, cloud container, 4 cores / 15 GB)

`pairs/27-24/marked_2.115246-2.14.json`, triple t000, chart F = (free, free, free), J = {0,1,2}:
grid 26x26x26 (17,576 coefficients), 7 pieces (native grids 14^3 and 26x13x13), 7-box tree.

| variant | result | build wall | peak RSS |
|---|---|---|---|
| monolithic `bindFEx` | killed (OOM) | 56 s | 13.0 GB |
| piece split | **builds** | 149 s | 6.5 GB |
| plant `field` (x_tot + 1 in one field) | red at `helev` | 149 s | 7.0 GB |
| plant `leaf` (last tree leaf flipped) | red at `hchk` | 152 s | 6.7 GB |
| plant `gram` (E_G + 1) | red at `hGOK` | 169 s | 6.7 GB |

Generation of that chart: Lean probe 182 s, tree search 4 s.

Cut charts (rows that hold only with a+b+d <= 1) are NOT covered here; see `c2720-cut/`.
