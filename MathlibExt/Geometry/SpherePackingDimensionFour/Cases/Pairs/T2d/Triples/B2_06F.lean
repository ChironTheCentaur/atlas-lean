/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.D000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Triples.B2_06F.D001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2d.Files.FB2_06

/-!
# The triple rows of `ball_2.06.json` (Proposition 6.10 (i), `Cert25iF`)

`triplesOK`: the two triple rows of the file (types `0,0,0` and `0,0,1`) are bounded on their domains,
from the FastFEx box charts of `D000` and `D001` (`TripleSym.tripleBound_rowT`). Every mark of the file
is at most `3 · 0.238282 < 1`, so the cut `a + b + d ≤ 1` never binds and box charts suffice.
`cert`: the certificate `PoleCertF` of the file.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2d.Triples.B2_06F

open D4Packing.Marked D4Packing.MarkedBridge D4Packing.CasePairs D4Packing.CasePairs.Ordinary
  D4Packing.CasePairs.T2a D4Packing.CasePairsData.T2dScalars

theorem triplesOK : FB2_06.TriplesOK := by
  intro t ht
  have hts : T2dB2_06.tab.md.ts = [(0, 0, 0), (0, 0, 1)] := rfl
  rw [hts] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · have h := tripleBound_rowT T2dB2_06.tab FB2_06.S _ D000.charts
    convert h using 1 <;> first | rfl |
      norm_num [FB2_06.S, FB2_06.bC, sysOf, bBall, wBall, FileTab.boundOf, T2dB2_06.upT,
        T2dB2_06.tab, T2dB2_06.ubar, Tab.bQ, Tab.wQ, Tab.L000, Tab.L000_int, Tab.t000]
  · have h := tripleBound_rowT T2dB2_06.tab FB2_06.S _ D001.charts
    convert h using 1 <;> first | rfl |
      norm_num [FB2_06.S, FB2_06.bC, sysOf, bBall, wBall, FileTab.boundOf, T2dB2_06.upT,
        T2dB2_06.tab, T2dB2_06.ubar, Tab.bQ, Tab.wQ, Tab.L001, Tab.L001_int, Tab.t001]

theorem cert : D4Packing.CasePairsData.PoleCertF 24 (0.238282 : ℝ) (0.062951 : ℝ) (0.057504 : ℝ)
    (2.060 : ℝ) :=
  FB2_06.cert triplesOK

/-- info: 'D4Packing.CasePairs.T2d.Triples.B2_06F.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cert

end D4Packing.CasePairs.T2d.Triples.B2_06F
