/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Generated from M. Jaswal, "The sphere packing problem in dimension 4" (2026),
certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Certs.F27_24B_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_1.T000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_1.T001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_1.T002
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_1.T012
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_1.T022
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_1.T122

/-!
# Closed chart of `pairs/27-24/marked3_2.22-2.24.json`

The 6 triple-row bounds, the file's `MarkedCertF`, and the `ChordCertF` of
`Side2824.c2724B_2_22`.

sha256: `9b5aac7b3069e4de371704721c41ed705549a1c0d0045d1c2bbf1df297014db6`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData D4Packing.CasePairs.T2b.Triples.F27_24B_1

/-- All triple-row bounds of `pairs/27-24/marked3_2.22-2.24.json`. -/
theorem triples_F27_24B_1 : Triples_F27_24B_1 := by
  intro t ht
  have hm := Tab.t_mem ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact T000.bound
  · exact T001.bound
  · exact T002.bound
  · exact T012.bound
  · exact T022.bound
  · exact T122.bound

/-- The `MarkedCertF` of `pairs/27-24/marked3_2.22-2.24.json`, with no hypotheses. -/
theorem marked_F27_24B_1 :
    MarkedCertF (cls3) (f3 (165193 / 500000 : ℝ) (35289 / 1000000 : ℝ) (166667 / 500000 : ℝ))
      (chordCap (cls3) (f3 2 2.22 2.22) (f3 2.11525 2.24 2.572730) 0) :=
  marked_F27_24B_1_of triples_F27_24B_1

/-- The chord certificate of `Side2824.c2724B_2_22`. -/
theorem chordCert_F27_24B_1 :
    ChordCertF (cls3) (f3 2 2.22 2.22) (f3 2.11525 2.24 2.572730) 0 :=
  Side2824.c2724B_2_22.certF' marked_F27_24B_1

end D4Packing.CasePairs.T2b
