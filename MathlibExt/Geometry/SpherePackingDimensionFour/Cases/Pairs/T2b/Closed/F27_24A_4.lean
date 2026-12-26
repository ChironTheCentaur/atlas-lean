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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Certs.F27_24A_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24A_4.T000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24A_4.T001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24A_4.T011

/-!
# Closed chart of `pairs/27-24/marked_2.18-2.20.json`

The 3 triple-row bounds, the file's `MarkedCertF`, and the `ChordCertF` of
`Side2824.c2724A_2_18`.

sha256: `2b891883442882d72ead58e11c45b33aa83b23252a16d33ee1cf691605c9c1b0`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData D4Packing.CasePairs.T2b.Triples.F27_24A_4

/-- All triple-row bounds of `pairs/27-24/marked_2.18-2.20.json`. -/
theorem triples_F27_24A_4 : Triples_F27_24A_4 := by
  intro t ht
  have hm := Tab.t_mem ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact T000.bound
  · exact T001.bound
  · exact T011.bound

/-- The `MarkedCertF` of `pairs/27-24/marked_2.18-2.20.json`, with no hypotheses. -/
theorem marked_F27_24A_4 :
    MarkedCertF (cls2 (n := 27) 25) (f2 (302389 / 1000000 : ℝ) (12017 / 50000 : ℝ))
      (chordCap (cls2 (n := 27) 25) (f2 2 2.18) (f2 2.20 2.572730) 0) :=
  marked_F27_24A_4_of triples_F27_24A_4

/-- The chord certificate of `Side2824.c2724A_2_18`. -/
theorem chordCert_F27_24A_4 :
    ChordCertF (cls2 (n := 27) 25) (f2 2 2.18) (f2 2.20 2.572730) 0 :=
  Side2824.c2724A_2_18.certF' marked_F27_24A_4

end D4Packing.CasePairs.T2b
