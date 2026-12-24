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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Certs.F27_24A_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24A_2.T000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24A_2.T001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24A_2.T011

/-!
# Closed chart of `pairs/27-24/marked_2.14-2.16.json`

The 3 triple-row bounds, the file's `MarkedCertF`, and the `ChordCertF` of
`Side2824.c2724A_2_14`.

sha256: `82ebe8b1f7337076251d8ffc9b31c4a0b884965be2e2afb7696366818d97e2c9`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData D4Packing.CasePairs.T2b.Triples.F27_24A_2

/-- All triple-row bounds of `pairs/27-24/marked_2.14-2.16.json`. -/
theorem triples_F27_24A_2 : Triples_F27_24A_2 := by
  intro t ht
  have hm := Tab.t_mem ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact T000.bound
  · exact T001.bound
  · exact T011.bound

/-- The `MarkedCertF` of `pairs/27-24/marked_2.14-2.16.json`, with no hypotheses. -/
theorem marked_F27_24A_2 :
    MarkedCertF (cls2 (n := 27) 25) (f2 (46111 / 200000 : ℝ) (132219 / 500000 : ℝ))
      (chordCap (cls2 (n := 27) 25) (f2 2 2.14) (f2 2.16 2.572730) 0) :=
  marked_F27_24A_2_of triples_F27_24A_2

/-- The chord certificate of `Side2824.c2724A_2_14`. -/
theorem chordCert_F27_24A_2 :
    ChordCertF (cls2 (n := 27) 25) (f2 2 2.14) (f2 2.16 2.572730) 0 :=
  Side2824.c2724A_2_14.certF' marked_F27_24A_2

end D4Packing.CasePairs.T2b
