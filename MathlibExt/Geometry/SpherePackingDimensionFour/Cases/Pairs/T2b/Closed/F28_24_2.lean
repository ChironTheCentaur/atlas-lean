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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Certs.F28_24_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_2.T000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_2.T001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_2.T011
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_2.T111

/-!
# Closed chart of `pairs/28-24/marked_piece2.json`

The 4 triple-row bounds, the file's `MarkedCertF`, and the `ChordCertF` of
`Side2824.c2824_2`.

sha256: `2b8a8d09b97d52e70ad40df67696124dccca5d4a01b3d23b398ff0531bd9a7d0`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData D4Packing.CasePairs.T2b.Triples.F28_24_2

/-- All triple-row bounds of `pairs/28-24/marked_piece2.json`. -/
theorem triples_F28_24_2 : Triples_F28_24_2 := by
  intro t ht
  have hm := Tab.t_mem ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact T000.bound
  · exact T001.bound
  · exact T011.bound
  · exact T111.bound

/-- The `MarkedCertF` of `pairs/28-24/marked_piece2.json`, with no hypotheses. -/
theorem marked_F28_24_2 :
    MarkedCertF (cls2 (n := 28) 25) (f2 (221211 / 1000000 : ℝ) (2521 / 12500 : ℝ))
      (chordCap (cls2 (n := 28) 25) (f2 2 2.16) (f2 2.19 2.572730) 0) :=
  marked_F28_24_2_of triples_F28_24_2

/-- The chord certificate of `Side2824.c2824_2`. -/
theorem chordCert_F28_24_2 :
    ChordCertF (cls2 (n := 28) 25) (f2 2 2.16) (f2 2.19 2.572730) 0 :=
  Side2824.c2824_2.certF' marked_F28_24_2

end D4Packing.CasePairs.T2b
