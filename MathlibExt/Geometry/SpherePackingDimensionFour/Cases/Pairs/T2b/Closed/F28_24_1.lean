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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Certs.F28_24_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_1.T000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_1.T001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_1.T011
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_1.T111

/-!
# Closed chart of `pairs/28-24/marked_piece1.json`

The 4 triple-row bounds, the file's `MarkedCertF`, and the `ChordCertF` of
`Side2824.c2824_1`.

sha256: `a5967e0285c8d3033f82ae1b3ad0dfe72d59825b4036fd25212e134fcee7b07c`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData D4Packing.CasePairs.T2b.Triples.F28_24_1

/-- All triple-row bounds of `pairs/28-24/marked_piece1.json`. -/
theorem triples_F28_24_1 : Triples_F28_24_1 := by
  intro t ht
  have hm := Tab.t_mem ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact T000.bound
  · exact T001.bound
  · exact T011.bound
  · exact T111.bound

/-- The `MarkedCertF` of `pairs/28-24/marked_piece1.json`, with no hypotheses. -/
theorem marked_F28_24_1 :
    MarkedCertF (cls2 (n := 28) 25) (f2 (21211 / 125000 : ℝ) (27219 / 125000 : ℝ))
      (chordCap (cls2 (n := 28) 25) (f2 2 2.115246) (f2 2.16 2.572730) 0) :=
  marked_F28_24_1_of triples_F28_24_1

/-- The chord certificate of `Side2824.c2824_1`. -/
theorem chordCert_F28_24_1 :
    ChordCertF (cls2 (n := 28) 25) (f2 2 2.115246) (f2 2.16 2.572730) 0 :=
  Side2824.c2824_1.certF' marked_F28_24_1

end D4Packing.CasePairs.T2b
