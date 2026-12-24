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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Certs.F28_24_5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_5.T000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_5.T001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_5.T011
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_5.T111

/-!
# Closed chart of `pairs/28-24/marked_piece5.json`

The 4 triple-row bounds, the file's `MarkedCertF`, and the `ChordCertF` of
`Side2824.c2824_5`.

sha256: `ecefe5fea55092c8e55c2b504a96e1849e5b7ccae280f6bfe6b63d56c99d1dca`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData D4Packing.CasePairs.T2b.Triples.F28_24_5

/-- All triple-row bounds of `pairs/28-24/marked_piece5.json`. -/
theorem triples_F28_24_5 : Triples_F28_24_5 := by
  intro t ht
  have hm := Tab.t_mem ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact T000.bound
  · exact T001.bound
  · exact T011.bound
  · exact T111.bound

/-- The `MarkedCertF` of `pairs/28-24/marked_piece5.json`, with no hypotheses. -/
theorem marked_F28_24_5 :
    MarkedCertF (cls2 (n := 28) 25) (f2 (335619 / 1000000 : ℝ) (84803 / 500000 : ℝ))
      (chordCap (cls2 (n := 28) 25) (f2 2 2.235) (f2 2.25 2.572730) 0) :=
  marked_F28_24_5_of triples_F28_24_5

/-- The chord certificate of `Side2824.c2824_5`. -/
theorem chordCert_F28_24_5 :
    ChordCertF (cls2 (n := 28) 25) (f2 2 2.235) (f2 2.25 2.572730) 0 :=
  Side2824.c2824_5.certF' marked_F28_24_5

end D4Packing.CasePairs.T2b
