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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Certs.F27_24B_2
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_2.T000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_2.T001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_2.T002
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_2.T012
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_2.T022
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_2.T122

/-!
# Closed chart of `pairs/27-24/marked3_2.24-2.26.json`

The 6 triple-row bounds, the file's `MarkedCertF`, and the `ChordCertF` of
`Side2824.c2724B_2_24`.

sha256: `fd59c9e375c45b32dcefbd136dc4ac4eeed131deb824e12b9a9ea8ba61b97c86`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData D4Packing.CasePairs.T2b.Triples.F27_24B_2

/-- All triple-row bounds of `pairs/27-24/marked3_2.24-2.26.json`. -/
theorem triples_F27_24B_2 : Triples_F27_24B_2 := by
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

/-- The `MarkedCertF` of `pairs/27-24/marked3_2.24-2.26.json`, with no hypotheses. -/
theorem marked_F27_24B_2 :
    MarkedCertF (cls3) (f3 (11547 / 31250 : ℝ) (3691 / 100000 : ℝ) (166667 / 500000 : ℝ))
      (chordCap (cls3) (f3 2 2.24 2.24) (f3 2.11525 2.26 2.572730) 0) :=
  marked_F27_24B_2_of triples_F27_24B_2

/-- The chord certificate of `Side2824.c2724B_2_24`. -/
theorem chordCert_F27_24B_2 :
    ChordCertF (cls3) (f3 2 2.24 2.24) (f3 2.11525 2.26 2.572730) 0 :=
  Side2824.c2724B_2_24.certF' marked_F27_24B_2

end D4Packing.CasePairs.T2b
