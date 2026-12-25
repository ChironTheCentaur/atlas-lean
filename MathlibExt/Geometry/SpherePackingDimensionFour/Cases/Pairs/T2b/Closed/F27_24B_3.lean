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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Certs.F27_24B_3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_3.T000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_3.T001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_3.T002
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_3.T012
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_3.T022
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24B_3.T122

/-!
# Closed chart of `pairs/27-24/marked3_2.26-2.28.json`

The 6 triple-row bounds, the file's `MarkedCertF`, and the `ChordCertF` of
`Side2824.c2724B_2_26`.

sha256: `dffea4d218a37e67309c3497319127a20b27c7bf5703b04a256a42be3f3fd352`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData D4Packing.CasePairs.T2b.Triples.F27_24B_3

/-- All triple-row bounds of `pairs/27-24/marked3_2.26-2.28.json`. -/
theorem triples_F27_24B_3 : Triples_F27_24B_3 := by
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

/-- The `MarkedCertF` of `pairs/27-24/marked3_2.26-2.28.json`, with no hypotheses. -/
theorem marked_F27_24B_3 :
    MarkedCertF (cls3) (f3 (415513 / 1000000 : ℝ) (38701 / 1000000 : ℝ) (166667 / 500000 : ℝ))
      (chordCap (cls3) (f3 2 2.26 2.26) (f3 2.11525 2.28 2.572730) 0) :=
  marked_F27_24B_3_of triples_F27_24B_3

/-- The chord certificate of `Side2824.c2724B_2_26`. -/
theorem chordCert_F27_24B_3 :
    ChordCertF (cls3) (f3 2 2.26 2.26) (f3 2.11525 2.28 2.572730) 0 :=
  Side2824.c2724B_2_26.certF' marked_F27_24B_3

end D4Packing.CasePairs.T2b
