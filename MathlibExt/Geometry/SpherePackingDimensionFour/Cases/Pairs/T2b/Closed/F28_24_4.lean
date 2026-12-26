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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Certs.F28_24_4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_4.T000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_4.T001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_4.T011
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F28_24_4.T111

/-!
# Closed chart of `pairs/28-24/marked_piece4.json`

The 4 triple-row bounds, the file's `MarkedCertF`, and the `ChordCertF` of
`Side2824.c2824_4`.

sha256: `ef9930c7802370f4a4fdf8f5a9c1c91fff21c7065ac963c2afda6d688c9890cd`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData D4Packing.CasePairs.T2b.Triples.F28_24_4

/-- All triple-row bounds of `pairs/28-24/marked_piece4.json`. -/
theorem triples_F28_24_4 : Triples_F28_24_4 := by
  intro t ht
  have hm := Tab.t_mem ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact T000.bound
  · exact T001.bound
  · exact T011.bound
  · exact T111.bound

/-- The `MarkedCertF` of `pairs/28-24/marked_piece4.json`, with no hypotheses. -/
theorem marked_F28_24_4 :
    MarkedCertF (cls2 (n := 28) 25) (f2 (307943 / 1000000 : ℝ) (44137 / 250000 : ℝ))
      (chordCap (cls2 (n := 28) 25) (f2 2 2.22) (f2 2.235 2.572730) 0) :=
  marked_F28_24_4_of triples_F28_24_4

/-- The chord certificate of `Side2824.c2824_4`. -/
theorem chordCert_F28_24_4 :
    ChordCertF (cls2 (n := 28) 25) (f2 2 2.22) (f2 2.235 2.572730) 0 :=
  Side2824.c2824_4.certF' marked_F28_24_4

end D4Packing.CasePairs.T2b
