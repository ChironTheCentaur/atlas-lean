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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Certs.F27_24C
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24C.T000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24C.T001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24C.T011
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24C.T111

/-!
# Closed chart of `pairs/27-24/marked_above-2.30.json`

The 4 triple-row bounds, the file's `MarkedCertF`, and the `ChordCertF` of
`Side2824.c2724C`.

sha256: `6ac9f3a43dcaacbac1fa576078f079ce27c03d70155bdddca209b702b0ac2c94`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData D4Packing.CasePairs.T2b.Triples.F27_24C

/-- All triple-row bounds of `pairs/27-24/marked_above-2.30.json`. -/
theorem triples_F27_24C : Triples_F27_24C := by
  intro t ht
  have hm := Tab.t_mem ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact T000.bound
  · exact T001.bound
  · exact T011.bound
  · exact T111.bound

/-- The `MarkedCertF` of `pairs/27-24/marked_above-2.30.json`, with no hypotheses. -/
theorem marked_F27_24C :
    MarkedCertF (cls2 (n := 27) 24) (f2 (26773 / 50000 : ℝ) (166667 / 500000 : ℝ))
      (chordCap (cls2 (n := 27) 24) (f2 2 2.30) (f2 2.11525 2.572730) 0) :=
  marked_F27_24C_of triples_F27_24C

/-- The chord certificate of `Side2824.c2724C`. -/
theorem chordCert_F27_24C :
    ChordCertF (cls2 (n := 27) 24) (f2 2 2.30) (f2 2.11525 2.572730) 0 :=
  Side2824.c2724C.certF' marked_F27_24C

end D4Packing.CasePairs.T2b
