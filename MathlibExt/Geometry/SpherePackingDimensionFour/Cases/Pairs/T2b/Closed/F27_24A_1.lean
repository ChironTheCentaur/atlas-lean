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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Certs.F27_24A_1
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24A_1.T000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24A_1.T001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.F27_24A_1.T011

/-!
# Closed chart of `pairs/27-24/marked_2.115246-2.14.json`

The 3 triple-row bounds, the file's `MarkedCertF`, and the `ChordCertF` of
`Side2824.c2724A_2_115246`.

sha256: `de70afc390e0eb34abd2c3c9ef792d45ee0036450ed47c4883471d046d06718c`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b

open D4Packing.CasePairsData D4Packing.CasePairs.T2b.Triples.F27_24A_1

/-- All triple-row bounds of `pairs/27-24/marked_2.115246-2.14.json`. -/
theorem triples_F27_24A_1 : Triples_F27_24A_1 := by
  intro t ht
  have hm := Tab.t_mem ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact T000.bound
  · exact T001.bound
  · exact T011.bound

/-- The `MarkedCertF` of `pairs/27-24/marked_2.115246-2.14.json`, with no hypotheses. -/
theorem marked_F27_24A_1 :
    MarkedCertF (cls2 (n := 27) 25) (f2 (48617 / 250000 : ℝ) (139183 / 500000 : ℝ))
      (chordCap (cls2 (n := 27) 25) (f2 2 2.115246) (f2 2.14 2.572730) 0) :=
  marked_F27_24A_1_of triples_F27_24A_1

/-- The chord certificate of `Side2824.c2724A_2_115246`. -/
theorem chordCert_F27_24A_1 :
    ChordCertF (cls2 (n := 27) 25) (f2 2 2.115246) (f2 2.14 2.572730) 0 :=
  Side2824.c2724A_2_115246.certF' marked_F27_24A_1

end D4Packing.CasePairs.T2b
