/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Cases/Pairs/LemmaE1c/VertexComparison.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.LemmaE1c.M3
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.LemmaE1c.M4
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.LemmaE1c.M5
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.LemmaE1c.M6
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.LemmaE1c.M7
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.LemmaE1c.M8
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.FromCertificates

@[expose] public section

set_option autoImplicit false

/-!
# Lemma E.1 (c): the vertex comparisons

The vertex comparison of the proof of Lemma E.1 (c) for the six rows of Table 3 with 23 inner
points, from the files `M3.lean`–`M8.lean` (`vertex23_all`).
-/

namespace D4Packing.CasePairs

open V23

/-- The vertex comparisons of Lemma E.1 (c) for the six rows of Table 3 with 23 inner points. -/
theorem vertex23_all : ∀ r ∈ rungs23d, Vertex23Check r.1 r.2.1 r.2.2.2 r.2.2.1 := by
  intro r hr
  simp only [rungs23d, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact vertex23_1
  · exact vertex23_2
  · exact vertex23_3
  · exact vertex23_4
  · exact vertex23_5
  · exact vertex23_6

end D4Packing.CasePairs
