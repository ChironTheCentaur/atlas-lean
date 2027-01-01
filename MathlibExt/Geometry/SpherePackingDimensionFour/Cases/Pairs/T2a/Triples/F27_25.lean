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

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T000
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T001
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples.F27_25.T011

/-!
# Closed `Cert2725F` (Proposition 6.1)

Assembles `triples27_25 : Triples27_25` and `cert2725F : Cert2725F` from the three triple-row
bounds of `pairs/27-25/two_class.json` (88 canonical charts covering all 189 `(t, F, J)` charts).

Deposit file: `pairs/27-25/two_class.json`
sha256: `2df8db8f019630815624c795c2e211426fdd23206844458d2ba7ef3f8c0a1a88`
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2a

open D4Packing.CasePairsData D4Packing.CasePairs.T2a.Triples.F27_25

/-- All three triple-row bounds of `pairs/27-25/two_class.json`. -/
theorem triples27_25 : Triples27_25 := by
  intro t ht
  have hm := Tab.t_mem ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact T000.bound
  · exact T001.bound
  · exact T011.bound

/-- **Proposition 6.1 (`Cert2725F`)** closed with zero axioms beyond standard Lean axioms. -/
theorem cert2725F : Cert2725F := cert2725F_of triples27_25

end D4Packing.CasePairs.T2a
