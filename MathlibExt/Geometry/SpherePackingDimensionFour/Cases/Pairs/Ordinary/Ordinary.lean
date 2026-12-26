/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Assembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C28_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C29_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C30_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C31_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C29_24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C30_24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C31_24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C26_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C27_26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C28_26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C29_26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C30_26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C31_26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C28_27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C29_27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C30_27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C31_27
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C32_22
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C32_23
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C32_24
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C32_25
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C32_26
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Files.C32_27

/-!
# `cases.ordinary`: the 23 ordinary pairs from their triple rows

`OrdinaryTriples` collects the triple-row obligations of the 23 deposit files of Section 6.1
(`Ci_j.Triples`, each `OrdTriples` of its file). `ordinary_of` turns them into the field
`cases.ordinary` of the Jaswal hypotheses: `CertStdF n N` for every `(n, N) ∈ stdPairs`. Every
other obligation of the 23 files (forms positive semidefinite, scalar checks, side conditions,
layouts, pair rows) is discharged in `Ci_j.cert`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ordinary

open D4Packing.CasePairsData

/-- The triple-row obligations of the 23 ordinary files. -/
def OrdinaryTriples : Prop :=
  C28_25.Triples ∧
  C29_25.Triples ∧
  C30_25.Triples ∧
  C31_25.Triples ∧
  C29_24.Triples ∧
  C30_24.Triples ∧
  C31_24.Triples ∧
  C26_25.Triples ∧
  C27_26.Triples ∧
  C28_26.Triples ∧
  C29_26.Triples ∧
  C30_26.Triples ∧
  C31_26.Triples ∧
  C28_27.Triples ∧
  C29_27.Triples ∧
  C30_27.Triples ∧
  C31_27.Triples ∧
  C32_22.Triples ∧
  C32_23.Triples ∧
  C32_24.Triples ∧
  C32_25.Triples ∧
  C32_26.Triples ∧
  C32_27.Triples

/-- **`cases.ordinary`** from the triple-row bounds of the 23 ordinary files. -/
theorem ordinary_of (hT : OrdinaryTriples) :
    ∀ n N, (n, N) ∈ stdPairs → CertStdF n N := by
  obtain ⟨h28_25, h29_25, h30_25, h31_25, h29_24, h30_24, h31_24, h26_25, h27_26, h28_26,
      h29_26, h30_26, h31_26, h28_27, h29_27, h30_27, h31_27, h32_22, h32_23, h32_24, h32_25,
      h32_26, h32_27⟩ := hT
  intro n N h
  simp only [stdPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact C28_25.cert h28_25
  · exact C29_25.cert h29_25
  · exact C30_25.cert h30_25
  · exact C31_25.cert h31_25
  · exact C29_24.cert h29_24
  · exact C30_24.cert h30_24
  · exact C31_24.cert h31_24
  · exact C26_25.cert h26_25
  · exact C27_26.cert h27_26
  · exact C28_26.cert h28_26
  · exact C29_26.cert h29_26
  · exact C30_26.cert h30_26
  · exact C31_26.cert h31_26
  · exact C28_27.cert h28_27
  · exact C29_27.cert h29_27
  · exact C30_27.cert h30_27
  · exact C31_27.cert h31_27
  · exact C32_22.cert h32_22
  · exact C32_23.cert h32_23
  · exact C32_24.cert h32_24
  · exact C32_25.cert h32_25
  · exact C32_26.cert h32_26
  · exact C32_27.cert h32_27

end D4Packing.CasePairs.Ordinary
