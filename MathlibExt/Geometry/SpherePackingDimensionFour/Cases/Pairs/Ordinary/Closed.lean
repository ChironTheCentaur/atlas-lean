/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Ordinary
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F28_25.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F29_25.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F30_25.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F31_25.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F29_24.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F30_24.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F31_24.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F26_25.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F27_26.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F28_26.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F29_26.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F30_26.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F31_26.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F28_27.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F29_27.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F30_27.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F31_27.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F32_22.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F32_23.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F32_24.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F32_25.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F32_26.Triples
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Triples.F32_27.Triples

/-!
# `cases.ordinary`, closed

The triple rows of the 23 ordinary files (`Triples.F<n>_<N>.triples`, each assembled from that file's
generated FastFEx charts) give `OrdinaryTriples`, so `ordinary_of` yields the field `cases.ordinary`
of the Jaswal hypotheses with no hypothesis left.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.Ordinary

open D4Packing.CasePairsData

/-- The triple-row obligations of all 23 ordinary files. -/
theorem ordinaryTriples : OrdinaryTriples :=
  ⟨Triples.F28_25.triples,
    Triples.F29_25.triples,
    Triples.F30_25.triples,
    Triples.F31_25.triples,
    Triples.F29_24.triples,
    Triples.F30_24.triples,
    Triples.F31_24.triples,
    Triples.F26_25.triples,
    Triples.F27_26.triples,
    Triples.F28_26.triples,
    Triples.F29_26.triples,
    Triples.F30_26.triples,
    Triples.F31_26.triples,
    Triples.F28_27.triples,
    Triples.F29_27.triples,
    Triples.F30_27.triples,
    Triples.F31_27.triples,
    Triples.F32_22.triples,
    Triples.F32_23.triples,
    Triples.F32_24.triples,
    Triples.F32_25.triples,
    Triples.F32_26.triples,
    Triples.F32_27.triples⟩

/-- **`cases.ordinary`**: `CertStdF n N` for every `(n, N) ∈ stdPairs`. -/
theorem ordinary : ∀ n N, (n, N) ∈ stdPairs → CertStdF n N :=
  ordinary_of ordinaryTriples

end D4Packing.CasePairs.Ordinary
