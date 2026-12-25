/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Fields
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_9Disc
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_6Psd
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_7Psd
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_8Psd
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_9Psd
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F23_5Psd
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F23_6Psd
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F23_7Psd
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F23_8Psd

@[expose] public section

set_option autoImplicit false

/-!
# The ladder fields with the forms and discounts proved

`Fields.certLadder22F_of` and `Fields.cert23Steps_of` with the named inputs `Psd` (the generated
`Bind/F*Psd`, rounded congruences) and `Disc` of `22-9` (`Bind/F22_9Disc`) discharged. What is left is
the triple charts of each box file (`F*.Cert.Triples`) and, for `Cert23StepsF`, the cut files `23-3`,
`23-4` (`hcut`).
-/

namespace D4Packing.CasePairs.Ladder.FieldsT

open D4Packing.Cases D4Packing.CasePairs D4Packing.CasePairsData

/-- **`CertLadder22F`** from the triple charts of the four box files. -/
theorem certLadder22F_of_triples (t6 : F22_6.Cert.Triples) (t7 : F22_7.Cert.Triples)
    (t8 : F22_8.Cert.Triples) (t9 : F22_9.Cert.Triples) : CertLadder22F :=
  Fields.certLadder22F_of t6 ⟨F22_6.Psd.psdQ, F22_6.Psd.psdF⟩ t7 ⟨F22_7.Psd.psdQ, F22_7.Psd.psdF⟩
    t8 ⟨F22_8.Psd.psdQ, F22_8.Psd.psdF⟩ t9 ⟨F22_9.Psd.psdQ, F22_9.Psd.psdF⟩ F22_9.DiscP.disc

/-- **`Cert23StepsF`** (its body) from the triple charts of the four box files and the cut files. -/
theorem cert23Steps_of_triples (hcut : ∀ r ∈ rungs23d, r.1 ≤ 2 → StepCertF (cls2 (n := 23 + (r.1 + 2)) 23) (f2 2 2.115246) (f2 2.11525 r.2.1)
    (f2 r.2.2.2 (r.2.2.2 / 0.56)))
    (t5 : F23_5.Cert.Triples) (t6 : F23_6.Cert.Triples) (t7 : F23_7.Cert.Triples)
    (t8 : F23_8.Cert.Triples) : ∀ r ∈ rungs23d, StepCertF (cls2 (n := 23 + (r.1 + 2)) 23) (f2 2 2.115246) (f2 2.11525 r.2.1)
    (f2 r.2.2.2 (r.2.2.2 / 0.56)) :=
  Fields.cert23Steps_of hcut t5 ⟨F23_5.Psd.psdQ, F23_5.Psd.psdF⟩ t6 ⟨F23_6.Psd.psdQ, F23_6.Psd.psdF⟩
    t7 ⟨F23_7.Psd.psdQ, F23_7.Psd.psdF⟩ t8 ⟨F23_8.Psd.psdQ, F23_8.Psd.psdF⟩

end D4Packing.CasePairs.Ladder.FieldsT
