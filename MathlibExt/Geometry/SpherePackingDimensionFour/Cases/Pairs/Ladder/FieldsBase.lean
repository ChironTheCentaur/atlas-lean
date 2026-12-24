/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F21_5Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F21_6Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F21_7Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F21_8Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F21_9Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_3Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_4Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_5Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F23_3Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F23_3Psd
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F23_4Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F23_4Psd

@[expose] public section

set_option autoImplicit false

/-!
# The ladder fields of the base-form files and the N23 cut files

`certLadder21F_of_triples` and `cert22F_of_triples`: the fields `CertLadder21F` (Lemma E.1 (a),
N = 21, m = 5..9) and `Cert22F` (Section E.4, N = 22, m = 3..5) from the bounds of the triple rows of
their files (`F*.Cert.Triples`). Everything else (pair rows, forms, one-point conditions) is proved.
`cut23_of_triples`: the step certificates of the cut files `23-3`, `23-4` from the bounds of their triple rows
under the cosine ceilings, in the form of the hypothesis `hcut` of `FieldsT.cert23Steps_of_triples`.
-/

namespace D4Packing.CasePairs.Ladder.FieldsBase

open D4Packing.Cases D4Packing.CasePairs D4Packing.CasePairsData

/-- **`CertLadder21F`** from the triple rows of its five files. -/
theorem certLadder21F_of_triples (t5 : F21_5.Cert.Triples) (t6 : F21_6.Cert.Triples)
    (t7 : F21_7.Cert.Triples) (t8 : F21_8.Cert.Triples) (t9 : F21_9.Cert.Triples) :
    CertLadder21F := by
  refine ⟨F21_5.Cert.cert t5, fun r hr => ?_⟩
  simp only [rungs21, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact F21_6.Cert.cert t6
  · exact F21_7.Cert.cert t7
  · exact F21_8.Cert.cert t8
  · exact F21_9.Cert.cert t9

/-- **`Cert22F`** from the triple rows of its three files. -/
theorem cert22F_of_triples (t3 : F22_3.Cert.Triples) (t4 : F22_4.Cert.Triples)
    (t5 : F22_5.Cert.Triples) : Cert22F :=
  ⟨F22_3.Cert.cert t3, F22_4.Cert.cert t4, F22_5.Cert.cert t5⟩

/-- **The step certificates of the cut files `23-3`, `23-4`** from their triple rows. -/
theorem cut23_of_triples (t3 : F23_3.Cert.Triples) (t4 : F23_4.Cert.Triples) :
    ∀ r ∈ rungs23d, r.1 ≤ 2 → StepCertF (cls2 (n := 23 + (r.1 + 2)) 23) (f2 2 2.115246)
      (f2 2.11525 r.2.1) (f2 r.2.2.2 (r.2.2.2 / 0.56)) := by
  intro r hr hr2
  simp only [rungs23d, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact F23_3.Cert.cert t3 ⟨F23_3.Psd.psdQ, F23_3.Psd.psdF⟩
  · exact F23_4.Cert.cert t4 ⟨F23_4.Psd.psdQ, F23_4.Psd.psdF⟩
  all_goals norm_num at hr2

end D4Packing.CasePairs.Ladder.FieldsBase
