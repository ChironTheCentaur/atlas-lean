/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_6Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_7Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_8Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F22_9Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F23_5Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F23_6Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F23_7Cert
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.Bind.F23_8Cert

@[expose] public section

set_option autoImplicit false

/-!
# The ladder fields from the box files' certificates

* `certLadder22F_of`: the field `CertLadder22F` (Lemma E.1 (b), N = 22, m = 6..9) from the named inputs
  of the four box files `pairs/22-6` .. `22-9` (`F*Cert.Triples`, `Psd`, and `Disc` for the discount file
  `22-9`).
* `cert23Steps_of`: the body of `Cert23StepsF` (Lemma E.1 (c), N = 23, m = 3..8; the definition is in
  `Theorem612.lean`, copied here verbatim by the generator so this module does not import the capstone)
  from the named inputs of the box files `23-5` .. `23-8` and the step certificates of the cut files
  `23-3`, `23-4` (rows with `r.1 ≤ 2`), which this module does not prove.

The fields `CertLadder21F` (N = 21) and `Cert22F` (N = 22, m = 3..5) come from other files and are not
touched here.
-/

namespace D4Packing.CasePairs.Ladder.Fields

open D4Packing.Cases D4Packing.CasePairs D4Packing.CasePairsData

/-- **`CertLadder22F`** (Lemma E.1 (b)) from the named inputs of the four box files. -/
theorem certLadder22F_of
    (t6 : F22_6.Cert.Triples) (p6 : F22_6.Cert.Psd) (t7 : F22_7.Cert.Triples) (p7 : F22_7.Cert.Psd)
    (t8 : F22_8.Cert.Triples) (p8 : F22_8.Cert.Psd)
    (t9 : F22_9.Cert.Triples) (p9 : F22_9.Cert.Psd) (d9 : F22_9.Cert.Disc) :
    CertLadder22F := by
  intro r hr
  simp only [rungs22, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact F22_6.Cert.cert t6 p6
  · exact F22_7.Cert.cert t7 p7
  · exact F22_8.Cert.cert t8 p8
  · exact F22_9.Cert.cert t9 p9 d9

/-- **`Cert23StepsF`** (Lemma E.1 (c), its body verbatim) from the named inputs of the four box files
`23-5` .. `23-8` and the step certificates of the cut files `23-3`, `23-4`. -/
theorem cert23Steps_of
    (hcut : ∀ r ∈ rungs23d, r.1 ≤ 2 → StepCertF (cls2 (n := 23 + (r.1 + 2)) 23) (f2 2 2.115246) (f2 2.11525 r.2.1)
    (f2 r.2.2.2 (r.2.2.2 / 0.56)))
    (t5 : F23_5.Cert.Triples) (p5 : F23_5.Cert.Psd) (t6 : F23_6.Cert.Triples) (p6 : F23_6.Cert.Psd)
    (t7 : F23_7.Cert.Triples) (p7 : F23_7.Cert.Psd) (t8 : F23_8.Cert.Triples) (p8 : F23_8.Cert.Psd) :
    ∀ r ∈ rungs23d, StepCertF (cls2 (n := 23 + (r.1 + 2)) 23) (f2 2 2.115246) (f2 2.11525 r.2.1)
    (f2 r.2.2.2 (r.2.2.2 / 0.56)) := by
  intro r hr
  have hr' := hr
  simp only [rungs23d, List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcut _ hr (by norm_num)
  · exact hcut _ hr (by norm_num)
  · exact F23_5.Cert.cert t5 p5
  · exact F23_6.Cert.cert t6 p6
  · exact F23_7.Cert.cert t7 p7
  · exact F23_8.Cert.cert t8 p8

end D4Packing.CasePairs.Ladder.Fields
