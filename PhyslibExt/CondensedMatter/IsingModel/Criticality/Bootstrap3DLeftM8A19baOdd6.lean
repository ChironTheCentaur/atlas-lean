/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A19baCore

/-!
# Mixed Odd Chunk 6 for `[0.516,0.517]x[1.2175,1.21875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8a_19ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_19ba_od6_0 :
    m8a_19ba_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_1 :
    m8a_19ba_odBoxOk 6
      ⟨113, 114, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_2 :
    m8a_19ba_odBoxOk 6
      ⟨228, 229, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_3 :
    m8a_19ba_odBoxOk 6
      ⟨229, 230, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_4 :
    m8a_19ba_odBoxOk 6
      ⟨230, 231, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_5 :
    m8a_19ba_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_6 :
    m8a_19ba_odBoxOk 6
      ⟨232, 233, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_7 :
    m8a_19ba_odBoxOk 6
      ⟨233, 234, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_8 :
    m8a_19ba_odBoxOk 6
      ⟨234, 235, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_9 :
    m8a_19ba_odBoxOk 6
      ⟨235, 236, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_10 :
    m8a_19ba_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_11 :
    m8a_19ba_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_12 :
    m8a_19ba_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_13 :
    m8a_19ba_odBoxOk 6
      ⟨239, 240, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_14 :
    m8a_19ba_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_15 :
    m8a_19ba_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_16 :
    m8a_19ba_odBoxOk 6
      ⟨121, 122, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_17 :
    m8a_19ba_odBoxOk 6
      ⟨122, 123, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_18 :
    m8a_19ba_odBoxOk 6
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_19 :
    m8a_19ba_odBoxOk 6
      ⟨124, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_20 :
    m8a_19ba_odBoxOk 6
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_21 :
    m8a_19ba_odBoxOk 6
      ⟨126, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_22 :
    m8a_19ba_odBoxOk 6
      ⟨127, 129, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_23 :
    m8a_19ba_odBoxOk 6
      ⟨129, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_24 :
    m8a_19ba_odBoxOk 6
      ⟨131, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_25 :
    m8a_19ba_odBoxOk 6
      ⟨133, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_26 :
    m8a_19ba_odBoxOk 6
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_27 :
    m8a_19ba_odBoxOk 6
      ⟨137, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_28 :
    m8a_19ba_odBoxOk 6
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_29 :
    m8a_19ba_odBoxOk 6
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_30 :
    m8a_19ba_odBoxOk 6
      ⟨143, 147, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_31 :
    m8a_19ba_odBoxOk 6
      ⟨147, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_32 :
    m8a_19ba_odBoxOk 6
      ⟨151, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_33 :
    m8a_19ba_odBoxOk 6
      ⟨155, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_34 :
    m8a_19ba_odBoxOk 6
      ⟨159, 163, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_35 :
    m8a_19ba_odBoxOk 6
      ⟨163, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_36 :
    m8a_19ba_odBoxOk 6
      ⟨167, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_37 :
    m8a_19ba_odBoxOk 6
      ⟨171, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_38 :
    m8a_19ba_odBoxOk 6
      ⟨175, 183, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_39 :
    m8a_19ba_odBoxOk 6
      ⟨183, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_40 :
    m8a_19ba_odBoxOk 6
      ⟨191, 199, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_41 :
    m8a_19ba_odBoxOk 6
      ⟨199, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_42 :
    m8a_19ba_odBoxOk 6
      ⟨207, 215, 16, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_43 :
    m8a_19ba_odBoxOk 6
      ⟨215, 223, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_44 :
    m8a_19ba_odBoxOk 6
      ⟨223, 231, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_45 :
    m8a_19ba_odBoxOk 6
      ⟨231, 247, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_46 :
    m8a_19ba_odBoxOk 6
      ⟨247, 263, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_47 :
    m8a_19ba_odBoxOk 6
      ⟨263, 279, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_48 :
    m8a_19ba_odBoxOk 6
      ⟨279, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_49 :
    m8a_19ba_odBoxOk 6
      ⟨295, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_50 :
    m8a_19ba_odBoxOk 6
      ⟨311, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_51 :
    m8a_19ba_odBoxOk 6
      ⟨327, 343, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_52 :
    m8a_19ba_odBoxOk 6
      ⟨343, 375, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_53 :
    m8a_19ba_odBoxOk 6
      ⟨375, 407, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_54 :
    m8a_19ba_odBoxOk 6
      ⟨407, 439, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_55 :
    m8a_19ba_odBoxOk 6
      ⟨439, 471, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_56 :
    m8a_19ba_odBoxOk 6
      ⟨471, 503, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_57 :
    m8a_19ba_odBoxOk 6
      ⟨503, 535, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_58 :
    m8a_19ba_odBoxOk 6
      ⟨535, 567, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_59 :
    m8a_19ba_odBoxOk 6
      ⟨567, 631, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_60 :
    m8a_19ba_odBoxOk 6
      ⟨631, 695, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_61 :
    m8a_19ba_odBoxOk 6
      ⟨695, 759, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_19ba_od6_62 :
    m8a_19ba_odBoxOk 6
      ⟨759, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8a_19ba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_19ba_pPos m8a_19ba_pNeg m8a_19ba_pPosCol m8a_19ba_pNegCol
      2064 2068 4870 4875 4000 6
      48 1 7 1 m8a_19ba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_19ba_od6_62 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
