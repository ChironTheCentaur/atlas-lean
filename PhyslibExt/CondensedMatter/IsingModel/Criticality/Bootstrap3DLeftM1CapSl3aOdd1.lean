/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl3aCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.501828125, 0.501875] x [1.1355, 1.1450]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `lm1CapSl3a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl3a_od1_0 :
    lm1CapSl3a_odBoxOk 1 ⟨16, 17, 8, 38, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_1 :
    lm1CapSl3a_odBoxOk 1 ⟨34, 35, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_2 :
    lm1CapSl3a_odBoxOk 1 ⟨35, 36, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_3 :
    lm1CapSl3a_odBoxOk 1 ⟨36, 37, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_4 :
    lm1CapSl3a_odBoxOk 1 ⟨37, 38, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_5 :
    lm1CapSl3a_odBoxOk 1 ⟨38, 39, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_6 :
    lm1CapSl3a_odBoxOk 1 ⟨39, 40, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_7 :
    lm1CapSl3a_odBoxOk 1 ⟨80, 81, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_8 :
    lm1CapSl3a_odBoxOk 1 ⟨81, 83, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_9 :
    lm1CapSl3a_odBoxOk 1 ⟨83, 85, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_10 :
    lm1CapSl3a_odBoxOk 1 ⟨85, 87, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_11 :
    lm1CapSl3a_odBoxOk 1 ⟨87, 89, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_12 :
    lm1CapSl3a_odBoxOk 1 ⟨89, 91, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_13 :
    lm1CapSl3a_odBoxOk 1 ⟨91, 93, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_14 :
    lm1CapSl3a_odBoxOk 1 ⟨93, 95, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_15 :
    lm1CapSl3a_odBoxOk 1 ⟨95, 99, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_16 :
    lm1CapSl3a_odBoxOk 1 ⟨99, 103, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_17 :
    lm1CapSl3a_odBoxOk 1 ⟨103, 107, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_18 :
    lm1CapSl3a_odBoxOk 1 ⟨107, 111, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_19 :
    lm1CapSl3a_odBoxOk 1 ⟨111, 115, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_20 :
    lm1CapSl3a_odBoxOk 1 ⟨115, 119, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_21 :
    lm1CapSl3a_odBoxOk 1 ⟨119, 123, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_22 :
    lm1CapSl3a_odBoxOk 1 ⟨123, 127, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_23 :
    lm1CapSl3a_odBoxOk 1 ⟨127, 135, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_24 :
    lm1CapSl3a_odBoxOk 1 ⟨135, 143, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_25 :
    lm1CapSl3a_odBoxOk 1 ⟨143, 151, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_26 :
    lm1CapSl3a_odBoxOk 1 ⟨151, 159, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_27 :
    lm1CapSl3a_odBoxOk 1 ⟨159, 167, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_28 :
    lm1CapSl3a_odBoxOk 1 ⟨167, 175, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_29 :
    lm1CapSl3a_odBoxOk 1 ⟨175, 183, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_30 :
    lm1CapSl3a_odBoxOk 1 ⟨183, 191, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_31 :
    lm1CapSl3a_odBoxOk 1 ⟨191, 199, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_32 :
    lm1CapSl3a_odBoxOk 1 ⟨199, 207, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_33 :
    lm1CapSl3a_odBoxOk 1 ⟨207, 215, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_34 :
    lm1CapSl3a_odBoxOk 1 ⟨215, 223, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_35 :
    lm1CapSl3a_odBoxOk 1 ⟨223, 231, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_36 :
    lm1CapSl3a_odBoxOk 1 ⟨231, 239, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_37 :
    lm1CapSl3a_odBoxOk 1 ⟨239, 247, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_38 :
    lm1CapSl3a_odBoxOk 1 ⟨247, 255, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_39 :
    lm1CapSl3a_odBoxOk 1 ⟨255, 263, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_40 :
    lm1CapSl3a_odBoxOk 1 ⟨263, 271, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_41 :
    lm1CapSl3a_odBoxOk 1 ⟨271, 279, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_42 :
    lm1CapSl3a_odBoxOk 1 ⟨279, 287, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_43 :
    lm1CapSl3a_odBoxOk 1 ⟨287, 295, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_44 :
    lm1CapSl3a_odBoxOk 1 ⟨295, 311, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_45 :
    lm1CapSl3a_odBoxOk 1 ⟨311, 327, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_46 :
    lm1CapSl3a_odBoxOk 1 ⟨327, 343, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_47 :
    lm1CapSl3a_odBoxOk 1 ⟨343, 359, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_48 :
    lm1CapSl3a_odBoxOk 1 ⟨359, 375, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_49 :
    lm1CapSl3a_odBoxOk 1 ⟨375, 391, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_50 :
    lm1CapSl3a_odBoxOk 1 ⟨391, 423, 32, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_51 :
    lm1CapSl3a_odBoxOk 1 ⟨423, 455, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_52 :
    lm1CapSl3a_odBoxOk 1 ⟨455, 487, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_53 :
    lm1CapSl3a_odBoxOk 1 ⟨487, 519, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_54 :
    lm1CapSl3a_odBoxOk 1 ⟨519, 551, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_55 :
    lm1CapSl3a_odBoxOk 1 ⟨551, 583, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_56 :
    lm1CapSl3a_odBoxOk 1 ⟨583, 647, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_57 :
    lm1CapSl3a_odBoxOk 1 ⟨647, 711, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_58 :
    lm1CapSl3a_odBoxOk 1 ⟨711, 775, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_59 :
    lm1CapSl3a_odBoxOk 1 ⟨775, 839, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_60 :
    lm1CapSl3a_odBoxOk 1 ⟨839, 903, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_61 :
    lm1CapSl3a_odBoxOk 1 ⟨903, 967, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_62 :
    lm1CapSl3a_odBoxOk 1 ⟨967, 1031, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_63 :
    lm1CapSl3a_odBoxOk 1 ⟨1031, 1159, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl3a_od1_64 :
    lm1CapSl3a_odBoxOk 1 ⟨1159, 1280, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl3a_od1_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl3a_pPos lm1CapSl3a_pNeg
      lm1CapSl3a_pPosCol lm1CapSl3a_pNegCol 32117 32120 72672 73280 64000 1
      40 1 2 1 lm1CapSl3a_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl3a_od1_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
