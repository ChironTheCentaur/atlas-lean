/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06C03bCore

/-!
# Mixed Odd Chunk 9 for `[0.516969,0.517]x[1.396437,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t06c_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06c_03b_od9_0 :
    m9t06c_03b_odBoxOk 9
      ⟨80, 81, 8, 38, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_1 :
    m9t06c_03b_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_2 :
    m9t06c_03b_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_3 :
    m9t06c_03b_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_4 :
    m9t06c_03b_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_5 :
    m9t06c_03b_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_6 :
    m9t06c_03b_odBoxOk 9
      ⟨168, 169, 16, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_7 :
    m9t06c_03b_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_8 :
    m9t06c_03b_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_9 :
    m9t06c_03b_odBoxOk 9
      ⟨340, 341, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_10 :
    m9t06c_03b_odBoxOk 9
      ⟨682, 683, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_11 :
    m9t06c_03b_odBoxOk 9
      ⟨683, 684, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_12 :
    m9t06c_03b_odBoxOk 9
      ⟨1368, 1369, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_13 :
    m9t06c_03b_odBoxOk 9
      ⟨1369, 1370, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_14 :
    m9t06c_03b_odBoxOk 9
      ⟨2740, 2741, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_15 :
    m9t06c_03b_odBoxOk 9
      ⟨2741, 2743, 256, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_16 :
    m9t06c_03b_odBoxOk 9
      ⟨2743, 2745, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_17 :
    m9t06c_03b_odBoxOk 9
      ⟨2745, 2749, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_18 :
    m9t06c_03b_odBoxOk 9
      ⟨2749, 2753, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_19 :
    m9t06c_03b_odBoxOk 9
      ⟨2753, 2761, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_20 :
    m9t06c_03b_odBoxOk 9
      ⟨2761, 2769, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_21 :
    m9t06c_03b_odBoxOk 9
      ⟨2769, 2777, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_22 :
    m9t06c_03b_odBoxOk 9
      ⟨2777, 2793, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_23 :
    m9t06c_03b_odBoxOk 9
      ⟨2793, 2809, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_24 :
    m9t06c_03b_odBoxOk 9
      ⟨2809, 2825, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_25 :
    m9t06c_03b_odBoxOk 9
      ⟨2825, 2841, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_26 :
    m9t06c_03b_odBoxOk 9
      ⟨2841, 2873, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_27 :
    m9t06c_03b_odBoxOk 9
      ⟨2873, 2905, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_28 :
    m9t06c_03b_odBoxOk 9
      ⟨2905, 2937, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_29 :
    m9t06c_03b_odBoxOk 9
      ⟨2937, 2969, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_30 :
    m9t06c_03b_odBoxOk 9
      ⟨2969, 3001, 256, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_31 :
    m9t06c_03b_odBoxOk 9
      ⟨3001, 3065, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_32 :
    m9t06c_03b_odBoxOk 9
      ⟨3065, 3129, 256, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_33 :
    m9t06c_03b_odBoxOk 9
      ⟨3129, 3193, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_34 :
    m9t06c_03b_odBoxOk 9
      ⟨3193, 3257, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_35 :
    m9t06c_03b_odBoxOk 9
      ⟨3257, 3321, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_36 :
    m9t06c_03b_odBoxOk 9
      ⟨3321, 3385, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_37 :
    m9t06c_03b_odBoxOk 9
      ⟨3385, 3449, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_38 :
    m9t06c_03b_odBoxOk 9
      ⟨3449, 3513, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_39 :
    m9t06c_03b_odBoxOk 9
      ⟨3513, 3577, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_40 :
    m9t06c_03b_odBoxOk 9
      ⟨3577, 3705, 256, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_41 :
    m9t06c_03b_odBoxOk 9
      ⟨3705, 3833, 256, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_42 :
    m9t06c_03b_odBoxOk 9
      ⟨3833, 3961, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_43 :
    m9t06c_03b_odBoxOk 9
      ⟨3961, 4089, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_44 :
    m9t06c_03b_odBoxOk 9
      ⟨4089, 4217, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_45 :
    m9t06c_03b_odBoxOk 9
      ⟨4217, 4345, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_46 :
    m9t06c_03b_odBoxOk 9
      ⟨4345, 4473, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_47 :
    m9t06c_03b_odBoxOk 9
      ⟨4473, 4601, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_48 :
    m9t06c_03b_odBoxOk 9
      ⟨4601, 4729, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_49 :
    m9t06c_03b_odBoxOk 9
      ⟨4729, 4857, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_50 :
    m9t06c_03b_odBoxOk 9
      ⟨4857, 4985, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_51 :
    m9t06c_03b_odBoxOk 9
      ⟨4985, 5113, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_52 :
    m9t06c_03b_odBoxOk 9
      ⟨5113, 5241, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_53 :
    m9t06c_03b_odBoxOk 9
      ⟨5241, 5369, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_54 :
    m9t06c_03b_odBoxOk 9
      ⟨5369, 5497, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_55 :
    m9t06c_03b_odBoxOk 9
      ⟨5497, 5625, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_56 :
    m9t06c_03b_odBoxOk 9
      ⟨5625, 5753, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_57 :
    m9t06c_03b_odBoxOk 9
      ⟨5753, 6009, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_58 :
    m9t06c_03b_odBoxOk 9
      ⟨6009, 6265, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_59 :
    m9t06c_03b_odBoxOk 9
      ⟨6265, 6521, 256, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_60 :
    m9t06c_03b_odBoxOk 9
      ⟨6521, 6777, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_61 :
    m9t06c_03b_odBoxOk 9
      ⟨6777, 7033, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_62 :
    m9t06c_03b_odBoxOk 9
      ⟨7033, 7289, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_63 :
    m9t06c_03b_odBoxOk 9
      ⟨7289, 7545, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_64 :
    m9t06c_03b_odBoxOk 9
      ⟨7545, 7801, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_65 :
    m9t06c_03b_odBoxOk 9
      ⟨7801, 8057, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_66 :
    m9t06c_03b_odBoxOk 9
      ⟨8057, 8313, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_67 :
    m9t06c_03b_odBoxOk 9
      ⟨8313, 8569, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_68 :
    m9t06c_03b_odBoxOk 9
      ⟨8569, 8825, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_69 :
    m9t06c_03b_odBoxOk 9
      ⟨8825, 9081, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_70 :
    m9t06c_03b_odBoxOk 9
      ⟨9081, 9337, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_71 :
    m9t06c_03b_odBoxOk 9
      ⟨9337, 9593, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_72 :
    m9t06c_03b_odBoxOk 9
      ⟨9593, 10105, 256, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_73 :
    m9t06c_03b_odBoxOk 9
      ⟨10105, 10617, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_74 :
    m9t06c_03b_odBoxOk 9
      ⟨10617, 11129, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_75 :
    m9t06c_03b_odBoxOk 9
      ⟨11129, 11641, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06c_03b_od9_76 :
    m9t06c_03b_odBoxOk 9
      ⟨11641, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t06c_03b_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06c_03b_pPos m9t06c_03b_pNeg m9t06c_03b_pPosCol m9t06c_03b_pNegCol
      16543 16544 44686 44688 32000 9
      48 1 10 1 m9t06c_03b_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06c_03b_od9_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
