/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbbCore

/-!
# Mixed Odd Chunk 9 for `[0.516875,0.517]x[1.397375,1.3975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t07p_03bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbbbb_od9_0 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_1 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨161, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_2 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨163, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_3 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨165, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_4 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_5 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_6 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨338, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_7 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_8 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_9 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨682, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_10 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨683, 684, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_11 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨684, 685, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_12 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨1370, 1371, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_13 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨1371, 1372, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_14 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2744, 2745, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_15 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2745, 2747, 256, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_16 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2747, 2749, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_17 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2749, 2753, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_18 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2753, 2757, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_19 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2757, 2765, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_20 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2765, 2773, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_21 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2773, 2789, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_22 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2789, 2805, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_23 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2805, 2821, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_24 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2821, 2853, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_25 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2853, 2885, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_26 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2885, 2917, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_27 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2917, 2949, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_28 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨2949, 3013, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_29 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨3013, 3077, 256, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_30 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨3077, 3141, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_31 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨3141, 3205, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_32 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨3205, 3269, 256, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_33 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨3269, 3333, 256, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_34 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨3333, 3397, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_35 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨3397, 3525, 256, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_36 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨3525, 3653, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_37 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨3653, 3781, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_38 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨3781, 3909, 256, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_39 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨3909, 4037, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_40 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨4037, 4165, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_41 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨4165, 4293, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_42 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨4293, 4421, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_43 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨4421, 4549, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_44 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨4549, 4677, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_45 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨4677, 4805, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_46 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨4805, 4933, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_47 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨4933, 5061, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_48 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨5061, 5189, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_49 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨5189, 5445, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_50 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨5445, 5701, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_51 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨5701, 5957, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_52 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨5957, 6213, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_53 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨6213, 6469, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_54 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨6469, 6725, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_55 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨6725, 6981, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_56 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨6981, 7237, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_57 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨7237, 7493, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_58 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨7493, 7749, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_59 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨7749, 8005, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_60 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨8005, 8261, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_61 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨8261, 8517, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_62 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨8517, 8773, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_63 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨8773, 9029, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_64 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨9029, 9285, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_65 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨9285, 9797, 256, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_66 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨9797, 10309, 256, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_67 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨10309, 10821, 256, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_68 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨10821, 11333, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_69 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨22666, 23621, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbbb_od9_70 :
    m9t07p_03bbbbb_odBoxOk 9
      ⟨23621, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t07p_03bbbbb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbbb_pPos m9t07p_03bbbbb_pNeg m9t07p_03bbbbb_pPosCol m9t07p_03bbbbb_pNegCol
      4135 4136 11179 11180 8000 9
      48 1 10 1 m9t07p_03bbbbb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbbb_od9_70 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
