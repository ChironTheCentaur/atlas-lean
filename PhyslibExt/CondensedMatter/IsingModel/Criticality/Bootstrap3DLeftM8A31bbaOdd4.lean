/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A31bbaCore

/-!
# Mixed Odd Chunk 4 for `[0.516,0.5165]x[1.27875,1.28]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m8a_31bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_31bba_od4_0 :
    m8a_31bba_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_1 :
    m8a_31bba_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_2 :
    m8a_31bba_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_3 :
    m8a_31bba_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_4 :
    m8a_31bba_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_5 :
    m8a_31bba_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_6 :
    m8a_31bba_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_7 :
    m8a_31bba_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_8 :
    m8a_31bba_odBoxOk 4
      ⟨176, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_9 :
    m8a_31bba_odBoxOk 4
      ⟨177, 178, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_10 :
    m8a_31bba_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_11 :
    m8a_31bba_odBoxOk 4
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_12 :
    m8a_31bba_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_13 :
    m8a_31bba_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_14 :
    m8a_31bba_odBoxOk 4
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_15 :
    m8a_31bba_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_16 :
    m8a_31bba_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_17 :
    m8a_31bba_odBoxOk 4
      ⟨185, 186, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_18 :
    m8a_31bba_odBoxOk 4
      ⟨186, 187, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_19 :
    m8a_31bba_odBoxOk 4
      ⟨187, 188, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_20 :
    m8a_31bba_odBoxOk 4
      ⟨376, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_21 :
    m8a_31bba_odBoxOk 4
      ⟨377, 378, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_22 :
    m8a_31bba_odBoxOk 4
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_23 :
    m8a_31bba_odBoxOk 4
      ⟨379, 380, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_24 :
    m8a_31bba_odBoxOk 4
      ⟨380, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_25 :
    m8a_31bba_odBoxOk 4
      ⟨381, 383, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_26 :
    m8a_31bba_odBoxOk 4
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_27 :
    m8a_31bba_odBoxOk 4
      ⟨385, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_28 :
    m8a_31bba_odBoxOk 4
      ⟨387, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_29 :
    m8a_31bba_odBoxOk 4
      ⟨389, 391, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_30 :
    m8a_31bba_odBoxOk 4
      ⟨391, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_31 :
    m8a_31bba_odBoxOk 4
      ⟨395, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_32 :
    m8a_31bba_odBoxOk 4
      ⟨399, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_33 :
    m8a_31bba_odBoxOk 4
      ⟨403, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_34 :
    m8a_31bba_odBoxOk 4
      ⟨407, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_35 :
    m8a_31bba_odBoxOk 4
      ⟨411, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_36 :
    m8a_31bba_odBoxOk 4
      ⟨415, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_37 :
    m8a_31bba_odBoxOk 4
      ⟨423, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_38 :
    m8a_31bba_odBoxOk 4
      ⟨431, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_39 :
    m8a_31bba_odBoxOk 4
      ⟨439, 447, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_40 :
    m8a_31bba_odBoxOk 4
      ⟨447, 455, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_41 :
    m8a_31bba_odBoxOk 4
      ⟨455, 463, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_42 :
    m8a_31bba_odBoxOk 4
      ⟨463, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_43 :
    m8a_31bba_odBoxOk 4
      ⟨471, 479, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_44 :
    m8a_31bba_odBoxOk 4
      ⟨479, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_45 :
    m8a_31bba_odBoxOk 4
      ⟨495, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_46 :
    m8a_31bba_odBoxOk 4
      ⟨511, 527, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_47 :
    m8a_31bba_odBoxOk 4
      ⟨527, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_48 :
    m8a_31bba_odBoxOk 4
      ⟨543, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_49 :
    m8a_31bba_odBoxOk 4
      ⟨559, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_50 :
    m8a_31bba_odBoxOk 4
      ⟨575, 591, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_51 :
    m8a_31bba_odBoxOk 4
      ⟨591, 607, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_52 :
    m8a_31bba_odBoxOk 4
      ⟨607, 623, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_53 :
    m8a_31bba_odBoxOk 4
      ⟨623, 655, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_54 :
    m8a_31bba_odBoxOk 4
      ⟨655, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_55 :
    m8a_31bba_odBoxOk 4
      ⟨687, 719, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_56 :
    m8a_31bba_odBoxOk 4
      ⟨719, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_57 :
    m8a_31bba_odBoxOk 4
      ⟨751, 783, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_58 :
    m8a_31bba_odBoxOk 4
      ⟨783, 815, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_59 :
    m8a_31bba_odBoxOk 4
      ⟨815, 847, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_60 :
    m8a_31bba_odBoxOk 4
      ⟨847, 879, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_61 :
    m8a_31bba_odBoxOk 4
      ⟨879, 943, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_62 :
    m8a_31bba_odBoxOk 4
      ⟨943, 1007, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_63 :
    m8a_31bba_odBoxOk 4
      ⟨1007, 1071, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_64 :
    m8a_31bba_odBoxOk 4
      ⟨1071, 1135, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_65 :
    m8a_31bba_odBoxOk 4
      ⟨1135, 1199, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_66 :
    m8a_31bba_odBoxOk 4
      ⟨1199, 1263, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_67 :
    m8a_31bba_odBoxOk 4
      ⟨1263, 1327, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_68 :
    m8a_31bba_odBoxOk 4
      ⟨1327, 1455, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_69 :
    m8a_31bba_odBoxOk 4
      ⟨1455, 1583, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_70 :
    m8a_31bba_odBoxOk 4
      ⟨1583, 1711, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_71 :
    m8a_31bba_odBoxOk 4
      ⟨1711, 1839, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_72 :
    m8a_31bba_odBoxOk 4
      ⟨1839, 1967, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_73 :
    m8a_31bba_odBoxOk 4
      ⟨1967, 2095, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_74 :
    m8a_31bba_odBoxOk 4
      ⟨2095, 2223, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_75 :
    m8a_31bba_odBoxOk 4
      ⟨2223, 2479, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_76 :
    m8a_31bba_odBoxOk 4
      ⟨2479, 2735, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_77 :
    m8a_31bba_odBoxOk 4
      ⟨2735, 2991, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_31bba_od4_78 :
    m8a_31bba_odBoxOk 4
      ⟨2991, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8a_31bba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_31bba_pPos m8a_31bba_pNeg m8a_31bba_pPosCol m8a_31bba_pNegCol
      2064 2066 5115 5120 4000 4
      48 1 5 1 m8a_31bba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_31bba_od4_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
