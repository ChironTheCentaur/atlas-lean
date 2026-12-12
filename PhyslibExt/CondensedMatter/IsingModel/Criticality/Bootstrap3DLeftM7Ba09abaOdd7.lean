/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09abaCore

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.515]x[1.29,1.29125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7ba_09aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_09aba_od7_0 :
    m7ba_09aba_odBoxOk 7
      ⟨64, 65, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_1 :
    m7ba_09aba_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_2 :
    m7ba_09aba_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_3 :
    m7ba_09aba_odBoxOk 7
      ⟨132, 133, 16, 40, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_4 :
    m7ba_09aba_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_5 :
    m7ba_09aba_odBoxOk 7
      ⟨267, 268, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_6 :
    m7ba_09aba_odBoxOk 7
      ⟨268, 269, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_7 :
    m7ba_09aba_odBoxOk 7
      ⟨538, 539, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_8 :
    m7ba_09aba_odBoxOk 7
      ⟨539, 540, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_9 :
    m7ba_09aba_odBoxOk 7
      ⟨540, 541, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_10 :
    m7ba_09aba_odBoxOk 7
      ⟨541, 542, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_11 :
    m7ba_09aba_odBoxOk 7
      ⟨542, 543, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_12 :
    m7ba_09aba_odBoxOk 7
      ⟨543, 544, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_13 :
    m7ba_09aba_odBoxOk 7
      ⟨544, 545, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_14 :
    m7ba_09aba_odBoxOk 7
      ⟨545, 546, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_15 :
    m7ba_09aba_odBoxOk 7
      ⟨546, 547, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_16 :
    m7ba_09aba_odBoxOk 7
      ⟨547, 549, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_17 :
    m7ba_09aba_odBoxOk 7
      ⟨549, 551, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_18 :
    m7ba_09aba_odBoxOk 7
      ⟨551, 553, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_19 :
    m7ba_09aba_odBoxOk 7
      ⟨553, 555, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_20 :
    m7ba_09aba_odBoxOk 7
      ⟨555, 557, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_21 :
    m7ba_09aba_odBoxOk 7
      ⟨557, 559, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_22 :
    m7ba_09aba_odBoxOk 7
      ⟨559, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_23 :
    m7ba_09aba_odBoxOk 7
      ⟨563, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_24 :
    m7ba_09aba_odBoxOk 7
      ⟨567, 571, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_25 :
    m7ba_09aba_odBoxOk 7
      ⟨571, 575, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_26 :
    m7ba_09aba_odBoxOk 7
      ⟨575, 579, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_27 :
    m7ba_09aba_odBoxOk 7
      ⟨579, 583, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_28 :
    m7ba_09aba_odBoxOk 7
      ⟨583, 587, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_29 :
    m7ba_09aba_odBoxOk 7
      ⟨587, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_30 :
    m7ba_09aba_odBoxOk 7
      ⟨591, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_31 :
    m7ba_09aba_odBoxOk 7
      ⟨595, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_32 :
    m7ba_09aba_odBoxOk 7
      ⟨599, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_33 :
    m7ba_09aba_odBoxOk 7
      ⟨603, 611, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_34 :
    m7ba_09aba_odBoxOk 7
      ⟨611, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_35 :
    m7ba_09aba_odBoxOk 7
      ⟨619, 627, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_36 :
    m7ba_09aba_odBoxOk 7
      ⟨627, 635, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_37 :
    m7ba_09aba_odBoxOk 7
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_38 :
    m7ba_09aba_odBoxOk 7
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_39 :
    m7ba_09aba_odBoxOk 7
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_40 :
    m7ba_09aba_odBoxOk 7
      ⟨659, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_41 :
    m7ba_09aba_odBoxOk 7
      ⟨667, 675, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_42 :
    m7ba_09aba_odBoxOk 7
      ⟨675, 683, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_43 :
    m7ba_09aba_odBoxOk 7
      ⟨683, 691, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_44 :
    m7ba_09aba_odBoxOk 7
      ⟨691, 699, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_45 :
    m7ba_09aba_odBoxOk 7
      ⟨699, 707, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_46 :
    m7ba_09aba_odBoxOk 7
      ⟨707, 723, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_47 :
    m7ba_09aba_odBoxOk 7
      ⟨723, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_48 :
    m7ba_09aba_odBoxOk 7
      ⟨739, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_49 :
    m7ba_09aba_odBoxOk 7
      ⟨755, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_50 :
    m7ba_09aba_odBoxOk 7
      ⟨771, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_51 :
    m7ba_09aba_odBoxOk 7
      ⟨787, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_52 :
    m7ba_09aba_odBoxOk 7
      ⟨803, 819, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_53 :
    m7ba_09aba_odBoxOk 7
      ⟨819, 835, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_54 :
    m7ba_09aba_odBoxOk 7
      ⟨835, 851, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_55 :
    m7ba_09aba_odBoxOk 7
      ⟨851, 867, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_56 :
    m7ba_09aba_odBoxOk 7
      ⟨867, 883, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_57 :
    m7ba_09aba_odBoxOk 7
      ⟨883, 899, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_58 :
    m7ba_09aba_odBoxOk 7
      ⟨899, 931, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_59 :
    m7ba_09aba_odBoxOk 7
      ⟨931, 963, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_60 :
    m7ba_09aba_odBoxOk 7
      ⟨963, 995, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_61 :
    m7ba_09aba_odBoxOk 7
      ⟨995, 1027, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_62 :
    m7ba_09aba_odBoxOk 7
      ⟨1027, 1059, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_63 :
    m7ba_09aba_odBoxOk 7
      ⟨1059, 1091, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_64 :
    m7ba_09aba_odBoxOk 7
      ⟨1091, 1123, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_65 :
    m7ba_09aba_odBoxOk 7
      ⟨1123, 1155, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_66 :
    m7ba_09aba_odBoxOk 7
      ⟨1155, 1187, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_67 :
    m7ba_09aba_odBoxOk 7
      ⟨1187, 1219, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_68 :
    m7ba_09aba_odBoxOk 7
      ⟨1219, 1251, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_69 :
    m7ba_09aba_odBoxOk 7
      ⟨1251, 1283, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_70 :
    m7ba_09aba_odBoxOk 7
      ⟨1283, 1315, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_71 :
    m7ba_09aba_odBoxOk 7
      ⟨1315, 1379, 64, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_72 :
    m7ba_09aba_odBoxOk 7
      ⟨1379, 1443, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_73 :
    m7ba_09aba_odBoxOk 7
      ⟨1443, 1507, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_74 :
    m7ba_09aba_odBoxOk 7
      ⟨1507, 1571, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_75 :
    m7ba_09aba_odBoxOk 7
      ⟨1571, 1635, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_76 :
    m7ba_09aba_odBoxOk 7
      ⟨1635, 1699, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_77 :
    m7ba_09aba_odBoxOk 7
      ⟨1699, 1763, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_78 :
    m7ba_09aba_odBoxOk 7
      ⟨1763, 1827, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_79 :
    m7ba_09aba_odBoxOk 7
      ⟨1827, 1891, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_80 :
    m7ba_09aba_odBoxOk 7
      ⟨1891, 1955, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_81 :
    m7ba_09aba_odBoxOk 7
      ⟨1955, 2019, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_82 :
    m7ba_09aba_odBoxOk 7
      ⟨2019, 2083, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_83 :
    m7ba_09aba_odBoxOk 7
      ⟨2083, 2211, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_84 :
    m7ba_09aba_odBoxOk 7
      ⟨2211, 2339, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_85 :
    m7ba_09aba_odBoxOk 7
      ⟨2339, 2467, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_86 :
    m7ba_09aba_odBoxOk 7
      ⟨2467, 2595, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_87 :
    m7ba_09aba_odBoxOk 7
      ⟨2595, 2723, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_88 :
    m7ba_09aba_odBoxOk 7
      ⟨2723, 2851, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_89 :
    m7ba_09aba_odBoxOk 7
      ⟨5702, 5923, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_90 :
    m7ba_09aba_odBoxOk 7
      ⟨5923, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09aba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 7
      48 1
      963 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 7
      48 1
      8 1 (m7ba_09aba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_59 <|
  hr
private theorem m7ba_09aba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 7
      48 1
      963 64 m7ba_09aba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09aba_od7_90 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_09aba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09aba_pPos m7ba_09aba_pNeg m7ba_09aba_pPosCol m7ba_09aba_pNegCol
      2057 2060 5160 5165 4000 7
      48 1
      8 1 m7ba_09aba_od7_boxes = true :=
  m7ba_09aba_od7_ok_s0 <|
  m7ba_09aba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
