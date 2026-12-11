/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abaCore

/-!
# Mixed Odd Chunk 5 for `[0.51425,0.515]x[1.35375,1.354688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7bbco_00aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00aba_od5_0 :
    m7bbco_00aba_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_1 :
    m7bbco_00aba_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_2 :
    m7bbco_00aba_odBoxOk 5
      ⟨98, 99, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_3 :
    m7bbco_00aba_odBoxOk 5
      ⟨198, 199, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_4 :
    m7bbco_00aba_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_5 :
    m7bbco_00aba_odBoxOk 5
      ⟨200, 201, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_6 :
    m7bbco_00aba_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_7 :
    m7bbco_00aba_odBoxOk 5
      ⟨403, 404, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_8 :
    m7bbco_00aba_odBoxOk 5
      ⟨404, 405, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_9 :
    m7bbco_00aba_odBoxOk 5
      ⟨810, 811, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_10 :
    m7bbco_00aba_odBoxOk 5
      ⟨811, 812, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_11 :
    m7bbco_00aba_odBoxOk 5
      ⟨812, 813, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_12 :
    m7bbco_00aba_odBoxOk 5
      ⟨813, 814, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_13 :
    m7bbco_00aba_odBoxOk 5
      ⟨814, 815, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_14 :
    m7bbco_00aba_odBoxOk 5
      ⟨815, 816, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_15 :
    m7bbco_00aba_odBoxOk 5
      ⟨816, 817, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_16 :
    m7bbco_00aba_odBoxOk 5
      ⟨817, 819, 128, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_17 :
    m7bbco_00aba_odBoxOk 5
      ⟨819, 821, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_18 :
    m7bbco_00aba_odBoxOk 5
      ⟨821, 823, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_19 :
    m7bbco_00aba_odBoxOk 5
      ⟨823, 825, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_20 :
    m7bbco_00aba_odBoxOk 5
      ⟨825, 827, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_21 :
    m7bbco_00aba_odBoxOk 5
      ⟨827, 829, 128, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_22 :
    m7bbco_00aba_odBoxOk 5
      ⟨829, 833, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_23 :
    m7bbco_00aba_odBoxOk 5
      ⟨833, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_24 :
    m7bbco_00aba_odBoxOk 5
      ⟨835, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_25 :
    m7bbco_00aba_odBoxOk 5
      ⟨837, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_26 :
    m7bbco_00aba_odBoxOk 5
      ⟨839, 843, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_27 :
    m7bbco_00aba_odBoxOk 5
      ⟨843, 847, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_28 :
    m7bbco_00aba_odBoxOk 5
      ⟨847, 851, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_29 :
    m7bbco_00aba_odBoxOk 5
      ⟨851, 855, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_30 :
    m7bbco_00aba_odBoxOk 5
      ⟨855, 859, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_31 :
    m7bbco_00aba_odBoxOk 5
      ⟨859, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_32 :
    m7bbco_00aba_odBoxOk 5
      ⟨863, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_33 :
    m7bbco_00aba_odBoxOk 5
      ⟨867, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_34 :
    m7bbco_00aba_odBoxOk 5
      ⟨871, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_35 :
    m7bbco_00aba_odBoxOk 5
      ⟨875, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_36 :
    m7bbco_00aba_odBoxOk 5
      ⟨879, 883, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_37 :
    m7bbco_00aba_odBoxOk 5
      ⟨883, 887, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_38 :
    m7bbco_00aba_odBoxOk 5
      ⟨887, 891, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_39 :
    m7bbco_00aba_odBoxOk 5
      ⟨891, 895, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_40 :
    m7bbco_00aba_odBoxOk 5
      ⟨895, 899, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_41 :
    m7bbco_00aba_odBoxOk 5
      ⟨899, 903, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_42 :
    m7bbco_00aba_odBoxOk 5
      ⟨903, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_43 :
    m7bbco_00aba_odBoxOk 5
      ⟨907, 911, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_44 :
    m7bbco_00aba_odBoxOk 5
      ⟨911, 915, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_45 :
    m7bbco_00aba_odBoxOk 5
      ⟨915, 919, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_46 :
    m7bbco_00aba_odBoxOk 5
      ⟨919, 923, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_47 :
    m7bbco_00aba_odBoxOk 5
      ⟨923, 927, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_48 :
    m7bbco_00aba_odBoxOk 5
      ⟨927, 935, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_49 :
    m7bbco_00aba_odBoxOk 5
      ⟨935, 943, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_50 :
    m7bbco_00aba_odBoxOk 5
      ⟨943, 951, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_51 :
    m7bbco_00aba_odBoxOk 5
      ⟨951, 959, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_52 :
    m7bbco_00aba_odBoxOk 5
      ⟨959, 967, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_53 :
    m7bbco_00aba_odBoxOk 5
      ⟨967, 975, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_54 :
    m7bbco_00aba_odBoxOk 5
      ⟨975, 991, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_55 :
    m7bbco_00aba_odBoxOk 5
      ⟨991, 1007, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_56 :
    m7bbco_00aba_odBoxOk 5
      ⟨1007, 1023, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_57 :
    m7bbco_00aba_odBoxOk 5
      ⟨1023, 1039, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_58 :
    m7bbco_00aba_odBoxOk 5
      ⟨1039, 1055, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_59 :
    m7bbco_00aba_odBoxOk 5
      ⟨1055, 1071, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_60 :
    m7bbco_00aba_odBoxOk 5
      ⟨1071, 1087, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_61 :
    m7bbco_00aba_odBoxOk 5
      ⟨1087, 1119, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_62 :
    m7bbco_00aba_odBoxOk 5
      ⟨1119, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_63 :
    m7bbco_00aba_odBoxOk 5
      ⟨1151, 1183, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_64 :
    m7bbco_00aba_odBoxOk 5
      ⟨1183, 1215, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_65 :
    m7bbco_00aba_odBoxOk 5
      ⟨1215, 1247, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_66 :
    m7bbco_00aba_odBoxOk 5
      ⟨1247, 1279, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_67 :
    m7bbco_00aba_odBoxOk 5
      ⟨1279, 1311, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_68 :
    m7bbco_00aba_odBoxOk 5
      ⟨1311, 1375, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_69 :
    m7bbco_00aba_odBoxOk 5
      ⟨1375, 1439, 128, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_70 :
    m7bbco_00aba_odBoxOk 5
      ⟨1439, 1503, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_71 :
    m7bbco_00aba_odBoxOk 5
      ⟨1503, 1567, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_72 :
    m7bbco_00aba_odBoxOk 5
      ⟨1567, 1631, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_73 :
    m7bbco_00aba_odBoxOk 5
      ⟨1631, 1695, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_74 :
    m7bbco_00aba_odBoxOk 5
      ⟨1695, 1759, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_75 :
    m7bbco_00aba_odBoxOk 5
      ⟨1759, 1823, 128, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_76 :
    m7bbco_00aba_odBoxOk 5
      ⟨1823, 1887, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_77 :
    m7bbco_00aba_odBoxOk 5
      ⟨1887, 2015, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_78 :
    m7bbco_00aba_odBoxOk 5
      ⟨2015, 2143, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_79 :
    m7bbco_00aba_odBoxOk 5
      ⟨2143, 2271, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_80 :
    m7bbco_00aba_odBoxOk 5
      ⟨2271, 2399, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_81 :
    m7bbco_00aba_odBoxOk 5
      ⟨2399, 2527, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_82 :
    m7bbco_00aba_odBoxOk 5
      ⟨2527, 2655, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_83 :
    m7bbco_00aba_odBoxOk 5
      ⟨2655, 2783, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_84 :
    m7bbco_00aba_odBoxOk 5
      ⟨2783, 2911, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_85 :
    m7bbco_00aba_odBoxOk 5
      ⟨2911, 3039, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_86 :
    m7bbco_00aba_odBoxOk 5
      ⟨3039, 3295, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_87 :
    m7bbco_00aba_odBoxOk 5
      ⟨3295, 3551, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_88 :
    m7bbco_00aba_odBoxOk 5
      ⟨3551, 3807, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_89 :
    m7bbco_00aba_odBoxOk 5
      ⟨3807, 4063, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_90 :
    m7bbco_00aba_odBoxOk 5
      ⟨4063, 4319, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_91 :
    m7bbco_00aba_odBoxOk 5
      ⟨4319, 4575, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_92 :
    m7bbco_00aba_odBoxOk 5
      ⟨4575, 4831, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_93 :
    m7bbco_00aba_odBoxOk 5
      ⟨4831, 5087, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_94 :
    m7bbco_00aba_odBoxOk 5
      ⟨5087, 5343, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_95 :
    m7bbco_00aba_odBoxOk 5
      ⟨5343, 5855, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_96 :
    m7bbco_00aba_odBoxOk 5
      ⟨5855, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00aba_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 5
      48 1
      1071 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 5
      48 1
      6 1 (m7bbco_00aba_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_59 <|
  hr
private theorem m7bbco_00aba_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 5
      48 1
      1071 128 m7bbco_00aba_od5_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00aba_od5_96 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00aba_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00aba_pPos m7bbco_00aba_pNeg m7bbco_00aba_pPosCol m7bbco_00aba_pNegCol
      8228 8240 21660 21675 16000 5
      48 1
      6 1 m7bbco_00aba_od5_boxes = true :=
  m7bbco_00aba_od5_ok_s0 <|
  m7bbco_00aba_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
