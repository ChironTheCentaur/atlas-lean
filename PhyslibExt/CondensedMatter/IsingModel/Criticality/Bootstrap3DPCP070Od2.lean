/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP070Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[1269/1000,51/40]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp070_od2_s0_0 :
    pcp070_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od2_s0_1 :
    pcp070_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od2_s0_2 :
    pcp070_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od2_s0_3 :
    pcp070_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp070_od2_s0_4 :
    pcp070_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od2_s0_5 :
    pcp070_odBoxOk 2
      ⟨105, 106, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od2_s0_6 :
    pcp070_odBoxOk 2
      ⟨212, 213, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od2_s0_7 :
    pcp070_odBoxOk 2
      ⟨426, 427, 128, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp070_od2_s0_8 :
    pcp070_odBoxOk 2
      ⟨427, 428, 128, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp070_od2_s0_9 :
    pcp070_odBoxOk 2
      ⟨3424, 3425, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
def pcp070_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 12, 1, true⟩,
   ⟨51, 52, 16, 45, 12, 4, true⟩, ⟨104, 105, 32, 45, 12, 1, true⟩,
   ⟨105, 106, 32, 45, 14, 1, true⟩, ⟨212, 213, 64, 45, 13, 1, true⟩,
   ⟨426, 427, 128, 45, 14, 1, true⟩, ⟨427, 428, 128, 45, 15, 4, true⟩,
   ⟨3424, 3425, 1024, 51, 17, 4, true⟩]
theorem pcp070_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp070_pPos pcp070_pNeg pcp070_pPosCol pcp070_pNegCol
      2585 2592 6345 6375 5000 2 48 1 3425 1024 48 16 pcp070_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp070_od2_s0 :
    OnRect 2585 2592 6345 6375 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp070_alpha 48 1 2
        48 16 3425 1024) :=
  pcp070_oddSeg 2 48 16 (by decide) 3425 1024 (by decide)
    pcp070_od2_s0_boxes rfl pcp070_od2_s0_ok

theorem pcp070_od2_s1_0 :
    pcp070_odBoxOk 2
      ⟨3793, 3795, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_1 :
    pcp070_odBoxOk 2
      ⟨3795, 3799, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_2 :
    pcp070_odBoxOk 2
      ⟨3799, 3807, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_3 :
    pcp070_odBoxOk 2
      ⟨3807, 3823, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_4 :
    pcp070_odBoxOk 2
      ⟨3823, 3839, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_5 :
    pcp070_odBoxOk 2
      ⟨3839, 3855, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_6 :
    pcp070_odBoxOk 2
      ⟨3855, 3871, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_7 :
    pcp070_odBoxOk 2
      ⟨3871, 3887, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_8 :
    pcp070_odBoxOk 2
      ⟨3887, 3919, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_9 :
    pcp070_odBoxOk 2
      ⟨3919, 3951, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_10 :
    pcp070_odBoxOk 2
      ⟨3951, 3983, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_11 :
    pcp070_odBoxOk 2
      ⟨3983, 4015, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_12 :
    pcp070_odBoxOk 2
      ⟨4015, 4047, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_13 :
    pcp070_odBoxOk 2
      ⟨4047, 4079, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_14 :
    pcp070_odBoxOk 2
      ⟨4079, 4111, 1024, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_15 :
    pcp070_odBoxOk 2
      ⟨4111, 4143, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_16 :
    pcp070_odBoxOk 2
      ⟨4143, 4175, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_17 :
    pcp070_odBoxOk 2
      ⟨4175, 4207, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_18 :
    pcp070_odBoxOk 2
      ⟨4207, 4239, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_19 :
    pcp070_odBoxOk 2
      ⟨4239, 4271, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_20 :
    pcp070_odBoxOk 2
      ⟨4271, 4303, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_21 :
    pcp070_odBoxOk 2
      ⟨4303, 4335, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_22 :
    pcp070_odBoxOk 2
      ⟨4335, 4367, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_23 :
    pcp070_odBoxOk 2
      ⟨4367, 4399, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_24 :
    pcp070_odBoxOk 2
      ⟨4399, 4431, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_25 :
    pcp070_odBoxOk 2
      ⟨4431, 4463, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_26 :
    pcp070_odBoxOk 2
      ⟨4463, 4495, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_27 :
    pcp070_odBoxOk 2
      ⟨4495, 4527, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_28 :
    pcp070_odBoxOk 2
      ⟨4527, 4559, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_29 :
    pcp070_odBoxOk 2
      ⟨4559, 4591, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_30 :
    pcp070_odBoxOk 2
      ⟨4591, 4623, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_31 :
    pcp070_odBoxOk 2
      ⟨4623, 4655, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_32 :
    pcp070_odBoxOk 2
      ⟨4655, 4687, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_33 :
    pcp070_odBoxOk 2
      ⟨4687, 4719, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_34 :
    pcp070_odBoxOk 2
      ⟨4719, 4751, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_35 :
    pcp070_odBoxOk 2
      ⟨4751, 4783, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_36 :
    pcp070_odBoxOk 2
      ⟨4783, 4815, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_37 :
    pcp070_odBoxOk 2
      ⟨4815, 4847, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_38 :
    pcp070_odBoxOk 2
      ⟨4847, 4879, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_39 :
    pcp070_odBoxOk 2
      ⟨4879, 4911, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_40 :
    pcp070_odBoxOk 2
      ⟨4911, 4943, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_41 :
    pcp070_odBoxOk 2
      ⟨4943, 4975, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_42 :
    pcp070_odBoxOk 2
      ⟨4975, 5007, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_43 :
    pcp070_odBoxOk 2
      ⟨5007, 5071, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_44 :
    pcp070_odBoxOk 2
      ⟨5071, 5135, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_45 :
    pcp070_odBoxOk 2
      ⟨5135, 5199, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_46 :
    pcp070_odBoxOk 2
      ⟨5199, 5263, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_47 :
    pcp070_odBoxOk 2
      ⟨5263, 5327, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_48 :
    pcp070_odBoxOk 2
      ⟨5327, 5391, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_49 :
    pcp070_odBoxOk 2
      ⟨5391, 5455, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_50 :
    pcp070_odBoxOk 2
      ⟨5455, 5519, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_51 :
    pcp070_odBoxOk 2
      ⟨5519, 5583, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_52 :
    pcp070_odBoxOk 2
      ⟨5583, 5711, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_53 :
    pcp070_odBoxOk 2
      ⟨5711, 5839, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_54 :
    pcp070_odBoxOk 2
      ⟨5839, 5967, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_55 :
    pcp070_odBoxOk 2
      ⟨5967, 6095, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_56 :
    pcp070_odBoxOk 2
      ⟨6095, 6223, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_57 :
    pcp070_odBoxOk 2
      ⟨6223, 6351, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_58 :
    pcp070_odBoxOk 2
      ⟨6351, 6479, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_59 :
    pcp070_odBoxOk 2
      ⟨6479, 6607, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_60 :
    pcp070_odBoxOk 2
      ⟨6607, 6735, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_61 :
    pcp070_odBoxOk 2
      ⟨6735, 6863, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_62 :
    pcp070_odBoxOk 2
      ⟨6863, 7119, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_63 :
    pcp070_odBoxOk 2
      ⟨7119, 7375, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_64 :
    pcp070_odBoxOk 2
      ⟨7375, 7631, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_65 :
    pcp070_odBoxOk 2
      ⟨7631, 7887, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_66 :
    pcp070_odBoxOk 2
      ⟨7887, 8143, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_67 :
    pcp070_odBoxOk 2
      ⟨8143, 8399, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_68 :
    pcp070_odBoxOk 2
      ⟨8399, 8655, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_69 :
    pcp070_odBoxOk 2
      ⟨8655, 8911, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_70 :
    pcp070_odBoxOk 2
      ⟨8911, 9167, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_71 :
    pcp070_odBoxOk 2
      ⟨9167, 9423, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_72 :
    pcp070_odBoxOk 2
      ⟨9423, 9679, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_73 :
    pcp070_odBoxOk 2
      ⟨9679, 9935, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_74 :
    pcp070_odBoxOk 2
      ⟨9935, 10447, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_75 :
    pcp070_odBoxOk 2
      ⟨10447, 10959, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_76 :
    pcp070_odBoxOk 2
      ⟨10959, 11471, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_77 :
    pcp070_odBoxOk 2
      ⟨11471, 11983, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_78 :
    pcp070_odBoxOk 2
      ⟨11983, 12495, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_79 :
    pcp070_odBoxOk 2
      ⟨12495, 13007, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_80 :
    pcp070_odBoxOk 2
      ⟨13007, 13519, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_81 :
    pcp070_odBoxOk 2
      ⟨13519, 14031, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_82 :
    pcp070_odBoxOk 2
      ⟨14031, 14543, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_83 :
    pcp070_odBoxOk 2
      ⟨14543, 15055, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_84 :
    pcp070_odBoxOk 2
      ⟨15055, 15567, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_85 :
    pcp070_odBoxOk 2
      ⟨15567, 16591, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_86 :
    pcp070_odBoxOk 2
      ⟨16591, 17615, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_87 :
    pcp070_odBoxOk 2
      ⟨17615, 18639, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_88 :
    pcp070_odBoxOk 2
      ⟨18639, 19663, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_89 :
    pcp070_odBoxOk 2
      ⟨19663, 20687, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_90 :
    pcp070_odBoxOk 2
      ⟨20687, 21711, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_91 :
    pcp070_odBoxOk 2
      ⟨21711, 22735, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_92 :
    pcp070_odBoxOk 2
      ⟨22735, 23759, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_93 :
    pcp070_odBoxOk 2
      ⟨23759, 25807, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_94 :
    pcp070_odBoxOk 2
      ⟨25807, 27855, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_95 :
    pcp070_odBoxOk 2
      ⟨27855, 29903, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_96 :
    pcp070_odBoxOk 2
      ⟨29903, 31951, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_97 :
    pcp070_odBoxOk 2
      ⟨31951, 33999, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_98 :
    pcp070_odBoxOk 2
      ⟨33999, 36047, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_99 :
    pcp070_odBoxOk 2
      ⟨36047, 38095, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_100 :
    pcp070_odBoxOk 2
      ⟨38095, 40143, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_101 :
    pcp070_odBoxOk 2
      ⟨40143, 44239, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_102 :
    pcp070_odBoxOk 2
      ⟨44239, 48335, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp070_od2_s1_103 :
    pcp070_odBoxOk 2
      ⟨48335, 49152, 1024, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp070_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨3793, 3795, 1024, 51, 15, 1, false⟩, ⟨3795, 3799, 1024, 51, 15, 1, false⟩,
   ⟨3799, 3807, 1024, 45, 14, 1, false⟩, ⟨3807, 3823, 1024, 45, 15, 1, false⟩,
   ⟨3823, 3839, 1024, 45, 13, 1, false⟩, ⟨3839, 3855, 1024, 45, 13, 1, false⟩,
   ⟨3855, 3871, 1024, 45, 13, 1, false⟩, ⟨3871, 3887, 1024, 45, 12, 1, false⟩,
   ⟨3887, 3919, 1024, 45, 15, 1, false⟩, ⟨3919, 3951, 1024, 45, 13, 1, false⟩,
   ⟨3951, 3983, 1024, 45, 13, 1, false⟩, ⟨3983, 4015, 1024, 45, 12, 1, false⟩,
   ⟨4015, 4047, 1024, 45, 12, 1, false⟩, ⟨4047, 4079, 1024, 45, 12, 1, false⟩,
   ⟨4079, 4111, 1024, 45, 12, 1, false⟩, ⟨4111, 4143, 1024, 44, 12, 1, false⟩,
   ⟨4143, 4175, 1024, 44, 12, 1, false⟩, ⟨4175, 4207, 1024, 44, 12, 1, false⟩,
   ⟨4207, 4239, 1024, 44, 12, 1, false⟩, ⟨4239, 4271, 1024, 44, 12, 1, false⟩,
   ⟨4271, 4303, 1024, 44, 12, 1, false⟩, ⟨4303, 4335, 1024, 44, 12, 1, false⟩,
   ⟨4335, 4367, 1024, 44, 12, 1, false⟩, ⟨4367, 4399, 1024, 44, 12, 1, false⟩,
   ⟨4399, 4431, 1024, 44, 13, 1, false⟩, ⟨4431, 4463, 1024, 44, 13, 1, false⟩,
   ⟨4463, 4495, 1024, 44, 13, 1, false⟩, ⟨4495, 4527, 1024, 44, 13, 1, false⟩,
   ⟨4527, 4559, 1024, 44, 13, 1, false⟩, ⟨4559, 4591, 1024, 44, 14, 1, false⟩,
   ⟨4591, 4623, 1024, 44, 14, 1, false⟩, ⟨4623, 4655, 1024, 44, 14, 1, false⟩,
   ⟨4655, 4687, 1024, 44, 14, 1, false⟩, ⟨4687, 4719, 1024, 44, 13, 1, false⟩,
   ⟨4719, 4751, 1024, 44, 13, 1, false⟩, ⟨4751, 4783, 1024, 44, 13, 1, false⟩,
   ⟨4783, 4815, 1024, 44, 12, 1, false⟩, ⟨4815, 4847, 1024, 44, 12, 1, false⟩,
   ⟨4847, 4879, 1024, 44, 11, 1, false⟩, ⟨4879, 4911, 1024, 44, 11, 1, false⟩,
   ⟨4911, 4943, 1024, 44, 11, 1, false⟩, ⟨4943, 4975, 1024, 44, 11, 1, false⟩,
   ⟨4975, 5007, 1024, 44, 11, 1, false⟩, ⟨5007, 5071, 1024, 44, 12, 1, false⟩,
   ⟨5071, 5135, 1024, 44, 11, 1, false⟩, ⟨5135, 5199, 1024, 43, 10, 1, false⟩,
   ⟨5199, 5263, 1024, 43, 10, 1, false⟩, ⟨5263, 5327, 1024, 43, 9, 1, false⟩,
   ⟨5327, 5391, 1024, 43, 9, 1, false⟩, ⟨5391, 5455, 1024, 43, 9, 1, false⟩,
   ⟨5455, 5519, 1024, 43, 9, 1, false⟩, ⟨5519, 5583, 1024, 43, 9, 1, false⟩,
   ⟨5583, 5711, 1024, 43, 10, 1, false⟩, ⟨5711, 5839, 1024, 43, 9, 1, false⟩,
   ⟨5839, 5967, 1024, 43, 9, 1, false⟩, ⟨5967, 6095, 1024, 43, 8, 1, false⟩,
   ⟨6095, 6223, 1024, 43, 8, 1, false⟩, ⟨6223, 6351, 1024, 42, 8, 1, false⟩,
   ⟨6351, 6479, 1024, 42, 7, 1, false⟩, ⟨6479, 6607, 1024, 42, 7, 1, false⟩]
def pcp070_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨6607, 6735, 1024, 42, 7, 1, false⟩, ⟨6735, 6863, 1024, 42, 7, 1, false⟩,
   ⟨6863, 7119, 1024, 42, 9, 1, false⟩, ⟨7119, 7375, 1024, 42, 8, 1, false⟩,
   ⟨7375, 7631, 1024, 41, 7, 1, false⟩, ⟨7631, 7887, 1024, 41, 7, 1, false⟩,
   ⟨7887, 8143, 1024, 41, 7, 1, false⟩, ⟨8143, 8399, 1024, 41, 7, 1, false⟩,
   ⟨8399, 8655, 1024, 40, 6, 1, false⟩, ⟨8655, 8911, 1024, 40, 6, 1, false⟩,
   ⟨8911, 9167, 1024, 40, 6, 1, false⟩, ⟨9167, 9423, 1024, 40, 6, 1, false⟩,
   ⟨9423, 9679, 1024, 39, 5, 1, false⟩, ⟨9679, 9935, 1024, 39, 5, 1, false⟩,
   ⟨9935, 10447, 1024, 39, 8, 1, false⟩, ⟨10447, 10959, 1024, 38, 7, 1, false⟩,
   ⟨10959, 11471, 1024, 38, 7, 1, false⟩, ⟨11471, 11983, 1024, 37, 6, 1, false⟩,
   ⟨11983, 12495, 1024, 37, 6, 1, false⟩, ⟨12495, 13007, 1024, 36, 5, 1, false⟩,
   ⟨13007, 13519, 1024, 36, 5, 1, false⟩, ⟨13519, 14031, 1024, 35, 5, 1, false⟩,
   ⟨14031, 14543, 1024, 35, 5, 1, false⟩, ⟨14543, 15055, 1024, 34, 5, 1, false⟩,
   ⟨15055, 15567, 1024, 34, 5, 1, false⟩, ⟨15567, 16591, 1024, 33, 7, 1, false⟩,
   ⟨16591, 17615, 1024, 32, 6, 1, false⟩, ⟨17615, 18639, 1024, 31, 5, 1, false⟩,
   ⟨18639, 19663, 1024, 30, 6, 0, false⟩, ⟨19663, 20687, 1024, 29, 5, 0, false⟩,
   ⟨20687, 21711, 1024, 28, 5, 0, false⟩, ⟨21711, 22735, 1024, 27, 5, 0, false⟩,
   ⟨22735, 23759, 1024, 26, 4, 0, false⟩, ⟨23759, 25807, 1024, 25, 7, 1, false⟩,
   ⟨25807, 27855, 1024, 23, 6, 0, false⟩, ⟨27855, 29903, 1024, 21, 5, 0, false⟩,
   ⟨29903, 31951, 1024, 19, 5, 0, false⟩, ⟨31951, 33999, 1024, 17, 5, 0, false⟩,
   ⟨33999, 36047, 1024, 15, 4, 0, false⟩, ⟨36047, 38095, 1024, 13, 4, 0, false⟩,
   ⟨38095, 40143, 1024, 11, 4, 0, false⟩, ⟨40143, 44239, 1024, 9, 6, 0, false⟩,
   ⟨44239, 48335, 1024, 5, 5, 0, false⟩, ⟨48335, 49152, 1024, 1, 1, 0, false⟩]
def pcp070_od2_s1_boxes : List OddFastBox :=
  pcp070_od2_s1_boxes_c0 ++ pcp070_od2_s1_boxes_c1
private theorem pcp070_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp070_pPos pcp070_pNeg pcp070_pPosCol pcp070_pNegCol
      2585 2592 6345 6375 5000 2 48 1 49152 1024
      6607 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp070_pPos pcp070_pNeg pcp070_pPosCol pcp070_pNegCol
      2585 2592 6345 6375 5000 2 48 1 49152 1024
      3793 1024 (pcp070_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_59 <|
  hr
private theorem pcp070_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp070_pPos pcp070_pNeg pcp070_pPosCol pcp070_pNegCol
      2585 2592 6345 6375 5000 2 48 1 49152 1024
      6607 1024 pcp070_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp070_od2_s1_103 <|
  checkOddSegFast_nil (by decide)
theorem pcp070_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp070_pPos pcp070_pNeg pcp070_pPosCol pcp070_pNegCol
      2585 2592 6345 6375 5000 2 48 1 49152 1024
      3793 1024 pcp070_od2_s1_boxes = true :=
  pcp070_od2_s1_ok_s0 <|
  pcp070_od2_s1_ok_last

theorem pcp070_od2_s1 :
    OnRect 2585 2592 6345 6375 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp070_alpha 48 1 2
        3793 1024 49152 1024) :=
  pcp070_oddSeg 2 3793 1024 (by decide) 49152 1024 (by decide)
    pcp070_od2_s1_boxes rfl pcp070_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
