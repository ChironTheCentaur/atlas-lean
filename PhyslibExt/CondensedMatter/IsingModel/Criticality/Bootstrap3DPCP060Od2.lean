/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP060Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[137/100,2199/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp060_od2_s0_0 :
    pcp060_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp060_od2_s0_1 :
    pcp060_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od2_s0_2 :
    pcp060_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od2_s0_3 :
    pcp060_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od2_s0_4 :
    pcp060_odBoxOk 2
      ⟨53, 54, 16, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp060_od2_s0_5 :
    pcp060_odBoxOk 2
      ⟨108, 109, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od2_s0_6 :
    pcp060_odBoxOk 2
      ⟨109, 110, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od2_s0_7 :
    pcp060_odBoxOk 2
      ⟨220, 221, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od2_s0_8 :
    pcp060_odBoxOk 2
      ⟨442, 443, 128, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od2_s0_9 :
    pcp060_odBoxOk 2
      ⟨443, 444, 128, 45, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp060_od2_s0_10 :
    pcp060_odBoxOk 2
      ⟨3552, 3553, 1024, 51, 17, 4, true⟩ = true := by
  decide +kernel
def pcp060_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 13, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 12, 1, true⟩, ⟨53, 54, 16, 45, 15, 4, true⟩, ⟨108, 109, 32, 45, 13, 1, true⟩,
   ⟨109, 110, 32, 45, 14, 1, true⟩, ⟨220, 221, 64, 45, 14, 1, true⟩,
   ⟨442, 443, 128, 45, 14, 1, true⟩, ⟨443, 444, 128, 45, 16, 4, true⟩,
   ⟨3552, 3553, 1024, 51, 17, 4, true⟩]
theorem pcp060_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 2 48 1 3553 1024 24 8 pcp060_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp060_od2_s0 :
    OnRect 20680 20736 54800 54975 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp060_alpha 48 1 2
        24 8 3553 1024) :=
  pcp060_oddSeg 2 24 8 (by decide) 3553 1024 (by decide)
    pcp060_od2_s0_boxes rfl pcp060_od2_s0_ok

theorem pcp060_od2_s1_0 :
    pcp060_odBoxOk 2
      ⟨4977, 4979, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_1 :
    pcp060_odBoxOk 2
      ⟨4979, 4983, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_2 :
    pcp060_odBoxOk 2
      ⟨4983, 4991, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_3 :
    pcp060_odBoxOk 2
      ⟨4991, 5007, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_4 :
    pcp060_odBoxOk 2
      ⟨5007, 5023, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_5 :
    pcp060_odBoxOk 2
      ⟨5023, 5039, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_6 :
    pcp060_odBoxOk 2
      ⟨5039, 5055, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_7 :
    pcp060_odBoxOk 2
      ⟨5055, 5071, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_8 :
    pcp060_odBoxOk 2
      ⟨5071, 5103, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_9 :
    pcp060_odBoxOk 2
      ⟨5103, 5135, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_10 :
    pcp060_odBoxOk 2
      ⟨5135, 5167, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_11 :
    pcp060_odBoxOk 2
      ⟨5167, 5199, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_12 :
    pcp060_odBoxOk 2
      ⟨5199, 5231, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_13 :
    pcp060_odBoxOk 2
      ⟨5231, 5263, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_14 :
    pcp060_odBoxOk 2
      ⟨5263, 5295, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_15 :
    pcp060_odBoxOk 2
      ⟨5295, 5327, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_16 :
    pcp060_odBoxOk 2
      ⟨5327, 5359, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_17 :
    pcp060_odBoxOk 2
      ⟨5359, 5391, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_18 :
    pcp060_odBoxOk 2
      ⟨5391, 5423, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_19 :
    pcp060_odBoxOk 2
      ⟨5423, 5455, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_20 :
    pcp060_odBoxOk 2
      ⟨5455, 5487, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_21 :
    pcp060_odBoxOk 2
      ⟨5487, 5519, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_22 :
    pcp060_odBoxOk 2
      ⟨5519, 5551, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_23 :
    pcp060_odBoxOk 2
      ⟨5551, 5583, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_24 :
    pcp060_odBoxOk 2
      ⟨5583, 5615, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_25 :
    pcp060_odBoxOk 2
      ⟨5615, 5679, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_26 :
    pcp060_odBoxOk 2
      ⟨5679, 5743, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_27 :
    pcp060_odBoxOk 2
      ⟨5743, 5807, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_28 :
    pcp060_odBoxOk 2
      ⟨5807, 5871, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_29 :
    pcp060_odBoxOk 2
      ⟨5871, 5935, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_30 :
    pcp060_odBoxOk 2
      ⟨5935, 5999, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_31 :
    pcp060_odBoxOk 2
      ⟨5999, 6063, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_32 :
    pcp060_odBoxOk 2
      ⟨6063, 6127, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_33 :
    pcp060_odBoxOk 2
      ⟨6127, 6191, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_34 :
    pcp060_odBoxOk 2
      ⟨6191, 6255, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_35 :
    pcp060_odBoxOk 2
      ⟨6255, 6319, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_36 :
    pcp060_odBoxOk 2
      ⟨6319, 6383, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_37 :
    pcp060_odBoxOk 2
      ⟨6383, 6447, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_38 :
    pcp060_odBoxOk 2
      ⟨6447, 6511, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_39 :
    pcp060_odBoxOk 2
      ⟨6511, 6575, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_40 :
    pcp060_odBoxOk 2
      ⟨6575, 6639, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_41 :
    pcp060_odBoxOk 2
      ⟨6639, 6703, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_42 :
    pcp060_odBoxOk 2
      ⟨6703, 6767, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_43 :
    pcp060_odBoxOk 2
      ⟨6767, 6831, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_44 :
    pcp060_odBoxOk 2
      ⟨6831, 6895, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_45 :
    pcp060_odBoxOk 2
      ⟨6895, 6959, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_46 :
    pcp060_odBoxOk 2
      ⟨6959, 7023, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_47 :
    pcp060_odBoxOk 2
      ⟨7023, 7087, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_48 :
    pcp060_odBoxOk 2
      ⟨7087, 7151, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_49 :
    pcp060_odBoxOk 2
      ⟨7151, 7215, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_50 :
    pcp060_odBoxOk 2
      ⟨7215, 7279, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_51 :
    pcp060_odBoxOk 2
      ⟨7279, 7343, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_52 :
    pcp060_odBoxOk 2
      ⟨7343, 7407, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_53 :
    pcp060_odBoxOk 2
      ⟨7407, 7471, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_54 :
    pcp060_odBoxOk 2
      ⟨7471, 7535, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_55 :
    pcp060_odBoxOk 2
      ⟨7535, 7599, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_56 :
    pcp060_odBoxOk 2
      ⟨7599, 7663, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_57 :
    pcp060_odBoxOk 2
      ⟨7663, 7727, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_58 :
    pcp060_odBoxOk 2
      ⟨7727, 7791, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_59 :
    pcp060_odBoxOk 2
      ⟨7791, 7855, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_60 :
    pcp060_odBoxOk 2
      ⟨7855, 7919, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_61 :
    pcp060_odBoxOk 2
      ⟨7919, 7983, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_62 :
    pcp060_odBoxOk 2
      ⟨7983, 8047, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_63 :
    pcp060_odBoxOk 2
      ⟨8047, 8111, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_64 :
    pcp060_odBoxOk 2
      ⟨8111, 8175, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_65 :
    pcp060_odBoxOk 2
      ⟨8175, 8239, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_66 :
    pcp060_odBoxOk 2
      ⟨8239, 8303, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_67 :
    pcp060_odBoxOk 2
      ⟨8303, 8367, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_68 :
    pcp060_odBoxOk 2
      ⟨8367, 8431, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_69 :
    pcp060_odBoxOk 2
      ⟨8431, 8495, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_70 :
    pcp060_odBoxOk 2
      ⟨8495, 8559, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_71 :
    pcp060_odBoxOk 2
      ⟨8559, 8623, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_72 :
    pcp060_odBoxOk 2
      ⟨8623, 8687, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_73 :
    pcp060_odBoxOk 2
      ⟨8687, 8751, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_74 :
    pcp060_odBoxOk 2
      ⟨8751, 8815, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_75 :
    pcp060_odBoxOk 2
      ⟨8815, 8879, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_76 :
    pcp060_odBoxOk 2
      ⟨8879, 8943, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_77 :
    pcp060_odBoxOk 2
      ⟨8943, 9007, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_78 :
    pcp060_odBoxOk 2
      ⟨9007, 9071, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_79 :
    pcp060_odBoxOk 2
      ⟨9071, 9135, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_80 :
    pcp060_odBoxOk 2
      ⟨9135, 9199, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_81 :
    pcp060_odBoxOk 2
      ⟨9199, 9263, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_82 :
    pcp060_odBoxOk 2
      ⟨9263, 9391, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_83 :
    pcp060_odBoxOk 2
      ⟨9391, 9519, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_84 :
    pcp060_odBoxOk 2
      ⟨9519, 9647, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_85 :
    pcp060_odBoxOk 2
      ⟨9647, 9775, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_86 :
    pcp060_odBoxOk 2
      ⟨9775, 9903, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_87 :
    pcp060_odBoxOk 2
      ⟨9903, 10031, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_88 :
    pcp060_odBoxOk 2
      ⟨10031, 10159, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_89 :
    pcp060_odBoxOk 2
      ⟨10159, 10287, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_90 :
    pcp060_odBoxOk 2
      ⟨10287, 10415, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_91 :
    pcp060_odBoxOk 2
      ⟨10415, 10543, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_92 :
    pcp060_odBoxOk 2
      ⟨10543, 10671, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_93 :
    pcp060_odBoxOk 2
      ⟨10671, 10799, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_94 :
    pcp060_odBoxOk 2
      ⟨10799, 10927, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_95 :
    pcp060_odBoxOk 2
      ⟨10927, 11055, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_96 :
    pcp060_odBoxOk 2
      ⟨11055, 11183, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_97 :
    pcp060_odBoxOk 2
      ⟨11183, 11311, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_98 :
    pcp060_odBoxOk 2
      ⟨11311, 11439, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_99 :
    pcp060_odBoxOk 2
      ⟨11439, 11567, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_100 :
    pcp060_odBoxOk 2
      ⟨11567, 11695, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_101 :
    pcp060_odBoxOk 2
      ⟨11695, 11823, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_102 :
    pcp060_odBoxOk 2
      ⟨11823, 11951, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_103 :
    pcp060_odBoxOk 2
      ⟨11951, 12207, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_104 :
    pcp060_odBoxOk 2
      ⟨12207, 12463, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_105 :
    pcp060_odBoxOk 2
      ⟨12463, 12719, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_106 :
    pcp060_odBoxOk 2
      ⟨12719, 12975, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_107 :
    pcp060_odBoxOk 2
      ⟨12975, 13231, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_108 :
    pcp060_odBoxOk 2
      ⟨13231, 13487, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_109 :
    pcp060_odBoxOk 2
      ⟨13487, 13743, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_110 :
    pcp060_odBoxOk 2
      ⟨13743, 13999, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_111 :
    pcp060_odBoxOk 2
      ⟨13999, 14255, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_112 :
    pcp060_odBoxOk 2
      ⟨14255, 14511, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_113 :
    pcp060_odBoxOk 2
      ⟨14511, 14767, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_114 :
    pcp060_odBoxOk 2
      ⟨14767, 15023, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_115 :
    pcp060_odBoxOk 2
      ⟨15023, 15279, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_116 :
    pcp060_odBoxOk 2
      ⟨15279, 15535, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_117 :
    pcp060_odBoxOk 2
      ⟨15535, 15791, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_118 :
    pcp060_odBoxOk 2
      ⟨15791, 16047, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_119 :
    pcp060_odBoxOk 2
      ⟨16047, 16303, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_120 :
    pcp060_odBoxOk 2
      ⟨16303, 16815, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_121 :
    pcp060_odBoxOk 2
      ⟨16815, 17327, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_122 :
    pcp060_odBoxOk 2
      ⟨17327, 17839, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_123 :
    pcp060_odBoxOk 2
      ⟨17839, 18351, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_124 :
    pcp060_odBoxOk 2
      ⟨18351, 18863, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_125 :
    pcp060_odBoxOk 2
      ⟨18863, 19375, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_126 :
    pcp060_odBoxOk 2
      ⟨19375, 19887, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_127 :
    pcp060_odBoxOk 2
      ⟨19887, 20399, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_128 :
    pcp060_odBoxOk 2
      ⟨20399, 20911, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_129 :
    pcp060_odBoxOk 2
      ⟨20911, 21423, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_130 :
    pcp060_odBoxOk 2
      ⟨21423, 21935, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_131 :
    pcp060_odBoxOk 2
      ⟨21935, 22447, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_132 :
    pcp060_odBoxOk 2
      ⟨22447, 22959, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_133 :
    pcp060_odBoxOk 2
      ⟨22959, 23471, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_134 :
    pcp060_odBoxOk 2
      ⟨23471, 23983, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_135 :
    pcp060_odBoxOk 2
      ⟨23983, 25007, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_136 :
    pcp060_odBoxOk 2
      ⟨25007, 26031, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_137 :
    pcp060_odBoxOk 2
      ⟨26031, 27055, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_138 :
    pcp060_odBoxOk 2
      ⟨27055, 28079, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_139 :
    pcp060_odBoxOk 2
      ⟨28079, 29103, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_140 :
    pcp060_odBoxOk 2
      ⟨29103, 30127, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_141 :
    pcp060_odBoxOk 2
      ⟨30127, 31151, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_142 :
    pcp060_odBoxOk 2
      ⟨31151, 32175, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_143 :
    pcp060_odBoxOk 2
      ⟨32175, 33199, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_144 :
    pcp060_odBoxOk 2
      ⟨33199, 34223, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_145 :
    pcp060_odBoxOk 2
      ⟨34223, 35247, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_146 :
    pcp060_odBoxOk 2
      ⟨35247, 36271, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_147 :
    pcp060_odBoxOk 2
      ⟨36271, 37295, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_148 :
    pcp060_odBoxOk 2
      ⟨37295, 38319, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_149 :
    pcp060_odBoxOk 2
      ⟨38319, 39343, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_150 :
    pcp060_odBoxOk 2
      ⟨39343, 41391, 1024, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_151 :
    pcp060_odBoxOk 2
      ⟨41391, 43439, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_152 :
    pcp060_odBoxOk 2
      ⟨43439, 45487, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_153 :
    pcp060_odBoxOk 2
      ⟨90974, 94639, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od2_s1_154 :
    pcp060_odBoxOk 2
      ⟨94639, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp060_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨4977, 4979, 1024, 50, 14, 1, false⟩, ⟨4979, 4983, 1024, 50, 14, 1, false⟩,
   ⟨4983, 4991, 1024, 44, 13, 1, false⟩, ⟨4991, 5007, 1024, 44, 14, 1, false⟩,
   ⟨5007, 5023, 1024, 44, 13, 1, false⟩, ⟨5023, 5039, 1024, 44, 13, 1, false⟩,
   ⟨5039, 5055, 1024, 44, 12, 1, false⟩, ⟨5055, 5071, 1024, 44, 12, 1, false⟩,
   ⟨5071, 5103, 1024, 44, 16, 1, false⟩, ⟨5103, 5135, 1024, 44, 13, 1, false⟩,
   ⟨5135, 5167, 1024, 43, 12, 1, false⟩, ⟨5167, 5199, 1024, 43, 12, 1, false⟩,
   ⟨5199, 5231, 1024, 43, 11, 1, false⟩, ⟨5231, 5263, 1024, 43, 11, 1, false⟩,
   ⟨5263, 5295, 1024, 43, 11, 1, false⟩, ⟨5295, 5327, 1024, 43, 11, 1, false⟩,
   ⟨5327, 5359, 1024, 43, 11, 1, false⟩, ⟨5359, 5391, 1024, 43, 11, 1, false⟩,
   ⟨5391, 5423, 1024, 43, 11, 1, false⟩, ⟨5423, 5455, 1024, 43, 10, 1, false⟩,
   ⟨5455, 5487, 1024, 43, 10, 1, false⟩, ⟨5487, 5519, 1024, 43, 10, 1, false⟩,
   ⟨5519, 5551, 1024, 43, 10, 1, false⟩, ⟨5551, 5583, 1024, 43, 10, 1, false⟩,
   ⟨5583, 5615, 1024, 43, 9, 1, false⟩, ⟨5615, 5679, 1024, 43, 13, 1, false⟩,
   ⟨5679, 5743, 1024, 43, 11, 1, false⟩, ⟨5743, 5807, 1024, 43, 11, 1, false⟩,
   ⟨5807, 5871, 1024, 43, 11, 1, false⟩, ⟨5871, 5935, 1024, 43, 11, 1, false⟩,
   ⟨5935, 5999, 1024, 43, 10, 1, false⟩, ⟨5999, 6063, 1024, 43, 10, 1, false⟩,
   ⟨6063, 6127, 1024, 43, 10, 1, false⟩, ⟨6127, 6191, 1024, 43, 9, 1, false⟩,
   ⟨6191, 6255, 1024, 42, 9, 1, false⟩, ⟨6255, 6319, 1024, 42, 9, 1, false⟩,
   ⟨6319, 6383, 1024, 42, 9, 1, false⟩, ⟨6383, 6447, 1024, 42, 9, 1, false⟩,
   ⟨6447, 6511, 1024, 42, 9, 1, false⟩, ⟨6511, 6575, 1024, 42, 9, 1, false⟩,
   ⟨6575, 6639, 1024, 42, 9, 1, false⟩, ⟨6639, 6703, 1024, 42, 9, 1, false⟩,
   ⟨6703, 6767, 1024, 42, 9, 1, false⟩, ⟨6767, 6831, 1024, 42, 9, 1, false⟩,
   ⟨6831, 6895, 1024, 42, 9, 1, false⟩, ⟨6895, 6959, 1024, 42, 9, 1, false⟩,
   ⟨6959, 7023, 1024, 42, 9, 1, false⟩, ⟨7023, 7087, 1024, 42, 9, 1, false⟩,
   ⟨7087, 7151, 1024, 42, 9, 1, false⟩, ⟨7151, 7215, 1024, 42, 9, 1, false⟩,
   ⟨7215, 7279, 1024, 41, 9, 1, false⟩, ⟨7279, 7343, 1024, 41, 9, 1, false⟩,
   ⟨7343, 7407, 1024, 41, 9, 1, false⟩, ⟨7407, 7471, 1024, 41, 9, 1, false⟩,
   ⟨7471, 7535, 1024, 41, 8, 1, false⟩, ⟨7535, 7599, 1024, 41, 8, 1, false⟩,
   ⟨7599, 7663, 1024, 41, 8, 1, false⟩, ⟨7663, 7727, 1024, 41, 8, 1, false⟩,
   ⟨7727, 7791, 1024, 41, 8, 1, false⟩, ⟨7791, 7855, 1024, 41, 8, 1, false⟩]
def pcp060_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨7855, 7919, 1024, 41, 8, 1, false⟩, ⟨7919, 7983, 1024, 41, 8, 1, false⟩,
   ⟨7983, 8047, 1024, 41, 8, 1, false⟩, ⟨8047, 8111, 1024, 41, 8, 1, false⟩,
   ⟨8111, 8175, 1024, 41, 7, 1, false⟩, ⟨8175, 8239, 1024, 41, 7, 1, false⟩,
   ⟨8239, 8303, 1024, 40, 7, 1, false⟩, ⟨8303, 8367, 1024, 40, 7, 1, false⟩,
   ⟨8367, 8431, 1024, 40, 7, 1, false⟩, ⟨8431, 8495, 1024, 40, 7, 1, false⟩,
   ⟨8495, 8559, 1024, 40, 7, 1, false⟩, ⟨8559, 8623, 1024, 40, 7, 1, false⟩,
   ⟨8623, 8687, 1024, 40, 7, 1, false⟩, ⟨8687, 8751, 1024, 40, 7, 1, false⟩,
   ⟨8751, 8815, 1024, 40, 7, 1, false⟩, ⟨8815, 8879, 1024, 40, 7, 1, false⟩,
   ⟨8879, 8943, 1024, 40, 7, 1, false⟩, ⟨8943, 9007, 1024, 40, 7, 1, false⟩,
   ⟨9007, 9071, 1024, 40, 7, 1, false⟩, ⟨9071, 9135, 1024, 40, 7, 1, false⟩,
   ⟨9135, 9199, 1024, 40, 7, 1, false⟩, ⟨9199, 9263, 1024, 40, 7, 1, false⟩,
   ⟨9263, 9391, 1024, 39, 11, 1, false⟩, ⟨9391, 9519, 1024, 39, 9, 1, false⟩,
   ⟨9519, 9647, 1024, 39, 9, 1, false⟩, ⟨9647, 9775, 1024, 39, 8, 1, false⟩,
   ⟨9775, 9903, 1024, 39, 7, 1, false⟩, ⟨9903, 10031, 1024, 39, 7, 1, false⟩,
   ⟨10031, 10159, 1024, 39, 7, 1, false⟩, ⟨10159, 10287, 1024, 39, 7, 1, false⟩,
   ⟨10287, 10415, 1024, 38, 7, 1, false⟩, ⟨10415, 10543, 1024, 38, 7, 1, false⟩,
   ⟨10543, 10671, 1024, 38, 7, 1, false⟩, ⟨10671, 10799, 1024, 38, 7, 1, false⟩,
   ⟨10799, 10927, 1024, 38, 7, 1, false⟩, ⟨10927, 11055, 1024, 38, 6, 1, false⟩,
   ⟨11055, 11183, 1024, 38, 6, 1, false⟩, ⟨11183, 11311, 1024, 38, 6, 1, false⟩,
   ⟨11311, 11439, 1024, 37, 5, 1, false⟩, ⟨11439, 11567, 1024, 37, 5, 1, false⟩,
   ⟨11567, 11695, 1024, 37, 5, 1, false⟩, ⟨11695, 11823, 1024, 37, 5, 1, false⟩,
   ⟨11823, 11951, 1024, 37, 5, 1, false⟩, ⟨11951, 12207, 1024, 37, 9, 1, false⟩,
   ⟨12207, 12463, 1024, 37, 7, 1, false⟩, ⟨12463, 12719, 1024, 36, 7, 1, false⟩,
   ⟨12719, 12975, 1024, 36, 6, 1, false⟩, ⟨12975, 13231, 1024, 36, 6, 1, false⟩,
   ⟨13231, 13487, 1024, 36, 5, 1, false⟩, ⟨13487, 13743, 1024, 35, 5, 1, false⟩,
   ⟨13743, 13999, 1024, 35, 5, 1, false⟩, ⟨13999, 14255, 1024, 35, 5, 1, false⟩,
   ⟨14255, 14511, 1024, 35, 5, 1, false⟩, ⟨14511, 14767, 1024, 34, 5, 1, false⟩,
   ⟨14767, 15023, 1024, 34, 5, 1, false⟩, ⟨15023, 15279, 1024, 34, 5, 1, false⟩,
   ⟨15279, 15535, 1024, 34, 5, 1, false⟩, ⟨15535, 15791, 1024, 33, 5, 1, false⟩,
   ⟨15791, 16047, 1024, 33, 5, 1, false⟩, ⟨16047, 16303, 1024, 33, 5, 1, false⟩]
def pcp060_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨16303, 16815, 1024, 33, 7, 1, false⟩, ⟨16815, 17327, 1024, 32, 6, 1, false⟩,
   ⟨17327, 17839, 1024, 32, 5, 1, false⟩, ⟨17839, 18351, 1024, 31, 5, 1, false⟩,
   ⟨18351, 18863, 1024, 31, 5, 1, false⟩, ⟨18863, 19375, 1024, 30, 5, 1, false⟩,
   ⟨19375, 19887, 1024, 30, 5, 1, false⟩, ⟨19887, 20399, 1024, 29, 5, 1, false⟩,
   ⟨20399, 20911, 1024, 29, 5, 0, false⟩, ⟨20911, 21423, 1024, 28, 5, 0, false⟩,
   ⟨21423, 21935, 1024, 28, 5, 0, false⟩, ⟨21935, 22447, 1024, 27, 5, 0, false⟩,
   ⟨22447, 22959, 1024, 27, 5, 0, false⟩, ⟨22959, 23471, 1024, 26, 5, 0, false⟩,
   ⟨23471, 23983, 1024, 26, 4, 0, false⟩, ⟨23983, 25007, 1024, 25, 7, 1, false⟩,
   ⟨25007, 26031, 1024, 24, 5, 1, false⟩, ⟨26031, 27055, 1024, 23, 6, 0, false⟩,
   ⟨27055, 28079, 1024, 22, 5, 0, false⟩, ⟨28079, 29103, 1024, 21, 5, 0, false⟩,
   ⟨29103, 30127, 1024, 20, 5, 0, false⟩, ⟨30127, 31151, 1024, 19, 5, 0, false⟩,
   ⟨31151, 32175, 1024, 18, 5, 0, false⟩, ⟨32175, 33199, 1024, 17, 4, 0, false⟩,
   ⟨33199, 34223, 1024, 16, 4, 0, false⟩, ⟨34223, 35247, 1024, 15, 4, 0, false⟩,
   ⟨35247, 36271, 1024, 14, 4, 0, false⟩, ⟨36271, 37295, 1024, 13, 4, 0, false⟩,
   ⟨37295, 38319, 1024, 12, 4, 0, false⟩, ⟨38319, 39343, 1024, 11, 4, 0, false⟩,
   ⟨39343, 41391, 1024, 10, 6, 1, false⟩, ⟨41391, 43439, 1024, 8, 5, 0, false⟩,
   ⟨43439, 45487, 1024, 6, 5, 0, false⟩, ⟨90974, 94639, 2048, 4, 3, 0, false⟩,
   ⟨94639, 98304, 2048, 2, 2, 0, false⟩]
def pcp060_od2_s1_boxes : List OddFastBox :=
  pcp060_od2_s1_boxes_c0 ++ pcp060_od2_s1_boxes_c1 ++ pcp060_od2_s1_boxes_c2
private theorem pcp060_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 2 48 1 98304 2048
      7855 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 2 48 1 98304 2048
      4977 1024 (pcp060_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_59 <|
  hr
private theorem pcp060_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 2 48 1 98304 2048
      16303 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 2 48 1 98304 2048
      7855 1024 (pcp060_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_119 <|
  hr
private theorem pcp060_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 2 48 1 98304 2048
      16303 1024 pcp060_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od2_s1_154 <|
  checkOddSegFast_nil (by decide)
theorem pcp060_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 2 48 1 98304 2048
      4977 1024 pcp060_od2_s1_boxes = true :=
  pcp060_od2_s1_ok_s0 <|
  pcp060_od2_s1_ok_s1 <|
  pcp060_od2_s1_ok_last

theorem pcp060_od2_s1 :
    OnRect 20680 20736 54800 54975 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp060_alpha 48 1 2
        4977 1024 98304 2048) :=
  pcp060_oddSeg 2 4977 1024 (by decide) 98304 2048 (by decide)
    pcp060_od2_s1_boxes rfl pcp060_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
