/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP064Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[63/50,127/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp064_od5_s0_0 :
    pcp064_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od5_s0_1 :
    pcp064_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od5_s0_2 :
    pcp064_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od5_s0_3 :
    pcp064_odBoxOk 5
      ⟨99, 100, 16, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od5_s0_4 :
    pcp064_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od5_s0_5 :
    pcp064_odBoxOk 5
      ⟨201, 202, 32, 42, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp064_od5_s0_6 :
    pcp064_odBoxOk 5
      ⟨808, 809, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od5_s0_7 :
    pcp064_odBoxOk 5
      ⟨1618, 1619, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp064_od5_s0_8 :
    pcp064_odBoxOk 5
      ⟨6476, 6477, 1024, 48, 16, 4, true⟩ = true := by
  decide +kernel
def pcp064_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩,
   ⟨99, 100, 16, 42, 14, 1, true⟩, ⟨200, 201, 32, 42, 12, 1, true⟩,
   ⟨201, 202, 32, 42, 14, 5, true⟩, ⟨808, 809, 128, 42, 14, 1, true⟩,
   ⟨1618, 1619, 256, 48, 14, 4, true⟩, ⟨6476, 6477, 1024, 48, 16, 4, true⟩]
theorem pcp064_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp064_pPos pcp064_pNeg pcp064_pPosCol pcp064_pNegCol
      515 517 1260 1270 1000 5 48 1 6477 1024 96 16 pcp064_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp064_od5_s0 :
    OnRect 515 517 1260 1270 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp064_alpha 48 1 5
        96 16 6477 1024) :=
  pcp064_oddSeg 5 96 16 (by decide) 6477 1024 (by decide)
    pcp064_od5_s0_boxes rfl pcp064_od5_s0_ok

theorem pcp064_od5_s1_0 :
    pcp064_odBoxOk 5
      ⟨6733, 6735, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_1 :
    pcp064_odBoxOk 5
      ⟨6735, 6739, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_2 :
    pcp064_odBoxOk 5
      ⟨6739, 6747, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_3 :
    pcp064_odBoxOk 5
      ⟨6747, 6763, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_4 :
    pcp064_odBoxOk 5
      ⟨6763, 6795, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_5 :
    pcp064_odBoxOk 5
      ⟨6795, 6827, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_6 :
    pcp064_odBoxOk 5
      ⟨6827, 6859, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_7 :
    pcp064_odBoxOk 5
      ⟨6859, 6891, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_8 :
    pcp064_odBoxOk 5
      ⟨6891, 6923, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_9 :
    pcp064_odBoxOk 5
      ⟨6923, 6955, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_10 :
    pcp064_odBoxOk 5
      ⟨6955, 7019, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_11 :
    pcp064_odBoxOk 5
      ⟨7019, 7083, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_12 :
    pcp064_odBoxOk 5
      ⟨7083, 7147, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_13 :
    pcp064_odBoxOk 5
      ⟨7147, 7211, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_14 :
    pcp064_odBoxOk 5
      ⟨7211, 7275, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_15 :
    pcp064_odBoxOk 5
      ⟨7275, 7339, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_16 :
    pcp064_odBoxOk 5
      ⟨7339, 7403, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_17 :
    pcp064_odBoxOk 5
      ⟨7403, 7467, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_18 :
    pcp064_odBoxOk 5
      ⟨7467, 7531, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_19 :
    pcp064_odBoxOk 5
      ⟨7531, 7595, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_20 :
    pcp064_odBoxOk 5
      ⟨7595, 7659, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_21 :
    pcp064_odBoxOk 5
      ⟨7659, 7723, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_22 :
    pcp064_odBoxOk 5
      ⟨7723, 7787, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_23 :
    pcp064_odBoxOk 5
      ⟨7787, 7851, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_24 :
    pcp064_odBoxOk 5
      ⟨7851, 7915, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_25 :
    pcp064_odBoxOk 5
      ⟨7915, 7979, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_26 :
    pcp064_odBoxOk 5
      ⟨7979, 8043, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_27 :
    pcp064_odBoxOk 5
      ⟨8043, 8107, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_28 :
    pcp064_odBoxOk 5
      ⟨8107, 8171, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_29 :
    pcp064_odBoxOk 5
      ⟨8171, 8235, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_30 :
    pcp064_odBoxOk 5
      ⟨8235, 8299, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_31 :
    pcp064_odBoxOk 5
      ⟨8299, 8363, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_32 :
    pcp064_odBoxOk 5
      ⟨8363, 8427, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_33 :
    pcp064_odBoxOk 5
      ⟨8427, 8491, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_34 :
    pcp064_odBoxOk 5
      ⟨8491, 8555, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_35 :
    pcp064_odBoxOk 5
      ⟨8555, 8619, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_36 :
    pcp064_odBoxOk 5
      ⟨8619, 8683, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_37 :
    pcp064_odBoxOk 5
      ⟨8683, 8747, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_38 :
    pcp064_odBoxOk 5
      ⟨8747, 8811, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_39 :
    pcp064_odBoxOk 5
      ⟨8811, 8875, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_40 :
    pcp064_odBoxOk 5
      ⟨8875, 8939, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_41 :
    pcp064_odBoxOk 5
      ⟨8939, 9003, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_42 :
    pcp064_odBoxOk 5
      ⟨9003, 9067, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_43 :
    pcp064_odBoxOk 5
      ⟨9067, 9131, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_44 :
    pcp064_odBoxOk 5
      ⟨9131, 9195, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_45 :
    pcp064_odBoxOk 5
      ⟨9195, 9259, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_46 :
    pcp064_odBoxOk 5
      ⟨9259, 9323, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_47 :
    pcp064_odBoxOk 5
      ⟨9323, 9387, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_48 :
    pcp064_odBoxOk 5
      ⟨9387, 9451, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_49 :
    pcp064_odBoxOk 5
      ⟨9451, 9515, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_50 :
    pcp064_odBoxOk 5
      ⟨9515, 9579, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_51 :
    pcp064_odBoxOk 5
      ⟨9579, 9707, 1024, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_52 :
    pcp064_odBoxOk 5
      ⟨9707, 9835, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_53 :
    pcp064_odBoxOk 5
      ⟨9835, 9963, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_54 :
    pcp064_odBoxOk 5
      ⟨9963, 10091, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_55 :
    pcp064_odBoxOk 5
      ⟨10091, 10219, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_56 :
    pcp064_odBoxOk 5
      ⟨10219, 10347, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_57 :
    pcp064_odBoxOk 5
      ⟨10347, 10475, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_58 :
    pcp064_odBoxOk 5
      ⟨10475, 10603, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_59 :
    pcp064_odBoxOk 5
      ⟨10603, 10731, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_60 :
    pcp064_odBoxOk 5
      ⟨10731, 10859, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_61 :
    pcp064_odBoxOk 5
      ⟨10859, 10987, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_62 :
    pcp064_odBoxOk 5
      ⟨10987, 11115, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_63 :
    pcp064_odBoxOk 5
      ⟨11115, 11243, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_64 :
    pcp064_odBoxOk 5
      ⟨11243, 11371, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_65 :
    pcp064_odBoxOk 5
      ⟨11371, 11627, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_66 :
    pcp064_odBoxOk 5
      ⟨11627, 11883, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_67 :
    pcp064_odBoxOk 5
      ⟨11883, 12139, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_68 :
    pcp064_odBoxOk 5
      ⟨12139, 12395, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_69 :
    pcp064_odBoxOk 5
      ⟨12395, 12651, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_70 :
    pcp064_odBoxOk 5
      ⟨12651, 12907, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_71 :
    pcp064_odBoxOk 5
      ⟨12907, 13163, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_72 :
    pcp064_odBoxOk 5
      ⟨13163, 13419, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_73 :
    pcp064_odBoxOk 5
      ⟨13419, 13675, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_74 :
    pcp064_odBoxOk 5
      ⟨13675, 13931, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_75 :
    pcp064_odBoxOk 5
      ⟨13931, 14187, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_76 :
    pcp064_odBoxOk 5
      ⟨14187, 14443, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_77 :
    pcp064_odBoxOk 5
      ⟨14443, 14699, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_78 :
    pcp064_odBoxOk 5
      ⟨14699, 15211, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_79 :
    pcp064_odBoxOk 5
      ⟨15211, 15723, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_80 :
    pcp064_odBoxOk 5
      ⟨15723, 16235, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_81 :
    pcp064_odBoxOk 5
      ⟨16235, 16747, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_82 :
    pcp064_odBoxOk 5
      ⟨16747, 17259, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_83 :
    pcp064_odBoxOk 5
      ⟨17259, 17771, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_84 :
    pcp064_odBoxOk 5
      ⟨17771, 18283, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_85 :
    pcp064_odBoxOk 5
      ⟨18283, 18795, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_86 :
    pcp064_odBoxOk 5
      ⟨18795, 19307, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_87 :
    pcp064_odBoxOk 5
      ⟨19307, 19819, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_88 :
    pcp064_odBoxOk 5
      ⟨19819, 20331, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_89 :
    pcp064_odBoxOk 5
      ⟨20331, 20843, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_90 :
    pcp064_odBoxOk 5
      ⟨20843, 21355, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_91 :
    pcp064_odBoxOk 5
      ⟨21355, 22379, 1024, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_92 :
    pcp064_odBoxOk 5
      ⟨22379, 23403, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_93 :
    pcp064_odBoxOk 5
      ⟨23403, 24427, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_94 :
    pcp064_odBoxOk 5
      ⟨24427, 25451, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_95 :
    pcp064_odBoxOk 5
      ⟨25451, 26475, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_96 :
    pcp064_odBoxOk 5
      ⟨26475, 27499, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_97 :
    pcp064_odBoxOk 5
      ⟨27499, 28523, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_98 :
    pcp064_odBoxOk 5
      ⟨28523, 29547, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_99 :
    pcp064_odBoxOk 5
      ⟨29547, 30571, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_100 :
    pcp064_odBoxOk 5
      ⟨30571, 31595, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_101 :
    pcp064_odBoxOk 5
      ⟨31595, 32619, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_102 :
    pcp064_odBoxOk 5
      ⟨32619, 33643, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_103 :
    pcp064_odBoxOk 5
      ⟨33643, 34667, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_104 :
    pcp064_odBoxOk 5
      ⟨34667, 35691, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_105 :
    pcp064_odBoxOk 5
      ⟨35691, 37739, 1024, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_106 :
    pcp064_odBoxOk 5
      ⟨37739, 39787, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_107 :
    pcp064_odBoxOk 5
      ⟨39787, 41835, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_108 :
    pcp064_odBoxOk 5
      ⟨41835, 43883, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_109 :
    pcp064_odBoxOk 5
      ⟨43883, 45931, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_110 :
    pcp064_odBoxOk 5
      ⟨91862, 95083, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od5_s1_111 :
    pcp064_odBoxOk 5
      ⟨95083, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp064_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨6733, 6735, 1024, 48, 12, 1, false⟩, ⟨6735, 6739, 1024, 48, 12, 1, false⟩,
   ⟨6739, 6747, 1024, 42, 12, 1, false⟩, ⟨6747, 6763, 1024, 42, 12, 1, false⟩,
   ⟨6763, 6795, 1024, 42, 15, 1, false⟩, ⟨6795, 6827, 1024, 42, 12, 1, false⟩,
   ⟨6827, 6859, 1024, 42, 11, 1, false⟩, ⟨6859, 6891, 1024, 42, 10, 1, false⟩,
   ⟨6891, 6923, 1024, 42, 10, 1, false⟩, ⟨6923, 6955, 1024, 42, 10, 1, false⟩,
   ⟨6955, 7019, 1024, 42, 12, 1, false⟩, ⟨7019, 7083, 1024, 42, 10, 1, false⟩,
   ⟨7083, 7147, 1024, 42, 10, 1, false⟩, ⟨7147, 7211, 1024, 42, 10, 1, false⟩,
   ⟨7211, 7275, 1024, 41, 9, 1, false⟩, ⟨7275, 7339, 1024, 41, 9, 1, false⟩,
   ⟨7339, 7403, 1024, 41, 9, 1, false⟩, ⟨7403, 7467, 1024, 41, 9, 1, false⟩,
   ⟨7467, 7531, 1024, 41, 9, 1, false⟩, ⟨7531, 7595, 1024, 41, 9, 1, false⟩,
   ⟨7595, 7659, 1024, 41, 9, 1, false⟩, ⟨7659, 7723, 1024, 41, 8, 1, false⟩,
   ⟨7723, 7787, 1024, 41, 8, 1, false⟩, ⟨7787, 7851, 1024, 41, 8, 1, false⟩,
   ⟨7851, 7915, 1024, 41, 8, 1, false⟩, ⟨7915, 7979, 1024, 41, 8, 1, false⟩,
   ⟨7979, 8043, 1024, 41, 8, 1, false⟩, ⟨8043, 8107, 1024, 41, 8, 1, false⟩,
   ⟨8107, 8171, 1024, 41, 8, 1, false⟩, ⟨8171, 8235, 1024, 41, 8, 1, false⟩,
   ⟨8235, 8299, 1024, 40, 8, 1, false⟩, ⟨8299, 8363, 1024, 40, 8, 1, false⟩,
   ⟨8363, 8427, 1024, 40, 8, 1, false⟩, ⟨8427, 8491, 1024, 40, 8, 1, false⟩,
   ⟨8491, 8555, 1024, 40, 8, 1, false⟩, ⟨8555, 8619, 1024, 40, 8, 1, false⟩,
   ⟨8619, 8683, 1024, 40, 8, 1, false⟩, ⟨8683, 8747, 1024, 40, 8, 1, false⟩,
   ⟨8747, 8811, 1024, 40, 8, 1, false⟩, ⟨8811, 8875, 1024, 40, 8, 1, false⟩,
   ⟨8875, 8939, 1024, 40, 8, 1, false⟩, ⟨8939, 9003, 1024, 40, 8, 1, false⟩,
   ⟨9003, 9067, 1024, 40, 8, 1, false⟩, ⟨9067, 9131, 1024, 40, 8, 1, false⟩,
   ⟨9131, 9195, 1024, 40, 8, 1, false⟩, ⟨9195, 9259, 1024, 40, 8, 1, false⟩,
   ⟨9259, 9323, 1024, 39, 7, 1, false⟩, ⟨9323, 9387, 1024, 39, 7, 1, false⟩,
   ⟨9387, 9451, 1024, 39, 7, 1, false⟩, ⟨9451, 9515, 1024, 39, 7, 1, false⟩,
   ⟨9515, 9579, 1024, 39, 7, 1, false⟩, ⟨9579, 9707, 1024, 39, 12, 1, false⟩,
   ⟨9707, 9835, 1024, 39, 9, 1, false⟩, ⟨9835, 9963, 1024, 39, 8, 1, false⟩,
   ⟨9963, 10091, 1024, 39, 8, 1, false⟩, ⟨10091, 10219, 1024, 39, 7, 1, false⟩,
   ⟨10219, 10347, 1024, 39, 7, 1, false⟩, ⟨10347, 10475, 1024, 38, 7, 1, false⟩,
   ⟨10475, 10603, 1024, 38, 7, 1, false⟩, ⟨10603, 10731, 1024, 38, 7, 1, false⟩]
def pcp064_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨10731, 10859, 1024, 38, 7, 1, false⟩, ⟨10859, 10987, 1024, 38, 6, 1, false⟩,
   ⟨10987, 11115, 1024, 38, 6, 1, false⟩, ⟨11115, 11243, 1024, 38, 6, 1, false⟩,
   ⟨11243, 11371, 1024, 38, 6, 1, false⟩, ⟨11371, 11627, 1024, 37, 9, 1, false⟩,
   ⟨11627, 11883, 1024, 37, 7, 1, false⟩, ⟨11883, 12139, 1024, 37, 7, 1, false⟩,
   ⟨12139, 12395, 1024, 37, 6, 1, false⟩, ⟨12395, 12651, 1024, 36, 6, 1, false⟩,
   ⟨12651, 12907, 1024, 36, 6, 1, false⟩, ⟨12907, 13163, 1024, 36, 5, 1, false⟩,
   ⟨13163, 13419, 1024, 36, 5, 1, false⟩, ⟨13419, 13675, 1024, 35, 5, 1, false⟩,
   ⟨13675, 13931, 1024, 35, 5, 1, false⟩, ⟨13931, 14187, 1024, 35, 5, 1, false⟩,
   ⟨14187, 14443, 1024, 35, 5, 1, false⟩, ⟨14443, 14699, 1024, 34, 5, 1, false⟩,
   ⟨14699, 15211, 1024, 34, 8, 1, false⟩, ⟨15211, 15723, 1024, 34, 6, 1, false⟩,
   ⟨15723, 16235, 1024, 33, 6, 1, false⟩, ⟨16235, 16747, 1024, 33, 5, 1, false⟩,
   ⟨16747, 17259, 1024, 32, 5, 1, false⟩, ⟨17259, 17771, 1024, 32, 5, 1, false⟩,
   ⟨17771, 18283, 1024, 31, 5, 1, false⟩, ⟨18283, 18795, 1024, 31, 5, 1, false⟩,
   ⟨18795, 19307, 1024, 30, 5, 1, false⟩, ⟨19307, 19819, 1024, 30, 4, 1, false⟩,
   ⟨19819, 20331, 1024, 29, 6, 0, false⟩, ⟨20331, 20843, 1024, 29, 5, 0, false⟩,
   ⟨20843, 21355, 1024, 28, 5, 0, false⟩, ⟨21355, 22379, 1024, 28, 8, 1, false⟩,
   ⟨22379, 23403, 1024, 27, 6, 1, false⟩, ⟨23403, 24427, 1024, 26, 5, 1, false⟩,
   ⟨24427, 25451, 1024, 25, 6, 0, false⟩, ⟨25451, 26475, 1024, 24, 5, 0, false⟩,
   ⟨26475, 27499, 1024, 23, 5, 0, false⟩, ⟨27499, 28523, 1024, 22, 5, 0, false⟩,
   ⟨28523, 29547, 1024, 21, 5, 0, false⟩, ⟨29547, 30571, 1024, 20, 4, 0, false⟩,
   ⟨30571, 31595, 1024, 19, 4, 0, false⟩, ⟨31595, 32619, 1024, 18, 4, 0, false⟩,
   ⟨32619, 33643, 1024, 17, 4, 0, false⟩, ⟨33643, 34667, 1024, 16, 4, 0, false⟩,
   ⟨34667, 35691, 1024, 15, 4, 0, false⟩, ⟨35691, 37739, 1024, 14, 6, 1, false⟩,
   ⟨37739, 39787, 1024, 12, 6, 0, false⟩, ⟨39787, 41835, 1024, 10, 5, 0, false⟩,
   ⟨41835, 43883, 1024, 8, 5, 0, false⟩, ⟨43883, 45931, 1024, 6, 5, 0, false⟩,
   ⟨91862, 95083, 2048, 4, 3, 0, false⟩, ⟨95083, 98304, 2048, 2, 2, 0, false⟩]
def pcp064_od5_s1_boxes : List OddFastBox :=
  pcp064_od5_s1_boxes_c0 ++ pcp064_od5_s1_boxes_c1
private theorem pcp064_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp064_pPos pcp064_pNeg pcp064_pPosCol pcp064_pNegCol
      515 517 1260 1270 1000 5 48 1 98304 2048
      10731 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp064_pPos pcp064_pNeg pcp064_pPosCol pcp064_pNegCol
      515 517 1260 1270 1000 5 48 1 98304 2048
      6733 1024 (pcp064_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_59 <|
  hr
private theorem pcp064_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp064_pPos pcp064_pNeg pcp064_pPosCol pcp064_pNegCol
      515 517 1260 1270 1000 5 48 1 98304 2048
      10731 1024 pcp064_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od5_s1_111 <|
  checkOddSegFast_nil (by decide)
theorem pcp064_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp064_pPos pcp064_pNeg pcp064_pPosCol pcp064_pNegCol
      515 517 1260 1270 1000 5 48 1 98304 2048
      6733 1024 pcp064_od5_s1_boxes = true :=
  pcp064_od5_s1_ok_s0 <|
  pcp064_od5_s1_ok_last

theorem pcp064_od5_s1 :
    OnRect 515 517 1260 1270 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp064_alpha 48 1 5
        6733 1024 98304 2048) :=
  pcp064_oddSeg 5 6733 1024 (by decide) 98304 2048 (by decide)
    pcp064_od5_s1_boxes rfl pcp064_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
