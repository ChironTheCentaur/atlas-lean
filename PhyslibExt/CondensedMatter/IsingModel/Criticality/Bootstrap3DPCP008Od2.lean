/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP008Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp008_od2_s0_0 :
    pcp008_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp008_od2_s0_1 :
    pcp008_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp008_od2_s0_2 :
    pcp008_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp008_od2_s0_3 :
    pcp008_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp008_od2_s0_4 :
    pcp008_odBoxOk 2
      ⟨206, 207, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp008_od2_s0_5 :
    pcp008_odBoxOk 2
      ⟨207, 208, 64, 45, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp008_od2_s0_6 :
    pcp008_odBoxOk 2
      ⟨3328, 3329, 1024, 51, 18, 4, true⟩ = true := by
  decide +kernel
def pcp008_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 12, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨206, 207, 64, 45, 13, 1, true⟩,
   ⟨207, 208, 64, 45, 17, 4, true⟩, ⟨3328, 3329, 1024, 51, 18, 4, true⟩]
theorem pcp008_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp008_pPos pcp008_pNeg pcp008_pPosCol pcp008_pNegCol
      1027 1030 2480 2500 2000 2 48 1 3329 1024 48 16 pcp008_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp008_od2_s0 :
    OnRect 1027 1030 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp008_alpha 48 1 2
        48 16 3329 1024) :=
  pcp008_oddSeg 2 48 16 (by decide) 3329 1024 (by decide)
    pcp008_od2_s0_boxes rfl pcp008_od2_s0_ok

theorem pcp008_od2_s1_0 :
    pcp008_odBoxOk 2
      ⟨4881, 4883, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_1 :
    pcp008_odBoxOk 2
      ⟨4883, 4887, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_2 :
    pcp008_odBoxOk 2
      ⟨4887, 4895, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_3 :
    pcp008_odBoxOk 2
      ⟨4895, 4911, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_4 :
    pcp008_odBoxOk 2
      ⟨4911, 4943, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_5 :
    pcp008_odBoxOk 2
      ⟨4943, 4975, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_6 :
    pcp008_odBoxOk 2
      ⟨4975, 5007, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_7 :
    pcp008_odBoxOk 2
      ⟨5007, 5071, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_8 :
    pcp008_odBoxOk 2
      ⟨5071, 5135, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_9 :
    pcp008_odBoxOk 2
      ⟨5135, 5199, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_10 :
    pcp008_odBoxOk 2
      ⟨5199, 5263, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_11 :
    pcp008_odBoxOk 2
      ⟨5263, 5327, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_12 :
    pcp008_odBoxOk 2
      ⟨5327, 5391, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_13 :
    pcp008_odBoxOk 2
      ⟨5391, 5455, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_14 :
    pcp008_odBoxOk 2
      ⟨5455, 5583, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_15 :
    pcp008_odBoxOk 2
      ⟨5583, 5711, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_16 :
    pcp008_odBoxOk 2
      ⟨5711, 5839, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_17 :
    pcp008_odBoxOk 2
      ⟨5839, 5967, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_18 :
    pcp008_odBoxOk 2
      ⟨5967, 6095, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_19 :
    pcp008_odBoxOk 2
      ⟨6095, 6223, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_20 :
    pcp008_odBoxOk 2
      ⟨6223, 6351, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_21 :
    pcp008_odBoxOk 2
      ⟨6351, 6479, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_22 :
    pcp008_odBoxOk 2
      ⟨6479, 6607, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_23 :
    pcp008_odBoxOk 2
      ⟨6607, 6863, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_24 :
    pcp008_odBoxOk 2
      ⟨6863, 7119, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_25 :
    pcp008_odBoxOk 2
      ⟨7119, 7375, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_26 :
    pcp008_odBoxOk 2
      ⟨7375, 7631, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_27 :
    pcp008_odBoxOk 2
      ⟨7631, 7887, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_28 :
    pcp008_odBoxOk 2
      ⟨7887, 8143, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_29 :
    pcp008_odBoxOk 2
      ⟨8143, 8399, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_30 :
    pcp008_odBoxOk 2
      ⟨8399, 8655, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_31 :
    pcp008_odBoxOk 2
      ⟨8655, 8911, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_32 :
    pcp008_odBoxOk 2
      ⟨8911, 9167, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_33 :
    pcp008_odBoxOk 2
      ⟨9167, 9423, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_34 :
    pcp008_odBoxOk 2
      ⟨9423, 9679, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_35 :
    pcp008_odBoxOk 2
      ⟨9679, 9935, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_36 :
    pcp008_odBoxOk 2
      ⟨9935, 10447, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_37 :
    pcp008_odBoxOk 2
      ⟨10447, 10959, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_38 :
    pcp008_odBoxOk 2
      ⟨10959, 11471, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_39 :
    pcp008_odBoxOk 2
      ⟨11471, 11983, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_40 :
    pcp008_odBoxOk 2
      ⟨11983, 12495, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_41 :
    pcp008_odBoxOk 2
      ⟨12495, 13007, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_42 :
    pcp008_odBoxOk 2
      ⟨13007, 13519, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_43 :
    pcp008_odBoxOk 2
      ⟨13519, 14031, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_44 :
    pcp008_odBoxOk 2
      ⟨14031, 14543, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_45 :
    pcp008_odBoxOk 2
      ⟨14543, 15055, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_46 :
    pcp008_odBoxOk 2
      ⟨15055, 15567, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_47 :
    pcp008_odBoxOk 2
      ⟨15567, 16079, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_48 :
    pcp008_odBoxOk 2
      ⟨16079, 16591, 1024, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_49 :
    pcp008_odBoxOk 2
      ⟨16591, 17615, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_50 :
    pcp008_odBoxOk 2
      ⟨17615, 18639, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_51 :
    pcp008_odBoxOk 2
      ⟨18639, 19663, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_52 :
    pcp008_odBoxOk 2
      ⟨19663, 20687, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_53 :
    pcp008_odBoxOk 2
      ⟨20687, 21711, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_54 :
    pcp008_odBoxOk 2
      ⟨21711, 22735, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_55 :
    pcp008_odBoxOk 2
      ⟨22735, 23759, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_56 :
    pcp008_odBoxOk 2
      ⟨23759, 24783, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_57 :
    pcp008_odBoxOk 2
      ⟨24783, 25807, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_58 :
    pcp008_odBoxOk 2
      ⟨25807, 26831, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_59 :
    pcp008_odBoxOk 2
      ⟨26831, 27855, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_60 :
    pcp008_odBoxOk 2
      ⟨27855, 29903, 1024, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_61 :
    pcp008_odBoxOk 2
      ⟨29903, 31951, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_62 :
    pcp008_odBoxOk 2
      ⟨31951, 33999, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_63 :
    pcp008_odBoxOk 2
      ⟨33999, 36047, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_64 :
    pcp008_odBoxOk 2
      ⟨36047, 38095, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_65 :
    pcp008_odBoxOk 2
      ⟨38095, 40143, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_66 :
    pcp008_odBoxOk 2
      ⟨40143, 42191, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_67 :
    pcp008_odBoxOk 2
      ⟨42191, 44239, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_68 :
    pcp008_odBoxOk 2
      ⟨44239, 46287, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp008_od2_s1_69 :
    pcp008_odBoxOk 2
      ⟨46287, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp008_od2_s1_boxes : List OddFastBox :=
  [⟨4881, 4883, 1024, 50, 13, 1, false⟩, ⟨4883, 4887, 1024, 50, 13, 1, false⟩,
   ⟨4887, 4895, 1024, 44, 13, 1, false⟩, ⟨4895, 4911, 1024, 44, 13, 1, false⟩,
   ⟨4911, 4943, 1024, 44, 13, 1, false⟩, ⟨4943, 4975, 1024, 44, 12, 1, false⟩,
   ⟨4975, 5007, 1024, 44, 11, 1, false⟩, ⟨5007, 5071, 1024, 44, 13, 1, false⟩,
   ⟨5071, 5135, 1024, 44, 11, 1, false⟩, ⟨5135, 5199, 1024, 43, 11, 1, false⟩,
   ⟨5199, 5263, 1024, 43, 10, 1, false⟩, ⟨5263, 5327, 1024, 43, 9, 1, false⟩,
   ⟨5327, 5391, 1024, 43, 9, 1, false⟩, ⟨5391, 5455, 1024, 43, 9, 1, false⟩,
   ⟨5455, 5583, 1024, 43, 11, 1, false⟩, ⟨5583, 5711, 1024, 43, 10, 1, false⟩,
   ⟨5711, 5839, 1024, 43, 9, 1, false⟩, ⟨5839, 5967, 1024, 43, 9, 1, false⟩,
   ⟨5967, 6095, 1024, 43, 8, 1, false⟩, ⟨6095, 6223, 1024, 43, 8, 1, false⟩,
   ⟨6223, 6351, 1024, 42, 7, 1, false⟩, ⟨6351, 6479, 1024, 42, 7, 1, false⟩,
   ⟨6479, 6607, 1024, 42, 7, 1, false⟩, ⟨6607, 6863, 1024, 42, 9, 1, false⟩,
   ⟨6863, 7119, 1024, 42, 8, 1, false⟩, ⟨7119, 7375, 1024, 42, 8, 1, false⟩,
   ⟨7375, 7631, 1024, 41, 7, 1, false⟩, ⟨7631, 7887, 1024, 41, 7, 1, false⟩,
   ⟨7887, 8143, 1024, 41, 7, 1, false⟩, ⟨8143, 8399, 1024, 41, 7, 1, false⟩,
   ⟨8399, 8655, 1024, 40, 6, 1, false⟩, ⟨8655, 8911, 1024, 40, 6, 1, false⟩,
   ⟨8911, 9167, 1024, 40, 6, 1, false⟩, ⟨9167, 9423, 1024, 40, 5, 1, false⟩,
   ⟨9423, 9679, 1024, 39, 5, 1, false⟩, ⟨9679, 9935, 1024, 39, 5, 1, false⟩,
   ⟨9935, 10447, 1024, 39, 9, 1, false⟩, ⟨10447, 10959, 1024, 38, 7, 1, false⟩,
   ⟨10959, 11471, 1024, 38, 7, 1, false⟩, ⟨11471, 11983, 1024, 37, 6, 1, false⟩,
   ⟨11983, 12495, 1024, 37, 6, 1, false⟩, ⟨12495, 13007, 1024, 36, 5, 1, false⟩,
   ⟨13007, 13519, 1024, 36, 5, 1, false⟩, ⟨13519, 14031, 1024, 35, 5, 1, false⟩,
   ⟨14031, 14543, 1024, 35, 5, 1, false⟩, ⟨14543, 15055, 1024, 34, 5, 1, false⟩,
   ⟨15055, 15567, 1024, 34, 5, 1, false⟩, ⟨15567, 16079, 1024, 33, 5, 1, false⟩,
   ⟨16079, 16591, 1024, 33, 4, 1, false⟩, ⟨16591, 17615, 1024, 32, 7, 1, false⟩,
   ⟨17615, 18639, 1024, 31, 6, 1, false⟩, ⟨18639, 19663, 1024, 30, 5, 1, false⟩,
   ⟨19663, 20687, 1024, 29, 5, 1, false⟩, ⟨20687, 21711, 1024, 28, 6, 0, false⟩,
   ⟨21711, 22735, 1024, 27, 5, 0, false⟩, ⟨22735, 23759, 1024, 26, 5, 0, false⟩,
   ⟨23759, 24783, 1024, 25, 5, 0, false⟩, ⟨24783, 25807, 1024, 24, 4, 0, false⟩,
   ⟨25807, 26831, 1024, 23, 4, 0, false⟩, ⟨26831, 27855, 1024, 22, 4, 0, false⟩,
   ⟨27855, 29903, 1024, 21, 7, 1, false⟩, ⟨29903, 31951, 1024, 19, 6, 0, false⟩,
   ⟨31951, 33999, 1024, 17, 5, 0, false⟩, ⟨33999, 36047, 1024, 15, 5, 0, false⟩,
   ⟨36047, 38095, 1024, 13, 5, 0, false⟩, ⟨38095, 40143, 1024, 11, 5, 0, false⟩,
   ⟨40143, 42191, 1024, 9, 4, 0, false⟩, ⟨42191, 44239, 1024, 7, 4, 0, false⟩,
   ⟨44239, 46287, 1024, 5, 4, 0, false⟩, ⟨46287, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp008_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp008_pPos pcp008_pNeg pcp008_pPosCol pcp008_pNegCol
      1027 1030 2480 2500 2000 2 48 1 49152 1024 4881 1024 pcp008_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp008_od2_s1_69 <|
  checkOddSegFast_nil (by decide)

theorem pcp008_od2_s1 :
    OnRect 1027 1030 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp008_alpha 48 1 2
        4881 1024 49152 1024) :=
  pcp008_oddSeg 2 4881 1024 (by decide) 49152 1024 (by decide)
    pcp008_od2_s1_boxes rfl pcp008_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
