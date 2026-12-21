/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP103Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,1027/2000]x[219/160,1101/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp103_od3_s0_0 :
    pcp103_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_1 :
    pcp103_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_2 :
    pcp103_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_3 :
    pcp103_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_4 :
    pcp103_odBoxOk 3
      ⟨132, 133, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_5 :
    pcp103_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_6 :
    pcp103_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_7 :
    pcp103_odBoxOk 3
      ⟨270, 271, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_8 :
    pcp103_odBoxOk 3
      ⟨271, 272, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_9 :
    pcp103_odBoxOk 3
      ⟨272, 273, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_10 :
    pcp103_odBoxOk 3
      ⟨546, 547, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_11 :
    pcp103_odBoxOk 3
      ⟨1094, 1095, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_12 :
    pcp103_odBoxOk 3
      ⟨2190, 2191, 512, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od3_s0_13 :
    pcp103_odBoxOk 3
      ⟨4382, 4383, 1024, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp103_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 14, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 14, 1, true⟩, ⟨133, 134, 32, 44, 14, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 4, true⟩, ⟨270, 271, 64, 44, 14, 1, true⟩,
   ⟨271, 272, 64, 44, 16, 1, true⟩, ⟨272, 273, 64, 44, 14, 4, true⟩,
   ⟨546, 547, 128, 44, 14, 4, true⟩, ⟨1094, 1095, 256, 50, 15, 4, true⟩,
   ⟨2190, 2191, 512, 50, 16, 4, true⟩, ⟨4382, 4383, 1024, 50, 16, 5, true⟩]
theorem pcp103_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 3 48 1 4383 1024 128 32 pcp103_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od3_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 3
        128 32 4383 1024) :=
  pcp103_oddSeg 3 128 32 (by decide) 4383 1024 (by decide)
    pcp103_od3_s0_boxes rfl pcp103_od3_s0_ok

theorem pcp103_od3_s1_0 :
    pcp103_odBoxOk 3
      ⟨5343, 5345, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_1 :
    pcp103_odBoxOk 3
      ⟨5345, 5349, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_2 :
    pcp103_odBoxOk 3
      ⟨5349, 5357, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_3 :
    pcp103_odBoxOk 3
      ⟨5357, 5373, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_4 :
    pcp103_odBoxOk 3
      ⟨5373, 5389, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_5 :
    pcp103_odBoxOk 3
      ⟨5389, 5421, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_6 :
    pcp103_odBoxOk 3
      ⟨5421, 5453, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_7 :
    pcp103_odBoxOk 3
      ⟨5453, 5485, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_8 :
    pcp103_odBoxOk 3
      ⟨5485, 5517, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_9 :
    pcp103_odBoxOk 3
      ⟨5517, 5549, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_10 :
    pcp103_odBoxOk 3
      ⟨5549, 5581, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_11 :
    pcp103_odBoxOk 3
      ⟨5581, 5645, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_12 :
    pcp103_odBoxOk 3
      ⟨5645, 5709, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_13 :
    pcp103_odBoxOk 3
      ⟨5709, 5773, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_14 :
    pcp103_odBoxOk 3
      ⟨5773, 5837, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_15 :
    pcp103_odBoxOk 3
      ⟨5837, 5901, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_16 :
    pcp103_odBoxOk 3
      ⟨5901, 5965, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_17 :
    pcp103_odBoxOk 3
      ⟨5965, 6029, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_18 :
    pcp103_odBoxOk 3
      ⟨6029, 6093, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_19 :
    pcp103_odBoxOk 3
      ⟨6093, 6221, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_20 :
    pcp103_odBoxOk 3
      ⟨6221, 6349, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_21 :
    pcp103_odBoxOk 3
      ⟨6349, 6477, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_22 :
    pcp103_odBoxOk 3
      ⟨6477, 6605, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_23 :
    pcp103_odBoxOk 3
      ⟨6605, 6733, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_24 :
    pcp103_odBoxOk 3
      ⟨6733, 6861, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_25 :
    pcp103_odBoxOk 3
      ⟨6861, 6989, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_26 :
    pcp103_odBoxOk 3
      ⟨6989, 7117, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_27 :
    pcp103_odBoxOk 3
      ⟨7117, 7245, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_28 :
    pcp103_odBoxOk 3
      ⟨7245, 7501, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_29 :
    pcp103_odBoxOk 3
      ⟨7501, 7757, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_30 :
    pcp103_odBoxOk 3
      ⟨7757, 8013, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_31 :
    pcp103_odBoxOk 3
      ⟨8013, 8269, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_32 :
    pcp103_odBoxOk 3
      ⟨8269, 8525, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_33 :
    pcp103_odBoxOk 3
      ⟨8525, 8781, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_34 :
    pcp103_odBoxOk 3
      ⟨8781, 9037, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_35 :
    pcp103_odBoxOk 3
      ⟨9037, 9293, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_36 :
    pcp103_odBoxOk 3
      ⟨9293, 9549, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_37 :
    pcp103_odBoxOk 3
      ⟨9549, 9805, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_38 :
    pcp103_odBoxOk 3
      ⟨9805, 10061, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_39 :
    pcp103_odBoxOk 3
      ⟨10061, 10573, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_40 :
    pcp103_odBoxOk 3
      ⟨10573, 11085, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_41 :
    pcp103_odBoxOk 3
      ⟨11085, 11597, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_42 :
    pcp103_odBoxOk 3
      ⟨11597, 12109, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_43 :
    pcp103_odBoxOk 3
      ⟨12109, 12621, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_44 :
    pcp103_odBoxOk 3
      ⟨12621, 13133, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_45 :
    pcp103_odBoxOk 3
      ⟨13133, 13645, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_46 :
    pcp103_odBoxOk 3
      ⟨13645, 14157, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_47 :
    pcp103_odBoxOk 3
      ⟨14157, 14669, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_48 :
    pcp103_odBoxOk 3
      ⟨14669, 15181, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_49 :
    pcp103_odBoxOk 3
      ⟨15181, 15693, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_50 :
    pcp103_odBoxOk 3
      ⟨15693, 16205, 1024, 33, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_51 :
    pcp103_odBoxOk 3
      ⟨16205, 16717, 1024, 33, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_52 :
    pcp103_odBoxOk 3
      ⟨16717, 17741, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_53 :
    pcp103_odBoxOk 3
      ⟨17741, 18765, 1024, 31, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_54 :
    pcp103_odBoxOk 3
      ⟨18765, 19789, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_55 :
    pcp103_odBoxOk 3
      ⟨19789, 20813, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_56 :
    pcp103_odBoxOk 3
      ⟨20813, 21837, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_57 :
    pcp103_odBoxOk 3
      ⟨21837, 22861, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_58 :
    pcp103_odBoxOk 3
      ⟨22861, 23885, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_59 :
    pcp103_odBoxOk 3
      ⟨23885, 24909, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_60 :
    pcp103_odBoxOk 3
      ⟨24909, 25933, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_61 :
    pcp103_odBoxOk 3
      ⟨25933, 26957, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_62 :
    pcp103_odBoxOk 3
      ⟨26957, 27981, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_63 :
    pcp103_odBoxOk 3
      ⟨27981, 29005, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_64 :
    pcp103_odBoxOk 3
      ⟨29005, 31053, 1024, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_65 :
    pcp103_odBoxOk 3
      ⟨31053, 33101, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_66 :
    pcp103_odBoxOk 3
      ⟨33101, 35149, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_67 :
    pcp103_odBoxOk 3
      ⟨35149, 37197, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_68 :
    pcp103_odBoxOk 3
      ⟨37197, 39245, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_69 :
    pcp103_odBoxOk 3
      ⟨39245, 41293, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_70 :
    pcp103_odBoxOk 3
      ⟨41293, 43341, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_71 :
    pcp103_odBoxOk 3
      ⟨43341, 45389, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_72 :
    pcp103_odBoxOk 3
      ⟨90778, 94541, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od3_s1_73 :
    pcp103_odBoxOk 3
      ⟨94541, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od3_s1_boxes : List OddFastBox :=
  [⟨5343, 5345, 1024, 49, 15, 1, false⟩, ⟨5345, 5349, 1024, 49, 14, 1, false⟩,
   ⟨5349, 5357, 1024, 43, 14, 1, false⟩, ⟨5357, 5373, 1024, 43, 14, 1, false⟩,
   ⟨5373, 5389, 1024, 43, 13, 1, false⟩, ⟨5389, 5421, 1024, 43, 14, 1, false⟩,
   ⟨5421, 5453, 1024, 43, 12, 1, false⟩, ⟨5453, 5485, 1024, 43, 12, 1, false⟩,
   ⟨5485, 5517, 1024, 43, 11, 1, false⟩, ⟨5517, 5549, 1024, 43, 11, 1, false⟩,
   ⟨5549, 5581, 1024, 43, 10, 1, false⟩, ⟨5581, 5645, 1024, 43, 12, 1, false⟩,
   ⟨5645, 5709, 1024, 43, 11, 1, false⟩, ⟨5709, 5773, 1024, 43, 10, 1, false⟩,
   ⟨5773, 5837, 1024, 43, 10, 1, false⟩, ⟨5837, 5901, 1024, 43, 10, 1, false⟩,
   ⟨5901, 5965, 1024, 43, 9, 1, false⟩, ⟨5965, 6029, 1024, 43, 9, 1, false⟩,
   ⟨6029, 6093, 1024, 43, 8, 1, false⟩, ⟨6093, 6221, 1024, 43, 10, 1, false⟩,
   ⟨6221, 6349, 1024, 42, 9, 1, false⟩, ⟨6349, 6477, 1024, 42, 9, 1, false⟩,
   ⟨6477, 6605, 1024, 42, 8, 1, false⟩, ⟨6605, 6733, 1024, 42, 8, 1, false⟩,
   ⟨6733, 6861, 1024, 42, 7, 1, false⟩, ⟨6861, 6989, 1024, 42, 7, 1, false⟩,
   ⟨6989, 7117, 1024, 42, 7, 1, false⟩, ⟨7117, 7245, 1024, 42, 7, 1, false⟩,
   ⟨7245, 7501, 1024, 41, 9, 1, false⟩, ⟨7501, 7757, 1024, 41, 8, 1, false⟩,
   ⟨7757, 8013, 1024, 41, 7, 1, false⟩, ⟨8013, 8269, 1024, 41, 7, 1, false⟩,
   ⟨8269, 8525, 1024, 40, 6, 1, false⟩, ⟨8525, 8781, 1024, 40, 6, 1, false⟩,
   ⟨8781, 9037, 1024, 40, 6, 1, false⟩, ⟨9037, 9293, 1024, 40, 6, 1, false⟩,
   ⟨9293, 9549, 1024, 39, 6, 1, false⟩, ⟨9549, 9805, 1024, 39, 5, 1, false⟩,
   ⟨9805, 10061, 1024, 39, 5, 1, false⟩, ⟨10061, 10573, 1024, 39, 8, 1, false⟩,
   ⟨10573, 11085, 1024, 38, 7, 1, false⟩, ⟨11085, 11597, 1024, 38, 6, 1, false⟩,
   ⟨11597, 12109, 1024, 37, 6, 1, false⟩, ⟨12109, 12621, 1024, 37, 6, 1, false⟩,
   ⟨12621, 13133, 1024, 36, 5, 1, false⟩, ⟨13133, 13645, 1024, 36, 6, 0, false⟩,
   ⟨13645, 14157, 1024, 35, 6, 0, false⟩, ⟨14157, 14669, 1024, 35, 5, 0, false⟩,
   ⟨14669, 15181, 1024, 34, 5, 0, false⟩, ⟨15181, 15693, 1024, 34, 5, 0, false⟩,
   ⟨15693, 16205, 1024, 33, 4, 0, false⟩, ⟨16205, 16717, 1024, 33, 4, 0, false⟩,
   ⟨16717, 17741, 1024, 32, 7, 1, false⟩, ⟨17741, 18765, 1024, 31, 8, 0, false⟩,
   ⟨18765, 19789, 1024, 30, 6, 0, false⟩, ⟨19789, 20813, 1024, 29, 5, 0, false⟩,
   ⟨20813, 21837, 1024, 28, 5, 0, false⟩, ⟨21837, 22861, 1024, 27, 5, 0, false⟩,
   ⟨22861, 23885, 1024, 26, 4, 0, false⟩, ⟨23885, 24909, 1024, 25, 4, 0, false⟩,
   ⟨24909, 25933, 1024, 24, 4, 0, false⟩, ⟨25933, 26957, 1024, 23, 4, 0, false⟩,
   ⟨26957, 27981, 1024, 22, 4, 0, false⟩, ⟨27981, 29005, 1024, 21, 4, 0, false⟩,
   ⟨29005, 31053, 1024, 20, 7, 0, false⟩, ⟨31053, 33101, 1024, 18, 6, 0, false⟩,
   ⟨33101, 35149, 1024, 16, 5, 0, false⟩, ⟨35149, 37197, 1024, 14, 5, 0, false⟩,
   ⟨37197, 39245, 1024, 12, 5, 0, false⟩, ⟨39245, 41293, 1024, 10, 4, 0, false⟩,
   ⟨41293, 43341, 1024, 8, 4, 0, false⟩, ⟨43341, 45389, 1024, 6, 4, 0, false⟩,
   ⟨90778, 94541, 2048, 4, 3, 0, false⟩, ⟨94541, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp103_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 3 48 1 98304 2048 5343 1024 pcp103_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od3_s1_73 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od3_s1 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 3
        5343 1024 98304 2048) :=
  pcp103_oddSeg 3 5343 1024 (by decide) 98304 2048 (by decide)
    pcp103_od3_s1_boxes rfl pcp103_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
