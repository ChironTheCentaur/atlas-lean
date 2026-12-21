/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP100Core

/-!
# Parent Odd Continuum Chunk 1 for `[64/125,1027/2000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp100_od1_s0_0 :
    pcp100_odBoxOk 1
      ⟨16, 17, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_1 :
    pcp100_odBoxOk 1
      ⟨17, 18, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_2 :
    pcp100_odBoxOk 1
      ⟨18, 19, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_3 :
    pcp100_odBoxOk 1
      ⟨19, 20, 8, 46, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_4 :
    pcp100_odBoxOk 1
      ⟨20, 21, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_5 :
    pcp100_odBoxOk 1
      ⟨21, 22, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_6 :
    pcp100_odBoxOk 1
      ⟨22, 23, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_7 :
    pcp100_odBoxOk 1
      ⟨23, 24, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_8 :
    pcp100_odBoxOk 1
      ⟨24, 25, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_9 :
    pcp100_odBoxOk 1
      ⟨25, 26, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_10 :
    pcp100_odBoxOk 1
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_11 :
    pcp100_odBoxOk 1
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_12 :
    pcp100_odBoxOk 1
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_13 :
    pcp100_odBoxOk 1
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_14 :
    pcp100_odBoxOk 1
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_15 :
    pcp100_odBoxOk 1
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_16 :
    pcp100_odBoxOk 1
      ⟨32, 33, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_17 :
    pcp100_odBoxOk 1
      ⟨33, 34, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_18 :
    pcp100_odBoxOk 1
      ⟨34, 35, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_19 :
    pcp100_odBoxOk 1
      ⟨35, 36, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_20 :
    pcp100_odBoxOk 1
      ⟨36, 37, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_21 :
    pcp100_odBoxOk 1
      ⟨37, 38, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_22 :
    pcp100_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_23 :
    pcp100_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_24 :
    pcp100_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_25 :
    pcp100_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_26 :
    pcp100_odBoxOk 1
      ⟨42, 43, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_27 :
    pcp100_odBoxOk 1
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_28 :
    pcp100_odBoxOk 1
      ⟨22, 23, 4, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_29 :
    pcp100_odBoxOk 1
      ⟨23, 24, 4, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_30 :
    pcp100_odBoxOk 1
      ⟨24, 25, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_31 :
    pcp100_odBoxOk 1
      ⟨25, 26, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_32 :
    pcp100_odBoxOk 1
      ⟨26, 27, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_33 :
    pcp100_odBoxOk 1
      ⟨27, 28, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_34 :
    pcp100_odBoxOk 1
      ⟨28, 29, 4, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_35 :
    pcp100_odBoxOk 1
      ⟨29, 30, 4, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_36 :
    pcp100_odBoxOk 1
      ⟨30, 31, 4, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_37 :
    pcp100_odBoxOk 1
      ⟨31, 32, 4, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_38 :
    pcp100_odBoxOk 1
      ⟨32, 33, 4, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_39 :
    pcp100_odBoxOk 1
      ⟨33, 34, 4, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_40 :
    pcp100_odBoxOk 1
      ⟨34, 35, 4, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_41 :
    pcp100_odBoxOk 1
      ⟨35, 36, 4, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_42 :
    pcp100_odBoxOk 1
      ⟨36, 37, 4, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_43 :
    pcp100_odBoxOk 1
      ⟨37, 39, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_44 :
    pcp100_odBoxOk 1
      ⟨39, 41, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_45 :
    pcp100_odBoxOk 1
      ⟨41, 43, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_46 :
    pcp100_odBoxOk 1
      ⟨43, 45, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_47 :
    pcp100_odBoxOk 1
      ⟨45, 47, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_48 :
    pcp100_odBoxOk 1
      ⟨47, 49, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_49 :
    pcp100_odBoxOk 1
      ⟨49, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_50 :
    pcp100_odBoxOk 1
      ⟨51, 53, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_51 :
    pcp100_odBoxOk 1
      ⟨53, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_52 :
    pcp100_odBoxOk 1
      ⟨55, 57, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_53 :
    pcp100_odBoxOk 1
      ⟨57, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_54 :
    pcp100_odBoxOk 1
      ⟨59, 61, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_55 :
    pcp100_odBoxOk 1
      ⟨61, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_56 :
    pcp100_odBoxOk 1
      ⟨63, 65, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_57 :
    pcp100_odBoxOk 1
      ⟨65, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_58 :
    pcp100_odBoxOk 1
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_59 :
    pcp100_odBoxOk 1
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_60 :
    pcp100_odBoxOk 1
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_61 :
    pcp100_odBoxOk 1
      ⟨73, 77, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_62 :
    pcp100_odBoxOk 1
      ⟨77, 81, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_63 :
    pcp100_odBoxOk 1
      ⟨81, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_64 :
    pcp100_odBoxOk 1
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_65 :
    pcp100_odBoxOk 1
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_66 :
    pcp100_odBoxOk 1
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_67 :
    pcp100_odBoxOk 1
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_68 :
    pcp100_odBoxOk 1
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_69 :
    pcp100_odBoxOk 1
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_70 :
    pcp100_odBoxOk 1
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_71 :
    pcp100_odBoxOk 1
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_72 :
    pcp100_odBoxOk 1
      ⟨117, 121, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_73 :
    pcp100_odBoxOk 1
      ⟨121, 125, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_74 :
    pcp100_odBoxOk 1
      ⟨125, 133, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_75 :
    pcp100_odBoxOk 1
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_76 :
    pcp100_odBoxOk 1
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_77 :
    pcp100_odBoxOk 1
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_78 :
    pcp100_odBoxOk 1
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_79 :
    pcp100_odBoxOk 1
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_80 :
    pcp100_odBoxOk 1
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp100_od1_s0_81 :
    pcp100_odBoxOk 1
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp100_od1_s0_boxes_c0 : List OddFastBox :=
  [⟨16, 17, 8, 46, 11, 1, true⟩, ⟨17, 18, 8, 46, 9, 1, true⟩, ⟨18, 19, 8, 46, 9, 1, true⟩,
   ⟨19, 20, 8, 46, 8, 1, true⟩, ⟨20, 21, 8, 46, 9, 1, false⟩, ⟨21, 22, 8, 46, 8, 1, false⟩,
   ⟨22, 23, 8, 46, 8, 1, false⟩, ⟨23, 24, 8, 46, 8, 1, false⟩, ⟨24, 25, 8, 45, 8, 1, false⟩,
   ⟨25, 26, 8, 45, 8, 1, false⟩, ⟨26, 27, 8, 45, 8, 1, false⟩, ⟨27, 28, 8, 45, 8, 1, false⟩,
   ⟨28, 29, 8, 45, 8, 1, false⟩, ⟨29, 30, 8, 45, 8, 1, false⟩, ⟨30, 31, 8, 45, 8, 1, false⟩,
   ⟨31, 32, 8, 45, 8, 1, false⟩, ⟨32, 33, 8, 44, 8, 1, false⟩, ⟨33, 34, 8, 44, 9, 1, false⟩,
   ⟨34, 35, 8, 44, 9, 1, false⟩, ⟨35, 36, 8, 44, 9, 1, false⟩, ⟨36, 37, 8, 44, 9, 1, false⟩,
   ⟨37, 38, 8, 44, 9, 1, false⟩, ⟨38, 39, 8, 44, 8, 1, false⟩, ⟨39, 40, 8, 44, 8, 1, false⟩,
   ⟨40, 41, 8, 43, 8, 1, false⟩, ⟨41, 42, 8, 43, 8, 1, false⟩, ⟨42, 43, 8, 43, 7, 1, false⟩,
   ⟨43, 44, 8, 43, 7, 1, false⟩, ⟨22, 23, 4, 43, 11, 1, false⟩, ⟨23, 24, 4, 43, 9, 1, false⟩,
   ⟨24, 25, 4, 42, 8, 1, false⟩, ⟨25, 26, 4, 42, 7, 1, false⟩, ⟨26, 27, 4, 42, 7, 1, false⟩,
   ⟨27, 28, 4, 42, 7, 1, false⟩, ⟨28, 29, 4, 41, 6, 1, false⟩, ⟨29, 30, 4, 41, 6, 1, false⟩,
   ⟨30, 31, 4, 41, 6, 1, false⟩, ⟨31, 32, 4, 41, 6, 1, false⟩, ⟨32, 33, 4, 40, 6, 1, false⟩,
   ⟨33, 34, 4, 40, 5, 1, false⟩, ⟨34, 35, 4, 40, 5, 1, false⟩, ⟨35, 36, 4, 40, 5, 1, false⟩,
   ⟨36, 37, 4, 39, 5, 1, false⟩, ⟨37, 39, 4, 39, 8, 1, false⟩, ⟨39, 41, 4, 39, 7, 1, false⟩,
   ⟨41, 43, 4, 38, 7, 1, false⟩, ⟨43, 45, 4, 38, 6, 1, false⟩, ⟨45, 47, 4, 37, 6, 1, false⟩,
   ⟨47, 49, 4, 37, 6, 1, false⟩, ⟨49, 51, 4, 36, 6, 1, false⟩, ⟨51, 53, 4, 36, 5, 1, false⟩,
   ⟨53, 55, 4, 35, 5, 1, false⟩, ⟨55, 57, 4, 35, 5, 1, false⟩, ⟨57, 59, 4, 34, 5, 1, false⟩,
   ⟨59, 61, 4, 34, 5, 1, false⟩, ⟨61, 63, 4, 33, 5, 1, false⟩, ⟨63, 65, 4, 33, 5, 1, false⟩,
   ⟨65, 67, 4, 32, 5, 1, false⟩, ⟨67, 69, 4, 32, 6, 0, false⟩, ⟨69, 71, 4, 31, 6, 0, false⟩]
def pcp100_od1_s0_boxes_c1 : List OddFastBox :=
  [⟨71, 73, 4, 31, 5, 0, false⟩, ⟨73, 77, 4, 30, 8, 1, false⟩, ⟨77, 81, 4, 29, 6, 1, false⟩,
   ⟨81, 85, 4, 28, 6, 1, false⟩, ⟨85, 89, 4, 27, 6, 0, false⟩, ⟨89, 93, 4, 26, 6, 0, false⟩,
   ⟨93, 97, 4, 25, 5, 0, false⟩, ⟨97, 101, 4, 24, 5, 0, false⟩, ⟨101, 105, 4, 23, 5, 0, false⟩,
   ⟨105, 109, 4, 22, 5, 0, false⟩, ⟨109, 113, 4, 21, 4, 0, false⟩, ⟨113, 117, 4, 20, 4, 0, false⟩,
   ⟨117, 121, 4, 19, 4, 0, false⟩, ⟨121, 125, 4, 18, 4, 0, false⟩, ⟨125, 133, 4, 17, 7, 1, false⟩,
   ⟨133, 141, 4, 15, 6, 0, false⟩, ⟨141, 149, 4, 13, 5, 0, false⟩, ⟨149, 157, 4, 11, 5, 0, false⟩,
   ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 4, 0, false⟩, ⟨173, 181, 4, 5, 4, 0, false⟩,
   ⟨181, 192, 4, 3, 3, 0, false⟩]
def pcp100_od1_s0_boxes : List OddFastBox :=
  pcp100_od1_s0_boxes_c0 ++ pcp100_od1_s0_boxes_c1
private theorem pcp100_od1_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 1 48 1 192 4
      71 4 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 1 48 1 192 4
      16 8 (pcp100_od1_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_59 <|
  hr
private theorem pcp100_od1_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 1 48 1 192 4
      71 4 pcp100_od1_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp100_od1_s0_81 <|
  checkOddSegFast_nil (by decide)
theorem pcp100_od1_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp100_pPos pcp100_pNeg pcp100_pPosCol pcp100_pNegCol
      1024 1027 2580 2600 2000 1 48 1 192 4
      16 8 pcp100_od1_s0_boxes = true :=
  pcp100_od1_s0_ok_s0 <|
  pcp100_od1_s0_ok_last

theorem pcp100_od1_s0 :
    OnRect 1024 1027 2580 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp100_alpha 48 1 1
        16 8 192 4) :=
  pcp100_oddSeg 1 16 8 (by decide) 192 4 (by decide)
    pcp100_od1_s0_boxes rfl pcp100_od1_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
