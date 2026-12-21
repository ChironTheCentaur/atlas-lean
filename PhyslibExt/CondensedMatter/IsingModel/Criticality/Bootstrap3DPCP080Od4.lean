/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP080Core

/-!
# Parent Odd Continuum Chunk 4 for `[509/1000,1021/2000]x[527/400,531/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp080_od4_s0_0 :
    pcp080_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_1 :
    pcp080_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_2 :
    pcp080_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_3 :
    pcp080_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_4 :
    pcp080_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_5 :
    pcp080_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_6 :
    pcp080_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_7 :
    pcp080_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_8 :
    pcp080_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_9 :
    pcp080_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_10 :
    pcp080_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_11 :
    pcp080_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_12 :
    pcp080_odBoxOk 4
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_13 :
    pcp080_odBoxOk 4
      ⟨379, 380, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_14 :
    pcp080_odBoxOk 4
      ⟨760, 761, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_15 :
    pcp080_odBoxOk 4
      ⟨761, 762, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s0_16 :
    pcp080_odBoxOk 4
      ⟨6096, 6097, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
def pcp080_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 12, 1, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨378, 379, 64, 43, 11, 1, false⟩,
   ⟨379, 380, 64, 43, 12, 1, false⟩, ⟨760, 761, 128, 43, 12, 1, false⟩,
   ⟨761, 762, 128, 43, 15, 1, false⟩, ⟨6096, 6097, 1024, 49, 16, 1, false⟩]
theorem pcp080_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 4 48 1 6097 1024 40 8 pcp080_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp080_od4_s0 :
    OnRect 1018 1021 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp080_alpha 48 1 4
        40 8 6097 1024) :=
  pcp080_oddSeg 4 40 8 (by decide) 6097 1024 (by decide)
    pcp080_od4_s0_boxes rfl pcp080_od4_s0_ok

theorem pcp080_od4_s1_0 :
    pcp080_odBoxOk 4
      ⟨6337, 6339, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_1 :
    pcp080_odBoxOk 4
      ⟨6339, 6343, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_2 :
    pcp080_odBoxOk 4
      ⟨6343, 6351, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_3 :
    pcp080_odBoxOk 4
      ⟨6351, 6367, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_4 :
    pcp080_odBoxOk 4
      ⟨6367, 6399, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_5 :
    pcp080_odBoxOk 4
      ⟨6399, 6431, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_6 :
    pcp080_odBoxOk 4
      ⟨6431, 6495, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_7 :
    pcp080_odBoxOk 4
      ⟨6495, 6559, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_8 :
    pcp080_odBoxOk 4
      ⟨6559, 6623, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_9 :
    pcp080_odBoxOk 4
      ⟨6623, 6687, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_10 :
    pcp080_odBoxOk 4
      ⟨6687, 6751, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_11 :
    pcp080_odBoxOk 4
      ⟨6751, 6815, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_12 :
    pcp080_odBoxOk 4
      ⟨6815, 6943, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_13 :
    pcp080_odBoxOk 4
      ⟨6943, 7071, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_14 :
    pcp080_odBoxOk 4
      ⟨7071, 7199, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_15 :
    pcp080_odBoxOk 4
      ⟨7199, 7327, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_16 :
    pcp080_odBoxOk 4
      ⟨7327, 7455, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_17 :
    pcp080_odBoxOk 4
      ⟨7455, 7583, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_18 :
    pcp080_odBoxOk 4
      ⟨7583, 7711, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_19 :
    pcp080_odBoxOk 4
      ⟨7711, 7839, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_20 :
    pcp080_odBoxOk 4
      ⟨7839, 7967, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_21 :
    pcp080_odBoxOk 4
      ⟨7967, 8095, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_22 :
    pcp080_odBoxOk 4
      ⟨8095, 8223, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_23 :
    pcp080_odBoxOk 4
      ⟨8223, 8479, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_24 :
    pcp080_odBoxOk 4
      ⟨8479, 8735, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_25 :
    pcp080_odBoxOk 4
      ⟨8735, 8991, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_26 :
    pcp080_odBoxOk 4
      ⟨8991, 9247, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_27 :
    pcp080_odBoxOk 4
      ⟨9247, 9503, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_28 :
    pcp080_odBoxOk 4
      ⟨9503, 9759, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_29 :
    pcp080_odBoxOk 4
      ⟨9759, 10015, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_30 :
    pcp080_odBoxOk 4
      ⟨10015, 10271, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_31 :
    pcp080_odBoxOk 4
      ⟨10271, 10527, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_32 :
    pcp080_odBoxOk 4
      ⟨10527, 10783, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_33 :
    pcp080_odBoxOk 4
      ⟨10783, 11039, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_34 :
    pcp080_odBoxOk 4
      ⟨11039, 11295, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_35 :
    pcp080_odBoxOk 4
      ⟨11295, 11551, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_36 :
    pcp080_odBoxOk 4
      ⟨11551, 11807, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_37 :
    pcp080_odBoxOk 4
      ⟨11807, 12063, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_38 :
    pcp080_odBoxOk 4
      ⟨12063, 12319, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_39 :
    pcp080_odBoxOk 4
      ⟨12319, 12575, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_40 :
    pcp080_odBoxOk 4
      ⟨12575, 12831, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_41 :
    pcp080_odBoxOk 4
      ⟨12831, 13087, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_42 :
    pcp080_odBoxOk 4
      ⟨13087, 13343, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_43 :
    pcp080_odBoxOk 4
      ⟨13343, 13599, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_44 :
    pcp080_odBoxOk 4
      ⟨13599, 13855, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_45 :
    pcp080_odBoxOk 4
      ⟨13855, 14367, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_46 :
    pcp080_odBoxOk 4
      ⟨14367, 14879, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_47 :
    pcp080_odBoxOk 4
      ⟨14879, 15391, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_48 :
    pcp080_odBoxOk 4
      ⟨15391, 15903, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_49 :
    pcp080_odBoxOk 4
      ⟨15903, 16415, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_50 :
    pcp080_odBoxOk 4
      ⟨16415, 16927, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_51 :
    pcp080_odBoxOk 4
      ⟨16927, 17439, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_52 :
    pcp080_odBoxOk 4
      ⟨17439, 17951, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_53 :
    pcp080_odBoxOk 4
      ⟨17951, 18463, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_54 :
    pcp080_odBoxOk 4
      ⟨18463, 18975, 1024, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_55 :
    pcp080_odBoxOk 4
      ⟨18975, 19999, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_56 :
    pcp080_odBoxOk 4
      ⟨19999, 21023, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_57 :
    pcp080_odBoxOk 4
      ⟨21023, 22047, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_58 :
    pcp080_odBoxOk 4
      ⟨22047, 23071, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_59 :
    pcp080_odBoxOk 4
      ⟨23071, 24095, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_60 :
    pcp080_odBoxOk 4
      ⟨24095, 25119, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_61 :
    pcp080_odBoxOk 4
      ⟨25119, 26143, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_62 :
    pcp080_odBoxOk 4
      ⟨26143, 27167, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_63 :
    pcp080_odBoxOk 4
      ⟨27167, 28191, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_64 :
    pcp080_odBoxOk 4
      ⟨28191, 30239, 1024, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_65 :
    pcp080_odBoxOk 4
      ⟨30239, 32287, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_66 :
    pcp080_odBoxOk 4
      ⟨32287, 34335, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_67 :
    pcp080_odBoxOk 4
      ⟨34335, 36383, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_68 :
    pcp080_odBoxOk 4
      ⟨36383, 38431, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_69 :
    pcp080_odBoxOk 4
      ⟨38431, 40479, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_70 :
    pcp080_odBoxOk 4
      ⟨40479, 42527, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_71 :
    pcp080_odBoxOk 4
      ⟨42527, 44575, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_72 :
    pcp080_odBoxOk 4
      ⟨44575, 46623, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp080_od4_s1_73 :
    pcp080_odBoxOk 4
      ⟨46623, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp080_od4_s1_boxes : List OddFastBox :=
  [⟨6337, 6339, 1024, 48, 12, 1, false⟩, ⟨6339, 6343, 1024, 48, 12, 1, false⟩,
   ⟨6343, 6351, 1024, 42, 11, 1, false⟩, ⟨6351, 6367, 1024, 42, 11, 1, false⟩,
   ⟨6367, 6399, 1024, 42, 11, 1, false⟩, ⟨6399, 6431, 1024, 42, 10, 1, false⟩,
   ⟨6431, 6495, 1024, 42, 12, 1, false⟩, ⟨6495, 6559, 1024, 42, 10, 1, false⟩,
   ⟨6559, 6623, 1024, 42, 9, 1, false⟩, ⟨6623, 6687, 1024, 42, 9, 1, false⟩,
   ⟨6687, 6751, 1024, 42, 9, 1, false⟩, ⟨6751, 6815, 1024, 42, 8, 1, false⟩,
   ⟨6815, 6943, 1024, 42, 10, 1, false⟩, ⟨6943, 7071, 1024, 42, 9, 1, false⟩,
   ⟨7071, 7199, 1024, 42, 8, 1, false⟩, ⟨7199, 7327, 1024, 41, 8, 1, false⟩,
   ⟨7327, 7455, 1024, 41, 7, 1, false⟩, ⟨7455, 7583, 1024, 41, 7, 1, false⟩,
   ⟨7583, 7711, 1024, 41, 7, 1, false⟩, ⟨7711, 7839, 1024, 41, 7, 1, false⟩,
   ⟨7839, 7967, 1024, 41, 7, 1, false⟩, ⟨7967, 8095, 1024, 41, 7, 1, false⟩,
   ⟨8095, 8223, 1024, 41, 7, 1, false⟩, ⟨8223, 8479, 1024, 40, 10, 1, false⟩,
   ⟨8479, 8735, 1024, 40, 9, 1, false⟩, ⟨8735, 8991, 1024, 40, 8, 1, false⟩,
   ⟨8991, 9247, 1024, 40, 8, 1, false⟩, ⟨9247, 9503, 1024, 39, 7, 1, false⟩,
   ⟨9503, 9759, 1024, 39, 7, 1, false⟩, ⟨9759, 10015, 1024, 39, 7, 1, false⟩,
   ⟨10015, 10271, 1024, 39, 7, 1, false⟩, ⟨10271, 10527, 1024, 38, 7, 1, false⟩,
   ⟨10527, 10783, 1024, 38, 7, 1, false⟩, ⟨10783, 11039, 1024, 38, 7, 1, false⟩,
   ⟨11039, 11295, 1024, 38, 7, 1, false⟩, ⟨11295, 11551, 1024, 37, 6, 1, false⟩,
   ⟨11551, 11807, 1024, 37, 6, 1, false⟩, ⟨11807, 12063, 1024, 37, 6, 1, false⟩,
   ⟨12063, 12319, 1024, 37, 6, 1, false⟩, ⟨12319, 12575, 1024, 36, 6, 1, false⟩,
   ⟨12575, 12831, 1024, 36, 5, 1, false⟩, ⟨12831, 13087, 1024, 36, 5, 1, false⟩,
   ⟨13087, 13343, 1024, 36, 5, 1, false⟩, ⟨13343, 13599, 1024, 35, 5, 1, false⟩,
   ⟨13599, 13855, 1024, 35, 5, 1, false⟩, ⟨13855, 14367, 1024, 35, 7, 1, false⟩,
   ⟨14367, 14879, 1024, 34, 6, 1, false⟩, ⟨14879, 15391, 1024, 34, 6, 1, false⟩,
   ⟨15391, 15903, 1024, 33, 5, 1, false⟩, ⟨15903, 16415, 1024, 33, 5, 1, false⟩,
   ⟨16415, 16927, 1024, 32, 5, 1, false⟩, ⟨16927, 17439, 1024, 32, 5, 1, false⟩,
   ⟨17439, 17951, 1024, 31, 5, 1, false⟩, ⟨17951, 18463, 1024, 31, 5, 1, false⟩,
   ⟨18463, 18975, 1024, 30, 4, 1, false⟩, ⟨18975, 19999, 1024, 30, 6, 1, false⟩,
   ⟨19999, 21023, 1024, 29, 6, 1, false⟩, ⟨21023, 22047, 1024, 28, 5, 1, false⟩,
   ⟨22047, 23071, 1024, 27, 6, 0, false⟩, ⟨23071, 24095, 1024, 26, 5, 0, false⟩,
   ⟨24095, 25119, 1024, 25, 5, 0, false⟩, ⟨25119, 26143, 1024, 24, 5, 0, false⟩,
   ⟨26143, 27167, 1024, 23, 4, 0, false⟩, ⟨27167, 28191, 1024, 22, 4, 0, false⟩,
   ⟨28191, 30239, 1024, 21, 6, 1, false⟩, ⟨30239, 32287, 1024, 19, 6, 0, false⟩,
   ⟨32287, 34335, 1024, 17, 5, 0, false⟩, ⟨34335, 36383, 1024, 15, 5, 0, false⟩,
   ⟨36383, 38431, 1024, 13, 5, 0, false⟩, ⟨38431, 40479, 1024, 11, 4, 0, false⟩,
   ⟨40479, 42527, 1024, 9, 4, 0, false⟩, ⟨42527, 44575, 1024, 7, 4, 0, false⟩,
   ⟨44575, 46623, 1024, 5, 4, 0, false⟩, ⟨46623, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp080_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp080_pPos pcp080_pNeg pcp080_pPosCol pcp080_pNegCol
      1018 1021 2635 2655 2000 4 48 1 49152 1024 6337 1024 pcp080_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp080_od4_s1_73 <|
  checkOddSegFast_nil (by decide)

theorem pcp080_od4_s1 :
    OnRect 1018 1021 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp080_alpha 48 1 4
        6337 1024 49152 1024) :=
  pcp080_oddSeg 4 6337 1024 (by decide) 49152 1024 (by decide)
    pcp080_od4_s1_boxes rfl pcp080_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
