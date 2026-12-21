/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP095Core

/-!
# Parent Odd Continuum Chunk 4 for `[509/1000,1021/2000]x[517/400,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp095_od4_s0_0 :
    pcp095_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_1 :
    pcp095_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_2 :
    pcp095_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_3 :
    pcp095_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_4 :
    pcp095_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_5 :
    pcp095_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_6 :
    pcp095_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_7 :
    pcp095_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_8 :
    pcp095_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_9 :
    pcp095_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_10 :
    pcp095_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_11 :
    pcp095_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_12 :
    pcp095_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_13 :
    pcp095_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_14 :
    pcp095_odBoxOk 4
      ⟨382, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_15 :
    pcp095_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_16 :
    pcp095_odBoxOk 4
      ⟨384, 385, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_17 :
    pcp095_odBoxOk 4
      ⟨770, 771, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_18 :
    pcp095_odBoxOk 4
      ⟨1542, 1543, 256, 48, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s0_19 :
    pcp095_odBoxOk 4
      ⟨6172, 6173, 1024, 48, 16, 2, false⟩ = true := by
  decide +kernel
def pcp095_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 1, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 9, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 12, 1, false⟩, ⟨382, 383, 64, 43, 12, 1, false⟩,
   ⟨383, 384, 64, 43, 12, 1, false⟩, ⟨384, 385, 64, 42, 14, 1, false⟩,
   ⟨770, 771, 128, 42, 14, 1, false⟩, ⟨1542, 1543, 256, 48, 15, 2, false⟩,
   ⟨6172, 6173, 1024, 48, 16, 2, false⟩]
theorem pcp095_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp095_pPos pcp095_pNeg pcp095_pPosCol pcp095_pNegCol
      1018 1021 2585 2600 2000 4 48 1 6173 1024 40 8 pcp095_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp095_od4_s0 :
    OnRect 1018 1021 2585 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp095_alpha 48 1 4
        40 8 6173 1024) :=
  pcp095_oddSeg 4 40 8 (by decide) 6173 1024 (by decide)
    pcp095_od4_s0_boxes rfl pcp095_od4_s0_ok

theorem pcp095_od4_s1_0 :
    pcp095_odBoxOk 4
      ⟨6237, 6239, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_1 :
    pcp095_odBoxOk 4
      ⟨6239, 6243, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_2 :
    pcp095_odBoxOk 4
      ⟨6243, 6251, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_3 :
    pcp095_odBoxOk 4
      ⟨6251, 6267, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_4 :
    pcp095_odBoxOk 4
      ⟨6267, 6283, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_5 :
    pcp095_odBoxOk 4
      ⟨6283, 6315, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_6 :
    pcp095_odBoxOk 4
      ⟨6315, 6347, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_7 :
    pcp095_odBoxOk 4
      ⟨6347, 6379, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_8 :
    pcp095_odBoxOk 4
      ⟨6379, 6411, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_9 :
    pcp095_odBoxOk 4
      ⟨6411, 6475, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_10 :
    pcp095_odBoxOk 4
      ⟨6475, 6539, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_11 :
    pcp095_odBoxOk 4
      ⟨6539, 6603, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_12 :
    pcp095_odBoxOk 4
      ⟨6603, 6667, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_13 :
    pcp095_odBoxOk 4
      ⟨6667, 6731, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_14 :
    pcp095_odBoxOk 4
      ⟨6731, 6859, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_15 :
    pcp095_odBoxOk 4
      ⟨6859, 6987, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_16 :
    pcp095_odBoxOk 4
      ⟨6987, 7115, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_17 :
    pcp095_odBoxOk 4
      ⟨7115, 7243, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_18 :
    pcp095_odBoxOk 4
      ⟨7243, 7371, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_19 :
    pcp095_odBoxOk 4
      ⟨7371, 7499, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_20 :
    pcp095_odBoxOk 4
      ⟨7499, 7627, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_21 :
    pcp095_odBoxOk 4
      ⟨7627, 7755, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_22 :
    pcp095_odBoxOk 4
      ⟨7755, 7883, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_23 :
    pcp095_odBoxOk 4
      ⟨7883, 8011, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_24 :
    pcp095_odBoxOk 4
      ⟨8011, 8139, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_25 :
    pcp095_odBoxOk 4
      ⟨8139, 8267, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_26 :
    pcp095_odBoxOk 4
      ⟨8267, 8523, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_27 :
    pcp095_odBoxOk 4
      ⟨8523, 8779, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_28 :
    pcp095_odBoxOk 4
      ⟨8779, 9035, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_29 :
    pcp095_odBoxOk 4
      ⟨9035, 9291, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_30 :
    pcp095_odBoxOk 4
      ⟨9291, 9547, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_31 :
    pcp095_odBoxOk 4
      ⟨9547, 9803, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_32 :
    pcp095_odBoxOk 4
      ⟨9803, 10059, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_33 :
    pcp095_odBoxOk 4
      ⟨10059, 10315, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_34 :
    pcp095_odBoxOk 4
      ⟨10315, 10571, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_35 :
    pcp095_odBoxOk 4
      ⟨10571, 10827, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_36 :
    pcp095_odBoxOk 4
      ⟨10827, 11083, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_37 :
    pcp095_odBoxOk 4
      ⟨11083, 11339, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_38 :
    pcp095_odBoxOk 4
      ⟨11339, 11595, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_39 :
    pcp095_odBoxOk 4
      ⟨11595, 11851, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_40 :
    pcp095_odBoxOk 4
      ⟨11851, 12107, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_41 :
    pcp095_odBoxOk 4
      ⟨12107, 12363, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_42 :
    pcp095_odBoxOk 4
      ⟨12363, 12619, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_43 :
    pcp095_odBoxOk 4
      ⟨12619, 12875, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_44 :
    pcp095_odBoxOk 4
      ⟨12875, 13131, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_45 :
    pcp095_odBoxOk 4
      ⟨13131, 13387, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_46 :
    pcp095_odBoxOk 4
      ⟨13387, 13643, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_47 :
    pcp095_odBoxOk 4
      ⟨13643, 14155, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_48 :
    pcp095_odBoxOk 4
      ⟨14155, 14667, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_49 :
    pcp095_odBoxOk 4
      ⟨14667, 15179, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_50 :
    pcp095_odBoxOk 4
      ⟨15179, 15691, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_51 :
    pcp095_odBoxOk 4
      ⟨15691, 16203, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_52 :
    pcp095_odBoxOk 4
      ⟨16203, 16715, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_53 :
    pcp095_odBoxOk 4
      ⟨16715, 17227, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_54 :
    pcp095_odBoxOk 4
      ⟨17227, 17739, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_55 :
    pcp095_odBoxOk 4
      ⟨17739, 18251, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_56 :
    pcp095_odBoxOk 4
      ⟨18251, 18763, 1024, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_57 :
    pcp095_odBoxOk 4
      ⟨18763, 19787, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_58 :
    pcp095_odBoxOk 4
      ⟨19787, 20811, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_59 :
    pcp095_odBoxOk 4
      ⟨20811, 21835, 1024, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_60 :
    pcp095_odBoxOk 4
      ⟨21835, 22859, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_61 :
    pcp095_odBoxOk 4
      ⟨22859, 23883, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_62 :
    pcp095_odBoxOk 4
      ⟨23883, 24907, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_63 :
    pcp095_odBoxOk 4
      ⟨24907, 25931, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_64 :
    pcp095_odBoxOk 4
      ⟨25931, 26955, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_65 :
    pcp095_odBoxOk 4
      ⟨26955, 27979, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_66 :
    pcp095_odBoxOk 4
      ⟨27979, 30027, 1024, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_67 :
    pcp095_odBoxOk 4
      ⟨30027, 32075, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_68 :
    pcp095_odBoxOk 4
      ⟨32075, 34123, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_69 :
    pcp095_odBoxOk 4
      ⟨34123, 36171, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_70 :
    pcp095_odBoxOk 4
      ⟨36171, 38219, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_71 :
    pcp095_odBoxOk 4
      ⟨38219, 40267, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_72 :
    pcp095_odBoxOk 4
      ⟨40267, 42315, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_73 :
    pcp095_odBoxOk 4
      ⟨42315, 44363, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_74 :
    pcp095_odBoxOk 4
      ⟨44363, 46411, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od4_s1_75 :
    pcp095_odBoxOk 4
      ⟨46411, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp095_od4_s1_boxes : List OddFastBox :=
  [⟨6237, 6239, 1024, 48, 14, 1, false⟩, ⟨6239, 6243, 1024, 48, 13, 1, false⟩,
   ⟨6243, 6251, 1024, 42, 13, 1, false⟩, ⟨6251, 6267, 1024, 42, 13, 1, false⟩,
   ⟨6267, 6283, 1024, 42, 12, 1, false⟩, ⟨6283, 6315, 1024, 42, 12, 1, false⟩,
   ⟨6315, 6347, 1024, 42, 11, 1, false⟩, ⟨6347, 6379, 1024, 42, 10, 1, false⟩,
   ⟨6379, 6411, 1024, 42, 10, 1, false⟩, ⟨6411, 6475, 1024, 42, 11, 1, false⟩,
   ⟨6475, 6539, 1024, 42, 10, 1, false⟩, ⟨6539, 6603, 1024, 42, 9, 1, false⟩,
   ⟨6603, 6667, 1024, 42, 9, 1, false⟩, ⟨6667, 6731, 1024, 42, 8, 1, false⟩,
   ⟨6731, 6859, 1024, 42, 11, 1, false⟩, ⟨6859, 6987, 1024, 42, 9, 1, false⟩,
   ⟨6987, 7115, 1024, 42, 8, 1, false⟩, ⟨7115, 7243, 1024, 42, 8, 1, false⟩,
   ⟨7243, 7371, 1024, 41, 8, 1, false⟩, ⟨7371, 7499, 1024, 41, 7, 1, false⟩,
   ⟨7499, 7627, 1024, 41, 7, 1, false⟩, ⟨7627, 7755, 1024, 41, 7, 1, false⟩,
   ⟨7755, 7883, 1024, 41, 7, 1, false⟩, ⟨7883, 8011, 1024, 41, 7, 1, false⟩,
   ⟨8011, 8139, 1024, 41, 7, 1, false⟩, ⟨8139, 8267, 1024, 41, 7, 1, false⟩,
   ⟨8267, 8523, 1024, 40, 9, 1, false⟩, ⟨8523, 8779, 1024, 40, 8, 1, false⟩,
   ⟨8779, 9035, 1024, 40, 8, 1, false⟩, ⟨9035, 9291, 1024, 40, 7, 1, false⟩,
   ⟨9291, 9547, 1024, 39, 7, 1, false⟩, ⟨9547, 9803, 1024, 39, 7, 1, false⟩,
   ⟨9803, 10059, 1024, 39, 7, 1, false⟩, ⟨10059, 10315, 1024, 39, 7, 1, false⟩,
   ⟨10315, 10571, 1024, 38, 7, 1, false⟩, ⟨10571, 10827, 1024, 38, 7, 1, false⟩,
   ⟨10827, 11083, 1024, 38, 7, 1, false⟩, ⟨11083, 11339, 1024, 38, 7, 1, false⟩,
   ⟨11339, 11595, 1024, 37, 6, 1, false⟩, ⟨11595, 11851, 1024, 37, 6, 1, false⟩,
   ⟨11851, 12107, 1024, 37, 6, 1, false⟩, ⟨12107, 12363, 1024, 37, 6, 1, false⟩,
   ⟨12363, 12619, 1024, 36, 6, 1, false⟩, ⟨12619, 12875, 1024, 36, 5, 1, false⟩,
   ⟨12875, 13131, 1024, 36, 5, 1, false⟩, ⟨13131, 13387, 1024, 36, 5, 1, false⟩,
   ⟨13387, 13643, 1024, 35, 5, 1, false⟩, ⟨13643, 14155, 1024, 35, 9, 1, false⟩,
   ⟨14155, 14667, 1024, 35, 7, 1, false⟩, ⟨14667, 15179, 1024, 34, 6, 1, false⟩,
   ⟨15179, 15691, 1024, 34, 6, 1, false⟩, ⟨15691, 16203, 1024, 33, 5, 1, false⟩,
   ⟨16203, 16715, 1024, 33, 5, 1, false⟩, ⟨16715, 17227, 1024, 32, 5, 1, false⟩,
   ⟨17227, 17739, 1024, 32, 5, 1, false⟩, ⟨17739, 18251, 1024, 31, 5, 1, false⟩,
   ⟨18251, 18763, 1024, 31, 7, 0, false⟩, ⟨18763, 19787, 1024, 30, 7, 1, false⟩,
   ⟨19787, 20811, 1024, 29, 6, 1, false⟩, ⟨20811, 21835, 1024, 28, 7, 0, false⟩,
   ⟨21835, 22859, 1024, 27, 5, 0, false⟩, ⟨22859, 23883, 1024, 26, 5, 0, false⟩,
   ⟨23883, 24907, 1024, 25, 5, 0, false⟩, ⟨24907, 25931, 1024, 24, 4, 0, false⟩,
   ⟨25931, 26955, 1024, 23, 4, 0, false⟩, ⟨26955, 27979, 1024, 22, 4, 0, false⟩,
   ⟨27979, 30027, 1024, 21, 6, 1, false⟩, ⟨30027, 32075, 1024, 19, 6, 0, false⟩,
   ⟨32075, 34123, 1024, 17, 5, 0, false⟩, ⟨34123, 36171, 1024, 15, 5, 0, false⟩,
   ⟨36171, 38219, 1024, 13, 5, 0, false⟩, ⟨38219, 40267, 1024, 11, 4, 0, false⟩,
   ⟨40267, 42315, 1024, 9, 4, 0, false⟩, ⟨42315, 44363, 1024, 7, 4, 0, false⟩,
   ⟨44363, 46411, 1024, 5, 4, 0, false⟩, ⟨46411, 49152, 1024, 3, 3, 0, false⟩]
theorem pcp095_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp095_pPos pcp095_pNeg pcp095_pPosCol pcp095_pNegCol
      1018 1021 2585 2600 2000 4 48 1 49152 1024 6237 1024 pcp095_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od4_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp095_od4_s1 :
    OnRect 1018 1021 2585 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp095_alpha 48 1 4
        6237 1024 49152 1024) :=
  pcp095_oddSeg 4 6237 1024 (by decide) 49152 1024 (by decide)
    pcp095_od4_s1_boxes rfl pcp095_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
