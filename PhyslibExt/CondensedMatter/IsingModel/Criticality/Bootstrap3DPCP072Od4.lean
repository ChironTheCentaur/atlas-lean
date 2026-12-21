/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP072Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[67/50,27/20]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp072_od4_s0_0 :
    pcp072_odBoxOk 4
      ⟨80, 81, 16, 43, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_1 :
    pcp072_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_2 :
    pcp072_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_3 :
    pcp072_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_4 :
    pcp072_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_5 :
    pcp072_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_6 :
    pcp072_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_7 :
    pcp072_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_8 :
    pcp072_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_9 :
    pcp072_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_10 :
    pcp072_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_11 :
    pcp072_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_12 :
    pcp072_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_13 :
    pcp072_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_14 :
    pcp072_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_15 :
    pcp072_odBoxOk 4
      ⟨185, 186, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_16 :
    pcp072_odBoxOk 4
      ⟨372, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_17 :
    pcp072_odBoxOk 4
      ⟨746, 747, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_18 :
    pcp072_odBoxOk 4
      ⟨747, 748, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s0_19 :
    pcp072_odBoxOk 4
      ⟨5984, 5985, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp072_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 14, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 11, 1, false⟩,
   ⟨89, 90, 16, 43, 12, 1, false⟩, ⟨180, 181, 32, 43, 10, 1, false⟩,
   ⟨181, 182, 32, 43, 10, 1, false⟩, ⟨182, 183, 32, 43, 10, 1, false⟩,
   ⟨183, 184, 32, 43, 11, 1, false⟩, ⟨184, 185, 32, 43, 11, 1, false⟩,
   ⟨185, 186, 32, 43, 13, 1, false⟩, ⟨372, 373, 64, 43, 12, 1, false⟩,
   ⟨746, 747, 128, 43, 12, 1, false⟩, ⟨747, 748, 128, 43, 15, 1, false⟩,
   ⟨5984, 5985, 1024, 49, 15, 1, false⟩]
theorem pcp072_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 4 48 1 5985 1024 80 16 pcp072_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp072_od4_s0 :
    OnRect 2585 2592 6700 6750 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 4
        80 16 5985 1024) :=
  pcp072_oddSeg 4 80 16 (by decide) 5985 1024 (by decide)
    pcp072_od4_s0_boxes rfl pcp072_od4_s0_ok

theorem pcp072_od4_s1_0 :
    pcp072_odBoxOk 4
      ⟨6561, 6563, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_1 :
    pcp072_odBoxOk 4
      ⟨6563, 6567, 1024, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_2 :
    pcp072_odBoxOk 4
      ⟨6567, 6575, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_3 :
    pcp072_odBoxOk 4
      ⟨6575, 6591, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_4 :
    pcp072_odBoxOk 4
      ⟨6591, 6623, 1024, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_5 :
    pcp072_odBoxOk 4
      ⟨6623, 6655, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_6 :
    pcp072_odBoxOk 4
      ⟨6655, 6687, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_7 :
    pcp072_odBoxOk 4
      ⟨6687, 6719, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_8 :
    pcp072_odBoxOk 4
      ⟨6719, 6751, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_9 :
    pcp072_odBoxOk 4
      ⟨6751, 6783, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_10 :
    pcp072_odBoxOk 4
      ⟨6783, 6847, 1024, 42, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_11 :
    pcp072_odBoxOk 4
      ⟨6847, 6911, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_12 :
    pcp072_odBoxOk 4
      ⟨6911, 6975, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_13 :
    pcp072_odBoxOk 4
      ⟨6975, 7039, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_14 :
    pcp072_odBoxOk 4
      ⟨7039, 7103, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_15 :
    pcp072_odBoxOk 4
      ⟨7103, 7167, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_16 :
    pcp072_odBoxOk 4
      ⟨7167, 7231, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_17 :
    pcp072_odBoxOk 4
      ⟨7231, 7295, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_18 :
    pcp072_odBoxOk 4
      ⟨7295, 7359, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_19 :
    pcp072_odBoxOk 4
      ⟨7359, 7423, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_20 :
    pcp072_odBoxOk 4
      ⟨7423, 7487, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_21 :
    pcp072_odBoxOk 4
      ⟨7487, 7551, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_22 :
    pcp072_odBoxOk 4
      ⟨7551, 7615, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_23 :
    pcp072_odBoxOk 4
      ⟨7615, 7679, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_24 :
    pcp072_odBoxOk 4
      ⟨7679, 7743, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_25 :
    pcp072_odBoxOk 4
      ⟨7743, 7807, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_26 :
    pcp072_odBoxOk 4
      ⟨7807, 7871, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_27 :
    pcp072_odBoxOk 4
      ⟨7871, 7999, 1024, 41, 12, 2, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_28 :
    pcp072_odBoxOk 4
      ⟨7999, 8127, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_29 :
    pcp072_odBoxOk 4
      ⟨8127, 8255, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_30 :
    pcp072_odBoxOk 4
      ⟨8255, 8383, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_31 :
    pcp072_odBoxOk 4
      ⟨8383, 8511, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_32 :
    pcp072_odBoxOk 4
      ⟨8511, 8639, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_33 :
    pcp072_odBoxOk 4
      ⟨8639, 8767, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_34 :
    pcp072_odBoxOk 4
      ⟨8767, 8895, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_35 :
    pcp072_odBoxOk 4
      ⟨8895, 9023, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_36 :
    pcp072_odBoxOk 4
      ⟨9023, 9151, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_37 :
    pcp072_odBoxOk 4
      ⟨9151, 9279, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_38 :
    pcp072_odBoxOk 4
      ⟨9279, 9407, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_39 :
    pcp072_odBoxOk 4
      ⟨9407, 9535, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_40 :
    pcp072_odBoxOk 4
      ⟨9535, 9663, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_41 :
    pcp072_odBoxOk 4
      ⟨9663, 9791, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_42 :
    pcp072_odBoxOk 4
      ⟨9791, 9919, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_43 :
    pcp072_odBoxOk 4
      ⟨9919, 10047, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_44 :
    pcp072_odBoxOk 4
      ⟨10047, 10175, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_45 :
    pcp072_odBoxOk 4
      ⟨10175, 10303, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_46 :
    pcp072_odBoxOk 4
      ⟨10303, 10431, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_47 :
    pcp072_odBoxOk 4
      ⟨10431, 10559, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_48 :
    pcp072_odBoxOk 4
      ⟨10559, 10687, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_49 :
    pcp072_odBoxOk 4
      ⟨10687, 10815, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_50 :
    pcp072_odBoxOk 4
      ⟨10815, 10943, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_51 :
    pcp072_odBoxOk 4
      ⟨10943, 11071, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_52 :
    pcp072_odBoxOk 4
      ⟨11071, 11199, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_53 :
    pcp072_odBoxOk 4
      ⟨11199, 11327, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_54 :
    pcp072_odBoxOk 4
      ⟨11327, 11455, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_55 :
    pcp072_odBoxOk 4
      ⟨11455, 11583, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_56 :
    pcp072_odBoxOk 4
      ⟨11583, 11711, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_57 :
    pcp072_odBoxOk 4
      ⟨11711, 11839, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_58 :
    pcp072_odBoxOk 4
      ⟨11839, 11967, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_59 :
    pcp072_odBoxOk 4
      ⟨11967, 12095, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_60 :
    pcp072_odBoxOk 4
      ⟨12095, 12223, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_61 :
    pcp072_odBoxOk 4
      ⟨12223, 12351, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_62 :
    pcp072_odBoxOk 4
      ⟨12351, 12479, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_63 :
    pcp072_odBoxOk 4
      ⟨12479, 12607, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_64 :
    pcp072_odBoxOk 4
      ⟨12607, 12735, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_65 :
    pcp072_odBoxOk 4
      ⟨12735, 12863, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_66 :
    pcp072_odBoxOk 4
      ⟨12863, 13119, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_67 :
    pcp072_odBoxOk 4
      ⟨13119, 13375, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_68 :
    pcp072_odBoxOk 4
      ⟨13375, 13631, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_69 :
    pcp072_odBoxOk 4
      ⟨13631, 13887, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_70 :
    pcp072_odBoxOk 4
      ⟨13887, 14143, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_71 :
    pcp072_odBoxOk 4
      ⟨14143, 14399, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_72 :
    pcp072_odBoxOk 4
      ⟨14399, 14655, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_73 :
    pcp072_odBoxOk 4
      ⟨14655, 14911, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_74 :
    pcp072_odBoxOk 4
      ⟨14911, 15167, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_75 :
    pcp072_odBoxOk 4
      ⟨15167, 15423, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_76 :
    pcp072_odBoxOk 4
      ⟨15423, 15679, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_77 :
    pcp072_odBoxOk 4
      ⟨15679, 15935, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_78 :
    pcp072_odBoxOk 4
      ⟨15935, 16191, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_79 :
    pcp072_odBoxOk 4
      ⟨16191, 16447, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_80 :
    pcp072_odBoxOk 4
      ⟨16447, 16703, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_81 :
    pcp072_odBoxOk 4
      ⟨16703, 16959, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_82 :
    pcp072_odBoxOk 4
      ⟨16959, 17215, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_83 :
    pcp072_odBoxOk 4
      ⟨17215, 17727, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_84 :
    pcp072_odBoxOk 4
      ⟨17727, 18239, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_85 :
    pcp072_odBoxOk 4
      ⟨18239, 18751, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_86 :
    pcp072_odBoxOk 4
      ⟨18751, 19263, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_87 :
    pcp072_odBoxOk 4
      ⟨19263, 19775, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_88 :
    pcp072_odBoxOk 4
      ⟨19775, 20287, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_89 :
    pcp072_odBoxOk 4
      ⟨20287, 20799, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_90 :
    pcp072_odBoxOk 4
      ⟨20799, 21311, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_91 :
    pcp072_odBoxOk 4
      ⟨21311, 21823, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_92 :
    pcp072_odBoxOk 4
      ⟨21823, 22335, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_93 :
    pcp072_odBoxOk 4
      ⟨22335, 22847, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_94 :
    pcp072_odBoxOk 4
      ⟨22847, 23359, 1024, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_95 :
    pcp072_odBoxOk 4
      ⟨23359, 23871, 1024, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_96 :
    pcp072_odBoxOk 4
      ⟨23871, 24383, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_97 :
    pcp072_odBoxOk 4
      ⟨24383, 24895, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_98 :
    pcp072_odBoxOk 4
      ⟨24895, 25919, 1024, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_99 :
    pcp072_odBoxOk 4
      ⟨25919, 26943, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_100 :
    pcp072_odBoxOk 4
      ⟨26943, 27967, 1024, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_101 :
    pcp072_odBoxOk 4
      ⟨27967, 28991, 1024, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_102 :
    pcp072_odBoxOk 4
      ⟨28991, 30015, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_103 :
    pcp072_odBoxOk 4
      ⟨30015, 31039, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_104 :
    pcp072_odBoxOk 4
      ⟨31039, 32063, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_105 :
    pcp072_odBoxOk 4
      ⟨32063, 33087, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_106 :
    pcp072_odBoxOk 4
      ⟨33087, 34111, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_107 :
    pcp072_odBoxOk 4
      ⟨34111, 35135, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_108 :
    pcp072_odBoxOk 4
      ⟨35135, 36159, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_109 :
    pcp072_odBoxOk 4
      ⟨36159, 37183, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_110 :
    pcp072_odBoxOk 4
      ⟨37183, 38207, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_111 :
    pcp072_odBoxOk 4
      ⟨38207, 39231, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_112 :
    pcp072_odBoxOk 4
      ⟨39231, 41279, 1024, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_113 :
    pcp072_odBoxOk 4
      ⟨41279, 43327, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_114 :
    pcp072_odBoxOk 4
      ⟨43327, 45375, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_115 :
    pcp072_odBoxOk 4
      ⟨90750, 94527, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp072_od4_s1_116 :
    pcp072_odBoxOk 4
      ⟨94527, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp072_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6561, 6563, 1024, 48, 13, 1, false⟩, ⟨6563, 6567, 1024, 48, 12, 1, false⟩,
   ⟨6567, 6575, 1024, 42, 12, 1, false⟩, ⟨6575, 6591, 1024, 42, 12, 1, false⟩,
   ⟨6591, 6623, 1024, 42, 14, 2, false⟩, ⟨6623, 6655, 1024, 42, 11, 1, false⟩,
   ⟨6655, 6687, 1024, 42, 10, 1, false⟩, ⟨6687, 6719, 1024, 42, 10, 1, false⟩,
   ⟨6719, 6751, 1024, 42, 9, 1, false⟩, ⟨6751, 6783, 1024, 42, 9, 1, false⟩,
   ⟨6783, 6847, 1024, 42, 17, 1, false⟩, ⟨6847, 6911, 1024, 42, 10, 1, false⟩,
   ⟨6911, 6975, 1024, 42, 9, 1, false⟩, ⟨6975, 7039, 1024, 42, 9, 1, false⟩,
   ⟨7039, 7103, 1024, 42, 9, 1, false⟩, ⟨7103, 7167, 1024, 42, 9, 1, false⟩,
   ⟨7167, 7231, 1024, 42, 9, 1, false⟩, ⟨7231, 7295, 1024, 41, 9, 1, false⟩,
   ⟨7295, 7359, 1024, 41, 8, 1, false⟩, ⟨7359, 7423, 1024, 41, 8, 1, false⟩,
   ⟨7423, 7487, 1024, 41, 8, 1, false⟩, ⟨7487, 7551, 1024, 41, 7, 1, false⟩,
   ⟨7551, 7615, 1024, 41, 7, 1, false⟩, ⟨7615, 7679, 1024, 41, 7, 1, false⟩,
   ⟨7679, 7743, 1024, 41, 7, 1, false⟩, ⟨7743, 7807, 1024, 41, 7, 1, false⟩,
   ⟨7807, 7871, 1024, 41, 7, 1, false⟩, ⟨7871, 7999, 1024, 41, 12, 2, false⟩,
   ⟨7999, 8127, 1024, 41, 9, 1, false⟩, ⟨8127, 8255, 1024, 41, 9, 1, false⟩,
   ⟨8255, 8383, 1024, 40, 9, 1, false⟩, ⟨8383, 8511, 1024, 40, 9, 1, false⟩,
   ⟨8511, 8639, 1024, 40, 8, 1, false⟩, ⟨8639, 8767, 1024, 40, 8, 1, false⟩,
   ⟨8767, 8895, 1024, 40, 8, 1, false⟩, ⟨8895, 9023, 1024, 40, 7, 1, false⟩,
   ⟨9023, 9151, 1024, 40, 7, 1, false⟩, ⟨9151, 9279, 1024, 40, 7, 1, false⟩,
   ⟨9279, 9407, 1024, 39, 7, 1, false⟩, ⟨9407, 9535, 1024, 39, 7, 1, false⟩,
   ⟨9535, 9663, 1024, 39, 7, 1, false⟩, ⟨9663, 9791, 1024, 39, 7, 1, false⟩,
   ⟨9791, 9919, 1024, 39, 7, 1, false⟩, ⟨9919, 10047, 1024, 39, 7, 1, false⟩,
   ⟨10047, 10175, 1024, 39, 7, 1, false⟩, ⟨10175, 10303, 1024, 39, 7, 1, false⟩,
   ⟨10303, 10431, 1024, 38, 7, 1, false⟩, ⟨10431, 10559, 1024, 38, 7, 1, false⟩,
   ⟨10559, 10687, 1024, 38, 7, 1, false⟩, ⟨10687, 10815, 1024, 38, 7, 1, false⟩,
   ⟨10815, 10943, 1024, 38, 7, 1, false⟩, ⟨10943, 11071, 1024, 38, 7, 1, false⟩,
   ⟨11071, 11199, 1024, 38, 7, 1, false⟩, ⟨11199, 11327, 1024, 38, 7, 1, false⟩,
   ⟨11327, 11455, 1024, 37, 7, 1, false⟩, ⟨11455, 11583, 1024, 37, 6, 1, false⟩,
   ⟨11583, 11711, 1024, 37, 6, 1, false⟩, ⟨11711, 11839, 1024, 37, 6, 1, false⟩,
   ⟨11839, 11967, 1024, 37, 6, 1, false⟩, ⟨11967, 12095, 1024, 37, 6, 1, false⟩]
def pcp072_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨12095, 12223, 1024, 37, 5, 1, false⟩, ⟨12223, 12351, 1024, 37, 5, 1, false⟩,
   ⟨12351, 12479, 1024, 36, 5, 1, false⟩, ⟨12479, 12607, 1024, 36, 5, 1, false⟩,
   ⟨12607, 12735, 1024, 36, 5, 1, false⟩, ⟨12735, 12863, 1024, 36, 5, 1, false⟩,
   ⟨12863, 13119, 1024, 36, 8, 1, false⟩, ⟨13119, 13375, 1024, 36, 7, 1, false⟩,
   ⟨13375, 13631, 1024, 35, 7, 1, false⟩, ⟨13631, 13887, 1024, 35, 7, 1, false⟩,
   ⟨13887, 14143, 1024, 35, 6, 1, false⟩, ⟨14143, 14399, 1024, 35, 5, 1, false⟩,
   ⟨14399, 14655, 1024, 34, 5, 1, false⟩, ⟨14655, 14911, 1024, 34, 5, 1, false⟩,
   ⟨14911, 15167, 1024, 34, 5, 1, false⟩, ⟨15167, 15423, 1024, 34, 5, 1, false⟩,
   ⟨15423, 15679, 1024, 33, 5, 1, false⟩, ⟨15679, 15935, 1024, 33, 5, 1, false⟩,
   ⟨15935, 16191, 1024, 33, 5, 1, false⟩, ⟨16191, 16447, 1024, 33, 5, 1, false⟩,
   ⟨16447, 16703, 1024, 32, 5, 1, false⟩, ⟨16703, 16959, 1024, 32, 5, 1, false⟩,
   ⟨16959, 17215, 1024, 32, 5, 1, false⟩, ⟨17215, 17727, 1024, 32, 7, 1, false⟩,
   ⟨17727, 18239, 1024, 31, 6, 1, false⟩, ⟨18239, 18751, 1024, 31, 5, 1, false⟩,
   ⟨18751, 19263, 1024, 30, 5, 1, false⟩, ⟨19263, 19775, 1024, 30, 5, 1, false⟩,
   ⟨19775, 20287, 1024, 29, 5, 1, false⟩, ⟨20287, 20799, 1024, 29, 5, 1, false⟩,
   ⟨20799, 21311, 1024, 28, 5, 1, false⟩, ⟨21311, 21823, 1024, 28, 5, 1, false⟩,
   ⟨21823, 22335, 1024, 27, 5, 1, false⟩, ⟨22335, 22847, 1024, 27, 4, 1, false⟩,
   ⟨22847, 23359, 1024, 26, 4, 1, false⟩, ⟨23359, 23871, 1024, 26, 4, 1, false⟩,
   ⟨23871, 24383, 1024, 25, 5, 0, false⟩, ⟨24383, 24895, 1024, 25, 5, 0, false⟩,
   ⟨24895, 25919, 1024, 24, 6, 1, false⟩, ⟨25919, 26943, 1024, 23, 5, 1, false⟩,
   ⟨26943, 27967, 1024, 22, 5, 1, false⟩, ⟨27967, 28991, 1024, 21, 7, 0, false⟩,
   ⟨28991, 30015, 1024, 20, 5, 0, false⟩, ⟨30015, 31039, 1024, 19, 5, 0, false⟩,
   ⟨31039, 32063, 1024, 18, 5, 0, false⟩, ⟨32063, 33087, 1024, 17, 5, 0, false⟩,
   ⟨33087, 34111, 1024, 16, 5, 0, false⟩, ⟨34111, 35135, 1024, 15, 4, 0, false⟩,
   ⟨35135, 36159, 1024, 14, 4, 0, false⟩, ⟨36159, 37183, 1024, 13, 4, 0, false⟩,
   ⟨37183, 38207, 1024, 12, 4, 0, false⟩, ⟨38207, 39231, 1024, 11, 4, 0, false⟩,
   ⟨39231, 41279, 1024, 10, 7, 1, false⟩, ⟨41279, 43327, 1024, 8, 6, 0, false⟩,
   ⟨43327, 45375, 1024, 6, 5, 0, false⟩, ⟨90750, 94527, 2048, 4, 3, 0, false⟩,
   ⟨94527, 98304, 2048, 2, 2, 0, false⟩]
def pcp072_od4_s1_boxes : List OddFastBox :=
  pcp072_od4_s1_boxes_c0 ++ pcp072_od4_s1_boxes_c1
private theorem pcp072_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 4 48 1 98304 2048
      12095 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 4 48 1 98304 2048
      6561 1024 (pcp072_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_59 <|
  hr
private theorem pcp072_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 4 48 1 98304 2048
      12095 1024 pcp072_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp072_od4_s1_116 <|
  checkOddSegFast_nil (by decide)
theorem pcp072_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp072_pPos pcp072_pNeg pcp072_pPosCol pcp072_pNegCol
      2585 2592 6700 6750 5000 4 48 1 98304 2048
      6561 1024 pcp072_od4_s1_boxes = true :=
  pcp072_od4_s1_ok_s0 <|
  pcp072_od4_s1_ok_last

theorem pcp072_od4_s1 :
    OnRect 2585 2592 6700 6750 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp072_alpha 48 1 4
        6561 1024 98304 2048) :=
  pcp072_oddSeg 4 6561 1024 (by decide) 98304 2048 (by decide)
    pcp072_od4_s1_boxes rfl pcp072_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
