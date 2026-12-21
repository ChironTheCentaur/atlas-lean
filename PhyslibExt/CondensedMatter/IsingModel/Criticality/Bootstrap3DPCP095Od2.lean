/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP095Core

/-!
# Parent Odd Continuum Chunk 2 for `[509/1000,1021/2000]x[517/400,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp095_od2_s0_0 :
    pcp095_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_1 :
    pcp095_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_2 :
    pcp095_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_3 :
    pcp095_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_4 :
    pcp095_odBoxOk 2
      ⟨53, 54, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_5 :
    pcp095_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_6 :
    pcp095_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_7 :
    pcp095_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_8 :
    pcp095_odBoxOk 2
      ⟨111, 112, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_9 :
    pcp095_odBoxOk 2
      ⟨224, 225, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_10 :
    pcp095_odBoxOk 2
      ⟨450, 451, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_11 :
    pcp095_odBoxOk 2
      ⟨451, 452, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_12 :
    pcp095_odBoxOk 2
      ⟨452, 453, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_13 :
    pcp095_odBoxOk 2
      ⟨453, 454, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_14 :
    pcp095_odBoxOk 2
      ⟨908, 909, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_15 :
    pcp095_odBoxOk 2
      ⟨909, 910, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_16 :
    pcp095_odBoxOk 2
      ⟨910, 911, 256, 51, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_17 :
    pcp095_odBoxOk 2
      ⟨1822, 1823, 512, 51, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_18 :
    pcp095_odBoxOk 2
      ⟨1823, 1824, 512, 51, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s0_19 :
    pcp095_odBoxOk 2
      ⟨3648, 3649, 1024, 51, 17, 2, false⟩ = true := by
  decide +kernel
def pcp095_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 12, 1, true⟩, ⟨53, 54, 16, 45, 14, 1, true⟩, ⟨108, 109, 32, 45, 12, 1, true⟩,
   ⟨109, 110, 32, 45, 12, 1, true⟩, ⟨110, 111, 32, 45, 13, 1, true⟩,
   ⟨111, 112, 32, 45, 15, 1, true⟩, ⟨224, 225, 64, 45, 14, 1, false⟩,
   ⟨450, 451, 128, 45, 14, 1, false⟩, ⟨451, 452, 128, 45, 14, 1, false⟩,
   ⟨452, 453, 128, 45, 14, 1, false⟩, ⟨453, 454, 128, 45, 15, 1, false⟩,
   ⟨908, 909, 256, 51, 15, 1, false⟩, ⟨909, 910, 256, 51, 16, 1, false⟩,
   ⟨910, 911, 256, 51, 18, 1, false⟩, ⟨1822, 1823, 512, 51, 18, 1, false⟩,
   ⟨1823, 1824, 512, 51, 17, 2, false⟩, ⟨3648, 3649, 1024, 51, 17, 2, false⟩]
theorem pcp095_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp095_pPos pcp095_pNeg pcp095_pPosCol pcp095_pNegCol
      1018 1021 2585 2600 2000 2 48 1 3649 1024 24 8 pcp095_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp095_od2_s0 :
    OnRect 1018 1021 2585 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp095_alpha 48 1 2
        24 8 3649 1024) :=
  pcp095_oddSeg 2 24 8 (by decide) 3649 1024 (by decide)
    pcp095_od2_s0_boxes rfl pcp095_od2_s0_ok

theorem pcp095_od2_s1_0 :
    pcp095_odBoxOk 2
      ⟨4833, 4835, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_1 :
    pcp095_odBoxOk 2
      ⟨4835, 4839, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_2 :
    pcp095_odBoxOk 2
      ⟨4839, 4847, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_3 :
    pcp095_odBoxOk 2
      ⟨4847, 4863, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_4 :
    pcp095_odBoxOk 2
      ⟨4863, 4895, 1024, 44, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_5 :
    pcp095_odBoxOk 2
      ⟨4895, 4927, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_6 :
    pcp095_odBoxOk 2
      ⟨4927, 4959, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_7 :
    pcp095_odBoxOk 2
      ⟨4959, 4991, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_8 :
    pcp095_odBoxOk 2
      ⟨4991, 5023, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_9 :
    pcp095_odBoxOk 2
      ⟨5023, 5087, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_10 :
    pcp095_odBoxOk 2
      ⟨5087, 5151, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_11 :
    pcp095_odBoxOk 2
      ⟨5151, 5215, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_12 :
    pcp095_odBoxOk 2
      ⟨5215, 5279, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_13 :
    pcp095_odBoxOk 2
      ⟨5279, 5343, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_14 :
    pcp095_odBoxOk 2
      ⟨5343, 5407, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_15 :
    pcp095_odBoxOk 2
      ⟨5407, 5471, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_16 :
    pcp095_odBoxOk 2
      ⟨5471, 5535, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_17 :
    pcp095_odBoxOk 2
      ⟨5535, 5599, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_18 :
    pcp095_odBoxOk 2
      ⟨5599, 5663, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_19 :
    pcp095_odBoxOk 2
      ⟨5663, 5791, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_20 :
    pcp095_odBoxOk 2
      ⟨5791, 5919, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_21 :
    pcp095_odBoxOk 2
      ⟨5919, 6047, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_22 :
    pcp095_odBoxOk 2
      ⟨6047, 6175, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_23 :
    pcp095_odBoxOk 2
      ⟨6175, 6303, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_24 :
    pcp095_odBoxOk 2
      ⟨6303, 6431, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_25 :
    pcp095_odBoxOk 2
      ⟨6431, 6559, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_26 :
    pcp095_odBoxOk 2
      ⟨6559, 6687, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_27 :
    pcp095_odBoxOk 2
      ⟨6687, 6815, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_28 :
    pcp095_odBoxOk 2
      ⟨6815, 6943, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_29 :
    pcp095_odBoxOk 2
      ⟨6943, 7071, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_30 :
    pcp095_odBoxOk 2
      ⟨7071, 7199, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_31 :
    pcp095_odBoxOk 2
      ⟨7199, 7327, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_32 :
    pcp095_odBoxOk 2
      ⟨7327, 7455, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_33 :
    pcp095_odBoxOk 2
      ⟨7455, 7583, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_34 :
    pcp095_odBoxOk 2
      ⟨7583, 7711, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_35 :
    pcp095_odBoxOk 2
      ⟨7711, 7839, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_36 :
    pcp095_odBoxOk 2
      ⟨7839, 7967, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_37 :
    pcp095_odBoxOk 2
      ⟨7967, 8095, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_38 :
    pcp095_odBoxOk 2
      ⟨8095, 8223, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_39 :
    pcp095_odBoxOk 2
      ⟨8223, 8351, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_40 :
    pcp095_odBoxOk 2
      ⟨8351, 8479, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_41 :
    pcp095_odBoxOk 2
      ⟨8479, 8607, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_42 :
    pcp095_odBoxOk 2
      ⟨8607, 8735, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_43 :
    pcp095_odBoxOk 2
      ⟨8735, 8863, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_44 :
    pcp095_odBoxOk 2
      ⟨8863, 8991, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_45 :
    pcp095_odBoxOk 2
      ⟨8991, 9247, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_46 :
    pcp095_odBoxOk 2
      ⟨9247, 9503, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_47 :
    pcp095_odBoxOk 2
      ⟨9503, 9759, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_48 :
    pcp095_odBoxOk 2
      ⟨9759, 10015, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_49 :
    pcp095_odBoxOk 2
      ⟨10015, 10271, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_50 :
    pcp095_odBoxOk 2
      ⟨10271, 10527, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_51 :
    pcp095_odBoxOk 2
      ⟨10527, 10783, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_52 :
    pcp095_odBoxOk 2
      ⟨10783, 11039, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_53 :
    pcp095_odBoxOk 2
      ⟨11039, 11295, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_54 :
    pcp095_odBoxOk 2
      ⟨11295, 11551, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_55 :
    pcp095_odBoxOk 2
      ⟨11551, 11807, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_56 :
    pcp095_odBoxOk 2
      ⟨11807, 12063, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_57 :
    pcp095_odBoxOk 2
      ⟨12063, 12319, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_58 :
    pcp095_odBoxOk 2
      ⟨12319, 12575, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_59 :
    pcp095_odBoxOk 2
      ⟨12575, 12831, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_60 :
    pcp095_odBoxOk 2
      ⟨12831, 13087, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_61 :
    pcp095_odBoxOk 2
      ⟨13087, 13599, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_62 :
    pcp095_odBoxOk 2
      ⟨13599, 14111, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_63 :
    pcp095_odBoxOk 2
      ⟨14111, 14623, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_64 :
    pcp095_odBoxOk 2
      ⟨14623, 15135, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_65 :
    pcp095_odBoxOk 2
      ⟨15135, 15647, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_66 :
    pcp095_odBoxOk 2
      ⟨15647, 16159, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_67 :
    pcp095_odBoxOk 2
      ⟨16159, 16671, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_68 :
    pcp095_odBoxOk 2
      ⟨16671, 17183, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_69 :
    pcp095_odBoxOk 2
      ⟨17183, 17695, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_70 :
    pcp095_odBoxOk 2
      ⟨17695, 18207, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_71 :
    pcp095_odBoxOk 2
      ⟨18207, 19231, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_72 :
    pcp095_odBoxOk 2
      ⟨19231, 20255, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_73 :
    pcp095_odBoxOk 2
      ⟨20255, 21279, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_74 :
    pcp095_odBoxOk 2
      ⟨21279, 22303, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_75 :
    pcp095_odBoxOk 2
      ⟨22303, 23327, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_76 :
    pcp095_odBoxOk 2
      ⟨23327, 24351, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_77 :
    pcp095_odBoxOk 2
      ⟨24351, 25375, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_78 :
    pcp095_odBoxOk 2
      ⟨25375, 26399, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_79 :
    pcp095_odBoxOk 2
      ⟨26399, 27423, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_80 :
    pcp095_odBoxOk 2
      ⟨27423, 29471, 1024, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_81 :
    pcp095_odBoxOk 2
      ⟨29471, 31519, 1024, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_82 :
    pcp095_odBoxOk 2
      ⟨31519, 33567, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_83 :
    pcp095_odBoxOk 2
      ⟨33567, 35615, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_84 :
    pcp095_odBoxOk 2
      ⟨35615, 37663, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_85 :
    pcp095_odBoxOk 2
      ⟨37663, 39711, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_86 :
    pcp095_odBoxOk 2
      ⟨39711, 41759, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_87 :
    pcp095_odBoxOk 2
      ⟨41759, 43807, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_88 :
    pcp095_odBoxOk 2
      ⟨43807, 45855, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp095_od2_s1_89 :
    pcp095_odBoxOk 2
      ⟨45855, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp095_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨4833, 4835, 1024, 50, 16, 1, false⟩, ⟨4835, 4839, 1024, 50, 14, 1, false⟩,
   ⟨4839, 4847, 1024, 44, 14, 1, false⟩, ⟨4847, 4863, 1024, 44, 13, 1, false⟩,
   ⟨4863, 4895, 1024, 44, 14, 2, false⟩, ⟨4895, 4927, 1024, 44, 12, 1, false⟩,
   ⟨4927, 4959, 1024, 44, 11, 1, false⟩, ⟨4959, 4991, 1024, 44, 11, 1, false⟩,
   ⟨4991, 5023, 1024, 44, 11, 1, false⟩, ⟨5023, 5087, 1024, 44, 13, 1, false⟩,
   ⟨5087, 5151, 1024, 44, 11, 1, false⟩, ⟨5151, 5215, 1024, 43, 11, 1, false⟩,
   ⟨5215, 5279, 1024, 43, 10, 1, false⟩, ⟨5279, 5343, 1024, 43, 10, 1, false⟩,
   ⟨5343, 5407, 1024, 43, 9, 1, false⟩, ⟨5407, 5471, 1024, 43, 9, 1, false⟩,
   ⟨5471, 5535, 1024, 43, 9, 1, false⟩, ⟨5535, 5599, 1024, 43, 9, 1, false⟩,
   ⟨5599, 5663, 1024, 43, 9, 1, false⟩, ⟨5663, 5791, 1024, 43, 11, 1, false⟩,
   ⟨5791, 5919, 1024, 43, 10, 1, false⟩, ⟨5919, 6047, 1024, 43, 9, 1, false⟩,
   ⟨6047, 6175, 1024, 43, 9, 1, false⟩, ⟨6175, 6303, 1024, 42, 9, 1, false⟩,
   ⟨6303, 6431, 1024, 42, 8, 1, false⟩, ⟨6431, 6559, 1024, 42, 8, 1, false⟩,
   ⟨6559, 6687, 1024, 42, 8, 1, false⟩, ⟨6687, 6815, 1024, 42, 8, 1, false⟩,
   ⟨6815, 6943, 1024, 42, 7, 1, false⟩, ⟨6943, 7071, 1024, 42, 7, 1, false⟩,
   ⟨7071, 7199, 1024, 42, 7, 1, false⟩, ⟨7199, 7327, 1024, 41, 7, 1, false⟩,
   ⟨7327, 7455, 1024, 41, 7, 1, false⟩, ⟨7455, 7583, 1024, 41, 7, 1, false⟩,
   ⟨7583, 7711, 1024, 41, 7, 1, false⟩, ⟨7711, 7839, 1024, 41, 7, 1, false⟩,
   ⟨7839, 7967, 1024, 41, 7, 1, false⟩, ⟨7967, 8095, 1024, 41, 7, 1, false⟩,
   ⟨8095, 8223, 1024, 41, 7, 1, false⟩, ⟨8223, 8351, 1024, 40, 7, 1, false⟩,
   ⟨8351, 8479, 1024, 40, 7, 1, false⟩, ⟨8479, 8607, 1024, 40, 7, 1, false⟩,
   ⟨8607, 8735, 1024, 40, 7, 1, false⟩, ⟨8735, 8863, 1024, 40, 7, 1, false⟩,
   ⟨8863, 8991, 1024, 40, 6, 1, false⟩, ⟨8991, 9247, 1024, 40, 10, 1, false⟩,
   ⟨9247, 9503, 1024, 39, 9, 1, false⟩, ⟨9503, 9759, 1024, 39, 8, 1, false⟩,
   ⟨9759, 10015, 1024, 39, 8, 1, false⟩, ⟨10015, 10271, 1024, 39, 7, 1, false⟩,
   ⟨10271, 10527, 1024, 38, 7, 1, false⟩, ⟨10527, 10783, 1024, 38, 7, 1, false⟩,
   ⟨10783, 11039, 1024, 38, 7, 1, false⟩, ⟨11039, 11295, 1024, 38, 6, 1, false⟩,
   ⟨11295, 11551, 1024, 37, 6, 1, false⟩, ⟨11551, 11807, 1024, 37, 6, 1, false⟩,
   ⟨11807, 12063, 1024, 37, 6, 1, false⟩, ⟨12063, 12319, 1024, 37, 5, 1, false⟩,
   ⟨12319, 12575, 1024, 36, 5, 1, false⟩, ⟨12575, 12831, 1024, 36, 5, 1, false⟩]
def pcp095_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨12831, 13087, 1024, 36, 5, 1, false⟩, ⟨13087, 13599, 1024, 36, 8, 1, false⟩,
   ⟨13599, 14111, 1024, 35, 7, 1, false⟩, ⟨14111, 14623, 1024, 35, 6, 1, false⟩,
   ⟨14623, 15135, 1024, 34, 6, 1, false⟩, ⟨15135, 15647, 1024, 34, 5, 1, false⟩,
   ⟨15647, 16159, 1024, 33, 5, 1, false⟩, ⟨16159, 16671, 1024, 33, 5, 1, false⟩,
   ⟨16671, 17183, 1024, 32, 5, 1, false⟩, ⟨17183, 17695, 1024, 32, 5, 1, false⟩,
   ⟨17695, 18207, 1024, 31, 6, 0, false⟩, ⟨18207, 19231, 1024, 31, 7, 1, false⟩,
   ⟨19231, 20255, 1024, 30, 6, 1, false⟩, ⟨20255, 21279, 1024, 29, 6, 0, false⟩,
   ⟨21279, 22303, 1024, 28, 5, 0, false⟩, ⟨22303, 23327, 1024, 27, 5, 0, false⟩,
   ⟨23327, 24351, 1024, 26, 5, 0, false⟩, ⟨24351, 25375, 1024, 25, 4, 0, false⟩,
   ⟨25375, 26399, 1024, 24, 4, 0, false⟩, ⟨26399, 27423, 1024, 23, 4, 0, false⟩,
   ⟨27423, 29471, 1024, 22, 6, 1, false⟩, ⟨29471, 31519, 1024, 20, 6, 0, false⟩,
   ⟨31519, 33567, 1024, 18, 5, 0, false⟩, ⟨33567, 35615, 1024, 16, 5, 0, false⟩,
   ⟨35615, 37663, 1024, 14, 5, 0, false⟩, ⟨37663, 39711, 1024, 12, 4, 0, false⟩,
   ⟨39711, 41759, 1024, 10, 4, 0, false⟩, ⟨41759, 43807, 1024, 8, 4, 0, false⟩,
   ⟨43807, 45855, 1024, 6, 4, 0, false⟩, ⟨45855, 49152, 1024, 4, 4, 0, false⟩]
def pcp095_od2_s1_boxes : List OddFastBox :=
  pcp095_od2_s1_boxes_c0 ++ pcp095_od2_s1_boxes_c1
private theorem pcp095_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp095_pPos pcp095_pNeg pcp095_pPosCol pcp095_pNegCol
      1018 1021 2585 2600 2000 2 48 1 49152 1024
      12831 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp095_pPos pcp095_pNeg pcp095_pPosCol pcp095_pNegCol
      1018 1021 2585 2600 2000 2 48 1 49152 1024
      4833 1024 (pcp095_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_59 <|
  hr
private theorem pcp095_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp095_pPos pcp095_pNeg pcp095_pPosCol pcp095_pNegCol
      1018 1021 2585 2600 2000 2 48 1 49152 1024
      12831 1024 pcp095_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp095_od2_s1_89 <|
  checkOddSegFast_nil (by decide)
theorem pcp095_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp095_pPos pcp095_pNeg pcp095_pPosCol pcp095_pNegCol
      1018 1021 2585 2600 2000 2 48 1 49152 1024
      4833 1024 pcp095_od2_s1_boxes = true :=
  pcp095_od2_s1_ok_s0 <|
  pcp095_od2_s1_ok_last

theorem pcp095_od2_s1 :
    OnRect 1018 1021 2585 2600 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp095_alpha 48 1 2
        4833 1024 49152 1024) :=
  pcp095_oddSeg 2 4833 1024 (by decide) 49152 1024 (by decide)
    pcp095_od2_s1_boxes rfl pcp095_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
