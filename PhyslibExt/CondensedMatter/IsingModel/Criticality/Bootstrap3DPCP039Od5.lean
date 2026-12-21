/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP039Core

/-!
# Parent Odd Continuum Chunk 5 for `[1021/2000,64/125]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp039_od5_s0_0 :
    pcp039_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od5_s0_1 :
    pcp039_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od5_s0_2 :
    pcp039_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od5_s0_3 :
    pcp039_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od5_s0_4 :
    pcp039_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od5_s0_5 :
    pcp039_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od5_s0_6 :
    pcp039_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od5_s0_7 :
    pcp039_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od5_s0_8 :
    pcp039_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od5_s0_9 :
    pcp039_odBoxOk 5
      ⟨409, 410, 64, 42, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp039_od5_s0_10 :
    pcp039_odBoxOk 5
      ⟨1640, 1641, 256, 48, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp039_od5_s0_11 :
    pcp039_odBoxOk 5
      ⟨3282, 3283, 512, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp039_od5_s0_12 :
    pcp039_odBoxOk 5
      ⟨6566, 6567, 1024, 48, 15, 4, true⟩ = true := by
  decide +kernel
def pcp039_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 9, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩,
   ⟨99, 100, 16, 42, 11, 1, true⟩, ⟨200, 201, 32, 42, 10, 1, true⟩,
   ⟨201, 202, 32, 42, 11, 1, true⟩, ⟨202, 203, 32, 42, 11, 1, true⟩,
   ⟨203, 204, 32, 42, 13, 1, true⟩, ⟨408, 409, 64, 42, 12, 1, true⟩,
   ⟨409, 410, 64, 42, 13, 4, true⟩, ⟨1640, 1641, 256, 48, 13, 4, true⟩,
   ⟨3282, 3283, 512, 48, 14, 4, true⟩, ⟨6566, 6567, 1024, 48, 15, 4, true⟩]
theorem pcp039_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 5 48 1 6567 1024 96 16 pcp039_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp039_od5_s0 :
    OnRect 1021 1024 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp039_alpha 48 1 5
        96 16 6567 1024) :=
  pcp039_oddSeg 5 96 16 (by decide) 6567 1024 (by decide)
    pcp039_od5_s0_boxes rfl pcp039_od5_s0_ok

theorem pcp039_od5_s1_0 :
    pcp039_odBoxOk 5
      ⟨7047, 7049, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_1 :
    pcp039_odBoxOk 5
      ⟨7049, 7053, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_2 :
    pcp039_odBoxOk 5
      ⟨7053, 7061, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_3 :
    pcp039_odBoxOk 5
      ⟨7061, 7077, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_4 :
    pcp039_odBoxOk 5
      ⟨7077, 7093, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_5 :
    pcp039_odBoxOk 5
      ⟨7093, 7109, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_6 :
    pcp039_odBoxOk 5
      ⟨7109, 7141, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_7 :
    pcp039_odBoxOk 5
      ⟨7141, 7173, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_8 :
    pcp039_odBoxOk 5
      ⟨7173, 7205, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_9 :
    pcp039_odBoxOk 5
      ⟨7205, 7237, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_10 :
    pcp039_odBoxOk 5
      ⟨7237, 7269, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_11 :
    pcp039_odBoxOk 5
      ⟨7269, 7301, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_12 :
    pcp039_odBoxOk 5
      ⟨7301, 7333, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_13 :
    pcp039_odBoxOk 5
      ⟨7333, 7397, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_14 :
    pcp039_odBoxOk 5
      ⟨7397, 7461, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_15 :
    pcp039_odBoxOk 5
      ⟨7461, 7525, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_16 :
    pcp039_odBoxOk 5
      ⟨7525, 7589, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_17 :
    pcp039_odBoxOk 5
      ⟨7589, 7653, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_18 :
    pcp039_odBoxOk 5
      ⟨7653, 7717, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_19 :
    pcp039_odBoxOk 5
      ⟨7717, 7781, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_20 :
    pcp039_odBoxOk 5
      ⟨7781, 7845, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_21 :
    pcp039_odBoxOk 5
      ⟨7845, 7909, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_22 :
    pcp039_odBoxOk 5
      ⟨7909, 7973, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_23 :
    pcp039_odBoxOk 5
      ⟨7973, 8101, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_24 :
    pcp039_odBoxOk 5
      ⟨8101, 8229, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_25 :
    pcp039_odBoxOk 5
      ⟨8229, 8357, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_26 :
    pcp039_odBoxOk 5
      ⟨8357, 8485, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_27 :
    pcp039_odBoxOk 5
      ⟨8485, 8613, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_28 :
    pcp039_odBoxOk 5
      ⟨8613, 8741, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_29 :
    pcp039_odBoxOk 5
      ⟨8741, 8869, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_30 :
    pcp039_odBoxOk 5
      ⟨8869, 8997, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_31 :
    pcp039_odBoxOk 5
      ⟨8997, 9125, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_32 :
    pcp039_odBoxOk 5
      ⟨9125, 9253, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_33 :
    pcp039_odBoxOk 5
      ⟨9253, 9509, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_34 :
    pcp039_odBoxOk 5
      ⟨9509, 9765, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_35 :
    pcp039_odBoxOk 5
      ⟨9765, 10021, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_36 :
    pcp039_odBoxOk 5
      ⟨10021, 10277, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_37 :
    pcp039_odBoxOk 5
      ⟨10277, 10533, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_38 :
    pcp039_odBoxOk 5
      ⟨10533, 10789, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_39 :
    pcp039_odBoxOk 5
      ⟨10789, 11045, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_40 :
    pcp039_odBoxOk 5
      ⟨11045, 11301, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_41 :
    pcp039_odBoxOk 5
      ⟨11301, 11557, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_42 :
    pcp039_odBoxOk 5
      ⟨11557, 11813, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_43 :
    pcp039_odBoxOk 5
      ⟨11813, 12325, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_44 :
    pcp039_odBoxOk 5
      ⟨12325, 12837, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_45 :
    pcp039_odBoxOk 5
      ⟨12837, 13349, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_46 :
    pcp039_odBoxOk 5
      ⟨13349, 13861, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_47 :
    pcp039_odBoxOk 5
      ⟨13861, 14373, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_48 :
    pcp039_odBoxOk 5
      ⟨14373, 14885, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_49 :
    pcp039_odBoxOk 5
      ⟨14885, 15397, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_50 :
    pcp039_odBoxOk 5
      ⟨15397, 15909, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_51 :
    pcp039_odBoxOk 5
      ⟨15909, 16421, 1024, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_52 :
    pcp039_odBoxOk 5
      ⟨16421, 16933, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_53 :
    pcp039_odBoxOk 5
      ⟨16933, 17445, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_54 :
    pcp039_odBoxOk 5
      ⟨17445, 18469, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_55 :
    pcp039_odBoxOk 5
      ⟨18469, 19493, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_56 :
    pcp039_odBoxOk 5
      ⟨19493, 20517, 1024, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_57 :
    pcp039_odBoxOk 5
      ⟨20517, 21541, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_58 :
    pcp039_odBoxOk 5
      ⟨21541, 22565, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_59 :
    pcp039_odBoxOk 5
      ⟨22565, 23589, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_60 :
    pcp039_odBoxOk 5
      ⟨23589, 24613, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_61 :
    pcp039_odBoxOk 5
      ⟨24613, 25637, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_62 :
    pcp039_odBoxOk 5
      ⟨25637, 26661, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_63 :
    pcp039_odBoxOk 5
      ⟨26661, 27685, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_64 :
    pcp039_odBoxOk 5
      ⟨27685, 28709, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_65 :
    pcp039_odBoxOk 5
      ⟨28709, 30757, 1024, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_66 :
    pcp039_odBoxOk 5
      ⟨30757, 32805, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_67 :
    pcp039_odBoxOk 5
      ⟨32805, 34853, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_68 :
    pcp039_odBoxOk 5
      ⟨34853, 36901, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_69 :
    pcp039_odBoxOk 5
      ⟨36901, 38949, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_70 :
    pcp039_odBoxOk 5
      ⟨38949, 40997, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_71 :
    pcp039_odBoxOk 5
      ⟨40997, 43045, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_72 :
    pcp039_odBoxOk 5
      ⟨43045, 45093, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_73 :
    pcp039_odBoxOk 5
      ⟨90186, 94245, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od5_s1_74 :
    pcp039_odBoxOk 5
      ⟨94245, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp039_od5_s1_boxes : List OddFastBox :=
  [⟨7047, 7049, 1024, 48, 13, 1, false⟩, ⟨7049, 7053, 1024, 48, 13, 1, false⟩,
   ⟨7053, 7061, 1024, 42, 13, 1, false⟩, ⟨7061, 7077, 1024, 42, 13, 1, false⟩,
   ⟨7077, 7093, 1024, 42, 12, 1, false⟩, ⟨7093, 7109, 1024, 42, 11, 1, false⟩,
   ⟨7109, 7141, 1024, 42, 13, 1, false⟩, ⟨7141, 7173, 1024, 42, 11, 1, false⟩,
   ⟨7173, 7205, 1024, 41, 11, 1, false⟩, ⟨7205, 7237, 1024, 41, 10, 1, false⟩,
   ⟨7237, 7269, 1024, 41, 10, 1, false⟩, ⟨7269, 7301, 1024, 41, 10, 1, false⟩,
   ⟨7301, 7333, 1024, 41, 9, 1, false⟩, ⟨7333, 7397, 1024, 41, 13, 1, false⟩,
   ⟨7397, 7461, 1024, 41, 10, 1, false⟩, ⟨7461, 7525, 1024, 41, 9, 1, false⟩,
   ⟨7525, 7589, 1024, 41, 9, 1, false⟩, ⟨7589, 7653, 1024, 41, 9, 1, false⟩,
   ⟨7653, 7717, 1024, 41, 9, 1, false⟩, ⟨7717, 7781, 1024, 41, 8, 1, false⟩,
   ⟨7781, 7845, 1024, 41, 8, 1, false⟩, ⟨7845, 7909, 1024, 41, 8, 1, false⟩,
   ⟨7909, 7973, 1024, 41, 7, 1, false⟩, ⟨7973, 8101, 1024, 41, 9, 1, false⟩,
   ⟨8101, 8229, 1024, 41, 8, 1, false⟩, ⟨8229, 8357, 1024, 40, 8, 1, false⟩,
   ⟨8357, 8485, 1024, 40, 7, 1, false⟩, ⟨8485, 8613, 1024, 40, 7, 1, false⟩,
   ⟨8613, 8741, 1024, 40, 7, 1, false⟩, ⟨8741, 8869, 1024, 40, 7, 1, false⟩,
   ⟨8869, 8997, 1024, 40, 6, 1, false⟩, ⟨8997, 9125, 1024, 40, 6, 1, false⟩,
   ⟨9125, 9253, 1024, 40, 6, 1, false⟩, ⟨9253, 9509, 1024, 39, 8, 1, false⟩,
   ⟨9509, 9765, 1024, 39, 7, 1, false⟩, ⟨9765, 10021, 1024, 39, 7, 1, false⟩,
   ⟨10021, 10277, 1024, 39, 6, 1, false⟩, ⟨10277, 10533, 1024, 38, 6, 1, false⟩,
   ⟨10533, 10789, 1024, 38, 6, 1, false⟩, ⟨10789, 11045, 1024, 38, 5, 1, false⟩,
   ⟨11045, 11301, 1024, 38, 5, 1, false⟩, ⟨11301, 11557, 1024, 37, 5, 1, false⟩,
   ⟨11557, 11813, 1024, 37, 5, 1, false⟩, ⟨11813, 12325, 1024, 37, 8, 1, false⟩,
   ⟨12325, 12837, 1024, 36, 6, 1, false⟩, ⟨12837, 13349, 1024, 36, 6, 1, false⟩,
   ⟨13349, 13861, 1024, 35, 5, 1, false⟩, ⟨13861, 14373, 1024, 35, 5, 1, false⟩,
   ⟨14373, 14885, 1024, 34, 5, 1, false⟩, ⟨14885, 15397, 1024, 34, 5, 1, false⟩,
   ⟨15397, 15909, 1024, 33, 5, 1, false⟩, ⟨15909, 16421, 1024, 33, 4, 1, false⟩,
   ⟨16421, 16933, 1024, 32, 6, 0, false⟩, ⟨16933, 17445, 1024, 32, 5, 0, false⟩,
   ⟨17445, 18469, 1024, 31, 7, 1, false⟩, ⟨18469, 19493, 1024, 30, 6, 1, false⟩,
   ⟨19493, 20517, 1024, 29, 7, 0, false⟩, ⟨20517, 21541, 1024, 28, 5, 0, false⟩,
   ⟨21541, 22565, 1024, 27, 5, 0, false⟩, ⟨22565, 23589, 1024, 26, 5, 0, false⟩,
   ⟨23589, 24613, 1024, 25, 4, 0, false⟩, ⟨24613, 25637, 1024, 24, 4, 0, false⟩,
   ⟨25637, 26661, 1024, 23, 4, 0, false⟩, ⟨26661, 27685, 1024, 22, 4, 0, false⟩,
   ⟨27685, 28709, 1024, 21, 4, 0, false⟩, ⟨28709, 30757, 1024, 20, 6, 1, false⟩,
   ⟨30757, 32805, 1024, 18, 6, 0, false⟩, ⟨32805, 34853, 1024, 16, 5, 0, false⟩,
   ⟨34853, 36901, 1024, 14, 5, 0, false⟩, ⟨36901, 38949, 1024, 12, 5, 0, false⟩,
   ⟨38949, 40997, 1024, 10, 4, 0, false⟩, ⟨40997, 43045, 1024, 8, 4, 0, false⟩,
   ⟨43045, 45093, 1024, 6, 4, 0, false⟩, ⟨90186, 94245, 2048, 4, 3, 0, false⟩,
   ⟨94245, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp039_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 5 48 1 98304 2048 7047 1024 pcp039_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od5_s1_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp039_od5_s1 :
    OnRect 1021 1024 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp039_alpha 48 1 5
        7047 1024 98304 2048) :=
  pcp039_oddSeg 5 7047 1024 (by decide) 98304 2048 (by decide)
    pcp039_od5_s1_boxes rfl pcp039_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
