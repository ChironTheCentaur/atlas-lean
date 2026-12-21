/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP006Core

/-!
# Parent Odd Continuum Chunk 9 for `[103/200,517/1000]x[139/100,557/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp006_od9_s0_0 :
    pcp006_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_1 :
    pcp006_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_2 :
    pcp006_odBoxOk 9
      ⟨81, 82, 8, 38, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_3 :
    pcp006_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_4 :
    pcp006_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_5 :
    pcp006_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_6 :
    pcp006_odBoxOk 9
      ⟨167, 168, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_7 :
    pcp006_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_8 :
    pcp006_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_9 :
    pcp006_odBoxOk 9
      ⟨338, 339, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_10 :
    pcp006_odBoxOk 9
      ⟨678, 679, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_11 :
    pcp006_odBoxOk 9
      ⟨679, 680, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_12 :
    pcp006_odBoxOk 9
      ⟨1360, 1361, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_13 :
    pcp006_odBoxOk 9
      ⟨1361, 1362, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_14 :
    pcp006_odBoxOk 9
      ⟨2724, 2725, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_15 :
    pcp006_odBoxOk 9
      ⟨2725, 2726, 256, 44, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_16 :
    pcp006_odBoxOk 9
      ⟨2726, 2727, 256, 44, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_17 :
    pcp006_odBoxOk 9
      ⟨2727, 2729, 256, 38, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_18 :
    pcp006_odBoxOk 9
      ⟨2729, 2731, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_19 :
    pcp006_odBoxOk 9
      ⟨2731, 2735, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_20 :
    pcp006_odBoxOk 9
      ⟨2735, 2739, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_21 :
    pcp006_odBoxOk 9
      ⟨2739, 2747, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_22 :
    pcp006_odBoxOk 9
      ⟨2747, 2755, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_23 :
    pcp006_odBoxOk 9
      ⟨2755, 2763, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_24 :
    pcp006_odBoxOk 9
      ⟨2763, 2779, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_25 :
    pcp006_odBoxOk 9
      ⟨2779, 2795, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_26 :
    pcp006_odBoxOk 9
      ⟨2795, 2811, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_27 :
    pcp006_odBoxOk 9
      ⟨2811, 2843, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_28 :
    pcp006_odBoxOk 9
      ⟨2843, 2875, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_29 :
    pcp006_odBoxOk 9
      ⟨2875, 2907, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_30 :
    pcp006_odBoxOk 9
      ⟨2907, 2939, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_31 :
    pcp006_odBoxOk 9
      ⟨2939, 2971, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_32 :
    pcp006_odBoxOk 9
      ⟨2971, 3035, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_33 :
    pcp006_odBoxOk 9
      ⟨3035, 3099, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_34 :
    pcp006_odBoxOk 9
      ⟨3099, 3163, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_35 :
    pcp006_odBoxOk 9
      ⟨3163, 3227, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_36 :
    pcp006_odBoxOk 9
      ⟨3227, 3291, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_37 :
    pcp006_odBoxOk 9
      ⟨3291, 3355, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_38 :
    pcp006_odBoxOk 9
      ⟨3355, 3419, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_39 :
    pcp006_odBoxOk 9
      ⟨3419, 3547, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_40 :
    pcp006_odBoxOk 9
      ⟨3547, 3675, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_41 :
    pcp006_odBoxOk 9
      ⟨3675, 3803, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_42 :
    pcp006_odBoxOk 9
      ⟨3803, 3931, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_43 :
    pcp006_odBoxOk 9
      ⟨3931, 4059, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_44 :
    pcp006_odBoxOk 9
      ⟨4059, 4187, 256, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_45 :
    pcp006_odBoxOk 9
      ⟨4187, 4315, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_46 :
    pcp006_odBoxOk 9
      ⟨4315, 4443, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_47 :
    pcp006_odBoxOk 9
      ⟨4443, 4571, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_48 :
    pcp006_odBoxOk 9
      ⟨4571, 4699, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_49 :
    pcp006_odBoxOk 9
      ⟨4699, 4827, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_50 :
    pcp006_odBoxOk 9
      ⟨4827, 5083, 256, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_51 :
    pcp006_odBoxOk 9
      ⟨5083, 5339, 256, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_52 :
    pcp006_odBoxOk 9
      ⟨5339, 5595, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_53 :
    pcp006_odBoxOk 9
      ⟨5595, 5851, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_54 :
    pcp006_odBoxOk 9
      ⟨5851, 6107, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_55 :
    pcp006_odBoxOk 9
      ⟨6107, 6363, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_56 :
    pcp006_odBoxOk 9
      ⟨6363, 6619, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_57 :
    pcp006_odBoxOk 9
      ⟨6619, 6875, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_58 :
    pcp006_odBoxOk 9
      ⟨6875, 7131, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_59 :
    pcp006_odBoxOk 9
      ⟨7131, 7387, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_60 :
    pcp006_odBoxOk 9
      ⟨7387, 7643, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_61 :
    pcp006_odBoxOk 9
      ⟨7643, 7899, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_62 :
    pcp006_odBoxOk 9
      ⟨7899, 8155, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_63 :
    pcp006_odBoxOk 9
      ⟨8155, 8411, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_64 :
    pcp006_odBoxOk 9
      ⟨8411, 8667, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_65 :
    pcp006_odBoxOk 9
      ⟨8667, 9179, 256, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_66 :
    pcp006_odBoxOk 9
      ⟨9179, 9691, 256, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_67 :
    pcp006_odBoxOk 9
      ⟨9691, 10203, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_68 :
    pcp006_odBoxOk 9
      ⟨10203, 10715, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_69 :
    pcp006_odBoxOk 9
      ⟨10715, 11227, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_70 :
    pcp006_odBoxOk 9
      ⟨11227, 11739, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od9_s0_71 :
    pcp006_odBoxOk 9
      ⟨11739, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp006_od9_s0_boxes : List OddFastBox :=
  [⟨160, 161, 16, 38, 9, 1, true⟩, ⟨161, 162, 16, 38, 8, 1, true⟩, ⟨81, 82, 8, 38, 11, 1, true⟩,
   ⟨164, 165, 16, 38, 8, 1, true⟩, ⟨165, 166, 16, 38, 8, 1, true⟩, ⟨166, 167, 16, 38, 9, 1, true⟩,
   ⟨167, 168, 16, 38, 10, 1, true⟩, ⟨336, 337, 32, 38, 9, 1, false⟩,
   ⟨337, 338, 32, 38, 10, 1, false⟩, ⟨338, 339, 32, 38, 12, 1, false⟩,
   ⟨678, 679, 64, 38, 11, 1, false⟩, ⟨679, 680, 64, 38, 12, 1, false⟩,
   ⟨1360, 1361, 128, 38, 12, 1, false⟩, ⟨1361, 1362, 128, 38, 14, 1, false⟩,
   ⟨2724, 2725, 256, 44, 16, 1, false⟩, ⟨2725, 2726, 256, 44, 15, 2, false⟩,
   ⟨2726, 2727, 256, 44, 14, 2, false⟩, ⟨2727, 2729, 256, 38, 15, 2, false⟩,
   ⟨2729, 2731, 256, 38, 12, 1, false⟩, ⟨2731, 2735, 256, 38, 12, 1, false⟩,
   ⟨2735, 2739, 256, 38, 11, 1, false⟩, ⟨2739, 2747, 256, 38, 11, 1, false⟩,
   ⟨2747, 2755, 256, 38, 10, 1, false⟩, ⟨2755, 2763, 256, 38, 9, 1, false⟩,
   ⟨2763, 2779, 256, 38, 10, 1, false⟩, ⟨2779, 2795, 256, 38, 8, 1, false⟩,
   ⟨2795, 2811, 256, 38, 8, 1, false⟩, ⟨2811, 2843, 256, 38, 10, 1, false⟩,
   ⟨2843, 2875, 256, 37, 8, 1, false⟩, ⟨2875, 2907, 256, 37, 7, 1, false⟩,
   ⟨2907, 2939, 256, 37, 7, 1, false⟩, ⟨2939, 2971, 256, 37, 6, 1, false⟩,
   ⟨2971, 3035, 256, 37, 8, 1, false⟩, ⟨3035, 3099, 256, 37, 7, 1, false⟩,
   ⟨3099, 3163, 256, 36, 6, 1, false⟩, ⟨3163, 3227, 256, 36, 6, 1, false⟩,
   ⟨3227, 3291, 256, 36, 6, 1, false⟩, ⟨3291, 3355, 256, 36, 6, 1, false⟩,
   ⟨3355, 3419, 256, 35, 5, 1, false⟩, ⟨3419, 3547, 256, 35, 7, 1, false⟩,
   ⟨3547, 3675, 256, 35, 6, 1, false⟩, ⟨3675, 3803, 256, 34, 6, 1, false⟩,
   ⟨3803, 3931, 256, 34, 6, 1, false⟩, ⟨3931, 4059, 256, 33, 5, 1, false⟩,
   ⟨4059, 4187, 256, 33, 6, 0, false⟩, ⟨4187, 4315, 256, 32, 6, 0, false⟩,
   ⟨4315, 4443, 256, 32, 5, 0, false⟩, ⟨4443, 4571, 256, 31, 5, 0, false⟩,
   ⟨4571, 4699, 256, 31, 5, 0, false⟩, ⟨4699, 4827, 256, 30, 5, 0, false⟩,
   ⟨4827, 5083, 256, 30, 8, 1, false⟩, ⟨5083, 5339, 256, 29, 6, 1, false⟩,
   ⟨5339, 5595, 256, 28, 6, 0, false⟩, ⟨5595, 5851, 256, 27, 6, 0, false⟩,
   ⟨5851, 6107, 256, 26, 6, 0, false⟩, ⟨6107, 6363, 256, 25, 5, 0, false⟩,
   ⟨6363, 6619, 256, 24, 5, 0, false⟩, ⟨6619, 6875, 256, 23, 5, 0, false⟩,
   ⟨6875, 7131, 256, 22, 5, 0, false⟩, ⟨7131, 7387, 256, 21, 5, 0, false⟩,
   ⟨7387, 7643, 256, 20, 5, 0, false⟩, ⟨7643, 7899, 256, 19, 5, 0, false⟩,
   ⟨7899, 8155, 256, 18, 5, 0, false⟩, ⟨8155, 8411, 256, 17, 4, 0, false⟩,
   ⟨8411, 8667, 256, 16, 4, 0, false⟩, ⟨8667, 9179, 256, 15, 7, 0, false⟩,
   ⟨9179, 9691, 256, 13, 6, 0, false⟩, ⟨9691, 10203, 256, 11, 6, 0, false⟩,
   ⟨10203, 10715, 256, 9, 6, 0, false⟩, ⟨10715, 11227, 256, 7, 5, 0, false⟩,
   ⟨11227, 11739, 256, 5, 4, 0, false⟩, ⟨11739, 12288, 256, 3, 3, 0, false⟩]
theorem pcp006_od9_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 9 48 1 12288 256 160 16 pcp006_od9_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od9_s0_71 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od9_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 9
        160 16 12288 256) :=
  pcp006_oddSeg 9 160 16 (by decide) 12288 256 (by decide)
    pcp006_od9_s0_boxes rfl pcp006_od9_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
