/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP022Core

/-!
# Parent Odd Continuum Chunk 6 for `[517/1000,324/625]x[11/8,2767/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp022_od6_s0_0 :
    pcp022_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_1 :
    pcp022_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_2 :
    pcp022_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_3 :
    pcp022_odBoxOk 6
      ⟨115, 116, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_4 :
    pcp022_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_5 :
    pcp022_odBoxOk 6
      ⟨233, 234, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_6 :
    pcp022_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_7 :
    pcp022_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_8 :
    pcp022_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_9 :
    pcp022_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_10 :
    pcp022_odBoxOk 6
      ⟨476, 477, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_11 :
    pcp022_odBoxOk 6
      ⟨477, 478, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_12 :
    pcp022_odBoxOk 6
      ⟨478, 479, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_13 :
    pcp022_odBoxOk 6
      ⟨479, 480, 64, 41, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_14 :
    pcp022_odBoxOk 6
      ⟨1920, 1921, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s0_15 :
    pcp022_odBoxOk 6
      ⟨7684, 7685, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
def pcp022_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩,
   ⟨114, 115, 16, 41, 10, 1, true⟩, ⟨115, 116, 16, 41, 11, 1, true⟩,
   ⟨232, 233, 32, 41, 9, 1, true⟩, ⟨233, 234, 32, 41, 9, 1, true⟩,
   ⟨234, 235, 32, 41, 10, 1, true⟩, ⟨235, 236, 32, 41, 10, 1, true⟩,
   ⟨236, 237, 32, 41, 11, 1, true⟩, ⟨237, 238, 32, 41, 11, 1, true⟩,
   ⟨476, 477, 64, 41, 11, 1, true⟩, ⟨477, 478, 64, 41, 11, 1, true⟩,
   ⟨478, 479, 64, 41, 12, 1, true⟩, ⟨479, 480, 64, 41, 15, 4, true⟩,
   ⟨1920, 1921, 256, 47, 14, 1, false⟩, ⟨7684, 7685, 1024, 47, 15, 1, false⟩]
theorem pcp022_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 6 48 1 7685 1024 112 16 pcp022_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od6_s0 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 6
        112 16 7685 1024) :=
  pcp022_oddSeg 6 112 16 (by decide) 7685 1024 (by decide)
    pcp022_od6_s0_boxes rfl pcp022_od6_s0_ok

theorem pcp022_od6_s1_0 :
    pcp022_odBoxOk 6
      ⟨7989, 7991, 1024, 47, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_1 :
    pcp022_odBoxOk 6
      ⟨7991, 7995, 1024, 47, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_2 :
    pcp022_odBoxOk 6
      ⟨7995, 8003, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_3 :
    pcp022_odBoxOk 6
      ⟨8003, 8019, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_4 :
    pcp022_odBoxOk 6
      ⟨8019, 8035, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_5 :
    pcp022_odBoxOk 6
      ⟨8035, 8051, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_6 :
    pcp022_odBoxOk 6
      ⟨8051, 8083, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_7 :
    pcp022_odBoxOk 6
      ⟨8083, 8115, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_8 :
    pcp022_odBoxOk 6
      ⟨8115, 8147, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_9 :
    pcp022_odBoxOk 6
      ⟨8147, 8179, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_10 :
    pcp022_odBoxOk 6
      ⟨8179, 8211, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_11 :
    pcp022_odBoxOk 6
      ⟨8211, 8243, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_12 :
    pcp022_odBoxOk 6
      ⟨8243, 8275, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_13 :
    pcp022_odBoxOk 6
      ⟨8275, 8307, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_14 :
    pcp022_odBoxOk 6
      ⟨8307, 8339, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_15 :
    pcp022_odBoxOk 6
      ⟨8339, 8403, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_16 :
    pcp022_odBoxOk 6
      ⟨8403, 8467, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_17 :
    pcp022_odBoxOk 6
      ⟨8467, 8531, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_18 :
    pcp022_odBoxOk 6
      ⟨8531, 8595, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_19 :
    pcp022_odBoxOk 6
      ⟨8595, 8659, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_20 :
    pcp022_odBoxOk 6
      ⟨8659, 8723, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_21 :
    pcp022_odBoxOk 6
      ⟨8723, 8787, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_22 :
    pcp022_odBoxOk 6
      ⟨8787, 8851, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_23 :
    pcp022_odBoxOk 6
      ⟨8851, 8915, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_24 :
    pcp022_odBoxOk 6
      ⟨8915, 8979, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_25 :
    pcp022_odBoxOk 6
      ⟨8979, 9043, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_26 :
    pcp022_odBoxOk 6
      ⟨9043, 9107, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_27 :
    pcp022_odBoxOk 6
      ⟨9107, 9171, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_28 :
    pcp022_odBoxOk 6
      ⟨9171, 9235, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_29 :
    pcp022_odBoxOk 6
      ⟨9235, 9299, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_30 :
    pcp022_odBoxOk 6
      ⟨9299, 9363, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_31 :
    pcp022_odBoxOk 6
      ⟨9363, 9427, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_32 :
    pcp022_odBoxOk 6
      ⟨9427, 9491, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_33 :
    pcp022_odBoxOk 6
      ⟨9491, 9555, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_34 :
    pcp022_odBoxOk 6
      ⟨9555, 9619, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_35 :
    pcp022_odBoxOk 6
      ⟨9619, 9683, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_36 :
    pcp022_odBoxOk 6
      ⟨9683, 9747, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_37 :
    pcp022_odBoxOk 6
      ⟨9747, 9811, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_38 :
    pcp022_odBoxOk 6
      ⟨9811, 9875, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_39 :
    pcp022_odBoxOk 6
      ⟨9875, 9939, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_40 :
    pcp022_odBoxOk 6
      ⟨9939, 10003, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_41 :
    pcp022_odBoxOk 6
      ⟨10003, 10067, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_42 :
    pcp022_odBoxOk 6
      ⟨10067, 10131, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_43 :
    pcp022_odBoxOk 6
      ⟨10131, 10195, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_44 :
    pcp022_odBoxOk 6
      ⟨10195, 10259, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_45 :
    pcp022_odBoxOk 6
      ⟨10259, 10323, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_46 :
    pcp022_odBoxOk 6
      ⟨10323, 10387, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_47 :
    pcp022_odBoxOk 6
      ⟨10387, 10451, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_48 :
    pcp022_odBoxOk 6
      ⟨10451, 10515, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_49 :
    pcp022_odBoxOk 6
      ⟨10515, 10579, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_50 :
    pcp022_odBoxOk 6
      ⟨10579, 10643, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_51 :
    pcp022_odBoxOk 6
      ⟨10643, 10707, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_52 :
    pcp022_odBoxOk 6
      ⟨10707, 10771, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_53 :
    pcp022_odBoxOk 6
      ⟨10771, 10835, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_54 :
    pcp022_odBoxOk 6
      ⟨10835, 10899, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_55 :
    pcp022_odBoxOk 6
      ⟨10899, 10963, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_56 :
    pcp022_odBoxOk 6
      ⟨10963, 11027, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_57 :
    pcp022_odBoxOk 6
      ⟨11027, 11091, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_58 :
    pcp022_odBoxOk 6
      ⟨11091, 11155, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_59 :
    pcp022_odBoxOk 6
      ⟨11155, 11219, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_60 :
    pcp022_odBoxOk 6
      ⟨11219, 11283, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_61 :
    pcp022_odBoxOk 6
      ⟨11283, 11347, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_62 :
    pcp022_odBoxOk 6
      ⟨11347, 11411, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_63 :
    pcp022_odBoxOk 6
      ⟨11411, 11475, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_64 :
    pcp022_odBoxOk 6
      ⟨11475, 11539, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_65 :
    pcp022_odBoxOk 6
      ⟨11539, 11603, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_66 :
    pcp022_odBoxOk 6
      ⟨11603, 11667, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_67 :
    pcp022_odBoxOk 6
      ⟨11667, 11731, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_68 :
    pcp022_odBoxOk 6
      ⟨11731, 11795, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_69 :
    pcp022_odBoxOk 6
      ⟨11795, 11859, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_70 :
    pcp022_odBoxOk 6
      ⟨11859, 11923, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_71 :
    pcp022_odBoxOk 6
      ⟨11923, 11987, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_72 :
    pcp022_odBoxOk 6
      ⟨11987, 12051, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_73 :
    pcp022_odBoxOk 6
      ⟨12051, 12115, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_74 :
    pcp022_odBoxOk 6
      ⟨12115, 12179, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_75 :
    pcp022_odBoxOk 6
      ⟨12179, 12243, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_76 :
    pcp022_odBoxOk 6
      ⟨12243, 12307, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_77 :
    pcp022_odBoxOk 6
      ⟨12307, 12371, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_78 :
    pcp022_odBoxOk 6
      ⟨12371, 12435, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_79 :
    pcp022_odBoxOk 6
      ⟨12435, 12499, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_80 :
    pcp022_odBoxOk 6
      ⟨12499, 12563, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_81 :
    pcp022_odBoxOk 6
      ⟨12563, 12627, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_82 :
    pcp022_odBoxOk 6
      ⟨12627, 12691, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_83 :
    pcp022_odBoxOk 6
      ⟨12691, 12755, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_84 :
    pcp022_odBoxOk 6
      ⟨12755, 12819, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_85 :
    pcp022_odBoxOk 6
      ⟨12819, 12883, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_86 :
    pcp022_odBoxOk 6
      ⟨12883, 12947, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_87 :
    pcp022_odBoxOk 6
      ⟨12947, 13011, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_88 :
    pcp022_odBoxOk 6
      ⟨13011, 13139, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_89 :
    pcp022_odBoxOk 6
      ⟨13139, 13267, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_90 :
    pcp022_odBoxOk 6
      ⟨13267, 13395, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_91 :
    pcp022_odBoxOk 6
      ⟨13395, 13523, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_92 :
    pcp022_odBoxOk 6
      ⟨13523, 13651, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_93 :
    pcp022_odBoxOk 6
      ⟨13651, 13779, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_94 :
    pcp022_odBoxOk 6
      ⟨13779, 13907, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_95 :
    pcp022_odBoxOk 6
      ⟨13907, 14035, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_96 :
    pcp022_odBoxOk 6
      ⟨14035, 14163, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_97 :
    pcp022_odBoxOk 6
      ⟨14163, 14291, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_98 :
    pcp022_odBoxOk 6
      ⟨14291, 14419, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_99 :
    pcp022_odBoxOk 6
      ⟨14419, 14547, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_100 :
    pcp022_odBoxOk 6
      ⟨14547, 14675, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_101 :
    pcp022_odBoxOk 6
      ⟨14675, 14803, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_102 :
    pcp022_odBoxOk 6
      ⟨14803, 14931, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_103 :
    pcp022_odBoxOk 6
      ⟨14931, 15059, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_104 :
    pcp022_odBoxOk 6
      ⟨15059, 15315, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_105 :
    pcp022_odBoxOk 6
      ⟨15315, 15571, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_106 :
    pcp022_odBoxOk 6
      ⟨15571, 15827, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_107 :
    pcp022_odBoxOk 6
      ⟨15827, 16083, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_108 :
    pcp022_odBoxOk 6
      ⟨16083, 16339, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_109 :
    pcp022_odBoxOk 6
      ⟨16339, 16595, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_110 :
    pcp022_odBoxOk 6
      ⟨16595, 16851, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_111 :
    pcp022_odBoxOk 6
      ⟨16851, 17107, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_112 :
    pcp022_odBoxOk 6
      ⟨17107, 17363, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_113 :
    pcp022_odBoxOk 6
      ⟨17363, 17619, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_114 :
    pcp022_odBoxOk 6
      ⟨17619, 17875, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_115 :
    pcp022_odBoxOk 6
      ⟨17875, 18131, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_116 :
    pcp022_odBoxOk 6
      ⟨18131, 18387, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_117 :
    pcp022_odBoxOk 6
      ⟨18387, 18643, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_118 :
    pcp022_odBoxOk 6
      ⟨18643, 18899, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_119 :
    pcp022_odBoxOk 6
      ⟨18899, 19155, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_120 :
    pcp022_odBoxOk 6
      ⟨19155, 19667, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_121 :
    pcp022_odBoxOk 6
      ⟨19667, 20179, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_122 :
    pcp022_odBoxOk 6
      ⟨20179, 20691, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_123 :
    pcp022_odBoxOk 6
      ⟨20691, 21203, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_124 :
    pcp022_odBoxOk 6
      ⟨21203, 21715, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_125 :
    pcp022_odBoxOk 6
      ⟨21715, 22227, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_126 :
    pcp022_odBoxOk 6
      ⟨22227, 22739, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_127 :
    pcp022_odBoxOk 6
      ⟨22739, 23251, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_128 :
    pcp022_odBoxOk 6
      ⟨23251, 23763, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_129 :
    pcp022_odBoxOk 6
      ⟨23763, 24275, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_130 :
    pcp022_odBoxOk 6
      ⟨24275, 24787, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_131 :
    pcp022_odBoxOk 6
      ⟨24787, 25299, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_132 :
    pcp022_odBoxOk 6
      ⟨25299, 25811, 1024, 24, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_133 :
    pcp022_odBoxOk 6
      ⟨25811, 26323, 1024, 23, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_134 :
    pcp022_odBoxOk 6
      ⟨26323, 26835, 1024, 23, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_135 :
    pcp022_odBoxOk 6
      ⟨26835, 27347, 1024, 22, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_136 :
    pcp022_odBoxOk 6
      ⟨27347, 28371, 1024, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_137 :
    pcp022_odBoxOk 6
      ⟨28371, 29395, 1024, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_138 :
    pcp022_odBoxOk 6
      ⟨29395, 30419, 1024, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_139 :
    pcp022_odBoxOk 6
      ⟨30419, 31443, 1024, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_140 :
    pcp022_odBoxOk 6
      ⟨31443, 32467, 1024, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_141 :
    pcp022_odBoxOk 6
      ⟨32467, 33491, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_142 :
    pcp022_odBoxOk 6
      ⟨33491, 34515, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_143 :
    pcp022_odBoxOk 6
      ⟨34515, 35539, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_144 :
    pcp022_odBoxOk 6
      ⟨35539, 36563, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_145 :
    pcp022_odBoxOk 6
      ⟨36563, 37587, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_146 :
    pcp022_odBoxOk 6
      ⟨37587, 38611, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_147 :
    pcp022_odBoxOk 6
      ⟨38611, 39635, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_148 :
    pcp022_odBoxOk 6
      ⟨39635, 40659, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_149 :
    pcp022_odBoxOk 6
      ⟨40659, 41683, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_150 :
    pcp022_odBoxOk 6
      ⟨41683, 42707, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_151 :
    pcp022_odBoxOk 6
      ⟨42707, 43731, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_152 :
    pcp022_odBoxOk 6
      ⟨43731, 44755, 1024, 6, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_153 :
    pcp022_odBoxOk 6
      ⟨44755, 46803, 1024, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_154 :
    pcp022_odBoxOk 6
      ⟨93606, 95955, 2048, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od6_s1_155 :
    pcp022_odBoxOk 6
      ⟨95955, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp022_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨7989, 7991, 1024, 47, 11, 1, false⟩, ⟨7991, 7995, 1024, 47, 11, 1, false⟩,
   ⟨7995, 8003, 1024, 41, 11, 1, false⟩, ⟨8003, 8019, 1024, 41, 11, 1, false⟩,
   ⟨8019, 8035, 1024, 41, 11, 1, false⟩, ⟨8035, 8051, 1024, 41, 11, 1, false⟩,
   ⟨8051, 8083, 1024, 41, 12, 1, false⟩, ⟨8083, 8115, 1024, 41, 11, 1, false⟩,
   ⟨8115, 8147, 1024, 41, 10, 1, false⟩, ⟨8147, 8179, 1024, 41, 10, 1, false⟩,
   ⟨8179, 8211, 1024, 41, 9, 1, false⟩, ⟨8211, 8243, 1024, 40, 9, 1, false⟩,
   ⟨8243, 8275, 1024, 40, 9, 1, false⟩, ⟨8275, 8307, 1024, 40, 9, 1, false⟩,
   ⟨8307, 8339, 1024, 40, 9, 1, false⟩, ⟨8339, 8403, 1024, 40, 11, 1, false⟩,
   ⟨8403, 8467, 1024, 40, 10, 1, false⟩, ⟨8467, 8531, 1024, 40, 9, 1, false⟩,
   ⟨8531, 8595, 1024, 40, 9, 1, false⟩, ⟨8595, 8659, 1024, 40, 9, 1, false⟩,
   ⟨8659, 8723, 1024, 40, 9, 1, false⟩, ⟨8723, 8787, 1024, 40, 8, 1, false⟩,
   ⟨8787, 8851, 1024, 40, 8, 1, false⟩, ⟨8851, 8915, 1024, 40, 8, 1, false⟩,
   ⟨8915, 8979, 1024, 40, 8, 1, false⟩, ⟨8979, 9043, 1024, 40, 7, 1, false⟩,
   ⟨9043, 9107, 1024, 40, 7, 1, false⟩, ⟨9107, 9171, 1024, 40, 7, 1, false⟩,
   ⟨9171, 9235, 1024, 40, 7, 1, false⟩, ⟨9235, 9299, 1024, 39, 7, 1, false⟩,
   ⟨9299, 9363, 1024, 39, 7, 1, false⟩, ⟨9363, 9427, 1024, 39, 7, 1, false⟩,
   ⟨9427, 9491, 1024, 39, 7, 1, false⟩, ⟨9491, 9555, 1024, 39, 7, 1, false⟩,
   ⟨9555, 9619, 1024, 39, 7, 1, false⟩, ⟨9619, 9683, 1024, 39, 7, 1, false⟩,
   ⟨9683, 9747, 1024, 39, 7, 1, false⟩, ⟨9747, 9811, 1024, 39, 7, 1, false⟩,
   ⟨9811, 9875, 1024, 39, 7, 1, false⟩, ⟨9875, 9939, 1024, 39, 7, 1, false⟩,
   ⟨9939, 10003, 1024, 39, 7, 1, false⟩, ⟨10003, 10067, 1024, 39, 7, 1, false⟩,
   ⟨10067, 10131, 1024, 39, 7, 1, false⟩, ⟨10131, 10195, 1024, 39, 7, 1, false⟩,
   ⟨10195, 10259, 1024, 39, 7, 1, false⟩, ⟨10259, 10323, 1024, 38, 7, 1, false⟩,
   ⟨10323, 10387, 1024, 38, 7, 1, false⟩, ⟨10387, 10451, 1024, 38, 7, 1, false⟩,
   ⟨10451, 10515, 1024, 38, 7, 1, false⟩, ⟨10515, 10579, 1024, 38, 7, 1, false⟩,
   ⟨10579, 10643, 1024, 38, 7, 1, false⟩, ⟨10643, 10707, 1024, 38, 7, 1, false⟩,
   ⟨10707, 10771, 1024, 38, 7, 1, false⟩, ⟨10771, 10835, 1024, 38, 7, 1, false⟩,
   ⟨10835, 10899, 1024, 38, 7, 1, false⟩, ⟨10899, 10963, 1024, 38, 7, 1, false⟩,
   ⟨10963, 11027, 1024, 38, 7, 1, false⟩, ⟨11027, 11091, 1024, 38, 7, 1, false⟩,
   ⟨11091, 11155, 1024, 38, 7, 1, false⟩, ⟨11155, 11219, 1024, 38, 7, 1, false⟩]
def pcp022_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨11219, 11283, 1024, 38, 7, 1, false⟩, ⟨11283, 11347, 1024, 37, 7, 1, false⟩,
   ⟨11347, 11411, 1024, 37, 7, 1, false⟩, ⟨11411, 11475, 1024, 37, 7, 1, false⟩,
   ⟨11475, 11539, 1024, 37, 7, 1, false⟩, ⟨11539, 11603, 1024, 37, 7, 1, false⟩,
   ⟨11603, 11667, 1024, 37, 7, 1, false⟩, ⟨11667, 11731, 1024, 37, 7, 1, false⟩,
   ⟨11731, 11795, 1024, 37, 7, 1, false⟩, ⟨11795, 11859, 1024, 37, 7, 1, false⟩,
   ⟨11859, 11923, 1024, 37, 7, 1, false⟩, ⟨11923, 11987, 1024, 37, 7, 1, false⟩,
   ⟨11987, 12051, 1024, 37, 7, 1, false⟩, ⟨12051, 12115, 1024, 37, 7, 1, false⟩,
   ⟨12115, 12179, 1024, 37, 7, 1, false⟩, ⟨12179, 12243, 1024, 37, 7, 1, false⟩,
   ⟨12243, 12307, 1024, 37, 7, 1, false⟩, ⟨12307, 12371, 1024, 36, 7, 1, false⟩,
   ⟨12371, 12435, 1024, 36, 7, 1, false⟩, ⟨12435, 12499, 1024, 36, 7, 1, false⟩,
   ⟨12499, 12563, 1024, 36, 7, 1, false⟩, ⟨12563, 12627, 1024, 36, 7, 1, false⟩,
   ⟨12627, 12691, 1024, 36, 7, 1, false⟩, ⟨12691, 12755, 1024, 36, 7, 1, false⟩,
   ⟨12755, 12819, 1024, 36, 7, 1, false⟩, ⟨12819, 12883, 1024, 36, 7, 1, false⟩,
   ⟨12883, 12947, 1024, 36, 7, 1, false⟩, ⟨12947, 13011, 1024, 36, 7, 1, false⟩,
   ⟨13011, 13139, 1024, 36, 9, 1, false⟩, ⟨13139, 13267, 1024, 36, 8, 1, false⟩,
   ⟨13267, 13395, 1024, 36, 7, 1, false⟩, ⟨13395, 13523, 1024, 35, 7, 1, false⟩,
   ⟨13523, 13651, 1024, 35, 7, 1, false⟩, ⟨13651, 13779, 1024, 35, 7, 1, false⟩,
   ⟨13779, 13907, 1024, 35, 7, 1, false⟩, ⟨13907, 14035, 1024, 35, 7, 1, false⟩,
   ⟨14035, 14163, 1024, 35, 6, 1, false⟩, ⟨14163, 14291, 1024, 35, 6, 1, false⟩,
   ⟨14291, 14419, 1024, 35, 5, 1, false⟩, ⟨14419, 14547, 1024, 34, 5, 1, false⟩,
   ⟨14547, 14675, 1024, 34, 5, 1, false⟩, ⟨14675, 14803, 1024, 34, 5, 1, false⟩,
   ⟨14803, 14931, 1024, 34, 5, 1, false⟩, ⟨14931, 15059, 1024, 34, 5, 1, false⟩,
   ⟨15059, 15315, 1024, 34, 9, 1, false⟩, ⟨15315, 15571, 1024, 34, 7, 1, false⟩,
   ⟨15571, 15827, 1024, 33, 7, 1, false⟩, ⟨15827, 16083, 1024, 33, 6, 1, false⟩,
   ⟨16083, 16339, 1024, 33, 5, 1, false⟩, ⟨16339, 16595, 1024, 33, 5, 1, false⟩,
   ⟨16595, 16851, 1024, 32, 5, 1, false⟩, ⟨16851, 17107, 1024, 32, 5, 1, false⟩,
   ⟨17107, 17363, 1024, 32, 5, 1, false⟩, ⟨17363, 17619, 1024, 32, 5, 1, false⟩,
   ⟨17619, 17875, 1024, 31, 5, 1, false⟩, ⟨17875, 18131, 1024, 31, 5, 1, false⟩,
   ⟨18131, 18387, 1024, 31, 5, 1, false⟩, ⟨18387, 18643, 1024, 31, 5, 1, false⟩,
   ⟨18643, 18899, 1024, 30, 5, 1, false⟩, ⟨18899, 19155, 1024, 30, 5, 1, false⟩]
def pcp022_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨19155, 19667, 1024, 30, 7, 1, false⟩, ⟨19667, 20179, 1024, 29, 6, 1, false⟩,
   ⟨20179, 20691, 1024, 29, 5, 1, false⟩, ⟨20691, 21203, 1024, 28, 5, 1, false⟩,
   ⟨21203, 21715, 1024, 28, 5, 1, false⟩, ⟨21715, 22227, 1024, 27, 5, 1, false⟩,
   ⟨22227, 22739, 1024, 27, 5, 1, false⟩, ⟨22739, 23251, 1024, 26, 5, 1, false⟩,
   ⟨23251, 23763, 1024, 26, 5, 1, false⟩, ⟨23763, 24275, 1024, 25, 5, 1, false⟩,
   ⟨24275, 24787, 1024, 25, 5, 1, false⟩, ⟨24787, 25299, 1024, 24, 5, 1, false⟩,
   ⟨25299, 25811, 1024, 24, 4, 1, false⟩, ⟨25811, 26323, 1024, 23, 4, 1, false⟩,
   ⟨26323, 26835, 1024, 23, 4, 1, false⟩, ⟨26835, 27347, 1024, 22, 4, 1, false⟩,
   ⟨27347, 28371, 1024, 22, 7, 1, false⟩, ⟨28371, 29395, 1024, 21, 5, 1, false⟩,
   ⟨29395, 30419, 1024, 20, 5, 1, false⟩, ⟨30419, 31443, 1024, 19, 5, 1, false⟩,
   ⟨31443, 32467, 1024, 18, 5, 1, false⟩, ⟨32467, 33491, 1024, 17, 5, 0, false⟩,
   ⟨33491, 34515, 1024, 16, 5, 0, false⟩, ⟨34515, 35539, 1024, 15, 5, 0, false⟩,
   ⟨35539, 36563, 1024, 14, 5, 0, false⟩, ⟨36563, 37587, 1024, 13, 5, 0, false⟩,
   ⟨37587, 38611, 1024, 12, 5, 0, false⟩, ⟨38611, 39635, 1024, 11, 5, 0, false⟩,
   ⟨39635, 40659, 1024, 10, 4, 0, false⟩, ⟨40659, 41683, 1024, 9, 4, 0, false⟩,
   ⟨41683, 42707, 1024, 8, 4, 0, false⟩, ⟨42707, 43731, 1024, 7, 4, 0, false⟩,
   ⟨43731, 44755, 1024, 6, 3, 0, false⟩, ⟨44755, 46803, 1024, 5, 5, 1, false⟩,
   ⟨93606, 95955, 2048, 3, 3, 0, false⟩, ⟨95955, 98304, 2048, 2, 2, 0, false⟩]
def pcp022_od6_s1_boxes : List OddFastBox :=
  pcp022_od6_s1_boxes_c0 ++ pcp022_od6_s1_boxes_c1 ++ pcp022_od6_s1_boxes_c2
private theorem pcp022_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 6 48 1 98304 2048
      11219 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 6 48 1 98304 2048
      7989 1024 (pcp022_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_59 <|
  hr
private theorem pcp022_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 6 48 1 98304 2048
      19155 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 6 48 1 98304 2048
      11219 1024 (pcp022_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_119 <|
  hr
private theorem pcp022_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 6 48 1 98304 2048
      19155 1024 pcp022_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od6_s1_155 <|
  checkOddSegFast_nil (by decide)
theorem pcp022_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 6 48 1 98304 2048
      7989 1024 pcp022_od6_s1_boxes = true :=
  pcp022_od6_s1_ok_s0 <|
  pcp022_od6_s1_ok_s1 <|
  pcp022_od6_s1_ok_last

theorem pcp022_od6_s1 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 6
        7989 1024 98304 2048) :=
  pcp022_oddSeg 6 7989 1024 (by decide) 98304 2048 (by decide)
    pcp022_od6_s1_boxes rfl pcp022_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
