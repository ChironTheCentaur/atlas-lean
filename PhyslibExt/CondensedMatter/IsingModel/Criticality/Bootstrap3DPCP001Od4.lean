/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP001Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[32/25,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp001_od4_s0_0 :
    pcp001_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_1 :
    pcp001_odBoxOk 4
      ⟨81, 82, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_2 :
    pcp001_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_3 :
    pcp001_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_4 :
    pcp001_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_5 :
    pcp001_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_6 :
    pcp001_odBoxOk 4
      ⟨86, 87, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_7 :
    pcp001_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_8 :
    pcp001_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_9 :
    pcp001_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_10 :
    pcp001_odBoxOk 4
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_11 :
    pcp001_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_12 :
    pcp001_odBoxOk 4
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_13 :
    pcp001_odBoxOk 4
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_14 :
    pcp001_odBoxOk 4
      ⟨364, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_15 :
    pcp001_odBoxOk 4
      ⟨365, 366, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_16 :
    pcp001_odBoxOk 4
      ⟨732, 733, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_17 :
    pcp001_odBoxOk 4
      ⟨1466, 1467, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_18 :
    pcp001_odBoxOk 4
      ⟨2934, 2935, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s0_19 :
    pcp001_odBoxOk 4
      ⟨5870, 5871, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
def pcp001_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 11, 4, true⟩, ⟨81, 82, 16, 43, 11, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 10, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 10, 1, false⟩,
   ⟨177, 178, 32, 43, 10, 1, false⟩, ⟨178, 179, 32, 43, 10, 1, false⟩,
   ⟨179, 180, 32, 43, 11, 1, false⟩, ⟨180, 181, 32, 43, 11, 1, false⟩,
   ⟨181, 182, 32, 43, 12, 1, false⟩, ⟨364, 365, 64, 43, 11, 1, false⟩,
   ⟨365, 366, 64, 43, 12, 1, false⟩, ⟨732, 733, 128, 43, 13, 1, false⟩,
   ⟨1466, 1467, 256, 49, 13, 1, false⟩, ⟨2934, 2935, 512, 49, 14, 1, false⟩,
   ⟨5870, 5871, 1024, 49, 14, 1, false⟩]
theorem pcp001_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 4 48 1 5871 1024 80 16 pcp001_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od4_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 4
        80 16 5871 1024) :=
  pcp001_oddSeg 4 80 16 (by decide) 5871 1024 (by decide)
    pcp001_od4_s0_boxes rfl pcp001_od4_s0_ok

theorem pcp001_od4_s1_0 :
    pcp001_odBoxOk 4
      ⟨6527, 6529, 1024, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_1 :
    pcp001_odBoxOk 4
      ⟨6529, 6533, 1024, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_2 :
    pcp001_odBoxOk 4
      ⟨6533, 6541, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_3 :
    pcp001_odBoxOk 4
      ⟨6541, 6557, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_4 :
    pcp001_odBoxOk 4
      ⟨6557, 6589, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_5 :
    pcp001_odBoxOk 4
      ⟨6589, 6621, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_6 :
    pcp001_odBoxOk 4
      ⟨6621, 6653, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_7 :
    pcp001_odBoxOk 4
      ⟨6653, 6685, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_8 :
    pcp001_odBoxOk 4
      ⟨6685, 6717, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_9 :
    pcp001_odBoxOk 4
      ⟨6717, 6749, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_10 :
    pcp001_odBoxOk 4
      ⟨6749, 6781, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_11 :
    pcp001_odBoxOk 4
      ⟨6781, 6845, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_12 :
    pcp001_odBoxOk 4
      ⟨6845, 6909, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_13 :
    pcp001_odBoxOk 4
      ⟨6909, 6973, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_14 :
    pcp001_odBoxOk 4
      ⟨6973, 7037, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_15 :
    pcp001_odBoxOk 4
      ⟨7037, 7101, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_16 :
    pcp001_odBoxOk 4
      ⟨7101, 7165, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_17 :
    pcp001_odBoxOk 4
      ⟨7165, 7229, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_18 :
    pcp001_odBoxOk 4
      ⟨7229, 7293, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_19 :
    pcp001_odBoxOk 4
      ⟨7293, 7357, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_20 :
    pcp001_odBoxOk 4
      ⟨7357, 7421, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_21 :
    pcp001_odBoxOk 4
      ⟨7421, 7485, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_22 :
    pcp001_odBoxOk 4
      ⟨7485, 7549, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_23 :
    pcp001_odBoxOk 4
      ⟨7549, 7613, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_24 :
    pcp001_odBoxOk 4
      ⟨7613, 7677, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_25 :
    pcp001_odBoxOk 4
      ⟨7677, 7741, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_26 :
    pcp001_odBoxOk 4
      ⟨7741, 7805, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_27 :
    pcp001_odBoxOk 4
      ⟨7805, 7869, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_28 :
    pcp001_odBoxOk 4
      ⟨7869, 7933, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_29 :
    pcp001_odBoxOk 4
      ⟨7933, 7997, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_30 :
    pcp001_odBoxOk 4
      ⟨7997, 8061, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_31 :
    pcp001_odBoxOk 4
      ⟨8061, 8189, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_32 :
    pcp001_odBoxOk 4
      ⟨8189, 8317, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_33 :
    pcp001_odBoxOk 4
      ⟨8317, 8445, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_34 :
    pcp001_odBoxOk 4
      ⟨8445, 8573, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_35 :
    pcp001_odBoxOk 4
      ⟨8573, 8701, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_36 :
    pcp001_odBoxOk 4
      ⟨8701, 8829, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_37 :
    pcp001_odBoxOk 4
      ⟨8829, 8957, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_38 :
    pcp001_odBoxOk 4
      ⟨8957, 9085, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_39 :
    pcp001_odBoxOk 4
      ⟨9085, 9213, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_40 :
    pcp001_odBoxOk 4
      ⟨9213, 9341, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_41 :
    pcp001_odBoxOk 4
      ⟨9341, 9469, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_42 :
    pcp001_odBoxOk 4
      ⟨9469, 9597, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_43 :
    pcp001_odBoxOk 4
      ⟨9597, 9725, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_44 :
    pcp001_odBoxOk 4
      ⟨9725, 9853, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_45 :
    pcp001_odBoxOk 4
      ⟨9853, 9981, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_46 :
    pcp001_odBoxOk 4
      ⟨9981, 10109, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_47 :
    pcp001_odBoxOk 4
      ⟨10109, 10237, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_48 :
    pcp001_odBoxOk 4
      ⟨10237, 10365, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_49 :
    pcp001_odBoxOk 4
      ⟨10365, 10493, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_50 :
    pcp001_odBoxOk 4
      ⟨10493, 10621, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_51 :
    pcp001_odBoxOk 4
      ⟨10621, 10749, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_52 :
    pcp001_odBoxOk 4
      ⟨10749, 10877, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_53 :
    pcp001_odBoxOk 4
      ⟨10877, 11005, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_54 :
    pcp001_odBoxOk 4
      ⟨11005, 11133, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_55 :
    pcp001_odBoxOk 4
      ⟨11133, 11261, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_56 :
    pcp001_odBoxOk 4
      ⟨11261, 11389, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_57 :
    pcp001_odBoxOk 4
      ⟨11389, 11517, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_58 :
    pcp001_odBoxOk 4
      ⟨11517, 11645, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_59 :
    pcp001_odBoxOk 4
      ⟨11645, 11773, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_60 :
    pcp001_odBoxOk 4
      ⟨11773, 11901, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_61 :
    pcp001_odBoxOk 4
      ⟨11901, 12029, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_62 :
    pcp001_odBoxOk 4
      ⟨12029, 12157, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_63 :
    pcp001_odBoxOk 4
      ⟨12157, 12285, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_64 :
    pcp001_odBoxOk 4
      ⟨12285, 12413, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_65 :
    pcp001_odBoxOk 4
      ⟨12413, 12541, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_66 :
    pcp001_odBoxOk 4
      ⟨12541, 12669, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_67 :
    pcp001_odBoxOk 4
      ⟨12669, 12797, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_68 :
    pcp001_odBoxOk 4
      ⟨12797, 13053, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_69 :
    pcp001_odBoxOk 4
      ⟨13053, 13309, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_70 :
    pcp001_odBoxOk 4
      ⟨13309, 13565, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_71 :
    pcp001_odBoxOk 4
      ⟨13565, 13821, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_72 :
    pcp001_odBoxOk 4
      ⟨13821, 14077, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_73 :
    pcp001_odBoxOk 4
      ⟨14077, 14333, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_74 :
    pcp001_odBoxOk 4
      ⟨14333, 14589, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_75 :
    pcp001_odBoxOk 4
      ⟨14589, 14845, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_76 :
    pcp001_odBoxOk 4
      ⟨14845, 15101, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_77 :
    pcp001_odBoxOk 4
      ⟨15101, 15357, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_78 :
    pcp001_odBoxOk 4
      ⟨15357, 15613, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_79 :
    pcp001_odBoxOk 4
      ⟨15613, 15869, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_80 :
    pcp001_odBoxOk 4
      ⟨15869, 16125, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_81 :
    pcp001_odBoxOk 4
      ⟨16125, 16381, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_82 :
    pcp001_odBoxOk 4
      ⟨16381, 16637, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_83 :
    pcp001_odBoxOk 4
      ⟨16637, 16893, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_84 :
    pcp001_odBoxOk 4
      ⟨16893, 17149, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_85 :
    pcp001_odBoxOk 4
      ⟨17149, 17661, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_86 :
    pcp001_odBoxOk 4
      ⟨17661, 18173, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_87 :
    pcp001_odBoxOk 4
      ⟨18173, 18685, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_88 :
    pcp001_odBoxOk 4
      ⟨18685, 19197, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_89 :
    pcp001_odBoxOk 4
      ⟨19197, 19709, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_90 :
    pcp001_odBoxOk 4
      ⟨19709, 20221, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_91 :
    pcp001_odBoxOk 4
      ⟨20221, 20733, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_92 :
    pcp001_odBoxOk 4
      ⟨20733, 21245, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_93 :
    pcp001_odBoxOk 4
      ⟨21245, 21757, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_94 :
    pcp001_odBoxOk 4
      ⟨21757, 22269, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_95 :
    pcp001_odBoxOk 4
      ⟨22269, 22781, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_96 :
    pcp001_odBoxOk 4
      ⟨22781, 23293, 1024, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_97 :
    pcp001_odBoxOk 4
      ⟨23293, 23805, 1024, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_98 :
    pcp001_odBoxOk 4
      ⟨23805, 24317, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_99 :
    pcp001_odBoxOk 4
      ⟨24317, 24829, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_100 :
    pcp001_odBoxOk 4
      ⟨24829, 25853, 1024, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_101 :
    pcp001_odBoxOk 4
      ⟨25853, 26877, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_102 :
    pcp001_odBoxOk 4
      ⟨26877, 27901, 1024, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_103 :
    pcp001_odBoxOk 4
      ⟨27901, 28925, 1024, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_104 :
    pcp001_odBoxOk 4
      ⟨28925, 29949, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_105 :
    pcp001_odBoxOk 4
      ⟨29949, 30973, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_106 :
    pcp001_odBoxOk 4
      ⟨30973, 31997, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_107 :
    pcp001_odBoxOk 4
      ⟨31997, 33021, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_108 :
    pcp001_odBoxOk 4
      ⟨33021, 34045, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_109 :
    pcp001_odBoxOk 4
      ⟨34045, 35069, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_110 :
    pcp001_odBoxOk 4
      ⟨35069, 36093, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_111 :
    pcp001_odBoxOk 4
      ⟨36093, 37117, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_112 :
    pcp001_odBoxOk 4
      ⟨37117, 38141, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_113 :
    pcp001_odBoxOk 4
      ⟨38141, 39165, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_114 :
    pcp001_odBoxOk 4
      ⟨39165, 40189, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_115 :
    pcp001_odBoxOk 4
      ⟨40189, 42237, 1024, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_116 :
    pcp001_odBoxOk 4
      ⟨42237, 44285, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_117 :
    pcp001_odBoxOk 4
      ⟨44285, 46333, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_118 :
    pcp001_odBoxOk 4
      ⟨92666, 95485, 2048, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od4_s1_119 :
    pcp001_odBoxOk 4
      ⟨95485, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp001_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6527, 6529, 1024, 48, 11, 1, false⟩, ⟨6529, 6533, 1024, 48, 11, 1, false⟩,
   ⟨6533, 6541, 1024, 42, 11, 1, false⟩, ⟨6541, 6557, 1024, 42, 11, 1, false⟩,
   ⟨6557, 6589, 1024, 42, 13, 1, false⟩, ⟨6589, 6621, 1024, 42, 11, 1, false⟩,
   ⟨6621, 6653, 1024, 42, 10, 1, false⟩, ⟨6653, 6685, 1024, 42, 10, 1, false⟩,
   ⟨6685, 6717, 1024, 42, 9, 1, false⟩, ⟨6717, 6749, 1024, 42, 9, 1, false⟩,
   ⟨6749, 6781, 1024, 42, 9, 1, false⟩, ⟨6781, 6845, 1024, 42, 11, 1, false⟩,
   ⟨6845, 6909, 1024, 42, 10, 1, false⟩, ⟨6909, 6973, 1024, 42, 9, 1, false⟩,
   ⟨6973, 7037, 1024, 42, 9, 1, false⟩, ⟨7037, 7101, 1024, 42, 9, 1, false⟩,
   ⟨7101, 7165, 1024, 42, 9, 1, false⟩, ⟨7165, 7229, 1024, 42, 9, 1, false⟩,
   ⟨7229, 7293, 1024, 41, 8, 1, false⟩, ⟨7293, 7357, 1024, 41, 8, 1, false⟩,
   ⟨7357, 7421, 1024, 41, 8, 1, false⟩, ⟨7421, 7485, 1024, 41, 7, 1, false⟩,
   ⟨7485, 7549, 1024, 41, 7, 1, false⟩, ⟨7549, 7613, 1024, 41, 7, 1, false⟩,
   ⟨7613, 7677, 1024, 41, 7, 1, false⟩, ⟨7677, 7741, 1024, 41, 7, 1, false⟩,
   ⟨7741, 7805, 1024, 41, 7, 1, false⟩, ⟨7805, 7869, 1024, 41, 7, 1, false⟩,
   ⟨7869, 7933, 1024, 41, 7, 1, false⟩, ⟨7933, 7997, 1024, 41, 7, 1, false⟩,
   ⟨7997, 8061, 1024, 41, 7, 1, false⟩, ⟨8061, 8189, 1024, 41, 11, 1, false⟩,
   ⟨8189, 8317, 1024, 41, 9, 1, false⟩, ⟨8317, 8445, 1024, 40, 9, 1, false⟩,
   ⟨8445, 8573, 1024, 40, 9, 1, false⟩, ⟨8573, 8701, 1024, 40, 9, 1, false⟩,
   ⟨8701, 8829, 1024, 40, 8, 1, false⟩, ⟨8829, 8957, 1024, 40, 8, 1, false⟩,
   ⟨8957, 9085, 1024, 40, 7, 1, false⟩, ⟨9085, 9213, 1024, 40, 7, 1, false⟩,
   ⟨9213, 9341, 1024, 40, 7, 1, false⟩, ⟨9341, 9469, 1024, 39, 7, 1, false⟩,
   ⟨9469, 9597, 1024, 39, 7, 1, false⟩, ⟨9597, 9725, 1024, 39, 7, 1, false⟩,
   ⟨9725, 9853, 1024, 39, 7, 1, false⟩, ⟨9853, 9981, 1024, 39, 7, 1, false⟩,
   ⟨9981, 10109, 1024, 39, 7, 1, false⟩, ⟨10109, 10237, 1024, 39, 7, 1, false⟩,
   ⟨10237, 10365, 1024, 39, 7, 1, false⟩, ⟨10365, 10493, 1024, 38, 7, 1, false⟩,
   ⟨10493, 10621, 1024, 38, 7, 1, false⟩, ⟨10621, 10749, 1024, 38, 7, 1, false⟩,
   ⟨10749, 10877, 1024, 38, 7, 1, false⟩, ⟨10877, 11005, 1024, 38, 7, 1, false⟩,
   ⟨11005, 11133, 1024, 38, 7, 1, false⟩, ⟨11133, 11261, 1024, 38, 7, 1, false⟩,
   ⟨11261, 11389, 1024, 38, 7, 1, false⟩, ⟨11389, 11517, 1024, 37, 6, 1, false⟩,
   ⟨11517, 11645, 1024, 37, 6, 1, false⟩, ⟨11645, 11773, 1024, 37, 6, 1, false⟩]
def pcp001_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨11773, 11901, 1024, 37, 6, 1, false⟩, ⟨11901, 12029, 1024, 37, 5, 1, false⟩,
   ⟨12029, 12157, 1024, 37, 5, 1, false⟩, ⟨12157, 12285, 1024, 37, 5, 1, false⟩,
   ⟨12285, 12413, 1024, 37, 5, 1, false⟩, ⟨12413, 12541, 1024, 36, 5, 1, false⟩,
   ⟨12541, 12669, 1024, 36, 5, 1, false⟩, ⟨12669, 12797, 1024, 36, 5, 1, false⟩,
   ⟨12797, 13053, 1024, 36, 8, 1, false⟩, ⟨13053, 13309, 1024, 36, 7, 1, false⟩,
   ⟨13309, 13565, 1024, 36, 7, 1, false⟩, ⟨13565, 13821, 1024, 35, 6, 1, false⟩,
   ⟨13821, 14077, 1024, 35, 6, 1, false⟩, ⟨14077, 14333, 1024, 35, 5, 1, false⟩,
   ⟨14333, 14589, 1024, 35, 5, 1, false⟩, ⟨14589, 14845, 1024, 34, 5, 1, false⟩,
   ⟨14845, 15101, 1024, 34, 5, 1, false⟩, ⟨15101, 15357, 1024, 34, 5, 1, false⟩,
   ⟨15357, 15613, 1024, 34, 5, 1, false⟩, ⟨15613, 15869, 1024, 33, 5, 1, false⟩,
   ⟨15869, 16125, 1024, 33, 5, 1, false⟩, ⟨16125, 16381, 1024, 33, 5, 1, false⟩,
   ⟨16381, 16637, 1024, 33, 5, 1, false⟩, ⟨16637, 16893, 1024, 32, 5, 1, false⟩,
   ⟨16893, 17149, 1024, 32, 5, 1, false⟩, ⟨17149, 17661, 1024, 32, 7, 1, false⟩,
   ⟨17661, 18173, 1024, 31, 6, 1, false⟩, ⟨18173, 18685, 1024, 31, 5, 1, false⟩,
   ⟨18685, 19197, 1024, 30, 5, 1, false⟩, ⟨19197, 19709, 1024, 30, 5, 1, false⟩,
   ⟨19709, 20221, 1024, 29, 5, 1, false⟩, ⟨20221, 20733, 1024, 29, 5, 1, false⟩,
   ⟨20733, 21245, 1024, 28, 5, 1, false⟩, ⟨21245, 21757, 1024, 28, 5, 1, false⟩,
   ⟨21757, 22269, 1024, 27, 5, 1, false⟩, ⟨22269, 22781, 1024, 27, 4, 1, false⟩,
   ⟨22781, 23293, 1024, 26, 4, 1, false⟩, ⟨23293, 23805, 1024, 26, 4, 1, false⟩,
   ⟨23805, 24317, 1024, 25, 5, 0, false⟩, ⟨24317, 24829, 1024, 25, 5, 0, false⟩,
   ⟨24829, 25853, 1024, 24, 7, 1, false⟩, ⟨25853, 26877, 1024, 23, 5, 1, false⟩,
   ⟨26877, 27901, 1024, 22, 5, 1, false⟩, ⟨27901, 28925, 1024, 21, 7, 0, false⟩,
   ⟨28925, 29949, 1024, 20, 5, 0, false⟩, ⟨29949, 30973, 1024, 19, 5, 0, false⟩,
   ⟨30973, 31997, 1024, 18, 5, 0, false⟩, ⟨31997, 33021, 1024, 17, 5, 0, false⟩,
   ⟨33021, 34045, 1024, 16, 5, 0, false⟩, ⟨34045, 35069, 1024, 15, 4, 0, false⟩,
   ⟨35069, 36093, 1024, 14, 4, 0, false⟩, ⟨36093, 37117, 1024, 13, 4, 0, false⟩,
   ⟨37117, 38141, 1024, 12, 4, 0, false⟩, ⟨38141, 39165, 1024, 11, 4, 0, false⟩,
   ⟨39165, 40189, 1024, 10, 4, 0, false⟩, ⟨40189, 42237, 1024, 9, 6, 1, false⟩,
   ⟨42237, 44285, 1024, 7, 5, 0, false⟩, ⟨44285, 46333, 1024, 5, 5, 0, false⟩,
   ⟨92666, 95485, 2048, 3, 3, 0, false⟩, ⟨95485, 98304, 2048, 2, 2, 0, false⟩]
def pcp001_od4_s1_boxes : List OddFastBox :=
  pcp001_od4_s1_boxes_c0 ++ pcp001_od4_s1_boxes_c1
private theorem pcp001_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 4 48 1 98304 2048
      11773 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 4 48 1 98304 2048
      6527 1024 (pcp001_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_59 <|
  hr
private theorem pcp001_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 4 48 1 98304 2048
      11773 1024 pcp001_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od4_s1_119 <|
  checkOddSegFast_nil (by decide)
theorem pcp001_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 4 48 1 98304 2048
      6527 1024 pcp001_od4_s1_boxes = true :=
  pcp001_od4_s1_ok_s0 <|
  pcp001_od4_s1_ok_last

theorem pcp001_od4_s1 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 4
        6527 1024 98304 2048) :=
  pcp001_oddSeg 4 6527 1024 (by decide) 98304 2048 (by decide)
    pcp001_od4_s1_boxes rfl pcp001_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
