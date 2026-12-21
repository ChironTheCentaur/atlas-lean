/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP052Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[257/200,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp052_od4_s0_0 :
    pcp052_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_1 :
    pcp052_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_2 :
    pcp052_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_3 :
    pcp052_odBoxOk 4
      ⟨83, 85, 16, 43, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_4 :
    pcp052_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_5 :
    pcp052_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_6 :
    pcp052_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_7 :
    pcp052_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_8 :
    pcp052_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_9 :
    pcp052_odBoxOk 4
      ⟨90, 91, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_10 :
    pcp052_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_11 :
    pcp052_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_12 :
    pcp052_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_13 :
    pcp052_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_14 :
    pcp052_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_15 :
    pcp052_odBoxOk 4
      ⟨187, 188, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_16 :
    pcp052_odBoxOk 4
      ⟨376, 377, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_17 :
    pcp052_odBoxOk 4
      ⟨377, 378, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_18 :
    pcp052_odBoxOk 4
      ⟨756, 757, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_19 :
    pcp052_odBoxOk 4
      ⟨1514, 1515, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s0_20 :
    pcp052_odBoxOk 4
      ⟨1515, 1516, 256, 49, 16, 2, false⟩ = true := by
  decide +kernel
def pcp052_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 11, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 85, 16, 43, 13, 4, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩, ⟨86, 87, 16, 43, 9, 1, true⟩,
   ⟨87, 88, 16, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 11, 1, false⟩, ⟨89, 90, 16, 43, 11, 1, false⟩,
   ⟨90, 91, 16, 43, 12, 1, false⟩, ⟨182, 183, 32, 43, 10, 1, false⟩,
   ⟨183, 184, 32, 43, 10, 1, false⟩, ⟨184, 185, 32, 43, 11, 1, false⟩,
   ⟨185, 186, 32, 43, 11, 1, false⟩, ⟨186, 187, 32, 43, 11, 1, false⟩,
   ⟨187, 188, 32, 43, 13, 1, false⟩, ⟨376, 377, 64, 43, 12, 1, false⟩,
   ⟨377, 378, 64, 43, 13, 1, false⟩, ⟨756, 757, 128, 43, 13, 1, false⟩,
   ⟨1514, 1515, 256, 49, 13, 1, false⟩, ⟨1515, 1516, 256, 49, 16, 2, false⟩]
theorem pcp052_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 4 48 1 1516 256 80 16 pcp052_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od4_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 4
        80 16 1516 256) :=
  pcp052_oddSeg 4 80 16 (by decide) 1516 256 (by decide)
    pcp052_od4_s0_boxes rfl pcp052_od4_s0_ok

theorem pcp052_od4_s1_0 :
    pcp052_odBoxOk 4
      ⟨774, 775, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_1 :
    pcp052_odBoxOk 4
      ⟨775, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_2 :
    pcp052_odBoxOk 4
      ⟨777, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_3 :
    pcp052_odBoxOk 4
      ⟨779, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_4 :
    pcp052_odBoxOk 4
      ⟨783, 787, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_5 :
    pcp052_odBoxOk 4
      ⟨787, 791, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_6 :
    pcp052_odBoxOk 4
      ⟨791, 795, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_7 :
    pcp052_odBoxOk 4
      ⟨795, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_8 :
    pcp052_odBoxOk 4
      ⟨803, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_9 :
    pcp052_odBoxOk 4
      ⟨811, 819, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_10 :
    pcp052_odBoxOk 4
      ⟨819, 827, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_11 :
    pcp052_odBoxOk 4
      ⟨827, 835, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_12 :
    pcp052_odBoxOk 4
      ⟨835, 843, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_13 :
    pcp052_odBoxOk 4
      ⟨843, 859, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_14 :
    pcp052_odBoxOk 4
      ⟨859, 875, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_15 :
    pcp052_odBoxOk 4
      ⟨875, 891, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_16 :
    pcp052_odBoxOk 4
      ⟨891, 907, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_17 :
    pcp052_odBoxOk 4
      ⟨907, 923, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_18 :
    pcp052_odBoxOk 4
      ⟨923, 939, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_19 :
    pcp052_odBoxOk 4
      ⟨939, 955, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_20 :
    pcp052_odBoxOk 4
      ⟨955, 971, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_21 :
    pcp052_odBoxOk 4
      ⟨971, 987, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_22 :
    pcp052_odBoxOk 4
      ⟨987, 1019, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_23 :
    pcp052_odBoxOk 4
      ⟨1019, 1051, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_24 :
    pcp052_odBoxOk 4
      ⟨1051, 1083, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_25 :
    pcp052_odBoxOk 4
      ⟨1083, 1115, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_26 :
    pcp052_odBoxOk 4
      ⟨1115, 1147, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_27 :
    pcp052_odBoxOk 4
      ⟨1147, 1179, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_28 :
    pcp052_odBoxOk 4
      ⟨1179, 1211, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_29 :
    pcp052_odBoxOk 4
      ⟨1211, 1243, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_30 :
    pcp052_odBoxOk 4
      ⟨1243, 1275, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_31 :
    pcp052_odBoxOk 4
      ⟨1275, 1307, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_32 :
    pcp052_odBoxOk 4
      ⟨1307, 1339, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_33 :
    pcp052_odBoxOk 4
      ⟨1339, 1371, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_34 :
    pcp052_odBoxOk 4
      ⟨1371, 1403, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_35 :
    pcp052_odBoxOk 4
      ⟨1403, 1435, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_36 :
    pcp052_odBoxOk 4
      ⟨1435, 1499, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_37 :
    pcp052_odBoxOk 4
      ⟨1499, 1563, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_38 :
    pcp052_odBoxOk 4
      ⟨1563, 1627, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_39 :
    pcp052_odBoxOk 4
      ⟨1627, 1691, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_40 :
    pcp052_odBoxOk 4
      ⟨1691, 1755, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_41 :
    pcp052_odBoxOk 4
      ⟨1755, 1819, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_42 :
    pcp052_odBoxOk 4
      ⟨1819, 1883, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_43 :
    pcp052_odBoxOk 4
      ⟨1883, 1947, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_44 :
    pcp052_odBoxOk 4
      ⟨1947, 2011, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_45 :
    pcp052_odBoxOk 4
      ⟨2011, 2075, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_46 :
    pcp052_odBoxOk 4
      ⟨2075, 2139, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_47 :
    pcp052_odBoxOk 4
      ⟨2139, 2203, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_48 :
    pcp052_odBoxOk 4
      ⟨2203, 2331, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_49 :
    pcp052_odBoxOk 4
      ⟨2331, 2459, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_50 :
    pcp052_odBoxOk 4
      ⟨2459, 2587, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_51 :
    pcp052_odBoxOk 4
      ⟨2587, 2715, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_52 :
    pcp052_odBoxOk 4
      ⟨2715, 2843, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_53 :
    pcp052_odBoxOk 4
      ⟨2843, 2971, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_54 :
    pcp052_odBoxOk 4
      ⟨2971, 3099, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_55 :
    pcp052_odBoxOk 4
      ⟨3099, 3227, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_56 :
    pcp052_odBoxOk 4
      ⟨3227, 3355, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_57 :
    pcp052_odBoxOk 4
      ⟨3355, 3483, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_58 :
    pcp052_odBoxOk 4
      ⟨3483, 3611, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_59 :
    pcp052_odBoxOk 4
      ⟨3611, 3867, 128, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_60 :
    pcp052_odBoxOk 4
      ⟨3867, 4123, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_61 :
    pcp052_odBoxOk 4
      ⟨4123, 4379, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_62 :
    pcp052_odBoxOk 4
      ⟨4379, 4635, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_63 :
    pcp052_odBoxOk 4
      ⟨4635, 4891, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_64 :
    pcp052_odBoxOk 4
      ⟨4891, 5147, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_65 :
    pcp052_odBoxOk 4
      ⟨5147, 5403, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_66 :
    pcp052_odBoxOk 4
      ⟨5403, 5659, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_67 :
    pcp052_odBoxOk 4
      ⟨11318, 11803, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od4_s1_68 :
    pcp052_odBoxOk 4
      ⟨11803, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od4_s1_boxes : List OddFastBox :=
  [⟨774, 775, 128, 42, 15, 1, false⟩, ⟨775, 777, 128, 42, 13, 1, false⟩,
   ⟨777, 779, 128, 42, 12, 1, false⟩, ⟨779, 783, 128, 42, 13, 1, false⟩,
   ⟨783, 787, 128, 42, 11, 1, false⟩, ⟨787, 791, 128, 42, 11, 1, false⟩,
   ⟨791, 795, 128, 42, 10, 1, false⟩, ⟨795, 803, 128, 42, 11, 1, false⟩,
   ⟨803, 811, 128, 42, 10, 1, false⟩, ⟨811, 819, 128, 42, 9, 1, false⟩,
   ⟨819, 827, 128, 42, 9, 1, false⟩, ⟨827, 835, 128, 42, 9, 1, false⟩,
   ⟨835, 843, 128, 42, 9, 1, false⟩, ⟨843, 859, 128, 42, 10, 1, false⟩,
   ⟨859, 875, 128, 42, 9, 1, false⟩, ⟨875, 891, 128, 42, 8, 1, false⟩,
   ⟨891, 907, 128, 42, 8, 1, false⟩, ⟨907, 923, 128, 41, 7, 1, false⟩,
   ⟨923, 939, 128, 41, 7, 1, false⟩, ⟨939, 955, 128, 41, 7, 1, false⟩,
   ⟨955, 971, 128, 41, 7, 1, false⟩, ⟨971, 987, 128, 41, 7, 1, false⟩,
   ⟨987, 1019, 128, 41, 9, 1, false⟩, ⟨1019, 1051, 128, 41, 8, 1, false⟩,
   ⟨1051, 1083, 128, 40, 7, 1, false⟩, ⟨1083, 1115, 128, 40, 7, 1, false⟩,
   ⟨1115, 1147, 128, 40, 7, 1, false⟩, ⟨1147, 1179, 128, 40, 7, 1, false⟩,
   ⟨1179, 1211, 128, 39, 6, 1, false⟩, ⟨1211, 1243, 128, 39, 6, 1, false⟩,
   ⟨1243, 1275, 128, 39, 6, 1, false⟩, ⟨1275, 1307, 128, 39, 6, 1, false⟩,
   ⟨1307, 1339, 128, 38, 5, 1, false⟩, ⟨1339, 1371, 128, 38, 5, 1, false⟩,
   ⟨1371, 1403, 128, 38, 5, 1, false⟩, ⟨1403, 1435, 128, 38, 5, 1, false⟩,
   ⟨1435, 1499, 128, 37, 8, 1, false⟩, ⟨1499, 1563, 128, 37, 7, 1, false⟩,
   ⟨1563, 1627, 128, 36, 6, 1, false⟩, ⟨1627, 1691, 128, 36, 6, 1, false⟩,
   ⟨1691, 1755, 128, 35, 5, 1, false⟩, ⟨1755, 1819, 128, 35, 5, 1, false⟩,
   ⟨1819, 1883, 128, 34, 5, 1, false⟩, ⟨1883, 1947, 128, 34, 5, 1, false⟩,
   ⟨1947, 2011, 128, 33, 5, 1, false⟩, ⟨2011, 2075, 128, 33, 5, 1, false⟩,
   ⟨2075, 2139, 128, 32, 6, 0, false⟩, ⟨2139, 2203, 128, 32, 5, 0, false⟩,
   ⟨2203, 2331, 128, 31, 7, 1, false⟩, ⟨2331, 2459, 128, 30, 6, 1, false⟩,
   ⟨2459, 2587, 128, 29, 7, 0, false⟩, ⟨2587, 2715, 128, 28, 5, 0, false⟩,
   ⟨2715, 2843, 128, 27, 5, 0, false⟩, ⟨2843, 2971, 128, 26, 5, 0, false⟩,
   ⟨2971, 3099, 128, 25, 5, 0, false⟩, ⟨3099, 3227, 128, 24, 4, 0, false⟩,
   ⟨3227, 3355, 128, 23, 4, 0, false⟩, ⟨3355, 3483, 128, 22, 4, 0, false⟩,
   ⟨3483, 3611, 128, 21, 4, 0, false⟩, ⟨3611, 3867, 128, 20, 7, 0, false⟩,
   ⟨3867, 4123, 128, 18, 6, 0, false⟩, ⟨4123, 4379, 128, 16, 5, 0, false⟩,
   ⟨4379, 4635, 128, 14, 5, 0, false⟩, ⟨4635, 4891, 128, 12, 5, 0, false⟩,
   ⟨4891, 5147, 128, 10, 4, 0, false⟩, ⟨5147, 5403, 128, 8, 4, 0, false⟩,
   ⟨5403, 5659, 128, 6, 4, 0, false⟩, ⟨11318, 11803, 256, 4, 3, 0, false⟩,
   ⟨11803, 12288, 256, 2, 2, 0, false⟩]
theorem pcp052_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 4 48 1 12288 256 774 128 pcp052_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od4_s1_68 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od4_s1 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 4
        774 128 12288 256) :=
  pcp052_oddSeg 4 774 128 (by decide) 12288 256 (by decide)
    pcp052_od4_s1_boxes rfl pcp052_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
