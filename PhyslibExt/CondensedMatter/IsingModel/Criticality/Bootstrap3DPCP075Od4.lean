/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP075Core

/-!
# Parent Odd Continuum Chunk 4 for `[509/1000,1021/2000]x[509/400,513/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp075_od4_s0_0 :
    pcp075_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_1 :
    pcp075_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_2 :
    pcp075_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_3 :
    pcp075_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_4 :
    pcp075_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_5 :
    pcp075_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_6 :
    pcp075_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_7 :
    pcp075_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_8 :
    pcp075_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_9 :
    pcp075_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_10 :
    pcp075_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_11 :
    pcp075_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_12 :
    pcp075_odBoxOk 4
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_13 :
    pcp075_odBoxOk 4
      ⟨379, 380, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_14 :
    pcp075_odBoxOk 4
      ⟨760, 761, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_15 :
    pcp075_odBoxOk 4
      ⟨3044, 3045, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s0_16 :
    pcp075_odBoxOk 4
      ⟨3045, 3046, 512, 49, 16, 2, false⟩ = true := by
  decide +kernel
def pcp075_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 1, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 9, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨378, 379, 64, 43, 11, 1, false⟩,
   ⟨379, 380, 64, 43, 12, 1, false⟩, ⟨760, 761, 128, 43, 13, 1, false⟩,
   ⟨3044, 3045, 512, 49, 14, 1, false⟩, ⟨3045, 3046, 512, 49, 16, 2, false⟩]
theorem pcp075_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp075_pPos pcp075_pNeg pcp075_pPosCol pcp075_pNegCol
      1018 1021 2545 2565 2000 4 48 1 3046 512 40 8 pcp075_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp075_od4_s0 :
    OnRect 1018 1021 2545 2565 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp075_alpha 48 1 4
        40 8 3046 512) :=
  pcp075_oddSeg 4 40 8 (by decide) 3046 512 (by decide)
    pcp075_od4_s0_boxes rfl pcp075_od4_s0_ok

theorem pcp075_od4_s1_0 :
    pcp075_odBoxOk 4
      ⟨1575, 1576, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_1 :
    pcp075_odBoxOk 4
      ⟨788, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_2 :
    pcp075_odBoxOk 4
      ⟨789, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_3 :
    pcp075_odBoxOk 4
      ⟨791, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_4 :
    pcp075_odBoxOk 4
      ⟨795, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_5 :
    pcp075_odBoxOk 4
      ⟨799, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_6 :
    pcp075_odBoxOk 4
      ⟨803, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_7 :
    pcp075_odBoxOk 4
      ⟨811, 819, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_8 :
    pcp075_odBoxOk 4
      ⟨819, 827, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_9 :
    pcp075_odBoxOk 4
      ⟨827, 835, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_10 :
    pcp075_odBoxOk 4
      ⟨835, 843, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_11 :
    pcp075_odBoxOk 4
      ⟨843, 859, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_12 :
    pcp075_odBoxOk 4
      ⟨859, 875, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_13 :
    pcp075_odBoxOk 4
      ⟨875, 891, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_14 :
    pcp075_odBoxOk 4
      ⟨891, 907, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_15 :
    pcp075_odBoxOk 4
      ⟨907, 923, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_16 :
    pcp075_odBoxOk 4
      ⟨923, 939, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_17 :
    pcp075_odBoxOk 4
      ⟨939, 955, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_18 :
    pcp075_odBoxOk 4
      ⟨955, 971, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_19 :
    pcp075_odBoxOk 4
      ⟨971, 987, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_20 :
    pcp075_odBoxOk 4
      ⟨987, 1003, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_21 :
    pcp075_odBoxOk 4
      ⟨1003, 1019, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_22 :
    pcp075_odBoxOk 4
      ⟨1019, 1035, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_23 :
    pcp075_odBoxOk 4
      ⟨1035, 1067, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_24 :
    pcp075_odBoxOk 4
      ⟨1067, 1099, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_25 :
    pcp075_odBoxOk 4
      ⟨1099, 1131, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_26 :
    pcp075_odBoxOk 4
      ⟨1131, 1163, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_27 :
    pcp075_odBoxOk 4
      ⟨1163, 1195, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_28 :
    pcp075_odBoxOk 4
      ⟨1195, 1227, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_29 :
    pcp075_odBoxOk 4
      ⟨1227, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_30 :
    pcp075_odBoxOk 4
      ⟨1259, 1291, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_31 :
    pcp075_odBoxOk 4
      ⟨1291, 1323, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_32 :
    pcp075_odBoxOk 4
      ⟨1323, 1355, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_33 :
    pcp075_odBoxOk 4
      ⟨1355, 1387, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_34 :
    pcp075_odBoxOk 4
      ⟨1387, 1419, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_35 :
    pcp075_odBoxOk 4
      ⟨1419, 1451, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_36 :
    pcp075_odBoxOk 4
      ⟨1451, 1483, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_37 :
    pcp075_odBoxOk 4
      ⟨1483, 1515, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_38 :
    pcp075_odBoxOk 4
      ⟨1515, 1547, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_39 :
    pcp075_odBoxOk 4
      ⟨1547, 1579, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_40 :
    pcp075_odBoxOk 4
      ⟨1579, 1611, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_41 :
    pcp075_odBoxOk 4
      ⟨1611, 1643, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_42 :
    pcp075_odBoxOk 4
      ⟨1643, 1675, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_43 :
    pcp075_odBoxOk 4
      ⟨1675, 1707, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_44 :
    pcp075_odBoxOk 4
      ⟨1707, 1771, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_45 :
    pcp075_odBoxOk 4
      ⟨1771, 1835, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_46 :
    pcp075_odBoxOk 4
      ⟨1835, 1899, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_47 :
    pcp075_odBoxOk 4
      ⟨1899, 1963, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_48 :
    pcp075_odBoxOk 4
      ⟨1963, 2027, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_49 :
    pcp075_odBoxOk 4
      ⟨2027, 2091, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_50 :
    pcp075_odBoxOk 4
      ⟨2091, 2155, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_51 :
    pcp075_odBoxOk 4
      ⟨2155, 2219, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_52 :
    pcp075_odBoxOk 4
      ⟨2219, 2283, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_53 :
    pcp075_odBoxOk 4
      ⟨2283, 2347, 128, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_54 :
    pcp075_odBoxOk 4
      ⟨2347, 2475, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_55 :
    pcp075_odBoxOk 4
      ⟨2475, 2603, 128, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_56 :
    pcp075_odBoxOk 4
      ⟨2603, 2731, 128, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_57 :
    pcp075_odBoxOk 4
      ⟨2731, 2859, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_58 :
    pcp075_odBoxOk 4
      ⟨2859, 2987, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_59 :
    pcp075_odBoxOk 4
      ⟨2987, 3115, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_60 :
    pcp075_odBoxOk 4
      ⟨3115, 3243, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_61 :
    pcp075_odBoxOk 4
      ⟨3243, 3371, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_62 :
    pcp075_odBoxOk 4
      ⟨3371, 3499, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_63 :
    pcp075_odBoxOk 4
      ⟨3499, 3755, 128, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_64 :
    pcp075_odBoxOk 4
      ⟨3755, 4011, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_65 :
    pcp075_odBoxOk 4
      ⟨4011, 4267, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_66 :
    pcp075_odBoxOk 4
      ⟨4267, 4523, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_67 :
    pcp075_odBoxOk 4
      ⟨4523, 4779, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_68 :
    pcp075_odBoxOk 4
      ⟨4779, 5035, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_69 :
    pcp075_odBoxOk 4
      ⟨5035, 5291, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_70 :
    pcp075_odBoxOk 4
      ⟨5291, 5547, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_71 :
    pcp075_odBoxOk 4
      ⟨5547, 5803, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp075_od4_s1_72 :
    pcp075_odBoxOk 4
      ⟨5803, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp075_od4_s1_boxes : List OddFastBox :=
  [⟨1575, 1576, 256, 48, 13, 1, false⟩, ⟨788, 789, 128, 42, 12, 1, false⟩,
   ⟨789, 791, 128, 42, 12, 1, false⟩, ⟨791, 795, 128, 42, 12, 1, false⟩,
   ⟨795, 799, 128, 42, 11, 1, false⟩, ⟨799, 803, 128, 42, 10, 1, false⟩,
   ⟨803, 811, 128, 42, 11, 1, false⟩, ⟨811, 819, 128, 42, 10, 1, false⟩,
   ⟨819, 827, 128, 42, 9, 1, false⟩, ⟨827, 835, 128, 42, 9, 1, false⟩,
   ⟨835, 843, 128, 42, 8, 1, false⟩, ⟨843, 859, 128, 42, 11, 1, false⟩,
   ⟨859, 875, 128, 42, 9, 1, false⟩, ⟨875, 891, 128, 42, 8, 1, false⟩,
   ⟨891, 907, 128, 42, 8, 1, false⟩, ⟨907, 923, 128, 41, 7, 1, false⟩,
   ⟨923, 939, 128, 41, 7, 1, false⟩, ⟨939, 955, 128, 41, 7, 1, false⟩,
   ⟨955, 971, 128, 41, 7, 1, false⟩, ⟨971, 987, 128, 41, 7, 1, false⟩,
   ⟨987, 1003, 128, 41, 7, 1, false⟩, ⟨1003, 1019, 128, 41, 7, 1, false⟩,
   ⟨1019, 1035, 128, 41, 7, 1, false⟩, ⟨1035, 1067, 128, 40, 9, 1, false⟩,
   ⟨1067, 1099, 128, 40, 8, 1, false⟩, ⟨1099, 1131, 128, 40, 8, 1, false⟩,
   ⟨1131, 1163, 128, 40, 7, 1, false⟩, ⟨1163, 1195, 128, 39, 7, 1, false⟩,
   ⟨1195, 1227, 128, 39, 7, 1, false⟩, ⟨1227, 1259, 128, 39, 7, 1, false⟩,
   ⟨1259, 1291, 128, 39, 7, 1, false⟩, ⟨1291, 1323, 128, 38, 7, 1, false⟩,
   ⟨1323, 1355, 128, 38, 7, 1, false⟩, ⟨1355, 1387, 128, 38, 7, 1, false⟩,
   ⟨1387, 1419, 128, 38, 6, 1, false⟩, ⟨1419, 1451, 128, 37, 6, 1, false⟩,
   ⟨1451, 1483, 128, 37, 6, 1, false⟩, ⟨1483, 1515, 128, 37, 6, 1, false⟩,
   ⟨1515, 1547, 128, 37, 6, 1, false⟩, ⟨1547, 1579, 128, 36, 6, 1, false⟩,
   ⟨1579, 1611, 128, 36, 5, 1, false⟩, ⟨1611, 1643, 128, 36, 5, 1, false⟩,
   ⟨1643, 1675, 128, 36, 5, 1, false⟩, ⟨1675, 1707, 128, 35, 5, 1, false⟩,
   ⟨1707, 1771, 128, 35, 8, 1, false⟩, ⟨1771, 1835, 128, 35, 7, 1, false⟩,
   ⟨1835, 1899, 128, 34, 6, 1, false⟩, ⟨1899, 1963, 128, 34, 6, 1, false⟩,
   ⟨1963, 2027, 128, 33, 5, 1, false⟩, ⟨2027, 2091, 128, 33, 5, 1, false⟩,
   ⟨2091, 2155, 128, 32, 5, 1, false⟩, ⟨2155, 2219, 128, 32, 5, 1, false⟩,
   ⟨2219, 2283, 128, 31, 5, 1, false⟩, ⟨2283, 2347, 128, 31, 4, 1, false⟩,
   ⟨2347, 2475, 128, 30, 7, 1, false⟩, ⟨2475, 2603, 128, 29, 6, 1, false⟩,
   ⟨2603, 2731, 128, 28, 5, 1, false⟩, ⟨2731, 2859, 128, 27, 6, 0, false⟩,
   ⟨2859, 2987, 128, 26, 5, 0, false⟩, ⟨2987, 3115, 128, 25, 5, 0, false⟩,
   ⟨3115, 3243, 128, 24, 5, 0, false⟩, ⟨3243, 3371, 128, 23, 4, 0, false⟩,
   ⟨3371, 3499, 128, 22, 4, 0, false⟩, ⟨3499, 3755, 128, 21, 6, 1, false⟩,
   ⟨3755, 4011, 128, 19, 6, 0, false⟩, ⟨4011, 4267, 128, 17, 5, 0, false⟩,
   ⟨4267, 4523, 128, 15, 5, 0, false⟩, ⟨4523, 4779, 128, 13, 5, 0, false⟩,
   ⟨4779, 5035, 128, 11, 4, 0, false⟩, ⟨5035, 5291, 128, 9, 4, 0, false⟩,
   ⟨5291, 5547, 128, 7, 4, 0, false⟩, ⟨5547, 5803, 128, 5, 4, 0, false⟩,
   ⟨5803, 6144, 128, 3, 3, 0, false⟩]
theorem pcp075_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp075_pPos pcp075_pNeg pcp075_pPosCol pcp075_pNegCol
      1018 1021 2545 2565 2000 4 48 1 6144 128 1575 256 pcp075_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp075_od4_s1_72 <|
  checkOddSegFast_nil (by decide)

theorem pcp075_od4_s1 :
    OnRect 1018 1021 2545 2565 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp075_alpha 48 1 4
        1575 256 6144 128) :=
  pcp075_oddSeg 4 1575 256 (by decide) 6144 128 (by decide)
    pcp075_od4_s1_boxes rfl pcp075_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
