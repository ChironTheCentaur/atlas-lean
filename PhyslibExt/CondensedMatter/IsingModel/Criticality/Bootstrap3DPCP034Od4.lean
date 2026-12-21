/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP034Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[33/25,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp034_od4_s0_0 :
    pcp034_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_1 :
    pcp034_odBoxOk 4
      ⟨81, 82, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_2 :
    pcp034_odBoxOk 4
      ⟨82, 83, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_3 :
    pcp034_odBoxOk 4
      ⟨83, 84, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_4 :
    pcp034_odBoxOk 4
      ⟨84, 85, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_5 :
    pcp034_odBoxOk 4
      ⟨85, 86, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_6 :
    pcp034_odBoxOk 4
      ⟨86, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_7 :
    pcp034_odBoxOk 4
      ⟨87, 88, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_8 :
    pcp034_odBoxOk 4
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_9 :
    pcp034_odBoxOk 4
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_10 :
    pcp034_odBoxOk 4
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_11 :
    pcp034_odBoxOk 4
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_12 :
    pcp034_odBoxOk 4
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_13 :
    pcp034_odBoxOk 4
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_14 :
    pcp034_odBoxOk 4
      ⟨364, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_15 :
    pcp034_odBoxOk 4
      ⟨365, 366, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_16 :
    pcp034_odBoxOk 4
      ⟨366, 367, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_17 :
    pcp034_odBoxOk 4
      ⟨1468, 1469, 256, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_18 :
    pcp034_odBoxOk 4
      ⟨5876, 5877, 1024, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s0_19 :
    pcp034_odBoxOk 4
      ⟨5877, 5878, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
def pcp034_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 13, 4, true⟩, ⟨81, 82, 16, 43, 11, 1, true⟩, ⟨82, 83, 16, 43, 11, 1, true⟩,
   ⟨83, 84, 16, 43, 10, 1, true⟩, ⟨84, 85, 16, 43, 10, 1, true⟩, ⟨85, 86, 16, 43, 10, 1, true⟩,
   ⟨86, 87, 16, 43, 11, 1, true⟩, ⟨87, 88, 16, 43, 11, 1, true⟩, ⟨176, 177, 32, 43, 10, 1, false⟩,
   ⟨177, 178, 32, 43, 10, 1, false⟩, ⟨178, 179, 32, 43, 11, 1, false⟩,
   ⟨179, 180, 32, 43, 11, 1, false⟩, ⟨180, 181, 32, 43, 11, 1, false⟩,
   ⟨181, 182, 32, 43, 12, 1, false⟩, ⟨364, 365, 64, 43, 11, 1, false⟩,
   ⟨365, 366, 64, 43, 12, 1, false⟩, ⟨366, 367, 64, 43, 15, 1, false⟩,
   ⟨1468, 1469, 256, 49, 14, 1, false⟩, ⟨5876, 5877, 1024, 49, 14, 1, false⟩,
   ⟨5877, 5878, 1024, 49, 18, 2, false⟩]
theorem pcp034_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 4 48 1 5878 1024 80 16 pcp034_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp034_od4_s0 :
    OnRect 515 517 1320 1330 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp034_alpha 48 1 4
        80 16 5878 1024) :=
  pcp034_oddSeg 4 80 16 (by decide) 5878 1024 (by decide)
    pcp034_od4_s0_boxes rfl pcp034_od4_s0_ok

theorem pcp034_od4_s1_0 :
    pcp034_odBoxOk 4
      ⟨3291, 3292, 512, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_1 :
    pcp034_odBoxOk 4
      ⟨1646, 1647, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_2 :
    pcp034_odBoxOk 4
      ⟨1647, 1649, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_3 :
    pcp034_odBoxOk 4
      ⟨1649, 1653, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_4 :
    pcp034_odBoxOk 4
      ⟨1653, 1661, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_5 :
    pcp034_odBoxOk 4
      ⟨1661, 1669, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_6 :
    pcp034_odBoxOk 4
      ⟨1669, 1677, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_7 :
    pcp034_odBoxOk 4
      ⟨1677, 1685, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_8 :
    pcp034_odBoxOk 4
      ⟨1685, 1693, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_9 :
    pcp034_odBoxOk 4
      ⟨1693, 1701, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_10 :
    pcp034_odBoxOk 4
      ⟨1701, 1709, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_11 :
    pcp034_odBoxOk 4
      ⟨1709, 1725, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_12 :
    pcp034_odBoxOk 4
      ⟨1725, 1741, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_13 :
    pcp034_odBoxOk 4
      ⟨1741, 1757, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_14 :
    pcp034_odBoxOk 4
      ⟨1757, 1773, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_15 :
    pcp034_odBoxOk 4
      ⟨1773, 1789, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_16 :
    pcp034_odBoxOk 4
      ⟨1789, 1805, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_17 :
    pcp034_odBoxOk 4
      ⟨1805, 1821, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_18 :
    pcp034_odBoxOk 4
      ⟨1821, 1837, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_19 :
    pcp034_odBoxOk 4
      ⟨1837, 1853, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_20 :
    pcp034_odBoxOk 4
      ⟨1853, 1869, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_21 :
    pcp034_odBoxOk 4
      ⟨1869, 1885, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_22 :
    pcp034_odBoxOk 4
      ⟨1885, 1901, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_23 :
    pcp034_odBoxOk 4
      ⟨1901, 1917, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_24 :
    pcp034_odBoxOk 4
      ⟨1917, 1933, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_25 :
    pcp034_odBoxOk 4
      ⟨1933, 1949, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_26 :
    pcp034_odBoxOk 4
      ⟨1949, 1965, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_27 :
    pcp034_odBoxOk 4
      ⟨1965, 1981, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_28 :
    pcp034_odBoxOk 4
      ⟨1981, 1997, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_29 :
    pcp034_odBoxOk 4
      ⟨1997, 2013, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_30 :
    pcp034_odBoxOk 4
      ⟨2013, 2029, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_31 :
    pcp034_odBoxOk 4
      ⟨2029, 2045, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_32 :
    pcp034_odBoxOk 4
      ⟨2045, 2077, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_33 :
    pcp034_odBoxOk 4
      ⟨2077, 2109, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_34 :
    pcp034_odBoxOk 4
      ⟨2109, 2141, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_35 :
    pcp034_odBoxOk 4
      ⟨2141, 2173, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_36 :
    pcp034_odBoxOk 4
      ⟨2173, 2205, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_37 :
    pcp034_odBoxOk 4
      ⟨2205, 2237, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_38 :
    pcp034_odBoxOk 4
      ⟨2237, 2269, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_39 :
    pcp034_odBoxOk 4
      ⟨2269, 2301, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_40 :
    pcp034_odBoxOk 4
      ⟨2301, 2333, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_41 :
    pcp034_odBoxOk 4
      ⟨2333, 2365, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_42 :
    pcp034_odBoxOk 4
      ⟨2365, 2397, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_43 :
    pcp034_odBoxOk 4
      ⟨2397, 2429, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_44 :
    pcp034_odBoxOk 4
      ⟨2429, 2461, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_45 :
    pcp034_odBoxOk 4
      ⟨2461, 2493, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_46 :
    pcp034_odBoxOk 4
      ⟨2493, 2525, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_47 :
    pcp034_odBoxOk 4
      ⟨2525, 2557, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_48 :
    pcp034_odBoxOk 4
      ⟨2557, 2589, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_49 :
    pcp034_odBoxOk 4
      ⟨2589, 2621, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_50 :
    pcp034_odBoxOk 4
      ⟨2621, 2653, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_51 :
    pcp034_odBoxOk 4
      ⟨2653, 2685, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_52 :
    pcp034_odBoxOk 4
      ⟨2685, 2717, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_53 :
    pcp034_odBoxOk 4
      ⟨2717, 2749, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_54 :
    pcp034_odBoxOk 4
      ⟨2749, 2781, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_55 :
    pcp034_odBoxOk 4
      ⟨2781, 2813, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_56 :
    pcp034_odBoxOk 4
      ⟨2813, 2845, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_57 :
    pcp034_odBoxOk 4
      ⟨2845, 2877, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_58 :
    pcp034_odBoxOk 4
      ⟨2877, 2909, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_59 :
    pcp034_odBoxOk 4
      ⟨2909, 2941, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_60 :
    pcp034_odBoxOk 4
      ⟨2941, 2973, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_61 :
    pcp034_odBoxOk 4
      ⟨2973, 3005, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_62 :
    pcp034_odBoxOk 4
      ⟨3005, 3037, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_63 :
    pcp034_odBoxOk 4
      ⟨3037, 3069, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_64 :
    pcp034_odBoxOk 4
      ⟨3069, 3101, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_65 :
    pcp034_odBoxOk 4
      ⟨3101, 3133, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_66 :
    pcp034_odBoxOk 4
      ⟨3133, 3165, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_67 :
    pcp034_odBoxOk 4
      ⟨3165, 3197, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_68 :
    pcp034_odBoxOk 4
      ⟨3197, 3261, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_69 :
    pcp034_odBoxOk 4
      ⟨3261, 3325, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_70 :
    pcp034_odBoxOk 4
      ⟨3325, 3389, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_71 :
    pcp034_odBoxOk 4
      ⟨3389, 3453, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_72 :
    pcp034_odBoxOk 4
      ⟨3453, 3517, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_73 :
    pcp034_odBoxOk 4
      ⟨3517, 3581, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_74 :
    pcp034_odBoxOk 4
      ⟨3581, 3645, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_75 :
    pcp034_odBoxOk 4
      ⟨3645, 3709, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_76 :
    pcp034_odBoxOk 4
      ⟨3709, 3773, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_77 :
    pcp034_odBoxOk 4
      ⟨3773, 3837, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_78 :
    pcp034_odBoxOk 4
      ⟨3837, 3901, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_79 :
    pcp034_odBoxOk 4
      ⟨3901, 3965, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_80 :
    pcp034_odBoxOk 4
      ⟨3965, 4029, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_81 :
    pcp034_odBoxOk 4
      ⟨4029, 4093, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_82 :
    pcp034_odBoxOk 4
      ⟨4093, 4157, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_83 :
    pcp034_odBoxOk 4
      ⟨4157, 4221, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_84 :
    pcp034_odBoxOk 4
      ⟨4221, 4285, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_85 :
    pcp034_odBoxOk 4
      ⟨4285, 4413, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_86 :
    pcp034_odBoxOk 4
      ⟨4413, 4541, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_87 :
    pcp034_odBoxOk 4
      ⟨4541, 4669, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_88 :
    pcp034_odBoxOk 4
      ⟨4669, 4797, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_89 :
    pcp034_odBoxOk 4
      ⟨4797, 4925, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_90 :
    pcp034_odBoxOk 4
      ⟨4925, 5053, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_91 :
    pcp034_odBoxOk 4
      ⟨5053, 5181, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_92 :
    pcp034_odBoxOk 4
      ⟨5181, 5309, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_93 :
    pcp034_odBoxOk 4
      ⟨5309, 5437, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_94 :
    pcp034_odBoxOk 4
      ⟨5437, 5565, 256, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_95 :
    pcp034_odBoxOk 4
      ⟨5565, 5693, 256, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_96 :
    pcp034_odBoxOk 4
      ⟨5693, 5821, 256, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_97 :
    pcp034_odBoxOk 4
      ⟨5821, 5949, 256, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_98 :
    pcp034_odBoxOk 4
      ⟨5949, 6077, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_99 :
    pcp034_odBoxOk 4
      ⟨6077, 6205, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_100 :
    pcp034_odBoxOk 4
      ⟨6205, 6461, 256, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_101 :
    pcp034_odBoxOk 4
      ⟨6461, 6717, 256, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_102 :
    pcp034_odBoxOk 4
      ⟨6717, 6973, 256, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_103 :
    pcp034_odBoxOk 4
      ⟨6973, 7229, 256, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_104 :
    pcp034_odBoxOk 4
      ⟨7229, 7485, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_105 :
    pcp034_odBoxOk 4
      ⟨7485, 7741, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_106 :
    pcp034_odBoxOk 4
      ⟨7741, 7997, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_107 :
    pcp034_odBoxOk 4
      ⟨7997, 8253, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_108 :
    pcp034_odBoxOk 4
      ⟨8253, 8509, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_109 :
    pcp034_odBoxOk 4
      ⟨8509, 8765, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_110 :
    pcp034_odBoxOk 4
      ⟨8765, 9021, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_111 :
    pcp034_odBoxOk 4
      ⟨9021, 9277, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_112 :
    pcp034_odBoxOk 4
      ⟨9277, 9533, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_113 :
    pcp034_odBoxOk 4
      ⟨9533, 9789, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_114 :
    pcp034_odBoxOk 4
      ⟨9789, 10045, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_115 :
    pcp034_odBoxOk 4
      ⟨10045, 10557, 256, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_116 :
    pcp034_odBoxOk 4
      ⟨10557, 11069, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_117 :
    pcp034_odBoxOk 4
      ⟨11069, 11581, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_118 :
    pcp034_odBoxOk 4
      ⟨23162, 23869, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od4_s1_119 :
    pcp034_odBoxOk 4
      ⟨23869, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp034_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3291, 3292, 512, 48, 11, 1, false⟩, ⟨1646, 1647, 256, 48, 11, 1, false⟩,
   ⟨1647, 1649, 256, 42, 11, 1, false⟩, ⟨1649, 1653, 256, 42, 11, 1, false⟩,
   ⟨1653, 1661, 256, 42, 13, 1, false⟩, ⟨1661, 1669, 256, 42, 11, 1, false⟩,
   ⟨1669, 1677, 256, 42, 10, 1, false⟩, ⟨1677, 1685, 256, 42, 10, 1, false⟩,
   ⟨1685, 1693, 256, 42, 9, 1, false⟩, ⟨1693, 1701, 256, 42, 9, 1, false⟩,
   ⟨1701, 1709, 256, 42, 9, 1, false⟩, ⟨1709, 1725, 256, 42, 11, 1, false⟩,
   ⟨1725, 1741, 256, 42, 10, 1, false⟩, ⟨1741, 1757, 256, 42, 9, 1, false⟩,
   ⟨1757, 1773, 256, 42, 9, 1, false⟩, ⟨1773, 1789, 256, 42, 9, 1, false⟩,
   ⟨1789, 1805, 256, 42, 9, 1, false⟩, ⟨1805, 1821, 256, 41, 9, 1, false⟩,
   ⟨1821, 1837, 256, 41, 9, 1, false⟩, ⟨1837, 1853, 256, 41, 8, 1, false⟩,
   ⟨1853, 1869, 256, 41, 8, 1, false⟩, ⟨1869, 1885, 256, 41, 8, 1, false⟩,
   ⟨1885, 1901, 256, 41, 7, 1, false⟩, ⟨1901, 1917, 256, 41, 7, 1, false⟩,
   ⟨1917, 1933, 256, 41, 7, 1, false⟩, ⟨1933, 1949, 256, 41, 7, 1, false⟩,
   ⟨1949, 1965, 256, 41, 7, 1, false⟩, ⟨1965, 1981, 256, 41, 7, 1, false⟩,
   ⟨1981, 1997, 256, 41, 7, 1, false⟩, ⟨1997, 2013, 256, 41, 7, 1, false⟩,
   ⟨2013, 2029, 256, 41, 7, 1, false⟩, ⟨2029, 2045, 256, 41, 7, 1, false⟩,
   ⟨2045, 2077, 256, 41, 11, 1, false⟩, ⟨2077, 2109, 256, 40, 9, 1, false⟩,
   ⟨2109, 2141, 256, 40, 9, 1, false⟩, ⟨2141, 2173, 256, 40, 9, 1, false⟩,
   ⟨2173, 2205, 256, 40, 9, 1, false⟩, ⟨2205, 2237, 256, 40, 8, 1, false⟩,
   ⟨2237, 2269, 256, 40, 8, 1, false⟩, ⟨2269, 2301, 256, 40, 8, 1, false⟩,
   ⟨2301, 2333, 256, 40, 7, 1, false⟩, ⟨2333, 2365, 256, 39, 7, 1, false⟩,
   ⟨2365, 2397, 256, 39, 7, 1, false⟩, ⟨2397, 2429, 256, 39, 7, 1, false⟩,
   ⟨2429, 2461, 256, 39, 7, 1, false⟩, ⟨2461, 2493, 256, 39, 7, 1, false⟩,
   ⟨2493, 2525, 256, 39, 7, 1, false⟩, ⟨2525, 2557, 256, 39, 7, 1, false⟩,
   ⟨2557, 2589, 256, 39, 7, 1, false⟩, ⟨2589, 2621, 256, 38, 7, 1, false⟩,
   ⟨2621, 2653, 256, 38, 7, 1, false⟩, ⟨2653, 2685, 256, 38, 7, 1, false⟩,
   ⟨2685, 2717, 256, 38, 7, 1, false⟩, ⟨2717, 2749, 256, 38, 7, 1, false⟩,
   ⟨2749, 2781, 256, 38, 7, 1, false⟩, ⟨2781, 2813, 256, 38, 7, 1, false⟩,
   ⟨2813, 2845, 256, 38, 7, 1, false⟩, ⟨2845, 2877, 256, 37, 7, 1, false⟩,
   ⟨2877, 2909, 256, 37, 6, 1, false⟩, ⟨2909, 2941, 256, 37, 6, 1, false⟩]
def pcp034_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨2941, 2973, 256, 37, 6, 1, false⟩, ⟨2973, 3005, 256, 37, 6, 1, false⟩,
   ⟨3005, 3037, 256, 37, 5, 1, false⟩, ⟨3037, 3069, 256, 37, 5, 1, false⟩,
   ⟨3069, 3101, 256, 37, 5, 1, false⟩, ⟨3101, 3133, 256, 36, 5, 1, false⟩,
   ⟨3133, 3165, 256, 36, 5, 1, false⟩, ⟨3165, 3197, 256, 36, 5, 1, false⟩,
   ⟨3197, 3261, 256, 36, 9, 1, false⟩, ⟨3261, 3325, 256, 36, 7, 1, false⟩,
   ⟨3325, 3389, 256, 36, 7, 1, false⟩, ⟨3389, 3453, 256, 35, 7, 1, false⟩,
   ⟨3453, 3517, 256, 35, 6, 1, false⟩, ⟨3517, 3581, 256, 35, 5, 1, false⟩,
   ⟨3581, 3645, 256, 35, 5, 1, false⟩, ⟨3645, 3709, 256, 34, 5, 1, false⟩,
   ⟨3709, 3773, 256, 34, 5, 1, false⟩, ⟨3773, 3837, 256, 34, 5, 1, false⟩,
   ⟨3837, 3901, 256, 34, 5, 1, false⟩, ⟨3901, 3965, 256, 33, 5, 1, false⟩,
   ⟨3965, 4029, 256, 33, 5, 1, false⟩, ⟨4029, 4093, 256, 33, 5, 1, false⟩,
   ⟨4093, 4157, 256, 33, 5, 1, false⟩, ⟨4157, 4221, 256, 32, 5, 1, false⟩,
   ⟨4221, 4285, 256, 32, 5, 1, false⟩, ⟨4285, 4413, 256, 32, 7, 1, false⟩,
   ⟨4413, 4541, 256, 31, 6, 1, false⟩, ⟨4541, 4669, 256, 31, 5, 1, false⟩,
   ⟨4669, 4797, 256, 30, 5, 1, false⟩, ⟨4797, 4925, 256, 30, 5, 1, false⟩,
   ⟨4925, 5053, 256, 29, 5, 1, false⟩, ⟨5053, 5181, 256, 29, 5, 1, false⟩,
   ⟨5181, 5309, 256, 28, 5, 1, false⟩, ⟨5309, 5437, 256, 28, 5, 1, false⟩,
   ⟨5437, 5565, 256, 27, 5, 1, false⟩, ⟨5565, 5693, 256, 27, 4, 1, false⟩,
   ⟨5693, 5821, 256, 26, 4, 1, false⟩, ⟨5821, 5949, 256, 26, 4, 1, false⟩,
   ⟨5949, 6077, 256, 25, 6, 0, false⟩, ⟨6077, 6205, 256, 25, 5, 0, false⟩,
   ⟨6205, 6461, 256, 24, 7, 1, false⟩, ⟨6461, 6717, 256, 23, 5, 1, false⟩,
   ⟨6717, 6973, 256, 22, 5, 1, false⟩, ⟨6973, 7229, 256, 21, 7, 0, false⟩,
   ⟨7229, 7485, 256, 20, 5, 0, false⟩, ⟨7485, 7741, 256, 19, 5, 0, false⟩,
   ⟨7741, 7997, 256, 18, 5, 0, false⟩, ⟨7997, 8253, 256, 17, 5, 0, false⟩,
   ⟨8253, 8509, 256, 16, 5, 0, false⟩, ⟨8509, 8765, 256, 15, 5, 0, false⟩,
   ⟨8765, 9021, 256, 14, 4, 0, false⟩, ⟨9021, 9277, 256, 13, 4, 0, false⟩,
   ⟨9277, 9533, 256, 12, 4, 0, false⟩, ⟨9533, 9789, 256, 11, 4, 0, false⟩,
   ⟨9789, 10045, 256, 10, 4, 0, false⟩, ⟨10045, 10557, 256, 9, 6, 1, false⟩,
   ⟨10557, 11069, 256, 7, 5, 0, false⟩, ⟨11069, 11581, 256, 5, 5, 0, false⟩,
   ⟨23162, 23869, 512, 3, 3, 0, false⟩, ⟨23869, 24576, 512, 2, 2, 0, false⟩]
def pcp034_od4_s1_boxes : List OddFastBox :=
  pcp034_od4_s1_boxes_c0 ++ pcp034_od4_s1_boxes_c1
private theorem pcp034_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 4 48 1 24576 512
      2941 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 4 48 1 24576 512
      3291 512 (pcp034_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_59 <|
  hr
private theorem pcp034_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 4 48 1 24576 512
      2941 256 pcp034_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od4_s1_119 <|
  checkOddSegFast_nil (by decide)
theorem pcp034_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 4 48 1 24576 512
      3291 512 pcp034_od4_s1_boxes = true :=
  pcp034_od4_s1_ok_s0 <|
  pcp034_od4_s1_ok_last

theorem pcp034_od4_s1 :
    OnRect 515 517 1320 1330 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp034_alpha 48 1 4
        3291 512 24576 512) :=
  pcp034_oddSeg 4 3291 512 (by decide) 24576 512 (by decide)
    pcp034_od4_s1_boxes rfl pcp034_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
