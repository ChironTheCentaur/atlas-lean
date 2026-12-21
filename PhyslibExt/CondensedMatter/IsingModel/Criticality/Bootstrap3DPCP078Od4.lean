/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP078Core

/-!
# Parent Odd Continuum Chunk 4 for `[1021/2000,64/125]x[103/80,519/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp078_od4_s0_0 :
    pcp078_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_1 :
    pcp078_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_2 :
    pcp078_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_3 :
    pcp078_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_4 :
    pcp078_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_5 :
    pcp078_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_6 :
    pcp078_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_7 :
    pcp078_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_8 :
    pcp078_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_9 :
    pcp078_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_10 :
    pcp078_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_11 :
    pcp078_odBoxOk 4
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_12 :
    pcp078_odBoxOk 4
      ⟨378, 379, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_13 :
    pcp078_odBoxOk 4
      ⟨1516, 1517, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_14 :
    pcp078_odBoxOk 4
      ⟨3034, 3035, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s0_15 :
    pcp078_odBoxOk 4
      ⟨3035, 3036, 512, 49, 17, 2, false⟩ = true := by
  decide +kernel
def pcp078_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 1, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 12, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨188, 189, 32, 43, 12, 1, false⟩, ⟨378, 379, 64, 43, 13, 1, false⟩,
   ⟨1516, 1517, 256, 49, 13, 1, false⟩, ⟨3034, 3035, 512, 49, 14, 1, false⟩,
   ⟨3035, 3036, 512, 49, 17, 2, false⟩]
theorem pcp078_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp078_pPos pcp078_pNeg pcp078_pPosCol pcp078_pNegCol
      1021 1024 2575 2595 2000 4 48 1 3036 512 40 8 pcp078_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp078_od4_s0 :
    OnRect 1021 1024 2575 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp078_alpha 48 1 4
        40 8 3036 512) :=
  pcp078_oddSeg 4 40 8 (by decide) 3036 512 (by decide)
    pcp078_od4_s0_boxes rfl pcp078_od4_s0_ok

theorem pcp078_od4_s1_0 :
    pcp078_odBoxOk 4
      ⟨1586, 1587, 256, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_1 :
    pcp078_odBoxOk 4
      ⟨1587, 1589, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_2 :
    pcp078_odBoxOk 4
      ⟨1589, 1593, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_3 :
    pcp078_odBoxOk 4
      ⟨1593, 1601, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_4 :
    pcp078_odBoxOk 4
      ⟨1601, 1609, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_5 :
    pcp078_odBoxOk 4
      ⟨1609, 1625, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_6 :
    pcp078_odBoxOk 4
      ⟨1625, 1641, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_7 :
    pcp078_odBoxOk 4
      ⟨1641, 1657, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_8 :
    pcp078_odBoxOk 4
      ⟨1657, 1673, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_9 :
    pcp078_odBoxOk 4
      ⟨1673, 1689, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_10 :
    pcp078_odBoxOk 4
      ⟨1689, 1721, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_11 :
    pcp078_odBoxOk 4
      ⟨1721, 1753, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_12 :
    pcp078_odBoxOk 4
      ⟨1753, 1785, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_13 :
    pcp078_odBoxOk 4
      ⟨1785, 1817, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_14 :
    pcp078_odBoxOk 4
      ⟨1817, 1849, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_15 :
    pcp078_odBoxOk 4
      ⟨1849, 1881, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_16 :
    pcp078_odBoxOk 4
      ⟨1881, 1913, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_17 :
    pcp078_odBoxOk 4
      ⟨1913, 1945, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_18 :
    pcp078_odBoxOk 4
      ⟨1945, 1977, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_19 :
    pcp078_odBoxOk 4
      ⟨1977, 2009, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_20 :
    pcp078_odBoxOk 4
      ⟨2009, 2041, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_21 :
    pcp078_odBoxOk 4
      ⟨2041, 2073, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_22 :
    pcp078_odBoxOk 4
      ⟨2073, 2137, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_23 :
    pcp078_odBoxOk 4
      ⟨2137, 2201, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_24 :
    pcp078_odBoxOk 4
      ⟨2201, 2265, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_25 :
    pcp078_odBoxOk 4
      ⟨2265, 2329, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_26 :
    pcp078_odBoxOk 4
      ⟨2329, 2393, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_27 :
    pcp078_odBoxOk 4
      ⟨2393, 2457, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_28 :
    pcp078_odBoxOk 4
      ⟨2457, 2521, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_29 :
    pcp078_odBoxOk 4
      ⟨2521, 2585, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_30 :
    pcp078_odBoxOk 4
      ⟨2585, 2649, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_31 :
    pcp078_odBoxOk 4
      ⟨2649, 2713, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_32 :
    pcp078_odBoxOk 4
      ⟨2713, 2777, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_33 :
    pcp078_odBoxOk 4
      ⟨2777, 2841, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_34 :
    pcp078_odBoxOk 4
      ⟨2841, 2905, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_35 :
    pcp078_odBoxOk 4
      ⟨2905, 2969, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_36 :
    pcp078_odBoxOk 4
      ⟨2969, 3033, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_37 :
    pcp078_odBoxOk 4
      ⟨3033, 3097, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_38 :
    pcp078_odBoxOk 4
      ⟨3097, 3161, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_39 :
    pcp078_odBoxOk 4
      ⟨3161, 3225, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_40 :
    pcp078_odBoxOk 4
      ⟨3225, 3289, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_41 :
    pcp078_odBoxOk 4
      ⟨3289, 3353, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_42 :
    pcp078_odBoxOk 4
      ⟨3353, 3417, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_43 :
    pcp078_odBoxOk 4
      ⟨3417, 3545, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_44 :
    pcp078_odBoxOk 4
      ⟨3545, 3673, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_45 :
    pcp078_odBoxOk 4
      ⟨3673, 3801, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_46 :
    pcp078_odBoxOk 4
      ⟨3801, 3929, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_47 :
    pcp078_odBoxOk 4
      ⟨3929, 4057, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_48 :
    pcp078_odBoxOk 4
      ⟨4057, 4185, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_49 :
    pcp078_odBoxOk 4
      ⟨4185, 4313, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_50 :
    pcp078_odBoxOk 4
      ⟨4313, 4441, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_51 :
    pcp078_odBoxOk 4
      ⟨4441, 4569, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_52 :
    pcp078_odBoxOk 4
      ⟨4569, 4697, 256, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_53 :
    pcp078_odBoxOk 4
      ⟨4697, 4953, 256, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_54 :
    pcp078_odBoxOk 4
      ⟨4953, 5209, 256, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_55 :
    pcp078_odBoxOk 4
      ⟨5209, 5465, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_56 :
    pcp078_odBoxOk 4
      ⟨5465, 5721, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_57 :
    pcp078_odBoxOk 4
      ⟨5721, 5977, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_58 :
    pcp078_odBoxOk 4
      ⟨5977, 6233, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_59 :
    pcp078_odBoxOk 4
      ⟨6233, 6489, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_60 :
    pcp078_odBoxOk 4
      ⟨6489, 6745, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_61 :
    pcp078_odBoxOk 4
      ⟨6745, 7001, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_62 :
    pcp078_odBoxOk 4
      ⟨7001, 7513, 256, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_63 :
    pcp078_odBoxOk 4
      ⟨7513, 8025, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_64 :
    pcp078_odBoxOk 4
      ⟨8025, 8537, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_65 :
    pcp078_odBoxOk 4
      ⟨8537, 9049, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_66 :
    pcp078_odBoxOk 4
      ⟨9049, 9561, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_67 :
    pcp078_odBoxOk 4
      ⟨9561, 10073, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_68 :
    pcp078_odBoxOk 4
      ⟨10073, 10585, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_69 :
    pcp078_odBoxOk 4
      ⟨10585, 11097, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_70 :
    pcp078_odBoxOk 4
      ⟨11097, 11609, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od4_s1_71 :
    pcp078_odBoxOk 4
      ⟨11609, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp078_od4_s1_boxes : List OddFastBox :=
  [⟨1586, 1587, 256, 48, 11, 1, false⟩, ⟨1587, 1589, 256, 42, 11, 1, false⟩,
   ⟨1589, 1593, 256, 42, 11, 1, false⟩, ⟨1593, 1601, 256, 42, 11, 1, false⟩,
   ⟨1601, 1609, 256, 42, 10, 1, false⟩, ⟨1609, 1625, 256, 42, 12, 1, false⟩,
   ⟨1625, 1641, 256, 42, 10, 1, false⟩, ⟨1641, 1657, 256, 42, 9, 1, false⟩,
   ⟨1657, 1673, 256, 42, 9, 1, false⟩, ⟨1673, 1689, 256, 42, 8, 1, false⟩,
   ⟨1689, 1721, 256, 42, 11, 1, false⟩, ⟨1721, 1753, 256, 42, 9, 1, false⟩,
   ⟨1753, 1785, 256, 42, 8, 1, false⟩, ⟨1785, 1817, 256, 42, 8, 1, false⟩,
   ⟨1817, 1849, 256, 41, 8, 1, false⟩, ⟨1849, 1881, 256, 41, 7, 1, false⟩,
   ⟨1881, 1913, 256, 41, 7, 1, false⟩, ⟨1913, 1945, 256, 41, 7, 1, false⟩,
   ⟨1945, 1977, 256, 41, 7, 1, false⟩, ⟨1977, 2009, 256, 41, 7, 1, false⟩,
   ⟨2009, 2041, 256, 41, 7, 1, false⟩, ⟨2041, 2073, 256, 41, 7, 1, false⟩,
   ⟨2073, 2137, 256, 40, 9, 1, false⟩, ⟨2137, 2201, 256, 40, 8, 1, false⟩,
   ⟨2201, 2265, 256, 40, 8, 1, false⟩, ⟨2265, 2329, 256, 40, 7, 1, false⟩,
   ⟨2329, 2393, 256, 39, 7, 1, false⟩, ⟨2393, 2457, 256, 39, 7, 1, false⟩,
   ⟨2457, 2521, 256, 39, 7, 1, false⟩, ⟨2521, 2585, 256, 39, 7, 1, false⟩,
   ⟨2585, 2649, 256, 38, 7, 1, false⟩, ⟨2649, 2713, 256, 38, 7, 1, false⟩,
   ⟨2713, 2777, 256, 38, 7, 1, false⟩, ⟨2777, 2841, 256, 38, 7, 1, false⟩,
   ⟨2841, 2905, 256, 37, 6, 1, false⟩, ⟨2905, 2969, 256, 37, 6, 1, false⟩,
   ⟨2969, 3033, 256, 37, 6, 1, false⟩, ⟨3033, 3097, 256, 37, 6, 1, false⟩,
   ⟨3097, 3161, 256, 36, 6, 1, false⟩, ⟨3161, 3225, 256, 36, 5, 1, false⟩,
   ⟨3225, 3289, 256, 36, 5, 1, false⟩, ⟨3289, 3353, 256, 36, 5, 1, false⟩,
   ⟨3353, 3417, 256, 35, 5, 1, false⟩, ⟨3417, 3545, 256, 35, 8, 1, false⟩,
   ⟨3545, 3673, 256, 35, 7, 1, false⟩, ⟨3673, 3801, 256, 34, 6, 1, false⟩,
   ⟨3801, 3929, 256, 34, 6, 1, false⟩, ⟨3929, 4057, 256, 33, 5, 1, false⟩,
   ⟨4057, 4185, 256, 33, 5, 1, false⟩, ⟨4185, 4313, 256, 32, 5, 1, false⟩,
   ⟨4313, 4441, 256, 32, 5, 1, false⟩, ⟨4441, 4569, 256, 31, 5, 1, false⟩,
   ⟨4569, 4697, 256, 31, 4, 1, false⟩, ⟨4697, 4953, 256, 30, 7, 1, false⟩,
   ⟨4953, 5209, 256, 29, 6, 1, false⟩, ⟨5209, 5465, 256, 28, 5, 1, false⟩,
   ⟨5465, 5721, 256, 27, 6, 0, false⟩, ⟨5721, 5977, 256, 26, 5, 0, false⟩,
   ⟨5977, 6233, 256, 25, 5, 0, false⟩, ⟨6233, 6489, 256, 24, 5, 0, false⟩,
   ⟨6489, 6745, 256, 23, 4, 0, false⟩, ⟨6745, 7001, 256, 22, 4, 0, false⟩,
   ⟨7001, 7513, 256, 21, 6, 1, false⟩, ⟨7513, 8025, 256, 19, 6, 0, false⟩,
   ⟨8025, 8537, 256, 17, 5, 0, false⟩, ⟨8537, 9049, 256, 15, 5, 0, false⟩,
   ⟨9049, 9561, 256, 13, 5, 0, false⟩, ⟨9561, 10073, 256, 11, 4, 0, false⟩,
   ⟨10073, 10585, 256, 9, 4, 0, false⟩, ⟨10585, 11097, 256, 7, 4, 0, false⟩,
   ⟨11097, 11609, 256, 5, 4, 0, false⟩, ⟨11609, 12288, 256, 3, 3, 0, false⟩]
theorem pcp078_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp078_pPos pcp078_pNeg pcp078_pPosCol pcp078_pNegCol
      1021 1024 2575 2595 2000 4 48 1 12288 256 1586 256 pcp078_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od4_s1_71 <|
  checkOddSegFast_nil (by decide)

theorem pcp078_od4_s1 :
    OnRect 1021 1024 2575 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp078_alpha 48 1 4
        1586 256 12288 256) :=
  pcp078_oddSeg 4 1586 256 (by decide) 12288 256 (by decide)
    pcp078_od4_s1_boxes rfl pcp078_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
