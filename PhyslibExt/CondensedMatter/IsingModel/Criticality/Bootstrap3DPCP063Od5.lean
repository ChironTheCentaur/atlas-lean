/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP063Core

/-!
# Parent Odd Continuum Chunk 5 for `[1027/2000,103/200]x[6/5,121/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp063_od5_s0_0 :
    pcp063_odBoxOk 5
      ⟨48, 49, 8, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od5_s0_1 :
    pcp063_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od5_s0_2 :
    pcp063_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od5_s0_3 :
    pcp063_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od5_s0_4 :
    pcp063_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od5_s0_5 :
    pcp063_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od5_s0_6 :
    pcp063_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp063_od5_s0_7 :
    pcp063_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp063_od5_s0_8 :
    pcp063_odBoxOk 5
      ⟨1632, 1633, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
def pcp063_od5_s0_boxes : List OddFastBox :=
  [⟨48, 49, 8, 42, 13, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩, ⟨99, 100, 16, 42, 11, 1, true⟩,
   ⟨200, 201, 32, 42, 10, 1, true⟩, ⟨201, 202, 32, 42, 11, 1, true⟩,
   ⟨202, 203, 32, 42, 12, 1, true⟩, ⟨406, 407, 64, 42, 12, 1, true⟩,
   ⟨407, 408, 64, 42, 13, 4, true⟩, ⟨1632, 1633, 256, 48, 14, 4, true⟩]
theorem pcp063_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 5 48 1 1633 256 48 8 pcp063_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp063_od5_s0 :
    OnRect 1027 1030 2400 2420 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp063_alpha 48 1 5
        48 8 1633 256) :=
  pcp063_oddSeg 5 48 8 (by decide) 1633 256 (by decide)
    pcp063_od5_s0_boxes rfl pcp063_od5_s0_ok

theorem pcp063_od5_s1_0 :
    pcp063_odBoxOk 5
      ⟨1697, 1699, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_1 :
    pcp063_odBoxOk 5
      ⟨1699, 1703, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_2 :
    pcp063_odBoxOk 5
      ⟨1703, 1707, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_3 :
    pcp063_odBoxOk 5
      ⟨1707, 1715, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_4 :
    pcp063_odBoxOk 5
      ⟨1715, 1723, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_5 :
    pcp063_odBoxOk 5
      ⟨1723, 1731, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_6 :
    pcp063_odBoxOk 5
      ⟨1731, 1739, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_7 :
    pcp063_odBoxOk 5
      ⟨1739, 1747, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_8 :
    pcp063_odBoxOk 5
      ⟨1747, 1755, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_9 :
    pcp063_odBoxOk 5
      ⟨1755, 1763, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_10 :
    pcp063_odBoxOk 5
      ⟨1763, 1771, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_11 :
    pcp063_odBoxOk 5
      ⟨1771, 1787, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_12 :
    pcp063_odBoxOk 5
      ⟨1787, 1803, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_13 :
    pcp063_odBoxOk 5
      ⟨1803, 1819, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_14 :
    pcp063_odBoxOk 5
      ⟨1819, 1835, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_15 :
    pcp063_odBoxOk 5
      ⟨1835, 1851, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_16 :
    pcp063_odBoxOk 5
      ⟨1851, 1867, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_17 :
    pcp063_odBoxOk 5
      ⟨1867, 1883, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_18 :
    pcp063_odBoxOk 5
      ⟨1883, 1899, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_19 :
    pcp063_odBoxOk 5
      ⟨1899, 1915, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_20 :
    pcp063_odBoxOk 5
      ⟨1915, 1931, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_21 :
    pcp063_odBoxOk 5
      ⟨1931, 1947, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_22 :
    pcp063_odBoxOk 5
      ⟨1947, 1963, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_23 :
    pcp063_odBoxOk 5
      ⟨1963, 1979, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_24 :
    pcp063_odBoxOk 5
      ⟨1979, 1995, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_25 :
    pcp063_odBoxOk 5
      ⟨1995, 2011, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_26 :
    pcp063_odBoxOk 5
      ⟨2011, 2019, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_27 :
    pcp063_odBoxOk 5
      ⟨2019, 2027, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_28 :
    pcp063_odBoxOk 5
      ⟨2027, 2035, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_29 :
    pcp063_odBoxOk 5
      ⟨2035, 2043, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_30 :
    pcp063_odBoxOk 5
      ⟨2043, 2051, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_31 :
    pcp063_odBoxOk 5
      ⟨2051, 2059, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_32 :
    pcp063_odBoxOk 5
      ⟨2059, 2067, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_33 :
    pcp063_odBoxOk 5
      ⟨2067, 2075, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_34 :
    pcp063_odBoxOk 5
      ⟨2075, 2083, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_35 :
    pcp063_odBoxOk 5
      ⟨2083, 2091, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_36 :
    pcp063_odBoxOk 5
      ⟨2091, 2099, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_37 :
    pcp063_odBoxOk 5
      ⟨2099, 2107, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_38 :
    pcp063_odBoxOk 5
      ⟨2107, 2115, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_39 :
    pcp063_odBoxOk 5
      ⟨2115, 2123, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_40 :
    pcp063_odBoxOk 5
      ⟨2123, 2131, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_41 :
    pcp063_odBoxOk 5
      ⟨2131, 2139, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_42 :
    pcp063_odBoxOk 5
      ⟨2139, 2147, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_43 :
    pcp063_odBoxOk 5
      ⟨2147, 2163, 256, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_44 :
    pcp063_odBoxOk 5
      ⟨2163, 2179, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_45 :
    pcp063_odBoxOk 5
      ⟨2179, 2195, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_46 :
    pcp063_odBoxOk 5
      ⟨2195, 2211, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_47 :
    pcp063_odBoxOk 5
      ⟨2211, 2227, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_48 :
    pcp063_odBoxOk 5
      ⟨2227, 2243, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_49 :
    pcp063_odBoxOk 5
      ⟨2243, 2259, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_50 :
    pcp063_odBoxOk 5
      ⟨2259, 2275, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_51 :
    pcp063_odBoxOk 5
      ⟨2275, 2291, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_52 :
    pcp063_odBoxOk 5
      ⟨2291, 2307, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_53 :
    pcp063_odBoxOk 5
      ⟨2307, 2323, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_54 :
    pcp063_odBoxOk 5
      ⟨2323, 2339, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_55 :
    pcp063_odBoxOk 5
      ⟨2339, 2355, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_56 :
    pcp063_odBoxOk 5
      ⟨2355, 2387, 256, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_57 :
    pcp063_odBoxOk 5
      ⟨2387, 2419, 256, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_58 :
    pcp063_odBoxOk 5
      ⟨2419, 2451, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_59 :
    pcp063_odBoxOk 5
      ⟨2451, 2483, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_60 :
    pcp063_odBoxOk 5
      ⟨2483, 2515, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_61 :
    pcp063_odBoxOk 5
      ⟨2515, 2547, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_62 :
    pcp063_odBoxOk 5
      ⟨2547, 2579, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_63 :
    pcp063_odBoxOk 5
      ⟨2579, 2611, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_64 :
    pcp063_odBoxOk 5
      ⟨2611, 2643, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_65 :
    pcp063_odBoxOk 5
      ⟨2643, 2675, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_66 :
    pcp063_odBoxOk 5
      ⟨2675, 2707, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_67 :
    pcp063_odBoxOk 5
      ⟨2707, 2739, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_68 :
    pcp063_odBoxOk 5
      ⟨2739, 2803, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_69 :
    pcp063_odBoxOk 5
      ⟨2803, 2867, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_70 :
    pcp063_odBoxOk 5
      ⟨2867, 2931, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_71 :
    pcp063_odBoxOk 5
      ⟨2931, 2995, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_72 :
    pcp063_odBoxOk 5
      ⟨2995, 3059, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_73 :
    pcp063_odBoxOk 5
      ⟨3059, 3123, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_74 :
    pcp063_odBoxOk 5
      ⟨3123, 3187, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_75 :
    pcp063_odBoxOk 5
      ⟨3187, 3251, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_76 :
    pcp063_odBoxOk 5
      ⟨3251, 3315, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_77 :
    pcp063_odBoxOk 5
      ⟨3315, 3379, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_78 :
    pcp063_odBoxOk 5
      ⟨3379, 3443, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_79 :
    pcp063_odBoxOk 5
      ⟨3443, 3507, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_80 :
    pcp063_odBoxOk 5
      ⟨3507, 3635, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_81 :
    pcp063_odBoxOk 5
      ⟨3635, 3763, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_82 :
    pcp063_odBoxOk 5
      ⟨3763, 3891, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_83 :
    pcp063_odBoxOk 5
      ⟨3891, 4019, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_84 :
    pcp063_odBoxOk 5
      ⟨4019, 4147, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_85 :
    pcp063_odBoxOk 5
      ⟨4147, 4275, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_86 :
    pcp063_odBoxOk 5
      ⟨4275, 4403, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_87 :
    pcp063_odBoxOk 5
      ⟨4403, 4531, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_88 :
    pcp063_odBoxOk 5
      ⟨4531, 4659, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_89 :
    pcp063_odBoxOk 5
      ⟨4659, 4787, 256, 30, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_90 :
    pcp063_odBoxOk 5
      ⟨4787, 4915, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_91 :
    pcp063_odBoxOk 5
      ⟨4915, 5043, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_92 :
    pcp063_odBoxOk 5
      ⟨5043, 5299, 256, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_93 :
    pcp063_odBoxOk 5
      ⟨5299, 5555, 256, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_94 :
    pcp063_odBoxOk 5
      ⟨5555, 5811, 256, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_95 :
    pcp063_odBoxOk 5
      ⟨5811, 6067, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_96 :
    pcp063_odBoxOk 5
      ⟨6067, 6323, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_97 :
    pcp063_odBoxOk 5
      ⟨6323, 6579, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_98 :
    pcp063_odBoxOk 5
      ⟨6579, 6835, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_99 :
    pcp063_odBoxOk 5
      ⟨6835, 7091, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_100 :
    pcp063_odBoxOk 5
      ⟨7091, 7347, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_101 :
    pcp063_odBoxOk 5
      ⟨7347, 7603, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_102 :
    pcp063_odBoxOk 5
      ⟨7603, 7859, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_103 :
    pcp063_odBoxOk 5
      ⟨7859, 8115, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_104 :
    pcp063_odBoxOk 5
      ⟨8115, 8371, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_105 :
    pcp063_odBoxOk 5
      ⟨8371, 8883, 256, 16, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_106 :
    pcp063_odBoxOk 5
      ⟨8883, 9395, 256, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_107 :
    pcp063_odBoxOk 5
      ⟨9395, 9907, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_108 :
    pcp063_odBoxOk 5
      ⟨9907, 10419, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_109 :
    pcp063_odBoxOk 5
      ⟨10419, 10931, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_110 :
    pcp063_odBoxOk 5
      ⟨10931, 11443, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_111 :
    pcp063_odBoxOk 5
      ⟨22886, 23731, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp063_od5_s1_112 :
    pcp063_odBoxOk 5
      ⟨23731, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp063_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨1697, 1699, 256, 42, 13, 1, false⟩, ⟨1699, 1703, 256, 42, 13, 1, false⟩,
   ⟨1703, 1707, 256, 42, 12, 1, false⟩, ⟨1707, 1715, 256, 42, 14, 1, false⟩,
   ⟨1715, 1723, 256, 42, 12, 1, false⟩, ⟨1723, 1731, 256, 42, 11, 1, false⟩,
   ⟨1731, 1739, 256, 42, 10, 1, false⟩, ⟨1739, 1747, 256, 42, 10, 1, false⟩,
   ⟨1747, 1755, 256, 42, 10, 1, false⟩, ⟨1755, 1763, 256, 42, 10, 1, false⟩,
   ⟨1763, 1771, 256, 42, 10, 1, false⟩, ⟨1771, 1787, 256, 42, 13, 1, false⟩,
   ⟨1787, 1803, 256, 42, 11, 1, false⟩, ⟨1803, 1819, 256, 41, 11, 1, false⟩,
   ⟨1819, 1835, 256, 41, 10, 1, false⟩, ⟨1835, 1851, 256, 41, 10, 1, false⟩,
   ⟨1851, 1867, 256, 41, 10, 1, false⟩, ⟨1867, 1883, 256, 41, 10, 1, false⟩,
   ⟨1883, 1899, 256, 41, 10, 1, false⟩, ⟨1899, 1915, 256, 41, 10, 1, false⟩,
   ⟨1915, 1931, 256, 41, 10, 1, false⟩, ⟨1931, 1947, 256, 41, 10, 1, false⟩,
   ⟨1947, 1963, 256, 41, 10, 1, false⟩, ⟨1963, 1979, 256, 41, 11, 1, false⟩,
   ⟨1979, 1995, 256, 41, 11, 1, false⟩, ⟨1995, 2011, 256, 41, 12, 1, false⟩,
   ⟨2011, 2019, 256, 41, 9, 1, false⟩, ⟨2019, 2027, 256, 41, 9, 1, false⟩,
   ⟨2027, 2035, 256, 41, 9, 1, false⟩, ⟨2035, 2043, 256, 41, 9, 1, false⟩,
   ⟨2043, 2051, 256, 41, 9, 1, false⟩, ⟨2051, 2059, 256, 40, 9, 1, false⟩,
   ⟨2059, 2067, 256, 40, 9, 1, false⟩, ⟨2067, 2075, 256, 40, 9, 1, false⟩,
   ⟨2075, 2083, 256, 40, 9, 1, false⟩, ⟨2083, 2091, 256, 40, 9, 1, false⟩,
   ⟨2091, 2099, 256, 40, 9, 1, false⟩, ⟨2099, 2107, 256, 40, 9, 1, false⟩,
   ⟨2107, 2115, 256, 40, 9, 1, false⟩, ⟨2115, 2123, 256, 40, 9, 1, false⟩,
   ⟨2123, 2131, 256, 40, 9, 1, false⟩, ⟨2131, 2139, 256, 40, 9, 1, false⟩,
   ⟨2139, 2147, 256, 40, 9, 1, false⟩, ⟨2147, 2163, 256, 40, 12, 1, false⟩,
   ⟨2163, 2179, 256, 40, 10, 1, false⟩, ⟨2179, 2195, 256, 40, 10, 1, false⟩,
   ⟨2195, 2211, 256, 40, 10, 1, false⟩, ⟨2211, 2227, 256, 40, 9, 1, false⟩,
   ⟨2227, 2243, 256, 40, 9, 1, false⟩, ⟨2243, 2259, 256, 40, 9, 1, false⟩,
   ⟨2259, 2275, 256, 40, 8, 1, false⟩, ⟨2275, 2291, 256, 40, 8, 1, false⟩,
   ⟨2291, 2307, 256, 40, 8, 1, false⟩, ⟨2307, 2323, 256, 39, 8, 1, false⟩,
   ⟨2323, 2339, 256, 39, 8, 1, false⟩, ⟨2339, 2355, 256, 39, 7, 1, false⟩,
   ⟨2355, 2387, 256, 39, 10, 1, false⟩, ⟨2387, 2419, 256, 39, 9, 1, false⟩,
   ⟨2419, 2451, 256, 39, 8, 1, false⟩, ⟨2451, 2483, 256, 39, 8, 1, false⟩]
def pcp063_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨2483, 2515, 256, 39, 7, 1, false⟩, ⟨2515, 2547, 256, 39, 7, 1, false⟩,
   ⟨2547, 2579, 256, 39, 7, 1, false⟩, ⟨2579, 2611, 256, 38, 7, 1, false⟩,
   ⟨2611, 2643, 256, 38, 7, 1, false⟩, ⟨2643, 2675, 256, 38, 6, 1, false⟩,
   ⟨2675, 2707, 256, 38, 6, 1, false⟩, ⟨2707, 2739, 256, 38, 6, 1, false⟩,
   ⟨2739, 2803, 256, 38, 9, 1, false⟩, ⟨2803, 2867, 256, 38, 7, 1, false⟩,
   ⟨2867, 2931, 256, 37, 7, 1, false⟩, ⟨2931, 2995, 256, 37, 7, 1, false⟩,
   ⟨2995, 3059, 256, 37, 6, 1, false⟩, ⟨3059, 3123, 256, 37, 6, 1, false⟩,
   ⟨3123, 3187, 256, 36, 6, 1, false⟩, ⟨3187, 3251, 256, 36, 5, 1, false⟩,
   ⟨3251, 3315, 256, 36, 5, 1, false⟩, ⟨3315, 3379, 256, 36, 5, 1, false⟩,
   ⟨3379, 3443, 256, 35, 5, 1, false⟩, ⟨3443, 3507, 256, 35, 5, 1, false⟩,
   ⟨3507, 3635, 256, 35, 8, 1, false⟩, ⟨3635, 3763, 256, 34, 7, 1, false⟩,
   ⟨3763, 3891, 256, 34, 6, 1, false⟩, ⟨3891, 4019, 256, 33, 6, 1, false⟩,
   ⟨4019, 4147, 256, 33, 5, 1, false⟩, ⟨4147, 4275, 256, 32, 5, 1, false⟩,
   ⟨4275, 4403, 256, 32, 5, 1, false⟩, ⟨4403, 4531, 256, 31, 5, 1, false⟩,
   ⟨4531, 4659, 256, 31, 5, 1, false⟩, ⟨4659, 4787, 256, 30, 9, 0, false⟩,
   ⟨4787, 4915, 256, 30, 6, 0, false⟩, ⟨4915, 5043, 256, 29, 5, 0, false⟩,
   ⟨5043, 5299, 256, 29, 8, 1, false⟩, ⟨5299, 5555, 256, 28, 6, 1, false⟩,
   ⟨5555, 5811, 256, 27, 6, 1, false⟩, ⟨5811, 6067, 256, 26, 6, 0, false⟩,
   ⟨6067, 6323, 256, 25, 5, 0, false⟩, ⟨6323, 6579, 256, 24, 5, 0, false⟩,
   ⟨6579, 6835, 256, 23, 5, 0, false⟩, ⟨6835, 7091, 256, 22, 5, 0, false⟩,
   ⟨7091, 7347, 256, 21, 4, 0, false⟩, ⟨7347, 7603, 256, 20, 4, 0, false⟩,
   ⟨7603, 7859, 256, 19, 4, 0, false⟩, ⟨7859, 8115, 256, 18, 4, 0, false⟩,
   ⟨8115, 8371, 256, 17, 4, 0, false⟩, ⟨8371, 8883, 256, 16, 10, 0, false⟩,
   ⟨8883, 9395, 256, 14, 6, 0, false⟩, ⟨9395, 9907, 256, 12, 5, 0, false⟩,
   ⟨9907, 10419, 256, 10, 5, 0, false⟩, ⟨10419, 10931, 256, 8, 5, 0, false⟩,
   ⟨10931, 11443, 256, 6, 4, 0, false⟩, ⟨22886, 23731, 512, 4, 4, 0, false⟩,
   ⟨23731, 24576, 512, 2, 2, 0, false⟩]
def pcp063_od5_s1_boxes : List OddFastBox :=
  pcp063_od5_s1_boxes_c0 ++ pcp063_od5_s1_boxes_c1
private theorem pcp063_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 5 48 1 24576 512
      2483 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 5 48 1 24576 512
      1697 256 (pcp063_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_59 <|
  hr
private theorem pcp063_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 5 48 1 24576 512
      2483 256 pcp063_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp063_od5_s1_112 <|
  checkOddSegFast_nil (by decide)
theorem pcp063_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp063_pPos pcp063_pNeg pcp063_pPosCol pcp063_pNegCol
      1027 1030 2400 2420 2000 5 48 1 24576 512
      1697 256 pcp063_od5_s1_boxes = true :=
  pcp063_od5_s1_ok_s0 <|
  pcp063_od5_s1_ok_last

theorem pcp063_od5_s1 :
    OnRect 1027 1030 2400 2420 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp063_alpha 48 1 5
        1697 256 24576 512) :=
  pcp063_oddSeg 5 1697 256 (by decide) 24576 512 (by decide)
    pcp063_od5_s1_boxes rfl pcp063_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
