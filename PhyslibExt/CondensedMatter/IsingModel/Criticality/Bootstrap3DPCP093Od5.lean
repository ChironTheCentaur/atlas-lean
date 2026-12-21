/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP093Core

/-!
# Parent Odd Continuum Chunk 5 for `[509/1000,1021/2000]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp093_od5_s0_0 :
    pcp093_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od5_s0_1 :
    pcp093_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od5_s0_2 :
    pcp093_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od5_s0_3 :
    pcp093_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od5_s0_4 :
    pcp093_odBoxOk 5
      ⟨100, 101, 16, 42, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp093_od5_s0_5 :
    pcp093_odBoxOk 5
      ⟨202, 203, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od5_s0_6 :
    pcp093_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od5_s0_7 :
    pcp093_odBoxOk 5
      ⟨204, 205, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od5_s0_8 :
    pcp093_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od5_s0_9 :
    pcp093_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp093_od5_s0_10 :
    pcp093_odBoxOk 5
      ⟨412, 413, 64, 42, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp093_od5_s0_11 :
    pcp093_odBoxOk 5
      ⟨826, 827, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp093_od5_s0_12 :
    pcp093_odBoxOk 5
      ⟨1654, 1655, 256, 48, 15, 5, true⟩ = true := by
  decide +kernel
def pcp093_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 9, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩,
   ⟨99, 100, 16, 42, 11, 1, true⟩, ⟨100, 101, 16, 42, 16, 4, true⟩,
   ⟨202, 203, 32, 42, 11, 1, true⟩, ⟨203, 204, 32, 42, 11, 1, true⟩,
   ⟨204, 205, 32, 42, 13, 1, true⟩, ⟨410, 411, 64, 42, 12, 1, true⟩,
   ⟨411, 412, 64, 42, 13, 1, true⟩, ⟨412, 413, 64, 42, 13, 4, true⟩,
   ⟨826, 827, 128, 42, 14, 4, true⟩, ⟨1654, 1655, 256, 48, 15, 5, true⟩]
theorem pcp093_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp093_pPos pcp093_pNeg pcp093_pPosCol pcp093_pNegCol
      1018 1021 2480 2500 2000 5 48 1 1655 256 96 16 pcp093_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp093_od5_s0 :
    OnRect 1018 1021 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp093_alpha 48 1 5
        96 16 1655 256) :=
  pcp093_oddSeg 5 96 16 (by decide) 1655 256 (by decide)
    pcp093_od5_s0_boxes rfl pcp093_od5_s0_ok

theorem pcp093_od5_s1_0 :
    pcp093_odBoxOk 5
      ⟨1735, 1737, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_1 :
    pcp093_odBoxOk 5
      ⟨1737, 1741, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_2 :
    pcp093_odBoxOk 5
      ⟨1741, 1745, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_3 :
    pcp093_odBoxOk 5
      ⟨1745, 1749, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_4 :
    pcp093_odBoxOk 5
      ⟨1749, 1753, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_5 :
    pcp093_odBoxOk 5
      ⟨1753, 1761, 256, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_6 :
    pcp093_odBoxOk 5
      ⟨1761, 1769, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_7 :
    pcp093_odBoxOk 5
      ⟨1769, 1777, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_8 :
    pcp093_odBoxOk 5
      ⟨1777, 1785, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_9 :
    pcp093_odBoxOk 5
      ⟨1785, 1793, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_10 :
    pcp093_odBoxOk 5
      ⟨1793, 1801, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_11 :
    pcp093_odBoxOk 5
      ⟨1801, 1809, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_12 :
    pcp093_odBoxOk 5
      ⟨1809, 1817, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_13 :
    pcp093_odBoxOk 5
      ⟨1817, 1825, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_14 :
    pcp093_odBoxOk 5
      ⟨1825, 1841, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_15 :
    pcp093_odBoxOk 5
      ⟨1841, 1857, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_16 :
    pcp093_odBoxOk 5
      ⟨1857, 1873, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_17 :
    pcp093_odBoxOk 5
      ⟨1873, 1889, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_18 :
    pcp093_odBoxOk 5
      ⟨1889, 1905, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_19 :
    pcp093_odBoxOk 5
      ⟨1905, 1921, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_20 :
    pcp093_odBoxOk 5
      ⟨1921, 1937, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_21 :
    pcp093_odBoxOk 5
      ⟨1937, 1953, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_22 :
    pcp093_odBoxOk 5
      ⟨1953, 1969, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_23 :
    pcp093_odBoxOk 5
      ⟨1969, 1985, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_24 :
    pcp093_odBoxOk 5
      ⟨1985, 2017, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_25 :
    pcp093_odBoxOk 5
      ⟨2017, 2049, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_26 :
    pcp093_odBoxOk 5
      ⟨2049, 2081, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_27 :
    pcp093_odBoxOk 5
      ⟨2081, 2113, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_28 :
    pcp093_odBoxOk 5
      ⟨2113, 2145, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_29 :
    pcp093_odBoxOk 5
      ⟨2145, 2177, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_30 :
    pcp093_odBoxOk 5
      ⟨2177, 2209, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_31 :
    pcp093_odBoxOk 5
      ⟨2209, 2241, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_32 :
    pcp093_odBoxOk 5
      ⟨2241, 2273, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_33 :
    pcp093_odBoxOk 5
      ⟨2273, 2305, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_34 :
    pcp093_odBoxOk 5
      ⟨2305, 2369, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_35 :
    pcp093_odBoxOk 5
      ⟨2369, 2433, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_36 :
    pcp093_odBoxOk 5
      ⟨2433, 2497, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_37 :
    pcp093_odBoxOk 5
      ⟨2497, 2561, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_38 :
    pcp093_odBoxOk 5
      ⟨2561, 2625, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_39 :
    pcp093_odBoxOk 5
      ⟨2625, 2689, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_40 :
    pcp093_odBoxOk 5
      ⟨2689, 2753, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_41 :
    pcp093_odBoxOk 5
      ⟨2753, 2817, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_42 :
    pcp093_odBoxOk 5
      ⟨2817, 2881, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_43 :
    pcp093_odBoxOk 5
      ⟨2881, 2945, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_44 :
    pcp093_odBoxOk 5
      ⟨2945, 3073, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_45 :
    pcp093_odBoxOk 5
      ⟨3073, 3201, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_46 :
    pcp093_odBoxOk 5
      ⟨3201, 3329, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_47 :
    pcp093_odBoxOk 5
      ⟨3329, 3457, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_48 :
    pcp093_odBoxOk 5
      ⟨3457, 3585, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_49 :
    pcp093_odBoxOk 5
      ⟨3585, 3713, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_50 :
    pcp093_odBoxOk 5
      ⟨3713, 3841, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_51 :
    pcp093_odBoxOk 5
      ⟨3841, 3969, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_52 :
    pcp093_odBoxOk 5
      ⟨3969, 4097, 256, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_53 :
    pcp093_odBoxOk 5
      ⟨4097, 4225, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_54 :
    pcp093_odBoxOk 5
      ⟨4225, 4353, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_55 :
    pcp093_odBoxOk 5
      ⟨4353, 4609, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_56 :
    pcp093_odBoxOk 5
      ⟨4609, 4865, 256, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_57 :
    pcp093_odBoxOk 5
      ⟨4865, 5121, 256, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_58 :
    pcp093_odBoxOk 5
      ⟨5121, 5377, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_59 :
    pcp093_odBoxOk 5
      ⟨5377, 5633, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_60 :
    pcp093_odBoxOk 5
      ⟨5633, 5889, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_61 :
    pcp093_odBoxOk 5
      ⟨5889, 6145, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_62 :
    pcp093_odBoxOk 5
      ⟨6145, 6401, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_63 :
    pcp093_odBoxOk 5
      ⟨6401, 6657, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_64 :
    pcp093_odBoxOk 5
      ⟨6657, 6913, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_65 :
    pcp093_odBoxOk 5
      ⟨6913, 7169, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_66 :
    pcp093_odBoxOk 5
      ⟨7169, 7681, 256, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_67 :
    pcp093_odBoxOk 5
      ⟨7681, 8193, 256, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_68 :
    pcp093_odBoxOk 5
      ⟨8193, 8705, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_69 :
    pcp093_odBoxOk 5
      ⟨8705, 9217, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_70 :
    pcp093_odBoxOk 5
      ⟨9217, 9729, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_71 :
    pcp093_odBoxOk 5
      ⟨9729, 10241, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_72 :
    pcp093_odBoxOk 5
      ⟨10241, 10753, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_73 :
    pcp093_odBoxOk 5
      ⟨10753, 11265, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_74 :
    pcp093_odBoxOk 5
      ⟨22530, 23553, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp093_od5_s1_75 :
    pcp093_odBoxOk 5
      ⟨23553, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp093_od5_s1_boxes : List OddFastBox :=
  [⟨1735, 1737, 256, 42, 13, 1, false⟩, ⟨1737, 1741, 256, 42, 14, 1, false⟩,
   ⟨1741, 1745, 256, 42, 12, 1, false⟩, ⟨1745, 1749, 256, 42, 12, 1, false⟩,
   ⟨1749, 1753, 256, 42, 11, 1, false⟩, ⟨1753, 1761, 256, 42, 15, 2, false⟩,
   ⟨1761, 1769, 256, 42, 12, 1, false⟩, ⟨1769, 1777, 256, 42, 11, 1, false⟩,
   ⟨1777, 1785, 256, 42, 11, 1, false⟩, ⟨1785, 1793, 256, 42, 11, 1, false⟩,
   ⟨1793, 1801, 256, 41, 10, 1, false⟩, ⟨1801, 1809, 256, 41, 10, 1, false⟩,
   ⟨1809, 1817, 256, 41, 10, 1, false⟩, ⟨1817, 1825, 256, 41, 9, 1, false⟩,
   ⟨1825, 1841, 256, 41, 13, 1, false⟩, ⟨1841, 1857, 256, 41, 11, 1, false⟩,
   ⟨1857, 1873, 256, 41, 10, 1, false⟩, ⟨1873, 1889, 256, 41, 9, 1, false⟩,
   ⟨1889, 1905, 256, 41, 9, 1, false⟩, ⟨1905, 1921, 256, 41, 9, 1, false⟩,
   ⟨1921, 1937, 256, 41, 8, 1, false⟩, ⟨1937, 1953, 256, 41, 8, 1, false⟩,
   ⟨1953, 1969, 256, 41, 8, 1, false⟩, ⟨1969, 1985, 256, 41, 7, 1, false⟩,
   ⟨1985, 2017, 256, 41, 10, 1, false⟩, ⟨2017, 2049, 256, 41, 9, 1, false⟩,
   ⟨2049, 2081, 256, 40, 8, 1, false⟩, ⟨2081, 2113, 256, 40, 7, 1, false⟩,
   ⟨2113, 2145, 256, 40, 7, 1, false⟩, ⟨2145, 2177, 256, 40, 7, 1, false⟩,
   ⟨2177, 2209, 256, 40, 7, 1, false⟩, ⟨2209, 2241, 256, 40, 6, 1, false⟩,
   ⟨2241, 2273, 256, 40, 6, 1, false⟩, ⟨2273, 2305, 256, 40, 6, 1, false⟩,
   ⟨2305, 2369, 256, 39, 8, 1, false⟩, ⟨2369, 2433, 256, 39, 7, 1, false⟩,
   ⟨2433, 2497, 256, 39, 7, 1, false⟩, ⟨2497, 2561, 256, 39, 6, 1, false⟩,
   ⟨2561, 2625, 256, 38, 6, 1, false⟩, ⟨2625, 2689, 256, 38, 6, 1, false⟩,
   ⟨2689, 2753, 256, 38, 5, 1, false⟩, ⟨2753, 2817, 256, 38, 5, 1, false⟩,
   ⟨2817, 2881, 256, 37, 5, 1, false⟩, ⟨2881, 2945, 256, 37, 5, 1, false⟩,
   ⟨2945, 3073, 256, 37, 8, 1, false⟩, ⟨3073, 3201, 256, 36, 6, 1, false⟩,
   ⟨3201, 3329, 256, 36, 6, 1, false⟩, ⟨3329, 3457, 256, 35, 5, 1, false⟩,
   ⟨3457, 3585, 256, 35, 5, 1, false⟩, ⟨3585, 3713, 256, 34, 5, 1, false⟩,
   ⟨3713, 3841, 256, 34, 5, 1, false⟩, ⟨3841, 3969, 256, 33, 5, 1, false⟩,
   ⟨3969, 4097, 256, 33, 4, 1, false⟩, ⟨4097, 4225, 256, 32, 6, 0, false⟩,
   ⟨4225, 4353, 256, 32, 5, 0, false⟩, ⟨4353, 4609, 256, 31, 7, 1, false⟩,
   ⟨4609, 4865, 256, 30, 6, 1, false⟩, ⟨4865, 5121, 256, 29, 7, 0, false⟩,
   ⟨5121, 5377, 256, 28, 5, 0, false⟩, ⟨5377, 5633, 256, 27, 5, 0, false⟩,
   ⟨5633, 5889, 256, 26, 5, 0, false⟩, ⟨5889, 6145, 256, 25, 4, 0, false⟩,
   ⟨6145, 6401, 256, 24, 4, 0, false⟩, ⟨6401, 6657, 256, 23, 4, 0, false⟩,
   ⟨6657, 6913, 256, 22, 4, 0, false⟩, ⟨6913, 7169, 256, 21, 4, 0, false⟩,
   ⟨7169, 7681, 256, 20, 6, 1, false⟩, ⟨7681, 8193, 256, 18, 6, 0, false⟩,
   ⟨8193, 8705, 256, 16, 5, 0, false⟩, ⟨8705, 9217, 256, 14, 5, 0, false⟩,
   ⟨9217, 9729, 256, 12, 5, 0, false⟩, ⟨9729, 10241, 256, 10, 4, 0, false⟩,
   ⟨10241, 10753, 256, 8, 4, 0, false⟩, ⟨10753, 11265, 256, 6, 4, 0, false⟩,
   ⟨22530, 23553, 512, 4, 3, 0, false⟩, ⟨23553, 24576, 512, 2, 2, 0, false⟩]
theorem pcp093_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp093_pPos pcp093_pNeg pcp093_pPosCol pcp093_pNegCol
      1018 1021 2480 2500 2000 5 48 1 24576 512 1735 256 pcp093_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp093_od5_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp093_od5_s1 :
    OnRect 1018 1021 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp093_alpha 48 1 5
        1735 256 24576 512) :=
  pcp093_oddSeg 5 1735 256 (by decide) 24576 512 (by decide)
    pcp093_od5_s1_boxes rfl pcp093_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
