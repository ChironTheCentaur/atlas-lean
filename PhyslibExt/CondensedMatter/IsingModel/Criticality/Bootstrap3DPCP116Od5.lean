/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP116Core

/-!
# Parent Odd Continuum Chunk 5 for `[509/1000,1021/2000]x[501/400,101/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp116_od5_s0_0 :
    pcp116_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_1 :
    pcp116_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_2 :
    pcp116_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_3 :
    pcp116_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_4 :
    pcp116_odBoxOk 5
      ⟨100, 101, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_5 :
    pcp116_odBoxOk 5
      ⟨202, 203, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_6 :
    pcp116_odBoxOk 5
      ⟨203, 204, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_7 :
    pcp116_odBoxOk 5
      ⟨204, 205, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_8 :
    pcp116_odBoxOk 5
      ⟨205, 206, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_9 :
    pcp116_odBoxOk 5
      ⟨206, 207, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_10 :
    pcp116_odBoxOk 5
      ⟨207, 208, 32, 42, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_11 :
    pcp116_odBoxOk 5
      ⟨416, 417, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_12 :
    pcp116_odBoxOk 5
      ⟨417, 418, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_13 :
    pcp116_odBoxOk 5
      ⟨418, 419, 64, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_14 :
    pcp116_odBoxOk 5
      ⟨838, 839, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_15 :
    pcp116_odBoxOk 5
      ⟨839, 840, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_16 :
    pcp116_odBoxOk 5
      ⟨1680, 1681, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_17 :
    pcp116_odBoxOk 5
      ⟨1681, 1682, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_18 :
    pcp116_odBoxOk 5
      ⟨1682, 1683, 256, 48, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_19 :
    pcp116_odBoxOk 5
      ⟨6732, 6733, 1024, 48, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s0_20 :
    pcp116_odBoxOk 5
      ⟨6733, 6734, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
def pcp116_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 9, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩,
   ⟨99, 100, 16, 42, 11, 1, true⟩, ⟨100, 101, 16, 42, 12, 1, true⟩,
   ⟨202, 203, 32, 42, 10, 1, true⟩, ⟨203, 204, 32, 42, 11, 1, true⟩,
   ⟨204, 205, 32, 42, 11, 1, true⟩, ⟨205, 206, 32, 42, 11, 1, true⟩,
   ⟨206, 207, 32, 42, 13, 1, true⟩, ⟨207, 208, 32, 42, 13, 4, true⟩,
   ⟨416, 417, 64, 42, 13, 1, false⟩, ⟨417, 418, 64, 42, 13, 1, false⟩,
   ⟨418, 419, 64, 42, 15, 2, false⟩, ⟨838, 839, 128, 42, 13, 1, false⟩,
   ⟨839, 840, 128, 42, 14, 1, false⟩, ⟨1680, 1681, 256, 48, 14, 1, false⟩,
   ⟨1681, 1682, 256, 48, 15, 1, false⟩, ⟨1682, 1683, 256, 48, 17, 2, false⟩,
   ⟨6732, 6733, 1024, 48, 15, 2, false⟩, ⟨6733, 6734, 1024, 48, 17, 2, false⟩]
theorem pcp116_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 5 48 1 6734 1024 96 16 pcp116_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp116_od5_s0 :
    OnRect 1018 1021 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp116_alpha 48 1 5
        96 16 6734 1024) :=
  pcp116_oddSeg 5 96 16 (by decide) 6734 1024 (by decide)
    pcp116_od5_s0_boxes rfl pcp116_od5_s0_ok

theorem pcp116_od5_s1_0 :
    pcp116_odBoxOk 5
      ⟨3455, 3456, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_1 :
    pcp116_odBoxOk 5
      ⟨1728, 1729, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_2 :
    pcp116_odBoxOk 5
      ⟨1729, 1731, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_3 :
    pcp116_odBoxOk 5
      ⟨1731, 1733, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_4 :
    pcp116_odBoxOk 5
      ⟨1733, 1737, 256, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_5 :
    pcp116_odBoxOk 5
      ⟨1737, 1741, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_6 :
    pcp116_odBoxOk 5
      ⟨1741, 1745, 256, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_7 :
    pcp116_odBoxOk 5
      ⟨1745, 1749, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_8 :
    pcp116_odBoxOk 5
      ⟨1749, 1753, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_9 :
    pcp116_odBoxOk 5
      ⟨1753, 1757, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_10 :
    pcp116_odBoxOk 5
      ⟨1757, 1761, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_11 :
    pcp116_odBoxOk 5
      ⟨1761, 1769, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_12 :
    pcp116_odBoxOk 5
      ⟨1769, 1777, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_13 :
    pcp116_odBoxOk 5
      ⟨1777, 1785, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_14 :
    pcp116_odBoxOk 5
      ⟨1785, 1793, 256, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_15 :
    pcp116_odBoxOk 5
      ⟨1793, 1801, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_16 :
    pcp116_odBoxOk 5
      ⟨1801, 1809, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_17 :
    pcp116_odBoxOk 5
      ⟨1809, 1817, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_18 :
    pcp116_odBoxOk 5
      ⟨1817, 1825, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_19 :
    pcp116_odBoxOk 5
      ⟨1825, 1833, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_20 :
    pcp116_odBoxOk 5
      ⟨1833, 1841, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_21 :
    pcp116_odBoxOk 5
      ⟨1841, 1857, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_22 :
    pcp116_odBoxOk 5
      ⟨1857, 1873, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_23 :
    pcp116_odBoxOk 5
      ⟨1873, 1889, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_24 :
    pcp116_odBoxOk 5
      ⟨1889, 1905, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_25 :
    pcp116_odBoxOk 5
      ⟨1905, 1921, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_26 :
    pcp116_odBoxOk 5
      ⟨1921, 1937, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_27 :
    pcp116_odBoxOk 5
      ⟨1937, 1953, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_28 :
    pcp116_odBoxOk 5
      ⟨1953, 1969, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_29 :
    pcp116_odBoxOk 5
      ⟨1969, 1985, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_30 :
    pcp116_odBoxOk 5
      ⟨1985, 2001, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_31 :
    pcp116_odBoxOk 5
      ⟨2001, 2033, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_32 :
    pcp116_odBoxOk 5
      ⟨2033, 2065, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_33 :
    pcp116_odBoxOk 5
      ⟨2065, 2097, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_34 :
    pcp116_odBoxOk 5
      ⟨2097, 2129, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_35 :
    pcp116_odBoxOk 5
      ⟨2129, 2161, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_36 :
    pcp116_odBoxOk 5
      ⟨2161, 2193, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_37 :
    pcp116_odBoxOk 5
      ⟨2193, 2225, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_38 :
    pcp116_odBoxOk 5
      ⟨2225, 2257, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_39 :
    pcp116_odBoxOk 5
      ⟨2257, 2289, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_40 :
    pcp116_odBoxOk 5
      ⟨2289, 2321, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_41 :
    pcp116_odBoxOk 5
      ⟨2321, 2385, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_42 :
    pcp116_odBoxOk 5
      ⟨2385, 2449, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_43 :
    pcp116_odBoxOk 5
      ⟨2449, 2513, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_44 :
    pcp116_odBoxOk 5
      ⟨2513, 2577, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_45 :
    pcp116_odBoxOk 5
      ⟨2577, 2641, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_46 :
    pcp116_odBoxOk 5
      ⟨2641, 2705, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_47 :
    pcp116_odBoxOk 5
      ⟨2705, 2769, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_48 :
    pcp116_odBoxOk 5
      ⟨2769, 2833, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_49 :
    pcp116_odBoxOk 5
      ⟨2833, 2897, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_50 :
    pcp116_odBoxOk 5
      ⟨2897, 2961, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_51 :
    pcp116_odBoxOk 5
      ⟨2961, 3089, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_52 :
    pcp116_odBoxOk 5
      ⟨3089, 3217, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_53 :
    pcp116_odBoxOk 5
      ⟨3217, 3345, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_54 :
    pcp116_odBoxOk 5
      ⟨3345, 3473, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_55 :
    pcp116_odBoxOk 5
      ⟨3473, 3601, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_56 :
    pcp116_odBoxOk 5
      ⟨3601, 3729, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_57 :
    pcp116_odBoxOk 5
      ⟨3729, 3857, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_58 :
    pcp116_odBoxOk 5
      ⟨3857, 3985, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_59 :
    pcp116_odBoxOk 5
      ⟨3985, 4113, 256, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_60 :
    pcp116_odBoxOk 5
      ⟨4113, 4241, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_61 :
    pcp116_odBoxOk 5
      ⟨4241, 4369, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_62 :
    pcp116_odBoxOk 5
      ⟨4369, 4625, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_63 :
    pcp116_odBoxOk 5
      ⟨4625, 4881, 256, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_64 :
    pcp116_odBoxOk 5
      ⟨4881, 5137, 256, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_65 :
    pcp116_odBoxOk 5
      ⟨5137, 5393, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_66 :
    pcp116_odBoxOk 5
      ⟨5393, 5649, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_67 :
    pcp116_odBoxOk 5
      ⟨5649, 5905, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_68 :
    pcp116_odBoxOk 5
      ⟨5905, 6161, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_69 :
    pcp116_odBoxOk 5
      ⟨6161, 6417, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_70 :
    pcp116_odBoxOk 5
      ⟨6417, 6673, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_71 :
    pcp116_odBoxOk 5
      ⟨6673, 6929, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_72 :
    pcp116_odBoxOk 5
      ⟨6929, 7185, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_73 :
    pcp116_odBoxOk 5
      ⟨7185, 7697, 256, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_74 :
    pcp116_odBoxOk 5
      ⟨7697, 8209, 256, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_75 :
    pcp116_odBoxOk 5
      ⟨8209, 8721, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_76 :
    pcp116_odBoxOk 5
      ⟨8721, 9233, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_77 :
    pcp116_odBoxOk 5
      ⟨9233, 9745, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_78 :
    pcp116_odBoxOk 5
      ⟨9745, 10257, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_79 :
    pcp116_odBoxOk 5
      ⟨10257, 10769, 256, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_80 :
    pcp116_odBoxOk 5
      ⟨10769, 11281, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_81 :
    pcp116_odBoxOk 5
      ⟨22562, 23569, 512, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od5_s1_82 :
    pcp116_odBoxOk 5
      ⟨23569, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp116_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨3455, 3456, 512, 48, 15, 1, false⟩, ⟨1728, 1729, 256, 48, 15, 1, false⟩,
   ⟨1729, 1731, 256, 42, 15, 1, false⟩, ⟨1731, 1733, 256, 42, 14, 1, false⟩,
   ⟨1733, 1737, 256, 42, 14, 2, false⟩, ⟨1737, 1741, 256, 42, 13, 1, false⟩,
   ⟨1741, 1745, 256, 42, 13, 1, false⟩, ⟨1745, 1749, 256, 42, 12, 1, false⟩,
   ⟨1749, 1753, 256, 42, 12, 1, false⟩, ⟨1753, 1757, 256, 42, 11, 1, false⟩,
   ⟨1757, 1761, 256, 42, 11, 1, false⟩, ⟨1761, 1769, 256, 42, 15, 1, false⟩,
   ⟨1769, 1777, 256, 42, 12, 1, false⟩, ⟨1777, 1785, 256, 42, 11, 1, false⟩,
   ⟨1785, 1793, 256, 42, 11, 1, false⟩, ⟨1793, 1801, 256, 41, 11, 1, false⟩,
   ⟨1801, 1809, 256, 41, 10, 1, false⟩, ⟨1809, 1817, 256, 41, 10, 1, false⟩,
   ⟨1817, 1825, 256, 41, 10, 1, false⟩, ⟨1825, 1833, 256, 41, 9, 1, false⟩,
   ⟨1833, 1841, 256, 41, 9, 1, false⟩, ⟨1841, 1857, 256, 41, 12, 1, false⟩,
   ⟨1857, 1873, 256, 41, 10, 1, false⟩, ⟨1873, 1889, 256, 41, 9, 1, false⟩,
   ⟨1889, 1905, 256, 41, 9, 1, false⟩, ⟨1905, 1921, 256, 41, 9, 1, false⟩,
   ⟨1921, 1937, 256, 41, 9, 1, false⟩, ⟨1937, 1953, 256, 41, 8, 1, false⟩,
   ⟨1953, 1969, 256, 41, 8, 1, false⟩, ⟨1969, 1985, 256, 41, 8, 1, false⟩,
   ⟨1985, 2001, 256, 41, 7, 1, false⟩, ⟨2001, 2033, 256, 41, 9, 1, false⟩,
   ⟨2033, 2065, 256, 41, 8, 1, false⟩, ⟨2065, 2097, 256, 40, 8, 1, false⟩,
   ⟨2097, 2129, 256, 40, 7, 1, false⟩, ⟨2129, 2161, 256, 40, 7, 1, false⟩,
   ⟨2161, 2193, 256, 40, 7, 1, false⟩, ⟨2193, 2225, 256, 40, 7, 1, false⟩,
   ⟨2225, 2257, 256, 40, 6, 1, false⟩, ⟨2257, 2289, 256, 40, 6, 1, false⟩,
   ⟨2289, 2321, 256, 40, 6, 1, false⟩, ⟨2321, 2385, 256, 39, 8, 1, false⟩,
   ⟨2385, 2449, 256, 39, 7, 1, false⟩, ⟨2449, 2513, 256, 39, 7, 1, false⟩,
   ⟨2513, 2577, 256, 39, 6, 1, false⟩, ⟨2577, 2641, 256, 38, 6, 1, false⟩,
   ⟨2641, 2705, 256, 38, 6, 1, false⟩, ⟨2705, 2769, 256, 38, 5, 1, false⟩,
   ⟨2769, 2833, 256, 38, 5, 1, false⟩, ⟨2833, 2897, 256, 37, 5, 1, false⟩,
   ⟨2897, 2961, 256, 37, 5, 1, false⟩, ⟨2961, 3089, 256, 37, 8, 1, false⟩,
   ⟨3089, 3217, 256, 36, 6, 1, false⟩, ⟨3217, 3345, 256, 36, 6, 1, false⟩,
   ⟨3345, 3473, 256, 35, 5, 1, false⟩, ⟨3473, 3601, 256, 35, 5, 1, false⟩,
   ⟨3601, 3729, 256, 34, 5, 1, false⟩, ⟨3729, 3857, 256, 34, 5, 1, false⟩,
   ⟨3857, 3985, 256, 33, 5, 1, false⟩, ⟨3985, 4113, 256, 33, 4, 1, false⟩]
def pcp116_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨4113, 4241, 256, 32, 6, 0, false⟩, ⟨4241, 4369, 256, 32, 5, 0, false⟩,
   ⟨4369, 4625, 256, 31, 7, 1, false⟩, ⟨4625, 4881, 256, 30, 6, 1, false⟩,
   ⟨4881, 5137, 256, 29, 7, 0, false⟩, ⟨5137, 5393, 256, 28, 5, 0, false⟩,
   ⟨5393, 5649, 256, 27, 5, 0, false⟩, ⟨5649, 5905, 256, 26, 5, 0, false⟩,
   ⟨5905, 6161, 256, 25, 4, 0, false⟩, ⟨6161, 6417, 256, 24, 4, 0, false⟩,
   ⟨6417, 6673, 256, 23, 4, 0, false⟩, ⟨6673, 6929, 256, 22, 4, 0, false⟩,
   ⟨6929, 7185, 256, 21, 4, 0, false⟩, ⟨7185, 7697, 256, 20, 6, 1, false⟩,
   ⟨7697, 8209, 256, 18, 6, 0, false⟩, ⟨8209, 8721, 256, 16, 5, 0, false⟩,
   ⟨8721, 9233, 256, 14, 5, 0, false⟩, ⟨9233, 9745, 256, 12, 5, 0, false⟩,
   ⟨9745, 10257, 256, 10, 4, 0, false⟩, ⟨10257, 10769, 256, 8, 4, 0, false⟩,
   ⟨10769, 11281, 256, 6, 4, 0, false⟩, ⟨22562, 23569, 512, 4, 3, 0, false⟩,
   ⟨23569, 24576, 512, 2, 2, 0, false⟩]
def pcp116_od5_s1_boxes : List OddFastBox :=
  pcp116_od5_s1_boxes_c0 ++ pcp116_od5_s1_boxes_c1
private theorem pcp116_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 5 48 1 24576 512
      4113 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 5 48 1 24576 512
      3455 512 (pcp116_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_59 <|
  hr
private theorem pcp116_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 5 48 1 24576 512
      4113 256 pcp116_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od5_s1_82 <|
  checkOddSegFast_nil (by decide)
theorem pcp116_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 5 48 1 24576 512
      3455 512 pcp116_od5_s1_boxes = true :=
  pcp116_od5_s1_ok_s0 <|
  pcp116_od5_s1_ok_last

theorem pcp116_od5_s1 :
    OnRect 1018 1021 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp116_alpha 48 1 5
        3455 512 24576 512) :=
  pcp116_oddSeg 5 3455 512 (by decide) 24576 512 (by decide)
    pcp116_od5_s1_boxes rfl pcp116_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
