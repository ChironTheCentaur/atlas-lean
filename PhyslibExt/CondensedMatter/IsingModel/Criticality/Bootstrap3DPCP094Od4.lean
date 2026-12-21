/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP094Core

/-!
# Parent Odd Continuum Chunk 4 for `[1021/2000,64/125]x[501/400,101/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp094_od4_s0_0 :
    pcp094_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_1 :
    pcp094_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_2 :
    pcp094_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_3 :
    pcp094_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_4 :
    pcp094_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_5 :
    pcp094_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_6 :
    pcp094_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_7 :
    pcp094_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_8 :
    pcp094_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_9 :
    pcp094_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_10 :
    pcp094_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_11 :
    pcp094_odBoxOk 4
      ⟨376, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_12 :
    pcp094_odBoxOk 4
      ⟨377, 378, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_13 :
    pcp094_odBoxOk 4
      ⟨756, 757, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s0_14 :
    pcp094_odBoxOk 4
      ⟨1514, 1515, 256, 49, 15, 2, false⟩ = true := by
  decide +kernel
def pcp094_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 1, true⟩, ⟨41, 42, 8, 43, 9, 1, true⟩, ⟨42, 43, 8, 43, 9, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 12, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨376, 377, 64, 43, 11, 1, false⟩, ⟨377, 378, 64, 43, 12, 1, false⟩,
   ⟨756, 757, 128, 43, 13, 1, false⟩, ⟨1514, 1515, 256, 49, 15, 2, false⟩]
theorem pcp094_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 4 48 1 1515 256 40 8 pcp094_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp094_od4_s0 :
    OnRect 1021 1024 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 4
        40 8 1515 256) :=
  pcp094_oddSeg 4 40 8 (by decide) 1515 256 (by decide)
    pcp094_od4_s0_boxes rfl pcp094_od4_s0_ok

theorem pcp094_od4_s1_0 :
    pcp094_odBoxOk 4
      ⟨1579, 1581, 256, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_1 :
    pcp094_odBoxOk 4
      ⟨1581, 1585, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_2 :
    pcp094_odBoxOk 4
      ⟨1585, 1593, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_3 :
    pcp094_odBoxOk 4
      ⟨1593, 1601, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_4 :
    pcp094_odBoxOk 4
      ⟨1601, 1617, 256, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_5 :
    pcp094_odBoxOk 4
      ⟨1617, 1633, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_6 :
    pcp094_odBoxOk 4
      ⟨1633, 1649, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_7 :
    pcp094_odBoxOk 4
      ⟨1649, 1665, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_8 :
    pcp094_odBoxOk 4
      ⟨1665, 1681, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_9 :
    pcp094_odBoxOk 4
      ⟨1681, 1713, 256, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_10 :
    pcp094_odBoxOk 4
      ⟨1713, 1745, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_11 :
    pcp094_odBoxOk 4
      ⟨1745, 1777, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_12 :
    pcp094_odBoxOk 4
      ⟨1777, 1809, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_13 :
    pcp094_odBoxOk 4
      ⟨1809, 1841, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_14 :
    pcp094_odBoxOk 4
      ⟨1841, 1873, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_15 :
    pcp094_odBoxOk 4
      ⟨1873, 1905, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_16 :
    pcp094_odBoxOk 4
      ⟨1905, 1937, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_17 :
    pcp094_odBoxOk 4
      ⟨1937, 1969, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_18 :
    pcp094_odBoxOk 4
      ⟨1969, 2001, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_19 :
    pcp094_odBoxOk 4
      ⟨2001, 2033, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_20 :
    pcp094_odBoxOk 4
      ⟨2033, 2065, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_21 :
    pcp094_odBoxOk 4
      ⟨2065, 2129, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_22 :
    pcp094_odBoxOk 4
      ⟨2129, 2193, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_23 :
    pcp094_odBoxOk 4
      ⟨2193, 2257, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_24 :
    pcp094_odBoxOk 4
      ⟨2257, 2321, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_25 :
    pcp094_odBoxOk 4
      ⟨2321, 2385, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_26 :
    pcp094_odBoxOk 4
      ⟨2385, 2449, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_27 :
    pcp094_odBoxOk 4
      ⟨2449, 2513, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_28 :
    pcp094_odBoxOk 4
      ⟨2513, 2577, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_29 :
    pcp094_odBoxOk 4
      ⟨2577, 2641, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_30 :
    pcp094_odBoxOk 4
      ⟨2641, 2705, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_31 :
    pcp094_odBoxOk 4
      ⟨2705, 2769, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_32 :
    pcp094_odBoxOk 4
      ⟨2769, 2833, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_33 :
    pcp094_odBoxOk 4
      ⟨2833, 2897, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_34 :
    pcp094_odBoxOk 4
      ⟨2897, 2961, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_35 :
    pcp094_odBoxOk 4
      ⟨2961, 3025, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_36 :
    pcp094_odBoxOk 4
      ⟨3025, 3089, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_37 :
    pcp094_odBoxOk 4
      ⟨3089, 3153, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_38 :
    pcp094_odBoxOk 4
      ⟨3153, 3217, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_39 :
    pcp094_odBoxOk 4
      ⟨3217, 3281, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_40 :
    pcp094_odBoxOk 4
      ⟨3281, 3345, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_41 :
    pcp094_odBoxOk 4
      ⟨3345, 3409, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_42 :
    pcp094_odBoxOk 4
      ⟨3409, 3537, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_43 :
    pcp094_odBoxOk 4
      ⟨3537, 3665, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_44 :
    pcp094_odBoxOk 4
      ⟨3665, 3793, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_45 :
    pcp094_odBoxOk 4
      ⟨3793, 3921, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_46 :
    pcp094_odBoxOk 4
      ⟨3921, 4049, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_47 :
    pcp094_odBoxOk 4
      ⟨4049, 4177, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_48 :
    pcp094_odBoxOk 4
      ⟨4177, 4305, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_49 :
    pcp094_odBoxOk 4
      ⟨4305, 4433, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_50 :
    pcp094_odBoxOk 4
      ⟨4433, 4561, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_51 :
    pcp094_odBoxOk 4
      ⟨4561, 4689, 256, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_52 :
    pcp094_odBoxOk 4
      ⟨4689, 4945, 256, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_53 :
    pcp094_odBoxOk 4
      ⟨4945, 5201, 256, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_54 :
    pcp094_odBoxOk 4
      ⟨5201, 5457, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_55 :
    pcp094_odBoxOk 4
      ⟨5457, 5713, 256, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_56 :
    pcp094_odBoxOk 4
      ⟨5713, 5969, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_57 :
    pcp094_odBoxOk 4
      ⟨5969, 6225, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_58 :
    pcp094_odBoxOk 4
      ⟨6225, 6481, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_59 :
    pcp094_odBoxOk 4
      ⟨6481, 6737, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_60 :
    pcp094_odBoxOk 4
      ⟨6737, 6993, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_61 :
    pcp094_odBoxOk 4
      ⟨6993, 7505, 256, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_62 :
    pcp094_odBoxOk 4
      ⟨7505, 8017, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_63 :
    pcp094_odBoxOk 4
      ⟨8017, 8529, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_64 :
    pcp094_odBoxOk 4
      ⟨8529, 9041, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_65 :
    pcp094_odBoxOk 4
      ⟨9041, 9553, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_66 :
    pcp094_odBoxOk 4
      ⟨9553, 10065, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_67 :
    pcp094_odBoxOk 4
      ⟨10065, 10577, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_68 :
    pcp094_odBoxOk 4
      ⟨10577, 11089, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_69 :
    pcp094_odBoxOk 4
      ⟨11089, 11601, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp094_od4_s1_70 :
    pcp094_odBoxOk 4
      ⟨11601, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp094_od4_s1_boxes : List OddFastBox :=
  [⟨1579, 1581, 256, 42, 14, 1, false⟩, ⟨1581, 1585, 256, 42, 12, 1, false⟩,
   ⟨1585, 1593, 256, 42, 12, 1, false⟩, ⟨1593, 1601, 256, 42, 10, 1, false⟩,
   ⟨1601, 1617, 256, 42, 15, 1, false⟩, ⟨1617, 1633, 256, 42, 10, 1, false⟩,
   ⟨1633, 1649, 256, 42, 9, 1, false⟩, ⟨1649, 1665, 256, 42, 9, 1, false⟩,
   ⟨1665, 1681, 256, 42, 8, 1, false⟩, ⟨1681, 1713, 256, 42, 12, 1, false⟩,
   ⟨1713, 1745, 256, 42, 9, 1, false⟩, ⟨1745, 1777, 256, 42, 8, 1, false⟩,
   ⟨1777, 1809, 256, 42, 8, 1, false⟩, ⟨1809, 1841, 256, 41, 7, 1, false⟩,
   ⟨1841, 1873, 256, 41, 7, 1, false⟩, ⟨1873, 1905, 256, 41, 7, 1, false⟩,
   ⟨1905, 1937, 256, 41, 7, 1, false⟩, ⟨1937, 1969, 256, 41, 7, 1, false⟩,
   ⟨1969, 2001, 256, 41, 7, 1, false⟩, ⟨2001, 2033, 256, 41, 7, 1, false⟩,
   ⟨2033, 2065, 256, 41, 7, 1, false⟩, ⟨2065, 2129, 256, 40, 9, 1, false⟩,
   ⟨2129, 2193, 256, 40, 8, 1, false⟩, ⟨2193, 2257, 256, 40, 8, 1, false⟩,
   ⟨2257, 2321, 256, 40, 7, 1, false⟩, ⟨2321, 2385, 256, 39, 7, 1, false⟩,
   ⟨2385, 2449, 256, 39, 7, 1, false⟩, ⟨2449, 2513, 256, 39, 7, 1, false⟩,
   ⟨2513, 2577, 256, 39, 7, 1, false⟩, ⟨2577, 2641, 256, 38, 7, 1, false⟩,
   ⟨2641, 2705, 256, 38, 7, 1, false⟩, ⟨2705, 2769, 256, 38, 7, 1, false⟩,
   ⟨2769, 2833, 256, 38, 6, 1, false⟩, ⟨2833, 2897, 256, 37, 6, 1, false⟩,
   ⟨2897, 2961, 256, 37, 6, 1, false⟩, ⟨2961, 3025, 256, 37, 6, 1, false⟩,
   ⟨3025, 3089, 256, 37, 6, 1, false⟩, ⟨3089, 3153, 256, 36, 6, 1, false⟩,
   ⟨3153, 3217, 256, 36, 5, 1, false⟩, ⟨3217, 3281, 256, 36, 5, 1, false⟩,
   ⟨3281, 3345, 256, 36, 5, 1, false⟩, ⟨3345, 3409, 256, 35, 5, 1, false⟩,
   ⟨3409, 3537, 256, 35, 8, 1, false⟩, ⟨3537, 3665, 256, 35, 7, 1, false⟩,
   ⟨3665, 3793, 256, 34, 6, 1, false⟩, ⟨3793, 3921, 256, 34, 6, 1, false⟩,
   ⟨3921, 4049, 256, 33, 5, 1, false⟩, ⟨4049, 4177, 256, 33, 5, 1, false⟩,
   ⟨4177, 4305, 256, 32, 5, 1, false⟩, ⟨4305, 4433, 256, 32, 5, 1, false⟩,
   ⟨4433, 4561, 256, 31, 5, 1, false⟩, ⟨4561, 4689, 256, 31, 4, 1, false⟩,
   ⟨4689, 4945, 256, 30, 7, 1, false⟩, ⟨4945, 5201, 256, 29, 6, 1, false⟩,
   ⟨5201, 5457, 256, 28, 5, 1, false⟩, ⟨5457, 5713, 256, 27, 6, 0, false⟩,
   ⟨5713, 5969, 256, 26, 5, 0, false⟩, ⟨5969, 6225, 256, 25, 5, 0, false⟩,
   ⟨6225, 6481, 256, 24, 5, 0, false⟩, ⟨6481, 6737, 256, 23, 4, 0, false⟩,
   ⟨6737, 6993, 256, 22, 4, 0, false⟩, ⟨6993, 7505, 256, 21, 6, 1, false⟩,
   ⟨7505, 8017, 256, 19, 6, 0, false⟩, ⟨8017, 8529, 256, 17, 5, 0, false⟩,
   ⟨8529, 9041, 256, 15, 5, 0, false⟩, ⟨9041, 9553, 256, 13, 5, 0, false⟩,
   ⟨9553, 10065, 256, 11, 4, 0, false⟩, ⟨10065, 10577, 256, 9, 4, 0, false⟩,
   ⟨10577, 11089, 256, 7, 4, 0, false⟩, ⟨11089, 11601, 256, 5, 4, 0, false⟩,
   ⟨11601, 12288, 256, 3, 3, 0, false⟩]
theorem pcp094_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp094_pPos pcp094_pNeg pcp094_pPosCol pcp094_pNegCol
      1021 1024 2505 2525 2000 4 48 1 12288 256 1579 256 pcp094_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp094_od4_s1_70 <|
  checkOddSegFast_nil (by decide)

theorem pcp094_od4_s1 :
    OnRect 1021 1024 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp094_alpha 48 1 4
        1579 256 12288 256) :=
  pcp094_oddSeg 4 1579 256 (by decide) 12288 256 (by decide)
    pcp094_od4_s1_boxes rfl pcp094_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
