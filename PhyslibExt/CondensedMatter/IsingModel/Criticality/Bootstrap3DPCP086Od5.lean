/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP086Core

/-!
# Parent Odd Continuum Chunk 5 for `[64/125,1027/2000]x[261/200,263/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp086_od5_s0_0 :
    pcp086_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od5_s0_1 :
    pcp086_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od5_s0_2 :
    pcp086_odBoxOk 5
      ⟨98, 99, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od5_s0_3 :
    pcp086_odBoxOk 5
      ⟨99, 100, 16, 42, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od5_s0_4 :
    pcp086_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od5_s0_5 :
    pcp086_odBoxOk 5
      ⟨201, 202, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od5_s0_6 :
    pcp086_odBoxOk 5
      ⟨202, 203, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od5_s0_7 :
    pcp086_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od5_s0_8 :
    pcp086_odBoxOk 5
      ⟨407, 408, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od5_s0_9 :
    pcp086_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp086_od5_s0_10 :
    pcp086_odBoxOk 5
      ⟨818, 819, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp086_od5_s0_11 :
    pcp086_odBoxOk 5
      ⟨1638, 1639, 256, 48, 15, 5, true⟩ = true := by
  decide +kernel
def pcp086_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 11, 1, true⟩,
   ⟨99, 100, 16, 42, 15, 1, true⟩, ⟨200, 201, 32, 42, 11, 1, true⟩,
   ⟨201, 202, 32, 42, 12, 1, true⟩, ⟨202, 203, 32, 42, 13, 1, true⟩,
   ⟨406, 407, 64, 42, 12, 1, true⟩, ⟨407, 408, 64, 42, 13, 1, true⟩,
   ⟨408, 409, 64, 42, 13, 4, true⟩, ⟨818, 819, 128, 42, 14, 4, true⟩,
   ⟨1638, 1639, 256, 48, 15, 5, true⟩]
theorem pcp086_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 5 48 1 1639 256 96 16 pcp086_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp086_od5_s0 :
    OnRect 1024 1027 2610 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp086_alpha 48 1 5
        96 16 1639 256) :=
  pcp086_oddSeg 5 96 16 (by decide) 1639 256 (by decide)
    pcp086_od5_s0_boxes rfl pcp086_od5_s0_ok

theorem pcp086_od5_s1_0 :
    pcp086_odBoxOk 5
      ⟨1863, 1865, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_1 :
    pcp086_odBoxOk 5
      ⟨1865, 1869, 256, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_2 :
    pcp086_odBoxOk 5
      ⟨1869, 1873, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_3 :
    pcp086_odBoxOk 5
      ⟨1873, 1881, 256, 41, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_4 :
    pcp086_odBoxOk 5
      ⟨1881, 1889, 256, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_5 :
    pcp086_odBoxOk 5
      ⟨1889, 1897, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_6 :
    pcp086_odBoxOk 5
      ⟨1897, 1905, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_7 :
    pcp086_odBoxOk 5
      ⟨1905, 1913, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_8 :
    pcp086_odBoxOk 5
      ⟨1913, 1921, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_9 :
    pcp086_odBoxOk 5
      ⟨1921, 1937, 256, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_10 :
    pcp086_odBoxOk 5
      ⟨1937, 1953, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_11 :
    pcp086_odBoxOk 5
      ⟨1953, 1969, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_12 :
    pcp086_odBoxOk 5
      ⟨1969, 1985, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_13 :
    pcp086_odBoxOk 5
      ⟨1985, 2001, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_14 :
    pcp086_odBoxOk 5
      ⟨2001, 2017, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_15 :
    pcp086_odBoxOk 5
      ⟨2017, 2033, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_16 :
    pcp086_odBoxOk 5
      ⟨2033, 2049, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_17 :
    pcp086_odBoxOk 5
      ⟨2049, 2065, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_18 :
    pcp086_odBoxOk 5
      ⟨2065, 2097, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_19 :
    pcp086_odBoxOk 5
      ⟨2097, 2129, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_20 :
    pcp086_odBoxOk 5
      ⟨2129, 2161, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_21 :
    pcp086_odBoxOk 5
      ⟨2161, 2193, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_22 :
    pcp086_odBoxOk 5
      ⟨2193, 2225, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_23 :
    pcp086_odBoxOk 5
      ⟨2225, 2257, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_24 :
    pcp086_odBoxOk 5
      ⟨2257, 2289, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_25 :
    pcp086_odBoxOk 5
      ⟨2289, 2321, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_26 :
    pcp086_odBoxOk 5
      ⟨2321, 2353, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_27 :
    pcp086_odBoxOk 5
      ⟨2353, 2385, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_28 :
    pcp086_odBoxOk 5
      ⟨2385, 2417, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_29 :
    pcp086_odBoxOk 5
      ⟨2417, 2481, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_30 :
    pcp086_odBoxOk 5
      ⟨2481, 2545, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_31 :
    pcp086_odBoxOk 5
      ⟨2545, 2609, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_32 :
    pcp086_odBoxOk 5
      ⟨2609, 2673, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_33 :
    pcp086_odBoxOk 5
      ⟨2673, 2737, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_34 :
    pcp086_odBoxOk 5
      ⟨2737, 2801, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_35 :
    pcp086_odBoxOk 5
      ⟨2801, 2865, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_36 :
    pcp086_odBoxOk 5
      ⟨2865, 2929, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_37 :
    pcp086_odBoxOk 5
      ⟨2929, 2993, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_38 :
    pcp086_odBoxOk 5
      ⟨2993, 3057, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_39 :
    pcp086_odBoxOk 5
      ⟨3057, 3121, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_40 :
    pcp086_odBoxOk 5
      ⟨3121, 3185, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_41 :
    pcp086_odBoxOk 5
      ⟨3185, 3249, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_42 :
    pcp086_odBoxOk 5
      ⟨3249, 3313, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_43 :
    pcp086_odBoxOk 5
      ⟨3313, 3441, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_44 :
    pcp086_odBoxOk 5
      ⟨3441, 3569, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_45 :
    pcp086_odBoxOk 5
      ⟨3569, 3697, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_46 :
    pcp086_odBoxOk 5
      ⟨3697, 3825, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_47 :
    pcp086_odBoxOk 5
      ⟨3825, 3953, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_48 :
    pcp086_odBoxOk 5
      ⟨3953, 4081, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_49 :
    pcp086_odBoxOk 5
      ⟨4081, 4209, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_50 :
    pcp086_odBoxOk 5
      ⟨4209, 4337, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_51 :
    pcp086_odBoxOk 5
      ⟨4337, 4465, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_52 :
    pcp086_odBoxOk 5
      ⟨4465, 4593, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_53 :
    pcp086_odBoxOk 5
      ⟨4593, 4721, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_54 :
    pcp086_odBoxOk 5
      ⟨4721, 4849, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_55 :
    pcp086_odBoxOk 5
      ⟨4849, 4977, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_56 :
    pcp086_odBoxOk 5
      ⟨4977, 5233, 256, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_57 :
    pcp086_odBoxOk 5
      ⟨5233, 5489, 256, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_58 :
    pcp086_odBoxOk 5
      ⟨5489, 5745, 256, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_59 :
    pcp086_odBoxOk 5
      ⟨5745, 6001, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_60 :
    pcp086_odBoxOk 5
      ⟨6001, 6257, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_61 :
    pcp086_odBoxOk 5
      ⟨6257, 6513, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_62 :
    pcp086_odBoxOk 5
      ⟨6513, 6769, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_63 :
    pcp086_odBoxOk 5
      ⟨6769, 7025, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_64 :
    pcp086_odBoxOk 5
      ⟨7025, 7281, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_65 :
    pcp086_odBoxOk 5
      ⟨7281, 7537, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_66 :
    pcp086_odBoxOk 5
      ⟨7537, 7793, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_67 :
    pcp086_odBoxOk 5
      ⟨7793, 8049, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_68 :
    pcp086_odBoxOk 5
      ⟨8049, 8561, 256, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_69 :
    pcp086_odBoxOk 5
      ⟨8561, 9073, 256, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_70 :
    pcp086_odBoxOk 5
      ⟨9073, 9585, 256, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_71 :
    pcp086_odBoxOk 5
      ⟨9585, 10097, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_72 :
    pcp086_odBoxOk 5
      ⟨10097, 10609, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_73 :
    pcp086_odBoxOk 5
      ⟨10609, 11121, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_74 :
    pcp086_odBoxOk 5
      ⟨11121, 11633, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od5_s1_75 :
    pcp086_odBoxOk 5
      ⟨11633, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp086_od5_s1_boxes : List OddFastBox :=
  [⟨1863, 1865, 256, 41, 13, 1, false⟩, ⟨1865, 1869, 256, 41, 13, 1, false⟩,
   ⟨1869, 1873, 256, 41, 12, 1, false⟩, ⟨1873, 1881, 256, 41, 14, 2, false⟩,
   ⟨1881, 1889, 256, 41, 12, 1, false⟩, ⟨1889, 1897, 256, 41, 11, 1, false⟩,
   ⟨1897, 1905, 256, 41, 10, 1, false⟩, ⟨1905, 1913, 256, 41, 10, 1, false⟩,
   ⟨1913, 1921, 256, 41, 10, 1, false⟩, ⟨1921, 1937, 256, 41, 14, 1, false⟩,
   ⟨1937, 1953, 256, 41, 10, 1, false⟩, ⟨1953, 1969, 256, 41, 10, 1, false⟩,
   ⟨1969, 1985, 256, 41, 9, 1, false⟩, ⟨1985, 2001, 256, 41, 9, 1, false⟩,
   ⟨2001, 2017, 256, 41, 8, 1, false⟩, ⟨2017, 2033, 256, 41, 8, 1, false⟩,
   ⟨2033, 2049, 256, 41, 8, 1, false⟩, ⟨2049, 2065, 256, 40, 8, 1, false⟩,
   ⟨2065, 2097, 256, 40, 10, 1, false⟩, ⟨2097, 2129, 256, 40, 9, 1, false⟩,
   ⟨2129, 2161, 256, 40, 8, 1, false⟩, ⟨2161, 2193, 256, 40, 8, 1, false⟩,
   ⟨2193, 2225, 256, 40, 7, 1, false⟩, ⟨2225, 2257, 256, 40, 7, 1, false⟩,
   ⟨2257, 2289, 256, 40, 7, 1, false⟩, ⟨2289, 2321, 256, 40, 7, 1, false⟩,
   ⟨2321, 2353, 256, 39, 6, 1, false⟩, ⟨2353, 2385, 256, 39, 6, 1, false⟩,
   ⟨2385, 2417, 256, 39, 6, 1, false⟩, ⟨2417, 2481, 256, 39, 8, 1, false⟩,
   ⟨2481, 2545, 256, 39, 7, 1, false⟩, ⟨2545, 2609, 256, 39, 7, 1, false⟩,
   ⟨2609, 2673, 256, 38, 7, 1, false⟩, ⟨2673, 2737, 256, 38, 6, 1, false⟩,
   ⟨2737, 2801, 256, 38, 6, 1, false⟩, ⟨2801, 2865, 256, 38, 6, 1, false⟩,
   ⟨2865, 2929, 256, 37, 6, 1, false⟩, ⟨2929, 2993, 256, 37, 6, 1, false⟩,
   ⟨2993, 3057, 256, 37, 5, 1, false⟩, ⟨3057, 3121, 256, 37, 5, 1, false⟩,
   ⟨3121, 3185, 256, 36, 5, 1, false⟩, ⟨3185, 3249, 256, 36, 5, 1, false⟩,
   ⟨3249, 3313, 256, 36, 5, 1, false⟩, ⟨3313, 3441, 256, 36, 7, 1, false⟩,
   ⟨3441, 3569, 256, 35, 7, 1, false⟩, ⟨3569, 3697, 256, 35, 6, 1, false⟩,
   ⟨3697, 3825, 256, 34, 6, 1, false⟩, ⟨3825, 3953, 256, 34, 5, 1, false⟩,
   ⟨3953, 4081, 256, 33, 5, 1, false⟩, ⟨4081, 4209, 256, 33, 5, 1, false⟩,
   ⟨4209, 4337, 256, 32, 5, 1, false⟩, ⟨4337, 4465, 256, 32, 5, 1, false⟩,
   ⟨4465, 4593, 256, 31, 5, 1, false⟩, ⟨4593, 4721, 256, 31, 5, 1, false⟩,
   ⟨4721, 4849, 256, 30, 6, 0, false⟩, ⟨4849, 4977, 256, 30, 6, 0, false⟩,
   ⟨4977, 5233, 256, 29, 8, 1, false⟩, ⟨5233, 5489, 256, 28, 6, 1, false⟩,
   ⟨5489, 5745, 256, 27, 6, 1, false⟩, ⟨5745, 6001, 256, 26, 6, 0, false⟩,
   ⟨6001, 6257, 256, 25, 6, 0, false⟩, ⟨6257, 6513, 256, 24, 5, 0, false⟩,
   ⟨6513, 6769, 256, 23, 5, 0, false⟩, ⟨6769, 7025, 256, 22, 5, 0, false⟩,
   ⟨7025, 7281, 256, 21, 5, 0, false⟩, ⟨7281, 7537, 256, 20, 4, 0, false⟩,
   ⟨7537, 7793, 256, 19, 4, 0, false⟩, ⟨7793, 8049, 256, 18, 4, 0, false⟩,
   ⟨8049, 8561, 256, 17, 7, 1, false⟩, ⟨8561, 9073, 256, 15, 6, 0, false⟩,
   ⟨9073, 9585, 256, 13, 6, 0, false⟩, ⟨9585, 10097, 256, 11, 5, 0, false⟩,
   ⟨10097, 10609, 256, 9, 5, 0, false⟩, ⟨10609, 11121, 256, 7, 5, 0, false⟩,
   ⟨11121, 11633, 256, 5, 4, 0, false⟩, ⟨11633, 12288, 256, 3, 3, 0, false⟩]
theorem pcp086_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 5 48 1 12288 256 1863 256 pcp086_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od5_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp086_od5_s1 :
    OnRect 1024 1027 2610 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp086_alpha 48 1 5
        1863 256 12288 256) :=
  pcp086_oddSeg 5 1863 256 (by decide) 12288 256 (by decide)
    pcp086_od5_s1_boxes rfl pcp086_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
