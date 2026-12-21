/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP022Core

/-!
# Parent Odd Continuum Chunk 5 for `[517/1000,324/625]x[11/8,2767/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp022_od5_s0_0 :
    pcp022_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od5_s0_1 :
    pcp022_odBoxOk 5
      ⟨97, 98, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od5_s0_2 :
    pcp022_odBoxOk 5
      ⟨196, 197, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od5_s0_3 :
    pcp022_odBoxOk 5
      ⟨197, 198, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od5_s0_4 :
    pcp022_odBoxOk 5
      ⟨396, 397, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od5_s0_5 :
    pcp022_odBoxOk 5
      ⟨794, 795, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od5_s0_6 :
    pcp022_odBoxOk 5
      ⟨795, 796, 128, 42, 15, 4, true⟩ = true := by
  decide +kernel
def pcp022_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 13, 1, true⟩, ⟨196, 197, 32, 42, 11, 1, true⟩,
   ⟨197, 198, 32, 42, 12, 1, true⟩, ⟨396, 397, 64, 42, 12, 1, true⟩,
   ⟨794, 795, 128, 42, 13, 1, true⟩, ⟨795, 796, 128, 42, 15, 4, true⟩]
theorem pcp022_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 5 48 1 796 128 96 16 pcp022_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od5_s0 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 5
        96 16 796 128) :=
  pcp022_oddSeg 5 96 16 (by decide) 796 128 (by decide)
    pcp022_od5_s0_boxes rfl pcp022_od5_s0_ok

theorem pcp022_od5_s1_0 :
    pcp022_odBoxOk 5
      ⟨473, 474, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_1 :
    pcp022_odBoxOk 5
      ⟨474, 475, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_2 :
    pcp022_odBoxOk 5
      ⟨475, 477, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_3 :
    pcp022_odBoxOk 5
      ⟨477, 479, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_4 :
    pcp022_odBoxOk 5
      ⟨479, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_5 :
    pcp022_odBoxOk 5
      ⟨481, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_6 :
    pcp022_odBoxOk 5
      ⟨483, 487, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_7 :
    pcp022_odBoxOk 5
      ⟨487, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_8 :
    pcp022_odBoxOk 5
      ⟨491, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_9 :
    pcp022_odBoxOk 5
      ⟨495, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_10 :
    pcp022_odBoxOk 5
      ⟨499, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_11 :
    pcp022_odBoxOk 5
      ⟨503, 507, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_12 :
    pcp022_odBoxOk 5
      ⟨507, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_13 :
    pcp022_odBoxOk 5
      ⟨511, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_14 :
    pcp022_odBoxOk 5
      ⟨515, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_15 :
    pcp022_odBoxOk 5
      ⟨523, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_16 :
    pcp022_odBoxOk 5
      ⟨531, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_17 :
    pcp022_odBoxOk 5
      ⟨539, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_18 :
    pcp022_odBoxOk 5
      ⟨547, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_19 :
    pcp022_odBoxOk 5
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_20 :
    pcp022_odBoxOk 5
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_21 :
    pcp022_odBoxOk 5
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_22 :
    pcp022_odBoxOk 5
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_23 :
    pcp022_odBoxOk 5
      ⟨587, 595, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_24 :
    pcp022_odBoxOk 5
      ⟨595, 611, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_25 :
    pcp022_odBoxOk 5
      ⟨611, 627, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_26 :
    pcp022_odBoxOk 5
      ⟨627, 643, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_27 :
    pcp022_odBoxOk 5
      ⟨643, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_28 :
    pcp022_odBoxOk 5
      ⟨659, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_29 :
    pcp022_odBoxOk 5
      ⟨675, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_30 :
    pcp022_odBoxOk 5
      ⟨691, 707, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_31 :
    pcp022_odBoxOk 5
      ⟨707, 723, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_32 :
    pcp022_odBoxOk 5
      ⟨723, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_33 :
    pcp022_odBoxOk 5
      ⟨739, 755, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_34 :
    pcp022_odBoxOk 5
      ⟨755, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_35 :
    pcp022_odBoxOk 5
      ⟨771, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_36 :
    pcp022_odBoxOk 5
      ⟨787, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_37 :
    pcp022_odBoxOk 5
      ⟨803, 819, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_38 :
    pcp022_odBoxOk 5
      ⟨819, 835, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_39 :
    pcp022_odBoxOk 5
      ⟨835, 867, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_40 :
    pcp022_odBoxOk 5
      ⟨867, 899, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_41 :
    pcp022_odBoxOk 5
      ⟨899, 931, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_42 :
    pcp022_odBoxOk 5
      ⟨931, 963, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_43 :
    pcp022_odBoxOk 5
      ⟨963, 995, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_44 :
    pcp022_odBoxOk 5
      ⟨995, 1027, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_45 :
    pcp022_odBoxOk 5
      ⟨1027, 1059, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_46 :
    pcp022_odBoxOk 5
      ⟨1059, 1091, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_47 :
    pcp022_odBoxOk 5
      ⟨1091, 1123, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_48 :
    pcp022_odBoxOk 5
      ⟨1123, 1155, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_49 :
    pcp022_odBoxOk 5
      ⟨1155, 1219, 64, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_50 :
    pcp022_odBoxOk 5
      ⟨1219, 1283, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_51 :
    pcp022_odBoxOk 5
      ⟨1283, 1347, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_52 :
    pcp022_odBoxOk 5
      ⟨1347, 1411, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_53 :
    pcp022_odBoxOk 5
      ⟨1411, 1475, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_54 :
    pcp022_odBoxOk 5
      ⟨1475, 1539, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_55 :
    pcp022_odBoxOk 5
      ⟨1539, 1603, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_56 :
    pcp022_odBoxOk 5
      ⟨1603, 1667, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_57 :
    pcp022_odBoxOk 5
      ⟨1667, 1795, 64, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_58 :
    pcp022_odBoxOk 5
      ⟨1795, 1923, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_59 :
    pcp022_odBoxOk 5
      ⟨1923, 2051, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_60 :
    pcp022_odBoxOk 5
      ⟨2051, 2179, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_61 :
    pcp022_odBoxOk 5
      ⟨2179, 2307, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_62 :
    pcp022_odBoxOk 5
      ⟨2307, 2435, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_63 :
    pcp022_odBoxOk 5
      ⟨2435, 2563, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_64 :
    pcp022_odBoxOk 5
      ⟨2563, 2819, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od5_s1_65 :
    pcp022_odBoxOk 5
      ⟨2819, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp022_od5_s1_boxes : List OddFastBox :=
  [⟨473, 474, 64, 41, 13, 1, false⟩, ⟨474, 475, 64, 41, 12, 1, false⟩,
   ⟨475, 477, 64, 41, 12, 1, false⟩, ⟨477, 479, 64, 41, 11, 1, false⟩,
   ⟨479, 481, 64, 41, 10, 1, false⟩, ⟨481, 483, 64, 41, 10, 1, false⟩,
   ⟨483, 487, 64, 41, 14, 1, false⟩, ⟨487, 491, 64, 41, 10, 1, false⟩,
   ⟨491, 495, 64, 41, 10, 1, false⟩, ⟨495, 499, 64, 41, 9, 1, false⟩,
   ⟨499, 503, 64, 41, 9, 1, false⟩, ⟨503, 507, 64, 41, 8, 1, false⟩,
   ⟨507, 511, 64, 41, 8, 1, false⟩, ⟨511, 515, 64, 41, 8, 1, false⟩,
   ⟨515, 523, 64, 40, 10, 1, false⟩, ⟨523, 531, 64, 40, 9, 1, false⟩,
   ⟨531, 539, 64, 40, 8, 1, false⟩, ⟨539, 547, 64, 40, 8, 1, false⟩,
   ⟨547, 555, 64, 40, 8, 1, false⟩, ⟨555, 563, 64, 40, 7, 1, false⟩,
   ⟨563, 571, 64, 40, 7, 1, false⟩, ⟨571, 579, 64, 40, 7, 1, false⟩,
   ⟨579, 587, 64, 39, 7, 1, false⟩, ⟨587, 595, 64, 39, 6, 1, false⟩,
   ⟨595, 611, 64, 39, 9, 1, false⟩, ⟨611, 627, 64, 39, 8, 1, false⟩,
   ⟨627, 643, 64, 39, 8, 1, false⟩, ⟨643, 659, 64, 38, 7, 1, false⟩,
   ⟨659, 675, 64, 38, 7, 1, false⟩, ⟨675, 691, 64, 38, 7, 1, false⟩,
   ⟨691, 707, 64, 38, 6, 1, false⟩, ⟨707, 723, 64, 37, 6, 1, false⟩,
   ⟨723, 739, 64, 37, 6, 1, false⟩, ⟨739, 755, 64, 37, 6, 1, false⟩,
   ⟨755, 771, 64, 37, 6, 1, false⟩, ⟨771, 787, 64, 36, 6, 1, false⟩,
   ⟨787, 803, 64, 36, 6, 1, false⟩, ⟨803, 819, 64, 36, 6, 1, false⟩,
   ⟨819, 835, 64, 36, 6, 1, false⟩, ⟨835, 867, 64, 35, 8, 1, false⟩,
   ⟨867, 899, 64, 35, 7, 1, false⟩, ⟨899, 931, 64, 34, 7, 1, false⟩,
   ⟨931, 963, 64, 34, 6, 1, false⟩, ⟨963, 995, 64, 33, 6, 1, false⟩,
   ⟨995, 1027, 64, 33, 6, 1, false⟩, ⟨1027, 1059, 64, 32, 6, 1, false⟩,
   ⟨1059, 1091, 64, 32, 6, 1, false⟩, ⟨1091, 1123, 64, 31, 5, 1, false⟩,
   ⟨1123, 1155, 64, 31, 7, 0, false⟩, ⟨1155, 1219, 64, 30, 8, 1, false⟩,
   ⟨1219, 1283, 64, 29, 6, 1, false⟩, ⟨1283, 1347, 64, 28, 7, 0, false⟩,
   ⟨1347, 1411, 64, 27, 6, 0, false⟩, ⟨1411, 1475, 64, 26, 6, 0, false⟩,
   ⟨1475, 1539, 64, 25, 5, 0, false⟩, ⟨1539, 1603, 64, 24, 5, 0, false⟩,
   ⟨1603, 1667, 64, 23, 5, 0, false⟩, ⟨1667, 1795, 64, 22, 7, 0, false⟩,
   ⟨1795, 1923, 64, 20, 6, 0, false⟩, ⟨1923, 2051, 64, 18, 6, 0, false⟩,
   ⟨2051, 2179, 64, 16, 5, 0, false⟩, ⟨2179, 2307, 64, 14, 5, 0, false⟩,
   ⟨2307, 2435, 64, 12, 5, 0, false⟩, ⟨2435, 2563, 64, 10, 5, 0, false⟩,
   ⟨2563, 2819, 64, 8, 6, 0, false⟩, ⟨2819, 3072, 64, 4, 4, 0, false⟩]
theorem pcp022_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 5 48 1 3072 64 473 64 pcp022_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od5_s1_65 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od5_s1 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 5
        473 64 3072 64) :=
  pcp022_oddSeg 5 473 64 (by decide) 3072 64 (by decide)
    pcp022_od5_s1_boxes rfl pcp022_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
