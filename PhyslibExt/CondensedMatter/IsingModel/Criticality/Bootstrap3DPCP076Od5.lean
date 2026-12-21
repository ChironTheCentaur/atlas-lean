/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP076Core

/-!
# Parent Odd Continuum Chunk 5 for `[1021/2000,64/125]x[511/400,103/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp076_od5_s0_0 :
    pcp076_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_1 :
    pcp076_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_2 :
    pcp076_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_3 :
    pcp076_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_4 :
    pcp076_odBoxOk 5
      ⟨100, 101, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_5 :
    pcp076_odBoxOk 5
      ⟨101, 102, 16, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_6 :
    pcp076_odBoxOk 5
      ⟨204, 205, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_7 :
    pcp076_odBoxOk 5
      ⟨205, 206, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_8 :
    pcp076_odBoxOk 5
      ⟨206, 207, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_9 :
    pcp076_odBoxOk 5
      ⟨207, 208, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_10 :
    pcp076_odBoxOk 5
      ⟨208, 209, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_11 :
    pcp076_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_12 :
    pcp076_odBoxOk 5
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_13 :
    pcp076_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_14 :
    pcp076_odBoxOk 5
      ⟨421, 422, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_15 :
    pcp076_odBoxOk 5
      ⟨422, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_16 :
    pcp076_odBoxOk 5
      ⟨423, 424, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_17 :
    pcp076_odBoxOk 5
      ⟨424, 425, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_18 :
    pcp076_odBoxOk 5
      ⟨425, 426, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_19 :
    pcp076_odBoxOk 5
      ⟨852, 853, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_20 :
    pcp076_odBoxOk 5
      ⟨853, 854, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_21 :
    pcp076_odBoxOk 5
      ⟨854, 855, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_22 :
    pcp076_odBoxOk 5
      ⟨855, 856, 128, 42, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_23 :
    pcp076_odBoxOk 5
      ⟨3424, 3425, 512, 48, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s0_24 :
    pcp076_odBoxOk 5
      ⟨3425, 3426, 512, 48, 16, 2, false⟩ = true := by
  decide +kernel
def pcp076_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 9, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩,
   ⟨99, 100, 16, 42, 10, 1, true⟩, ⟨100, 101, 16, 42, 11, 1, true⟩,
   ⟨101, 102, 16, 42, 13, 1, true⟩, ⟨204, 205, 32, 42, 10, 1, true⟩,
   ⟨205, 206, 32, 42, 11, 1, true⟩, ⟨206, 207, 32, 42, 11, 1, true⟩,
   ⟨207, 208, 32, 42, 11, 1, true⟩, ⟨208, 209, 32, 42, 13, 1, false⟩,
   ⟨418, 419, 64, 42, 11, 1, false⟩, ⟨419, 420, 64, 42, 11, 1, false⟩,
   ⟨420, 421, 64, 42, 11, 1, false⟩, ⟨421, 422, 64, 42, 12, 1, false⟩,
   ⟨422, 423, 64, 42, 12, 1, false⟩, ⟨423, 424, 64, 42, 12, 1, false⟩,
   ⟨424, 425, 64, 42, 13, 1, false⟩, ⟨425, 426, 64, 42, 13, 1, false⟩,
   ⟨852, 853, 128, 42, 13, 1, false⟩, ⟨853, 854, 128, 42, 13, 1, false⟩,
   ⟨854, 855, 128, 42, 14, 1, false⟩, ⟨855, 856, 128, 42, 17, 2, false⟩,
   ⟨3424, 3425, 512, 48, 15, 2, false⟩, ⟨3425, 3426, 512, 48, 16, 2, false⟩]
theorem pcp076_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 5 48 1 3426 512 96 16 pcp076_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp076_od5_s0 :
    OnRect 1021 1024 2555 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp076_alpha 48 1 5
        96 16 3426 512) :=
  pcp076_oddSeg 5 96 16 (by decide) 3426 512 (by decide)
    pcp076_od5_s0_boxes rfl pcp076_od5_s0_ok

theorem pcp076_od5_s1_0 :
    pcp076_odBoxOk 5
      ⟨1797, 1798, 256, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_1 :
    pcp076_odBoxOk 5
      ⟨899, 900, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_2 :
    pcp076_odBoxOk 5
      ⟨450, 451, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_3 :
    pcp076_odBoxOk 5
      ⟨451, 452, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_4 :
    pcp076_odBoxOk 5
      ⟨452, 453, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_5 :
    pcp076_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_6 :
    pcp076_odBoxOk 5
      ⟨227, 228, 32, 41, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_7 :
    pcp076_odBoxOk 5
      ⟨228, 229, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_8 :
    pcp076_odBoxOk 5
      ⟨229, 230, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_9 :
    pcp076_odBoxOk 5
      ⟨230, 231, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_10 :
    pcp076_odBoxOk 5
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_11 :
    pcp076_odBoxOk 5
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_12 :
    pcp076_odBoxOk 5
      ⟨233, 234, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_13 :
    pcp076_odBoxOk 5
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_14 :
    pcp076_odBoxOk 5
      ⟨235, 237, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_15 :
    pcp076_odBoxOk 5
      ⟨237, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_16 :
    pcp076_odBoxOk 5
      ⟨239, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_17 :
    pcp076_odBoxOk 5
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_18 :
    pcp076_odBoxOk 5
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_19 :
    pcp076_odBoxOk 5
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_20 :
    pcp076_odBoxOk 5
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_21 :
    pcp076_odBoxOk 5
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_22 :
    pcp076_odBoxOk 5
      ⟨251, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_23 :
    pcp076_odBoxOk 5
      ⟨253, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_24 :
    pcp076_odBoxOk 5
      ⟨257, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_25 :
    pcp076_odBoxOk 5
      ⟨261, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_26 :
    pcp076_odBoxOk 5
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_27 :
    pcp076_odBoxOk 5
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_28 :
    pcp076_odBoxOk 5
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_29 :
    pcp076_odBoxOk 5
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_30 :
    pcp076_odBoxOk 5
      ⟨281, 285, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_31 :
    pcp076_odBoxOk 5
      ⟨285, 289, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_32 :
    pcp076_odBoxOk 5
      ⟨289, 297, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_33 :
    pcp076_odBoxOk 5
      ⟨297, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_34 :
    pcp076_odBoxOk 5
      ⟨305, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_35 :
    pcp076_odBoxOk 5
      ⟨313, 321, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_36 :
    pcp076_odBoxOk 5
      ⟨321, 329, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_37 :
    pcp076_odBoxOk 5
      ⟨329, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_38 :
    pcp076_odBoxOk 5
      ⟨337, 345, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_39 :
    pcp076_odBoxOk 5
      ⟨345, 353, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_40 :
    pcp076_odBoxOk 5
      ⟨353, 361, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_41 :
    pcp076_odBoxOk 5
      ⟨361, 369, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_42 :
    pcp076_odBoxOk 5
      ⟨369, 377, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_43 :
    pcp076_odBoxOk 5
      ⟨377, 393, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_44 :
    pcp076_odBoxOk 5
      ⟨393, 409, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_45 :
    pcp076_odBoxOk 5
      ⟨409, 425, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_46 :
    pcp076_odBoxOk 5
      ⟨425, 441, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_47 :
    pcp076_odBoxOk 5
      ⟨441, 457, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_48 :
    pcp076_odBoxOk 5
      ⟨457, 473, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_49 :
    pcp076_odBoxOk 5
      ⟨473, 489, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_50 :
    pcp076_odBoxOk 5
      ⟨489, 505, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_51 :
    pcp076_odBoxOk 5
      ⟨505, 521, 32, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_52 :
    pcp076_odBoxOk 5
      ⟨521, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_53 :
    pcp076_odBoxOk 5
      ⟨537, 553, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_54 :
    pcp076_odBoxOk 5
      ⟨553, 585, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_55 :
    pcp076_odBoxOk 5
      ⟨585, 617, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_56 :
    pcp076_odBoxOk 5
      ⟨617, 649, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_57 :
    pcp076_odBoxOk 5
      ⟨649, 681, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_58 :
    pcp076_odBoxOk 5
      ⟨681, 713, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_59 :
    pcp076_odBoxOk 5
      ⟨713, 745, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_60 :
    pcp076_odBoxOk 5
      ⟨745, 777, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_61 :
    pcp076_odBoxOk 5
      ⟨777, 809, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_62 :
    pcp076_odBoxOk 5
      ⟨809, 841, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_63 :
    pcp076_odBoxOk 5
      ⟨841, 873, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_64 :
    pcp076_odBoxOk 5
      ⟨873, 905, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_65 :
    pcp076_odBoxOk 5
      ⟨905, 969, 32, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_66 :
    pcp076_odBoxOk 5
      ⟨969, 1033, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_67 :
    pcp076_odBoxOk 5
      ⟨1033, 1097, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_68 :
    pcp076_odBoxOk 5
      ⟨1097, 1161, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_69 :
    pcp076_odBoxOk 5
      ⟨1161, 1225, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_70 :
    pcp076_odBoxOk 5
      ⟨1225, 1289, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_71 :
    pcp076_odBoxOk 5
      ⟨1289, 1353, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_72 :
    pcp076_odBoxOk 5
      ⟨1353, 1417, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_73 :
    pcp076_odBoxOk 5
      ⟨2834, 2953, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od5_s1_74 :
    pcp076_odBoxOk 5
      ⟨2953, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp076_od5_s1_boxes : List OddFastBox :=
  [⟨1797, 1798, 256, 47, 14, 1, false⟩, ⟨899, 900, 128, 41, 13, 1, false⟩,
   ⟨450, 451, 64, 41, 15, 1, false⟩, ⟨451, 452, 64, 41, 13, 1, false⟩,
   ⟨452, 453, 64, 41, 12, 1, false⟩, ⟨453, 454, 64, 41, 11, 1, false⟩,
   ⟨227, 228, 32, 41, 13, 2, false⟩, ⟨228, 229, 32, 41, 12, 1, false⟩,
   ⟨229, 230, 32, 41, 11, 1, false⟩, ⟨230, 231, 32, 41, 11, 1, false⟩,
   ⟨231, 232, 32, 41, 10, 1, false⟩, ⟨232, 233, 32, 41, 10, 1, false⟩,
   ⟨233, 234, 32, 41, 9, 1, false⟩, ⟨234, 235, 32, 41, 9, 1, false⟩,
   ⟨235, 237, 32, 41, 11, 1, false⟩, ⟨237, 239, 32, 41, 10, 1, false⟩,
   ⟨239, 241, 32, 41, 9, 1, false⟩, ⟨241, 243, 32, 41, 9, 1, false⟩,
   ⟨243, 245, 32, 41, 9, 1, false⟩, ⟨245, 247, 32, 41, 8, 1, false⟩,
   ⟨247, 249, 32, 41, 8, 1, false⟩, ⟨249, 251, 32, 41, 8, 1, false⟩,
   ⟨251, 253, 32, 41, 7, 1, false⟩, ⟨253, 257, 32, 41, 9, 1, false⟩,
   ⟨257, 261, 32, 40, 8, 1, false⟩, ⟨261, 265, 32, 40, 8, 1, false⟩,
   ⟨265, 269, 32, 40, 7, 1, false⟩, ⟨269, 273, 32, 40, 7, 1, false⟩,
   ⟨273, 277, 32, 40, 7, 1, false⟩, ⟨277, 281, 32, 40, 7, 1, false⟩,
   ⟨281, 285, 32, 40, 6, 1, false⟩, ⟨285, 289, 32, 40, 6, 1, false⟩,
   ⟨289, 297, 32, 39, 10, 1, false⟩, ⟨297, 305, 32, 39, 7, 1, false⟩,
   ⟨305, 313, 32, 39, 7, 1, false⟩, ⟨313, 321, 32, 39, 6, 1, false⟩,
   ⟨321, 329, 32, 38, 6, 1, false⟩, ⟨329, 337, 32, 38, 6, 1, false⟩,
   ⟨337, 345, 32, 38, 5, 1, false⟩, ⟨345, 353, 32, 38, 5, 1, false⟩,
   ⟨353, 361, 32, 37, 5, 1, false⟩, ⟨361, 369, 32, 37, 5, 1, false⟩,
   ⟨369, 377, 32, 37, 5, 1, false⟩, ⟨377, 393, 32, 37, 7, 1, false⟩,
   ⟨393, 409, 32, 36, 6, 1, false⟩, ⟨409, 425, 32, 36, 6, 1, false⟩,
   ⟨425, 441, 32, 35, 5, 1, false⟩, ⟨441, 457, 32, 35, 5, 1, false⟩,
   ⟨457, 473, 32, 34, 5, 1, false⟩, ⟨473, 489, 32, 34, 5, 1, false⟩,
   ⟨489, 505, 32, 33, 5, 1, false⟩, ⟨505, 521, 32, 33, 4, 1, false⟩,
   ⟨521, 537, 32, 32, 5, 0, false⟩, ⟨537, 553, 32, 32, 5, 0, false⟩,
   ⟨553, 585, 32, 31, 7, 1, false⟩, ⟨585, 617, 32, 30, 6, 1, false⟩,
   ⟨617, 649, 32, 29, 6, 0, false⟩, ⟨649, 681, 32, 28, 5, 0, false⟩,
   ⟨681, 713, 32, 27, 5, 0, false⟩, ⟨713, 745, 32, 26, 5, 0, false⟩,
   ⟨745, 777, 32, 25, 4, 0, false⟩, ⟨777, 809, 32, 24, 4, 0, false⟩,
   ⟨809, 841, 32, 23, 4, 0, false⟩, ⟨841, 873, 32, 22, 4, 0, false⟩,
   ⟨873, 905, 32, 21, 4, 0, false⟩, ⟨905, 969, 32, 20, 6, 1, false⟩,
   ⟨969, 1033, 32, 18, 6, 0, false⟩, ⟨1033, 1097, 32, 16, 5, 0, false⟩,
   ⟨1097, 1161, 32, 14, 5, 0, false⟩, ⟨1161, 1225, 32, 12, 5, 0, false⟩,
   ⟨1225, 1289, 32, 10, 4, 0, false⟩, ⟨1289, 1353, 32, 8, 4, 0, false⟩,
   ⟨1353, 1417, 32, 6, 4, 0, false⟩, ⟨2834, 2953, 64, 4, 3, 0, false⟩,
   ⟨2953, 3072, 64, 2, 2, 0, false⟩]
theorem pcp076_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 5 48 1 3072 64 1797 256 pcp076_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od5_s1_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp076_od5_s1 :
    OnRect 1021 1024 2555 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp076_alpha 48 1 5
        1797 256 3072 64) :=
  pcp076_oddSeg 5 1797 256 (by decide) 3072 64 (by decide)
    pcp076_od5_s1_boxes rfl pcp076_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
