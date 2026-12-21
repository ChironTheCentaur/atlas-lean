/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP018Core

/-!
# Parent Odd Continuum Chunk 7 for `[517/1000,324/625]x[2113/1600,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp018_od7_s0_0 :
    pcp018_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od7_s0_1 :
    pcp018_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od7_s0_2 :
    pcp018_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od7_s0_3 :
    pcp018_odBoxOk 7
      ⟨131, 132, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od7_s0_4 :
    pcp018_odBoxOk 7
      ⟨264, 265, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od7_s0_5 :
    pcp018_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od7_s0_6 :
    pcp018_odBoxOk 7
      ⟨266, 267, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od7_s0_7 :
    pcp018_odBoxOk 7
      ⟨267, 268, 32, 40, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od7_s0_8 :
    pcp018_odBoxOk 7
      ⟨536, 537, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od7_s0_9 :
    pcp018_odBoxOk 7
      ⟨1074, 1075, 128, 40, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp018_od7_s0_10 :
    pcp018_odBoxOk 7
      ⟨2150, 2151, 256, 46, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp018_od7_s0_11 :
    pcp018_odBoxOk 7
      ⟨8604, 8605, 1024, 46, 15, 4, true⟩ = true := by
  decide +kernel
def pcp018_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 8, 1, true⟩, ⟨129, 130, 16, 40, 9, 1, true⟩,
   ⟨130, 131, 16, 40, 10, 1, true⟩, ⟨131, 132, 16, 40, 11, 1, true⟩,
   ⟨264, 265, 32, 40, 10, 1, true⟩, ⟨265, 266, 32, 40, 10, 1, true⟩,
   ⟨266, 267, 32, 40, 11, 1, true⟩, ⟨267, 268, 32, 40, 14, 1, true⟩,
   ⟨536, 537, 64, 40, 12, 1, true⟩, ⟨1074, 1075, 128, 40, 13, 1, true⟩,
   ⟨2150, 2151, 256, 46, 13, 4, true⟩, ⟨8604, 8605, 1024, 46, 15, 4, true⟩]
theorem pcp018_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 7 48 1 8605 1024 128 16 pcp018_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od7_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 7
        128 16 8605 1024) :=
  pcp018_oddSeg 7 128 16 (by decide) 8605 1024 (by decide)
    pcp018_od7_s0_boxes rfl pcp018_od7_s0_ok

theorem pcp018_od7_s1_0 :
    pcp018_odBoxOk 7
      ⟨8861, 8863, 1024, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_1 :
    pcp018_odBoxOk 7
      ⟨8863, 8867, 1024, 46, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_2 :
    pcp018_odBoxOk 7
      ⟨8867, 8875, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_3 :
    pcp018_odBoxOk 7
      ⟨8875, 8891, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_4 :
    pcp018_odBoxOk 7
      ⟨8891, 8907, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_5 :
    pcp018_odBoxOk 7
      ⟨8907, 8939, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_6 :
    pcp018_odBoxOk 7
      ⟨8939, 8971, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_7 :
    pcp018_odBoxOk 7
      ⟨8971, 9003, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_8 :
    pcp018_odBoxOk 7
      ⟨9003, 9035, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_9 :
    pcp018_odBoxOk 7
      ⟨9035, 9067, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_10 :
    pcp018_odBoxOk 7
      ⟨9067, 9099, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_11 :
    pcp018_odBoxOk 7
      ⟨9099, 9163, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_12 :
    pcp018_odBoxOk 7
      ⟨9163, 9227, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_13 :
    pcp018_odBoxOk 7
      ⟨9227, 9291, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_14 :
    pcp018_odBoxOk 7
      ⟨9291, 9355, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_15 :
    pcp018_odBoxOk 7
      ⟨9355, 9419, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_16 :
    pcp018_odBoxOk 7
      ⟨9419, 9483, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_17 :
    pcp018_odBoxOk 7
      ⟨9483, 9547, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_18 :
    pcp018_odBoxOk 7
      ⟨9547, 9611, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_19 :
    pcp018_odBoxOk 7
      ⟨9611, 9675, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_20 :
    pcp018_odBoxOk 7
      ⟨9675, 9739, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_21 :
    pcp018_odBoxOk 7
      ⟨9739, 9867, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_22 :
    pcp018_odBoxOk 7
      ⟨9867, 9995, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_23 :
    pcp018_odBoxOk 7
      ⟨9995, 10123, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_24 :
    pcp018_odBoxOk 7
      ⟨10123, 10251, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_25 :
    pcp018_odBoxOk 7
      ⟨10251, 10379, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_26 :
    pcp018_odBoxOk 7
      ⟨10379, 10507, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_27 :
    pcp018_odBoxOk 7
      ⟨10507, 10635, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_28 :
    pcp018_odBoxOk 7
      ⟨10635, 10763, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_29 :
    pcp018_odBoxOk 7
      ⟨10763, 10891, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_30 :
    pcp018_odBoxOk 7
      ⟨10891, 11019, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_31 :
    pcp018_odBoxOk 7
      ⟨11019, 11147, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_32 :
    pcp018_odBoxOk 7
      ⟨11147, 11275, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_33 :
    pcp018_odBoxOk 7
      ⟨11275, 11403, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_34 :
    pcp018_odBoxOk 7
      ⟨11403, 11531, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_35 :
    pcp018_odBoxOk 7
      ⟨11531, 11787, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_36 :
    pcp018_odBoxOk 7
      ⟨11787, 12043, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_37 :
    pcp018_odBoxOk 7
      ⟨12043, 12299, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_38 :
    pcp018_odBoxOk 7
      ⟨12299, 12555, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_39 :
    pcp018_odBoxOk 7
      ⟨12555, 12811, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_40 :
    pcp018_odBoxOk 7
      ⟨12811, 13067, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_41 :
    pcp018_odBoxOk 7
      ⟨13067, 13323, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_42 :
    pcp018_odBoxOk 7
      ⟨13323, 13579, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_43 :
    pcp018_odBoxOk 7
      ⟨13579, 13835, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_44 :
    pcp018_odBoxOk 7
      ⟨13835, 14091, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_45 :
    pcp018_odBoxOk 7
      ⟨14091, 14347, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_46 :
    pcp018_odBoxOk 7
      ⟨14347, 14603, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_47 :
    pcp018_odBoxOk 7
      ⟨14603, 15115, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_48 :
    pcp018_odBoxOk 7
      ⟨15115, 15627, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_49 :
    pcp018_odBoxOk 7
      ⟨15627, 16139, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_50 :
    pcp018_odBoxOk 7
      ⟨16139, 16651, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_51 :
    pcp018_odBoxOk 7
      ⟨16651, 17163, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_52 :
    pcp018_odBoxOk 7
      ⟨17163, 17675, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_53 :
    pcp018_odBoxOk 7
      ⟨17675, 18187, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_54 :
    pcp018_odBoxOk 7
      ⟨18187, 18699, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_55 :
    pcp018_odBoxOk 7
      ⟨18699, 19211, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_56 :
    pcp018_odBoxOk 7
      ⟨19211, 19723, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_57 :
    pcp018_odBoxOk 7
      ⟨19723, 20747, 1024, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_58 :
    pcp018_odBoxOk 7
      ⟨20747, 21771, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_59 :
    pcp018_odBoxOk 7
      ⟨21771, 22795, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_60 :
    pcp018_odBoxOk 7
      ⟨22795, 23819, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_61 :
    pcp018_odBoxOk 7
      ⟨23819, 24843, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_62 :
    pcp018_odBoxOk 7
      ⟨24843, 25867, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_63 :
    pcp018_odBoxOk 7
      ⟨25867, 26891, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_64 :
    pcp018_odBoxOk 7
      ⟨26891, 27915, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_65 :
    pcp018_odBoxOk 7
      ⟨27915, 28939, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_66 :
    pcp018_odBoxOk 7
      ⟨28939, 30987, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_67 :
    pcp018_odBoxOk 7
      ⟨30987, 33035, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_68 :
    pcp018_odBoxOk 7
      ⟨33035, 35083, 1024, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_69 :
    pcp018_odBoxOk 7
      ⟨35083, 37131, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_70 :
    pcp018_odBoxOk 7
      ⟨37131, 39179, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_71 :
    pcp018_odBoxOk 7
      ⟨39179, 41227, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_72 :
    pcp018_odBoxOk 7
      ⟨41227, 43275, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_73 :
    pcp018_odBoxOk 7
      ⟨43275, 45323, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od7_s1_74 :
    pcp018_odBoxOk 7
      ⟨45323, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp018_od7_s1_boxes : List OddFastBox :=
  [⟨8861, 8863, 1024, 46, 12, 1, false⟩, ⟨8863, 8867, 1024, 46, 12, 1, false⟩,
   ⟨8867, 8875, 1024, 40, 12, 1, false⟩, ⟨8875, 8891, 1024, 40, 12, 1, false⟩,
   ⟨8891, 8907, 1024, 40, 11, 1, false⟩, ⟨8907, 8939, 1024, 40, 12, 1, false⟩,
   ⟨8939, 8971, 1024, 40, 11, 1, false⟩, ⟨8971, 9003, 1024, 40, 10, 1, false⟩,
   ⟨9003, 9035, 1024, 40, 10, 1, false⟩, ⟨9035, 9067, 1024, 40, 10, 1, false⟩,
   ⟨9067, 9099, 1024, 40, 9, 1, false⟩, ⟨9099, 9163, 1024, 40, 11, 1, false⟩,
   ⟨9163, 9227, 1024, 40, 10, 1, false⟩, ⟨9227, 9291, 1024, 39, 9, 1, false⟩,
   ⟨9291, 9355, 1024, 39, 9, 1, false⟩, ⟨9355, 9419, 1024, 39, 8, 1, false⟩,
   ⟨9419, 9483, 1024, 39, 8, 1, false⟩, ⟨9483, 9547, 1024, 39, 8, 1, false⟩,
   ⟨9547, 9611, 1024, 39, 8, 1, false⟩, ⟨9611, 9675, 1024, 39, 8, 1, false⟩,
   ⟨9675, 9739, 1024, 39, 8, 1, false⟩, ⟨9739, 9867, 1024, 39, 11, 1, false⟩,
   ⟨9867, 9995, 1024, 39, 9, 1, false⟩, ⟨9995, 10123, 1024, 39, 8, 1, false⟩,
   ⟨10123, 10251, 1024, 39, 8, 1, false⟩, ⟨10251, 10379, 1024, 38, 8, 1, false⟩,
   ⟨10379, 10507, 1024, 38, 8, 1, false⟩, ⟨10507, 10635, 1024, 38, 7, 1, false⟩,
   ⟨10635, 10763, 1024, 38, 7, 1, false⟩, ⟨10763, 10891, 1024, 38, 7, 1, false⟩,
   ⟨10891, 11019, 1024, 38, 7, 1, false⟩, ⟨11019, 11147, 1024, 38, 7, 1, false⟩,
   ⟨11147, 11275, 1024, 38, 6, 1, false⟩, ⟨11275, 11403, 1024, 37, 6, 1, false⟩,
   ⟨11403, 11531, 1024, 37, 6, 1, false⟩, ⟨11531, 11787, 1024, 37, 9, 1, false⟩,
   ⟨11787, 12043, 1024, 37, 8, 1, false⟩, ⟨12043, 12299, 1024, 37, 7, 1, false⟩,
   ⟨12299, 12555, 1024, 36, 7, 1, false⟩, ⟨12555, 12811, 1024, 36, 6, 1, false⟩,
   ⟨12811, 13067, 1024, 36, 6, 1, false⟩, ⟨13067, 13323, 1024, 36, 6, 1, false⟩,
   ⟨13323, 13579, 1024, 35, 6, 1, false⟩, ⟨13579, 13835, 1024, 35, 6, 1, false⟩,
   ⟨13835, 14091, 1024, 35, 6, 1, false⟩, ⟨14091, 14347, 1024, 35, 6, 1, false⟩,
   ⟨14347, 14603, 1024, 34, 6, 1, false⟩, ⟨14603, 15115, 1024, 34, 8, 1, false⟩,
   ⟨15115, 15627, 1024, 34, 7, 1, false⟩, ⟨15627, 16139, 1024, 33, 6, 1, false⟩,
   ⟨16139, 16651, 1024, 33, 6, 1, false⟩, ⟨16651, 17163, 1024, 32, 6, 1, false⟩,
   ⟨17163, 17675, 1024, 32, 6, 1, false⟩, ⟨17675, 18187, 1024, 31, 5, 1, false⟩,
   ⟨18187, 18699, 1024, 31, 5, 1, false⟩, ⟨18699, 19211, 1024, 30, 5, 1, false⟩,
   ⟨19211, 19723, 1024, 30, 5, 1, false⟩, ⟨19723, 20747, 1024, 29, 8, 1, false⟩,
   ⟨20747, 21771, 1024, 28, 6, 1, false⟩, ⟨21771, 22795, 1024, 27, 6, 1, false⟩,
   ⟨22795, 23819, 1024, 26, 6, 0, false⟩, ⟨23819, 24843, 1024, 25, 6, 0, false⟩,
   ⟨24843, 25867, 1024, 24, 5, 0, false⟩, ⟨25867, 26891, 1024, 23, 5, 0, false⟩,
   ⟨26891, 27915, 1024, 22, 5, 0, false⟩, ⟨27915, 28939, 1024, 21, 4, 0, false⟩,
   ⟨28939, 30987, 1024, 20, 7, 1, false⟩, ⟨30987, 33035, 1024, 18, 6, 0, false⟩,
   ⟨33035, 35083, 1024, 16, 6, 0, false⟩, ⟨35083, 37131, 1024, 14, 5, 0, false⟩,
   ⟨37131, 39179, 1024, 12, 5, 0, false⟩, ⟨39179, 41227, 1024, 10, 5, 0, false⟩,
   ⟨41227, 43275, 1024, 8, 4, 0, false⟩, ⟨43275, 45323, 1024, 6, 4, 0, false⟩,
   ⟨45323, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp018_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 7 48 1 49152 1024 8861 1024 pcp018_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od7_s1_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od7_s1 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 7
        8861 1024 49152 1024) :=
  pcp018_oddSeg 7 8861 1024 (by decide) 49152 1024 (by decide)
    pcp018_od7_s1_boxes rfl pcp018_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
