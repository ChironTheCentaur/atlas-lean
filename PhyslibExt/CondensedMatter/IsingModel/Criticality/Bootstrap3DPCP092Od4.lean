/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP092Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[2733/2000,2739/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp092_od4_s0_0 :
    pcp092_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_1 :
    pcp092_odBoxOk 4
      ⟨81, 83, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_2 :
    pcp092_odBoxOk 4
      ⟨83, 85, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_3 :
    pcp092_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_4 :
    pcp092_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_5 :
    pcp092_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_6 :
    pcp092_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_7 :
    pcp092_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_8 :
    pcp092_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_9 :
    pcp092_odBoxOk 4
      ⟨92, 93, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_10 :
    pcp092_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_11 :
    pcp092_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_12 :
    pcp092_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_13 :
    pcp092_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_14 :
    pcp092_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_15 :
    pcp092_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_16 :
    pcp092_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_17 :
    pcp092_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_18 :
    pcp092_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_19 :
    pcp092_odBoxOk 4
      ⟨387, 388, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_20 :
    pcp092_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_21 :
    pcp092_odBoxOk 4
      ⟨777, 778, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_22 :
    pcp092_odBoxOk 4
      ⟨1556, 1557, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_23 :
    pcp092_odBoxOk 4
      ⟨1557, 1558, 256, 48, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s0_24 :
    pcp092_odBoxOk 4
      ⟨6232, 6233, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
def pcp092_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 10, 1, true⟩, ⟨81, 83, 16, 43, 12, 4, true⟩, ⟨83, 85, 16, 43, 11, 1, true⟩,
   ⟨85, 87, 16, 43, 12, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩, ⟨88, 89, 16, 43, 10, 1, false⟩,
   ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 11, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩,
   ⟨92, 93, 16, 43, 13, 1, false⟩, ⟨186, 187, 32, 43, 10, 1, false⟩,
   ⟨187, 188, 32, 43, 10, 1, false⟩, ⟨188, 189, 32, 43, 11, 1, false⟩,
   ⟨189, 190, 32, 43, 11, 1, false⟩, ⟨190, 191, 32, 43, 12, 1, false⟩,
   ⟨191, 192, 32, 43, 13, 1, false⟩, ⟨384, 385, 64, 42, 12, 1, false⟩,
   ⟨385, 386, 64, 42, 12, 1, false⟩, ⟨386, 387, 64, 42, 13, 1, false⟩,
   ⟨387, 388, 64, 42, 15, 1, false⟩, ⟨776, 777, 128, 42, 13, 1, false⟩,
   ⟨777, 778, 128, 42, 15, 1, false⟩, ⟨1556, 1557, 256, 48, 15, 1, false⟩,
   ⟨1557, 1558, 256, 48, 17, 2, false⟩, ⟨6232, 6233, 1024, 48, 17, 2, false⟩]
theorem pcp092_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 4 48 1 6233 1024 80 16 pcp092_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp092_od4_s0 :
    OnRect 1027 1030 2733 2739 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp092_alpha 48 1 4
        80 16 6233 1024) :=
  pcp092_oddSeg 4 80 16 (by decide) 6233 1024 (by decide)
    pcp092_od4_s0_boxes rfl pcp092_od4_s0_ok

theorem pcp092_od4_s1_0 :
    pcp092_odBoxOk 4
      ⟨6265, 6267, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_1 :
    pcp092_odBoxOk 4
      ⟨6267, 6271, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_2 :
    pcp092_odBoxOk 4
      ⟨6271, 6279, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_3 :
    pcp092_odBoxOk 4
      ⟨6279, 6295, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_4 :
    pcp092_odBoxOk 4
      ⟨6295, 6311, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_5 :
    pcp092_odBoxOk 4
      ⟨6311, 6327, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_6 :
    pcp092_odBoxOk 4
      ⟨6327, 6343, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_7 :
    pcp092_odBoxOk 4
      ⟨6343, 6375, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_8 :
    pcp092_odBoxOk 4
      ⟨6375, 6407, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_9 :
    pcp092_odBoxOk 4
      ⟨6407, 6439, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_10 :
    pcp092_odBoxOk 4
      ⟨6439, 6471, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_11 :
    pcp092_odBoxOk 4
      ⟨6471, 6503, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_12 :
    pcp092_odBoxOk 4
      ⟨6503, 6535, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_13 :
    pcp092_odBoxOk 4
      ⟨6535, 6599, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_14 :
    pcp092_odBoxOk 4
      ⟨6599, 6663, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_15 :
    pcp092_odBoxOk 4
      ⟨6663, 6727, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_16 :
    pcp092_odBoxOk 4
      ⟨6727, 6791, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_17 :
    pcp092_odBoxOk 4
      ⟨6791, 6855, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_18 :
    pcp092_odBoxOk 4
      ⟨6855, 6919, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_19 :
    pcp092_odBoxOk 4
      ⟨6919, 6983, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_20 :
    pcp092_odBoxOk 4
      ⟨6983, 7047, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_21 :
    pcp092_odBoxOk 4
      ⟨7047, 7111, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_22 :
    pcp092_odBoxOk 4
      ⟨7111, 7239, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_23 :
    pcp092_odBoxOk 4
      ⟨7239, 7367, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_24 :
    pcp092_odBoxOk 4
      ⟨7367, 7495, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_25 :
    pcp092_odBoxOk 4
      ⟨7495, 7623, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_26 :
    pcp092_odBoxOk 4
      ⟨7623, 7751, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_27 :
    pcp092_odBoxOk 4
      ⟨7751, 7879, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_28 :
    pcp092_odBoxOk 4
      ⟨7879, 8007, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_29 :
    pcp092_odBoxOk 4
      ⟨8007, 8135, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_30 :
    pcp092_odBoxOk 4
      ⟨8135, 8263, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_31 :
    pcp092_odBoxOk 4
      ⟨8263, 8391, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_32 :
    pcp092_odBoxOk 4
      ⟨8391, 8519, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_33 :
    pcp092_odBoxOk 4
      ⟨8519, 8647, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_34 :
    pcp092_odBoxOk 4
      ⟨8647, 8775, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_35 :
    pcp092_odBoxOk 4
      ⟨8775, 8903, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_36 :
    pcp092_odBoxOk 4
      ⟨8903, 9031, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_37 :
    pcp092_odBoxOk 4
      ⟨9031, 9159, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_38 :
    pcp092_odBoxOk 4
      ⟨9159, 9287, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_39 :
    pcp092_odBoxOk 4
      ⟨9287, 9415, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_40 :
    pcp092_odBoxOk 4
      ⟨9415, 9543, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_41 :
    pcp092_odBoxOk 4
      ⟨9543, 9671, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_42 :
    pcp092_odBoxOk 4
      ⟨9671, 9799, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_43 :
    pcp092_odBoxOk 4
      ⟨9799, 9927, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_44 :
    pcp092_odBoxOk 4
      ⟨9927, 10055, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_45 :
    pcp092_odBoxOk 4
      ⟨10055, 10183, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_46 :
    pcp092_odBoxOk 4
      ⟨10183, 10311, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_47 :
    pcp092_odBoxOk 4
      ⟨10311, 10439, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_48 :
    pcp092_odBoxOk 4
      ⟨10439, 10567, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_49 :
    pcp092_odBoxOk 4
      ⟨10567, 10695, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_50 :
    pcp092_odBoxOk 4
      ⟨10695, 10823, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_51 :
    pcp092_odBoxOk 4
      ⟨10823, 10951, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_52 :
    pcp092_odBoxOk 4
      ⟨10951, 11079, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_53 :
    pcp092_odBoxOk 4
      ⟨11079, 11207, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_54 :
    pcp092_odBoxOk 4
      ⟨11207, 11335, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_55 :
    pcp092_odBoxOk 4
      ⟨11335, 11463, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_56 :
    pcp092_odBoxOk 4
      ⟨11463, 11591, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_57 :
    pcp092_odBoxOk 4
      ⟨11591, 11719, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_58 :
    pcp092_odBoxOk 4
      ⟨11719, 11847, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_59 :
    pcp092_odBoxOk 4
      ⟨11847, 12103, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_60 :
    pcp092_odBoxOk 4
      ⟨12103, 12359, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_61 :
    pcp092_odBoxOk 4
      ⟨12359, 12615, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_62 :
    pcp092_odBoxOk 4
      ⟨12615, 12871, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_63 :
    pcp092_odBoxOk 4
      ⟨12871, 13127, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_64 :
    pcp092_odBoxOk 4
      ⟨13127, 13383, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_65 :
    pcp092_odBoxOk 4
      ⟨13383, 13639, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_66 :
    pcp092_odBoxOk 4
      ⟨13639, 13895, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_67 :
    pcp092_odBoxOk 4
      ⟨13895, 14151, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_68 :
    pcp092_odBoxOk 4
      ⟨14151, 14407, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_69 :
    pcp092_odBoxOk 4
      ⟨14407, 14919, 1024, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_70 :
    pcp092_odBoxOk 4
      ⟨14919, 15431, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_71 :
    pcp092_odBoxOk 4
      ⟨15431, 15943, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_72 :
    pcp092_odBoxOk 4
      ⟨15943, 16455, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_73 :
    pcp092_odBoxOk 4
      ⟨16455, 16967, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_74 :
    pcp092_odBoxOk 4
      ⟨16967, 17479, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_75 :
    pcp092_odBoxOk 4
      ⟨17479, 17991, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_76 :
    pcp092_odBoxOk 4
      ⟨17991, 18503, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_77 :
    pcp092_odBoxOk 4
      ⟨18503, 19015, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_78 :
    pcp092_odBoxOk 4
      ⟨19015, 19527, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_79 :
    pcp092_odBoxOk 4
      ⟨19527, 20551, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_80 :
    pcp092_odBoxOk 4
      ⟨20551, 21575, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_81 :
    pcp092_odBoxOk 4
      ⟨21575, 22599, 1024, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_82 :
    pcp092_odBoxOk 4
      ⟨22599, 23623, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_83 :
    pcp092_odBoxOk 4
      ⟨23623, 24647, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_84 :
    pcp092_odBoxOk 4
      ⟨24647, 25671, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_85 :
    pcp092_odBoxOk 4
      ⟨25671, 26695, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_86 :
    pcp092_odBoxOk 4
      ⟨26695, 27719, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_87 :
    pcp092_odBoxOk 4
      ⟨27719, 28743, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_88 :
    pcp092_odBoxOk 4
      ⟨28743, 29767, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_89 :
    pcp092_odBoxOk 4
      ⟨29767, 31815, 1024, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_90 :
    pcp092_odBoxOk 4
      ⟨31815, 33863, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_91 :
    pcp092_odBoxOk 4
      ⟨33863, 35911, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_92 :
    pcp092_odBoxOk 4
      ⟨35911, 37959, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_93 :
    pcp092_odBoxOk 4
      ⟨37959, 40007, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_94 :
    pcp092_odBoxOk 4
      ⟨40007, 42055, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_95 :
    pcp092_odBoxOk 4
      ⟨42055, 44103, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_96 :
    pcp092_odBoxOk 4
      ⟨44103, 46151, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od4_s1_97 :
    pcp092_odBoxOk 4
      ⟨46151, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp092_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6265, 6267, 1024, 48, 14, 1, false⟩, ⟨6267, 6271, 1024, 48, 14, 1, false⟩,
   ⟨6271, 6279, 1024, 42, 14, 1, false⟩, ⟨6279, 6295, 1024, 42, 16, 1, false⟩,
   ⟨6295, 6311, 1024, 42, 13, 1, false⟩, ⟨6311, 6327, 1024, 42, 12, 1, false⟩,
   ⟨6327, 6343, 1024, 42, 11, 1, false⟩, ⟨6343, 6375, 1024, 42, 13, 1, false⟩,
   ⟨6375, 6407, 1024, 42, 11, 1, false⟩, ⟨6407, 6439, 1024, 42, 11, 1, false⟩,
   ⟨6439, 6471, 1024, 42, 10, 1, false⟩, ⟨6471, 6503, 1024, 42, 10, 1, false⟩,
   ⟨6503, 6535, 1024, 42, 10, 1, false⟩, ⟨6535, 6599, 1024, 42, 11, 1, false⟩,
   ⟨6599, 6663, 1024, 42, 10, 1, false⟩, ⟨6663, 6727, 1024, 42, 10, 1, false⟩,
   ⟨6727, 6791, 1024, 42, 9, 1, false⟩, ⟨6791, 6855, 1024, 42, 9, 1, false⟩,
   ⟨6855, 6919, 1024, 42, 9, 1, false⟩, ⟨6919, 6983, 1024, 42, 9, 1, false⟩,
   ⟨6983, 7047, 1024, 42, 8, 1, false⟩, ⟨7047, 7111, 1024, 42, 8, 1, false⟩,
   ⟨7111, 7239, 1024, 42, 11, 1, false⟩, ⟨7239, 7367, 1024, 41, 9, 1, false⟩,
   ⟨7367, 7495, 1024, 41, 9, 1, false⟩, ⟨7495, 7623, 1024, 41, 9, 1, false⟩,
   ⟨7623, 7751, 1024, 41, 8, 1, false⟩, ⟨7751, 7879, 1024, 41, 8, 1, false⟩,
   ⟨7879, 8007, 1024, 41, 8, 1, false⟩, ⟨8007, 8135, 1024, 41, 8, 1, false⟩,
   ⟨8135, 8263, 1024, 41, 8, 1, false⟩, ⟨8263, 8391, 1024, 40, 7, 1, false⟩,
   ⟨8391, 8519, 1024, 40, 7, 1, false⟩, ⟨8519, 8647, 1024, 40, 7, 1, false⟩,
   ⟨8647, 8775, 1024, 40, 7, 1, false⟩, ⟨8775, 8903, 1024, 40, 7, 1, false⟩,
   ⟨8903, 9031, 1024, 40, 7, 1, false⟩, ⟨9031, 9159, 1024, 40, 7, 1, false⟩,
   ⟨9159, 9287, 1024, 40, 7, 1, false⟩, ⟨9287, 9415, 1024, 39, 7, 1, false⟩,
   ⟨9415, 9543, 1024, 39, 7, 1, false⟩, ⟨9543, 9671, 1024, 39, 7, 1, false⟩,
   ⟨9671, 9799, 1024, 39, 7, 1, false⟩, ⟨9799, 9927, 1024, 39, 7, 1, false⟩,
   ⟨9927, 10055, 1024, 39, 7, 1, false⟩, ⟨10055, 10183, 1024, 39, 7, 1, false⟩,
   ⟨10183, 10311, 1024, 39, 7, 1, false⟩, ⟨10311, 10439, 1024, 38, 7, 1, false⟩,
   ⟨10439, 10567, 1024, 38, 7, 1, false⟩, ⟨10567, 10695, 1024, 38, 7, 1, false⟩,
   ⟨10695, 10823, 1024, 38, 7, 1, false⟩, ⟨10823, 10951, 1024, 38, 7, 1, false⟩,
   ⟨10951, 11079, 1024, 38, 7, 1, false⟩, ⟨11079, 11207, 1024, 38, 7, 1, false⟩,
   ⟨11207, 11335, 1024, 38, 7, 1, false⟩, ⟨11335, 11463, 1024, 37, 7, 1, false⟩,
   ⟨11463, 11591, 1024, 37, 7, 1, false⟩, ⟨11591, 11719, 1024, 37, 6, 1, false⟩,
   ⟨11719, 11847, 1024, 37, 6, 1, false⟩, ⟨11847, 12103, 1024, 37, 9, 1, false⟩]
def pcp092_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨12103, 12359, 1024, 37, 7, 1, false⟩, ⟨12359, 12615, 1024, 36, 7, 1, false⟩,
   ⟨12615, 12871, 1024, 36, 7, 1, false⟩, ⟨12871, 13127, 1024, 36, 6, 1, false⟩,
   ⟨13127, 13383, 1024, 36, 6, 1, false⟩, ⟨13383, 13639, 1024, 35, 5, 1, false⟩,
   ⟨13639, 13895, 1024, 35, 5, 1, false⟩, ⟨13895, 14151, 1024, 35, 5, 1, false⟩,
   ⟨14151, 14407, 1024, 35, 5, 1, false⟩, ⟨14407, 14919, 1024, 34, 9, 1, false⟩,
   ⟨14919, 15431, 1024, 34, 7, 1, false⟩, ⟨15431, 15943, 1024, 33, 6, 1, false⟩,
   ⟨15943, 16455, 1024, 33, 5, 1, false⟩, ⟨16455, 16967, 1024, 32, 5, 1, false⟩,
   ⟨16967, 17479, 1024, 32, 5, 1, false⟩, ⟨17479, 17991, 1024, 31, 5, 1, false⟩,
   ⟨17991, 18503, 1024, 31, 5, 1, false⟩, ⟨18503, 19015, 1024, 30, 5, 1, false⟩,
   ⟨19015, 19527, 1024, 30, 5, 0, false⟩, ⟨19527, 20551, 1024, 29, 7, 1, false⟩,
   ⟨20551, 21575, 1024, 28, 6, 1, false⟩, ⟨21575, 22599, 1024, 27, 7, 0, false⟩,
   ⟨22599, 23623, 1024, 26, 5, 0, false⟩, ⟨23623, 24647, 1024, 25, 5, 0, false⟩,
   ⟨24647, 25671, 1024, 24, 5, 0, false⟩, ⟨25671, 26695, 1024, 23, 5, 0, false⟩,
   ⟨26695, 27719, 1024, 22, 4, 0, false⟩, ⟨27719, 28743, 1024, 21, 4, 0, false⟩,
   ⟨28743, 29767, 1024, 20, 4, 0, false⟩, ⟨29767, 31815, 1024, 19, 7, 0, false⟩,
   ⟨31815, 33863, 1024, 17, 6, 0, false⟩, ⟨33863, 35911, 1024, 15, 5, 0, false⟩,
   ⟨35911, 37959, 1024, 13, 5, 0, false⟩, ⟨37959, 40007, 1024, 11, 5, 0, false⟩,
   ⟨40007, 42055, 1024, 9, 5, 0, false⟩, ⟨42055, 44103, 1024, 7, 4, 0, false⟩,
   ⟨44103, 46151, 1024, 5, 4, 0, false⟩, ⟨46151, 49152, 1024, 3, 3, 0, false⟩]
def pcp092_od4_s1_boxes : List OddFastBox :=
  pcp092_od4_s1_boxes_c0 ++ pcp092_od4_s1_boxes_c1
private theorem pcp092_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 4 48 1 49152 1024
      12103 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 4 48 1 49152 1024
      6265 1024 (pcp092_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_59 <|
  hr
private theorem pcp092_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 4 48 1 49152 1024
      12103 1024 pcp092_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od4_s1_97 <|
  checkOddSegFast_nil (by decide)
theorem pcp092_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 4 48 1 49152 1024
      6265 1024 pcp092_od4_s1_boxes = true :=
  pcp092_od4_s1_ok_s0 <|
  pcp092_od4_s1_ok_last

theorem pcp092_od4_s1 :
    OnRect 1027 1030 2733 2739 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp092_alpha 48 1 4
        6265 1024 49152 1024) :=
  pcp092_oddSeg 4 6265 1024 (by decide) 49152 1024 (by decide)
    pcp092_od4_s1_boxes rfl pcp092_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
