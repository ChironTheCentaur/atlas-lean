/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS32Core

/-!
# Single Spin Chunk 3 for `[0.5085, 0.5089] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..10]` for `ltS32` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS32_sp8_0 :
    ltS32_boxOk 8 ⟨1152, 1153, 128, 32, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_1 :
    ltS32_boxOk 8 ⟨1153, 1155, 128, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_2 :
    ltS32_boxOk 8 ⟨1155, 1159, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_3 :
    ltS32_boxOk 8 ⟨1159, 1163, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_4 :
    ltS32_boxOk 8 ⟨1163, 1171, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_5 :
    ltS32_boxOk 8 ⟨1171, 1179, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_6 :
    ltS32_boxOk 8 ⟨1179, 1187, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_7 :
    ltS32_boxOk 8 ⟨1187, 1195, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_8 :
    ltS32_boxOk 8 ⟨1195, 1211, 128, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_9 :
    ltS32_boxOk 8 ⟨1211, 1227, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_10 :
    ltS32_boxOk 8 ⟨1227, 1243, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_11 :
    ltS32_boxOk 8 ⟨1243, 1259, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_12 :
    ltS32_boxOk 8 ⟨1259, 1275, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_13 :
    ltS32_boxOk 8 ⟨1275, 1291, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_14 :
    ltS32_boxOk 8 ⟨1291, 1307, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_15 :
    ltS32_boxOk 8 ⟨1307, 1323, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_16 :
    ltS32_boxOk 8 ⟨1323, 1339, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_17 :
    ltS32_boxOk 8 ⟨1339, 1355, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_18 :
    ltS32_boxOk 8 ⟨1355, 1371, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_19 :
    ltS32_boxOk 8 ⟨1371, 1387, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_20 :
    ltS32_boxOk 8 ⟨1387, 1403, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_21 :
    ltS32_boxOk 8 ⟨1403, 1419, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_22 :
    ltS32_boxOk 8 ⟨1419, 1435, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_23 :
    ltS32_boxOk 8 ⟨1435, 1451, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_24 :
    ltS32_boxOk 8 ⟨1451, 1483, 128, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_25 :
    ltS32_boxOk 8 ⟨1483, 1515, 128, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_26 :
    ltS32_boxOk 8 ⟨1515, 1547, 128, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_27 :
    ltS32_boxOk 8 ⟨1547, 1579, 128, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_28 :
    ltS32_boxOk 8 ⟨1579, 1611, 128, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_29 :
    ltS32_boxOk 8 ⟨1611, 1643, 128, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_30 :
    ltS32_boxOk 8 ⟨1643, 1675, 128, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_31 :
    ltS32_boxOk 8 ⟨1675, 1707, 128, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_32 :
    ltS32_boxOk 8 ⟨1707, 1739, 128, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_33 :
    ltS32_boxOk 8 ⟨1739, 1771, 128, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_34 :
    ltS32_boxOk 8 ⟨1771, 1803, 128, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_35 :
    ltS32_boxOk 8 ⟨1803, 1835, 128, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_36 :
    ltS32_boxOk 8 ⟨1835, 1867, 128, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_37 :
    ltS32_boxOk 8 ⟨1867, 1899, 128, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_38 :
    ltS32_boxOk 8 ⟨1899, 1931, 128, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_39 :
    ltS32_boxOk 8 ⟨1931, 1963, 128, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_40 :
    ltS32_boxOk 8 ⟨1963, 2027, 128, 29, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_41 :
    ltS32_boxOk 8 ⟨2027, 2091, 128, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_42 :
    ltS32_boxOk 8 ⟨2091, 2155, 128, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_43 :
    ltS32_boxOk 8 ⟨2155, 2219, 128, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_44 :
    ltS32_boxOk 8 ⟨2219, 2283, 128, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_45 :
    ltS32_boxOk 8 ⟨2283, 2347, 128, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_46 :
    ltS32_boxOk 8 ⟨2347, 2411, 128, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_47 :
    ltS32_boxOk 8 ⟨2411, 2475, 128, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_48 :
    ltS32_boxOk 8 ⟨2475, 2539, 128, 27, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_49 :
    ltS32_boxOk 8 ⟨2539, 2603, 128, 27, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_50 :
    ltS32_boxOk 8 ⟨2603, 2667, 128, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_51 :
    ltS32_boxOk 8 ⟨2667, 2795, 128, 26, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_52 :
    ltS32_boxOk 8 ⟨2795, 2923, 128, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_53 :
    ltS32_boxOk 8 ⟨2923, 3051, 128, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_54 :
    ltS32_boxOk 8 ⟨3051, 3179, 128, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_55 :
    ltS32_boxOk 8 ⟨3179, 3307, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_56 :
    ltS32_boxOk 8 ⟨3307, 3435, 128, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_57 :
    ltS32_boxOk 8 ⟨3435, 3563, 128, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_58 :
    ltS32_boxOk 8 ⟨3563, 3691, 128, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_59 :
    ltS32_boxOk 8 ⟨3691, 3819, 128, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_60 :
    ltS32_boxOk 8 ⟨3819, 3947, 128, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_61 :
    ltS32_boxOk 8 ⟨3947, 4075, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_62 :
    ltS32_boxOk 8 ⟨4075, 4203, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_63 :
    ltS32_boxOk 8 ⟨4203, 4459, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_64 :
    ltS32_boxOk 8 ⟨4459, 4715, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_65 :
    ltS32_boxOk 8 ⟨4715, 4971, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_66 :
    ltS32_boxOk 8 ⟨4971, 5227, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_67 :
    ltS32_boxOk 8 ⟨5227, 5483, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_68 :
    ltS32_boxOk 8 ⟨5483, 5739, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_69 :
    ltS32_boxOk 8 ⟨5739, 5995, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_70 :
    ltS32_boxOk 8 ⟨5995, 6251, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_71 :
    ltS32_boxOk 8 ⟨6251, 6507, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_72 :
    ltS32_boxOk 8 ⟨6507, 6763, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_73 :
    ltS32_boxOk 8 ⟨6763, 7019, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_74 :
    ltS32_boxOk 8 ⟨7019, 7275, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_75 :
    ltS32_boxOk 8 ⟨7275, 7787, 128, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_76 :
    ltS32_boxOk 8 ⟨7787, 8299, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_77 :
    ltS32_boxOk 8 ⟨16598, 17515, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp8_78 :
    ltS32_boxOk 8 ⟨17515, 18432, 256, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      8 72 1 9 1 ltS32_sp8_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp8_78 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS32_sp10_0 :
    ltS32_boxOk 10 ⟨704, 705, 64, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_1 :
    ltS32_boxOk 10 ⟨705, 707, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_2 :
    ltS32_boxOk 10 ⟨707, 711, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_3 :
    ltS32_boxOk 10 ⟨711, 715, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_4 :
    ltS32_boxOk 10 ⟨715, 723, 64, 31, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_5 :
    ltS32_boxOk 10 ⟨723, 731, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_6 :
    ltS32_boxOk 10 ⟨731, 739, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_7 :
    ltS32_boxOk 10 ⟨739, 747, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_8 :
    ltS32_boxOk 10 ⟨747, 755, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_9 :
    ltS32_boxOk 10 ⟨755, 763, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_10 :
    ltS32_boxOk 10 ⟨763, 771, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_11 :
    ltS32_boxOk 10 ⟨771, 779, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_12 :
    ltS32_boxOk 10 ⟨779, 787, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_13 :
    ltS32_boxOk 10 ⟨787, 803, 64, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_14 :
    ltS32_boxOk 10 ⟨803, 819, 64, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_15 :
    ltS32_boxOk 10 ⟨819, 835, 64, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_16 :
    ltS32_boxOk 10 ⟨835, 851, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_17 :
    ltS32_boxOk 10 ⟨851, 867, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_18 :
    ltS32_boxOk 10 ⟨867, 883, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_19 :
    ltS32_boxOk 10 ⟨883, 899, 64, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_20 :
    ltS32_boxOk 10 ⟨899, 915, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_21 :
    ltS32_boxOk 10 ⟨915, 931, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_22 :
    ltS32_boxOk 10 ⟨931, 947, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_23 :
    ltS32_boxOk 10 ⟨947, 963, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_24 :
    ltS32_boxOk 10 ⟨963, 979, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_25 :
    ltS32_boxOk 10 ⟨979, 995, 64, 29, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_26 :
    ltS32_boxOk 10 ⟨995, 1011, 64, 29, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_27 :
    ltS32_boxOk 10 ⟨1011, 1027, 64, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_28 :
    ltS32_boxOk 10 ⟨1027, 1043, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_29 :
    ltS32_boxOk 10 ⟨1043, 1059, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_30 :
    ltS32_boxOk 10 ⟨1059, 1075, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_31 :
    ltS32_boxOk 10 ⟨1075, 1091, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_32 :
    ltS32_boxOk 10 ⟨1091, 1123, 64, 28, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_33 :
    ltS32_boxOk 10 ⟨1123, 1155, 64, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_34 :
    ltS32_boxOk 10 ⟨1155, 1187, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_35 :
    ltS32_boxOk 10 ⟨1187, 1219, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_36 :
    ltS32_boxOk 10 ⟨1219, 1251, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_37 :
    ltS32_boxOk 10 ⟨1251, 1283, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_38 :
    ltS32_boxOk 10 ⟨1283, 1315, 64, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_39 :
    ltS32_boxOk 10 ⟨1315, 1347, 64, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_40 :
    ltS32_boxOk 10 ⟨1347, 1379, 64, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_41 :
    ltS32_boxOk 10 ⟨1379, 1411, 64, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_42 :
    ltS32_boxOk 10 ⟨1411, 1443, 64, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_43 :
    ltS32_boxOk 10 ⟨1443, 1507, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_44 :
    ltS32_boxOk 10 ⟨1507, 1571, 64, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_45 :
    ltS32_boxOk 10 ⟨1571, 1635, 64, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_46 :
    ltS32_boxOk 10 ⟨1635, 1699, 64, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_47 :
    ltS32_boxOk 10 ⟨1699, 1763, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_48 :
    ltS32_boxOk 10 ⟨1763, 1827, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_49 :
    ltS32_boxOk 10 ⟨1827, 1891, 64, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_50 :
    ltS32_boxOk 10 ⟨1891, 1955, 64, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_51 :
    ltS32_boxOk 10 ⟨1955, 2019, 64, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_52 :
    ltS32_boxOk 10 ⟨2019, 2083, 64, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_53 :
    ltS32_boxOk 10 ⟨2083, 2147, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_54 :
    ltS32_boxOk 10 ⟨2147, 2211, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_55 :
    ltS32_boxOk 10 ⟨2211, 2339, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_56 :
    ltS32_boxOk 10 ⟨2339, 2467, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_57 :
    ltS32_boxOk 10 ⟨2467, 2595, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_58 :
    ltS32_boxOk 10 ⟨2595, 2723, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_59 :
    ltS32_boxOk 10 ⟨2723, 2851, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_60 :
    ltS32_boxOk 10 ⟨2851, 2979, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_61 :
    ltS32_boxOk 10 ⟨2979, 3107, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_62 :
    ltS32_boxOk 10 ⟨3107, 3235, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_63 :
    ltS32_boxOk 10 ⟨3235, 3363, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_64 :
    ltS32_boxOk 10 ⟨3363, 3491, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_65 :
    ltS32_boxOk 10 ⟨3491, 3619, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_66 :
    ltS32_boxOk 10 ⟨3619, 3747, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_67 :
    ltS32_boxOk 10 ⟨3747, 4003, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_68 :
    ltS32_boxOk 10 ⟨4003, 4259, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_69 :
    ltS32_boxOk 10 ⟨8518, 8867, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp10_70 :
    ltS32_boxOk 10 ⟨8867, 9216, 128, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS32_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      10 72 1 11 1 ltS32_sp10_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp10_70 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
