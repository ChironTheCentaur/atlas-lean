/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem1Core

/-!
# Single Spin Chunk 4 for `[0.50225, 0.502625] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [10..10]` for `ltS1rem1` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem1_sp10_0 :
    ltS1rem1_boxOk 10 ⟨1408, 1409, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_1 :
    ltS1rem1_boxOk 10 ⟨1409, 1411, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_2 :
    ltS1rem1_boxOk 10 ⟨1411, 1413, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_3 :
    ltS1rem1_boxOk 10 ⟨1413, 1415, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_4 :
    ltS1rem1_boxOk 10 ⟨1415, 1417, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_5 :
    ltS1rem1_boxOk 10 ⟨1417, 1419, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_6 :
    ltS1rem1_boxOk 10 ⟨1419, 1423, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_7 :
    ltS1rem1_boxOk 10 ⟨1423, 1427, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_8 :
    ltS1rem1_boxOk 10 ⟨1427, 1431, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_9 :
    ltS1rem1_boxOk 10 ⟨1431, 1435, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_10 :
    ltS1rem1_boxOk 10 ⟨1435, 1439, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_11 :
    ltS1rem1_boxOk 10 ⟨1439, 1443, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_12 :
    ltS1rem1_boxOk 10 ⟨1443, 1447, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_13 :
    ltS1rem1_boxOk 10 ⟨1447, 1451, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_14 :
    ltS1rem1_boxOk 10 ⟨1451, 1455, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_15 :
    ltS1rem1_boxOk 10 ⟨1455, 1463, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_16 :
    ltS1rem1_boxOk 10 ⟨1463, 1471, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_17 :
    ltS1rem1_boxOk 10 ⟨1471, 1479, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_18 :
    ltS1rem1_boxOk 10 ⟨1479, 1487, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_19 :
    ltS1rem1_boxOk 10 ⟨1487, 1495, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_20 :
    ltS1rem1_boxOk 10 ⟨1495, 1503, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_21 :
    ltS1rem1_boxOk 10 ⟨1503, 1511, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_22 :
    ltS1rem1_boxOk 10 ⟨1511, 1519, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_23 :
    ltS1rem1_boxOk 10 ⟨1519, 1527, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_24 :
    ltS1rem1_boxOk 10 ⟨1527, 1535, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_25 :
    ltS1rem1_boxOk 10 ⟨1535, 1543, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_26 :
    ltS1rem1_boxOk 10 ⟨1543, 1551, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_27 :
    ltS1rem1_boxOk 10 ⟨1551, 1559, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_28 :
    ltS1rem1_boxOk 10 ⟨1559, 1575, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_29 :
    ltS1rem1_boxOk 10 ⟨1575, 1591, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_30 :
    ltS1rem1_boxOk 10 ⟨1591, 1607, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_31 :
    ltS1rem1_boxOk 10 ⟨1607, 1623, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_32 :
    ltS1rem1_boxOk 10 ⟨1623, 1639, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_33 :
    ltS1rem1_boxOk 10 ⟨1639, 1655, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_34 :
    ltS1rem1_boxOk 10 ⟨1655, 1671, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_35 :
    ltS1rem1_boxOk 10 ⟨1671, 1687, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_36 :
    ltS1rem1_boxOk 10 ⟨1687, 1703, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_37 :
    ltS1rem1_boxOk 10 ⟨1703, 1719, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_38 :
    ltS1rem1_boxOk 10 ⟨1719, 1735, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_39 :
    ltS1rem1_boxOk 10 ⟨1735, 1751, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_40 :
    ltS1rem1_boxOk 10 ⟨1751, 1767, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_41 :
    ltS1rem1_boxOk 10 ⟨1767, 1783, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_42 :
    ltS1rem1_boxOk 10 ⟨1783, 1799, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_43 :
    ltS1rem1_boxOk 10 ⟨1799, 1831, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_44 :
    ltS1rem1_boxOk 10 ⟨1831, 1863, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_45 :
    ltS1rem1_boxOk 10 ⟨1863, 1895, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_46 :
    ltS1rem1_boxOk 10 ⟨1895, 1927, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_47 :
    ltS1rem1_boxOk 10 ⟨1927, 1959, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_48 :
    ltS1rem1_boxOk 10 ⟨1959, 1991, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_49 :
    ltS1rem1_boxOk 10 ⟨1991, 2023, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_50 :
    ltS1rem1_boxOk 10 ⟨2023, 2055, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_51 :
    ltS1rem1_boxOk 10 ⟨2055, 2087, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_52 :
    ltS1rem1_boxOk 10 ⟨2087, 2119, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_53 :
    ltS1rem1_boxOk 10 ⟨2119, 2151, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_54 :
    ltS1rem1_boxOk 10 ⟨2151, 2183, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_55 :
    ltS1rem1_boxOk 10 ⟨2183, 2215, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_56 :
    ltS1rem1_boxOk 10 ⟨2215, 2279, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_57 :
    ltS1rem1_boxOk 10 ⟨2279, 2343, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_58 :
    ltS1rem1_boxOk 10 ⟨2343, 2407, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_59 :
    ltS1rem1_boxOk 10 ⟨2407, 2471, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_60 :
    ltS1rem1_boxOk 10 ⟨2471, 2535, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_61 :
    ltS1rem1_boxOk 10 ⟨2535, 2599, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_62 :
    ltS1rem1_boxOk 10 ⟨2599, 2663, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_63 :
    ltS1rem1_boxOk 10 ⟨2663, 2727, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_64 :
    ltS1rem1_boxOk 10 ⟨2727, 2791, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_65 :
    ltS1rem1_boxOk 10 ⟨2791, 2855, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_66 :
    ltS1rem1_boxOk 10 ⟨2855, 2983, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_67 :
    ltS1rem1_boxOk 10 ⟨2983, 3111, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_68 :
    ltS1rem1_boxOk 10 ⟨3111, 3239, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_69 :
    ltS1rem1_boxOk 10 ⟨3239, 3367, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_70 :
    ltS1rem1_boxOk 10 ⟨3367, 3495, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_71 :
    ltS1rem1_boxOk 10 ⟨3495, 3623, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_72 :
    ltS1rem1_boxOk 10 ⟨3623, 3751, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_73 :
    ltS1rem1_boxOk 10 ⟨3751, 3879, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_74 :
    ltS1rem1_boxOk 10 ⟨3879, 4007, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_75 :
    ltS1rem1_boxOk 10 ⟨4007, 4135, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_76 :
    ltS1rem1_boxOk 10 ⟨4135, 4391, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_77 :
    ltS1rem1_boxOk 10 ⟨4391, 4647, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_78 :
    ltS1rem1_boxOk 10 ⟨4647, 4903, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_79 :
    ltS1rem1_boxOk 10 ⟨4903, 5159, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_80 :
    ltS1rem1_boxOk 10 ⟨5159, 5415, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_81 :
    ltS1rem1_boxOk 10 ⟨5415, 5671, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_82 :
    ltS1rem1_boxOk 10 ⟨5671, 5927, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_83 :
    ltS1rem1_boxOk 10 ⟨5927, 6183, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_84 :
    ltS1rem1_boxOk 10 ⟨6183, 6439, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_85 :
    ltS1rem1_boxOk 10 ⟨6439, 6951, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_86 :
    ltS1rem1_boxOk 10 ⟨13902, 14631, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_87 :
    ltS1rem1_boxOk 10 ⟨14631, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp10_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      10 60 1
      2471 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      10 60 1
      11 1 (ltS1rem1_sp10_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_59 <|
  hr
private theorem ltS1rem1_sp10_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      10 60 1
      2471 128 ltS1rem1_sp10_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp10_87 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem1_sp10_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      10 60 1
      11 1 ltS1rem1_sp10_boxes = true :=
  ltS1rem1_sp10_ok_s0 <|
  ltS1rem1_sp10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
