/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapCore

/-!
# Single Spin Chunk 5 for `[0.5005, 0.501125] (Δ_ε ≥ 1.0897)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS1aGap` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1aGap_sp12_0 :
    ltS1aGap_boxOk 12 ⟨1664, 1665, 128, 14, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_1 :
    ltS1aGap_boxOk 12 ⟨1665, 1666, 128, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_2 :
    ltS1aGap_boxOk 12 ⟨1666, 1667, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_3 :
    ltS1aGap_boxOk 12 ⟨1667, 1669, 128, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_4 :
    ltS1aGap_boxOk 12 ⟨1669, 1671, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_5 :
    ltS1aGap_boxOk 12 ⟨1671, 1673, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_6 :
    ltS1aGap_boxOk 12 ⟨1673, 1675, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_7 :
    ltS1aGap_boxOk 12 ⟨1675, 1677, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_8 :
    ltS1aGap_boxOk 12 ⟨1677, 1679, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_9 :
    ltS1aGap_boxOk 12 ⟨1679, 1681, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_10 :
    ltS1aGap_boxOk 12 ⟨1681, 1685, 128, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_11 :
    ltS1aGap_boxOk 12 ⟨1685, 1689, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_12 :
    ltS1aGap_boxOk 12 ⟨1689, 1693, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_13 :
    ltS1aGap_boxOk 12 ⟨1693, 1697, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_14 :
    ltS1aGap_boxOk 12 ⟨1697, 1701, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_15 :
    ltS1aGap_boxOk 12 ⟨1701, 1705, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_16 :
    ltS1aGap_boxOk 12 ⟨1705, 1709, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_17 :
    ltS1aGap_boxOk 12 ⟨1709, 1713, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_18 :
    ltS1aGap_boxOk 12 ⟨1713, 1717, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_19 :
    ltS1aGap_boxOk 12 ⟨1717, 1721, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_20 :
    ltS1aGap_boxOk 12 ⟨1721, 1725, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_21 :
    ltS1aGap_boxOk 12 ⟨1725, 1729, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_22 :
    ltS1aGap_boxOk 12 ⟨1729, 1733, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_23 :
    ltS1aGap_boxOk 12 ⟨1733, 1741, 128, 14, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_24 :
    ltS1aGap_boxOk 12 ⟨1741, 1749, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_25 :
    ltS1aGap_boxOk 12 ⟨1749, 1757, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_26 :
    ltS1aGap_boxOk 12 ⟨1757, 1765, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_27 :
    ltS1aGap_boxOk 12 ⟨1765, 1773, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_28 :
    ltS1aGap_boxOk 12 ⟨1773, 1781, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_29 :
    ltS1aGap_boxOk 12 ⟨1781, 1789, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_30 :
    ltS1aGap_boxOk 12 ⟨1789, 1797, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_31 :
    ltS1aGap_boxOk 12 ⟨1797, 1805, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_32 :
    ltS1aGap_boxOk 12 ⟨1805, 1813, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_33 :
    ltS1aGap_boxOk 12 ⟨1813, 1821, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_34 :
    ltS1aGap_boxOk 12 ⟨1821, 1829, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_35 :
    ltS1aGap_boxOk 12 ⟨1829, 1837, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_36 :
    ltS1aGap_boxOk 12 ⟨1837, 1845, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_37 :
    ltS1aGap_boxOk 12 ⟨1845, 1853, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_38 :
    ltS1aGap_boxOk 12 ⟨1853, 1861, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_39 :
    ltS1aGap_boxOk 12 ⟨1861, 1869, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_40 :
    ltS1aGap_boxOk 12 ⟨1869, 1877, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_41 :
    ltS1aGap_boxOk 12 ⟨1877, 1885, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_42 :
    ltS1aGap_boxOk 12 ⟨1885, 1893, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_43 :
    ltS1aGap_boxOk 12 ⟨1893, 1901, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_44 :
    ltS1aGap_boxOk 12 ⟨1901, 1909, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_45 :
    ltS1aGap_boxOk 12 ⟨1909, 1917, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_46 :
    ltS1aGap_boxOk 12 ⟨1917, 1925, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_47 :
    ltS1aGap_boxOk 12 ⟨1925, 1933, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_48 :
    ltS1aGap_boxOk 12 ⟨1933, 1941, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_49 :
    ltS1aGap_boxOk 12 ⟨1941, 1957, 128, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_50 :
    ltS1aGap_boxOk 12 ⟨1957, 1973, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_51 :
    ltS1aGap_boxOk 12 ⟨1973, 1989, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_52 :
    ltS1aGap_boxOk 12 ⟨1989, 2005, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_53 :
    ltS1aGap_boxOk 12 ⟨2005, 2021, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_54 :
    ltS1aGap_boxOk 12 ⟨2021, 2037, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_55 :
    ltS1aGap_boxOk 12 ⟨2037, 2053, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_56 :
    ltS1aGap_boxOk 12 ⟨2053, 2069, 128, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_57 :
    ltS1aGap_boxOk 12 ⟨2069, 2085, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_58 :
    ltS1aGap_boxOk 12 ⟨2085, 2101, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_59 :
    ltS1aGap_boxOk 12 ⟨2101, 2117, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_60 :
    ltS1aGap_boxOk 12 ⟨2117, 2133, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_61 :
    ltS1aGap_boxOk 12 ⟨2133, 2149, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_62 :
    ltS1aGap_boxOk 12 ⟨2149, 2165, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_63 :
    ltS1aGap_boxOk 12 ⟨2165, 2181, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_64 :
    ltS1aGap_boxOk 12 ⟨2181, 2197, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_65 :
    ltS1aGap_boxOk 12 ⟨2197, 2229, 128, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_66 :
    ltS1aGap_boxOk 12 ⟨2229, 2261, 128, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_67 :
    ltS1aGap_boxOk 12 ⟨2261, 2293, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_68 :
    ltS1aGap_boxOk 12 ⟨2293, 2325, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_69 :
    ltS1aGap_boxOk 12 ⟨2325, 2357, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_70 :
    ltS1aGap_boxOk 12 ⟨2357, 2389, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_71 :
    ltS1aGap_boxOk 12 ⟨2389, 2421, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_72 :
    ltS1aGap_boxOk 12 ⟨2421, 2453, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_73 :
    ltS1aGap_boxOk 12 ⟨2453, 2485, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_74 :
    ltS1aGap_boxOk 12 ⟨2485, 2517, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_75 :
    ltS1aGap_boxOk 12 ⟨2517, 2549, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_76 :
    ltS1aGap_boxOk 12 ⟨2549, 2613, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_77 :
    ltS1aGap_boxOk 12 ⟨2613, 2677, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_78 :
    ltS1aGap_boxOk 12 ⟨2677, 2741, 128, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_79 :
    ltS1aGap_boxOk 12 ⟨2741, 2805, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_80 :
    ltS1aGap_boxOk 12 ⟨2805, 2869, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_81 :
    ltS1aGap_boxOk 12 ⟨2869, 2933, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_82 :
    ltS1aGap_boxOk 12 ⟨2933, 2997, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_83 :
    ltS1aGap_boxOk 12 ⟨2997, 3061, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_84 :
    ltS1aGap_boxOk 12 ⟨3061, 3125, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_85 :
    ltS1aGap_boxOk 12 ⟨3125, 3189, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_86 :
    ltS1aGap_boxOk 12 ⟨3189, 3317, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_87 :
    ltS1aGap_boxOk 12 ⟨3317, 3445, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_88 :
    ltS1aGap_boxOk 12 ⟨3445, 3573, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_89 :
    ltS1aGap_boxOk 12 ⟨3573, 3701, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_90 :
    ltS1aGap_boxOk 12 ⟨3701, 3829, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_91 :
    ltS1aGap_boxOk 12 ⟨3829, 3957, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_92 :
    ltS1aGap_boxOk 12 ⟨3957, 4085, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_93 :
    ltS1aGap_boxOk 12 ⟨4085, 4213, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_94 :
    ltS1aGap_boxOk 12 ⟨4213, 4341, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_95 :
    ltS1aGap_boxOk 12 ⟨4341, 4597, 128, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_96 :
    ltS1aGap_boxOk 12 ⟨4597, 4853, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_97 :
    ltS1aGap_boxOk 12 ⟨4853, 5120, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      12 40 1
      2117 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      12 40 1
      13 1 (ltS1aGap_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_59 <|
  hr
private theorem ltS1aGap_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      12 40 1
      2117 128 ltS1aGap_sp12_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp12_97 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1aGap_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      12 40 1
      13 1 ltS1aGap_sp12_boxes = true :=
  ltS1aGap_sp12_ok_s0 <|
  ltS1aGap_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
