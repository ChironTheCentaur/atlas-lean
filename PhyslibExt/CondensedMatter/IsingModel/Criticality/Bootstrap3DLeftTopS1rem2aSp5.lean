/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2aCore

/-!
# Single Spin Chunk 5 for `[0.502625, 0.5028125] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..16]` for `ltS1rem2a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2a_sp12_0 :
    ltS1rem2a_boxOk 12 ⟨1664, 1665, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_1 :
    ltS1rem2a_boxOk 12 ⟨1665, 1667, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_2 :
    ltS1rem2a_boxOk 12 ⟨1667, 1671, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_3 :
    ltS1rem2a_boxOk 12 ⟨1671, 1675, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_4 :
    ltS1rem2a_boxOk 12 ⟨1675, 1679, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_5 :
    ltS1rem2a_boxOk 12 ⟨1679, 1683, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_6 :
    ltS1rem2a_boxOk 12 ⟨1683, 1691, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_7 :
    ltS1rem2a_boxOk 12 ⟨1691, 1699, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_8 :
    ltS1rem2a_boxOk 12 ⟨1699, 1707, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_9 :
    ltS1rem2a_boxOk 12 ⟨1707, 1715, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_10 :
    ltS1rem2a_boxOk 12 ⟨1715, 1723, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_11 :
    ltS1rem2a_boxOk 12 ⟨1723, 1731, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_12 :
    ltS1rem2a_boxOk 12 ⟨1731, 1739, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_13 :
    ltS1rem2a_boxOk 12 ⟨1739, 1747, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_14 :
    ltS1rem2a_boxOk 12 ⟨1747, 1755, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_15 :
    ltS1rem2a_boxOk 12 ⟨1755, 1771, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_16 :
    ltS1rem2a_boxOk 12 ⟨1771, 1787, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_17 :
    ltS1rem2a_boxOk 12 ⟨1787, 1803, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_18 :
    ltS1rem2a_boxOk 12 ⟨1803, 1819, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_19 :
    ltS1rem2a_boxOk 12 ⟨1819, 1835, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_20 :
    ltS1rem2a_boxOk 12 ⟨1835, 1851, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_21 :
    ltS1rem2a_boxOk 12 ⟨1851, 1867, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_22 :
    ltS1rem2a_boxOk 12 ⟨1867, 1883, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_23 :
    ltS1rem2a_boxOk 12 ⟨1883, 1899, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_24 :
    ltS1rem2a_boxOk 12 ⟨1899, 1915, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_25 :
    ltS1rem2a_boxOk 12 ⟨1915, 1931, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_26 :
    ltS1rem2a_boxOk 12 ⟨1931, 1947, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_27 :
    ltS1rem2a_boxOk 12 ⟨1947, 1963, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_28 :
    ltS1rem2a_boxOk 12 ⟨1963, 1995, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_29 :
    ltS1rem2a_boxOk 12 ⟨1995, 2027, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_30 :
    ltS1rem2a_boxOk 12 ⟨2027, 2059, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_31 :
    ltS1rem2a_boxOk 12 ⟨2059, 2091, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_32 :
    ltS1rem2a_boxOk 12 ⟨2091, 2123, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_33 :
    ltS1rem2a_boxOk 12 ⟨2123, 2155, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_34 :
    ltS1rem2a_boxOk 12 ⟨2155, 2187, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_35 :
    ltS1rem2a_boxOk 12 ⟨2187, 2219, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_36 :
    ltS1rem2a_boxOk 12 ⟨2219, 2251, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_37 :
    ltS1rem2a_boxOk 12 ⟨2251, 2283, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_38 :
    ltS1rem2a_boxOk 12 ⟨2283, 2315, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_39 :
    ltS1rem2a_boxOk 12 ⟨2315, 2347, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_40 :
    ltS1rem2a_boxOk 12 ⟨2347, 2411, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_41 :
    ltS1rem2a_boxOk 12 ⟨2411, 2475, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_42 :
    ltS1rem2a_boxOk 12 ⟨2475, 2539, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_43 :
    ltS1rem2a_boxOk 12 ⟨2539, 2603, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_44 :
    ltS1rem2a_boxOk 12 ⟨2603, 2667, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_45 :
    ltS1rem2a_boxOk 12 ⟨2667, 2731, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_46 :
    ltS1rem2a_boxOk 12 ⟨2731, 2795, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_47 :
    ltS1rem2a_boxOk 12 ⟨2795, 2859, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_48 :
    ltS1rem2a_boxOk 12 ⟨2859, 2923, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_49 :
    ltS1rem2a_boxOk 12 ⟨2923, 2987, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_50 :
    ltS1rem2a_boxOk 12 ⟨2987, 3115, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_51 :
    ltS1rem2a_boxOk 12 ⟨3115, 3243, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_52 :
    ltS1rem2a_boxOk 12 ⟨3243, 3371, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_53 :
    ltS1rem2a_boxOk 12 ⟨3371, 3499, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_54 :
    ltS1rem2a_boxOk 12 ⟨3499, 3627, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_55 :
    ltS1rem2a_boxOk 12 ⟨3627, 3755, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_56 :
    ltS1rem2a_boxOk 12 ⟨3755, 3883, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_57 :
    ltS1rem2a_boxOk 12 ⟨3883, 4011, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_58 :
    ltS1rem2a_boxOk 12 ⟨4011, 4139, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_59 :
    ltS1rem2a_boxOk 12 ⟨4139, 4267, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_60 :
    ltS1rem2a_boxOk 12 ⟨4267, 4523, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_61 :
    ltS1rem2a_boxOk 12 ⟨4523, 4779, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_62 :
    ltS1rem2a_boxOk 12 ⟨4779, 5035, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_63 :
    ltS1rem2a_boxOk 12 ⟨5035, 5291, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_64 :
    ltS1rem2a_boxOk 12 ⟨5291, 5547, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_65 :
    ltS1rem2a_boxOk 12 ⟨5547, 5803, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_66 :
    ltS1rem2a_boxOk 12 ⟨5803, 6059, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_67 :
    ltS1rem2a_boxOk 12 ⟨6059, 6315, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_68 :
    ltS1rem2a_boxOk 12 ⟨6315, 6571, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_69 :
    ltS1rem2a_boxOk 12 ⟨6571, 7083, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_70 :
    ltS1rem2a_boxOk 12 ⟨14166, 14763, 256, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp12_71 :
    ltS1rem2a_boxOk 12 ⟨14763, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      12 60 1 13 1 ltS1rem2a_sp12_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp12_71 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp14_0 :
    ltS1rem2a_boxOk 14 ⟨240, 241, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_1 :
    ltS1rem2a_boxOk 14 ⟨241, 242, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_2 :
    ltS1rem2a_boxOk 14 ⟨242, 243, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_3 :
    ltS1rem2a_boxOk 14 ⟨243, 244, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_4 :
    ltS1rem2a_boxOk 14 ⟨244, 245, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_5 :
    ltS1rem2a_boxOk 14 ⟨245, 247, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_6 :
    ltS1rem2a_boxOk 14 ⟨247, 249, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_7 :
    ltS1rem2a_boxOk 14 ⟨249, 251, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_8 :
    ltS1rem2a_boxOk 14 ⟨251, 253, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_9 :
    ltS1rem2a_boxOk 14 ⟨253, 255, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_10 :
    ltS1rem2a_boxOk 14 ⟨255, 257, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_11 :
    ltS1rem2a_boxOk 14 ⟨257, 259, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_12 :
    ltS1rem2a_boxOk 14 ⟨259, 261, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_13 :
    ltS1rem2a_boxOk 14 ⟨261, 263, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_14 :
    ltS1rem2a_boxOk 14 ⟨263, 265, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_15 :
    ltS1rem2a_boxOk 14 ⟨265, 269, 16, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_16 :
    ltS1rem2a_boxOk 14 ⟨269, 273, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_17 :
    ltS1rem2a_boxOk 14 ⟨273, 277, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_18 :
    ltS1rem2a_boxOk 14 ⟨277, 281, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_19 :
    ltS1rem2a_boxOk 14 ⟨281, 285, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_20 :
    ltS1rem2a_boxOk 14 ⟨285, 289, 16, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_21 :
    ltS1rem2a_boxOk 14 ⟨289, 293, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_22 :
    ltS1rem2a_boxOk 14 ⟨293, 297, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_23 :
    ltS1rem2a_boxOk 14 ⟨297, 301, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_24 :
    ltS1rem2a_boxOk 14 ⟨301, 305, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_25 :
    ltS1rem2a_boxOk 14 ⟨305, 309, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_26 :
    ltS1rem2a_boxOk 14 ⟨309, 313, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_27 :
    ltS1rem2a_boxOk 14 ⟨313, 321, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_28 :
    ltS1rem2a_boxOk 14 ⟨321, 329, 16, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_29 :
    ltS1rem2a_boxOk 14 ⟨329, 337, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_30 :
    ltS1rem2a_boxOk 14 ⟨337, 345, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_31 :
    ltS1rem2a_boxOk 14 ⟨345, 353, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_32 :
    ltS1rem2a_boxOk 14 ⟨353, 361, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_33 :
    ltS1rem2a_boxOk 14 ⟨361, 369, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_34 :
    ltS1rem2a_boxOk 14 ⟨369, 377, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_35 :
    ltS1rem2a_boxOk 14 ⟨377, 385, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_36 :
    ltS1rem2a_boxOk 14 ⟨385, 393, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_37 :
    ltS1rem2a_boxOk 14 ⟨393, 409, 16, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_38 :
    ltS1rem2a_boxOk 14 ⟨409, 425, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_39 :
    ltS1rem2a_boxOk 14 ⟨425, 441, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_40 :
    ltS1rem2a_boxOk 14 ⟨441, 457, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_41 :
    ltS1rem2a_boxOk 14 ⟨457, 473, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_42 :
    ltS1rem2a_boxOk 14 ⟨473, 489, 16, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_43 :
    ltS1rem2a_boxOk 14 ⟨489, 505, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_44 :
    ltS1rem2a_boxOk 14 ⟨505, 521, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_45 :
    ltS1rem2a_boxOk 14 ⟨521, 537, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_46 :
    ltS1rem2a_boxOk 14 ⟨537, 569, 16, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_47 :
    ltS1rem2a_boxOk 14 ⟨569, 601, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_48 :
    ltS1rem2a_boxOk 14 ⟨601, 633, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_49 :
    ltS1rem2a_boxOk 14 ⟨633, 665, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_50 :
    ltS1rem2a_boxOk 14 ⟨665, 697, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_51 :
    ltS1rem2a_boxOk 14 ⟨697, 729, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_52 :
    ltS1rem2a_boxOk 14 ⟨729, 761, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_53 :
    ltS1rem2a_boxOk 14 ⟨761, 793, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_54 :
    ltS1rem2a_boxOk 14 ⟨793, 825, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_55 :
    ltS1rem2a_boxOk 14 ⟨825, 889, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp14_56 :
    ltS1rem2a_boxOk 14 ⟨889, 960, 16, 3, 3, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      14 60 1 15 1 ltS1rem2a_sp14_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp14_56 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1rem2a_sp16_0 :
    ltS1rem2a_boxOk 16 ⟨272, 273, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_1 :
    ltS1rem2a_boxOk 16 ⟨273, 275, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_2 :
    ltS1rem2a_boxOk 16 ⟨275, 277, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_3 :
    ltS1rem2a_boxOk 16 ⟨277, 279, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_4 :
    ltS1rem2a_boxOk 16 ⟨279, 281, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_5 :
    ltS1rem2a_boxOk 16 ⟨281, 283, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_6 :
    ltS1rem2a_boxOk 16 ⟨283, 285, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_7 :
    ltS1rem2a_boxOk 16 ⟨285, 287, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_8 :
    ltS1rem2a_boxOk 16 ⟨287, 289, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_9 :
    ltS1rem2a_boxOk 16 ⟨289, 293, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_10 :
    ltS1rem2a_boxOk 16 ⟨293, 297, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_11 :
    ltS1rem2a_boxOk 16 ⟨297, 301, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_12 :
    ltS1rem2a_boxOk 16 ⟨301, 305, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_13 :
    ltS1rem2a_boxOk 16 ⟨305, 309, 16, 21, 6, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_14 :
    ltS1rem2a_boxOk 16 ⟨309, 313, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_15 :
    ltS1rem2a_boxOk 16 ⟨313, 317, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_16 :
    ltS1rem2a_boxOk 16 ⟨317, 321, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_17 :
    ltS1rem2a_boxOk 16 ⟨321, 325, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_18 :
    ltS1rem2a_boxOk 16 ⟨325, 329, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_19 :
    ltS1rem2a_boxOk 16 ⟨329, 337, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_20 :
    ltS1rem2a_boxOk 16 ⟨337, 345, 16, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_21 :
    ltS1rem2a_boxOk 16 ⟨345, 353, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_22 :
    ltS1rem2a_boxOk 16 ⟨353, 361, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_23 :
    ltS1rem2a_boxOk 16 ⟨361, 369, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_24 :
    ltS1rem2a_boxOk 16 ⟨369, 377, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_25 :
    ltS1rem2a_boxOk 16 ⟨377, 385, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_26 :
    ltS1rem2a_boxOk 16 ⟨385, 393, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_27 :
    ltS1rem2a_boxOk 16 ⟨393, 401, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_28 :
    ltS1rem2a_boxOk 16 ⟨401, 409, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_29 :
    ltS1rem2a_boxOk 16 ⟨409, 425, 16, 18, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_30 :
    ltS1rem2a_boxOk 16 ⟨425, 441, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_31 :
    ltS1rem2a_boxOk 16 ⟨441, 457, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_32 :
    ltS1rem2a_boxOk 16 ⟨457, 473, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_33 :
    ltS1rem2a_boxOk 16 ⟨473, 489, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_34 :
    ltS1rem2a_boxOk 16 ⟨489, 505, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_35 :
    ltS1rem2a_boxOk 16 ⟨505, 521, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_36 :
    ltS1rem2a_boxOk 16 ⟨521, 537, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_37 :
    ltS1rem2a_boxOk 16 ⟨537, 553, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_38 :
    ltS1rem2a_boxOk 16 ⟨553, 585, 16, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_39 :
    ltS1rem2a_boxOk 16 ⟨585, 617, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_40 :
    ltS1rem2a_boxOk 16 ⟨617, 649, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_41 :
    ltS1rem2a_boxOk 16 ⟨649, 681, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_42 :
    ltS1rem2a_boxOk 16 ⟨681, 713, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_43 :
    ltS1rem2a_boxOk 16 ⟨713, 745, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_44 :
    ltS1rem2a_boxOk 16 ⟨745, 777, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_45 :
    ltS1rem2a_boxOk 16 ⟨777, 809, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_46 :
    ltS1rem2a_boxOk 16 ⟨809, 841, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_47 :
    ltS1rem2a_boxOk 16 ⟨841, 905, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp16_48 :
    ltS1rem2a_boxOk 16 ⟨905, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1rem2a_sp16_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      16 60 1 17 1 ltS1rem2a_sp16_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp16_48 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
