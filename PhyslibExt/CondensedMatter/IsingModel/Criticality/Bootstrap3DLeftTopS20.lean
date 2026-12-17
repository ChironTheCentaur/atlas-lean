/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp15
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp16
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp17
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp18
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp19
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp20
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp21
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Sp22

/-!
# Single Spin Final for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [50..54]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp50_0 :
    ltS20_boxOk 50 ⟨816, 817, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_1 :
    ltS20_boxOk 50 ⟨817, 818, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_2 :
    ltS20_boxOk 50 ⟨818, 819, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_3 :
    ltS20_boxOk 50 ⟨819, 820, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_4 :
    ltS20_boxOk 50 ⟨820, 821, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_5 :
    ltS20_boxOk 50 ⟨821, 822, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_6 :
    ltS20_boxOk 50 ⟨822, 823, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_7 :
    ltS20_boxOk 50 ⟨823, 824, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_8 :
    ltS20_boxOk 50 ⟨824, 825, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_9 :
    ltS20_boxOk 50 ⟨825, 826, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_10 :
    ltS20_boxOk 50 ⟨826, 827, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_11 :
    ltS20_boxOk 50 ⟨827, 828, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_12 :
    ltS20_boxOk 50 ⟨828, 829, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_13 :
    ltS20_boxOk 50 ⟨829, 831, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_14 :
    ltS20_boxOk 50 ⟨831, 833, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_15 :
    ltS20_boxOk 50 ⟨833, 835, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_16 :
    ltS20_boxOk 50 ⟨835, 837, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_17 :
    ltS20_boxOk 50 ⟨837, 839, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_18 :
    ltS20_boxOk 50 ⟨839, 841, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_19 :
    ltS20_boxOk 50 ⟨841, 843, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_20 :
    ltS20_boxOk 50 ⟨843, 845, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_21 :
    ltS20_boxOk 50 ⟨845, 847, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_22 :
    ltS20_boxOk 50 ⟨847, 849, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_23 :
    ltS20_boxOk 50 ⟨849, 851, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_24 :
    ltS20_boxOk 50 ⟨851, 853, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_25 :
    ltS20_boxOk 50 ⟨853, 855, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_26 :
    ltS20_boxOk 50 ⟨855, 857, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_27 :
    ltS20_boxOk 50 ⟨857, 859, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_28 :
    ltS20_boxOk 50 ⟨859, 861, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_29 :
    ltS20_boxOk 50 ⟨861, 863, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_30 :
    ltS20_boxOk 50 ⟨863, 865, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_31 :
    ltS20_boxOk 50 ⟨865, 867, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_32 :
    ltS20_boxOk 50 ⟨867, 869, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_33 :
    ltS20_boxOk 50 ⟨869, 871, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_34 :
    ltS20_boxOk 50 ⟨871, 873, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_35 :
    ltS20_boxOk 50 ⟨873, 875, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_36 :
    ltS20_boxOk 50 ⟨875, 877, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_37 :
    ltS20_boxOk 50 ⟨877, 879, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_38 :
    ltS20_boxOk 50 ⟨879, 881, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_39 :
    ltS20_boxOk 50 ⟨881, 883, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_40 :
    ltS20_boxOk 50 ⟨883, 885, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_41 :
    ltS20_boxOk 50 ⟨885, 887, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_42 :
    ltS20_boxOk 50 ⟨887, 891, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_43 :
    ltS20_boxOk 50 ⟨1782, 1787, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_44 :
    ltS20_boxOk 50 ⟨1787, 1792, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp50_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      50 56 1 51 1 ltS20_sp50_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp50_44 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS20_sp52_0 :
    ltS20_boxOk 52 ⟨1696, 1699, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_1 :
    ltS20_boxOk 52 ⟨1699, 1702, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_2 :
    ltS20_boxOk 52 ⟨1702, 1705, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_3 :
    ltS20_boxOk 52 ⟨1705, 1708, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_4 :
    ltS20_boxOk 52 ⟨1708, 1711, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_5 :
    ltS20_boxOk 52 ⟨1711, 1714, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_6 :
    ltS20_boxOk 52 ⟨1714, 1717, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_7 :
    ltS20_boxOk 52 ⟨1717, 1720, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_8 :
    ltS20_boxOk 52 ⟨1720, 1723, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_9 :
    ltS20_boxOk 52 ⟨1723, 1726, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_10 :
    ltS20_boxOk 52 ⟨1726, 1729, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_11 :
    ltS20_boxOk 52 ⟨1729, 1732, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_12 :
    ltS20_boxOk 52 ⟨1732, 1735, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_13 :
    ltS20_boxOk 52 ⟨1735, 1738, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_14 :
    ltS20_boxOk 52 ⟨1738, 1741, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_15 :
    ltS20_boxOk 52 ⟨1741, 1744, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_16 :
    ltS20_boxOk 52 ⟨1744, 1747, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_17 :
    ltS20_boxOk 52 ⟨1747, 1750, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_18 :
    ltS20_boxOk 52 ⟨1750, 1753, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_19 :
    ltS20_boxOk 52 ⟨1753, 1756, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_20 :
    ltS20_boxOk 52 ⟨1756, 1759, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_21 :
    ltS20_boxOk 52 ⟨1759, 1762, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_22 :
    ltS20_boxOk 52 ⟨1762, 1765, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_23 :
    ltS20_boxOk 52 ⟨1765, 1768, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_24 :
    ltS20_boxOk 52 ⟨1768, 1771, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_25 :
    ltS20_boxOk 52 ⟨1771, 1774, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_26 :
    ltS20_boxOk 52 ⟨1774, 1777, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_27 :
    ltS20_boxOk 52 ⟨1777, 1780, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_28 :
    ltS20_boxOk 52 ⟨1780, 1783, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_29 :
    ltS20_boxOk 52 ⟨1783, 1786, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_30 :
    ltS20_boxOk 52 ⟨1786, 1789, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_31 :
    ltS20_boxOk 52 ⟨1789, 1792, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp52_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      52 56 1 53 1 ltS20_sp52_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp52_31 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS20_sp54_0 :
    ltS20_boxOk 54 ⟨880, 881, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_1 :
    ltS20_boxOk 54 ⟨881, 882, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_2 :
    ltS20_boxOk 54 ⟨882, 883, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_3 :
    ltS20_boxOk 54 ⟨883, 884, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_4 :
    ltS20_boxOk 54 ⟨884, 885, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_5 :
    ltS20_boxOk 54 ⟨885, 886, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_6 :
    ltS20_boxOk 54 ⟨886, 887, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_7 :
    ltS20_boxOk 54 ⟨887, 888, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_8 :
    ltS20_boxOk 54 ⟨888, 889, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_9 :
    ltS20_boxOk 54 ⟨889, 890, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_10 :
    ltS20_boxOk 54 ⟨890, 891, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_11 :
    ltS20_boxOk 54 ⟨891, 892, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_12 :
    ltS20_boxOk 54 ⟨892, 893, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_13 :
    ltS20_boxOk 54 ⟨893, 894, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_14 :
    ltS20_boxOk 54 ⟨894, 895, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_15 :
    ltS20_boxOk 54 ⟨895, 896, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      54 56 1 55 1 ltS20_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp54_15 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS20_sp_all_ok :
    (List.range ltS20_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
        ltS20_m11 ltS20_m11Col ltS20_hsI
        ℓ 56 1 ((ℓ + 1 : ℕ) : ℤ) 1 (ltS20_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact ltS20_sp2_ok
  | 1 => exact ltS20_sp4_ok
  | 2 => exact ltS20_sp6_ok
  | 3 => exact ltS20_sp8_ok
  | 4 => exact ltS20_sp10_ok
  | 5 => exact ltS20_sp12_ok
  | 6 => exact ltS20_sp14_ok
  | 7 => exact ltS20_sp16_ok
  | 8 => exact ltS20_sp18_ok
  | 9 => exact ltS20_sp20_ok
  | 10 => exact ltS20_sp22_ok
  | 11 => exact ltS20_sp24_ok
  | 12 => exact ltS20_sp26_ok
  | 13 => exact ltS20_sp28_ok
  | 14 => exact ltS20_sp30_ok
  | 15 => exact ltS20_sp32_ok
  | 16 => exact ltS20_sp34_ok
  | 17 => exact ltS20_sp36_ok
  | 18 => exact ltS20_sp38_ok
  | 19 => exact ltS20_sp40_ok
  | 20 => exact ltS20_sp42_ok
  | 21 => exact ltS20_sp44_ok
  | 22 => exact ltS20_sp46_ok
  | 23 => exact ltS20_sp48_ok
  | 24 => exact ltS20_sp50_ok
  | 25 => exact ltS20_sp52_ok
  | 26 => exact ltS20_sp54_ok
  | _ + 27 => simp [ltS20_spinSpins] at hidx

theorem ltS20_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1006 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1007 : ℝ) / 2000)
    (he0 : (119 : ℝ) / 100 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  ltS20_excluded_of_spins ltS20_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
