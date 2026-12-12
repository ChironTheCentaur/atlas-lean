/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp14
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp15
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp16
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp17
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp18
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp19
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp20
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp21
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp22
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp23
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS25Sp24

/-!
# Single Spin Final for `[0.5051, 0.505325] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [54..58]` for `ltS25` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS25_sp54_0 :
    ltS25_boxOk 54 ⟨880, 881, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_1 :
    ltS25_boxOk 54 ⟨881, 882, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_2 :
    ltS25_boxOk 54 ⟨882, 883, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_3 :
    ltS25_boxOk 54 ⟨883, 884, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_4 :
    ltS25_boxOk 54 ⟨884, 885, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_5 :
    ltS25_boxOk 54 ⟨885, 886, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_6 :
    ltS25_boxOk 54 ⟨886, 887, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_7 :
    ltS25_boxOk 54 ⟨887, 888, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_8 :
    ltS25_boxOk 54 ⟨888, 889, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_9 :
    ltS25_boxOk 54 ⟨889, 890, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_10 :
    ltS25_boxOk 54 ⟨890, 891, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_11 :
    ltS25_boxOk 54 ⟨891, 893, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_12 :
    ltS25_boxOk 54 ⟨893, 895, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_13 :
    ltS25_boxOk 54 ⟨895, 897, 16, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_14 :
    ltS25_boxOk 54 ⟨897, 899, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_15 :
    ltS25_boxOk 54 ⟨899, 901, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_16 :
    ltS25_boxOk 54 ⟨901, 903, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_17 :
    ltS25_boxOk 54 ⟨903, 905, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_18 :
    ltS25_boxOk 54 ⟨905, 907, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_19 :
    ltS25_boxOk 54 ⟨907, 909, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_20 :
    ltS25_boxOk 54 ⟨909, 911, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_21 :
    ltS25_boxOk 54 ⟨911, 913, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_22 :
    ltS25_boxOk 54 ⟨913, 915, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_23 :
    ltS25_boxOk 54 ⟨915, 917, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_24 :
    ltS25_boxOk 54 ⟨917, 919, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_25 :
    ltS25_boxOk 54 ⟨919, 921, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_26 :
    ltS25_boxOk 54 ⟨921, 923, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_27 :
    ltS25_boxOk 54 ⟨923, 925, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_28 :
    ltS25_boxOk 54 ⟨925, 927, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_29 :
    ltS25_boxOk 54 ⟨927, 929, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_30 :
    ltS25_boxOk 54 ⟨929, 931, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_31 :
    ltS25_boxOk 54 ⟨931, 933, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_32 :
    ltS25_boxOk 54 ⟨933, 935, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_33 :
    ltS25_boxOk 54 ⟨935, 937, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_34 :
    ltS25_boxOk 54 ⟨937, 939, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_35 :
    ltS25_boxOk 54 ⟨939, 941, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_36 :
    ltS25_boxOk 54 ⟨941, 943, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_37 :
    ltS25_boxOk 54 ⟨943, 945, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_38 :
    ltS25_boxOk 54 ⟨945, 947, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_39 :
    ltS25_boxOk 54 ⟨947, 949, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_40 :
    ltS25_boxOk 54 ⟨949, 953, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_41 :
    ltS25_boxOk 54 ⟨1906, 1913, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_42 :
    ltS25_boxOk 54 ⟨1913, 1920, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp54_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      54 60 1 55 1 ltS25_sp54_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp54_42 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS25_sp56_0 :
    ltS25_boxOk 56 ⟨1824, 1827, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_1 :
    ltS25_boxOk 56 ⟨1827, 1830, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_2 :
    ltS25_boxOk 56 ⟨1830, 1833, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_3 :
    ltS25_boxOk 56 ⟨1833, 1836, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_4 :
    ltS25_boxOk 56 ⟨1836, 1839, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_5 :
    ltS25_boxOk 56 ⟨1839, 1842, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_6 :
    ltS25_boxOk 56 ⟨1842, 1845, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_7 :
    ltS25_boxOk 56 ⟨1845, 1848, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_8 :
    ltS25_boxOk 56 ⟨1848, 1851, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_9 :
    ltS25_boxOk 56 ⟨1851, 1854, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_10 :
    ltS25_boxOk 56 ⟨1854, 1857, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_11 :
    ltS25_boxOk 56 ⟨1857, 1860, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_12 :
    ltS25_boxOk 56 ⟨1860, 1863, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_13 :
    ltS25_boxOk 56 ⟨1863, 1866, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_14 :
    ltS25_boxOk 56 ⟨1866, 1869, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_15 :
    ltS25_boxOk 56 ⟨1869, 1872, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_16 :
    ltS25_boxOk 56 ⟨1872, 1875, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_17 :
    ltS25_boxOk 56 ⟨1875, 1878, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_18 :
    ltS25_boxOk 56 ⟨1878, 1881, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_19 :
    ltS25_boxOk 56 ⟨1881, 1884, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_20 :
    ltS25_boxOk 56 ⟨1884, 1887, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_21 :
    ltS25_boxOk 56 ⟨1887, 1890, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_22 :
    ltS25_boxOk 56 ⟨1890, 1893, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_23 :
    ltS25_boxOk 56 ⟨1893, 1896, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_24 :
    ltS25_boxOk 56 ⟨1896, 1899, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_25 :
    ltS25_boxOk 56 ⟨1899, 1902, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_26 :
    ltS25_boxOk 56 ⟨1902, 1905, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_27 :
    ltS25_boxOk 56 ⟨1905, 1908, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_28 :
    ltS25_boxOk 56 ⟨1908, 1911, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_29 :
    ltS25_boxOk 56 ⟨1911, 1914, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_30 :
    ltS25_boxOk 56 ⟨1914, 1917, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_31 :
    ltS25_boxOk 56 ⟨1917, 1920, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp56_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      56 60 1 57 1 ltS25_sp56_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp56_31 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS25_sp58_0 :
    ltS25_boxOk 58 ⟨944, 945, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_1 :
    ltS25_boxOk 58 ⟨945, 946, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_2 :
    ltS25_boxOk 58 ⟨946, 947, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_3 :
    ltS25_boxOk 58 ⟨947, 948, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_4 :
    ltS25_boxOk 58 ⟨948, 949, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_5 :
    ltS25_boxOk 58 ⟨949, 950, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_6 :
    ltS25_boxOk 58 ⟨950, 951, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_7 :
    ltS25_boxOk 58 ⟨951, 952, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_8 :
    ltS25_boxOk 58 ⟨952, 953, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_9 :
    ltS25_boxOk 58 ⟨953, 954, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_10 :
    ltS25_boxOk 58 ⟨954, 955, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_11 :
    ltS25_boxOk 58 ⟨955, 956, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_12 :
    ltS25_boxOk 58 ⟨956, 957, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_13 :
    ltS25_boxOk 58 ⟨957, 958, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_14 :
    ltS25_boxOk 58 ⟨958, 959, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_15 :
    ltS25_boxOk 58 ⟨959, 960, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS25_sp58_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS25_m11 ltS25_m11Col ltS25_hsI
      58 60 1 59 1 ltS25_sp58_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS25_sp58_15 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS25_sp_all_ok :
    (List.range ltS25_spinSpins.length).all (fun idx =>
      let ℓ := 2 * (idx + 1)
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
        ltS25_m11 ltS25_m11Col ltS25_hsI
        ℓ 60 1 ((ℓ + 1 : ℕ) : ℤ) 1 (ltS25_spinSpins.getD idx [])) = true := by
  simp only [List.all_eq_true, List.mem_range]
  intro idx hidx
  match idx with
  | 0 => exact ltS25_sp2_ok
  | 1 => exact ltS25_sp4_ok
  | 2 => exact ltS25_sp6_ok
  | 3 => exact ltS25_sp8_ok
  | 4 => exact ltS25_sp10_ok
  | 5 => exact ltS25_sp12_ok
  | 6 => exact ltS25_sp14_ok
  | 7 => exact ltS25_sp16_ok
  | 8 => exact ltS25_sp18_ok
  | 9 => exact ltS25_sp20_ok
  | 10 => exact ltS25_sp22_ok
  | 11 => exact ltS25_sp24_ok
  | 12 => exact ltS25_sp26_ok
  | 13 => exact ltS25_sp28_ok
  | 14 => exact ltS25_sp30_ok
  | 15 => exact ltS25_sp32_ok
  | 16 => exact ltS25_sp34_ok
  | 17 => exact ltS25_sp36_ok
  | 18 => exact ltS25_sp38_ok
  | 19 => exact ltS25_sp40_ok
  | 20 => exact ltS25_sp42_ok
  | 21 => exact ltS25_sp44_ok
  | 22 => exact ltS25_sp46_ok
  | 23 => exact ltS25_sp48_ok
  | 24 => exact ltS25_sp50_ok
  | 25 => exact ltS25_sp52_ok
  | 26 => exact ltS25_sp54_ok
  | 27 => exact ltS25_sp56_ok
  | 28 => exact ltS25_sp58_ok
  | _ + 29 => simp [ltS25_spinSpins] at hidx

theorem ltS25_excluded.{u, v} {ds de : ℝ}
    (hs0 : (20204 : ℝ) / 40000 ≤ ds) (hs1 : ds ≤ (20213 : ℝ) / 40000)
    (he0 : (119 : ℝ) / 100 ≤ de) :
    ¬ isingMixedODE.{u, v} 15 (by decide) ds de :=
  ltS25_excluded_of_spins ltS25_sp_all_ok hs0 hs1 he0

end Bootstrap3D
end Criticality
end Ising
end StatMech
