/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaOdd14

/-!
# Mixed Odd (Final) for `[0.51675,0.516875]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [40..58]` for `m9t08_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04bbaa_od40_0 :
    m9t08_04bbaa_odBoxOk 40
      ⟨82, 83, 2, 19, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_1 :
    m9t08_04bbaa_odBoxOk 40
      ⟨83, 84, 2, 19, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_2 :
    m9t08_04bbaa_odBoxOk 40
      ⟨84, 85, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_3 :
    m9t08_04bbaa_odBoxOk 40
      ⟨85, 86, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_4 :
    m9t08_04bbaa_odBoxOk 40
      ⟨86, 87, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_5 :
    m9t08_04bbaa_odBoxOk 40
      ⟨87, 88, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_6 :
    m9t08_04bbaa_odBoxOk 40
      ⟨44, 45, 1, 16, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_7 :
    m9t08_04bbaa_odBoxOk 40
      ⟨45, 46, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_8 :
    m9t08_04bbaa_odBoxOk 40
      ⟨46, 47, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_9 :
    m9t08_04bbaa_odBoxOk 40
      ⟨47, 48, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_10 :
    m9t08_04bbaa_odBoxOk 40
      ⟨48, 49, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_11 :
    m9t08_04bbaa_odBoxOk 40
      ⟨49, 50, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_12 :
    m9t08_04bbaa_odBoxOk 40
      ⟨50, 51, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_13 :
    m9t08_04bbaa_odBoxOk 40
      ⟨51, 52, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_14 :
    m9t08_04bbaa_odBoxOk 40
      ⟨52, 53, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_15 :
    m9t08_04bbaa_odBoxOk 40
      ⟨53, 55, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_16 :
    m9t08_04bbaa_odBoxOk 40
      ⟨55, 57, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_17 :
    m9t08_04bbaa_odBoxOk 40
      ⟨114, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_18 :
    m9t08_04bbaa_odBoxOk 40
      ⟨117, 120, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 40
      60 1 41 1 m9t08_04bbaa_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od40_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od41_0 :
    m9t08_04bbaa_odBoxOk 41
      ⟨84, 85, 2, 18, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_1 :
    m9t08_04bbaa_odBoxOk 41
      ⟨170, 171, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_2 :
    m9t08_04bbaa_odBoxOk 41
      ⟨171, 173, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_3 :
    m9t08_04bbaa_odBoxOk 41
      ⟨173, 175, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_4 :
    m9t08_04bbaa_odBoxOk 41
      ⟨175, 179, 4, 17, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_5 :
    m9t08_04bbaa_odBoxOk 41
      ⟨179, 183, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_6 :
    m9t08_04bbaa_odBoxOk 41
      ⟨183, 187, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_7 :
    m9t08_04bbaa_odBoxOk 41
      ⟨187, 191, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_8 :
    m9t08_04bbaa_odBoxOk 41
      ⟨191, 195, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_9 :
    m9t08_04bbaa_odBoxOk 41
      ⟨195, 199, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_10 :
    m9t08_04bbaa_odBoxOk 41
      ⟨199, 203, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_11 :
    m9t08_04bbaa_odBoxOk 41
      ⟨203, 207, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_12 :
    m9t08_04bbaa_odBoxOk 41
      ⟨207, 215, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_13 :
    m9t08_04bbaa_odBoxOk 41
      ⟨215, 223, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_14 :
    m9t08_04bbaa_odBoxOk 41
      ⟨223, 231, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_15 :
    m9t08_04bbaa_odBoxOk 41
      ⟨231, 240, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 41
      60 1 42 1 m9t08_04bbaa_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od41_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od42_0 :
    m9t08_04bbaa_odBoxOk 42
      ⟨86, 87, 2, 17, 9, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_1 :
    m9t08_04bbaa_odBoxOk 42
      ⟨87, 88, 2, 17, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_2 :
    m9t08_04bbaa_odBoxOk 42
      ⟨88, 89, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_3 :
    m9t08_04bbaa_odBoxOk 42
      ⟨89, 90, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_4 :
    m9t08_04bbaa_odBoxOk 42
      ⟨90, 91, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_5 :
    m9t08_04bbaa_odBoxOk 42
      ⟨91, 93, 2, 15, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_6 :
    m9t08_04bbaa_odBoxOk 42
      ⟨93, 95, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_7 :
    m9t08_04bbaa_odBoxOk 42
      ⟨95, 97, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_8 :
    m9t08_04bbaa_odBoxOk 42
      ⟨97, 99, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_9 :
    m9t08_04bbaa_odBoxOk 42
      ⟨99, 101, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_10 :
    m9t08_04bbaa_odBoxOk 42
      ⟨101, 103, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_11 :
    m9t08_04bbaa_odBoxOk 42
      ⟨103, 105, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_12 :
    m9t08_04bbaa_odBoxOk 42
      ⟨105, 107, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_13 :
    m9t08_04bbaa_odBoxOk 42
      ⟨107, 109, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_14 :
    m9t08_04bbaa_odBoxOk 42
      ⟨109, 113, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_15 :
    m9t08_04bbaa_odBoxOk 42
      ⟨226, 233, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_16 :
    m9t08_04bbaa_odBoxOk 42
      ⟨233, 240, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 42
      60 1 43 1 m9t08_04bbaa_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od42_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od43_0 :
    m9t08_04bbaa_odBoxOk 43
      ⟨88, 89, 2, 16, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_1 :
    m9t08_04bbaa_odBoxOk 43
      ⟨178, 179, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_2 :
    m9t08_04bbaa_odBoxOk 43
      ⟨179, 181, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_3 :
    m9t08_04bbaa_odBoxOk 43
      ⟨181, 183, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_4 :
    m9t08_04bbaa_odBoxOk 43
      ⟨183, 187, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_5 :
    m9t08_04bbaa_odBoxOk 43
      ⟨187, 191, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_6 :
    m9t08_04bbaa_odBoxOk 43
      ⟨191, 195, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_7 :
    m9t08_04bbaa_odBoxOk 43
      ⟨195, 199, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_8 :
    m9t08_04bbaa_odBoxOk 43
      ⟨199, 203, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_9 :
    m9t08_04bbaa_odBoxOk 43
      ⟨203, 207, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_10 :
    m9t08_04bbaa_odBoxOk 43
      ⟨207, 211, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_11 :
    m9t08_04bbaa_odBoxOk 43
      ⟨211, 219, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_12 :
    m9t08_04bbaa_odBoxOk 43
      ⟨219, 227, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_13 :
    m9t08_04bbaa_odBoxOk 43
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_14 :
    m9t08_04bbaa_odBoxOk 43
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 43
      60 1 44 1 m9t08_04bbaa_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od43_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od44_0 :
    m9t08_04bbaa_odBoxOk 44
      ⟨90, 91, 2, 15, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_1 :
    m9t08_04bbaa_odBoxOk 44
      ⟨91, 92, 2, 15, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_2 :
    m9t08_04bbaa_odBoxOk 44
      ⟨92, 93, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_3 :
    m9t08_04bbaa_odBoxOk 44
      ⟨93, 94, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_4 :
    m9t08_04bbaa_odBoxOk 44
      ⟨47, 48, 1, 13, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_5 :
    m9t08_04bbaa_odBoxOk 44
      ⟨48, 49, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_6 :
    m9t08_04bbaa_odBoxOk 44
      ⟨49, 50, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_7 :
    m9t08_04bbaa_odBoxOk 44
      ⟨50, 51, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_8 :
    m9t08_04bbaa_odBoxOk 44
      ⟨51, 52, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_9 :
    m9t08_04bbaa_odBoxOk 44
      ⟨52, 53, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_10 :
    m9t08_04bbaa_odBoxOk 44
      ⟨53, 54, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_11 :
    m9t08_04bbaa_odBoxOk 44
      ⟨54, 55, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_12 :
    m9t08_04bbaa_odBoxOk 44
      ⟨55, 56, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_13 :
    m9t08_04bbaa_odBoxOk 44
      ⟨56, 58, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_14 :
    m9t08_04bbaa_odBoxOk 44
      ⟨58, 60, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 44
      60 1 45 1 m9t08_04bbaa_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od44_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od45_0 :
    m9t08_04bbaa_odBoxOk 45
      ⟨92, 93, 2, 14, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_1 :
    m9t08_04bbaa_odBoxOk 45
      ⟨186, 187, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_2 :
    m9t08_04bbaa_odBoxOk 45
      ⟨187, 189, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_3 :
    m9t08_04bbaa_odBoxOk 45
      ⟨189, 191, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_4 :
    m9t08_04bbaa_odBoxOk 45
      ⟨191, 195, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_5 :
    m9t08_04bbaa_odBoxOk 45
      ⟨195, 199, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_6 :
    m9t08_04bbaa_odBoxOk 45
      ⟨199, 203, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_7 :
    m9t08_04bbaa_odBoxOk 45
      ⟨203, 207, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_8 :
    m9t08_04bbaa_odBoxOk 45
      ⟨207, 211, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_9 :
    m9t08_04bbaa_odBoxOk 45
      ⟨211, 215, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_10 :
    m9t08_04bbaa_odBoxOk 45
      ⟨215, 219, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_11 :
    m9t08_04bbaa_odBoxOk 45
      ⟨219, 227, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_12 :
    m9t08_04bbaa_odBoxOk 45
      ⟨454, 467, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_13 :
    m9t08_04bbaa_odBoxOk 45
      ⟨467, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 45
      60 1 46 1 m9t08_04bbaa_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od45_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od46_0 :
    m9t08_04bbaa_odBoxOk 46
      ⟨94, 95, 2, 13, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_1 :
    m9t08_04bbaa_odBoxOk 46
      ⟨95, 96, 2, 13, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_2 :
    m9t08_04bbaa_odBoxOk 46
      ⟨96, 97, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_3 :
    m9t08_04bbaa_odBoxOk 46
      ⟨97, 98, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_4 :
    m9t08_04bbaa_odBoxOk 46
      ⟨49, 50, 1, 11, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_5 :
    m9t08_04bbaa_odBoxOk 46
      ⟨50, 51, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_6 :
    m9t08_04bbaa_odBoxOk 46
      ⟨51, 52, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_7 :
    m9t08_04bbaa_odBoxOk 46
      ⟨52, 53, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_8 :
    m9t08_04bbaa_odBoxOk 46
      ⟨53, 54, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_9 :
    m9t08_04bbaa_odBoxOk 46
      ⟨54, 55, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_10 :
    m9t08_04bbaa_odBoxOk 46
      ⟨55, 56, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_11 :
    m9t08_04bbaa_odBoxOk 46
      ⟨56, 57, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_12 :
    m9t08_04bbaa_odBoxOk 46
      ⟨57, 58, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_13 :
    m9t08_04bbaa_odBoxOk 46
      ⟨58, 60, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 46
      60 1 47 1 m9t08_04bbaa_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od46_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od47_0 :
    m9t08_04bbaa_odBoxOk 47
      ⟨96, 97, 2, 12, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_1 :
    m9t08_04bbaa_odBoxOk 47
      ⟨194, 195, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_2 :
    m9t08_04bbaa_odBoxOk 47
      ⟨195, 197, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_3 :
    m9t08_04bbaa_odBoxOk 47
      ⟨197, 199, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_4 :
    m9t08_04bbaa_odBoxOk 47
      ⟨199, 203, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_5 :
    m9t08_04bbaa_odBoxOk 47
      ⟨203, 207, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_6 :
    m9t08_04bbaa_odBoxOk 47
      ⟨207, 211, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_7 :
    m9t08_04bbaa_odBoxOk 47
      ⟨211, 215, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_8 :
    m9t08_04bbaa_odBoxOk 47
      ⟨215, 219, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_9 :
    m9t08_04bbaa_odBoxOk 47
      ⟨219, 223, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_10 :
    m9t08_04bbaa_odBoxOk 47
      ⟨223, 231, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_11 :
    m9t08_04bbaa_odBoxOk 47
      ⟨462, 471, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_12 :
    m9t08_04bbaa_odBoxOk 47
      ⟨471, 480, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od47_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 47
      60 1 48 1 m9t08_04bbaa_od47_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od47_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od48_0 :
    m9t08_04bbaa_odBoxOk 48
      ⟨98, 99, 2, 11, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_1 :
    m9t08_04bbaa_odBoxOk 48
      ⟨99, 100, 2, 11, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_2 :
    m9t08_04bbaa_odBoxOk 48
      ⟨100, 101, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_3 :
    m9t08_04bbaa_odBoxOk 48
      ⟨101, 102, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_4 :
    m9t08_04bbaa_odBoxOk 48
      ⟨51, 52, 1, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_5 :
    m9t08_04bbaa_odBoxOk 48
      ⟨52, 53, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_6 :
    m9t08_04bbaa_odBoxOk 48
      ⟨53, 54, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_7 :
    m9t08_04bbaa_odBoxOk 48
      ⟨54, 55, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_8 :
    m9t08_04bbaa_odBoxOk 48
      ⟨55, 56, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_9 :
    m9t08_04bbaa_odBoxOk 48
      ⟨56, 57, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_10 :
    m9t08_04bbaa_odBoxOk 48
      ⟨57, 58, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_11 :
    m9t08_04bbaa_odBoxOk 48
      ⟨58, 59, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_12 :
    m9t08_04bbaa_odBoxOk 48
      ⟨59, 60, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od48_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 48
      60 1 49 1 m9t08_04bbaa_od48_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od48_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od49_0 :
    m9t08_04bbaa_odBoxOk 49
      ⟨100, 101, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od49_1 :
    m9t08_04bbaa_odBoxOk 49
      ⟨202, 203, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od49_2 :
    m9t08_04bbaa_odBoxOk 49
      ⟨203, 205, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od49_3 :
    m9t08_04bbaa_odBoxOk 49
      ⟨205, 209, 4, 9, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od49_4 :
    m9t08_04bbaa_odBoxOk 49
      ⟨209, 213, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od49_5 :
    m9t08_04bbaa_odBoxOk 49
      ⟨213, 217, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od49_6 :
    m9t08_04bbaa_odBoxOk 49
      ⟨217, 221, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od49_7 :
    m9t08_04bbaa_odBoxOk 49
      ⟨221, 225, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od49_8 :
    m9t08_04bbaa_odBoxOk 49
      ⟨225, 229, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od49_9 :
    m9t08_04bbaa_odBoxOk 49
      ⟨229, 237, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od49_10 :
    m9t08_04bbaa_odBoxOk 49
      ⟨237, 240, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od49_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 49
      60 1 50 1 m9t08_04bbaa_od49_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od49_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od49_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od49_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od49_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od49_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od49_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od49_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od49_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od49_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od49_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od49_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od50_0 :
    m9t08_04bbaa_odBoxOk 50
      ⟨102, 103, 2, 9, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od50_1 :
    m9t08_04bbaa_odBoxOk 50
      ⟨103, 104, 2, 9, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od50_2 :
    m9t08_04bbaa_odBoxOk 50
      ⟨104, 105, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od50_3 :
    m9t08_04bbaa_odBoxOk 50
      ⟨105, 107, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od50_4 :
    m9t08_04bbaa_odBoxOk 50
      ⟨107, 109, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od50_5 :
    m9t08_04bbaa_odBoxOk 50
      ⟨109, 111, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od50_6 :
    m9t08_04bbaa_odBoxOk 50
      ⟨111, 113, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od50_7 :
    m9t08_04bbaa_odBoxOk 50
      ⟨113, 115, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od50_8 :
    m9t08_04bbaa_odBoxOk 50
      ⟨115, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od50_9 :
    m9t08_04bbaa_odBoxOk 50
      ⟨117, 120, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od50_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 50
      60 1 51 1 m9t08_04bbaa_od50_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od50_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od50_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od50_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od50_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od50_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od50_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od50_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od50_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od50_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od50_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od51_0 :
    m9t08_04bbaa_odBoxOk 51
      ⟨104, 105, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od51_1 :
    m9t08_04bbaa_odBoxOk 51
      ⟨210, 211, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od51_2 :
    m9t08_04bbaa_odBoxOk 51
      ⟨211, 213, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od51_3 :
    m9t08_04bbaa_odBoxOk 51
      ⟨213, 217, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od51_4 :
    m9t08_04bbaa_odBoxOk 51
      ⟨217, 221, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od51_5 :
    m9t08_04bbaa_odBoxOk 51
      ⟨221, 225, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od51_6 :
    m9t08_04bbaa_odBoxOk 51
      ⟨225, 229, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od51_7 :
    m9t08_04bbaa_odBoxOk 51
      ⟨229, 233, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od51_8 :
    m9t08_04bbaa_odBoxOk 51
      ⟨233, 240, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od51_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 51
      60 1 52 1 m9t08_04bbaa_od51_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od51_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od51_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od51_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od51_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od51_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od51_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od51_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od51_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od51_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od52_0 :
    m9t08_04bbaa_odBoxOk 52
      ⟨106, 107, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od52_1 :
    m9t08_04bbaa_odBoxOk 52
      ⟨107, 108, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od52_2 :
    m9t08_04bbaa_odBoxOk 52
      ⟨108, 109, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od52_3 :
    m9t08_04bbaa_odBoxOk 52
      ⟨109, 111, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od52_4 :
    m9t08_04bbaa_odBoxOk 52
      ⟨111, 113, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od52_5 :
    m9t08_04bbaa_odBoxOk 52
      ⟨113, 115, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od52_6 :
    m9t08_04bbaa_odBoxOk 52
      ⟨115, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od52_7 :
    m9t08_04bbaa_odBoxOk 52
      ⟨117, 120, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od52_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 52
      60 1 53 1 m9t08_04bbaa_od52_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od52_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od52_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od52_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od52_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od52_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od52_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od52_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od52_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od53_0 :
    m9t08_04bbaa_odBoxOk 53
      ⟨108, 109, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od53_1 :
    m9t08_04bbaa_odBoxOk 53
      ⟨218, 219, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od53_2 :
    m9t08_04bbaa_odBoxOk 53
      ⟨219, 221, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od53_3 :
    m9t08_04bbaa_odBoxOk 53
      ⟨221, 225, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od53_4 :
    m9t08_04bbaa_odBoxOk 53
      ⟨225, 229, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od53_5 :
    m9t08_04bbaa_odBoxOk 53
      ⟨229, 233, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od53_6 :
    m9t08_04bbaa_odBoxOk 53
      ⟨233, 240, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od53_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 53
      60 1 54 1 m9t08_04bbaa_od53_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od53_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od53_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od53_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od53_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od53_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od53_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od53_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od54_0 :
    m9t08_04bbaa_odBoxOk 54
      ⟨110, 111, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od54_1 :
    m9t08_04bbaa_odBoxOk 54
      ⟨111, 112, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od54_2 :
    m9t08_04bbaa_odBoxOk 54
      ⟨112, 113, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od54_3 :
    m9t08_04bbaa_odBoxOk 54
      ⟨113, 115, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od54_4 :
    m9t08_04bbaa_odBoxOk 54
      ⟨115, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od54_5 :
    m9t08_04bbaa_odBoxOk 54
      ⟨234, 237, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od54_6 :
    m9t08_04bbaa_odBoxOk 54
      ⟨237, 240, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od54_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 54
      60 1 55 1 m9t08_04bbaa_od54_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od54_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od54_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od54_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od54_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od54_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od54_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od54_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od55_0 :
    m9t08_04bbaa_odBoxOk 55
      ⟨112, 113, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od55_1 :
    m9t08_04bbaa_odBoxOk 55
      ⟨113, 114, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od55_2 :
    m9t08_04bbaa_odBoxOk 55
      ⟨114, 115, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od55_3 :
    m9t08_04bbaa_odBoxOk 55
      ⟨115, 117, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od55_4 :
    m9t08_04bbaa_odBoxOk 55
      ⟨117, 120, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od55_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 55
      60 1 56 1 m9t08_04bbaa_od55_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od55_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od55_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od55_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od55_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od55_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od56_0 :
    m9t08_04bbaa_odBoxOk 56
      ⟨114, 115, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od56_1 :
    m9t08_04bbaa_odBoxOk 56
      ⟨115, 116, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od56_2 :
    m9t08_04bbaa_odBoxOk 56
      ⟨116, 117, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od56_3 :
    m9t08_04bbaa_odBoxOk 56
      ⟨117, 119, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od56_4 :
    m9t08_04bbaa_odBoxOk 56
      ⟨119, 120, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od56_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 56
      60 1 57 1 m9t08_04bbaa_od56_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od56_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od56_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od56_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od56_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od56_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od57_0 :
    m9t08_04bbaa_odBoxOk 57
      ⟨116, 117, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od57_1 :
    m9t08_04bbaa_odBoxOk 57
      ⟨117, 118, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od57_2 :
    m9t08_04bbaa_odBoxOk 57
      ⟨59, 60, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od57_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 57
      60 1 58 1 m9t08_04bbaa_od57_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od57_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od57_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od57_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_od58_0 :
    m9t08_04bbaa_odBoxOk 58
      ⟨118, 119, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od58_1 :
    m9t08_04bbaa_odBoxOk 58
      ⟨119, 120, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od58_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 58
      60 1 59 1 m9t08_04bbaa_od58_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od58_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od58_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t08_04bbaa_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000
      60 1 m9t08_04bbaa_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m9t08_04bbaa_od0_ok
  | 1 => exact m9t08_04bbaa_od1_ok
  | 2 => exact m9t08_04bbaa_od2_ok
  | 3 => exact m9t08_04bbaa_od3_ok
  | 4 => exact m9t08_04bbaa_od4_ok
  | 5 => exact m9t08_04bbaa_od5_ok
  | 6 => exact m9t08_04bbaa_od6_ok
  | 7 => exact m9t08_04bbaa_od7_ok
  | 8 => exact m9t08_04bbaa_od8_ok
  | 9 => exact m9t08_04bbaa_od9_ok
  | 10 => exact m9t08_04bbaa_od10_ok
  | 11 => exact m9t08_04bbaa_od11_ok
  | 12 => exact m9t08_04bbaa_od12_ok
  | 13 => exact m9t08_04bbaa_od13_ok
  | 14 => exact m9t08_04bbaa_od14_ok
  | 15 => exact m9t08_04bbaa_od15_ok
  | 16 => exact m9t08_04bbaa_od16_ok
  | 17 => exact m9t08_04bbaa_od17_ok
  | 18 => exact m9t08_04bbaa_od18_ok
  | 19 => exact m9t08_04bbaa_od19_ok
  | 20 => exact m9t08_04bbaa_od20_ok
  | 21 => exact m9t08_04bbaa_od21_ok
  | 22 => exact m9t08_04bbaa_od22_ok
  | 23 => exact m9t08_04bbaa_od23_ok
  | 24 => exact m9t08_04bbaa_od24_ok
  | 25 => exact m9t08_04bbaa_od25_ok
  | 26 => exact m9t08_04bbaa_od26_ok
  | 27 => exact m9t08_04bbaa_od27_ok
  | 28 => exact m9t08_04bbaa_od28_ok
  | 29 => exact m9t08_04bbaa_od29_ok
  | 30 => exact m9t08_04bbaa_od30_ok
  | 31 => exact m9t08_04bbaa_od31_ok
  | 32 => exact m9t08_04bbaa_od32_ok
  | 33 => exact m9t08_04bbaa_od33_ok
  | 34 => exact m9t08_04bbaa_od34_ok
  | 35 => exact m9t08_04bbaa_od35_ok
  | 36 => exact m9t08_04bbaa_od36_ok
  | 37 => exact m9t08_04bbaa_od37_ok
  | 38 => exact m9t08_04bbaa_od38_ok
  | 39 => exact m9t08_04bbaa_od39_ok
  | 40 => exact m9t08_04bbaa_od40_ok
  | 41 => exact m9t08_04bbaa_od41_ok
  | 42 => exact m9t08_04bbaa_od42_ok
  | 43 => exact m9t08_04bbaa_od43_ok
  | 44 => exact m9t08_04bbaa_od44_ok
  | 45 => exact m9t08_04bbaa_od45_ok
  | 46 => exact m9t08_04bbaa_od46_ok
  | 47 => exact m9t08_04bbaa_od47_ok
  | 48 => exact m9t08_04bbaa_od48_ok
  | 49 => exact m9t08_04bbaa_od49_ok
  | 50 => exact m9t08_04bbaa_od50_ok
  | 51 => exact m9t08_04bbaa_od51_ok
  | 52 => exact m9t08_04bbaa_od52_ok
  | 53 => exact m9t08_04bbaa_od53_ok
  | 54 => exact m9t08_04bbaa_od54_ok
  | 55 => exact m9t08_04bbaa_od55_ok
  | 56 => exact m9t08_04bbaa_od56_ok
  | 57 => exact m9t08_04bbaa_od57_ok
  | 58 => exact m9t08_04bbaa_od58_ok
  | _ + 59 => simp [m9t08_04bbaa_oddSpins] at hℓ

theorem m9t08_04bbaa_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4134 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4135 : ℝ) / 8000)
    (he0 : (11184 : ℝ) / 8000 ≤ de) (he1 : de ≤ (11186 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9t08_04bbaa_excluded_of_parts
    m9t08_04bbaa_coneE_ok m9t08_04bbaa_coneP_ok m9t08_04bbaa_coneN_ok
    m9t08_04bbaa_even_ok
    m9t08_04bbaa_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
