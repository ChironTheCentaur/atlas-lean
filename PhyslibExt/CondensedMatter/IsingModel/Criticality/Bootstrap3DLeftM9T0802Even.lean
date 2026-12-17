/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0802Even14

/-!
# Mixed Even (Final) for `[0.515,0.516]x[1.399,1.3995]` (`P46-C2b-7`)

Even spins `ℓ ∈ [44..58]` for `m9t08_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_02_ev44_0 :
    m9t08_02_evBoxOk 44 ⟨90, 91, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_1 :
    m9t08_02_evBoxOk 44 ⟨91, 92, 2, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_2 :
    m9t08_02_evBoxOk 44 ⟨92, 93, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_3 :
    m9t08_02_evBoxOk 44 ⟨93, 94, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_4 :
    m9t08_02_evBoxOk 44 ⟨94, 95, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_5 :
    m9t08_02_evBoxOk 44 ⟨95, 96, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_6 :
    m9t08_02_evBoxOk 44 ⟨96, 97, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_7 :
    m9t08_02_evBoxOk 44 ⟨97, 98, 2, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_8 :
    m9t08_02_evBoxOk 44 ⟨49, 50, 1, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_9 :
    m9t08_02_evBoxOk 44 ⟨50, 51, 1, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_10 :
    m9t08_02_evBoxOk 44 ⟨51, 52, 1, 5, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_11 :
    m9t08_02_evBoxOk 44 ⟨52, 53, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_12 :
    m9t08_02_evBoxOk 44 ⟨53, 54, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_13 :
    m9t08_02_evBoxOk 44 ⟨54, 55, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_14 :
    m9t08_02_evBoxOk 44 ⟨55, 56, 1, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_15 :
    m9t08_02_evBoxOk 44 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_16 :
    m9t08_02_evBoxOk 44 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_17 :
    m9t08_02_evBoxOk 44 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_18 :
    m9t08_02_evBoxOk 44 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev44_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_m11 m9t08_02_m12 m9t08_02_m22
      m9t08_02_m11Col m9t08_02_m12Col m9t08_02_m22Col
      m9t08_02_hsI m9t08_02_hσI m9t08_02_heI
      44 60 1 45 1 m9t08_02_ev44_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev44_18 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_02_ev46_0 :
    m9t08_02_evBoxOk 46 ⟨94, 95, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_1 :
    m9t08_02_evBoxOk 46 ⟨95, 96, 2, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_2 :
    m9t08_02_evBoxOk 46 ⟨96, 97, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_3 :
    m9t08_02_evBoxOk 46 ⟨97, 98, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_4 :
    m9t08_02_evBoxOk 46 ⟨98, 99, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_5 :
    m9t08_02_evBoxOk 46 ⟨99, 100, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_6 :
    m9t08_02_evBoxOk 46 ⟨100, 101, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_7 :
    m9t08_02_evBoxOk 46 ⟨101, 103, 2, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_8 :
    m9t08_02_evBoxOk 46 ⟨103, 105, 2, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_9 :
    m9t08_02_evBoxOk 46 ⟨105, 107, 2, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_10 :
    m9t08_02_evBoxOk 46 ⟨107, 109, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_11 :
    m9t08_02_evBoxOk 46 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_12 :
    m9t08_02_evBoxOk 46 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_13 :
    m9t08_02_evBoxOk 46 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_14 :
    m9t08_02_evBoxOk 46 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_15 :
    m9t08_02_evBoxOk 46 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev46_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_m11 m9t08_02_m12 m9t08_02_m22
      m9t08_02_m11Col m9t08_02_m12Col m9t08_02_m22Col
      m9t08_02_hsI m9t08_02_hσI m9t08_02_heI
      46 60 1 47 1 m9t08_02_ev46_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev46_15 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_02_ev48_0 :
    m9t08_02_evBoxOk 48 ⟨98, 99, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_1 :
    m9t08_02_evBoxOk 48 ⟨99, 100, 2, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_2 :
    m9t08_02_evBoxOk 48 ⟨100, 101, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_3 :
    m9t08_02_evBoxOk 48 ⟨101, 102, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_4 :
    m9t08_02_evBoxOk 48 ⟨102, 103, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_5 :
    m9t08_02_evBoxOk 48 ⟨103, 104, 2, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_6 :
    m9t08_02_evBoxOk 48 ⟨104, 105, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_7 :
    m9t08_02_evBoxOk 48 ⟨105, 107, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_8 :
    m9t08_02_evBoxOk 48 ⟨107, 109, 2, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_9 :
    m9t08_02_evBoxOk 48 ⟨109, 111, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_10 :
    m9t08_02_evBoxOk 48 ⟨111, 113, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_11 :
    m9t08_02_evBoxOk 48 ⟨113, 115, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_12 :
    m9t08_02_evBoxOk 48 ⟨115, 117, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_13 :
    m9t08_02_evBoxOk 48 ⟨117, 120, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev48_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_m11 m9t08_02_m12 m9t08_02_m22
      m9t08_02_m11Col m9t08_02_m12Col m9t08_02_m22Col
      m9t08_02_hsI m9t08_02_hσI m9t08_02_heI
      48 60 1 49 1 m9t08_02_ev48_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev48_13 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_02_ev50_0 :
    m9t08_02_evBoxOk 50 ⟨51, 52, 1, 5, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev50_1 :
    m9t08_02_evBoxOk 50 ⟨52, 53, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev50_2 :
    m9t08_02_evBoxOk 50 ⟨106, 107, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev50_3 :
    m9t08_02_evBoxOk 50 ⟨107, 108, 2, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev50_4 :
    m9t08_02_evBoxOk 50 ⟨54, 55, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev50_5 :
    m9t08_02_evBoxOk 50 ⟨55, 56, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev50_6 :
    m9t08_02_evBoxOk 50 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev50_7 :
    m9t08_02_evBoxOk 50 ⟨57, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev50_8 :
    m9t08_02_evBoxOk 50 ⟨58, 59, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev50_9 :
    m9t08_02_evBoxOk 50 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev50_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_m11 m9t08_02_m12 m9t08_02_m22
      m9t08_02_m11Col m9t08_02_m12Col m9t08_02_m22Col
      m9t08_02_hsI m9t08_02_hσI m9t08_02_heI
      50 60 1 51 1 m9t08_02_ev50_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev50_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev50_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev50_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev50_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev50_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev50_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev50_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev50_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev50_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev50_9 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_02_ev52_0 :
    m9t08_02_evBoxOk 52 ⟨53, 54, 1, 4, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev52_1 :
    m9t08_02_evBoxOk 52 ⟨54, 55, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev52_2 :
    m9t08_02_evBoxOk 52 ⟨55, 56, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev52_3 :
    m9t08_02_evBoxOk 52 ⟨56, 57, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev52_4 :
    m9t08_02_evBoxOk 52 ⟨57, 58, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev52_5 :
    m9t08_02_evBoxOk 52 ⟨58, 59, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev52_6 :
    m9t08_02_evBoxOk 52 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev52_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_m11 m9t08_02_m12 m9t08_02_m22
      m9t08_02_m11Col m9t08_02_m12Col m9t08_02_m22Col
      m9t08_02_hsI m9t08_02_hσI m9t08_02_heI
      52 60 1 53 1 m9t08_02_ev52_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev52_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev52_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev52_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev52_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev52_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev52_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev52_6 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_02_ev54_0 :
    m9t08_02_evBoxOk 54 ⟨55, 56, 1, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev54_1 :
    m9t08_02_evBoxOk 54 ⟨56, 57, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev54_2 :
    m9t08_02_evBoxOk 54 ⟨57, 58, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev54_3 :
    m9t08_02_evBoxOk 54 ⟨58, 59, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev54_4 :
    m9t08_02_evBoxOk 54 ⟨59, 60, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev54_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_m11 m9t08_02_m12 m9t08_02_m22
      m9t08_02_m11Col m9t08_02_m12Col m9t08_02_m22Col
      m9t08_02_hsI m9t08_02_hσI m9t08_02_heI
      54 60 1 55 1 m9t08_02_ev54_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev54_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev54_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev54_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev54_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev54_4 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_02_ev56_0 :
    m9t08_02_evBoxOk 56 ⟨57, 58, 1, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev56_1 :
    m9t08_02_evBoxOk 56 ⟨58, 59, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev56_2 :
    m9t08_02_evBoxOk 56 ⟨59, 60, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev56_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_m11 m9t08_02_m12 m9t08_02_m22
      m9t08_02_m11Col m9t08_02_m12Col m9t08_02_m22Col
      m9t08_02_hsI m9t08_02_hσI m9t08_02_heI
      56 60 1 57 1 m9t08_02_ev56_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev56_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev56_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev56_2 <|
  checkEvenSpinBoxesFast_nil (by decide)

private theorem m9t08_02_ev58_0 :
    m9t08_02_evBoxOk 58 ⟨59, 60, 1, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m9t08_02_ev58_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_02_m11 m9t08_02_m12 m9t08_02_m22
      m9t08_02_m11Col m9t08_02_m12Col m9t08_02_m22Col
      m9t08_02_hsI m9t08_02_hσI m9t08_02_heI
      58 60 1 59 1 m9t08_02_ev58_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_02_ev58_0 <|
  checkEvenSpinBoxesFast_nil (by decide)

theorem m9t08_02_even_ok :
    checkEvenContinuumFast s35_scale 11 s35_sqrt2I
      m9t08_02_m11 m9t08_02_m12 m9t08_02_m22
      m9t08_02_m11Col m9t08_02_m12Col m9t08_02_m22Col
      1030 1032 2798 2799 2000
      60 1 m9t08_02_evenSpins = true := by
  refine checkEvenContinuumFast_of_spins (by decide) fun idx hidx => ?_
  match idx with
  | 0 => exact m9t08_02_ev0_ok
  | 1 => exact m9t08_02_ev2_ok
  | 2 => exact m9t08_02_ev4_ok
  | 3 => exact m9t08_02_ev6_ok
  | 4 => exact m9t08_02_ev8_ok
  | 5 => exact m9t08_02_ev10_ok
  | 6 => exact m9t08_02_ev12_ok
  | 7 => exact m9t08_02_ev14_ok
  | 8 => exact m9t08_02_ev16_ok
  | 9 => exact m9t08_02_ev18_ok
  | 10 => exact m9t08_02_ev20_ok
  | 11 => exact m9t08_02_ev22_ok
  | 12 => exact m9t08_02_ev24_ok
  | 13 => exact m9t08_02_ev26_ok
  | 14 => exact m9t08_02_ev28_ok
  | 15 => exact m9t08_02_ev30_ok
  | 16 => exact m9t08_02_ev32_ok
  | 17 => exact m9t08_02_ev34_ok
  | 18 => exact m9t08_02_ev36_ok
  | 19 => exact m9t08_02_ev38_ok
  | 20 => exact m9t08_02_ev40_ok
  | 21 => exact m9t08_02_ev42_ok
  | 22 => exact m9t08_02_ev44_ok
  | 23 => exact m9t08_02_ev46_ok
  | 24 => exact m9t08_02_ev48_ok
  | 25 => exact m9t08_02_ev50_ok
  | 26 => exact m9t08_02_ev52_ok
  | 27 => exact m9t08_02_ev54_ok
  | 28 => exact m9t08_02_ev56_ok
  | 29 => exact m9t08_02_ev58_ok
  | _ + 30 => simp [m9t08_02_evenSpins] at hidx


end Bootstrap3D
end Criticality
end Ising
end StatMech
