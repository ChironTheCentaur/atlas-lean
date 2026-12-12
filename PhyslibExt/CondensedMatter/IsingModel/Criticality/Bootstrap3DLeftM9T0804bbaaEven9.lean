/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCore

/-!
# Mixed Even Chunk 9 for `[0.51675,0.516875]x[1.398,1.39825]` (`P46-C2b-7`)

Even spins `ℓ ∈ [18..18]` for `m9t08_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04bbaa_ev18_0 :
    m9t08_04bbaa_evBoxOk 18 ⟨152, 153, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_1 :
    m9t08_04bbaa_evBoxOk 18 ⟨153, 154, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_2 :
    m9t08_04bbaa_evBoxOk 18 ⟨154, 155, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_3 :
    m9t08_04bbaa_evBoxOk 18 ⟨155, 156, 8, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_4 :
    m9t08_04bbaa_evBoxOk 18 ⟨156, 157, 8, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_5 :
    m9t08_04bbaa_evBoxOk 18 ⟨314, 315, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_6 :
    m9t08_04bbaa_evBoxOk 18 ⟨315, 317, 16, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_7 :
    m9t08_04bbaa_evBoxOk 18 ⟨317, 319, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_8 :
    m9t08_04bbaa_evBoxOk 18 ⟨319, 321, 16, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_9 :
    m9t08_04bbaa_evBoxOk 18 ⟨321, 323, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_10 :
    m9t08_04bbaa_evBoxOk 18 ⟨323, 325, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_11 :
    m9t08_04bbaa_evBoxOk 18 ⟨325, 327, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_12 :
    m9t08_04bbaa_evBoxOk 18 ⟨327, 329, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_13 :
    m9t08_04bbaa_evBoxOk 18 ⟨329, 333, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_14 :
    m9t08_04bbaa_evBoxOk 18 ⟨333, 337, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_15 :
    m9t08_04bbaa_evBoxOk 18 ⟨337, 341, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_16 :
    m9t08_04bbaa_evBoxOk 18 ⟨341, 345, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_17 :
    m9t08_04bbaa_evBoxOk 18 ⟨345, 349, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_18 :
    m9t08_04bbaa_evBoxOk 18 ⟨349, 353, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_19 :
    m9t08_04bbaa_evBoxOk 18 ⟨353, 357, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_20 :
    m9t08_04bbaa_evBoxOk 18 ⟨357, 361, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_21 :
    m9t08_04bbaa_evBoxOk 18 ⟨361, 365, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_22 :
    m9t08_04bbaa_evBoxOk 18 ⟨365, 373, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_23 :
    m9t08_04bbaa_evBoxOk 18 ⟨373, 381, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_24 :
    m9t08_04bbaa_evBoxOk 18 ⟨381, 389, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_25 :
    m9t08_04bbaa_evBoxOk 18 ⟨389, 397, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_26 :
    m9t08_04bbaa_evBoxOk 18 ⟨397, 405, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_27 :
    m9t08_04bbaa_evBoxOk 18 ⟨405, 413, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_28 :
    m9t08_04bbaa_evBoxOk 18 ⟨413, 421, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_29 :
    m9t08_04bbaa_evBoxOk 18 ⟨421, 429, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_30 :
    m9t08_04bbaa_evBoxOk 18 ⟨429, 437, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_31 :
    m9t08_04bbaa_evBoxOk 18 ⟨437, 445, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_32 :
    m9t08_04bbaa_evBoxOk 18 ⟨445, 453, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_33 :
    m9t08_04bbaa_evBoxOk 18 ⟨453, 461, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_34 :
    m9t08_04bbaa_evBoxOk 18 ⟨461, 469, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_35 :
    m9t08_04bbaa_evBoxOk 18 ⟨469, 477, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_36 :
    m9t08_04bbaa_evBoxOk 18 ⟨477, 485, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_37 :
    m9t08_04bbaa_evBoxOk 18 ⟨485, 493, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_38 :
    m9t08_04bbaa_evBoxOk 18 ⟨493, 501, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_39 :
    m9t08_04bbaa_evBoxOk 18 ⟨501, 509, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_40 :
    m9t08_04bbaa_evBoxOk 18 ⟨509, 517, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_41 :
    m9t08_04bbaa_evBoxOk 18 ⟨517, 525, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_42 :
    m9t08_04bbaa_evBoxOk 18 ⟨525, 533, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_43 :
    m9t08_04bbaa_evBoxOk 18 ⟨533, 541, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_44 :
    m9t08_04bbaa_evBoxOk 18 ⟨541, 557, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_45 :
    m9t08_04bbaa_evBoxOk 18 ⟨557, 573, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_46 :
    m9t08_04bbaa_evBoxOk 18 ⟨573, 589, 16, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_47 :
    m9t08_04bbaa_evBoxOk 18 ⟨589, 605, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_48 :
    m9t08_04bbaa_evBoxOk 18 ⟨605, 621, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_49 :
    m9t08_04bbaa_evBoxOk 18 ⟨621, 637, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_50 :
    m9t08_04bbaa_evBoxOk 18 ⟨637, 653, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_51 :
    m9t08_04bbaa_evBoxOk 18 ⟨653, 669, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_52 :
    m9t08_04bbaa_evBoxOk 18 ⟨669, 685, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_53 :
    m9t08_04bbaa_evBoxOk 18 ⟨685, 701, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_54 :
    m9t08_04bbaa_evBoxOk 18 ⟨701, 717, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_55 :
    m9t08_04bbaa_evBoxOk 18 ⟨717, 733, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_56 :
    m9t08_04bbaa_evBoxOk 18 ⟨733, 749, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_57 :
    m9t08_04bbaa_evBoxOk 18 ⟨749, 765, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_58 :
    m9t08_04bbaa_evBoxOk 18 ⟨765, 781, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_59 :
    m9t08_04bbaa_evBoxOk 18 ⟨781, 797, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_60 :
    m9t08_04bbaa_evBoxOk 18 ⟨797, 813, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_61 :
    m9t08_04bbaa_evBoxOk 18 ⟨813, 829, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_62 :
    m9t08_04bbaa_evBoxOk 18 ⟨829, 845, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_63 :
    m9t08_04bbaa_evBoxOk 18 ⟨845, 861, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_64 :
    m9t08_04bbaa_evBoxOk 18 ⟨861, 893, 16, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_65 :
    m9t08_04bbaa_evBoxOk 18 ⟨893, 925, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_ev18_66 :
    m9t08_04bbaa_evBoxOk 18 ⟨925, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem m9t08_04bbaa_ev18_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_m11 m9t08_04bbaa_m12 m9t08_04bbaa_m22
      m9t08_04bbaa_m11Col m9t08_04bbaa_m12Col m9t08_04bbaa_m22Col
      m9t08_04bbaa_hsI m9t08_04bbaa_hσI m9t08_04bbaa_heI
      18 60 1 19 1 m9t08_04bbaa_ev18_boxes = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_59 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_ev18_66 <|
  checkEvenSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
