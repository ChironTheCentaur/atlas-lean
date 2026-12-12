/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400abbbCore

/-!
# Mixed Odd Chunk 11 for `[0.51805,0.5184]x[1.32125,1.3225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..12]` for `b4_00abbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00abbb_od11_0 :
    b4_00abbb_odBoxOk 11
      ⟨96, 97, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_1 :
    b4_00abbb_odBoxOk 11
      ⟨97, 98, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_2 :
    b4_00abbb_odBoxOk 11
      ⟨98, 99, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_3 :
    b4_00abbb_odBoxOk 11
      ⟨99, 100, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_4 :
    b4_00abbb_odBoxOk 11
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_5 :
    b4_00abbb_odBoxOk 11
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_6 :
    b4_00abbb_odBoxOk 11
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_7 :
    b4_00abbb_odBoxOk 11
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_8 :
    b4_00abbb_odBoxOk 11
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_9 :
    b4_00abbb_odBoxOk 11
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_10 :
    b4_00abbb_odBoxOk 11
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_11 :
    b4_00abbb_odBoxOk 11
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_12 :
    b4_00abbb_odBoxOk 11
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_13 :
    b4_00abbb_odBoxOk 11
      ⟨109, 111, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_14 :
    b4_00abbb_odBoxOk 11
      ⟨111, 113, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_15 :
    b4_00abbb_odBoxOk 11
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_16 :
    b4_00abbb_odBoxOk 11
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_17 :
    b4_00abbb_odBoxOk 11
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_18 :
    b4_00abbb_odBoxOk 11
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_19 :
    b4_00abbb_odBoxOk 11
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_20 :
    b4_00abbb_odBoxOk 11
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_21 :
    b4_00abbb_odBoxOk 11
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_22 :
    b4_00abbb_odBoxOk 11
      ⟨127, 129, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_23 :
    b4_00abbb_odBoxOk 11
      ⟨129, 133, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_24 :
    b4_00abbb_odBoxOk 11
      ⟨133, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_25 :
    b4_00abbb_odBoxOk 11
      ⟨137, 141, 8, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_26 :
    b4_00abbb_odBoxOk 11
      ⟨141, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_27 :
    b4_00abbb_odBoxOk 11
      ⟨145, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_28 :
    b4_00abbb_odBoxOk 11
      ⟨149, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_29 :
    b4_00abbb_odBoxOk 11
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_30 :
    b4_00abbb_odBoxOk 11
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_31 :
    b4_00abbb_odBoxOk 11
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_32 :
    b4_00abbb_odBoxOk 11
      ⟨165, 173, 8, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_33 :
    b4_00abbb_odBoxOk 11
      ⟨173, 181, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_34 :
    b4_00abbb_odBoxOk 11
      ⟨181, 189, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_35 :
    b4_00abbb_odBoxOk 11
      ⟨189, 197, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_36 :
    b4_00abbb_odBoxOk 11
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_37 :
    b4_00abbb_odBoxOk 11
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_38 :
    b4_00abbb_odBoxOk 11
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_39 :
    b4_00abbb_odBoxOk 11
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_40 :
    b4_00abbb_odBoxOk 11
      ⟨229, 237, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_41 :
    b4_00abbb_odBoxOk 11
      ⟨237, 253, 8, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_42 :
    b4_00abbb_odBoxOk 11
      ⟨253, 269, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_43 :
    b4_00abbb_odBoxOk 11
      ⟨269, 285, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_44 :
    b4_00abbb_odBoxOk 11
      ⟨285, 301, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_45 :
    b4_00abbb_odBoxOk 11
      ⟨301, 317, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_46 :
    b4_00abbb_odBoxOk 11
      ⟨317, 333, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_47 :
    b4_00abbb_odBoxOk 11
      ⟨333, 349, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_48 :
    b4_00abbb_odBoxOk 11
      ⟨349, 365, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od11_49 :
    b4_00abbb_odBoxOk 11
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b4_00abbb_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abbb_pPos b4_00abbb_pNeg b4_00abbb_pPosCol b4_00abbb_pNegCol
      10361 10368 26425 26450 20000 11
      48 1 12 1 b4_00abbb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od11_49 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00abbb_od12_0 :
    b4_00abbb_odBoxOk 12
      ⟨104, 105, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_1 :
    b4_00abbb_odBoxOk 12
      ⟨105, 106, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_2 :
    b4_00abbb_odBoxOk 12
      ⟨106, 107, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_3 :
    b4_00abbb_odBoxOk 12
      ⟨107, 108, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_4 :
    b4_00abbb_odBoxOk 12
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_5 :
    b4_00abbb_odBoxOk 12
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_6 :
    b4_00abbb_odBoxOk 12
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_7 :
    b4_00abbb_odBoxOk 12
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_8 :
    b4_00abbb_odBoxOk 12
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_9 :
    b4_00abbb_odBoxOk 12
      ⟨113, 115, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_10 :
    b4_00abbb_odBoxOk 12
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_11 :
    b4_00abbb_odBoxOk 12
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_12 :
    b4_00abbb_odBoxOk 12
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_13 :
    b4_00abbb_odBoxOk 12
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_14 :
    b4_00abbb_odBoxOk 12
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_15 :
    b4_00abbb_odBoxOk 12
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_16 :
    b4_00abbb_odBoxOk 12
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_17 :
    b4_00abbb_odBoxOk 12
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_18 :
    b4_00abbb_odBoxOk 12
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_19 :
    b4_00abbb_odBoxOk 12
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_20 :
    b4_00abbb_odBoxOk 12
      ⟨135, 137, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_21 :
    b4_00abbb_odBoxOk 12
      ⟨137, 139, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_22 :
    b4_00abbb_odBoxOk 12
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_23 :
    b4_00abbb_odBoxOk 12
      ⟨141, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_24 :
    b4_00abbb_odBoxOk 12
      ⟨143, 147, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_25 :
    b4_00abbb_odBoxOk 12
      ⟨147, 151, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_26 :
    b4_00abbb_odBoxOk 12
      ⟨151, 155, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_27 :
    b4_00abbb_odBoxOk 12
      ⟨155, 159, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_28 :
    b4_00abbb_odBoxOk 12
      ⟨159, 163, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_29 :
    b4_00abbb_odBoxOk 12
      ⟨163, 167, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_30 :
    b4_00abbb_odBoxOk 12
      ⟨167, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_31 :
    b4_00abbb_odBoxOk 12
      ⟨171, 175, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_32 :
    b4_00abbb_odBoxOk 12
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_33 :
    b4_00abbb_odBoxOk 12
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_34 :
    b4_00abbb_odBoxOk 12
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_35 :
    b4_00abbb_odBoxOk 12
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_36 :
    b4_00abbb_odBoxOk 12
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_37 :
    b4_00abbb_odBoxOk 12
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_38 :
    b4_00abbb_odBoxOk 12
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_39 :
    b4_00abbb_odBoxOk 12
      ⟨203, 207, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_40 :
    b4_00abbb_odBoxOk 12
      ⟨207, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_41 :
    b4_00abbb_odBoxOk 12
      ⟨211, 215, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_42 :
    b4_00abbb_odBoxOk 12
      ⟨215, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_43 :
    b4_00abbb_odBoxOk 12
      ⟨219, 223, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_44 :
    b4_00abbb_odBoxOk 12
      ⟨223, 231, 8, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_45 :
    b4_00abbb_odBoxOk 12
      ⟨231, 239, 8, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_46 :
    b4_00abbb_odBoxOk 12
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_47 :
    b4_00abbb_odBoxOk 12
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_48 :
    b4_00abbb_odBoxOk 12
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_49 :
    b4_00abbb_odBoxOk 12
      ⟨263, 271, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_50 :
    b4_00abbb_odBoxOk 12
      ⟨271, 279, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_51 :
    b4_00abbb_odBoxOk 12
      ⟨279, 287, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_52 :
    b4_00abbb_odBoxOk 12
      ⟨287, 295, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_53 :
    b4_00abbb_odBoxOk 12
      ⟨295, 303, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_54 :
    b4_00abbb_odBoxOk 12
      ⟨303, 311, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_55 :
    b4_00abbb_odBoxOk 12
      ⟨311, 319, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_56 :
    b4_00abbb_odBoxOk 12
      ⟨319, 327, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_57 :
    b4_00abbb_odBoxOk 12
      ⟨327, 335, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_58 :
    b4_00abbb_odBoxOk 12
      ⟨335, 351, 8, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_59 :
    b4_00abbb_odBoxOk 12
      ⟨351, 367, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00abbb_od12_60 :
    b4_00abbb_odBoxOk 12
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b4_00abbb_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00abbb_pPos b4_00abbb_pNeg b4_00abbb_pPosCol b4_00abbb_pNegCol
      10361 10368 26425 26450 20000 12
      48 1 13 1 b4_00abbb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00abbb_od12_60 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
