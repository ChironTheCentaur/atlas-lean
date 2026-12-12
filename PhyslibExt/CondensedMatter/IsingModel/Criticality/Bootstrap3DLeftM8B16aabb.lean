/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabbOdd13

/-!
# Mixed Odd (Final) for `[0.5165,0.517]x[1.280625,1.28125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [37..46]` for `m8b_16aabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16aabb_od37_0 :
    m8b_16aabb_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od37_1 :
    m8b_16aabb_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od37_2 :
    m8b_16aabb_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od37_3 :
    m8b_16aabb_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od37_4 :
    m8b_16aabb_odBoxOk 37
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od37_5 :
    m8b_16aabb_odBoxOk 37
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od37_6 :
    m8b_16aabb_odBoxOk 37
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od37_7 :
    m8b_16aabb_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od37_8 :
    m8b_16aabb_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od37_9 :
    m8b_16aabb_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od37_10 :
    m8b_16aabb_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od37_11 :
    m8b_16aabb_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 37
      48 1 38 1 m8b_16aabb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od37_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od37_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabb_od38_0 :
    m8b_16aabb_odBoxOk 38
      ⟨78, 79, 2, 9, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od38_1 :
    m8b_16aabb_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od38_2 :
    m8b_16aabb_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od38_3 :
    m8b_16aabb_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od38_4 :
    m8b_16aabb_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od38_5 :
    m8b_16aabb_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od38_6 :
    m8b_16aabb_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od38_7 :
    m8b_16aabb_odBoxOk 38
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od38_8 :
    m8b_16aabb_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 38
      48 1 39 1 m8b_16aabb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od38_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabb_od39_0 :
    m8b_16aabb_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od39_1 :
    m8b_16aabb_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od39_2 :
    m8b_16aabb_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od39_3 :
    m8b_16aabb_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od39_4 :
    m8b_16aabb_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od39_5 :
    m8b_16aabb_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od39_6 :
    m8b_16aabb_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od39_7 :
    m8b_16aabb_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od39_8 :
    m8b_16aabb_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od39_9 :
    m8b_16aabb_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 39
      48 1 40 1 m8b_16aabb_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od39_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabb_od40_0 :
    m8b_16aabb_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od40_1 :
    m8b_16aabb_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od40_2 :
    m8b_16aabb_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od40_3 :
    m8b_16aabb_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od40_4 :
    m8b_16aabb_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od40_5 :
    m8b_16aabb_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od40_6 :
    m8b_16aabb_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 40
      48 1 41 1 m8b_16aabb_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od40_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabb_od41_0 :
    m8b_16aabb_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od41_1 :
    m8b_16aabb_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od41_2 :
    m8b_16aabb_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od41_3 :
    m8b_16aabb_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od41_4 :
    m8b_16aabb_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od41_5 :
    m8b_16aabb_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od41_6 :
    m8b_16aabb_odBoxOk 41
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od41_7 :
    m8b_16aabb_odBoxOk 41
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 41
      48 1 42 1 m8b_16aabb_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od41_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabb_od42_0 :
    m8b_16aabb_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od42_1 :
    m8b_16aabb_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od42_2 :
    m8b_16aabb_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od42_3 :
    m8b_16aabb_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od42_4 :
    m8b_16aabb_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od42_5 :
    m8b_16aabb_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 42
      48 1 43 1 m8b_16aabb_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od42_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabb_od43_0 :
    m8b_16aabb_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od43_1 :
    m8b_16aabb_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od43_2 :
    m8b_16aabb_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od43_3 :
    m8b_16aabb_odBoxOk 43
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od43_4 :
    m8b_16aabb_odBoxOk 43
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od43_5 :
    m8b_16aabb_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 43
      48 1 44 1 m8b_16aabb_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabb_od44_0 :
    m8b_16aabb_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od44_1 :
    m8b_16aabb_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od44_2 :
    m8b_16aabb_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od44_3 :
    m8b_16aabb_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 44
      48 1 45 1 m8b_16aabb_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabb_od45_0 :
    m8b_16aabb_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od45_1 :
    m8b_16aabb_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od45_2 :
    m8b_16aabb_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 45
      48 1 46 1 m8b_16aabb_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabb_od46_0 :
    m8b_16aabb_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od46_1 :
    m8b_16aabb_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabb_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000 46
      48 1 47 1 m8b_16aabb_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabb_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabb_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m8b_16aabb_pPos m8b_16aabb_pNeg m8b_16aabb_pPosCol m8b_16aabb_pNegCol
      4132 4136 10245 10250 8000
      48 1 m8b_16aabb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m8b_16aabb_od0_ok
  | 1 => exact m8b_16aabb_od1_ok
  | 2 => exact m8b_16aabb_od2_ok
  | 3 => exact m8b_16aabb_od3_ok
  | 4 => exact m8b_16aabb_od4_ok
  | 5 => exact m8b_16aabb_od5_ok
  | 6 => exact m8b_16aabb_od6_ok
  | 7 => exact m8b_16aabb_od7_ok
  | 8 => exact m8b_16aabb_od8_ok
  | 9 => exact m8b_16aabb_od9_ok
  | 10 => exact m8b_16aabb_od10_ok
  | 11 => exact m8b_16aabb_od11_ok
  | 12 => exact m8b_16aabb_od12_ok
  | 13 => exact m8b_16aabb_od13_ok
  | 14 => exact m8b_16aabb_od14_ok
  | 15 => exact m8b_16aabb_od15_ok
  | 16 => exact m8b_16aabb_od16_ok
  | 17 => exact m8b_16aabb_od17_ok
  | 18 => exact m8b_16aabb_od18_ok
  | 19 => exact m8b_16aabb_od19_ok
  | 20 => exact m8b_16aabb_od20_ok
  | 21 => exact m8b_16aabb_od21_ok
  | 22 => exact m8b_16aabb_od22_ok
  | 23 => exact m8b_16aabb_od23_ok
  | 24 => exact m8b_16aabb_od24_ok
  | 25 => exact m8b_16aabb_od25_ok
  | 26 => exact m8b_16aabb_od26_ok
  | 27 => exact m8b_16aabb_od27_ok
  | 28 => exact m8b_16aabb_od28_ok
  | 29 => exact m8b_16aabb_od29_ok
  | 30 => exact m8b_16aabb_od30_ok
  | 31 => exact m8b_16aabb_od31_ok
  | 32 => exact m8b_16aabb_od32_ok
  | 33 => exact m8b_16aabb_od33_ok
  | 34 => exact m8b_16aabb_od34_ok
  | 35 => exact m8b_16aabb_od35_ok
  | 36 => exact m8b_16aabb_od36_ok
  | 37 => exact m8b_16aabb_od37_ok
  | 38 => exact m8b_16aabb_od38_ok
  | 39 => exact m8b_16aabb_od39_ok
  | 40 => exact m8b_16aabb_od40_ok
  | 41 => exact m8b_16aabb_od41_ok
  | 42 => exact m8b_16aabb_od42_ok
  | 43 => exact m8b_16aabb_od43_ok
  | 44 => exact m8b_16aabb_od44_ok
  | 45 => exact m8b_16aabb_od45_ok
  | 46 => exact m8b_16aabb_od46_ok
  | _ + 47 => simp [m8b_16aabb_oddSpins] at hℓ

theorem m8b_16aabb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4132 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4136 : ℝ) / 8000)
    (he0 : (10245 : ℝ) / 8000 ≤ de) (he1 : de ≤ (10250 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m8b_16aabb_excluded_of_parts
    m8b_16aabb_coneE_ok m8b_16aabb_coneP_ok m8b_16aabb_coneN_ok
    m8b_16aabb_even_ok
    m8b_16aabb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
