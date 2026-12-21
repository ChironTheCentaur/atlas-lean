/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP054Core

/-!
# Parent Odd Continuum Chunk 17 for `[1027/2000,103/200]x[133/100,267/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp054_od43_s0_0 :
    pcp054_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp054_od43_s0_1 :
    pcp054_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od43_s0_2 :
    pcp054_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od43_s0_3 :
    pcp054_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od43_s0_4 :
    pcp054_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp054_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 1, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 1, false⟩]
theorem pcp054_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 43 48 1 48 1 88 2 pcp054_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od43_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp054_od43_s0 :
    OnRect 1027 1030 2660 2670 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp054_alpha 48 1 43
        88 2 48 1) :=
  pcp054_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp054_od43_s0_boxes rfl pcp054_od43_s0_ok

theorem pcp054_od44_s0_0 :
    pcp054_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp054_od44_s0_1 :
    pcp054_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od44_s0_2 :
    pcp054_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od44_s0_3 :
    pcp054_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp054_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp054_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 44 48 1 48 1 90 2 pcp054_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp054_od44_s0 :
    OnRect 1027 1030 2660 2670 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp054_alpha 48 1 44
        90 2 48 1) :=
  pcp054_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp054_od44_s0_boxes rfl pcp054_od44_s0_ok

theorem pcp054_od45_s0_0 :
    pcp054_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp054_od45_s0_1 :
    pcp054_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od45_s0_2 :
    pcp054_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp054_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp054_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 45 48 1 48 1 92 2 pcp054_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp054_od45_s0 :
    OnRect 1027 1030 2660 2670 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp054_alpha 48 1 45
        92 2 48 1) :=
  pcp054_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp054_od45_s0_boxes rfl pcp054_od45_s0_ok

theorem pcp054_od46_s0_0 :
    pcp054_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp054_od46_s0_1 :
    pcp054_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp054_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp054_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 46 48 1 96 2 94 2 pcp054_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp054_od46_s0 :
    OnRect 1027 1030 2660 2670 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp054_alpha 48 1 46
        94 2 96 2) :=
  pcp054_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp054_od46_s0_boxes rfl pcp054_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
