/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP014Core

/-!
# Parent Odd Continuum Chunk 19 for `[103/200,517/1000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp014_od43_s0_0 :
    pcp014_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp014_od43_s0_1 :
    pcp014_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od43_s0_2 :
    pcp014_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od43_s0_3 :
    pcp014_odBoxOk 43
      ⟨91, 93, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od43_s0_4 :
    pcp014_odBoxOk 43
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od43_s0_5 :
    pcp014_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp014_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨90, 91, 2, 3, 3, 0, false⟩,
   ⟨91, 93, 2, 3, 3, 1, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩, ⟨189, 192, 4, 1, 1, 1, false⟩]
theorem pcp014_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 43 48 1 192 4 88 2 pcp014_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od43_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od43_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 43
        88 2 192 4) :=
  pcp014_oddSeg 43 88 2 (by decide) 192 4 (by decide)
    pcp014_od43_s0_boxes rfl pcp014_od43_s0_ok

theorem pcp014_od44_s0_0 :
    pcp014_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
theorem pcp014_od44_s0_1 :
    pcp014_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od44_s0_2 :
    pcp014_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od44_s0_3 :
    pcp014_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp014_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 3, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp014_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 44 48 1 48 1 90 2 pcp014_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od44_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 44
        90 2 48 1) :=
  pcp014_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp014_od44_s0_boxes rfl pcp014_od44_s0_ok

theorem pcp014_od45_s0_0 :
    pcp014_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp014_od45_s0_1 :
    pcp014_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od45_s0_2 :
    pcp014_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp014_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp014_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 45 48 1 48 1 92 2 pcp014_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od45_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 45
        92 2 48 1) :=
  pcp014_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp014_od45_s0_boxes rfl pcp014_od45_s0_ok

theorem pcp014_od46_s0_0 :
    pcp014_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
theorem pcp014_od46_s0_1 :
    pcp014_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp014_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 3, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp014_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 46 48 1 96 2 94 2 pcp014_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od46_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 46
        94 2 96 2) :=
  pcp014_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp014_od46_s0_boxes rfl pcp014_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
