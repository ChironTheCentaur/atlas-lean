/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RuleGeneric

/-!
# The kernel polynomials `𝓐₂K` read only the blocks of `lamS`

Jaswal's `ruleKG D` reads the kernel blocks `D.blk l` only for `l ∈ lamS`, with the trivial
block `D.Dh` and the free vector `D.b`. So two sets of certificate numbers that agree there give
the same `ruleKG` and `ruleA2_kG` (`ruleKG_congr`, `ruleA2_1G_congr`). This replaces the numbers
of a decoded certificate, looked up by name, by numbers without names, which the kernel evaluates.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Geometry.JaswalSlices.Kron

open D4Packing.Capture.Files D4Packing.SlicePolynomials D4Packing.SliceKernel

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Certificate numbers that agree on `lamS`, the trivial block and the free vector. -/
structure QAgree (D D' : QBlocks) : Prop where
  blk : ∀ l ∈ lamS, D.blk l = D'.blk l
  Dh : D.Dh = D'.Dh
  b : D.b = D'.b

lemma ruleKG_congr {D D' : QBlocks} (h : QAgree D D') {k : ℕ} (g : Fin k → Fin k → R)
    (J1 J2 : LS k) : ruleKG D g J1 J2 = ruleKG D' g J1 J2 := by
  unfold ruleKG
  rw [h.Dh, h.b]
  have hb := h.blk
  revert hb
  generalize lamS = s
  intro hb
  congr 1
  exact Finset.sum_congr rfl fun l hl => by rw [hb l hl]

lemma ruleA2_1G_congr {D D' : QBlocks} (h : QAgree D D') (g : Fin 1 → Fin 1 → R) :
    ruleA2_1G D g = ruleA2_1G D' g := by
  unfold ruleA2_1G; simp only [ruleKG_congr h]

end MathlibExt.Geometry.JaswalSlices.Kron
