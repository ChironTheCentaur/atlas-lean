/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Reduction/CapLemma.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import Mathlib
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Defs
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Cap.TreeProof

@[expose] public section

set_option autoImplicit false

/-!
# Lemma 3.2 as the hypothesis `CapHyp`

`capHyp` proves `CapHyp`, the form of Lemma 3.2 used in this folder, from
`D4Packing.CapLemma.lem_cap_proved`. The two statements differ only in the order of the
hypotheses, in the bound, written `61/10` there and `6.1` here, and in `g_M`, which is
`D4Packing.CapLemma.gM` there and `gM t = fM (−t)` here; the two definitions of `f_M` are the same
printed formula (`D4Packing.CapLemma.gM_eq_fM_neg`).
-/

namespace D4Packing.Reduction

open Finset D4Packing.PackingBounds

theorem gM_eq (t : ℝ) : gM t = D4Packing.CapLemma.gM t := by
  rw [D4Packing.CapLemma.gM_eq_fM_neg]
  simp only [gM, fM, D4Packing.CapLemma.fM]

/-- **Lemma 3.2**, from `D4Packing.CapLemma.lem_cap_proved`. -/
theorem capHyp : CapHyp := by
  intro m x e hx he hxx
  have h := D4Packing.CapLemma.lem_cap_proved m x hx hxx e he
  simp only [gM_eq]
  exact le_trans h (by norm_num)

end D4Packing.Reduction
