/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Positivity/Root/RootFinal.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import Mathlib
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.TwoClass.SmallForms
public import MathlibExt.Geometry.SpherePackingDimensionFour.Positivity.Root.RootMain

@[expose] public section

set_option autoImplicit false

/-!
# Lemma 4.1 (b) for scalar coefficients, in the form the certificates use

`rootPSD` proves the statement `D4Packing.TwoClass.RootPSD` of `Marked/TwoClass/SmallForms.lean`
from `root`.
-/

namespace D4Packing.KernelPSD

/-- The polynomials `D4Packing.TwoClass.Hk` used by the certificates are the `Hk` of this folder. -/
theorem Hk_eq (x y z : ℝ) :
    ∀ k : ℕ, D4Packing.TwoClass.Hk k x y z = Hk k x y z ∧ D4Packing.TwoClass.Hk (k + 1) x y z =
        Hk (k + 1) x y z := by
  intro k
  induction k with
  | zero => exact ⟨by simp [D4Packing.TwoClass.Hk, Hk], by simp [D4Packing.TwoClass.Hk, Hk]⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [D4Packing.TwoClass.Hk, Hk, ih.1, ih.2]

/-- The statement `RootPSD` (Lemma 4.1 (b) for `1 × 1` matrices) holds. -/
theorem rootPSD : D4Packing.TwoClass.RootPSD := by
  intro k _ n e x cf he hx
  have h := root k n e x cf he hx
  simp only [← (Hk_eq _ _ _ k).1] at h
  exact h

end D4Packing.KernelPSD
