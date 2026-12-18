/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Positivity/Zonal/Final.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import Mathlib
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.TwoClass.SmallForms
public import MathlibExt.Geometry.SpherePackingDimensionFour.Positivity.Zonal.Main

@[expose] public section

set_option autoImplicit false

/-!
# Lemma 4.1 (a) for scalar coefficients, in the form the certificates use

`zonalPSD` proves the statement `D4Packing.TwoClass.ZonalPSD` of `Marked/TwoClass/SmallForms.lean`
from `zonal`.
-/

namespace D4Packing.KernelPSD

/-- The Chebyshev polynomials `D4Packing.TwoClass.Uk` used by the certificates are the `Uk` of this
folder. -/
theorem Uk_eq (t : ℝ) : ∀ k : ℕ, D4Packing.TwoClass.Uk k t = Uk k t ∧ D4Packing.TwoClass.Uk
    (k + 1) t = Uk (k + 1) t := by
  intro k
  induction k with
  | zero => exact ⟨by simp [D4Packing.TwoClass.Uk, Uk], by simp [D4Packing.TwoClass.Uk, Uk]⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [D4Packing.TwoClass.Uk, Uk, ih.1, ih.2]

/-- The statement `ZonalPSD` (Lemma 4.1 (a) for `1 × 1` matrices) holds. -/
theorem zonalPSD : D4Packing.TwoClass.ZonalPSD := by
  intro k _ n x cf hx
  have h := zonal k n x cf hx
  simp only [← (Uk_eq _ k).1] at h
  exact h

end D4Packing.KernelPSD
