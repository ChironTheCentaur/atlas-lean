/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BendFloorChart3D
public import MathlibExt.Analysis.Scattering.TensorChartClassWitness3D

/-!
# The bend floor's class inputs on the flat witness `K₁` (5d step 6, hbend′ instance)

* `shellConvex₁`: the spheres `‖·‖ = const` are `κ_min = 1/2`-convex for the flat metric `G₁` on
  the collar `U₁ = {1/2 < ‖z‖ < 2}` (`Hess ‖·‖(u, u) = ‖u‖²/‖z‖` on `u ⊥ z`).
* `bendInputs₁`: for every `X0 ≥ 0`, `m > 0` there is a height `η₀ > 0` such that every chart
  `chart₁ η` with `η ≤ η₀` has `BendInputs` and `BendSmall X0 m`, so the floor lemmas of
  `BendFloorChart3D` apply with `κ = kClass K₁ · m`.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

open Set

noncomputable section

namespace MathlibExt.Analysis.Scattering.BendFloorWitness3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (chr)
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D
open MathlibExt.Analysis.Scattering.BendPositivity3D (fderiv_X_apply hessG_X hasFDerivAt_norm')
open MathlibExt.Analysis.Scattering.BendFloorChart3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D

/-- **The shell spheres are convex for the flat witness metric** on its collar. -/
theorem shellConvex₁ : ShellConvex K₁'.toChartClass G₁ U₁ := by
  intro z hz u hu
  have hz' : 1 / 2 < ‖z‖ ∧ ‖z‖ < 2 := hz
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz'; linarith [hz'.1]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hfd := (hasFDerivAt_norm' hz0).fderiv
  have hd1 : ‖fderiv ℝ (fun x : E3 => ‖x‖) z‖ = 1 := by
    rw [hfd, norm_smul, innerSL_apply_norm, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
  have hzu : inner ℝ z u = 0 := by
    rw [hfd] at hu
    simpa [innerSL_apply_apply, norm_ne_zero_iff.2 hz0] using hu
  have hX : (fun y : E3 => ‖y‖) = fun x : E3 => ‖x + 0‖ - 0 := by funext x; simp
  have hzp : z + 0 ≠ 0 := by simpa using hz0
  rw [hd1]
  rw [hX, hessG_X G₁ 0 0 hzp u u]
  have hΓ : MathlibExt.Analysis.Scattering.HessPullback3D.gammaV G₁ z u u = 0 := by
    simp [MathlibExt.Analysis.Scattering.HessPullback3D.gammaV, chr_G₁]
  rw [hΓ]
  simp only [add_zero, hzu, inner_zero_right, zero_div, sub_zero, mul_zero]
  have huu : inner ℝ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have hG : G₁ z u u = inner ℝ u u := rfl
  rw [hG, huu]
  change (1 / 2 : ℝ) * 1 * ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 / ‖z‖
  rw [le_div_iff₀ hn]
  have := sq_nonneg ‖u‖
  nlinarith [hz'.2]

/-- **The floor's class inputs hold on `K₁'` at every small height.** -/
theorem bendInputs₁ {X0 m : ℝ} (hX0 : 0 ≤ X0) (hm : 0 < m) :
    ∃ η₀ > 0, ∀ η (hη : η ∈ Ioc 0 K₁.ηbar), η ≤ η₀ →
      BendInputs (chart₁ η hη) ∧ BendSmall (chart₁ η hη) X0 m := by
  have hK : MathlibExt.Analysis.Scattering.BendPositivity3D.DCeiling K₁'.toChartClass :=
    d_ceiling₁
  exact ⟨_, bendCeiling_pos (K := K₁') hK hX0 hm, fun η hη h =>
    bendInputs_of_le (chart₁ η hη) shellConvex₁ hK hX0 hm h⟩

end MathlibExt.Analysis.Scattering.BendFloorWitness3D
