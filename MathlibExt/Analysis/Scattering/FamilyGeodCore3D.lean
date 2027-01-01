/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TrueFamFamilyCore3D

/-!
# The frame geodesic ODE from a curved geodesic after `Ψ` (5d step 6, class family)

`hasDerivAt_vel_of_geod`: the curved version of `TrueFamFamilyCore3D.hasDerivAt_vel_of_line`. If
`U(s) = DΨ(γ s)(Σ vel_i V_i(γ s))` near `t` solves the `G`-geodesic equation
`U' = -A(Ψ γ)(U, U)` at `t`, and the Christoffel law of the pulled metric is
`DΨ (C(a, b)) = A(Ψ w)(DΨ a, DΨ b) + D²Ψ(a, b)` (`CapToEuclid3D.chrMap_pullBy`), then
`vel' = -Γ(vel, vel)` at `t`. The straight-line lemma is the case `A = 0`.

No mathematical novelty is claimed.
-/

@[expose] public section

open Set Filter Topology Real

noncomputable section

namespace MathlibExt.Analysis.Scattering.FamilyGeodCore3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- **A curve that is a `G`-geodesic after `Ψ` solves the frame geodesic ODE.** -/
theorem hasDerivAt_vel_of_geod {V : E3 → Fin 3 → E3}
    (hV : ∀ i, Differentiable ℝ fun w => V w i)
    {Γ : E3 → Fin 3 → Fin 3 → Fin 3 → ℝ} {C : E3 → E3 →L[ℝ] E3 →L[ℝ] E3}
    (hcov : ∀ w i j, fderiv ℝ (fun w => V w j) w (V w i) + C w (V w i) (V w j) =
      ∑ k, Γ w k i j • V w k)
    {Ψ : E3 → E3} (hΨ : ContDiff ℝ 2 Ψ)
    {A : E3 → E3 →L[ℝ] E3 →L[ℝ] E3}
    (hlaw : ∀ w a b, fderiv ℝ Ψ w (C w a b) =
      A (Ψ w) (fderiv ℝ Ψ w a) (fderiv ℝ Ψ w b) + fderiv ℝ (fderiv ℝ Ψ) w a b)
    (hinj : ∀ w, Function.Injective (fderiv ℝ Ψ w))
    {γ vel U : ℝ → E3} {t : ℝ} {D : E3}
    (hγ : HasDerivAt γ (∑ i, vel t i • V (γ t) i) t)
    (hline : ∀ᶠ s in 𝓝 t, fderiv ℝ Ψ (γ s) (∑ i, vel s i • V (γ s) i) = U s)
    (hU : HasDerivAt U (-A (Ψ (γ t)) (U t) (U t)) t)
    (hvel : HasDerivAt vel D t)
    (hind : ∀ c : Fin 3 → ℝ, ∑ k, c k • V (γ t) k = 0 → ∀ k, c k = 0) :
    HasDerivAt vel
      (WithLp.toLp 2 fun k => -∑ i, ∑ j, Γ (γ t) k i j * vel t i * vel t j) t := by
  set W := ∑ i, vel t i • V (γ t) i with hW
  -- the derivative of `W(s) = Σ vel_i(s) V_i(γ s)`
  have hvi : ∀ i, HasDerivAt (fun s => vel s i) (D i) t := fun i => by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hvel
    simpa [Function.comp_def] using this
  have hVi : ∀ i, HasDerivAt (fun s => V (γ s) i) (fderiv ℝ (fun w => V w i) (γ t) W) t :=
    fun i => ((hV i) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  set W' := ∑ i, (vel t i • fderiv ℝ (fun w => V w i) (γ t) W + D i • V (γ t) i) with hW'
  have hWd : HasDerivAt (fun s => ∑ i, vel s i • V (γ s) i) W' t :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hvi i).smul (hVi i))
  -- `DΨ(γ) W` is constant, so `D²Ψ(W, W) + DΨ(W') = 0`
  have hD1 : ContDiff ℝ 1 (fderiv ℝ Ψ) := hΨ.fderiv_right (m := 1) (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) (γ t)) (γ t) :=
    (hD1.differentiable one_ne_zero (γ t)).hasFDerivAt
  have h1 := (hD.comp_hasDerivAt t hγ).clm_apply hWd
  have h2 : HasDerivAt (fun s => fderiv ℝ Ψ (γ s) (∑ i, vel s i • V (γ s) i))
      (-A (Ψ (γ t)) (U t) (U t)) t := hU.congr_of_eventuallyEq hline
  have hUt : U t = fderiv ℝ Ψ (γ t) W := hline.self_of_nhds.symm
  have h12 := h1.unique h2
  simp only [Function.comp_apply] at h12
  have hW'eq : W' = -C (γ t) W W := by
    apply hinj (γ t)
    rw [map_neg, hlaw, ← hUt]
    rw [hUt] at h12 ⊢
    linear_combination (norm := module) h12
  -- frame coordinates
  have hcoord : ∑ k, (D k + ∑ i, ∑ j, Γ (γ t) k i j * vel t i * vel t j) • V (γ t) k = 0 := by
    have hDV : ∀ i, fderiv ℝ (fun w => V w i) (γ t) W =
        ∑ j, vel t j • (∑ k, Γ (γ t) k j i • V (γ t) k - C (γ t) (V (γ t) j) (V (γ t) i)) := by
      intro i
      rw [hW, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← hcov (γ t) j i, add_sub_cancel_right]
    have hW'2 := hW'eq
    rw [hW'] at hW'2
    simp only [hDV] at hW'2
    rw [hW] at hW'2
    simp only [Fin.sum_univ_three, map_add, map_smul, add_apply,
      smul_apply, smul_sub, smul_add, add_smul] at hW'2 ⊢
    rw [← sub_eq_zero] at hW'2
    convert hW'2 using 1
    module
  refine hvel.congr_deriv ?_
  ext k
  have := hind _ hcoord k
  linarith

end MathlibExt.Analysis.Scattering.FamilyGeodCore3D
