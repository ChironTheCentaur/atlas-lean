/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D

/-!
# Gluing cap potentials by unique continuation, and the cutoff (tensor rigidity, rulings R2 + R4)

A level set is covered by finitely many polar caps. On each cap the local step gives a potential;
two of them must agree on the overlap of their caps, and then they glue to one field.

* `glue_ae`: **finite gluing a.e.** If fields `w i` on sets `U i` (`i` in a countable index)
  agree a.e. on every pairwise overlap, one field `w` agrees with each `w i` a.e. on `U i`. No
  measurability of the `U i` is needed.
* `HasWeakGradOn.sub'`, `wdsF_sub`: the weak symmetric gradient `wdsF` of #1691 is additive in
  `(v, Dv)`, and weak gradients subtract.
* `glueCaps_wdsF` (**GlueCaps**): on an open preconnected overlap `U ⊆ region` with a `C²` coframe,
  two weak fields with `wdsF v₁ = wdsF v₂` a.e. on `U` that agree a.e. on a nonempty open
  `W ⊆ U` (the shared collar) agree a.e. on `U`. This is #1691's `wdsF_uniqueContinuation`
  applied to the difference.
* `wdsF_cutoff_eq` and `hasWeakGradOn_cutoff` (**the cutoff, R2**): for a real `C¹` cutoff `χ`,
  `χ v` has the weak gradient `χ Dv + ∇χ ⊗ v`. Where `χ = 1` and `∇χ = 0`, its `wdsF` equals that
  of `v`.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal.
Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GlueCapsWeak3D

open Set MeasureTheory Filter
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 ScatChart Vec3C Sym6 toSym6)
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
open MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D

/-! ## Finite gluing a.e. -/

/-- **Finite (countable) gluing a.e.** -/
theorem glue_ae {M V ι : Type*} [MeasurableSpace M] {μ : Measure M} [Zero V] [Countable ι]
    {U : ι → Set M} {w : ι → M → V}
    (hw : ∀ i j, ∀ᵐ p ∂μ, p ∈ U i → p ∈ U j → w i p = w j p) :
    ∃ w' : M → V, ∀ i, ∀ᵐ p ∂μ, p ∈ U i → w' p = w i p := by
  classical
  refine ⟨fun p => if h : ∃ i, p ∈ U i then w (Classical.choose h) p else 0, fun i => ?_⟩
  filter_upwards [ae_all_iff.2 (hw i)] with p hp hpi
  have h : ∃ i, p ∈ U i := ⟨i, hpi⟩
  rw [dif_pos h]
  exact (hp _ hpi (Classical.choose_spec h)).symm

/-! ## Linearity of the weak symmetric gradient -/

/-- Weak gradients subtract. -/
theorem HasWeakGradOn.sub' {U : Set E3} {f₁ f₂ : E3 → ℂ} {g₁ g₂ : E3 → E3 →L[ℝ] ℂ}
    (h₁ : HasWeakGradOn f₁ g₁ U) (h₂ : HasWeakGradOn f₂ g₂ U) (hf₁ : LocallyIntegrableOn f₁ U)
    (hf₂ : LocallyIntegrableOn f₂ U) (hg₁ : LocallyIntegrableOn g₁ U)
    (hg₂ : LocallyIntegrableOn g₂ U) :
    HasWeakGradOn (fun x => f₁ x - f₂ x) (fun x => g₁ x - g₂ x) U := by
  intro ψ hψ hψc hψs u
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hdψ : Continuous fun x => fderiv ℝ ψ x u :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hI : ∀ f : E3 → ℂ, LocallyIntegrableOn f U → Integrable fun x => fderiv ℝ ψ x u • f x :=
    fun f hf => integrable_smul_of_tsupport hdψ (hψc.fderiv_apply (𝕜 := ℝ) u)
      ((tsupport_fderiv_apply_subset ℝ u).trans hψs) hf
  have hJ : ∀ g : E3 → E3 →L[ℝ] ℂ, LocallyIntegrableOn g U →
      Integrable fun x => ψ x • g x u := fun g hg =>
    integrable_smul_of_tsupport hψ1.continuous hψc hψs (fun x hx => by
      obtain ⟨t, ht, hi'⟩ := hg x hx
      exact ⟨t, ht, (ContinuousLinearMap.apply ℝ ℂ u).integrable_comp hi'⟩)
  simp_rw [smul_sub, ContinuousLinearMap.sub_apply, smul_sub]
  rw [integral_sub (hI _ hf₁) (hI _ hf₂), integral_sub (hJ _ hg₁) (hJ _ hg₂),
    h₁ ψ hψ hψc hψs u, h₂ ψ hψ hψc hψs u]
  ring

variable {ch : ScatChart}

/-- `conjGrad` is additive in `(v, Dv)` (difference form). -/
theorem conjGrad_sub (F : ℝ) (v₁ v₂ : E3 → Vec3C) (D₁ D₂ : Fin 3 → E3 → E3 →L[ℝ] ℂ)
    (j : Fin 3) (z : E3) :
    conjGrad ch F (v₁ - v₂) (D₁ - D₂) j z = conjGrad ch F v₁ D₁ j z - conjGrad ch F v₂ D₂ j z := by
  ext u
  simp only [conjGrad, Pi.sub_apply, PiLp.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_sub]
  ring

/-- `wdsF` is additive in `(v, Dv)` (difference form). -/
theorem wdsF_sub (F : ℝ) (v₁ v₂ : E3 → Vec3C) (D₁ D₂ : Fin 3 → E3 → E3 →L[ℝ] ℂ) (z : E3) :
    wdsF ch F (v₁ - v₂) (D₁ - D₂) z = wdsF ch F v₁ D₁ z - wdsF ch F v₂ D₂ z := by
  ext k
  simp only [wdsF, wdsym, toSym6, conjGrad_sub, PiLp.smul_apply, PiLp.sub_apply,
    ContinuousLinearMap.sub_apply, Pi.sub_apply, smul_eq_mul, smul_sub, Finset.sum_sub_distrib,
    mul_sub]
  ring

/-! ## GlueCaps -/

/-- **GlueCaps.** On an open preconnected overlap `U ⊆ region` carrying a `C²` coframe, two weak
fields with `wdsF v₁ = wdsF v₂` a.e. on `U` that agree a.e. on a nonempty open `W ⊆ U` agree a.e.
on `U` (#1691's unique continuation for the difference). -/
theorem glueCaps_wdsF {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} {U W : Set E3} {F : ℝ}
    {v₁ v₂ : E3 → Vec3C} {D₁ D₂ : Fin 3 → E3 → E3 →L[ℝ] ℂ}
    (hU : IsOpen U) (hUr : U ⊆ ch.region) (hθc : ∀ i, ContDiffOn ℝ 2 (fun z => θ z i) U)
    (hθ : IsCoframe ch θ U) (hUc : IsPreconnected U)
    (hv₁ : ∀ j, LocallyIntegrableOn (fun z => v₁ z j) U)
    (hv₂ : ∀ j, LocallyIntegrableOn (fun z => v₂ z j) U)
    (hD₁ : ∀ j, LocallyIntegrableOn (D₁ j) U) (hD₂ : ∀ j, LocallyIntegrableOn (D₂ j) U)
    (hvD₁ : ∀ j, HasWeakGradOn (fun z => v₁ z j) (D₁ j) U)
    (hvD₂ : ∀ j, HasWeakGradOn (fun z => v₂ z j) (D₂ j) U)
    (heq : ∀ᵐ z ∂volume.restrict U, wdsF ch F v₁ D₁ z = wdsF ch F v₂ D₂ z)
    (hWo : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty)
    (hW : ∀ᵐ z ∂volume.restrict W, v₁ z = v₂ z) :
    ∀ᵐ z ∂volume.restrict U, v₁ z = v₂ z := by
  have h := wdsF_uniqueContinuation (F := F) (v := v₁ - v₂) (Dv := D₁ - D₂) (hU := hU)
    (hUr := hUr) (hθc := hθc) (hv := fun j => (hv₁ j).sub (hv₂ j))
    (hD := fun j => (hD₁ j).sub (hD₂ j))
    (hvD := fun j => HasWeakGradOn.sub' (hvD₁ j) (hvD₂ j) (hv₁ j) (hv₂ j) (hD₁ j) (hD₂ j))
    hθ hUc (heq.mono fun z hz => by rw [wdsF_sub, hz, sub_self]) hWo hWU hWne
    (hW.mono fun z hz => by simp [hz])
  exact h.mono fun z hz => sub_eq_zero.1 (by simpa using hz)

/-! ## The cutoff (R2) -/

/-- The weak gradient of the cut-off component `χ v_j`: `χ Dv_j + ∇χ ⊗ v_j`. -/
def cutGrad (χ : E3 → ℝ) (v : E3 → Vec3C) (Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ) (j : Fin 3) (z : E3) :
    E3 →L[ℝ] ℂ :=
  χ z • Dv j z + (fderiv ℝ χ z).smulRight (v z j)

/-- **Weak product rule for the cutoff** (component by component, `HasWeakGradOn.smul_contDiffOn`). -/
theorem hasWeakGradOn_cutoff {U : Set E3} (hU : IsOpen U) {χ : E3 → ℝ} (hχ : ContDiffOn ℝ 1 χ U)
    {v : E3 → Vec3C} {Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ}
    (hv : ∀ j, LocallyIntegrableOn (fun z => v z j) U) (hD : ∀ j, LocallyIntegrableOn (Dv j) U)
    (hvD : ∀ j, HasWeakGradOn (fun z => v z j) (Dv j) U) (j : Fin 3) :
    HasWeakGradOn (fun z => ((χ z : ℂ) • v z) j) (cutGrad χ v Dv j) U := by
  have h := (hvD j).smul_contDiffOn hU (hv j) (hD j) hχ
  have e : (fun z => ((χ z : ℂ) • v z) j) = fun z => χ z • v z j := by
    funext z; simp [Complex.real_smul]
  rw [e]; exact h

/-- **Where `χ = 1` and `∇χ = 0`, the cut-off field has the same `wdsF`.** -/
theorem wdsF_cutoff_eq (F : ℝ) {χ : E3 → ℝ} {v : E3 → Vec3C} {Dv : Fin 3 → E3 → E3 →L[ℝ] ℂ}
    {z : E3} (h1 : χ z = 1) (h0 : fderiv ℝ χ z = 0) :
    wdsF ch F (fun y => (χ y : ℂ) • v y) (cutGrad χ v Dv) z = wdsF ch F v Dv z := by
  have hv : (fun y => (χ y : ℂ) • v y) z = v z := by simp [h1]
  have hc : ∀ j, conjGrad ch F (fun y => (χ y : ℂ) • v y) (cutGrad χ v Dv) j z =
      conjGrad ch F v Dv j z := fun j => by
    simp [conjGrad, cutGrad, h1, h0]
  have hw : wdsym ch F (fun y => (χ y : ℂ) • v y) (cutGrad χ v Dv) z = wdsym ch F v Dv z := by
    funext i j
    unfold wdsym
    rw [hc i, hc j, hv]
  unfold wdsF
  rw [hw]

end MathlibExt.Analysis.Scattering.GlueCapsWeak3D
