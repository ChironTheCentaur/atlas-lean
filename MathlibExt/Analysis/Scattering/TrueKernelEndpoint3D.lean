/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TrueKernelFlow3D

/-!
# The true kernel at a fixed base point: change of variables (rung 4d0, step 2)

Step 1 (`TrueKernelFlow3D`) writes the normal form as an integral over flow coordinates
`n = (z, λ, θ)` against the invariant measure `μ = ρ · vol` and a curve time `τ`. This module
turns, for each base point `z`, the parameters `q = (λ, θ, τ)` into the endpoint `y = γ_z(λ, θ; τ)`:

* `setLIntegral_eq_image_div`: change of variables in kernel form. If `G` is injective and
  differentiable on `S` with invertible derivative and `ψ` inverts it there, then
  `∫_S w = ∫_{G(S)} w ∘ ψ / |det G' ∘ ψ|` (from Mathlib's
  `lintegral_image_eq_lintegral_abs_det_fderiv_mul`).
* `unpack3`, `measurePreserving_unpack3`: `E3 ≅ ℝ × ℝ × ℝ` preserves Lebesgue measure.
* `lintegral_μ_eq_fiber`: `∫ dμ(n) ∫ dτ Q(n, τ) = ∫ dz ∫ dq ρ(z, q₀, q₁) Q((z, q₀, q₁), q₂)`.
* `endpoint`, `lintegral_μ_eq_endpoint`: with the integrand supported where the endpoint map is
  injective with invertible derivative, the integral is `∫ dz ∫_{y ∈ γ_z(S_z)} K(z, y)` with
  `K(z, y) = ρ · Q / |det ∂γ_z|` at the parameters `ψ_z(y)` that reach `y`.

## Scope

Injectivity, the derivative and its determinant are hypotheses here, per base point. Proving
them near the diagonal (the blow-up `y − z = τ(λ, ω(θ)) + O(τ²)`) is step 3
(`herglotz-d1/t3-a2/PAPER_4d0.md`), whose output is the far decay stated pointwise in the
scattering distance (INTERFACE_4F v6, ruling 3).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016)).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace MathlibExt.Analysis.Scattering.TrueKernelEndpoint3D

open ScatTensorDefs3D TrueKernelFlow3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Coordinates `(q₀, (q₁, q₂))` of a point of `E3`. -/
def unpack3 (q : E3) : ℝ × ℝ × ℝ := (q 0, q 1, q 2)

/-- `unpack3` carries Lebesgue measure on `E3` to Lebesgue measure on `ℝ × ℝ × ℝ`. -/
theorem measurePreserving_unpack3 : MeasurePreserving unpack3 volume volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := volume_preserving_finTwoArrow ℝ
  have := ((MeasurePreserving.id (volume : Measure ℝ)).prod h3).comp (h2.comp h1)
  convert this using 1
  funext q
  simp only [unpack3, MeasurableEquiv.finTwoArrow_apply, Fin.isValue,
    MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero, Function.comp_apply,
    MeasurableEquiv.toLp_symm_apply, Fin.consEquiv_symm_apply, Prod.map_apply, id_eq]
  exact Prod.ext rfl (Prod.ext rfl rfl)

/-- Flow coordinates at a base point: integrating `μ = ρ · vol` over `(λ, θ)` and then `τ` is one
Lebesgue integral over `q = (λ, θ, τ) ∈ E3`. -/
theorem lintegral_μ_eq_fiber {ch : ScatChart} (fam : FlowCurveFamily ch)
    {Q : E3 × ℝ × ℝ → ℝ → ENNReal} (hQ : Measurable fun p : (E3 × ℝ × ℝ) × ℝ => Q p.1 p.2) :
    ∫⁻ n, (∫⁻ τ, Q n τ) ∂fam.μ =
      ∫⁻ z, ∫⁻ q : E3, fam.ρ (z, q 0, q 1) * Q (z, q 0, q 1) (q 2) := by
  set f : E3 × ℝ × ℝ × ℝ → ENNReal := fun p => fam.ρ (p.1, p.2.1, p.2.2.1) *
    Q (p.1, p.2.1, p.2.2.1) p.2.2.2 with hf
  have hfm : Measurable f := (fam.measurable_ρ.comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))).mul
    (hQ.comp ((measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  -- right side: each fibre integral is the iterated `λ, θ, τ` integral
  have hR : ∀ z : E3, ∫⁻ q : E3, fam.ρ (z, q 0, q 1) * Q (z, q 0, q 1) (q 2) =
      ∫⁻ lam, ∫⁻ θ, ∫⁻ τ, f (z, lam, θ, τ) := by
    intro z
    have hz : Measurable fun p : ℝ × ℝ × ℝ => f (z, p) := hfm.comp measurable_prodMk_left
    change ∫⁻ q : E3, f (z, unpack3 q) = _
    rw [measurePreserving_unpack3.lintegral_comp hz,
      Measure.volume_eq_prod, lintegral_prod _ hz.aemeasurable]
    refine lintegral_congr fun lam => ?_
    rw [Measure.volume_eq_prod]
    exact lintegral_prod (fun y : ℝ × ℝ => f (z, lam, y))
      (hz.comp measurable_prodMk_left).aemeasurable
  -- left side
  have hin : Measurable fun n : E3 × ℝ × ℝ => ∫⁻ τ, Q n τ :=
    hQ.lintegral_prod_right'
  rw [FlowCurveFamily.μ, lintegral_withDensity_eq_lintegral_mul _ fam.measurable_ρ hin,
    lintegral_congr hR, Measure.volume_eq_prod,
    lintegral_prod _ (fam.measurable_ρ.mul hin).aemeasurable]
  refine lintegral_congr fun z => ?_
  have hm2 : Measurable fun p : ℝ × ℝ => fam.ρ (z, p) * ∫⁻ τ, Q (z, p) τ :=
    (fam.measurable_ρ.mul hin).comp measurable_prodMk_left
  simp only [Pi.mul_apply]
  rw [Measure.volume_eq_prod,
    lintegral_prod (fun y : ℝ × ℝ => fam.ρ (z, y) * ∫⁻ τ, Q (z, y) τ) hm2.aemeasurable]
  refine lintegral_congr fun lam => lintegral_congr fun θ => ?_
  simp only [hf]
  exact (lintegral_const_mul _ (hQ.comp (measurable_const.prodMk measurable_id))).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Change of variables, kernel form.** If `G` is injective and differentiable on `S` with
invertible derivative, and `ψ` inverts `G` on `S`, then a weight `w` on the parameters becomes the
weight `w ∘ ψ / |det G' ∘ ψ|` on the image. -/
theorem setLIntegral_eq_image_div {S : Set E} (hS : MeasurableSet S) {G ψ : E → E}
    {G' : E → E →L[ℝ] E} (hG' : ∀ q ∈ S, HasFDerivWithinAt G (G' q) S q) (hinj : InjOn G S)
    (hψ : ∀ q ∈ S, ψ (G q) = q) (hdet : ∀ q ∈ S, (G' q).det ≠ 0) (w : E → ENNReal) :
    ∫⁻ q in S, w q ∂μ =
      ∫⁻ y in G '' S, w (ψ y) / ENNReal.ofReal |(G' (ψ y)).det| ∂μ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hS hG' hinj]
  refine setLIntegral_congr_fun hS fun q hq => ?_
  rw [hψ q hq, ENNReal.mul_div_cancel]
  · exact (ENNReal.ofReal_pos.2 (abs_pos.2 (hdet q hq))).ne'
  · exact ENNReal.ofReal_ne_top


/-- The endpoint map at base point `z`: parameters `q = (λ, θ, τ)` go to `γ_z(λ, θ; τ)`. -/
def endpoint {ch : ScatChart} (fam : FlowCurveFamily ch) (z : E3) (q : E3) : E3 :=
  fam.γ z (q 0) (q 1) (q 2)

/-- **Step 2 (change of variables at a fixed base point).** If, for each base point `z`, the
integrand vanishes off a parameter set `S z` on which the endpoint map is injective with
invertible derivative and inverse `ψ z`, then the flow-coordinate integral is a kernel integral
over pairs `(z, y)`: the kernel is `ρ · Q` at the parameters `ψ z y` reaching `y`, divided by the
Jacobian there. -/
theorem lintegral_μ_eq_endpoint {ch : ScatChart} (fam : FlowCurveFamily ch)
    {Q : E3 × ℝ × ℝ → ℝ → ENNReal} (hQ : Measurable fun p : (E3 × ℝ × ℝ) × ℝ => Q p.1 p.2)
    (S : E3 → Set E3) (hS : ∀ z, MeasurableSet (S z)) (ψ : E3 → E3 → E3)
    (G' : E3 → E3 → E3 →L[ℝ] E3)
    (hG' : ∀ z, ∀ q ∈ S z, HasFDerivWithinAt (endpoint fam z) (G' z q) (S z) q)
    (hinj : ∀ z, InjOn (endpoint fam z) (S z))
    (hψ : ∀ z, ∀ q ∈ S z, ψ z (endpoint fam z q) = q)
    (hdet : ∀ z, ∀ q ∈ S z, (G' z q).det ≠ 0)
    (hsupp : ∀ z q, q ∉ S z → Q (z, q 0, q 1) (q 2) = 0) :
    ∫⁻ n, (∫⁻ τ, Q n τ) ∂fam.μ =
      ∫⁻ z, ∫⁻ y in endpoint fam z '' S z,
        fam.ρ (z, ψ z y 0, ψ z y 1) * Q (z, ψ z y 0, ψ z y 1) (ψ z y 2) /
          ENNReal.ofReal |(G' z (ψ z y)).det| := by
  rw [lintegral_μ_eq_fiber fam hQ]
  refine lintegral_congr fun z => ?_
  rw [← setLIntegral_eq_image_div volume (hS z) (hG' z) (hinj z) (hψ z) (hdet z)
    (fun q => fam.ρ (z, q 0, q 1) * Q (z, q 0, q 1) (q 2))]
  rw [← lintegral_indicator (hS z)]
  refine lintegral_congr fun q => ?_
  by_cases hq : q ∈ S z
  · rw [indicator_of_mem hq]
  · rw [indicator_of_notMem hq, hsupp z q hq, mul_zero]

end MathlibExt.Analysis.Scattering.TrueKernelEndpoint3D
