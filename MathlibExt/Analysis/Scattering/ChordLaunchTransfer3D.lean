/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-!
# K1: from the unit-speed launch family to the cap launches (transfer lemmas)

The unit-speed `G`-geodesic launch family has a bounded launch-time density (Liouville); a cap
family in its own speed need not (REVIEW_1789_B D1). The cap launches are reached from the
unit-speed ones by a launch map `L`, and a cap curve is, on its window `[a, b]`, an affine
reparametrisation of the unit-speed curve of `L m` (`σ′ = 1` on `[a, b]`, speed `α`), while the
cap weight vanishes off the window. Three pieces, each stated without the families:

* `map_restrict_absolutelyContinuous`: a launch map that is injective on a measurable launch set
  `S`, differentiable within `S` with invertible derivative, pushes `μ|_S` to a measure `≪ μ`
  (so it carries null sets to null sets backwards);
* `ae_comp_of_map_ac`: an a.e. statement on the unit-speed launches holds at `L m` for a.e. cap
  launch `m`;
* `integral_reparam_eq`: the cap ray integral with weight `W` is `α` times the unit-speed one on
  the image interval `[α a + c, α b + c]` (`symPair (α • v) = α² symPair v`, `dt = dτ / α`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 Sym6 symPair toSym6)

/-- **A local diffeomorphism of launches is absolutely continuous**: pushing `μ|_S` forward by `f`
gives a measure `≪ μ`, when `f` is measurable, injective on the measurable set `S`, and has an
invertible derivative within `S` at every point of `S`. -/
theorem map_restrict_absolutelyContinuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → E} {f' : E → E →L[ℝ] E} {S : Set E} (hS : MeasurableSet S)
    (hfm : Measurable f) (hf' : ∀ x ∈ S, HasFDerivWithinAt f (f' x) S x) (hf : InjOn f S)
    (hdet : ∀ x ∈ S, (f' x).det ≠ 0) : (μ.restrict S).map f ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  rw [Measure.map_apply hfm hN, Measure.restrict_apply (hfm hN)]
  set t := f ⁻¹' N ∩ S
  have ht : MeasurableSet t := (hfm hN).inter hS
  have hts : t ⊆ S := inter_subset_right
  have hf't : ∀ x ∈ t, HasFDerivWithinAt f (f' x) t x := fun x hx => (hf' x (hts hx)).mono hts
  have himg : μ (f '' t) = 0 :=
    measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx.1) hN0
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ ht hf't (hf.mono hts) (fun _ => 1)
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul,
    mul_one, himg] at h
  have hz := (lintegral_eq_zero_iff'
    (aemeasurable_ofReal_abs_det_fderivWithin μ ht hf't)).1 h.symm
  rw [EventuallyEq, ae_restrict_iff' ht] at hz
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hz] with x hx hxt
  have := hx hxt
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, abs_nonpos_iff] at this
  exact hdet x (hts hxt) this

/-- **Transfer of an a.e. statement along a launch map** whose pushforward is `≪` the unit-speed
launch measure. -/
theorem ae_comp_of_map_ac {Λ Λ' : Type*} [MeasurableSpace Λ] [MeasurableSpace Λ']
    {μc : Measure Λ'} {ν : Measure Λ} {L : Λ' → Λ} (hL : Measurable L) (hac : μc.map L ≪ ν)
    {P : Λ → Prop} (hP : ∀ᵐ m ∂ν, P m) : ∀ᵐ m' ∂μc, P (L m') :=
  ae_of_ae_map hL.aemeasurable (hac.ae_le hP)

/-- `symPair (α • v) = α² • symPair v`, read in the pairing. -/
theorem inner_symPair_smul (α : ℝ) (v : E3) (y : Sym6) :
    ⟪symPair (α • v), y⟫_ℂ = ((α ^ 2 : ℝ) : ℂ) * ⟪symPair v, y⟫_ℂ := by
  simp only [symPair, toSym6, PiLp.inner_apply, RCLike.inner_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- **The cap ray integral is `α` times the unit-speed one.** If on `[a, b]` the cap curve is
`cγ t = u (α t + c)` with velocity `cv t = α • v (α t + c)` (`α > 0`), and the weight `W` vanishes
on the cap curve off `[a, b]`, then the integral over all times of the cap integrand is `α` times
the unit-speed integral over `[α a + c, α b + c]`. -/
theorem integral_reparam_eq {W : E3 → ℂ} {g : E3 → Sym6} {u v cγ cv : ℝ → E3} {α c a b : ℝ}
    (hα : 0 < α) (hab : a ≤ b)
    (hcurve : ∀ t ∈ Icc a b, cγ t = u (α * t + c) ∧ cv t = α • v (α * t + c))
    (hW : ∀ t ∉ Icc a b, W (cγ t) = 0) :
    ∫ t, W (cγ t) * ⟪symPair (cv t), g (cγ t)⟫_ℂ =
      (α : ℂ) * ∫ τ in Icc (α * a + c) (α * b + c), W (u τ) * ⟪symPair (v τ), g (u τ)⟫_ℂ := by
  set F : ℝ → ℂ := fun τ => W (u τ) * ⟪symPair (v τ), g (u τ)⟫_ℂ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)
    fun t ht => by simp [hW t ht]]
  have hpt : ∀ t ∈ Icc a b, W (cγ t) * ⟪symPair (cv t), g (cγ t)⟫_ℂ =
      ((α ^ 2 : ℝ) : ℂ) * F (α * t + c) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hcurve t ht
    simp only [F, h1, h2, inner_symPair_smul]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_const_mul]
  have hab' : α * a + c ≤ α * b + c := by nlinarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab',
    intervalIntegral.integral_comp_mul_add F hα.ne' c, Complex.real_smul]
  push_cast
  field_simp
  rfl

/-- **One good speed** (RULING_UNITFAM step 5, the Fubini step). If a property holds for a.e.
thickened launch `(y, s)` with the speed `s` in a set `S` of positive measure, then a.e. `y` has
some good speed `s ∈ S`. -/
theorem ae_exists_speed {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {S : Set ℝ} (hS : MeasurableSet S) (hS0 : volume S ≠ 0) {P : α × ℝ → Prop}
    (hP : ∀ᵐ q ∂μ.prod (volume.restrict S), P q) : ∀ᵐ y ∂μ, ∃ s ∈ S, P (y, s) := by
  filter_upwards [Measure.ae_ae_of_ae_prod hP] with y hy
  have : (ae (volume.restrict S)).NeBot := ae_neBot.2 (by
    rw [Ne, Measure.restrict_eq_zero]; exact hS0)
  obtain ⟨s, hs1, hs2⟩ := (hy.and (ae_restrict_mem hS)).exists
  exact ⟨s, hs2, hs1⟩

/-- **A null set is missed by a.e. chord at a.e. time** (part (i) of nForm's weight, RULING_UNITFAM
Q2): if the pushforward of `ν ⊗ vol|_S` under `(m, t) ↦ γ_m(t)` is `≪ μ`, then for `μ N = 0`,
a.e. launch `m` has `γ_m(t) ∉ N` for a.e. `t ∈ S`. -/
theorem ae_ae_not_mem_of_map_ac {Λ E : Type*} [MeasurableSpace Λ] [MeasurableSpace E]
    {ν : Measure Λ} [SFinite ν] {S : Set ℝ} {μ : Measure E} {Φ : Λ × ℝ → E}
    (hΦ : Measurable Φ) (hac : (ν.prod (volume.restrict S)).map Φ ≪ μ) {N : Set E}
    (hN : μ N = 0) : ∀ᵐ m ∂ν, ∀ᵐ t ∂(volume.restrict S), Φ (m, t) ∉ N := by
  have h : ∀ᵐ q ∂(ν.prod (volume.restrict S)), Φ q ∉ N :=
    ae_of_ae_map hΦ.aemeasurable (hac.ae_le (measure_eq_zero_iff_ae_notMem.1 hN))
  exact Measure.ae_ae_of_ae_prod h

/-- **The weight swap (nForm link 11).** Along a curve `γ`, if the integrand `h` vanishes at a.e.
time where `γ` is in exactly one of `A`, `B` (by (i)-(iii): `g = 0` on `Ω_σ` and off `M`, and the
chord meets `ball R \ Ω_σ` only inside the cap region), then the `A`-weighted and the `B`-weighted
integrals agree. Used with `A` = the cap region (`CurveFamily.BF`) and `B` = `ball R`
(ChordNull). -/
theorem integral_indicator_swap {E W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure ℝ} {A B : Set E} {γ : ℝ → E} {h : ℝ → W}
    (hAB : ∀ᵐ t ∂μ, γ t ∈ symmDiff A B → h t = 0) :
    ∫ t, A.indicator (fun _ => (1 : ℝ)) (γ t) • h t ∂μ =
      ∫ t, B.indicator (fun _ => (1 : ℝ)) (γ t) • h t ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [hAB] with t ht
  by_cases hA : γ t ∈ A <;> by_cases hB : γ t ∈ B
  · simp [hA, hB]
  · simp [hA, hB, ht (Or.inl ⟨hA, hB⟩)]
  · simp [hA, hB, ht (Or.inr ⟨hB, hA⟩)]
  · simp [hA, hB]

end MathlibExt.Analysis.Scattering.ChordLaunchTransfer3D
