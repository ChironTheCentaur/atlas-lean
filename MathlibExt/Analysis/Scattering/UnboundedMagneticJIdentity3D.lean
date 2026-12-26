/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D

/-!
# The `J` identity (Theorem A, MS6c-1)

`J(r, U) = U(e₁+ie₂)·Ĥ(rUe₃)` (MS7's `habJ`, Mathlib's `𝓕`) is written exactly through the Step 0
integral of a CGO pair, a remainder and a smoothing error (Haberman H:l.1160-1197, term I):

`J = (∫_B stepZero(u₁,u₂) − ∫_B stepZero(f₁,f₂)) / (−2iτ) − ∫ g (f₁f₂ − e^{−iφ}E)
      − ∫ (g − gₛ)(e^{−iφ} − 1) E`,

with `g = U(e₁+ie₂)·H`, `E(x) = e^{−2πi⟨x, rUe₃⟩}`, `gₛ` any smooth compactly supported function and
`φ = cauchyPhase (U(e₁+ie₂)) gₛ`. The smoothing error is where `Hs ≈ H` enters;
Eskin–Ralston (MS6-K) removes the phase from the smooth part. No estimate is made here (MS6c-2).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

open MeasureTheory Metric
open scoped InnerProductSpace FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D

/-- The Fourier kernel at `k = r U e₃`: `E(x) = e^{−2πi⟨x, k⟩}`. -/
def jKer (r : ℝ) (U : Rot) (x : R3) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * ⟪x, r • rotU U (bv 2)⟫_ℝ) * Complex.I)

/-- `g = U(e₁+ie₂)·H`. -/
def jDot (U : Rot) (H : Fin 3 → R3 → ℂ) (x : R3) : ℂ := ∑ j, rotFrameZ U j * H j x

theorem norm_jKer (r : ℝ) (U : Rot) (x : R3) : ‖jKer r U x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_jKer (r : ℝ) (U : Rot) : Continuous (jKer r U) := by
  unfold jKer; fun_prop

/-- `J` as one integral: `Σⱼ ζ̂ⱼ 𝓕Hⱼ(k) = ∫ g E`. -/
theorem habJ_eq_integral (U : Rot) (r : ℝ) {H : Fin 3 → R3 → ℂ} (hH : ∀ j, Integrable (H j)) :
    habJ (fun j => 𝓕 (H j)) r U = ∫ x, jDot U H x * jKer r U x := by
  have hi : ∀ j, Integrable fun x => rotFrameZ U j * (jKer r U x * H j x) := fun j =>
    ((hH j).bdd_mul (continuous_jKer r U).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (norm_jKer r U x).le)).const_mul _
  simp only [habJ, Real.fourier_eq', smul_eq_mul, jDot, jKer, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; ring)
  · refine (hi j).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [jKer]; ring

/-- Eskin–Ralston (MS6-K) with the kernel `jKer`. -/
theorem integral_jKer_phase (U : Rot) (r : ℝ) {g : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) :
    ∫ x, g x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g x) * jKer r U x =
      ∫ x, g x * jKer r U x := by
  have hk : ∀ x : R3, jKer r U x =
      Complex.exp (Complex.I * ∑ j, (((-2 * Real.pi * r) • rotU U (bv 2)) j : ℂ) * (x j : ℂ)) := by
    intro x
    simp only [jKer, inner_smul_right, PiLp.smul_apply, smul_eq_mul]
    rw [real_inner_eq_sum, mul_comm Complex.I]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hk]
  exact integral_mul_exp_neg_I_cauchyPhase_rot U _ hg hgc

/-- The phase is bounded: `‖e^{−iφ}‖ ≤ K`. -/
theorem exists_norm_exp_phase_le (U : Rot) {g : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) :
    ∃ K : ℝ, ∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g x)‖ ≤ K := by
  obtain ⟨ρ, hρ⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
  obtain ⟨C, -, hC⟩ := exists_norm_cauchyPhase_le ρ
  refine ⟨Real.exp (C * M), fun x => ?_⟩
  have hgz : ∀ x, ρ < ‖x‖ → g x = 0 := fun x hx => by
    by_contra h
    have := hρ (subset_tsupport _ h)
    simp only [mem_closedBall, dist_zero_right] at this
    linarith
  have h1 := hC (rotFrameZ U) (isUnitCR_rotFrameZ U) g M hg.continuous hgz hM x
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr (le_trans ?_ h1)
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, neg_neg]
  exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

/-- **Smoothing step.** For `g` integrable and `gₛ` smooth with compact support,
`∫ g E = ∫ g e^{−iφ} E − ∫ (g − gₛ)(e^{−iφ} − 1) E`, `φ = cauchyPhase ζ̂ gₛ`. -/
theorem integral_jKer_smooth (U : Rot) (r : ℝ) {g gs : R3 → ℂ} (hgi : Integrable g)
    (hs : ContDiff ℝ (⊤ : ℕ∞) gs) (hsc : HasCompactSupport gs) :
    ∫ x, g x * jKer r U x =
      (∫ x, g x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) -
        ∫ x, (g x - gs x) * (Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) - 1) *
          jKer r U x := by
  obtain ⟨K, hK⟩ := exists_norm_exp_phase_le U hs hsc
  set e : R3 → ℂ := fun x => Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) with he
  have hec : Continuous e := by
    have := (contDiff_cauchyPhase (isUnitCR_rotFrameZ U) hs hsc).continuous
    rw [he]; fun_prop
  have hsi : Integrable gs := hs.continuous.integrable_of_hasCompactSupport hsc
  have hk := (continuous_jKer r U).aestronglyMeasurable (μ := volume)
  have hkb : ∀ᵐ x ∂(volume : Measure R3), ‖jKer r U x‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x => (norm_jKer r U x).le
  have hint : ∀ {f : R3 → ℂ}, Integrable f →
      Integrable (fun x => f x * e x * jKer r U x) ∧ Integrable (fun x => f x * jKer r U x) :=
    fun {f} hf => ⟨((hf.mul_bdd hec.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => hK x)).mul_bdd hk hkb),
      hf.mul_bdd hk hkb⟩
  have hER := integral_jKer_phase U r hs hsc
  have hsplit : (fun x => (g x - gs x) * (e x - 1) * jKer r U x) =
      fun x => (g x * e x * jKer r U x - g x * jKer r U x) -
        (gs x * e x * jKer r U x - gs x * jKer r U x) := by
    funext x; ring
  have h1 : ∫ x, ((g x * e x * jKer r U x - g x * jKer r U x) -
      (gs x * e x * jKer r U x - gs x * jKer r U x)) =
      ((∫ x, g x * e x * jKer r U x) - ∫ x, g x * jKer r U x) -
        ((∫ x, gs x * e x * jKer r U x) - ∫ x, gs x * jKer r U x) := by
    rw [integral_sub (f := fun x => g x * e x * jKer r U x - g x * jKer r U x)
      (g := fun x => gs x * e x * jKer r U x - gs x * jKer r U x)
      ((hint hgi).1.sub (hint hgi).2) ((hint hsi).1.sub (hint hsi).2),
      integral_sub (hint hgi).1 (hint hgi).2, integral_sub (hint hsi).1 (hint hsi).2]
  rw [hsplit, h1]
  simp only [he] at hER ⊢
  rw [hER]
  ring

/-- `H = A₁ − A₂` as complex functions. -/
def potDiff (P₁ P₂ : MagPot) (j : Fin 3) (x : R3) : ℂ := (P₁.A j x : ℂ) - P₂.A j x

/-- **MS6c-1: the `J` identity.** For a CGO pair `u₁ = e^{x·ζ}f₁`, `u₂ = e^{−x·ζ}f₂` at
`ζ = τU(e₁+ie₂)`, `H = A₁ − A₂` integrable and zero off `B`, and `gₛ` smooth with compact support,
`J(r,U) = (∫_B stepZero(u₁,u₂) − ∫_B stepZero(f₁,f₂))/(−2iτ) − ∫_B g (f₁f₂ − e^{−iφ}E)
  − ∫ (g − gₛ)(e^{−iφ} − 1)E`, `g = U(e₁+ie₂)·H`, `φ = cauchyPhase ζ̂ gₛ`. -/
theorem habJ_identity (P₁ P₂ : MagPot) {τ : ℝ} (hτ : τ ≠ 0) (U : Rot) (r : ℝ)
    {f₁ f₂ gs : R3 → ℂ} {Df₁ Df₂ : Fin 3 → R3 → ℂ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) gs) (hsc : HasCompactSupport gs)
    (hH : ∀ j, Integrable (potDiff P₁ P₂ j))
    (hHB : ∀ j x, x ∉ ball (0 : R3) 1 → potDiff P₁ P₂ j x = 0)
    (hm : Integrable (fun x => jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x)) μB)
    (hf : Integrable (stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂) μB) :
    habJ (fun j => 𝓕 (potDiff P₁ P₂ j)) r U =
      ((∫ x, stepZeroIntegrand P₁ P₂ (cgoU τ (rotHabFrame U) f₁) (cgoG τ (rotHabFrame U) f₁ Df₁)
          (cgoU τ (rotHabFrame U).neg f₂) (cgoG τ (rotHabFrame U).neg f₂ Df₂) x ∂μB) -
        ∫ x, stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB) / (-2 * Complex.I * τ) -
      (∫ x, jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x -
          Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) ∂μB) -
      ∫ x, (jDot U (potDiff P₁ P₂) x - gs x) *
          (Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) - 1) * jKer r U x := by
  set g := jDot U (potDiff P₁ P₂) with hg
  set e : R3 → ℂ := fun x => Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) with he
  have hgi : Integrable g := by
    rw [hg]; unfold jDot
    exact integrable_finsetSum _ fun j _ => (hH j).const_mul _
  have hg0 : ∀ x, x ∉ ball (0 : R3) 1 → g x = 0 := fun x hx => by
    simp only [hg, jDot, hHB _ x hx, mul_zero, Finset.sum_const_zero]
  obtain ⟨K, hK⟩ := exists_norm_exp_phase_le U hs hsc
  have hec : Continuous e := by
    have := (contDiff_cauchyPhase (isUnitCR_rotFrameZ U) hs hsc).continuous
    rw [he]; fun_prop
  have hgeE : Integrable (fun x => g x * e x * jKer r U x) :=
    (hgi.mul_bdd hec.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hK x)).mul_bdd
      (continuous_jKer r U).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (norm_jKer r U x).le)
  -- Step 0 on the pair, integrated over `B`
  have h0 : (∫ x, stepZeroIntegrand P₁ P₂ (cgoU τ (rotHabFrame U) f₁)
      (cgoG τ (rotHabFrame U) f₁ Df₁) (cgoU τ (rotHabFrame U).neg f₂)
      (cgoG τ (rotHabFrame U).neg f₂ Df₂) x ∂μB) =
      -2 * Complex.I * τ * (∫ x, g x * (f₁ x * f₂ x) ∂μB) +
        ∫ x, stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB := by
    have hpt : ∀ x, stepZeroIntegrand P₁ P₂ (cgoU τ (rotHabFrame U) f₁)
        (cgoG τ (rotHabFrame U) f₁ Df₁) (cgoU τ (rotHabFrame U).neg f₂)
        (cgoG τ (rotHabFrame U).neg f₂ Df₂) x =
        -2 * Complex.I * τ * g x * (f₁ x * f₂ x) + stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x := by
      intro x; rw [stepZero_cgo_rot]; rfl
    simp only [hpt]
    rw [integral_add (f := fun x => -2 * Complex.I * τ * g x * (f₁ x * f₂ x))
      (by simpa [mul_assoc] using hm.const_mul (-2 * Complex.I * τ)) hf, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [hg]; ring)
  -- `∫ g e E` over `B` and over `ℝ³`
  have hBall : ∫ x, g x * e x * jKer r U x ∂μB = ∫ x, g x * e x * jKer r U x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hg0 x hx, zero_mul, zero_mul]
  have hrem : ∫ x, g x * (f₁ x * f₂ x - e x * jKer r U x) ∂μB =
      (∫ x, g x * (f₁ x * f₂ x) ∂μB) - ∫ x, g x * e x * jKer r U x ∂μB := by
    rw [← integral_sub hm hgeE.integrableOn]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; ring)
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  rw [habJ_eq_integral U r hH, integral_jKer_smooth U r hgi hs hsc, h0, hrem, hBall]
  simp only [he]
  field_simp
  ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
