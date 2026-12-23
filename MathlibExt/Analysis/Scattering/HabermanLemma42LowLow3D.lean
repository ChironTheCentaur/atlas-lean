/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma42Low3D

/-!
# Haberman's Lemma 4.2 on `ℝ³`: the low–low term (AH81, rung 4b-3b onward)

PARTIAL. On top of `HabermanLemma42Low3D` (rung 4b-3a, same namespace).

* `habTrans ν k Φ f x = ∫ k(t) f(x - Φ t) dν(t)`: translation averages (convolutions, line averages
  and their compositions);
* `integral_habTrans_mul`: duality, `∫ (habTrans f) w = ∫ f (x ↦ ∫ k(t) w(x + Φ t) dν(t))`;
* `integral_kernel_fourierInv`: `∫ k(t) 𝓕⁻ γ (y + Φ t) dν(t) = 𝓕⁻ (M γ) y` with
  `M ξ = ∫ k(t) 𝐞(⟨ξ, Φ t⟩) dν(t)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Real FourierTransform ComplexConjugate
open scoped ENNReal SchwartzMap Convolution

local notation "R3" => EuclideanSpace ℝ (Fin 3)

instance habHolder3_32 : ENNReal.HolderTriple (3 : ℝ≥0∞) (3 / 2) 1 := by
  rw [ENNReal.holderTriple_iff]
  have h3 : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h32 : (3 / 2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 / 3) := by
    rw [ENNReal.inv_div (by simp) (by simp), ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h3, h32, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- Hölder with exponents `(3, 3/2)`. -/
theorem lintegral_mul_le_three {f g : R3 → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ≤ eLpNorm f 3 volume * eLpNorm g (3 / 2) volume := by
  calc ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ = eLpNorm (f • g) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hf.smul hg)]
        simp [eNorm_mul]
    _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm hf hg

/-- The translation average `x ↦ ∫ k(t) f(x - Φ t) dν(t)`. -/
def habTrans {T : Type*} [MeasurableSpace T] (ν : Measure T) (k : T → ℂ) (Φ : T → R3)
    (f : R3 → ℂ) (x : R3) : ℂ :=
  ∫ t, k t * f (x - Φ t) ∂ν

theorem lintegral_comp_sub_mul_le {f w : R3 → ℂ} (hf : Measurable f) (hw : Measurable w) (c : R3) :
    ∫⁻ x, ‖f (x - c)‖ₑ * ‖w x‖ₑ ≤ eLpNorm f 3 volume * eLpNorm w (3 / 2) volume := by
  have e : eLpNorm (fun x => f (x - c)) 3 volume = eLpNorm f 3 volume :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_sub_right volume c)
  rw [← e]
  exact lintegral_mul_le_three (hf.comp (measurable_id.sub_const c)).aestronglyMeasurable
    hw.aestronglyMeasurable

theorem lintegral_mul_comp_add_le {f w : R3 → ℂ} (hf : Measurable f) (hw : Measurable w) (c : R3) :
    ∫⁻ y, ‖f y‖ₑ * ‖w (y + c)‖ₑ ≤ eLpNorm f 3 volume * eLpNorm w (3 / 2) volume := by
  have e : eLpNorm (fun y => w (y + c)) (3 / 2) volume = eLpNorm w (3 / 2) volume :=
    eLpNorm_comp_measurePreserving hw.aestronglyMeasurable (measurePreserving_add_right volume c)
  rw [← e]
  exact lintegral_mul_le_three hf.aestronglyMeasurable
    (hw.comp (measurable_id.add_const c)).aestronglyMeasurable

theorem integrable_prod_adjoint {T : Type*} [MeasurableSpace T] {ν : Measure T} [SigmaFinite ν]
    {k : T → ℂ} (hk : Integrable k ν) {Φ : T → R3} (hΦ : Measurable Φ) {f : R3 → ℂ}
    (hf : Measurable f) (hf3 : eLpNorm f 3 volume ≠ ⊤) {w : R3 → ℂ} (hwm : Measurable w)
    (hw : eLpNorm w (3 / 2) volume ≠ ⊤) :
    Integrable (Function.uncurry fun t y => k t * f y * w (y + Φ t)) (ν.prod volume) := by
  set C := eLpNorm f 3 volume * eLpNorm w (3 / 2) volume
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top hf3 hw
  have hkfin : ∫⁻ t, ‖k t‖ₑ ∂ν ≠ ⊤ := hk.2.ne
  have hm : AEStronglyMeasurable (fun p : T × R3 => k p.1 * f p.2 * w (p.2 + Φ p.1))
      (ν.prod volume) :=
    have h1 : AEStronglyMeasurable (fun p : T × R3 => k p.1) (ν.prod volume) :=
      hk.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : Measurable (fun p : T × R3 => f p.2) := hf.comp measurable_snd
    have h3 : Measurable (fun p : T × R3 => w (p.2 + Φ p.1)) :=
      hwm.comp (measurable_snd.add (hΦ.comp measurable_fst))
    (h1.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  show ∫⁻ p : T × R3, ‖k p.1 * f p.2 * w (p.2 + Φ p.1)‖ₑ ∂(ν.prod volume) < ⊤
  rw [lintegral_prod _ hm.aemeasurable.eNorm]
  calc ∫⁻ t, ∫⁻ y, ‖k t * f y * w (y + Φ t)‖ₑ ∂volume ∂ν
      = ∫⁻ t, ‖k t‖ₑ * (∫⁻ y, ‖f y‖ₑ * ‖w (y + Φ t)‖ₑ) ∂ν := by
        congr 1; ext t
        simp_rw [eNorm_mul, mul_assoc]
        rw [lintegral_const_mul' _ _ eNorm_ne_top]
    _ ≤ ∫⁻ t, ‖k t‖ₑ * C ∂ν :=
        lintegral_mono fun t => mul_le_mul' le_rfl (lintegral_mul_comp_add_le hf hwm _)
    _ < ⊤ := by
        rw [lintegral_mul_const' _ _ hC]
        exact ENNReal.mul_lt_top hkfin.lt_top hC.lt_top

/-- **Duality for translation averages.** -/
theorem integral_habTrans_mul {T : Type*} [MeasurableSpace T] {ν : Measure T} [SigmaFinite ν]
    {k : T → ℂ} (hk : Integrable k ν) {Φ : T → R3} (hΦ : Measurable Φ) {f : R3 → ℂ}
    (hf : Measurable f) (hf3 : eLpNorm f 3 volume ≠ ⊤) {w : R3 → ℂ} (hwm : Measurable w)
    (hw : eLpNorm w (3 / 2) volume ≠ ⊤) :
    ∫ x, habTrans ν k Φ f x * w x = ∫ y, f y * ∫ t, k t * w (y + Φ t) ∂ν := by
  set C := eLpNorm f 3 volume * eLpNorm w (3 / 2) volume
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top hf3 hw
  have hkfin : ∫⁻ t, ‖k t‖ₑ ∂ν ≠ ⊤ := hk.2.ne
  have I1 : Integrable (Function.uncurry fun t x => k t * f (x - Φ t) * w x) (ν.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : T × R3 => k p.1 * f (p.2 - Φ p.1) * w p.2)
        (ν.prod volume) :=
      have h1 : AEStronglyMeasurable (fun p : T × R3 => k p.1) (ν.prod volume) :=
        hk.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have h2 : Measurable (fun p : T × R3 => f (p.2 - Φ p.1)) :=
        hf.comp (measurable_snd.sub (hΦ.comp measurable_fst))
      have h3 : Measurable (fun p : T × R3 => w p.2) := hwm.comp measurable_snd
      (h1.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable
    refine ⟨hm, ?_⟩
    show ∫⁻ p : T × R3, ‖k p.1 * f (p.2 - Φ p.1) * w p.2‖ₑ ∂(ν.prod volume) < ⊤
    rw [lintegral_prod _ hm.aemeasurable.eNorm]
    calc ∫⁻ t, ∫⁻ x, ‖k t * f (x - Φ t) * w x‖ₑ ∂volume ∂ν
        = ∫⁻ t, ‖k t‖ₑ * (∫⁻ x, ‖f (x - Φ t)‖ₑ * ‖w x‖ₑ) ∂ν := by
          congr 1; ext t
          simp_rw [eNorm_mul, mul_assoc]
          rw [lintegral_const_mul' _ _ eNorm_ne_top]
      _ ≤ ∫⁻ t, ‖k t‖ₑ * C ∂ν :=
          lintegral_mono fun t => mul_le_mul' le_rfl (lintegral_comp_sub_mul_le hf hwm _)
      _ < ⊤ := by
          rw [lintegral_mul_const' _ _ hC]
          exact ENNReal.mul_lt_top hkfin.lt_top hC.lt_top
  have I2 := integrable_prod_adjoint hk hΦ hf hf3 hwm hw
  calc ∫ x, habTrans ν k Φ f x * w x
      = ∫ x, ∫ t, k t * f (x - Φ t) * w x ∂ν := by
        congr 1; ext x
        rw [habTrans, ← integral_mul_const]
    _ = ∫ t, ∫ x, k t * f (x - Φ t) * w x ∂volume ∂ν :=
        (integral_integral_swap I1).symm
    _ = ∫ t, ∫ y, k t * f y * w (y + Φ t) ∂volume ∂ν := by
        congr 1; ext t
        rw [← integral_add_right_eq_self (fun x => k t * f (x - Φ t) * w x) (Φ t)]
        simp only [add_sub_cancel_right]
    _ = ∫ y, ∫ t, k t * f y * w (y + Φ t) ∂ν := integral_integral_swap I2
    _ = ∫ y, f y * ∫ t, k t * w (y + Φ t) ∂ν := by
        congr 1; ext y
        rw [← integral_const_mul]
        congr 1; ext t; ring

/-- The adjoint kernel applied to a Fourier integral is a Fourier multiplier. -/
theorem integral_kernel_fourierInv {T : Type*} [MeasurableSpace T] {ν : Measure T} [SigmaFinite ν]
    {k : T → ℂ} (hk : Integrable k ν) {Φ : T → R3} (hΦ : Measurable Φ) {γ : R3 → ℂ}
    (hγ : Integrable γ) (y : R3) :
    ∫ t, k t * 𝓕⁻ γ (y + Φ t) ∂ν =
      𝓕⁻ (fun ξ => (∫ t, k t * (𝐞 (inner ℝ ξ (Φ t)) : ℂ) ∂ν) * γ ξ) y := by
  have hint : Integrable (fun p : T × R3 =>
      (𝐞 (inner ℝ p.2 y) : ℂ) * ((𝐞 (inner ℝ p.2 (Φ p.1)) : ℂ) * (k p.1 * γ p.2)))
      (ν.prod volume) := by
    refine (hk.mul_prod hγ).mono ?_ (Filter.Eventually.of_forall fun p => by simp)
    have h1 : Measurable (fun p : T × R3 =>
        (𝐞 (inner ℝ p.2 y) : ℂ) * (𝐞 (inner ℝ p.2 (Φ p.1)) : ℂ)) := by
      have he : Continuous (fun r : ℝ => (𝐞 r : ℂ)) := by
        have := Real.continuous_fourierChar; fun_prop
      have i1 : Measurable (fun p : T × R3 => inner ℝ p.2 y) := continuous_inner.measurable2 measurable_snd measurable_const
      have i2 : Measurable (fun p : T × R3 => inner ℝ p.2 (Φ p.1)) :=
        continuous_inner.measurable2 measurable_snd (hΦ.comp measurable_fst)
      exact (he.measurable.comp i1).mul (he.measurable.comp i2)
    have h2 : AEStronglyMeasurable (fun p : T × R3 => k p.1 * γ p.2) (ν.prod volume) :=
      (hk.mul_prod hγ).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : T × R3 =>
        (𝐞 (inner ℝ p.2 y) : ℂ) * (𝐞 (inner ℝ p.2 (Φ p.1)) : ℂ) * (k p.1 * γ p.2)) (ν.prod volume) :=
      h1.aestronglyMeasurable.mul h2
    exact h3.congr (Filter.Eventually.of_forall fun p => mul_assoc _ _ _)
  calc ∫ t, k t * 𝓕⁻ γ (y + Φ t) ∂ν
      = ∫ t, ∫ ξ, (𝐞 (inner ℝ ξ y) : ℂ) * ((𝐞 (inner ℝ ξ (Φ t)) : ℂ) * (k t * γ ξ)) ∂volume ∂ν := by
        congr 1; ext t
        rw [Real.fourierInv_eq, ← integral_const_mul]
        congr 1; ext ξ
        rw [inner_add_right, AddChar.map_add_eq_mul, Circle.smul_def, smul_eq_mul, Circle.coe_mul]
        ring
    _ = ∫ ξ, ∫ t, (𝐞 (inner ℝ ξ y) : ℂ) * ((𝐞 (inner ℝ ξ (Φ t)) : ℂ) * (k t * γ ξ)) ∂ν :=
        integral_integral_swap (f := fun t ξ =>
          (𝐞 (inner ℝ ξ y) : ℂ) * ((𝐞 (inner ℝ ξ (Φ t)) : ℂ) * (k t * γ ξ))) hint
    _ = _ := by
        rw [Real.fourierInv_eq]
        congr 1; ext ξ
        rw [Circle.smul_def, smul_eq_mul, integral_const_mul, ← integral_mul_const]
        congr 1; congr 1; ext t; ring

/-! ### The kernels of `T^j_{λ,ν}` -/

/-- The real bump on `ℝ`: `1` on `[-1, 1]`, support `(-2, 2)`. -/
def habBump1R : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump on `ℝ` as a Schwartz function. -/
def habPsi : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => ((habBump1R x : ℝ) : ℂ))
    (habBump1R.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp habBump1R.contDiff)

theorem habPsi_apply (r : ℝ) : habPsi r = ((habBump1R r : ℝ) : ℂ) := rfl

theorem habPsi_eq_one {r : ℝ} (h : |r| ≤ 1) : habPsi r = 1 := by
  rw [habPsi_apply, habBump1R.one_of_mem_closedBall (by simpa [habBump1R] using h)]
  simp

/-- The line-average kernel `h = 𝓕 ψ`, so that `∫ h(s) 𝐞(s r) ds = ψ(r)`. -/
def habH : 𝓢(ℝ, ℂ) := 𝓕 habPsi

theorem integral_habH_mul (r : ℝ) : ∫ s, habH s * (𝐞 (s * r) : ℂ) = habPsi r := by
  have h0 : (𝓕⁻ (𝓕 habPsi : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) = habPsi :=
    FourierTransform.fourierInv_fourier_eq habPsi
  have h := congrArg (fun g : 𝓢(ℝ, ℂ) => g r) h0
  rw [← h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  congr 1; ext s
  have : inner ℝ s r = s * r := by simp [mul_comm]
  rw [Circle.smul_def, smul_eq_mul, mul_comm, habH, this]

/-- `g_j = 𝓕 𝓕 (∂_j habKer)`, so that `𝓕⁻ g_j = 𝓕 (∂_j habKer) = 2πi ξ_j habBump`. -/
def habG (j : Fin 3) : 𝓢(R3, ℂ) := 𝓕 (𝓕 (habBernKer (habE j)))

/-- The derivative kernel at scale `ε`: `x ↦ ε³ g_j(ε x)`. -/
def habLKer (ε : ℝ) (j : Fin 3) (x : R3) : ℂ := ((ε ^ 3 : ℝ) : ℂ) * habG j (ε • x)

/-- Its adjoint multiplier: `𝓕⁻ (habLKer ε j) ξ = 2πi ⟨ξ/ε, e_j⟩ habBump(ξ/ε)`. -/
theorem fourierInv_habLKer {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (ξ : R3) :
    𝓕⁻ (habLKer ε j) ξ =
      (2 * π * Complex.I) * (inner ℝ (ε⁻¹ • ξ) (habE j) : ℝ) * habBump (ε⁻¹ • ξ) := by
  rw [Real.fourierInv_eq_fourier_neg]
  unfold habLKer
  rw [fourier_dilate _ hε]
  have hc : ((ε ^ 3 : ℝ) : ℂ) * ((ε ^ 3)⁻¹ : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
  rw [hc, one_mul, smul_neg, ← Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe,
    habG, FourierTransform.fourierInv_fourier_eq, SchwartzMap.fourier_coe, fourier_habBernKer]

theorem integrable_habLKer {ε : ℝ} (hε : 0 < ε) (j : Fin 3) : Integrable (habLKer ε j) :=
  integrable_dilate _ hε (habG j).integrable

theorem continuous_habLKer (ε : ℝ) (j : Fin 3) : Continuous (habLKer ε j) := by
  unfold habLKer
  have := (habG j).continuous
  fun_prop

theorem eLpNorm_habLKer {ε : ℝ} (hε : 0 < ε) (j : Fin 3) :
    eLpNorm (habLKer ε j) 1 volume = eLpNorm (habG j : R3 → ℂ) 1 volume := by
  unfold habLKer
  rw [eLpNorm_one_dilate _ hε (habG j).continuous.measurable]
  have e : ‖((ε ^ 3 : ℝ) : ℂ)‖ₑ * ENNReal.ofReal (ε ^ 3)⁻¹ = 1 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [e, one_mul]

/-- The dyadic derivative kernel `λ⁻¹ ∂_j (K_λ - K_{λ/2})` (in multiplier form). -/
def habDKer (lam : ℝ) (j : Fin 3) (x : R3) : ℂ := habLKer lam j x - (1 / 2 : ℂ) * habLKer (lam / 2) j x

/-- The product kernel `(t, s) ↦ k(t) h(s)` on `ℝ³ × ℝ`. -/
def habOpKer (k : R3 → ℂ) (h : ℝ → ℂ) (p : R3 × ℝ) : ℂ := k p.1 * h p.2

/-- The translation `(t, s) ↦ t + s ω`. -/
def habOpShift (ω : R3) (p : R3 × ℝ) : R3 := p.1 + p.2 • ω

theorem measurable_habOpShift (ω : R3) : Measurable (habOpShift ω) := by
  unfold habOpShift; fun_prop

theorem integrable_habOpKer {k : R3 → ℂ} {h : ℝ → ℂ} (hk : Integrable k) (hh : Integrable h) :
    Integrable (habOpKer k h) (volume.prod volume) :=
  hk.mul_prod hh

/-- The adjoint multiplier of the product kernel. -/
theorem integral_habOpKer_mul (k : R3 → ℂ) (h : ℝ → ℂ) (ω ξ : R3) :
    ∫ p, habOpKer k h p * (𝐞 (inner ℝ ξ (habOpShift ω p)) : ℂ) ∂(volume.prod volume) =
      𝓕⁻ k ξ * ∫ s, h s * (𝐞 (s * inner ℝ ξ ω) : ℂ) := by
  have e : ∀ p : R3 × ℝ, habOpKer k h p * (𝐞 (inner ℝ ξ (habOpShift ω p)) : ℂ) =
      ((𝐞 (inner ℝ p.1 ξ) : ℂ) * k p.1) * (h p.2 * (𝐞 (p.2 * inner ℝ ξ ω) : ℂ)) := by
    intro p
    simp only [habOpKer, habOpShift, inner_add_right, inner_smul_right, AddChar.map_add_eq_mul,
      Circle.coe_mul, real_inner_comm ξ p.1, mul_comm p.2]
    ring
  calc ∫ p, habOpKer k h p * (𝐞 (inner ℝ ξ (habOpShift ω p)) : ℂ) ∂(volume.prod volume)
      = ∫ p : R3 × ℝ, (fun t => (𝐞 (inner ℝ t ξ) : ℂ) * k t) p.1 *
          (fun s => h s * (𝐞 (s * inner ℝ ξ ω) : ℂ)) p.2 ∂(volume.prod volume) := by
        congr 1; ext p; exact e p
    _ = _ := by
        refine (integral_prod_mul (μ := volume) (ν := volume)
          (fun t => (𝐞 (inner ℝ t ξ) : ℂ) * k t) (fun s => h s * (𝐞 (s * inner ℝ ξ ω) : ℂ))).trans ?_
        rw [Real.fourierInv_eq]
        congr 1

/-! ### The operators `T^j_{λ,ν}` and their adjoint multipliers -/

/-- The derivative multiplier at scale `ε`: `2πi ⟨ξ/ε, e_j⟩ habBump(ξ/ε)`. -/
def habLMul (ε : ℝ) (j : Fin 3) (ξ : R3) : ℂ :=
  (2 * π * Complex.I) * (inner ℝ (ε⁻¹ • ξ) (habE j) : ℝ) * habBump (ε⁻¹ • ξ)

/-- The dyadic derivative multiplier `habLMul λ - ½ habLMul (λ/2)`, supported in `λ/2 ≤ |ξ| ≤ 2λ`. -/
def habTMul (lam : ℝ) (j : Fin 3) (ξ : R3) : ℂ := habLMul lam j ξ - (1 / 2 : ℂ) * habLMul (lam / 2) j ξ

theorem fourierInv_const_mul (c : ℂ) (g : R3 → ℂ) (ξ : R3) :
    𝓕⁻ (fun x => c * g x) ξ = c * 𝓕⁻ g ξ := by
  simp only [Real.fourierInv_eq, ← integral_const_mul, Circle.smul_def, smul_eq_mul]
  congr 1; ext x; ring

theorem fourierInv_habDKer {lam : ℝ} (hlam : 0 < lam) (j : Fin 3) (ξ : R3) :
    𝓕⁻ (habDKer lam j) ξ = habTMul lam j ξ := by
  have e : habDKer lam j = habLKer lam j + fun x => (-(1 / 2 : ℂ)) * habLKer (lam / 2) j x := by
    ext x; simp [habDKer, sub_eq_add_neg]
  rw [e, fourierInv_add_of_integrable (integrable_habLKer hlam j)
    ((integrable_habLKer (by positivity) j).const_mul _)]
  simp only [Pi.add_apply, fourierInv_const_mul, fourierInv_habLKer hlam,
    fourierInv_habLKer (half_pos hlam), habTMul, habLMul]
  ring

theorem integrable_habDKer {lam : ℝ} (hlam : 0 < lam) (j : Fin 3) : Integrable (habDKer lam j) :=
  (integrable_habLKer hlam j).sub ((integrable_habLKer (half_pos hlam) j).const_mul _)

theorem continuous_habDKer (lam : ℝ) (j : Fin 3) : Continuous (habDKer lam j) := by
  unfold habDKer
  have := continuous_habLKer lam j
  have := continuous_habLKer (lam / 2) j
  fun_prop

/-- The dyadic scale `λ_k = τ / 2^k`. -/
def habLam (τ : ℝ) (k : ℕ) : ℝ := τ / 2 ^ k

theorem habLam_pos {τ : ℝ} (hτ : 0 < τ) (k : ℕ) : 0 < habLam τ k := by
  unfold habLam; positivity

theorem habLam_succ (τ : ℝ) (k : ℕ) : habLam τ (k + 1) = habLam τ k / 2 := by
  unfold habLam; rw [pow_succ]; ring

/-- The direction of the line average: `ν_m⁻¹ e₁` with `ν_m = habLev τ m`. -/
def habDir (τ : ℝ) (F : HabFrame) (m : ℕ) : R3 := (habLev τ m)⁻¹ • F.e1

/-- **The operator `T^j_{λ_k,ν_m}`** of Lemma 4.2:
`T f (x) = ∫∫ κ(t) h(s) f(x - t - s ν⁻¹ e₁) dt ds`, the convolution with the dyadic derivative
kernel `κ = λ⁻¹ ∂_j (K_λ - K_{λ/2})` composed with the line average along `e₁` at scale `ν`.
Its adjoint multiplier is `habTMul λ j ξ · ψ(⟨ξ, e₁⟩/ν)` (`habAdj_T`). -/
def habT (τ : ℝ) (F : HabFrame) (k m : ℕ) (j : Fin 3) (f : R3 → ℂ) : R3 → ℂ :=
  habTrans (volume.prod volume) (habOpKer (habDKer (habLam τ k) j) habH)
    (habOpShift (habDir τ F m)) f

/-- The remainder operator: as `habT`, with the low-pass derivative kernel `habLKer λ_N`. -/
def habTR (τ : ℝ) (F : HabFrame) (N m : ℕ) (j : Fin 3) (f : R3 → ℂ) : R3 → ℂ :=
  habTrans (volume.prod volume) (habOpKer (habLKer (habLam τ N) j) habH)
    (habOpShift (habDir τ F m)) f

theorem aestronglyMeasurable_habTrans {T : Type*} [MeasurableSpace T] {ν : Measure T}
    [SigmaFinite ν] {k : T → ℂ} (hk : AEStronglyMeasurable k ν) {Φ : T → R3} (hΦ : Measurable Φ)
    {f : R3 → ℂ} (hf : Measurable f) : AEStronglyMeasurable (habTrans ν k Φ f) volume := by
  have h1 : AEStronglyMeasurable (fun q : R3 × T => k q.2) (volume.prod ν) :=
    hk.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have h2 : Measurable (fun q : R3 × T => f (q.1 - Φ q.2)) :=
    hf.comp (measurable_fst.sub (hΦ.comp measurable_snd))
  exact (h1.mul h2.aestronglyMeasurable).integral_prod_right'

/-- **Adjoint pieces.** For an integrable kernel `k` on `ℝ³`, the Fourier multiplier
`𝓕⁻ k(ξ) ψ(⟨ξ, ω⟩)` applied to `γ` is the adjoint of the translation average with kernel `k ⊗ h`. -/
theorem habAdj {k : R3 → ℂ} (hk : Integrable k) (ω : R3) {f : R3 → ℂ} (hf : Measurable f)
    (hf3 : eLpNorm f 3 volume ≠ ⊤) {γ : R3 → ℂ} (hγ : Integrable γ)
    (hw : eLpNorm (𝓕⁻ γ) (3 / 2) volume ≠ ⊤) :
    Integrable (fun y => f y * 𝓕⁻ (fun ξ => 𝓕⁻ k ξ * habPsi (inner ℝ ξ ω) * γ ξ) y) ∧
    ∫ y, f y * 𝓕⁻ (fun ξ => 𝓕⁻ k ξ * habPsi (inner ℝ ξ ω) * γ ξ) y =
      ∫ x, habTrans (volume.prod volume) (habOpKer k habH) (habOpShift ω) f x * 𝓕⁻ γ x := by
  have hK := integrable_habOpKer hk habH.integrable
  have hΦ := measurable_habOpShift ω
  have hwm : Measurable (𝓕⁻ γ) := (continuous_fourierInv_of_integrable hγ).measurable
  have hA : ∀ y, ∫ p, habOpKer k habH p * 𝓕⁻ γ (y + habOpShift ω p) ∂(volume.prod volume) =
      𝓕⁻ (fun ξ => 𝓕⁻ k ξ * habPsi (inner ℝ ξ ω) * γ ξ) y := by
    intro y
    rw [integral_kernel_fourierInv hK hΦ hγ]
    refine congrArg (fun g : R3 → ℂ => 𝓕⁻ g y) (funext fun ξ => ?_)
    rw [integral_habOpKer_mul, integral_habH_mul]
  constructor
  · have I2 := (integrable_prod_adjoint hK hΦ hf hf3 hwm hw).integral_prod_right
    refine I2.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [← hA, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only; ring
  · rw [integral_habTrans_mul hK hΦ hf hf3 hwm hw]
    congr 1; ext y
    rw [hA]

/-- `‖∫ f · 𝓕⁻ (𝓕⁻ k ψ γ)‖ ≤ ‖habTrans f‖₃ ‖𝓕⁻ γ‖_{3/2}`. -/
theorem habAdj_le {k : R3 → ℂ} (hk : Integrable k) (ω : R3) {f : R3 → ℂ} (hf : Measurable f)
    (hf3 : eLpNorm f 3 volume ≠ ⊤) {γ : R3 → ℂ} (hγ : Integrable γ)
    (hw : eLpNorm (𝓕⁻ γ) (3 / 2) volume ≠ ⊤) :
    ‖∫ y, f y * 𝓕⁻ (fun ξ => 𝓕⁻ k ξ * habPsi (inner ℝ ξ ω) * γ ξ) y‖ₑ ≤
      eLpNorm (habTrans (volume.prod volume) (habOpKer k habH) (habOpShift ω) f) 3 volume *
        eLpNorm (𝓕⁻ γ) (3 / 2) volume := by
  rw [(habAdj hk ω hf hf3 hγ hw).2]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp_rw [eNorm_mul]
  exact lintegral_mul_le_three (aestronglyMeasurable_habTrans
    (integrable_habOpKer hk habH.integrable).1 (measurable_habOpShift ω) hf)
    (continuous_fourierInv_of_integrable hγ).aestronglyMeasurable

theorem lintegral_habOpKer {k : R3 → ℂ} {h : ℝ → ℂ} (hk : Measurable k) (hh : Measurable h) :
    ∫⁻ p, ‖habOpKer k h p‖ₑ ∂(volume.prod volume) = (∫⁻ t, ‖k t‖ₑ) * ∫⁻ s, ‖h s‖ₑ := by
  simp only [habOpKer, eNorm_mul]
  exact lintegral_prod_mul hk.eNorm.aemeasurable hh.eNorm.aemeasurable

/-- `L^p` bound (`1 ≤ p < ∞`) for the product-kernel translation averages, uniform in `ω`. -/
theorem eLpNorm_habTrans_opKer_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : R3 → ℂ}
    (hk : Measurable k) (ω : R3) {f : R3 → ℂ} (hf : Measurable f) :
    eLpNorm (habTrans (volume.prod volume) (habOpKer k habH) (habOpShift ω) f) p volume ≤
      (∫⁻ t, ‖k t‖ₑ) * (∫⁻ s, ‖habH s‖ₑ) * eLpNorm f p volume := by
  have hm : Measurable (habOpKer k habH) := by
    unfold habOpKer; have := habH.continuous.measurable; fun_prop
  have := eLpNorm_integral_translate_le (ν := volume.prod volume) hp1 hp hm
    (measurable_habOpShift ω) hf
  rwa [lintegral_habOpKer hk habH.continuous.measurable] at this

/-- `L^p` bound for `T^j_{λ,ν}`, uniform in `τ, F, k, m`: `‖T f‖_p ≤ ‖κ‖₁ ‖h‖₁ ‖f‖_p`. -/
theorem eLpNorm_habT_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (τ : ℝ) (F : HabFrame) (k m : ℕ)
    (j : Fin 3) {f : R3 → ℂ} (hf : Measurable f) :
    eLpNorm (habT τ F k m j f) p volume ≤
      (∫⁻ t, ‖habDKer (habLam τ k) j t‖ₑ) * (∫⁻ s, ‖habH s‖ₑ) * eLpNorm f p volume :=
  eLpNorm_habTrans_opKer_le hp1 hp (continuous_habDKer _ j).measurable _ hf

/-- **The multiplier of `T`.** On Fourier integrals of integrable `G`,
`T (𝓕⁻ G) = 𝓕⁻ (ξ ↦ habTMul λ j (-ξ) ψ(-⟨ξ, e₁⟩/ν) G ξ)`; `habTMul λ j` is supported in
`λ/2 ≤ ‖ξ‖ ≤ 2λ` and `ψ = habPsi` in `[-2, 2]`. -/
theorem habT_fourierInv {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k m : ℕ) (j : Fin 3) {G : R3 → ℂ}
    (hG : Integrable G) (x : R3) :
    habT τ F k m j (𝓕⁻ G) x =
      𝓕⁻ (fun ξ => habTMul (habLam τ k) j (-ξ) * habPsi (inner ℝ (-ξ) (habDir τ F m)) * G ξ) x := by
  have hK := integrable_habOpKer (integrable_habDKer (habLam_pos hτ k) j) habH.integrable
  have hΦ : Measurable (fun p => -habOpShift (habDir τ F m) p) := (measurable_habOpShift _).neg
  have := integral_kernel_fourierInv hK hΦ hG x
  simp only [← sub_eq_add_neg] at this
  rw [habT, habTrans, this]
  refine congrArg (fun g : R3 → ℂ => 𝓕⁻ g x) (funext fun ξ => ?_)
  have e : ∀ p, (𝐞 (inner ℝ ξ (-habOpShift (habDir τ F m) p)) : ℂ) =
      𝐞 (inner ℝ (-ξ) (habOpShift (habDir τ F m) p)) := fun p => by
    rw [inner_neg_right, inner_neg_left]
  simp_rw [e]
  rw [integral_habOpKer_mul, integral_habH_mul, fourierInv_habDKer (habLam_pos hτ k)]

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
