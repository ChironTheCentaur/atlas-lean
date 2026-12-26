/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma42Low3D

/-!
# Haberman's Lemma 4.2 on `ℝ³`: the low–low term (AH81, rung 4b-3)

On top of `HabermanLemma42Low3D` (rung 4b-3a, same namespace). Main result:

* `habLemma42_low`: for `β < 17/24` there is `C < ∞` such that for every `τ > 0`, every frame `F`
  of `ζ` with its negative partner `G` (`IsNegFrame F G`), every measurable `a ∈ L³(ℝ³, ℝ³)` and
  all Schwartz `u, v`: if every averaged multiplier `T_{k,m,j} a_j` (`habT`) satisfies
  `(λ_k/τ)^β max(1, (λ_k/ν_m)^{1/3}) ‖T_{k,m,j} a_j‖₃ ≤ S`, then
  `|∫ habLL| ≤ C S ‖u‖_{X^{1/2}_ζ} ‖v‖_{X^{1/2}_{-ζ}}`.

Route (Haberman 2015, proof of Lemma 4.2, `n = 3`):

* `habTrans`, `integral_habTrans_mul`, `integral_kernel_fourierInv`: translation averages and
  their duality; `habT` is `T_{k,m,j}` (a difference of Littlewood–Paley derivatives at scale
  `λ_k = τ/2^k` composed with a line average in direction `e₁` at scale `ν_m`);
* `habShellPair_le`: the multiplier `2πi ξ_j` is the telescoping sum of `λ_k` times the
  multipliers of `T_{k,m,j}` on `{‖ξ‖ ≤ τ, |⟨ξ, e₁⟩| ≤ ν_m}`, then duality and Hölder `(3, 3/2)`;
* `habPairTerm_le`: one pair of modulation shells, through the Fourier product rule
  (`fourierInv_mul_add_eq`);
* `habLLj_le_of_pairs`: the low region is the shells plus a tail whose `L²` mass tends to zero;
* `habPairs_le`: all shell pairs at one scale by Lemma 4.1 in both orders;
* `habLLj_le`, `habLemma42_low`: the geometric sum over `k`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Real FourierTransform ComplexConjugate LineDeriv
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
  change ∫⁻ p : T × R3, ‖k p.1 * f p.2 * w (p.2 + Φ p.1)‖ₑ ∂(ν.prod volume) < ⊤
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
    change ∫⁻ p : T × R3, ‖k p.1 * f (p.2 - Φ p.1) * w p.2‖ₑ ∂(ν.prod volume) < ⊤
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
      have i1 : Measurable (fun p : T × R3 => inner ℝ p.2 y) :=
        continuous_inner.measurable2 measurable_snd measurable_const
      have i2 : Measurable (fun p : T × R3 => inner ℝ p.2 (Φ p.1)) :=
        continuous_inner.measurable2 measurable_snd (hΦ.comp measurable_fst)
      exact (he.measurable.comp i1).mul (he.measurable.comp i2)
    have h2 : AEStronglyMeasurable (fun p : T × R3 => k p.1 * γ p.2) (ν.prod volume) :=
      (hk.mul_prod hγ).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : T × R3 =>
        (𝐞 (inner ℝ p.2 y) : ℂ) * (𝐞 (inner ℝ p.2 (Φ p.1)) : ℂ) * (k p.1 * γ p.2))
          (ν.prod volume) :=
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
def habDKer (lam : ℝ) (j : Fin 3) (x : R3) : ℂ :=
  habLKer lam j x - (1 / 2 : ℂ) * habLKer (lam / 2) j x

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
          (fun t => (𝐞 (inner ℝ t ξ) : ℂ) * k t)
            (fun s => h s * (𝐞 (s * inner ℝ ξ ω) : ℂ))).trans ?_
        rw [Real.fourierInv_eq]
        congr 1

/-! ### The operators `T^j_{λ,ν}` and their adjoint multipliers -/

/-- The derivative multiplier at scale `ε`: `2πi ⟨ξ/ε, e_j⟩ habBump(ξ/ε)`. -/
def habLMul (ε : ℝ) (j : Fin 3) (ξ : R3) : ℂ :=
  (2 * π * Complex.I) * (inner ℝ (ε⁻¹ • ξ) (habE j) : ℝ) * habBump (ε⁻¹ • ξ)

/-- The dyadic derivative multiplier `habLMul λ - ½ habLMul (λ/2)`, supported in
`λ/2 ≤ |ξ| ≤ 2λ`. -/
def habTMul (lam : ℝ) (j : Fin 3) (ξ : R3) : ℂ :=
  habLMul lam j ξ - (1 / 2 : ℂ) * habLMul (lam / 2) j ξ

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

/-! ### One pair of shells: the telescoping in `λ` -/

theorem norm_habBump_le (ξ : R3) : ‖habBump ξ‖ ≤ 1 := by
  rw [habBump_apply, Complex.norm_real, Real.norm_of_nonneg habBumpR.nonneg]
  exact habBumpR.le_one

theorem habBump_eq_zero {ξ : R3} (h : 2 ≤ ‖ξ‖) : habBump ξ = 0 := by
  rw [habBump_apply, habBumpR.zero_of_le_dist (by simpa [habBumpR] using h)]
  simp

theorem norm_habPsi_le (r : ℝ) : ‖habPsi r‖ ≤ 1 := by
  rw [habPsi_apply, Complex.norm_real, Real.norm_of_nonneg habBump1R.nonneg]
  exact habBump1R.le_one

theorem norm_habLMul_le (ε : ℝ) (j : Fin 3) (ξ : R3) : ‖habLMul ε j ξ‖ ≤ 4 * π := by
  unfold habLMul
  by_cases h : 2 ≤ ‖ε⁻¹ • ξ‖
  · rw [habBump_eq_zero h, mul_zero, norm_zero]; positivity
  · push Not at h
    have hi : |inner ℝ (ε⁻¹ • ξ) (habE j)| ≤ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_habE, mul_one]; exact h.le
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      simp [abs_of_pos Real.pi_pos]
    rw [h2]
    have := norm_habBump_le (ε⁻¹ • ξ)
    have hp := Real.pi_pos
    calc 2 * π * |inner ℝ (ε⁻¹ • ξ) (habE j)| * ‖habBump (ε⁻¹ • ξ)‖ ≤ 2 * π * 2 * 1 := by
          gcongr
      _ = 4 * π := by ring

theorem fourierInv_habLKer_eq {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (ξ : R3) :
    𝓕⁻ (habLKer ε j) ξ = habLMul ε j ξ :=
  fourierInv_habLKer hε j ξ

theorem continuous_habLMul (ε : ℝ) (j : Fin 3) : Continuous (habLMul ε j) := by
  unfold habLMul
  have := habBump.continuous
  fun_prop

/-- `2πi ⟨ξ, e_j⟩`, the symbol of `∂_j`. -/
def habEta (j : Fin 3) (ξ : R3) : ℂ := (2 * π * Complex.I) * (inner ℝ ξ (habE j) : ℝ)

theorem mul_habLMul {ε : ℝ} (hε : ε ≠ 0) (j : Fin 3) (ξ : R3) :
    (ε : ℂ) * habLMul ε j ξ = habEta j ξ * habBump (ε⁻¹ • ξ) := by
  unfold habLMul habEta
  rw [real_inner_smul_left]
  have : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  push_cast
  field_simp

/-- The telescoping identity behind the dyadic decomposition: with `ψ = 1` and `‖ξ‖ ≤ τ` on the
support of `γ`, `η_j γ = Σ_{k<N} λ_k 𝓕⁻κ_k ψ γ + λ_N 𝓕⁻(habLKer λ_N) ψ γ`. -/
theorem habEta_mul_eq_sum {τ : ℝ} (hτ : 0 < τ) (ω : R3) (j : Fin 3) {γ : R3 → ℂ}
    (hsupp : ∀ ξ, γ ξ ≠ 0 → ‖ξ‖ ≤ τ ∧ habPsi (inner ℝ ξ ω) = 1) (N : ℕ) (ξ : R3) :
    habEta j ξ * γ ξ =
      ∑ k ∈ Finset.range N, (habLam τ k : ℂ) *
          (𝓕⁻ (habDKer (habLam τ k) j) ξ * habPsi (inner ℝ ξ ω) * γ ξ) +
        (habLam τ N : ℂ) * (𝓕⁻ (habLKer (habLam τ N) j) ξ * habPsi (inner ℝ ξ ω) * γ ξ) := by
  by_cases h0 : γ ξ = 0
  · simp [h0]
  obtain ⟨hξ, hψ⟩ := hsupp ξ h0
  simp_rw [fourierInv_habDKer (habLam_pos hτ _), fourierInv_habLKer_eq (habLam_pos hτ _),
      hψ, mul_one]
  have e1 : ∀ k, (habLam τ k : ℂ) * (habTMul (habLam τ k) j ξ * γ ξ) =
      (habEta j ξ * habBump ((habLam τ k)⁻¹ • ξ) - habEta j ξ * habBump ((habLam τ (k + 1))⁻¹ • ξ))
        * γ ξ := by
    intro k
    have h1 := mul_habLMul (habLam_pos hτ k).ne' j ξ
    have h2 := mul_habLMul (habLam_pos hτ (k + 1)).ne' j ξ
    rw [habLam_succ] at h2
    unfold habTMul
    rw [habLam_succ, ← h1, ← h2]
    push_cast; ring
  have e2 : (habLam τ N : ℂ) * (habLMul (habLam τ N) j ξ * γ ξ) =
      habEta j ξ * habBump ((habLam τ N)⁻¹ • ξ) * γ ξ := by
    rw [← mul_assoc, mul_habLMul (habLam_pos hτ N).ne']
  simp_rw [e1, e2, ← Finset.sum_mul]
  rw [Finset.sum_range_sub' (fun k => habEta j ξ * habBump ((habLam τ k)⁻¹ • ξ)), ← add_mul]
  have hb : habBump ((habLam τ 0)⁻¹ • ξ) = 1 := by
    apply habBump_eq_one
    rw [norm_smul, norm_inv, habLam, pow_zero, div_one, Real.norm_of_nonneg hτ.le]
    exact inv_mul_le_one_of_le₀ hξ hτ.le
  rw [hb, mul_one]; ring

theorem norm_habTMul_le (lam : ℝ) (j : Fin 3) (ξ : R3) : ‖habTMul lam j ξ‖ ≤ 6 * π := by
  unfold habTMul
  have h1 := norm_habLMul_le lam j ξ
  have h2 := norm_habLMul_le (lam / 2) j ξ
  calc ‖habLMul lam j ξ - 1 / 2 * habLMul (lam / 2) j ξ‖
      ≤ ‖habLMul lam j ξ‖ + ‖(1 / 2 : ℂ)‖ * ‖habLMul (lam / 2) j ξ‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
    _ ≤ 4 * π + 1 / 2 * (4 * π) := by
        gcongr
        · simp
    _ = 6 * π := by ring

/-- Integrability of a multiplier piece `m(ξ) ψ(⟨ξ, ω⟩) γ(ξ)` with `m` continuous and bounded. -/
theorem integrable_mulPiece {m : R3 → ℂ} (hm : Continuous m) {c : ℝ} (hc : ∀ ξ, ‖m ξ‖ ≤ c)
    (ω : R3) {γ : R3 → ℂ} (hγ : Integrable γ) :
    Integrable (fun ξ => m ξ * habPsi (inner ℝ ξ ω) * γ ξ) := by
  refine hγ.bdd_mul (c := c * 1) ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · have := habPsi.continuous
    exact (hm.mul (this.comp (continuous_id.inner continuous_const))).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul (hc ξ) (norm_habPsi_le _) (norm_nonneg _) ((norm_nonneg _).trans (hc ξ))

/-- **One pair of shells** (steps 3d–3e). If `γ` is integrable, `𝓕⁻ γ ∈ L^{3/2}`, and `γ` lives in
`‖ξ‖ ≤ τ`, `|⟨ξ, e₁⟩| ≤ ν_m`, then for `f ∈ L³`,
`|∫ f 𝓕⁻(η_j γ)| ≤ Σ_k λ_k ‖T^j_{λ_k,ν_m} f‖₃ ‖𝓕⁻ γ‖_{3/2}`. -/
theorem habShellPair_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (m : ℕ) (j : Fin 3) {f : R3 → ℂ}
    (hf : Measurable f) (hf3 : eLpNorm f 3 volume ≠ ⊤) {γ : R3 → ℂ} (hγ : Integrable γ)
    (hw : eLpNorm (𝓕⁻ γ) (3 / 2) volume ≠ ⊤)
    (hsupp : ∀ ξ, γ ξ ≠ 0 → ‖ξ‖ ≤ τ ∧ |inner ℝ ξ F.e1| ≤ habLev τ m) :
    ‖∫ y, f y * 𝓕⁻ (fun ξ => habEta j ξ * γ ξ) y‖ₑ ≤
      ∑' k, ENNReal.ofReal (habLam τ k) * eLpNorm (habT τ F k m j f) 3 volume *
        eLpNorm (𝓕⁻ γ) (3 / 2) volume := by
  set ω := habDir τ F m
  set W := eLpNorm (𝓕⁻ γ) (3 / 2) volume
  have hν := habLev_pos hτ m
  have hsupp' : ∀ ξ, γ ξ ≠ 0 → ‖ξ‖ ≤ τ ∧ habPsi (inner ℝ ξ ω) = 1 := by
    intro ξ hξ
    refine ⟨(hsupp ξ hξ).1, habPsi_eq_one ?_⟩
    simp only [ω, habDir]
    rw [inner_smul_right, abs_mul, abs_inv, abs_of_pos hν]
    exact inv_mul_le_one_of_le₀ (hsupp ξ hξ).2 hν.le
  set P : ℕ → R3 → ℂ := fun k ξ =>
    𝓕⁻ (habDKer (habLam τ k) j) ξ * habPsi (inner ℝ ξ ω) * γ ξ
  set R : ℕ → R3 → ℂ := fun N ξ =>
    𝓕⁻ (habLKer (habLam τ N) j) ξ * habPsi (inner ℝ ξ ω) * γ ξ
  have hP : ∀ k, Integrable (P k) := fun k => by
    have e : P k = fun ξ => habTMul (habLam τ k) j ξ * habPsi (inner ℝ ξ ω) * γ ξ := by
      ext ξ; simp only [P, fourierInv_habDKer (habLam_pos hτ k)]
    rw [e]
    refine integrable_mulPiece ?_ (norm_habTMul_le _ j) ω hγ
    unfold habTMul; have := continuous_habLMul (habLam τ k) j
    have := continuous_habLMul (habLam τ k / 2) j; fun_prop
  have hR : ∀ N, Integrable (R N) := fun N => by
    have e : R N = fun ξ => habLMul (habLam τ N) j ξ * habPsi (inner ℝ ξ ω) * γ ξ := by
      ext ξ; simp only [R, fourierInv_habLKer_eq (habLam_pos hτ N)]
    rw [e]
    exact integrable_mulPiece (continuous_habLMul _ j) (norm_habLMul_le _ j) ω hγ
  have hPa : ∀ k, Integrable (fun y => f y * 𝓕⁻ (P k) y) := fun k =>
    (habAdj (integrable_habDKer (habLam_pos hτ k) j) ω hf hf3 hγ hw).1
  have hRa : ∀ N, Integrable (fun y => f y * 𝓕⁻ (R N) y) := fun N =>
    (habAdj (integrable_habLKer (habLam_pos hτ N) j) ω hf hf3 hγ hw).1
  set C0 : ℝ≥0∞ := (∫⁻ t, ‖(habG j : R3 → ℂ) t‖ₑ) * ∫⁻ s, ‖habH s‖ₑ
  have hC0 : C0 ≠ ⊤ := ENNReal.mul_ne_top (habG j).integrable.2.ne habH.integrable.2.ne
  have key : ∀ N, ‖∫ y, f y * 𝓕⁻ (fun ξ => habEta j ξ * γ ξ) y‖ₑ ≤
      (∑ k ∈ Finset.range N, ENNReal.ofReal (habLam τ k) * eLpNorm (habT τ F k m j f) 3 volume * W)
        + ENNReal.ofReal (habLam τ N) * (C0 * eLpNorm f 3 volume * W) := by
    intro N
    have hfun : (fun ξ => habEta j ξ * γ ξ) =
        (∑ k ∈ Finset.range N, fun ξ => (habLam τ k : ℂ) * P k ξ) +
          fun ξ => (habLam τ N : ℂ) * R N ξ := by
      ext ξ
      rw [Pi.add_apply, Finset.sum_apply]
      exact habEta_mul_eq_sum hτ ω j hsupp' N ξ
    have hint : ∀ k ∈ Finset.range N, Integrable (fun ξ => (habLam τ k : ℂ) * P k ξ) :=
      fun k _ => (hP k).const_mul _
    have hF : ∀ y, 𝓕⁻ (fun ξ => habEta j ξ * γ ξ) y =
        ∑ k ∈ Finset.range N, (habLam τ k : ℂ) * 𝓕⁻ (P k) y + (habLam τ N : ℂ) * 𝓕⁻ (R N) y := by
      intro y
      rw [hfun, fourierInv_add_of_integrable (integrable_finsetSum' _ hint) ((hR N).const_mul _),
        fourierInv_finset_sum _ _ hint, Pi.add_apply, Finset.sum_apply, fourierInv_const_mul]
      simp only [fourierInv_const_mul]
    have hI : ∫ y, f y * 𝓕⁻ (fun ξ => habEta j ξ * γ ξ) y =
        (∑ k ∈ Finset.range N, (habLam τ k : ℂ) * (∫ y, f y * 𝓕⁻ (P k) y)) +
          (habLam τ N : ℂ) * ∫ y, f y * 𝓕⁻ (R N) y := by
      have hPa' : ∀ k ∈ Finset.range N,
          Integrable (fun y => (habLam τ k : ℂ) * (f y * 𝓕⁻ (P k) y)) :=
        fun k _ => (hPa k).const_mul _
      calc ∫ y, f y * 𝓕⁻ (fun ξ => habEta j ξ * γ ξ) y
          = ∫ y, (∑ k ∈ Finset.range N, (habLam τ k : ℂ) * (f y * 𝓕⁻ (P k) y)) +
              (habLam τ N : ℂ) * (f y * 𝓕⁻ (R N) y) := by
            congr 1; ext y
            rw [hF, mul_add, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun k _ => by ring
            · ring
        _ = (∑ k ∈ Finset.range N, ∫ y, (habLam τ k : ℂ) * (f y * 𝓕⁻ (P k) y)) +
              ∫ y, (habLam τ N : ℂ) * (f y * 𝓕⁻ (R N) y) := by
            rw [integral_add (integrable_finsetSum _ hPa') ((hRa N).const_mul _),
              integral_finsetSum _ hPa']
        _ = _ := by simp_rw [integral_const_mul]
    have hk : ∀ k, ‖∫ y, f y * 𝓕⁻ (P k) y‖ₑ ≤ eLpNorm (habT τ F k m j f) 3 volume * W :=
      fun k => habAdj_le (integrable_habDKer (habLam_pos hτ k) j) ω hf hf3 hγ hw
    have hr : ‖∫ y, f y * 𝓕⁻ (R N) y‖ₑ ≤ C0 * eLpNorm f 3 volume * W := by
      refine (habAdj_le (integrable_habLKer (habLam_pos hτ N) j) ω hf hf3 hγ hw).trans ?_
      refine mul_le_mul' ?_ le_rfl
      refine (eLpNorm_habTrans_opKer_le (by norm_num) (by norm_num)
        (continuous_habLKer _ j).measurable ω hf).trans (le_of_eq ?_)
      have := eLpNorm_habLKer (habLam_pos hτ N) j
      rw [eLpNorm_one_eq_lintegral_eNorm (continuous_habLKer _ j).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm (habG j).continuous.aestronglyMeasurable] at this
      rw [this]
    have hlam : ∀ k, ‖(habLam τ k : ℂ)‖ₑ = ENNReal.ofReal (habLam τ k) := fun k => by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (habLam_pos hτ k).le]
    rw [hI]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [eNorm_mul, hlam, mul_assoc]
      exact mul_le_mul' le_rfl (hk k)
    · rw [eNorm_mul, hlam]
      exact mul_le_mul' le_rfl hr
  set S := ∑' k, ENNReal.ofReal (habLam τ k) * eLpNorm (habT τ F k m j f) 3 volume * W
  have hD : C0 * eLpNorm f 3 volume * W ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hC0 hf3) hw
  have hlim : Filter.Tendsto
      (fun N => S + ENNReal.ofReal (habLam τ N) * (C0 * eLpNorm f 3 volume * W))
      Filter.atTop (nhds (S + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h0 : Filter.Tendsto (fun N => habLam τ N) Filter.atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul τ
      rw [mul_zero] at this
      refine this.congr fun N => ?_
      simp [habLam, div_eq_mul_inv, inv_pow]
    have h1 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h0) (Or.inr hD)
    simpa using h1
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun N => (key N).trans ?_)
  exact add_le_add (Summable.sum_le_tsum _ (fun _ _ => zero_le) CompleteLattice.summable) le_rfl

/-! ### Products of two Fourier integrals: product rule and support -/

theorem habEta_add (j : Fin 3) (ξ η : R3) : habEta j (ξ + η) = habEta j ξ + habEta j η := by
  unfold habEta; rw [inner_add_left]; push_cast; ring

/-- **Product rule on the Fourier side.** For integrable `α, β` with `η_j α, η_j β` integrable,
`𝓕⁻α · 𝓕⁻(η_j β) + 𝓕⁻β · 𝓕⁻(η_j α) = 𝓕⁻ (η_j · (α ⋆ β))`. -/
theorem fourierInv_mul_add_eq {α β : R3 → ℂ} (j : Fin 3) (hα : Integrable α) (hβ : Integrable β)
    (hα' : Integrable (fun ξ => habEta j ξ * α ξ)) (hβ' : Integrable (fun ξ => habEta j ξ * β ξ))
    (x : R3) :
    𝓕⁻ α x * 𝓕⁻ (fun ξ => habEta j ξ * β ξ) x + 𝓕⁻ β x * 𝓕⁻ (fun ξ => habEta j ξ * α ξ) x =
      𝓕⁻ (fun ξ => habEta j ξ * (α ⋆[ContinuousLinearMap.mul ℂ ℂ] β) ξ) x := by
  set L := ContinuousLinearMap.mul ℂ ℂ
  set β' : R3 → ℂ := fun ξ => habEta j ξ * β ξ
  set α' : R3 → ℂ := fun ξ => habEta j ξ * α ξ
  rw [← fourierInv_convolution hα hβ', mul_comm (𝓕⁻ β x), ← fourierInv_convolution hα' hβ,
    ← Pi.add_apply (f := 𝓕⁻ (α ⋆[L] β')), ← fourierInv_add_of_integrable
      (hα.integrable_convolution L hβ') (hα'.integrable_convolution L hβ)]
  have hae : (α ⋆[L] β') + (α' ⋆[L] β) =ᵐ[volume] fun ξ => habEta j ξ * (α ⋆[L] β) ξ := by
    filter_upwards [hα.ae_convolution_exists L hβ', hα'.ae_convolution_exists L hβ,
      hα.ae_convolution_exists L hβ] with ξ h1 h2 h3
    rw [Pi.add_apply, convolution_def, convolution_def, convolution_def, ← integral_add h1 h2,
      ← integral_const_mul]
    congr 1; ext ζ
    simp only [L, α', β', ContinuousLinearMap.mul_apply']
    have := habEta_add j ζ (ξ - ζ)
    rw [add_sub_cancel] at this
    rw [this]; ring
  simp only [Real.fourierInv_eq]
  exact integral_congr_ae (hae.mono fun ξ h => by dsimp only; rw [h])

/-- Support of a convolution: `(α ⋆ β) ξ ≠ 0 ⇒ ξ = ζ + (ξ - ζ)` with `α ζ ≠ 0`, `β (ξ - ζ) ≠ 0`. -/
theorem exists_of_convolution_ne_zero {α β : R3 → ℂ} {ξ : R3}
    (h : (α ⋆[ContinuousLinearMap.mul ℂ ℂ] β) ξ ≠ 0) : ∃ ζ, α ζ ≠ 0 ∧ β (ξ - ζ) ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  apply h
  rw [convolution_def]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ζ => ?_)
  by_cases hA0 : α ζ = 0
  · simp [hA0]
  · simp [hc ζ hA0]

/-- Hölder `(6, 2) → 3/2`. -/
instance habHolder6_2 : ENNReal.HolderTriple (6 : ℝ≥0∞) 2 (3 / 2) := by
  rw [ENNReal.holderTriple_iff]
  have h6 : (6 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 6) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h32 : (3 / 2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 / 3) := by
    rw [ENNReal.inv_div (by simp) (by simp), ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h6, h2, h32, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

theorem eLpNorm_mul_le_six_two {A B : R3 → ℂ} (hA : AEStronglyMeasurable A volume)
    (hB : AEStronglyMeasurable B volume) :
    eLpNorm (fun x => A x * B x) (3 / 2) volume ≤ eLpNorm A 6 volume * eLpNorm B 2 volume :=
  eLpNorm_smul_le_mul_eLpNorm (p := 6) (q := 2) (r := 3 / 2) hA hB

theorem eLpNorm_mul_le_two_six {A B : R3 → ℂ} (hA : AEStronglyMeasurable A volume)
    (hB : AEStronglyMeasurable B volume) :
    eLpNorm (fun x => A x * B x) (3 / 2) volume ≤ eLpNorm A 2 volume * eLpNorm B 6 volume := by
  have := eLpNorm_mul_le_six_two hB hA
  simp_rw [mul_comm (B _)] at this
  rwa [mul_comm (eLpNorm B 6 volume)] at this

/-! ### Low pieces: finiteness of the `L²` and `L⁶` norms -/

/-- On the low region the weight of `X^{1/2}_ζ` is at most `51 τ² + τ`. -/
theorem habXHat_le_of_low {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {G : R3 → ℂ}
    (hG : ∀ ξ, G ξ ≠ 0 → ξ ∈ habLow τ F) :
    habXHat τ F (1 / 2) G ≤ ENNReal.ofReal (51 * τ ^ 2 + τ) * ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 := by
  rw [habXHat, two_mul_half, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  by_cases h0 : G ξ = 0
  · simp [h0]
  have hl := norm_le_of_mem_habLow hτ F (hG ξ h0)
  have hk : ‖freq ξ‖ ≤ 4 * τ := by
    rw [freq, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [Real.pi_lt_four, Real.pi_pos, norm_nonneg ξ]
  have hp := norm_habSym_le hτ.le F (freq ξ)
  have hw : ‖habSym τ F (freq ξ)‖ ≤ 51 * τ ^ 2 := by
    have := norm_nonneg (freq ξ)
    nlinarith
  rw [ENNReal.rpow_one]
  refine mul_le_mul' ?_ le_rfl
  rw [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) hτ.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- `‖𝓕⁻ (1_A H)‖₂² = ∫_A |H|²`. -/
theorem eLpNorm_fourierInv_indicator_two_sq {A : Set R3} (hA : MeasurableSet A) (H : 𝓢(R3, ℂ)) :
    eLpNorm (𝓕⁻ (A.indicator H)) 2 volume ^ 2 = ∫⁻ ξ in A, ‖H ξ‖ₑ ^ 2 := by
  rw [eLpNorm_fourierInv_two_sq (H.integrable.indicator hA)
      ((H.memLp 2).indicator hA.nullMeasurableSet),
    ← lintegral_indicator hA]
  congr 1; ext ξ
  by_cases h : ξ ∈ A <;> simp [h]

/-- `‖𝓕⁻ (1_A H)‖₆² ≤ L² (51τ² + τ) ∫_A |H|²` for `A` inside the low region. -/
theorem eLpNorm_fourierInv_indicator_six_sq_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {A : Set R3}
    (hA : MeasurableSet A) (hAl : A ⊆ habLow τ F) (H : 𝓢(R3, ℂ)) :
    eLpNorm (𝓕⁻ (A.indicator H)) 6 volume ^ 2 ≤
      habLowConst ^ 2 * (ENNReal.ofReal (51 * τ ^ 2 + τ) * ∫⁻ ξ in A, ‖H ξ‖ₑ ^ 2) := by
  have hsupp : ∀ ξ, A.indicator H ξ ≠ 0 → ξ ∈ A := fun ξ h => by
    by_contra hc; exact h (indicator_of_notMem hc _)
  have h6 := habLemma33_low_of_measurable hτ F (H.continuous.measurable.indicator hA)
    (H.integrable.indicator hA) ((H.memLp 2).indicator hA.nullMeasurableSet) (fun ξ => le_rfl)
    (fun ξ h0 => by
      rw [mem_closedBall_zero_iff]
      refine (norm_le_of_mem_habLow hτ F (hAl (hsupp ξ h0))).trans ?_
      rw [le_div_iff₀ Real.pi_pos]
      nlinarith [Real.pi_lt_four])
  have hX := habXHat_le_of_low hτ F (G := A.indicator H) fun ξ h => hAl (hsupp ξ h)
  have e : ∫⁻ ξ, ‖A.indicator H ξ‖ₑ ^ 2 = ∫⁻ ξ in A, ‖H ξ‖ₑ ^ 2 := by
    rw [← lintegral_indicator hA]
    congr 1; ext ξ
    by_cases h : ξ ∈ A <;> simp [h]
  rw [e] at hX
  calc eLpNorm (𝓕⁻ (A.indicator H)) 6 volume ^ 2
      ≤ (habLowConst * habXHat τ F (1 / 2) (A.indicator H) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = habLowConst ^ 2 * habXHat τ F (1 / 2) (A.indicator H) := by
        rw [mul_pow]; congr 1
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := by gcongr

theorem lintegral_sq_lt_top (H : 𝓢(R3, ℂ)) : ∫⁻ ξ, ‖H ξ‖ₑ ^ 2 < ⊤ := by
  rw [← eLpNorm_two_pow H.continuous.aestronglyMeasurable]
  exact ENNReal.pow_lt_top (H.memLp 2).eLpNorm_lt_top

/-! ### One pair of modulation shells, `u` in the frame of `ζ`, `v` in that of `-ζ` -/

theorem habLev_antitone {τ : ℝ} (hτ : 0 < τ) : Antitone (habLev τ) := by
  intro i j hij
  unfold habLev
  apply div_le_div_of_nonneg_left hτ.le (by positivity)
  have : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij
  linarith

theorem habShell_subset_habLow {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (i : ℕ) :
    habShell τ F (habLev τ i) ⊆ habLow τ F := fun ξ h => by
  have : habLev τ i ≤ τ / 8 := by
    have := habLev_antitone hτ (Nat.zero_le i)
    simpa [habLev] using this
  exact h.2.trans this

theorem abs_inner_le_of_mem_habShell {τ l : ℝ} (F : HabFrame) {ξ : R3} (h : ξ ∈ habShell τ F l) :
    |inner ℝ ξ F.e1| ≤ l / 2 := by
  have h1 : |inner ℝ F.e1 (freq ξ)| ≤ l := (le_max_left _ _).trans h.2
  rw [freq, inner_smul_right, abs_mul, abs_of_pos (by positivity), real_inner_comm] at h1
  have : 0 ≤ |inner ℝ ξ F.e1| := abs_nonneg _
  nlinarith [Real.pi_gt_three]

theorem fourier_lineDeriv_indicator (u : 𝓢(R3, ℂ)) (S : Set R3) (j : Fin 3) :
    S.indicator ⇑(𝓕 (∂_{habE j} u) : 𝓢(R3, ℂ)) =
      fun ξ => habEta j ξ * S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)) ξ := by
  ext ξ
  by_cases h : ξ ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h, fourier_lineDeriv_apply, habEta]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

/-- **One pair of shells for `∫ f (u_μ ∂_j v_ν + v_ν ∂_j u_μ)`.** -/
theorem habPairTerm_le {τ : ℝ} (hτ : 0 < τ) {F G : HabFrame} (hFG : IsNegFrame F G) (i i' : ℕ)
    (j : Fin 3) {f : R3 → ℂ} (hf : Measurable f) (hf3 : eLpNorm f 3 volume ≠ ⊤)
    (u v : 𝓢(R3, ℂ)) :
    ‖∫ x, f x * (habQ τ F (habLev τ i) u x * habQ τ G (habLev τ i') (∂_{habE j} v) x +
        habQ τ G (habLev τ i') v x * habQ τ F (habLev τ i) (∂_{habE j} u) x)‖ₑ ≤
      ∑' k, ENNReal.ofReal (habLam τ k) * eLpNorm (habT τ F k (min i i') j f) 3 volume *
        eLpNorm (fun x => habQ τ F (habLev τ i) u x * habQ τ G (habLev τ i') v x)
          (3 / 2) volume := by
  set L := ContinuousLinearMap.mul ℂ ℂ
  set S := habShell τ F (habLev τ i)
  set S' := habShell τ G (habLev τ i')
  have hS := measurableSet_habShell τ F (habLev τ i)
  have hS' := measurableSet_habShell τ G (habLev τ i')
  set α := S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))
  set β := S'.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))
  have hα : Integrable α := (𝓕 u : 𝓢(R3, ℂ)).integrable.indicator hS
  have hβ : Integrable β := (𝓕 v : 𝓢(R3, ℂ)).integrable.indicator hS'
  have eα := fourier_lineDeriv_indicator u S j
  have eβ := fourier_lineDeriv_indicator v S' j
  have hα' : Integrable (fun ξ => habEta j ξ * α ξ) := by
    rw [← eα]; exact (𝓕 (∂_{habE j} u) : 𝓢(R3, ℂ)).integrable.indicator hS
  have hβ' : Integrable (fun ξ => habEta j ξ * β ξ) := by
    rw [← eβ]; exact (𝓕 (∂_{habE j} v) : 𝓢(R3, ℂ)).integrable.indicator hS'
  have hQ : ∀ x, habQ τ F (habLev τ i) u x * habQ τ G (habLev τ i') (∂_{habE j} v) x +
      habQ τ G (habLev τ i') v x * habQ τ F (habLev τ i) (∂_{habE j} u) x =
      𝓕⁻ (fun ξ => habEta j ξ * (α ⋆[L] β) ξ) x := by
    intro x
    simp only [habQ]
    rw [eα, eβ]
    exact fourierInv_mul_add_eq j hα hβ hα' hβ' x
  simp_rw [hQ]
  have hγ : Integrable (α ⋆[L] β) := hα.integrable_convolution L hβ
  have hw' : 𝓕⁻ (α ⋆[L] β) = fun x => habQ τ F (habLev τ i) u x * habQ τ G (habLev τ i') v x :=
    funext fun x => fourierInv_convolution hα hβ x
  rw [← hw']
  have hfin : eLpNorm (𝓕⁻ (α ⋆[L] β)) (3 / 2) volume ≠ ⊤ := by
    rw [hw']
    refine ne_top_of_le_ne_top ?_ (eLpNorm_mul_le_six_two
      (continuous_fourierInv_of_integrable hα).aestronglyMeasurable
      (continuous_fourierInv_of_integrable hβ).aestronglyMeasurable)
    refine ENNReal.mul_ne_top ?_ ?_
    · have h6 := eLpNorm_fourierInv_indicator_six_sq_le hτ F hS (habShell_subset_habLow hτ F i)
        (𝓕 u)
      have : eLpNorm (𝓕⁻ α) 6 volume ^ 2 ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top habLowConst_ne_top) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ne_top_of_le_ne_top (lintegral_sq_lt_top _).ne (setLIntegral_le_lintegral _ _)))) h6
      exact fun h => this ((congrArg (· ^ 2) (h : eLpNorm (𝓕⁻ α) 6 volume = ⊤)).trans
        (ENNReal.top_pow two_ne_zero))
    · have h2 := eLpNorm_fourierInv_indicator_two_sq hS' (𝓕 v)
      have : eLpNorm (𝓕⁻ β) 2 volume ^ 2 ≠ ⊤ := by
        rw [h2]
        exact ne_top_of_le_ne_top (lintegral_sq_lt_top _).ne (setLIntegral_le_lintegral _ _)
      exact fun h => this ((congrArg (· ^ 2) (h : eLpNorm (𝓕⁻ β) 2 volume = ⊤)).trans
        (ENNReal.top_pow two_ne_zero))
  refine habShellPair_le hτ F (min i i') j hf hf3 hγ hfin fun ξ hξ => ?_
  obtain ⟨ζ, h1, h2⟩ := exists_of_convolution_ne_zero hξ
  have hζ : ζ ∈ S := by by_contra hc; exact h1 (indicator_of_notMem hc _)
  have hζ' : ξ - ζ ∈ S' := by by_contra hc; exact h2 (indicator_of_notMem hc _)
  constructor
  · have a1 := norm_le_of_mem_habLow hτ F (habShell_subset_habLow hτ F i hζ)
    have a2 := norm_le_of_mem_habLow hτ G (habShell_subset_habLow hτ G i' hζ')
    calc ‖ξ‖ = ‖ζ + (ξ - ζ)‖ := by rw [add_sub_cancel]
      _ ≤ ‖ζ‖ + ‖ξ - ζ‖ := norm_add_le _ _
      _ ≤ τ := by linarith
  · have a1 := abs_inner_le_of_mem_habShell F hζ
    have a2 := abs_inner_le_of_mem_habShell G hζ'
    rw [hFG.1, inner_neg_right, abs_neg] at a2
    have hm : habLev τ (min i i') = max (habLev τ i) (habLev τ i') :=
      (habLev_antitone hτ).map_min
    rw [hm]
    calc |inner ℝ ξ F.e1| = |inner ℝ ζ F.e1 + inner ℝ (ξ - ζ) F.e1| := by
          rw [← inner_add_left, add_sub_cancel]
      _ ≤ |inner ℝ ζ F.e1| + |inner ℝ (ξ - ζ) F.e1| := abs_add_le _ _
      _ ≤ habLev τ i / 2 + habLev τ i' / 2 := add_le_add a1 a2
      _ ≤ max (habLev τ i) (habLev τ i') := by
          have := le_max_left (habLev τ i) (habLev τ i')
          have := le_max_right (habLev τ i) (habLev τ i')
          linarith

open Filter Topology

/-! ### Truncating the low region in modulation -/

/-- The low tail `{habMod ≤ λ_J}`, so that `habLow = E_0 ∪ … ∪ E_{J-1} ∪ habTail J`. -/
def habTail (τ : ℝ) (F : HabFrame) (J : ℕ) : Set R3 := {ξ | habMod τ F (freq ξ) ≤ habLev τ J}

theorem measurableSet_habTail (τ : ℝ) (F : HabFrame) (J : ℕ) : MeasurableSet (habTail τ F J) :=
  measurableSet_le (continuous_habMod τ F).measurable measurable_const

theorem habTail_zero (τ : ℝ) (F : HabFrame) : habTail τ F 0 = habLow τ F := by
  ext ξ; simp [habTail, habLow, habLev]

theorem habTail_antitone {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) : Antitone (habTail τ F) :=
  fun _ _ hij _ h => le_trans h (habLev_antitone hτ hij)

theorem habTail_subset_habLow {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (J : ℕ) :
    habTail τ F J ⊆ habLow τ F := by
  rw [← habTail_zero]; exact habTail_antitone hτ F (Nat.zero_le J)

theorem indicator_habLow_eq (τ : ℝ) (F : HabFrame) (g : R3 → ℂ) (J : ℕ) :
    (habLow τ F).indicator g = ∑ i ∈ Finset.range J, (habShell τ F (habLev τ i)).indicator g +
      (habTail τ F J).indicator g := by
  induction J with
  | zero => simp [habTail_zero]
  | succ J ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    ext ξ
    simp only [Pi.add_apply, indicator_apply, habTail, habShell, mem_ofPred_eq, habLev_succ]
    by_cases h1 : habMod τ F (freq ξ) ≤ habLev τ J / 2
    · have h2 : ¬ (habLev τ J / 2 < habMod τ F (freq ξ) ∧ habMod τ F (freq ξ) ≤ habLev τ J) :=
        fun h => absurd h.1 (not_lt.2 h1)
      have h3 : habMod τ F (freq ξ) ≤ habLev τ J := by
        have : 0 ≤ habMod τ F (freq ξ) := (abs_nonneg _).trans (le_max_left _ _)
        linarith
      simp [h1, h3]
    · by_cases h3 : habMod τ F (freq ξ) ≤ habLev τ J
      · have h2 : habLev τ J / 2 < habMod τ F (freq ξ) ∧ habMod τ F (freq ξ) ≤ habLev τ J :=
          ⟨not_le.1 h1, h3⟩
        simp [h1, h2]
      · have h2 : ¬ (habLev τ J / 2 < habMod τ F (freq ξ) ∧ habMod τ F (freq ξ) ≤ habLev τ J) :=
          fun h => h3 h.2
        simp [h1, h3]

theorem habLowPart_eq_sum (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) (J : ℕ) :
    habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) = ∑ i ∈ Finset.range J, habQ τ F (habLev τ i) u +
      𝓕⁻ ((habTail τ F J).indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) := by
  have hi : ∀ i ∈ Finset.range J,
      Integrable ((habShell τ F (habLev τ i)).indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) := fun i _ =>
    (𝓕 u : 𝓢(R3, ℂ)).integrable.indicator (measurableSet_habShell τ F _)
  rw [habLowPart, indicator_habLow_eq τ F _ J,
    fourierInv_add_of_integrable (integrable_finsetSum' _ hi)
      ((𝓕 u : 𝓢(R3, ℂ)).integrable.indicator (measurableSet_habTail τ F J)),
    fourierInv_finset_sum _ _ hi]
  rfl

theorem tendsto_habLev {τ : ℝ} : Tendsto (habLev τ) atTop (𝓝 0) := by
  have : habLev τ = fun J : ℕ => τ / 8 * (1 / 2) ^ J := by
    funext J; simp only [habLev, one_div, inv_pow]; field_simp
  rw [this]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (τ / 8)

/-- The tails shrink to the hyperplane `⟨ξ, e₁⟩ = 0`, so their `L²` mass goes to zero. -/
theorem tendsto_habTail_two {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (H : 𝓢(R3, ℂ)) :
    Tendsto (fun J => eLpNorm (𝓕⁻ ((habTail τ F J).indicator ⇑H)) 2 volume) atTop (𝓝 0) := by
  set ν := volume.withDensity (fun ξ : R3 => ‖H ξ‖ₑ ^ 2)
  have hsq : ∀ J, eLpNorm (𝓕⁻ ((habTail τ F J).indicator ⇑H)) 2 volume ^ 2 =
      ν (habTail τ F J) := fun J => by
    rw [eLpNorm_fourierInv_indicator_two_sq (measurableSet_habTail τ F J),
      withDensity_apply _ (measurableSet_habTail τ F J)]
  have hfin : ν univ ≠ ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_sq_lt_top H).ne
  have h1 := tendsto_measure_iInter_atTop (μ := ν)
    (fun J => (measurableSet_habTail τ F J).nullMeasurableSet) (habTail_antitone hτ F)
    ⟨0, ne_top_of_le_ne_top hfin (measure_mono (subset_univ _))⟩
  have h0 : ν (⋂ J, habTail τ F J) = 0 := by
    refine withDensity_absolutelyContinuous _ _ (measure_mono_null ?_
      (Measure.addHaar_submodule volume (LinearMap.ker (innerₛₗ ℝ F.e1)) ?_))
    · intro ξ hξ
      simp only [mem_iInter, habTail, mem_ofPred_eq] at hξ
      simp only [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
      have hb : ∀ J, |inner ℝ F.e1 (freq ξ)| ≤ habLev τ J := fun J =>
        (le_max_left _ _).trans (hξ J)
      have h0 : |inner ℝ F.e1 (freq ξ)| ≤ 0 := ge_of_tendsto' tendsto_habLev hb
      rw [freq, inner_smul_right, abs_mul, abs_of_pos (by positivity)] at h0
      have := abs_nonneg (inner ℝ F.e1 ξ)
      have h2 : |inner ℝ F.e1 ξ| = 0 := by nlinarith [Real.pi_gt_three]
      exact abs_eq_zero.1 h2
    · intro htop
      have hm : F.e1 ∈ LinearMap.ker (innerₛₗ ℝ F.e1) := htop ▸ Submodule.mem_top
      have hn := F.norm_e1
      rw [LinearMap.mem_ker, innerₛₗ_apply_apply, real_inner_self_eq_norm_sq, hn] at hm
      norm_num at hm
  rw [h0] at h1
  have h2 : Tendsto (fun J => eLpNorm (𝓕⁻ ((habTail τ F J).indicator ⇑H)) 2 volume ^ 2)
      atTop (𝓝 0) := by
    simp_rw [hsq]; exact h1
  have h3 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp h2
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
  refine h3.congr fun J => ?_
  simp only [Function.comp_apply]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- A uniform `L⁶` bound for every low piece. -/
def habK (τ : ℝ) (H : 𝓢(R3, ℂ)) : ℝ≥0∞ :=
  1 + habLowConst ^ 2 * (ENNReal.ofReal (51 * τ ^ 2 + τ) * ∫⁻ ξ, ‖H ξ‖ₑ ^ 2)

theorem habK_ne_top (τ : ℝ) (H : 𝓢(R3, ℂ)) : habK τ H ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
    (ENNReal.pow_ne_top habLowConst_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_sq_lt_top H).ne)⟩

theorem le_one_add_sq (x : ℝ≥0∞) : x ≤ 1 + x ^ 2 := by
  rcases le_total x 1 with h | h
  · exact h.trans le_self_add
  · calc x = x * 1 := (mul_one x).symm
      _ ≤ x * x := mul_le_mul' le_rfl h
      _ = x ^ 2 := (sq x).symm
      _ ≤ 1 + x ^ 2 := le_add_self

theorem habPiece_facts {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {A : Set R3} (hA : MeasurableSet A)
    (hAl : A ⊆ habLow τ F) (H : 𝓢(R3, ℂ)) :
    AEStronglyMeasurable (𝓕⁻ (A.indicator ⇑H)) volume ∧
      eLpNorm (𝓕⁻ (A.indicator ⇑H)) 6 volume ≤ habK τ H ∧
      eLpNorm (𝓕⁻ (A.indicator ⇑H)) 2 volume ≠ ⊤ := by
  refine ⟨(continuous_fourierInv_of_integrable (H.integrable.indicator hA)).aestronglyMeasurable,
    ?_, ?_⟩
  · refine (le_one_add_sq _).trans (add_le_add le_rfl ?_)
    refine (eLpNorm_fourierInv_indicator_six_sq_le hτ F hA hAl H).trans ?_
    gcongr
    exact Measure.restrict_le_self
  · have : eLpNorm (𝓕⁻ (A.indicator ⇑H)) 2 volume ^ 2 ≠ ⊤ := by
      rw [eLpNorm_fourierInv_indicator_two_sq hA]
      exact ne_top_of_le_ne_top (lintegral_sq_lt_top _).ne (setLIntegral_le_lintegral _ _)
    exact fun h => this ((congrArg (· ^ 2) h).trans (ENNReal.top_pow two_ne_zero))

theorem lintegral_mul_mul_le {f g h : R3 → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) (hh : AEStronglyMeasurable h volume) :
    ∫⁻ x, ‖f x‖ₑ * (‖g x‖ₑ * ‖h x‖ₑ) ≤
      eLpNorm f 3 volume * (eLpNorm g 6 volume * eLpNorm h 2 volume) := by
  calc ∫⁻ x, ‖f x‖ₑ * (‖g x‖ₑ * ‖h x‖ₑ) = ∫⁻ x, ‖f x‖ₑ * ‖g x * h x‖ₑ := by simp_rw [eNorm_mul]
    _ ≤ eLpNorm f 3 volume * eLpNorm (fun x => g x * h x) (3 / 2) volume :=
        lintegral_mul_le_three hf (hg.mul hh)
    _ ≤ _ := mul_le_mul' le_rfl (eLpNorm_mul_le_six_two hg hh)

theorem integrable_mul_mul {f g h : R3 → ℂ} (hf : AEStronglyMeasurable f volume)
    (hf3 : eLpNorm f 3 volume ≠ ⊤) (hg : AEStronglyMeasurable g volume)
    (hg6 : eLpNorm g 6 volume ≠ ⊤) (hh : AEStronglyMeasurable h volume)
    (hh2 : eLpNorm h 2 volume ≠ ⊤) : Integrable (fun x => f x * (g x * h x)) := by
  refine ⟨hf.mul (hg.mul hh), ?_⟩
  change ∫⁻ x, ‖f x * (g x * h x)‖ₑ < ⊤
  simp_rw [eNorm_mul]
  exact (lintegral_mul_mul_le hf hg hh).trans_lt
    (ENNReal.mul_lt_top hf3.lt_top (ENNReal.mul_lt_top hg6.lt_top hh2.lt_top))

/-! ### The low/low term as a limit of finitely many shell pairs -/

/-- `u_μ ∂_j v_ν + v_ν ∂_j u_μ` for one pair of shells. -/
def habPair (τ : ℝ) (F G : HabFrame) (j : Fin 3) (u v : 𝓢(R3, ℂ)) (i i' : ℕ) (x : R3) : ℂ :=
  habQ τ F (habLev τ i) u x * habQ τ G (habLev τ i') (∂_{habE j} v) x +
    habQ τ G (habLev τ i') v x * habQ τ F (habLev τ i) (∂_{habE j} u) x

/-- The low/low integrand of one coordinate `j`. -/
def habLLj (τ : ℝ) (F G : HabFrame) (j : Fin 3) (u v : 𝓢(R3, ℂ)) (x : R3) : ℂ :=
  habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x * habLowPart τ G (𝓕 (∂_{habE j} v) : 𝓢(R3, ℂ)) x +
    habLowPart τ G (𝓕 v : 𝓢(R3, ℂ)) x * habLowPart τ F (𝓕 (∂_{habE j} u) : 𝓢(R3, ℂ)) x

/-- The tail piece `𝓕⁻ (1_{habTail J} ŵ)`. -/
def habTailPart (τ : ℝ) (F : HabFrame) (J : ℕ) (w : 𝓢(R3, ℂ)) : R3 → ℂ :=
  𝓕⁻ ((habTail τ F J).indicator ⇑(𝓕 w : 𝓢(R3, ℂ)))

/-- What the first `J` shells in each factor leave of the low/low integrand. -/
def habRem (τ : ℝ) (F G : HabFrame) (j : Fin 3) (u v : 𝓢(R3, ℂ)) (J : ℕ) (x : R3) : ℂ :=
  habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x * habTailPart τ G J (∂_{habE j} v) x +
    habLowPart τ G (𝓕 (∂_{habE j} v) : 𝓢(R3, ℂ)) x * habTailPart τ F J u x +
    (-habTailPart τ G J (∂_{habE j} v) x) * habTailPart τ F J u x +
    habLowPart τ G (𝓕 v : 𝓢(R3, ℂ)) x * habTailPart τ F J (∂_{habE j} u) x +
    habLowPart τ F (𝓕 (∂_{habE j} u) : 𝓢(R3, ℂ)) x * habTailPart τ G J v x +
    (-habTailPart τ F J (∂_{habE j} u) x) * habTailPart τ G J v x

theorem habLLj_alg {Lu Ldv Lv Ldu Tu Tdv Tv Tdu a b c d : ℂ} (h1 : Lu = a + Tu)
    (h2 : Ldv = b + Tdv) (h3 : Lv = c + Tv) (h4 : Ldu = d + Tdu) :
    Lu * Ldv + Lv * Ldu = (a * b + d * c) + (Lu * Tdv + Ldv * Tu + (-Tdv) * Tu + Lv * Tdu +
      Ldu * Tv + (-Tdu) * Tv) := by
  subst h1 h2 h3 h4; ring

theorem habLLj_eq (τ : ℝ) (F G : HabFrame) (j : Fin 3) (u v : 𝓢(R3, ℂ)) (J : ℕ) (x : R3) :
    habLLj τ F G j u v x = ∑ i ∈ Finset.range J, ∑ i' ∈ Finset.range J, habPair τ F G j u v i i' x +
      habRem τ F G j u v J x := by
  have e : ∀ (H : HabFrame) (w : 𝓢(R3, ℂ)), habLowPart τ H (𝓕 w : 𝓢(R3, ℂ)) x =
      (∑ i ∈ Finset.range J, habQ τ H (habLev τ i) w x) + habTailPart τ H J w x := fun H w => by
    rw [habLowPart_eq_sum τ H w J, Pi.add_apply, Finset.sum_apply]; rfl
  have hpair : ∑ i ∈ Finset.range J, ∑ i' ∈ Finset.range J, habPair τ F G j u v i i' x =
      (∑ i ∈ Finset.range J, habQ τ F (habLev τ i) u x) *
          (∑ i' ∈ Finset.range J, habQ τ G (habLev τ i') (∂_{habE j} v) x) +
        (∑ i ∈ Finset.range J, habQ τ F (habLev τ i) (∂_{habE j} u) x) *
          (∑ i' ∈ Finset.range J, habQ τ G (habLev τ i') v x) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [habPair]; ring
  rw [hpair]
  exact habLLj_alg (e F u) (e G _) (e G v) (e F _)

theorem eLpNorm_neg_mul_le {g h : R3 → ℂ} (hg : AEStronglyMeasurable g volume)
    (hh : AEStronglyMeasurable h volume) :
    eLpNorm (fun x => (-g x) * h x) (3 / 2) volume ≤ eLpNorm g 6 volume * eLpNorm h 2 volume := by
  have := eLpNorm_mul_le_six_two hg.neg hh
  exact this.trans_eq (by rw [eLpNorm_neg])

/-- **Truncation.** If every finite block of shell pairs is bounded by `P`, so is the low/low
term: the tails of the low region carry no `L²` mass in the limit. -/
theorem habLLj_le_of_pairs {τ : ℝ} (hτ : 0 < τ) (F G : HabFrame) (j : Fin 3) {f : R3 → ℂ}
    (hf : AEStronglyMeasurable f volume) (hf3 : eLpNorm f 3 volume ≠ ⊤) (u v : 𝓢(R3, ℂ))
    {P : ℝ≥0∞} (hP : ∀ J, ∑ i ∈ Finset.range J, ∑ i' ∈ Finset.range J,
      ‖∫ x, f x * habPair τ F G j u v i i' x‖ₑ ≤ P) :
    ‖∫ x, f x * habLLj τ F G j u v x‖ₑ ≤ P := by
  have hLm : ∀ H : HabFrame, MeasurableSet (habLow τ H) := fun H =>
    habTail_zero τ H ▸ measurableSet_habTail τ H 0
  have Lf := fun (H : HabFrame) (w : 𝓢(R3, ℂ)) =>
    habPiece_facts hτ H (hLm H) subset_rfl (𝓕 w : 𝓢(R3, ℂ))
  have Tf := fun (H : HabFrame) (J : ℕ) (w : 𝓢(R3, ℂ)) =>
    habPiece_facts hτ H (measurableSet_habTail τ H J) (habTail_subset_habLow hτ H J)
      (𝓕 w : 𝓢(R3, ℂ))
  have Qf := fun (H : HabFrame) (i : ℕ) (w : 𝓢(R3, ℂ)) =>
    habPiece_facts hτ H (measurableSet_habShell τ H _) (habShell_subset_habLow hτ H i)
      (𝓕 w : 𝓢(R3, ℂ))
  have six : ∀ {X : R3 → ℂ} {H : 𝓢(R3, ℂ)}, eLpNorm X 6 volume ≤ habK τ H →
      eLpNorm X 6 volume ≠ ⊤ := fun h => ne_top_of_le_ne_top (habK_ne_top _ _) h
  -- integrability of the pieces
  have hpairI : ∀ i i', Integrable (fun x => f x * habPair τ F G j u v i i' x) := fun i i' => by
    have h1 := integrable_mul_mul hf hf3 (Qf F i u).1 (six (Qf F i u).2.1)
      (Qf G i' (∂_{habE j} v)).1 (Qf G i' _).2.2
    have h2 := integrable_mul_mul hf hf3 (Qf G i' v).1 (six (Qf G i' v).2.1)
      (Qf F i (∂_{habE j} u)).1 (Qf F i _).2.2
    refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, habPair, habQ, mul_add]
  have mm := fun {g h : R3 → ℂ} (hg : AEStronglyMeasurable g volume) (hg6 : eLpNorm g 6 volume ≠ ⊤)
    (hh : AEStronglyMeasurable h volume) (hh2 : eLpNorm h 2 volume ≠ ⊤) =>
    integrable_mul_mul hf hf3 hg hg6 hh hh2
  have hRI : ∀ J, Integrable (fun x => f x * habRem τ F G j u v J x) := fun J => by
    have l1 := mm (Lf F u).1 (six (Lf F u).2.1) (Tf G J (∂_{habE j} v)).1
      (Tf G J _).2.2
    have l2 := mm (Lf G (∂_{habE j} v)).1 (six (Lf G _).2.1) (Tf F J u).1
      (Tf F J u).2.2
    have l3 := mm (Tf G J (∂_{habE j} v)).1.neg
      (Eq.trans_ne (eLpNorm_neg _ _ _) (six (Tf G J _).2.1))
      (Tf F J u).1 (Tf F J u).2.2
    have l4 := mm (Lf G v).1 (six (Lf G v).2.1) (Tf F J (∂_{habE j} u)).1
      (Tf F J _).2.2
    have l5 := mm (Lf F (∂_{habE j} u)).1 (six (Lf F _).2.1) (Tf G J v).1
      (Tf G J v).2.2
    have l6 := mm (Tf F J (∂_{habE j} u)).1.neg
      (Eq.trans_ne (eLpNorm_neg _ _ _) (six (Tf F J _).2.1))
      (Tf G J v).1 (Tf G J v).2.2
    refine (((((l1.add l2).add l3).add l4).add l5).add l6).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.neg_apply, habRem, habTailPart, habLowPart]
    ring
  have hRm : ∀ J, AEStronglyMeasurable (habRem τ F G j u v J) volume := fun J =>
    (((((((Lf F u).1.mul (Tf G J (∂_{habE j} v)).1).add ((Lf G (∂_{habE j} v)).1.mul
      (Tf F J u).1)).add ((Tf G J (∂_{habE j} v)).1.neg.mul (Tf F J u).1)).add
      ((Lf G v).1.mul (Tf F J (∂_{habE j} u)).1)).add ((Lf F (∂_{habE j} u)).1.mul
      (Tf G J v).1)).add ((Tf F J (∂_{habE j} u)).1.neg.mul (Tf G J v).1))
  have hbound : ∀ J, ‖∫ x, f x * habLLj τ F G j u v x‖ₑ ≤
      P + eLpNorm f 3 volume * eLpNorm (habRem τ F G j u v J) (3 / 2) volume := fun J => by
    have hpt : (fun x => f x * habLLj τ F G j u v x) = fun x =>
        ∑ i ∈ Finset.range J, ∑ i' ∈ Finset.range J, f x * habPair τ F G j u v i i' x +
          f x * habRem τ F G j u v J x := funext fun x => by
      rw [habLLj_eq τ F G j u v J x, mul_add, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    have hI : ∀ i, Integrable (fun x => ∑ i' ∈ Finset.range J, f x * habPair τ F G j u v i i' x) :=
      fun i => integrable_finsetSum _ fun i' _ => hpairI i i'
    rw [hpt, integral_add (integrable_finsetSum _ fun i _ => hI i) (hRI J),
      integral_finsetSum _ fun i _ => hI i]
    simp_rw [integral_finsetSum _ fun i' _ => hpairI _ i']
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => eNorm_sum_le _ _).trans (hP J))
    · refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      simp_rw [eNorm_mul]
      exact lintegral_mul_le_three hf (hRm J)
  set Ku := habK τ (𝓕 u : 𝓢(R3, ℂ))
  set Kv := habK τ (𝓕 v : 𝓢(R3, ℂ))
  set Kdu := habK τ (𝓕 (∂_{habE j} u) : 𝓢(R3, ℂ))
  set Kdv := habK τ (𝓕 (∂_{habE j} v) : 𝓢(R3, ℂ))
  have hp : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  have hR : ∀ J, eLpNorm (habRem τ F G j u v J) (3 / 2) volume ≤
      Ku * eLpNorm (habTailPart τ G J (∂_{habE j} v)) 2 volume +
        Kdv * eLpNorm (habTailPart τ F J u) 2 volume +
        Kdv * eLpNorm (habTailPart τ F J u) 2 volume +
        Kv * eLpNorm (habTailPart τ F J (∂_{habE j} u)) 2 volume +
        Kdu * eLpNorm (habTailPart τ G J v) 2 volume +
        Kdu * eLpNorm (habTailPart τ G J v) 2 volume := fun J => by
    refine le_trans (eLpNorm_add_le hp) (add_le_add ?_
      ((eLpNorm_neg_mul_le (Tf F J _).1 (Tf G J v).1).trans
        (mul_le_mul' (Tf F J _).2.1 le_rfl)))
    refine le_trans (eLpNorm_add_le hp) (add_le_add ?_
      ((eLpNorm_mul_le_six_two (Lf F _).1 (Tf G J v).1).trans
        (mul_le_mul' (Lf F _).2.1 le_rfl)))
    refine le_trans (eLpNorm_add_le hp) (add_le_add ?_
      ((eLpNorm_mul_le_six_two (Lf G v).1 (Tf F J _).1).trans
        (mul_le_mul' (Lf G v).2.1 le_rfl)))
    refine le_trans (eLpNorm_add_le hp) (add_le_add ?_
      ((eLpNorm_neg_mul_le (Tf G J _).1 (Tf F J u).1).trans
        (mul_le_mul' (Tf G J _).2.1 le_rfl)))
    refine le_trans (eLpNorm_add_le hp) (add_le_add ?_ ?_)
    · exact (eLpNorm_mul_le_six_two (Lf F u).1 (Tf G J _).1).trans
        (mul_le_mul' (Lf F u).2.1 le_rfl)
    · exact (eLpNorm_mul_le_six_two (Lf G _).1 (Tf F J u).1).trans
        (mul_le_mul' (Lf G _).2.1 le_rfl)
  have T0 : ∀ (K : ℝ≥0∞), K ≠ ⊤ → ∀ {t : ℕ → ℝ≥0∞}, Tendsto t atTop (𝓝 0) →
      Tendsto (fun J => K * t J) atTop (𝓝 0) := fun K hK t ht => by
    simpa using ENNReal.Tendsto.const_mul ht (Or.inr hK)
  have ha := T0 Ku (habK_ne_top τ _) (tendsto_habTail_two hτ G (𝓕 (∂_{habE j} v) : 𝓢(R3, ℂ)))
  have hb := T0 Kdv (habK_ne_top τ _) (tendsto_habTail_two hτ F (𝓕 u : 𝓢(R3, ℂ)))
  have hc := T0 Kv (habK_ne_top τ _) (tendsto_habTail_two hτ F (𝓕 (∂_{habE j} u) : 𝓢(R3, ℂ)))
  have hd := T0 Kdu (habK_ne_top τ _) (tendsto_habTail_two hτ G (𝓕 v : 𝓢(R3, ℂ)))
  have hs := ((((ha.add hb).add hb).add hc).add hd).add hd
  simp only [add_zero] at hs
  have hz := T0 _ hf3 hs
  have hlim := (tendsto_const_nhds (x := P)).add hz
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun J =>
    (hbound J).trans (add_le_add le_rfl (mul_le_mul' le_rfl (hR J)))

/-! ### Summing the shell pairs with Lemma 4.1 -/

theorem habWeight_inv {τ lam ν β : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hν : 0 < ν) :
    ((lam / τ) ^ β * max 1 ((lam / ν) ^ (1 / 3 : ℝ)))⁻¹ =
      (τ / lam) ^ β * min 1 ((ν / lam) ^ (1 / 3 : ℝ)) := by
  rw [mul_inv, ← Real.inv_rpow (div_pos hlam hτ).le, inv_div]
  congr 1
  have hx : (ν / lam) ^ (1 / 3 : ℝ) = ((lam / ν) ^ (1 / 3 : ℝ))⁻¹ := by
    rw [← Real.inv_rpow (div_pos hlam hν).le, inv_div]
  rw [hx]
  have hpos : 0 < (lam / ν) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (div_pos hlam hν) _
  rcases le_total ((lam / ν) ^ (1 / 3 : ℝ)) 1 with h | h
  · rw [max_eq_left h, min_eq_left ((one_le_inv₀ hpos).2 h), inv_one]
  · rw [max_eq_right h, min_eq_right (inv_le_one_of_one_le₀ h)]

/-- One pair of shells, with the operator norms of `T` traded for `S` (the weight of (19)). -/
theorem habPairTerm_le_S {τ : ℝ} (hτ : 0 < τ) {F G : HabFrame} (hFG : IsNegFrame F G)
    (i i' : ℕ) (j : Fin 3) {f : R3 → ℂ} (hf : Measurable f) (hf3 : eLpNorm f 3 volume ≠ ⊤)
    (u v : 𝓢(R3, ℂ)) {β : ℝ} {S : ℝ≥0∞}
    (hS : ∀ k m, ENNReal.ofReal ((habLam τ k / τ) ^ β *
        max 1 ((habLam τ k / habLev τ m) ^ (1 / 3 : ℝ))) *
        eLpNorm (habT τ F k m j f) 3 volume ≤ S) :
    ‖∫ x, f x * habPair τ F G j u v i i' x‖ₑ ≤
      ∑' k, ENNReal.ofReal (habLam τ k * (τ / habLam τ k) ^ β) * S *
        (ENNReal.ofReal (min 1 ((habLev τ (min i i') / habLam τ k) ^ (1 / 3 : ℝ))) *
          eLpNorm (fun x => habQ τ F (habLev τ i) u x * habQ τ G (habLev τ i') v x)
            (3 / 2) volume) := by
  refine (habPairTerm_le hτ hFG i i' j hf hf3 u v).trans (tsum_le_tsum fun k => ?_)
  have hl := habLam_pos hτ k
  set w := (habLam τ k / τ) ^ β * max 1 ((habLam τ k / habLev τ (min i i')) ^ (1 / 3 : ℝ))
  have hw : 0 < w := mul_pos (Real.rpow_pos_of_pos (div_pos hl hτ) _)
    (lt_max_of_lt_left one_pos)
  have hT : eLpNorm (habT τ F k (min i i') j f) 3 volume ≤ ENNReal.ofReal w⁻¹ * S := by
    rw [ENNReal.ofReal_inv_of_pos hw]
    calc eLpNorm (habT τ F k (min i i') j f) 3 volume
        = (ENNReal.ofReal w)⁻¹ * (ENNReal.ofReal w * eLpNorm (habT τ F k (min i i') j f) 3
            volume) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hw).ne'
            ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl (hS k _)
  rw [habWeight_inv hτ hl (habLev_pos hτ _), ENNReal.ofReal_mul (by positivity)] at hT
  calc ENNReal.ofReal (habLam τ k) * eLpNorm (habT τ F k (min i i') j f) 3 volume *
        eLpNorm (fun x => habQ τ F (habLev τ i) u x * habQ τ G (habLev τ i') v x) (3 / 2) volume
      ≤ ENNReal.ofReal (habLam τ k) * (ENNReal.ofReal ((τ / habLam τ k) ^ β) *
          ENNReal.ofReal (min 1 ((habLev τ (min i i') / habLam τ k) ^ (1 / 3 : ℝ))) * S) *
        eLpNorm (fun x => habQ τ F (habLev τ i) u x * habQ τ G (habLev τ i') v x)
          (3 / 2) volume := mul_le_mul' (mul_le_mul' le_rfl hT) le_rfl
    _ = _ := by rw [ENNReal.ofReal_mul hl.le]; ring

theorem aestronglyMeasurable_habQ (τ : ℝ) (F : HabFrame) (l : ℝ) (u : 𝓢(R3, ℂ)) :
    AEStronglyMeasurable (habQ τ F l u) volume :=
  (continuous_fourierInv_of_integrable ((𝓕 u : 𝓢(R3, ℂ)).integrable.indicator
    (measurableSet_habShell τ F l))).aestronglyMeasurable

/-- All shell pairs at one scale `λ`, by Lemma 4.1 for `(ζ, -ζ)` in both orders. -/
theorem habPairs_le {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) {F G : HabFrame}
    (hFG : IsNegFrame F G) (u v : 𝓢(R3, ℂ)) (J : ℕ) :
    ∑ i ∈ Finset.range J, ∑ i' ∈ Finset.range J,
        ENNReal.ofReal (min 1 ((habLev τ (min i i') / lam) ^ (1 / 3 : ℝ))) *
          eLpNorm (fun x => habQ τ F (habLev τ i) u x * habQ τ G (habLev τ i') v x)
            (3 / 2) volume ≤
      2 * (ENNReal.ofReal (3 * (1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ))⁻¹ *
          (lam⁻¹ * (lam / τ) ^ (17 / 24 : ℝ))) *
        habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ G (1 / 2) v ^ (1 / 2 : ℝ)) := by
  set h : ℕ × ℕ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (min 1 ((habLev τ (min p.1 p.2) / lam) ^ (1 / 3 : ℝ))) *
      eLpNorm (fun x => habQ τ F (habLev τ p.1) u x * habQ τ G (habLev τ p.2) v x) (3 / 2) volume
  set φ : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℕ × ℕ :=
    Sum.elim (fun q => (q.1 + q.2, q.1)) (fun q => (q.1, q.1 + q.2))
  have hφ : Function.Surjective φ := by
    rintro ⟨i, i'⟩
    rcases le_total i' i with hi | hi
    · exact ⟨Sum.inl (i', i - i'), by simp [φ, Nat.add_sub_cancel' hi]⟩
    · exact ⟨Sum.inr (i, i' - i), by simp [φ, Nat.add_sub_cancel' hi]⟩
  have h1 : ∀ m d, h (φ (Sum.inl (m, d))) ≤
      ENNReal.ofReal (min 1 ((habLev τ m / lam) ^ (1 / 3 : ℝ))) *
        eLpNorm (habQ τ F (habLev τ (m + d)) u) 6 volume *
        eLpNorm (habQ τ G (habLev τ m) v) 2 volume := fun m d => by
    simp only [h, φ, Sum.elim_inl, Nat.min_eq_right (Nat.le_add_right m d)]
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (eLpNorm_mul_le_six_two (aestronglyMeasurable_habQ _ _ _ _)
      (aestronglyMeasurable_habQ _ _ _ _))
  have h2 : ∀ m d, h (φ (Sum.inr (m, d))) ≤
      ENNReal.ofReal (min 1 ((habLev τ m / lam) ^ (1 / 3 : ℝ))) *
        eLpNorm (habQ τ G (habLev τ (m + d)) v) 6 volume *
        eLpNorm (habQ τ F (habLev τ m) u) 2 volume := fun m d => by
    simp only [h, φ, Sum.elim_inr, Nat.min_eq_left (Nat.le_add_right m d)]
    rw [mul_assoc, mul_comm (eLpNorm (habQ τ G _ v) 6 volume)]
    exact mul_le_mul' le_rfl (eLpNorm_mul_le_two_six (aestronglyMeasurable_habQ _ _ _ _)
      (aestronglyMeasurable_habQ _ _ _ _))
  calc ∑ i ∈ Finset.range J, ∑ i' ∈ Finset.range J, h (i, i')
      ≤ ∑' p, h p := by
        rw [← Finset.sum_product']
        exact Summable.sum_le_tsum _ (fun _ _ => zero_le) CompleteLattice.summable
    _ ≤ ∑' q, h (φ q) := tsum_le_tsum_comp_of_surjective hφ h
    _ = (∑' q, h (φ (Sum.inl q))) + ∑' q, h (φ (Sum.inr q)) :=
        Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable
    _ ≤ _ := by
        rw [tsum_prod', tsum_prod', two_mul]
        exact add_le_add
          ((tsum_le_tsum fun m => tsum_le_tsum fun d => h1 m d).trans
            (habLemma41_negFrame hτ hlam hFG u v))
          ((tsum_le_tsum fun m => tsum_le_tsum fun d => h2 m d).trans
            (habLemma41_negFrame_swap hτ hlam hFG u v))

theorem habLam_geom {τ : ℝ} (hτ : 0 < τ) (k : ℕ) (β : ℝ) :
    habLam τ k * (τ / habLam τ k) ^ β * ((habLam τ k)⁻¹ * (habLam τ k / τ) ^ (17 / 24 : ℝ)) =
      ((1 / 2 : ℝ) ^ (17 / 24 - β)) ^ k := by
  have hl := habLam_pos hτ k
  have hq : habLam τ k / τ = (1 / 2 : ℝ) ^ k := by
    unfold habLam; rw [one_div_pow]; field_simp
  have hq0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
  have h2 : τ / habLam τ k = ((1 / 2 : ℝ) ^ k)⁻¹ := by rw [← hq, inv_div]
  have hc : ∀ s : ℝ, ((1 / 2 : ℝ) ^ k) ^ s = ((1 / 2 : ℝ) ^ s) ^ k := fun s => by
    rw [← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ s) k,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  rw [h2, hq, Real.inv_rpow hq0.le]
  have : habLam τ k * (((1 / 2 : ℝ) ^ k) ^ β)⁻¹ *
      ((habLam τ k)⁻¹ * ((1 / 2 : ℝ) ^ k) ^ (17 / 24 : ℝ)) =
      ((1 / 2 : ℝ) ^ k) ^ (17 / 24 : ℝ) / ((1 / 2 : ℝ) ^ k) ^ β := by
    field_simp
  rw [this, ← Real.rpow_sub hq0, hc]

/-- The constant of the low/low bound for one coordinate. -/
def habLLConst (β : ℝ) : ℝ≥0∞ :=
  2 * ENNReal.ofReal (3 * (1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ))⁻¹) *
    (1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ (17 / 24 - β)))⁻¹

theorem habLLConst_ne_top {β : ℝ} (hβ : β < 17 / 24) : habLLConst β ≠ ⊤ := by
  unfold habLLConst
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) ?_
  refine ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 ?_).ne'
  rw [ENNReal.ofReal_lt_one]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)

/-- **Low/low, one coordinate.** -/
theorem habLLj_le {β : ℝ} {τ : ℝ} (hτ : 0 < τ) {F G : HabFrame}
    (hFG : IsNegFrame F G) (j : Fin 3) {f : R3 → ℂ} (hf : Measurable f)
    (hf3 : eLpNorm f 3 volume ≠ ⊤) (u v : 𝓢(R3, ℂ)) {S : ℝ≥0∞}
    (hS : ∀ k m, ENNReal.ofReal ((habLam τ k / τ) ^ β *
        max 1 ((habLam τ k / habLev τ m) ^ (1 / 3 : ℝ))) *
        eLpNorm (habT τ F k m j f) 3 volume ≤ S) :
    ‖∫ x, f x * habLLj τ F G j u v x‖ₑ ≤
      habLLConst β * S * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ G (1 / 2) v ^ (1 / 2 : ℝ) := by
  refine habLLj_le_of_pairs hτ F G j hf.aestronglyMeasurable hf3 u v fun J => ?_
  have hr1 : (1 / 2 : ℝ) ^ (5 / 24 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hC0 : 0 ≤ 3 * (1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ))⁻¹ := by
    have : 0 < 1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ) := by linarith
    positivity
  calc ∑ i ∈ Finset.range J, ∑ i' ∈ Finset.range J, ‖∫ x, f x * habPair τ F G j u v i i' x‖ₑ
      ≤ ∑ i ∈ Finset.range J, ∑ i' ∈ Finset.range J, ∑' k,
          ENNReal.ofReal (habLam τ k * (τ / habLam τ k) ^ β) * S *
          (ENNReal.ofReal (min 1 ((habLev τ (min i i') / habLam τ k) ^ (1 / 3 : ℝ))) *
            eLpNorm (fun x => habQ τ F (habLev τ i) u x * habQ τ G (habLev τ i') v x)
              (3 / 2) volume) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ =>
          habPairTerm_le_S hτ hFG i i' j hf hf3 u v hS
    _ = ∑' k, ENNReal.ofReal (habLam τ k * (τ / habLam τ k) ^ β) * S *
          ∑ i ∈ Finset.range J, ∑ i' ∈ Finset.range J,
            ENNReal.ofReal (min 1 ((habLev τ (min i i') / habLam τ k) ^ (1 / 3 : ℝ))) *
              eLpNorm (fun x => habQ τ F (habLev τ i) u x * habQ τ G (habLev τ i') v x)
                (3 / 2) volume := by
        simp_rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), Finset.mul_sum]
    _ ≤ ∑' k, ENNReal.ofReal (habLam τ k * (τ / habLam τ k) ^ β) * S *
          (2 * (ENNReal.ofReal (3 * (1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ))⁻¹ *
            ((habLam τ k)⁻¹ * (habLam τ k / τ) ^ (17 / 24 : ℝ))) *
            habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ G (1 / 2) v ^ (1 / 2 : ℝ))) :=
        tsum_le_tsum fun k => mul_le_mul' le_rfl (habPairs_le hτ (habLam_pos hτ k) hFG u v J)
    _ = ∑' k, (2 * ENNReal.ofReal (3 * (1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ))⁻¹) * S *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ G (1 / 2) v ^ (1 / 2 : ℝ))) *
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (17 / 24 - β)) ^ k := by
        refine tsum_congr fun k => ?_
        have hl := habLam_pos hτ k
        rw [ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_pow (by positivity), ← habLam_geom hτ k β,
          ENNReal.ofReal_mul (p := habLam τ k * (τ / habLam τ k) ^ β) (by positivity)]
        ring
    _ = habLLConst β * S * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) *
          habX τ G (1 / 2) v ^ (1 / 2 : ℝ) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; unfold habLLConst; ring

/-- **Haberman's Lemma 4.2, low/low part, at `n = 3`** (AH81 rung R4b-3). For `u` in
`X^{1/2}_ζ` (frame `F`) and `v` in `X^{1/2}_{-ζ}` (frame `G`, `IsNegFrame F G`), the low/low part
of `∫ ∇(u v) · a` is bounded by `C S ‖u‖ ‖v‖`, where `S` bounds every averaged multiplier
`T_{k,m,j} a_j` in `L³` with the weight `(λ_k/τ)^β max(1, (λ_k/ν_m)^{1/3})` of Haberman's (19).
`C` depends only on `β < 17/24`, not on `τ`, the frames or `a`. -/
theorem habLemma42_low {β : ℝ} (hβ : β < 17 / 24) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 0 < τ → ∀ {F G : HabFrame}, IsNegFrame F G →
      ∀ {a : R3 → R3}, Measurable a → eLpNorm a 3 volume ≠ ⊤ →
      ∀ (u v : 𝓢(R3, ℂ)) (S : ℝ≥0∞),
      (∀ k m j, ENNReal.ofReal ((habLam τ k / τ) ^ β *
          max 1 ((habLam τ k / habLev τ m) ^ (1 / 3 : ℝ))) *
          eLpNorm (habT τ F k m j (fun x => ((a x j : ℝ) : ℂ))) 3 volume ≤ S) →
      ‖∫ x, habLL τ F G a u v x‖ₑ ≤
        C * S * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ G (1 / 2) v ^ (1 / 2 : ℝ) := by
  refine ⟨3 * habLLConst β, ENNReal.mul_ne_top (by norm_num) (habLLConst_ne_top hβ), ?_⟩
  intro τ hτ F G hFG a ha ha3 u v S hS
  have hfm : ∀ j : Fin 3, Measurable fun x => ((a x j : ℝ) : ℂ) := fun j =>
    Complex.measurable_ofReal.comp ((EuclideanSpace.proj j).continuous.measurable.comp ha)
  have hf3 : ∀ j : Fin 3, eLpNorm (fun x => ((a x j : ℝ) : ℂ)) 3 volume ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ha3 (eLpNorm_mono (hfm j).aestronglyMeasurable (g := a) fun x => by
      rw [Complex.norm_real]; exact PiLp.norm_apply_le (a x) j)
  have hLm : ∀ H : HabFrame, MeasurableSet (habLow τ H) := fun H =>
    habTail_zero τ H ▸ measurableSet_habTail τ H 0
  have Lf := fun (H : HabFrame) (w : 𝓢(R3, ℂ)) =>
    habPiece_facts hτ H (hLm H) subset_rfl (𝓕 w : 𝓢(R3, ℂ))
  have hI : ∀ j : Fin 3, Integrable (fun x => ((a x j : ℝ) : ℂ) * habLLj τ F G j u v x) := by
    intro j
    have h1 := integrable_mul_mul (hfm j).aestronglyMeasurable (hf3 j) (Lf F u).1
      (ne_top_of_le_ne_top (habK_ne_top _ _) (Lf F u).2.1) (Lf G (∂_{habE j} v)).1
      (Lf G _).2.2
    have h2 := integrable_mul_mul (hfm j).aestronglyMeasurable (hf3 j) (Lf G v).1
      (ne_top_of_le_ne_top (habK_ne_top _ _) (Lf G v).2.1) (Lf F (∂_{habE j} u)).1
      (Lf F _).2.2
    refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, habLLj, habLowPart, mul_add]
  have e : (fun x => habLL τ F G a u v x) =
      fun x => ∑ j : Fin 3, ((a x j : ℝ) : ℂ) * habLLj τ F G j u v x := rfl
  rw [e, integral_finsetSum _ fun j _ => hI j]
  refine (eNorm_sum_le _ _).trans ?_
  calc ∑ j : Fin 3, ‖∫ x, ((a x j : ℝ) : ℂ) * habLLj τ F G j u v x‖ₑ
      ≤ ∑ _j : Fin 3, habLLConst β * S * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) *
          habX τ G (1 / 2) v ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun j _ =>
          habLLj_le hτ hFG j (hfm j) (hf3 j) u v fun k m => hS k m j
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

theorem integrable_habLL {τ : ℝ} (hτ : 0 < τ) (F G : HabFrame) {a : R3 → R3} (ha : Measurable a)
    (ha3 : eLpNorm a 3 volume ≠ ⊤) (u v : 𝓢(R3, ℂ)) :
    Integrable (fun x => habLL τ F G a u v x) := by
  have hfm : ∀ j : Fin 3, Measurable fun x => ((a x j : ℝ) : ℂ) := fun j =>
    Complex.measurable_ofReal.comp ((EuclideanSpace.proj j).continuous.measurable.comp ha)
  have hf3 : ∀ j : Fin 3, eLpNorm (fun x => ((a x j : ℝ) : ℂ)) 3 volume ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ha3 (eLpNorm_mono (hfm j).aestronglyMeasurable (g := a) fun x => by
      rw [Complex.norm_real]; exact PiLp.norm_apply_le (a x) j)
  have hLm : ∀ H : HabFrame, MeasurableSet (habLow τ H) := fun H =>
    habTail_zero τ H ▸ measurableSet_habTail τ H 0
  have Lf := fun (H : HabFrame) (w : 𝓢(R3, ℂ)) =>
    habPiece_facts hτ H (hLm H) subset_rfl (𝓕 w : 𝓢(R3, ℂ))
  have hI : ∀ j : Fin 3, Integrable (fun x => ((a x j : ℝ) : ℂ) * habLLj τ F G j u v x) := by
    intro j
    have h1 := integrable_mul_mul (hfm j).aestronglyMeasurable (hf3 j) (Lf F u).1
      (ne_top_of_le_ne_top (habK_ne_top _ _) (Lf F u).2.1) (Lf G (∂_{habE j} v)).1
      (Lf G _).2.2
    have h2 := integrable_mul_mul (hfm j).aestronglyMeasurable (hf3 j) (Lf G v).1
      (ne_top_of_le_ne_top (habK_ne_top _ _) (Lf G v).2.1) (Lf F (∂_{habE j} u)).1
      (Lf F _).2.2
    refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, habLLj, habLowPart, mul_add]
  have e : (fun x => habLL τ F G a u v x) =
      fun x => ∑ j : Fin 3, ((a x j : ℝ) : ℂ) * habLLj τ F G j u v x := rfl
  rw [e]
  exact integrable_finsetSum _ fun j _ => hI j

/-- **Haberman's Lemma 4.2 at `n = 3`** (AH81 rung R4b). For `u` in `X^{1/2}_ζ` (frame `F`), `v` in
`X^{1/2}_{-ζ}` (frame `G`, `IsNegFrame F G`) and measurable `a ∈ L³`,
`|∫ ∇(u v) · a| ≤ C (S + ‖a‖₃) ‖u‖_{X^{1/2}_ζ} ‖v‖_{X^{1/2}_{-ζ}}`, where `S` bounds the weighted
averaged multipliers `T_{k,m,j} a_j` as in `habLemma42_low`. Low/low part: `habLemma42_low`; the
rest: `habLemma42_split`. `C` depends only on `β < 17/24`. -/
theorem habLemma42 {β : ℝ} (hβ : β < 17 / 24) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 0 < τ → ∀ {F G : HabFrame}, IsNegFrame F G →
      ∀ {a : R3 → R3}, Measurable a → eLpNorm a 3 volume ≠ ⊤ →
      ∀ (u v : 𝓢(R3, ℂ)) (S : ℝ≥0∞),
      (∀ k m j, ENNReal.ofReal ((habLam τ k / τ) ^ β *
          max 1 ((habLam τ k / habLev τ m) ^ (1 / 3 : ℝ))) *
          eLpNorm (habT τ F k m j (fun x => ((a x j : ℝ) : ℂ))) 3 volume ≤ S) →
      ‖∫ x, fderiv ℝ (fun y => u y * v y) x (a x)‖ₑ ≤
        C * (S + eLpNorm a 3 volume) * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) *
          habX τ G (1 / 2) v ^ (1 / 2 : ℝ) := by
  obtain ⟨C1, hC1, h1⟩ := habLemma42_low hβ
  obtain ⟨C2, hC2, h2⟩ := habLemma42_split
  refine ⟨C1 + C2, ENNReal.add_ne_top.2 ⟨hC1, hC2⟩, ?_⟩
  intro τ hτ F G hFG a ha ha3 u v S hS
  set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ)
  set Y := habX τ G (1 / 2) v ^ (1 / 2 : ℝ)
  set A := eLpNorm a 3 volume
  have hg := integrable_habLL hτ F G ha ha3 u v
  by_cases hI : Integrable (fun x => fderiv ℝ (fun y => u y * v y) x (a x) - habLL τ F G a u v x)
  · have e : (fun x => fderiv ℝ (fun y => u y * v y) x (a x)) =
        fun x => habLL τ F G a u v x +
          (fderiv ℝ (fun y => u y * v y) x (a x) - habLL τ F G a u v x) :=
      funext fun x => by ring
    rw [e, integral_add hg hI]
    calc ‖(∫ x, habLL τ F G a u v x) +
          ∫ x, (fderiv ℝ (fun y => u y * v y) x (a x) - habLL τ F G a u v x)‖ₑ
        ≤ ‖∫ x, habLL τ F G a u v x‖ₑ +
            ∫⁻ x, ‖fderiv ℝ (fun y => u y * v y) x (a x) - habLL τ F G a u v x‖ₑ :=
          (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_integral_le_lintegral_eNorm _))
      _ ≤ C1 * S * X * Y + C2 * A * X * Y :=
          add_le_add (h1 hτ hFG ha ha3 u v S hS) (h2 hτ F G ha.aestronglyMeasurable u v)
      _ ≤ C1 * (S + A) * X * Y + C2 * (S + A) * X * Y := by
          gcongr
          · exact le_self_add
          · exact le_add_self
      _ = (C1 + C2) * (S + A) * X * Y := by ring
  · have hf : ¬ Integrable (fun x => fderiv ℝ (fun y => u y * v y) x (a x)) := fun hf =>
      hI (hf.sub hg)
    rw [integral_undef hf, eNorm_zero]
    exact zero_le

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
