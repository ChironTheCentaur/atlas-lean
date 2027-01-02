/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
public import MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D
public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-!
# Gauge-penalty localization in a scattering box (tensor rigidity rung 4e-i)

The gauge penalty of the SUV scattering-rigidity argument is the `H^{-3/2}_F` norm
`negThreeHalfSobolevNormSq3` of the divergence `δ u` of a symmetric 2-tensor `u`. This file
localizes it to the boxes of a partition of unity: the frozen penalty of a cut field `φ u` is
bounded by the cut-off true penalty `‖⟨D⟩^{-3/2}(φ δ^true u)‖²` plus explicit error terms.

## Main results

* `divScatCurvedOp_cut`: the exact Leibniz rule `δ_j(φ u) = φ δ_j u - (∇φ ⌟ u)_j`.
* `yuk_form`: the Yukawa–Parseval identity `∫ ⟨ζ⟩⁻² |𝓕 r|² = ∬ Y(z - z') r(z) r(z')`.
* `rateKernel_yKer`: the cutoff-weighted Yukawa kernel is a `RateKernel` at rate `F/2`.
* `exists_comm_bound`: the commutator `∇φ ⌟ u` costs `C G²(2+G)/R² · #S · Σ_{m∈S} Σ_i N(ψ_m u_i)`,
  a sum over the neighbour cutoffs `ψ_m` (with `Σ ψ_m² = 1` on `supp φ`) of the half-Sobolev
  norm `N = halfNorm (F²/4)`. It is not bounded by `N(φ u)`: `∇φ` lives at the edge of `supp φ`.
* `errOp_cut_bound`, `exists_errComm_bound`: the freezing errors, under the named multiplier
  hypothesis `NegSobMult`.
* `gauge_penalty_localization` (headline) and its summed form `sum_frozen_le_scatPenBox`, against
  the box-wise penalty `scatPenBox`.
* `commutator_term_needed` (control): a cut field with `φ δu ≡ 0` and positive penalty, so the
  commutator term cannot be dropped.

## What is not proved here

* `NegSobMult F c W` (a variable coefficient is a bounded multiplier on the `H^{-3/2}_F`
  quantity, with constant `W`, e.g. a Wiener-type norm of `c`) is a named hypothesis on each
  freezing coefficient. `negSobMult_const` shows it is satisfiable; discharging it for the chart
  coefficients is rung 4e-ii.
* `CutoffData` asks for the second-derivative bound `|∇∂φ| ≤ G/R²` and the neighbour family
  `ψ`; the box partition of rung 4a does not export these yet.
* The fields `u` are real-valued.

No mathematical novelty is claimed. The route follows Stefanov–Uhlmann–Vasy, *Inverting the local
geodesic X-ray transform on tensors*, J. Anal. Math. 136 (2018), and Uhlmann–Vasy, *The inverse
problem for the local geodesic ray transform*, Invent. Math. 205 (2016).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D

open MeasureTheory Filter Topology Real _root_.Complex
open scoped FourierTransform

open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
  (divScatCurvedOp coordDeriv negThreeHalfSobolevNormSq3)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (normSq3)
open MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D (RateKernel halfNorm
  exists_rate_form_bound)
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation (yukawaGreen3D fourier_yukawaGreen3D)
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-! ## The scalar penalty weight -/

/-- `⟨ζ⟩ = √(F² + Σ (2π ν_k)²)`, the weight of `negThreeHalfSobolevNormSq3`. -/
def jw (F : ℝ) (ν : E) : ℝ :=
  Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2)

/-- The scalar `H^{-3/2}_F` quantity `∫ ⟨ζ⟩⁻³ |𝓕 w|²`: one component of
`negThreeHalfSobolevNormSq3`. -/
def negSob3 (F : ℝ) (w : E → ℂ) : ℝ := ∫ ν : E, (1 / jw F ν ^ 3) * ‖𝓕 w ν‖ ^ 2

lemma sum_sq_coords (ν : E) :
    (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2 =
      4 * Real.pi ^ 2 * ‖ν‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]; ring

lemma jw_sq (F : ℝ) (ν : E) : jw F ν ^ 2 = F ^ 2 + 4 * Real.pi ^ 2 * ‖ν‖ ^ 2 := by
  rw [jw, Real.sq_sqrt (by positivity), add_assoc, add_assoc, ← add_assoc ((2 * π * ν 0) ^ 2),
    sum_sq_coords]

lemma jw_eq (F : ℝ) (ν : E) : jw F ν = Real.sqrt (F ^ 2 + 4 * Real.pi ^ 2 * ‖ν‖ ^ 2) := by
  rw [← jw_sq, Real.sqrt_sq (show 0 ≤ jw F ν from Real.sqrt_nonneg _)]

lemma F_le_jw {F : ℝ} (_hF : 0 < F) (ν : E) : F ≤ jw F ν := by
  rw [jw_eq]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖ν‖, Real.pi_pos])

lemma jw_pos {F : ℝ} (hF : 0 < F) (ν : E) : 0 < jw F ν := hF.trans_le (F_le_jw hF ν)

lemma continuous_jw (F : ℝ) : Continuous (jw F) := by
  unfold jw; fun_prop


/-! ## Fourier helpers -/

lemma fourier_add_fn {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) (ν : E) :
    𝓕 (fun x => f x + g x) ν = 𝓕 f ν + 𝓕 g ν := by
  change ∫ x, Real.fourierChar (-inner ℝ x ν) • (f x + g x) = _
  simp_rw [smul_add]
  exact integral_add
    (hf.mono ((Real.continuous_fourierChar.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) (.of_forall fun _ => by rw [Circle.norm_smul]))
    (hg.mono ((Real.continuous_fourierChar.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
      hg.aestronglyMeasurable) (.of_forall fun _ => by rw [Circle.norm_smul]))

lemma fourier_const_mul_fn (c : ℂ) (f : E → ℂ) (ν : E) :
    𝓕 (fun x => c * f x) ν = c * 𝓕 f ν := by
  change ∫ x, Real.fourierChar (-inner ℝ x ν) • (c * f x) = _
  have hrew : (fun x : E => Real.fourierChar (-inner ℝ x ν) • (c * f x)) =
      fun x => c * (Real.fourierChar (-inner ℝ x ν) • f x) := by
    funext x; simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hrew, integral_const_mul]
  rfl

lemma fourier_sum_fn {ι : Type*} (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ n ∈ s, Integrable (f n)) (ν : E) :
    𝓕 (fun x => ∑ n ∈ s, f n x) ν = ∑ n ∈ s, 𝓕 (f n) ν := by
  change ∫ x, Real.fourierChar (-inner ℝ x ν) • (∑ n ∈ s, f n x) = _
  simp_rw [Finset.smul_sum]
  refine integral_finsetSum s fun n hn => ?_
  exact (hf n hn).mono ((Real.continuous_fourierChar.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
      (hf n hn).aestronglyMeasurable) (.of_forall fun _ => by rw [Circle.norm_smul])

/-- A box field: continuous with compact support (so in `L¹ ∩ L²`). -/
def IsBoxFn (f : E → ℂ) : Prop := Continuous f ∧ HasCompactSupport f

lemma IsBoxFn.integrable {f : E → ℂ} (h : IsBoxFn f) : Integrable f :=
  h.1.integrable_of_hasCompactSupport h.2

lemma IsBoxFn.memLp {f : E → ℂ} (h : IsBoxFn f) : MemLp f 2 :=
  h.1.memLp_of_hasCompactSupport h.2

lemma IsBoxFn.add {f g : E → ℂ} (hf : IsBoxFn f) (hg : IsBoxFn g) :
    IsBoxFn fun x => f x + g x := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma IsBoxFn.mul_left {f : E → ℂ} (hf : IsBoxFn f) {c : E → ℂ} (hc : Continuous c) :
    IsBoxFn fun x => c x * f x := ⟨hc.mul hf.1, hf.2.mul_left⟩

lemma IsBoxFn.sum {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} (hf : ∀ n ∈ s, IsBoxFn (f n)) :
    IsBoxFn fun x => ∑ n ∈ s, f n x := by
  classical
  refine ⟨continuous_finsetSum s fun n hn => (hf n hn).1, ?_⟩
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).2.add
      (ih fun n hn => hf n (Finset.mem_insert_of_mem hn))

/-! ## Algebra of the scalar penalty -/

lemma integrable_negSob3 {F : ℝ} (hF : 0 < F) {f : E → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2) : Integrable fun ν => (1 / jw F ν ^ 3) * ‖𝓕 f ν‖ ^ 2 := by
  have hsq : Integrable fun ν => ‖𝓕 f ν‖ ^ 2 :=
    (memLp_two_fourier hf1 hf2).integrable_norm_pow two_ne_zero
  refine hsq.bdd_mul (c := 1 / F ^ 3) ?_ (.of_forall fun ν => ?_)
  · exact (continuous_const.div ((continuous_jw F).pow 3) fun ν =>
      (pow_pos (jw_pos hF ν) 3).ne').aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by have := jw_pos hF ν; positivity)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hF.le (F_le_jw hF ν) 3)

lemma negSob3_nonneg {F : ℝ} (hF : 0 < F) (f : E → ℂ) : 0 ≤ negSob3 F f :=
  integral_nonneg fun ν => by have := jw_pos hF ν; positivity

/-- `negSob3` of a finite sum: `≤ card s · Σ negSob3` (Cauchy–Schwarz). -/
lemma negSob3_sum_le {F : ℝ} (hF : 0 < F) {ι : Type*} (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ n ∈ s, IsBoxFn (f n)) :
    negSob3 F (fun x => ∑ n ∈ s, f n x) ≤ s.card * ∑ n ∈ s, negSob3 F (f n) := by
  unfold negSob3
  rw [← integral_finsetSum s fun n hn => integrable_negSob3 hF (hf n hn).integrable
    (hf n hn).memLp, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ν => by have := jw_pos hF ν; positivity)
    ((integrable_finsetSum s fun n hn => integrable_negSob3 hF (hf n hn).integrable
      (hf n hn).memLp).const_mul _) (.of_forall fun ν => ?_)
  simp only
  rw [fourier_sum_fn s (fun n hn => (hf n hn).integrable) ν, ← Finset.mul_sum, ← mul_assoc,
    mul_comm (s.card : ℝ), mul_assoc]
  have hw : 0 ≤ 1 / jw F ν ^ 3 := by have := jw_pos hF ν; positivity
  refine mul_le_mul_of_nonneg_left ?_ hw
  calc ‖∑ n ∈ s, 𝓕 (f n) ν‖ ^ 2 ≤ (∑ n ∈ s, ‖𝓕 (f n) ν‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ s.card * ∑ n ∈ s, ‖𝓕 (f n) ν‖ ^ 2 := sq_sum_le_card_mul_sum_sq

/-- The split with a free parameter: `negSob3 (f + g) ≤ (1 + ε) negSob3 f + (1 + ε⁻¹) negSob3 g`. -/
lemma negSob3_add_le {F ε : ℝ} (hF : 0 < F) (hε : 0 < ε) {f g : E → ℂ} (hf : IsBoxFn f)
    (hg : IsBoxFn g) :
    negSob3 F (fun x => f x + g x) ≤ (1 + ε) * negSob3 F f + (1 + ε⁻¹) * negSob3 F g := by
  unfold negSob3
  have i1 := integrable_negSob3 hF hf.integrable hf.memLp
  have i2 := integrable_negSob3 hF hg.integrable hg.memLp
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
    (i2.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun ν => by have := jw_pos hF ν; positivity)
    ((i1.const_mul _).add (i2.const_mul _)) (.of_forall fun ν => ?_)
  simp only
  rw [fourier_add_fn hf.integrable hg.integrable ν]
  have hw : 0 ≤ 1 / jw F ν ^ 3 := by have := jw_pos hF ν; positivity
  have key : ‖𝓕 f ν + 𝓕 g ν‖ ^ 2 ≤ (1 + ε) * ‖𝓕 f ν‖ ^ 2 + (1 + ε⁻¹) * ‖𝓕 g ν‖ ^ 2 := by
    set a := ‖𝓕 f ν‖; set b := ‖𝓕 g ν‖
    have h1 : ‖𝓕 f ν + 𝓕 g ν‖ ^ 2 ≤ (a + b) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have h2 : (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + ε⁻¹) * b ^ 2 := by
      have : 0 ≤ (ε * a - b) ^ 2 / ε := by positivity
      have e : (1 + ε) * a ^ 2 + (1 + ε⁻¹) * b ^ 2 - (a + b) ^ 2 = (ε * a - b) ^ 2 / ε := by
        field_simp; ring
      linarith
    exact h1.trans h2
  nlinarith [mul_le_mul_of_nonneg_left key hw]

lemma negSob3_const_mul (F : ℝ) (c : ℂ) (f : E → ℂ) :
    negSob3 F (fun x => c * f x) = ‖c‖ ^ 2 * negSob3 F f := by
  unfold negSob3
  rw [← integral_const_mul]
  congr 1; funext ν
  rw [fourier_const_mul_fn, norm_mul, mul_pow]; ring

/-- `⟨ζ⟩⁻³ ≤ ⟨ζ⟩⁻² / F`: the penalty is below the Yukawa (order `-2`) form. -/
lemma negSob3_le_yuk {F : ℝ} (hF : 0 < F) {f : E → ℂ} (hf : IsBoxFn f) :
    negSob3 F f ≤ F⁻¹ * ∫ ν, (jw F ν ^ 2)⁻¹ * ‖𝓕 f ν‖ ^ 2 := by
  have hsq : Integrable fun ν => ‖𝓕 f ν‖ ^ 2 :=
    (memLp_two_fourier hf.integrable hf.memLp).integrable_norm_pow two_ne_zero
  have i2 : Integrable fun ν => (jw F ν ^ 2)⁻¹ * ‖𝓕 f ν‖ ^ 2 := by
    refine hsq.bdd_mul (c := (F ^ 2)⁻¹) ?_ (.of_forall fun ν => ?_)
    · exact (((continuous_jw F).pow 2).inv₀ fun ν =>
        (pow_pos (jw_pos hF ν) 2).ne').aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by have := jw_pos hF ν; positivity)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hF.le (F_le_jw hF ν) 2)
  unfold negSob3
  rw [← integral_const_mul]
  refine integral_mono (integrable_negSob3 hF hf.integrable hf.memLp) (i2.const_mul _)
    fun ν => ?_
  have hj := jw_pos hF ν
  have hFj := F_le_jw hF ν
  have : 1 / jw F ν ^ 3 ≤ F⁻¹ * (jw F ν ^ 2)⁻¹ := by
    rw [one_div, show jw F ν ^ 3 = jw F ν * jw F ν ^ 2 by ring, mul_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hF hFj) (by positivity)
  simp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- `halfNorm (F²/4)` in terms of `jw`: `√(F²/4 + π²|ν|²) = jw / 2`. -/
lemma halfWeight_eq {F : ℝ} (ν : E) :
    Real.sqrt (F ^ 2 / 4 + Real.pi ^ 2 * ‖ν‖ ^ 2) = jw F ν / 2 := by
  rw [jw_eq, show F ^ 2 / 4 + π ^ 2 * ‖ν‖ ^ 2 = (F ^ 2 + 4 * π ^ 2 * ‖ν‖ ^ 2) / 2 ^ 2 by ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]

lemma halfNorm_eq {F : ℝ} (r : E → ℝ) :
    halfNorm (F ^ 2 / 4) r = 2 * ∫ ν, ‖𝓕 (fun x => (r x : ℂ)) ν‖ ^ 2 / jw F ν := by
  unfold halfNorm
  rw [← integral_const_mul]
  congr 1; funext ν
  rw [halfWeight_eq]; field_simp

lemma negSob3_le_halfNorm {F : ℝ} (hF : 0 < F) {r : E → ℝ} (hr : IsBoxFn fun x => (r x : ℂ)) :
    negSob3 F (fun x => (r x : ℂ)) ≤ (2 * F ^ 2)⁻¹ * halfNorm (F ^ 2 / 4) r := by
  have hsq : Integrable fun ν => ‖𝓕 (fun x => (r x : ℂ)) ν‖ ^ 2 :=
    (memLp_two_fourier hr.integrable hr.memLp).integrable_norm_pow two_ne_zero
  have i2 : Integrable fun ν => ‖𝓕 (fun x => (r x : ℂ)) ν‖ ^ 2 / jw F ν := by
    refine (hsq.bdd_mul (c := F⁻¹) ?_ (.of_forall fun ν => ?_)).congr
      (.of_forall fun ν => by simp only; rw [div_eq_inv_mul])
    · exact ((continuous_jw F).inv₀ fun ν => (jw_pos hF ν).ne').aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (jw_pos hF ν).le)]
      exact inv_anti₀ hF (F_le_jw hF ν)
  rw [halfNorm_eq, ← mul_assoc, show (2 * F ^ 2)⁻¹ * 2 = (F ^ 2)⁻¹ by field_simp,
    ← integral_const_mul]
  unfold negSob3
  refine integral_mono (integrable_negSob3 hF hr.integrable hr.memLp) (i2.const_mul _)
    fun ν => ?_
  have hj := jw_pos hF ν
  have hFj := F_le_jw hF ν
  simp only
  have key : 1 / jw F ν ^ 3 ≤ (F ^ 2)⁻¹ * (jw F ν)⁻¹ := by
    rw [one_div, show jw F ν ^ 3 = jw F ν ^ 2 * jw F ν by ring, mul_inv]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_left₀ hF.le hFj 2))
      (inv_nonneg.2 hj.le)
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_right key (sq_nonneg _)) ?_
  ring


/-! ## The commutator `[δ, φ] = -∇φ ⌟` of the frozen divergence -/

/-- The partial derivative `∂_k φ` of a real cutoff. -/
def dphi (φ : E → ℝ) (k : Fin 3) (x : E) : ℝ := fderiv ℝ φ x (EuclideanSpace.single k (1 : ℝ))

/-- The contraction `∇φ ⌟ u` in the orthonormal basis `(u₀₀, u₁₁, u₂₂, √2u₀₁, √2u₀₂, √2u₁₂)`. -/
def gradContract (φ : E → ℝ) (u : Fin 6 → E → ℂ) : Fin 3 → E → ℂ :=
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  fun j x => match j with
    | 0 => (dphi φ 0 x : ℂ) * u 0 x + ((dphi φ 1 x : ℂ) * u 3 x + (dphi φ 2 x : ℂ) * u 4 x) / s2
    | 1 => (dphi φ 1 x : ℂ) * u 1 x + ((dphi φ 0 x : ℂ) * u 3 x + (dphi φ 2 x : ℂ) * u 5 x) / s2
    | 2 => (dphi φ 2 x : ℂ) * u 2 x + ((dphi φ 0 x : ℂ) * u 4 x + (dphi φ 1 x : ℂ) * u 5 x) / s2

/-- The tensor field `φ • u`. -/
def cut (φ : E → ℝ) (u : Fin 6 → E → ℂ) : Fin 6 → E → ℂ := fun i x => (φ x : ℂ) * u i x

lemma coordDeriv_mul {φ : E → ℝ} {f : E → ℂ} {x : E} (hφ : DifferentiableAt ℝ φ x)
    (hf : DifferentiableAt ℝ f x) (k : Fin 3) :
    coordDeriv k (fun y => (φ y : ℂ) * f y) x =
      (φ x : ℂ) * coordDeriv k f x + (dphi φ k x : ℂ) * f x := by
  have hφc : HasFDerivAt (fun y => (φ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt
  have h := hφc.mul hf.hasFDerivAt
  unfold coordDeriv
  rw [show (fun y => (φ y : ℂ) * f y) = (fun y => (φ y : ℂ)) * f from rfl, h.fderiv]
  simp [dphi, smul_eq_mul]
  ring

/-- **The exact Leibniz rule for the frozen divergence**: `δ_j(φ u) = φ δ_j u - ∇φ ⌟ u`. -/
theorem divScatCurvedOp_cut (F a₁ a₂ b : ℝ) {φ : E → ℝ} {u : Fin 6 → E → ℂ}
    (hφ : Differentiable ℝ φ) (hu : ∀ i, Differentiable ℝ (u i)) (j : Fin 3) (x : E) :
    divScatCurvedOp F a₁ a₂ b (cut φ u) j x =
      (φ x : ℂ) * divScatCurvedOp F a₁ a₂ b u j x - gradContract φ u j x := by
  have hd : ∀ i k, coordDeriv k (cut φ u i) x =
      (φ x : ℂ) * coordDeriv k (u i) x + (dphi φ k x : ℂ) * u i x := fun i k =>
    coordDeriv_mul (hφ x) (hu i x) k
  fin_cases j <;> simp only [divScatCurvedOp, gradContract, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, hd] <;> simp only [cut] <;> ring


/-! ## The Yukawa kernel with cutoff factors is a `RateKernel` -/

/-- The real Yukawa kernel `e^{-F|s|} / (4π|s|)`, the kernel of `(F² - Δ)⁻¹` on `ℝ³`. -/
def yr (F : ℝ) (s : E) : ℝ := Real.exp (-F * ‖s‖) / (4 * Real.pi * ‖s‖)

/-- The radial profile `g(t) = e^{-Ft} / (4πt)`. -/
def gY (F t : ℝ) : ℝ := Real.exp (-F * t) / (4 * Real.pi * t)

lemma yr_eq (F : ℝ) (s : E) : yr F s = gY F ‖s‖ := rfl

lemma hasDerivAt_gY (F : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (gY F) (-(Real.exp (-F * t) * (F * t + 1)) / (4 * Real.pi * t ^ 2)) t := by
  have h1 : HasDerivAt (fun t => Real.exp (-F * t)) (Real.exp (-F * t) * (-F)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-F)).exp
  have h2 : HasDerivAt (fun t => 4 * Real.pi * t) (4 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * Real.pi)
  have h4 : 4 * Real.pi * t ≠ 0 := by positivity
  have := h1.div h2 h4
  convert this using 1
  · rfl
  · field_simp
    ring

/-- `x e^{-x} ≤ 1`. -/
lemma mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 :=
  (Real.mul_exp_neg_le_exp_neg_one x).trans (Real.exp_le_one_iff.2 (by norm_num))

lemma abs_gY_le {F t : ℝ} (hF : 0 < F) (ht : 0 < t) :
    |gY F t| ≤ (4 * Real.pi)⁻¹ * Real.exp (-(F / 2 * t)) * t⁻¹ := by
  unfold gY
  rw [abs_of_nonneg (by positivity), div_eq_mul_inv, mul_inv]
  have : Real.exp (-F * t) ≤ Real.exp (-(F / 2 * t)) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc Real.exp (-F * t) * ((4 * Real.pi)⁻¹ * t⁻¹)
      ≤ Real.exp (-(F / 2 * t)) * ((4 * Real.pi)⁻¹ * t⁻¹) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

/-- `|g(t)| ≤ (2/F)/(4π) · e^{-Ft/2} / t²`. -/
lemma abs_gY_le' {F t : ℝ} (hF : 0 < F) (ht : 0 < t) :
    |gY F t| ≤ (4 * Real.pi)⁻¹ * (2 / F) * Real.exp (-(F / 2 * t)) * (t ^ 2)⁻¹ := by
  unfold gY
  rw [abs_of_nonneg (by positivity)]
  have hx := mul_exp_neg_le_one (F / 2 * t)
  have e : Real.exp (-F * t) = Real.exp (-(F / 2 * t)) * Real.exp (-(F / 2 * t)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hE := Real.exp_pos (-(F / 2 * t))
  rw [div_le_iff₀ (by positivity)]
  have : t * Real.exp (-(F / 2 * t)) ≤ 2 / F := by
    rw [le_div_iff₀ hF]; nlinarith
  calc Real.exp (-(F / 2 * t)) * Real.exp (-(F / 2 * t))
      = Real.exp (-(F / 2 * t)) * (t * Real.exp (-(F / 2 * t))) / t := by field_simp
    _ ≤ Real.exp (-(F / 2 * t)) * (2 / F) / t := by gcongr
    _ = _ := by field_simp

lemma abs_deriv_gY_le {F t : ℝ} (hF : 0 < F) (ht : 0 < t) :
    |-(Real.exp (-F * t) * (F * t + 1)) / (4 * Real.pi * t ^ 2)| ≤
      (4 * Real.pi)⁻¹ * 3 * Real.exp (-(F / 2 * t)) * (t ^ 2)⁻¹ := by
  rw [abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hx := mul_exp_neg_le_one (F / 2 * t)
  have e : Real.exp (-F * t) = Real.exp (-(F / 2 * t)) * Real.exp (-(F / 2 * t)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hE := Real.exp_pos (-(F / 2 * t))
  have hE1 : Real.exp (-(F / 2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have : Real.exp (-(F / 2 * t)) * (F * t + 1) ≤ 3 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  calc Real.exp (-(F / 2 * t)) * Real.exp (-(F / 2 * t)) * (F * t + 1)
      = Real.exp (-(F / 2 * t)) * (Real.exp (-(F / 2 * t)) * (F * t + 1)) := by ring
    _ ≤ Real.exp (-(F / 2 * t)) * 3 := by gcongr
    _ = _ := by field_simp

lemma hasFDerivAt_yr {F : ℝ} {s : E} (hs : s ≠ 0) :
    HasFDerivAt (yr F)
      ((-(Real.exp (-F * ‖s‖) * (F * ‖s‖ + 1)) / (4 * Real.pi * ‖s‖ ^ 2)) •
        fderiv ℝ (fun s : E => ‖s‖) s) s := by
  have hn : HasFDerivAt (fun s : E => ‖s‖) (fderiv ℝ (fun s : E => ‖s‖) s) s :=
    ((contDiffAt_norm (𝕜 := ℝ) (n := 1) hs).differentiableAt one_ne_zero).hasFDerivAt
  exact (hasDerivAt_gY F (norm_ne_zero_iff.2 hs)).comp_hasFDerivAt s hn

lemma norm_fderiv_norm_le (s : E) : ‖fderiv ℝ (fun s : E => ‖s‖) s‖ ≤ 1 := by
  have : LipschitzWith 1 (fun s : E => ‖s‖) := lipschitzWith_one_norm
  simpa using norm_fderiv_le_of_lipschitz ℝ this (x₀ := s)

lemma contDiffAt_yr {F : ℝ} {s : E} (hs : s ≠ 0) : ContDiffAt ℝ 1 (yr F) s := by
  have hn : ContDiffAt ℝ 1 (fun s : E => ‖s‖) s := contDiffAt_norm (𝕜 := ℝ) hs
  have hn0 : 4 * Real.pi * ‖s‖ ≠ 0 := by have := norm_pos_iff.2 hs; positivity
  unfold yr
  exact ((contDiffAt_const.mul hn).exp).div (contDiffAt_const.mul hn) hn0

/-- The kernel `a(z) Y(z - z') b(z')`. -/
def yKer (F : ℝ) (a b : E → ℝ) (p : E × E) : ℝ := a p.1 * yr F (p.1 - p.2) * b p.2

lemma norm_fst_sub_snd_le : ‖(ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)‖
    ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p => ?_
  simp only [sub_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  calc ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
    _ ≤ ‖p‖ + ‖p‖ := add_le_add (norm_fst_le p) (norm_snd_le p)
    _ = 2 * ‖p‖ := by ring

/-- **The cutoff Yukawa kernel is a `RateKernel` at rate `F/2`.** -/
theorem rateKernel_yKer {F α α' β β' : ℝ} (hF : 0 < F) {a b : E → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hα : ∀ z, |a z| ≤ α)
    (hα' : ∀ z, ‖fderiv ℝ a z‖ ≤ α')
    (hβ : ∀ z, |b z| ≤ β) (hβ' : ∀ z, ‖fderiv ℝ b z‖ ≤ β') :
    RateKernel (F / 2) (yKer F a b)
      ((4 * Real.pi)⁻¹ * ((α' * β + α * β') * (2 / F) + 6 * (α * β))) := by
  have hα0 : 0 ≤ α := (abs_nonneg _).trans (hα 0)
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ 0)
  have hα'0 : 0 ≤ α' := (norm_nonneg _).trans (hα' 0)
  have hβ'0 : 0 ≤ β' := (norm_nonneg _).trans (hβ' 0)
  have hpi : 0 < 4 * Real.pi := by positivity
  refine ⟨by positivity, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hs : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
    unfold yKer
    exact ((ha.contDiffAt.comp p contDiffAt_fst).mul
      ((contDiffAt_yr hs).comp p (contDiffAt_fst.sub contDiffAt_snd))).mul
      (hb.contDiffAt.comp p contDiffAt_snd)
  · have hs : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    unfold yKer
    rw [abs_mul, abs_mul, yr_eq]
    have hg := abs_gY_le hF hs
    calc |a p.1| * |gY F ‖p.1 - p.2‖| * |b p.2|
        ≤ α * ((4 * Real.pi)⁻¹ * Real.exp (-(F / 2 * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹) * β := by
          gcongr
          · exact hα _
          · exact hβ _
      _ ≤ _ := by
          have : α * β ≤ (α' * β + α * β') * (2 / F) + 6 * (α * β) := by
            have : 0 ≤ (α' * β + α * β') * (2 / F) := by positivity
            nlinarith [mul_nonneg hα0 hβ0]
          have hE : 0 ≤ Real.exp (-(F / 2 * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹ := by positivity
          calc α * ((4 * Real.pi)⁻¹ * Real.exp (-(F / 2 * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹) * β
              = (4 * Real.pi)⁻¹ * (α * β) *
                  (Real.exp (-(F / 2 * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹) := by ring
            _ ≤ (4 * Real.pi)⁻¹ * ((α' * β + α * β') * (2 / F) + 6 * (α * β)) *
                  (Real.exp (-(F / 2 * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹) := by gcongr
            _ = _ := by ring
  · have hsne : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
    have hs : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hsne
    set r := ‖p.1 - p.2‖
    set L := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
    set dY := (-(Real.exp (-F * r) * (F * r + 1)) / (4 * Real.pi * r ^ 2)) •
        fderiv ℝ (fun s : E => ‖s‖) (p.1 - p.2)
    have hA : HasFDerivAt (fun q : E × E => a q.1)
        ((fderiv ℝ a p.1).comp (ContinuousLinearMap.fst ℝ E E)) p :=
      ((ha.differentiable one_ne_zero) p.1).hasFDerivAt.comp p hasFDerivAt_fst
    have hB : HasFDerivAt (fun q : E × E => b q.2)
        ((fderiv ℝ b p.2).comp (ContinuousLinearMap.snd ℝ E E)) p :=
      ((hb.differentiable one_ne_zero) p.2).hasFDerivAt.comp p hasFDerivAt_snd
    have hL : HasFDerivAt (fun q : E × E => q.1 - q.2) L p :=
      hasFDerivAt_fst.sub hasFDerivAt_snd
    have hY : HasFDerivAt (fun q : E × E => yr F (q.1 - q.2)) (dY.comp L) p :=
      HasFDerivAt.comp (g := yr F) p (hasFDerivAt_yr hsne) hL
    have hK := (hA.mul hY).mul hB
    have hfd : fderiv ℝ (yKer F a b) p = _ := hK.fderiv
    rw [hfd]
    have hdY : ‖dY‖ ≤ (4 * Real.pi)⁻¹ * 3 * Real.exp (-(F / 2 * r)) * (r ^ 2)⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ (4 * Real.pi)⁻¹ * 3 * Real.exp (-(F / 2 * r)) * (r ^ 2)⁻¹ * 1 :=
            mul_le_mul (abs_deriv_gY_le hF hs) (norm_fderiv_norm_le _) (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    have hYv : |yr F (p.1 - p.2)| ≤
        (4 * Real.pi)⁻¹ * (2 / F) * Real.exp (-(F / 2 * r)) * (r ^ 2)⁻¹ := by
      rw [yr_eq]; exact abs_gY_le' hF hs
    have hLn := norm_fst_sub_snd_le
    have hfst : ‖ContinuousLinearMap.fst ℝ E E‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ E E
    have hsnd : ‖ContinuousLinearMap.snd ℝ E E‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ E E
    set Ex := (4 * Real.pi)⁻¹ * Real.exp (-(F / 2 * r)) * (r ^ 2)⁻¹
    have hEx : 0 ≤ Ex := by positivity
    have t1 : ‖(fderiv ℝ a p.1).comp (ContinuousLinearMap.fst ℝ E E)‖ ≤ α' :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by simpa using mul_le_mul (hα' p.1) hfst (norm_nonneg _) hα'0)
    have t2 : ‖(fderiv ℝ b p.2).comp (ContinuousLinearMap.snd ℝ E E)‖ ≤ β' :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by simpa using mul_le_mul (hβ' p.2) hsnd (norm_nonneg _) hβ'0)
    have t3 : ‖dY.comp L‖ ≤ 2 * (3 * Ex) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        calc ‖dY‖ * ‖L‖ ≤ (3 * Ex) * 2 := by
              refine mul_le_mul (hdY.trans_eq (by ring)) hLn (norm_nonneg _) (by positivity)
          _ = _ := by ring)
    have hYv' : |yr F (p.1 - p.2)| ≤ (2 / F) * Ex := hYv.trans_eq (by ring)
    calc ‖(a p.1 * yr F (p.1 - p.2)) • (fderiv ℝ b p.2).comp (ContinuousLinearMap.snd ℝ E E) +
          b p.2 • (a p.1 • dY.comp L + yr F (p.1 - p.2) •
            (fderiv ℝ a p.1).comp (ContinuousLinearMap.fst ℝ E E))‖
        ≤ |a p.1| * |yr F (p.1 - p.2)| * β' +
            |b p.2| * (|a p.1| * (2 * (3 * Ex)) + |yr F (p.1 - p.2)| * α') := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left t2 (by positivity)
          · rw [norm_smul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
              (abs_nonneg _)
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left t3 (abs_nonneg _)
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left t1 (abs_nonneg _)
      _ ≤ α * ((2 / F) * Ex) * β' + β * (α * (2 * (3 * Ex)) + ((2 / F) * Ex) * α') := by
          gcongr
          · exact hα _
          · exact hβ _
          · exact hα _
      _ = (4 * Real.pi)⁻¹ * ((α' * β + α * β') * (2 / F) + 6 * (α * β)) *
            Real.exp (-(F / 2 * r)) * (r ^ 2)⁻¹ := by
          simp only [Ex]; ring


/-! ## The Yukawa form identity -/

/-- **Yukawa–Parseval**: for a real box field `r`,
`∫ ⟨ζ⟩⁻² |𝓕 r|² = ∬ Y(z - z') r(z) r(z')`, `Y = e^{-F|s|}/(4π|s|)`. -/
theorem yuk_form {F : ℝ} (hF : 0 < F) {r : E → ℝ} (hr : IsBoxFn fun x => (r x : ℂ))
    (hint : Integrable fun p : E × E => yr F (p.1 - p.2) * (r p.1 * r p.2)) :
    ∫ ν, (jw F ν ^ 2)⁻¹ * ‖𝓕 (fun x => (r x : ℂ)) ν‖ ^ 2 =
      ∫ p : E × E, yr F (p.1 - p.2) * (r p.1 * r p.2) := by
  set W : E → ℂ := fun x => (r x : ℂ)
  set G : E → ℂ := yukawaGreen3D F
  have hW1 : Integrable W := hr.integrable
  have hW2 : MemLp W 2 := hr.memLp
  have hG1 : Integrable G := (fourier_yukawaGreen3D hF 0).1
  set C : E → ℂ := MeasureTheory.convolution G W (ContinuousLinearMap.mul ℂ ℂ) volume
  have hC1 : Integrable C := hG1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hW1
  obtain ⟨M, hM⟩ := hr.2.exists_bound_of_continuous hr.1
  have hCx : ∀ x, C x = ∫ t, G t * W (x - t) := fun x => by
    simp [C, MeasureTheory.convolution_def]
  have hCb : ∀ x, ‖C x‖ ≤ (∫ t, ‖G t‖) * M := fun x => by
    rw [hCx, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hG1.norm.mul_const M) (.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hC2 : MemLp C 2 := by
    refine (memLp_two_iff_integrable_sq_norm hC1.aestronglyMeasurable).2 ?_
    refine (hC1.norm.const_mul ((∫ t, ‖G t‖) * M)).mono'
      (hC1.aestronglyMeasurable.norm.pow 2) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (hCb x) (norm_nonneg _)
  have hpar := integral_conj_mul_fourier_eq hW1 hW2 hC1 hC2
  have hFC : ∀ ν, 𝓕 C ν = (((jw F ν ^ 2)⁻¹ : ℝ) : ℂ) * 𝓕 W ν := fun ν => by
    have h1 := Real.fourier_mul_convolution_eq hG1 hW1 ν
    rw [show 𝓕 G ν = _ from (fourier_yukawaGreen3D hF ν).2] at h1
    change 𝓕 (MeasureTheory.convolution G W (ContinuousLinearMap.mul ℂ ℂ) volume) ν = _
    rw [h1, jw_sq]
    push_cast; ring
  have lhs : ∫ ν, starRingEnd ℂ (𝓕 W ν) * 𝓕 C ν =
      ((∫ ν, (jw F ν ^ 2)⁻¹ * ‖𝓕 W ν‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun ν => ?_)
    simp only [hFC]
    rw [mul_left_comm, Complex.conj_mul']
    push_cast; ring
  have rhs : ∫ x, starRingEnd ℂ (W x) * C x =
      ((∫ p : E × E, yr F (p.1 - p.2) * (r p.1 * r p.2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have hc : Integrable fun p : E × E => ((yr F (p.1 - p.2) * (r p.1 * r p.2) : ℝ) : ℂ) :=
      hint.ofReal
    rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hc)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [W]
    rw [Complex.conj_ofReal, hCx, ← integral_const_mul]
    rw [← integral_sub_left_eq_self (fun t => (r x : ℂ) * (G t * (r (x - t) : ℂ))) volume x]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [G, yukawaGreen3D, sub_sub_cancel]
    push_cast [yr]; ring
  have h := lhs.symm.trans (hpar.trans rhs)
  exact Complex.ofReal_injective h


/-! ## The commutator core: cutoff-weighted sums are small in the penalty norm -/

lemma halfNorm_nonneg (lam : ℝ) (r : E → ℝ) : 0 ≤ halfNorm lam r :=
  integral_nonneg fun ν => by positivity

/-- **Commutator core.** For real `C¹` weights `a_n` with `|a_n| ≤ α`, `|∇a_n| ≤ α'` and real
box fields `ρ_n`, `negSob3 (Σ a_n ρ_n) ≤ C (α² + α α') · #s · Σ_n halfNorm(ρ_n)`, `C = C(F)`. -/
theorem exists_comm_core {F : ℝ} (hF : 0 < F) : ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} (s : Finset ι) (a ρ : ι → E → ℝ) (α α' : ℝ), 0 ≤ α → 0 ≤ α' →
      (∀ n, ContDiff ℝ 1 (a n)) → (∀ n z, |a n z| ≤ α) → (∀ n z, ‖fderiv ℝ (a n) z‖ ≤ α') →
      (∀ n, IsBoxFn fun x => (ρ n x : ℂ)) →
      negSob3 F (fun x => ((∑ n ∈ s, a n x * ρ n x : ℝ) : ℂ)) ≤
        C * (α ^ 2 + α * α') * s.card * ∑ n ∈ s, halfNorm (F ^ 2 / 4) (ρ n) := by
  obtain ⟨C₀, hC₀, hS⟩ := exists_rate_form_bound (lam := F ^ 2 / 4) (c := F / 2)
    (by positivity) (by positivity)
  refine ⟨F⁻¹ * C₀ * 2 * ((4 * Real.pi)⁻¹ * (4 / F + 6)), by positivity, ?_⟩
  intro ι s a ρ α α' hα0 hα'0 ha hα hα' hρ
  set A : ℝ := (4 * Real.pi)⁻¹ * ((α' * α + α * α') * (2 / F) + 6 * (α * α))
  have hK : ∀ n m, RateKernel (F / 2) (yKer F (a n) (a m)) A := fun n m =>
    rateKernel_yKer hF (ha n) (ha m) (hα n) (hα' n) (hα m) (hα' m)
  have hρ1 : ∀ n, Integrable (ρ n) := fun n => by
    have := (hρ n).integrable.re; simpa using this
  have hρ2 : ∀ n, MemLp (ρ n) 2 := fun n => by
    have := (hρ n).memLp.re; simpa using this
  have hpair := fun n m => hS _ _ (hK n m) (ρ n) (ρ m) (hρ1 n) (hρ2 n) (hρ1 m) (hρ2 m)
  set w : E → ℝ := fun x => ∑ n ∈ s, a n x * ρ n x
  have hw : IsBoxFn fun x => (w x : ℂ) := by
    have := IsBoxFn.sum s (f := fun n x => ((a n x : ℝ) : ℂ) * (ρ n x : ℂ)) fun n _ =>
      (hρ n).mul_left (Complex.continuous_ofReal.comp (ha n).continuous)
    refine ⟨?_, ?_⟩
    · simpa [w] using this.1
    · simpa [w] using this.2
  have hexp : (fun p : E × E => yr F (p.1 - p.2) * (w p.1 * w p.2)) =
      fun p => ∑ n ∈ s, ∑ m ∈ s, yKer F (a n) (a m) p * (ρ n p.1 * ρ m p.2) := by
    funext p
    simp only [w, yKer]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hint : Integrable fun p : E × E => yr F (p.1 - p.2) * (w p.1 * w p.2) := by
    rw [hexp]
    exact integrable_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => (hpair n m).1
  have hN : ∀ n, 0 ≤ halfNorm (F ^ 2 / 4) (ρ n) := fun n => halfNorm_nonneg _ _
  have hbound : |∫ p : E × E, yr F (p.1 - p.2) * (w p.1 * w p.2)| ≤
      C₀ * A * (2 * s.card * ∑ n ∈ s, halfNorm (F ^ 2 / 4) (ρ n)) := by
    rw [hexp, integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => (hpair n m).1]
    simp_rw [integral_finsetSum _ fun m _ => (hpair _ m).1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => (hpair n m).2).trans ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    apply le_of_eq; ring
  have hA : A ≤ (4 * Real.pi)⁻¹ * (4 / F + 6) * (α ^ 2 + α * α') := by
    simp only [A]
    have : (α' * α + α * α') * (2 / F) + 6 * (α * α) ≤ (4 / F + 6) * (α ^ 2 + α * α') := by
      have h1 : 0 ≤ 4 / F * α ^ 2 := by positivity
      have h2 : 0 ≤ 6 * (α * α') := by positivity
      have e : (α' * α + α * α') * (2 / F) + 6 * (α * α) =
          4 / F * (α * α') + 6 * α ^ 2 := by ring
      rw [e]; nlinarith
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this (by positivity)
  have hsum0 : 0 ≤ ∑ n ∈ s, halfNorm (F ^ 2 / 4) (ρ n) := Finset.sum_nonneg fun n _ => hN n
  calc negSob3 F (fun x => (w x : ℂ))
      ≤ F⁻¹ * ∫ ν, (jw F ν ^ 2)⁻¹ * ‖𝓕 (fun x => (w x : ℂ)) ν‖ ^ 2 := negSob3_le_yuk hF hw
    _ = F⁻¹ * ∫ p : E × E, yr F (p.1 - p.2) * (w p.1 * w p.2) := by rw [yuk_form hF hw hint]
    _ ≤ F⁻¹ * (C₀ * A * (2 * s.card * ∑ n ∈ s, halfNorm (F ^ 2 / 4) (ρ n))) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbound) (by positivity)
    _ ≤ F⁻¹ * (C₀ * ((4 * Real.pi)⁻¹ * (4 / F + 6) * (α ^ 2 + α * α')) *
          (2 * s.card * ∑ n ∈ s, halfNorm (F ^ 2 / 4) (ρ n))) := by gcongr
    _ = _ := by ring


/-! ## Derivatives of box fields -/

lemma IsBoxFn.neg {f : E → ℂ} (hf : IsBoxFn f) : IsBoxFn fun x => -f x :=
  ⟨hf.1.neg, hf.2.neg⟩

lemma IsBoxFn.const_mul {f : E → ℂ} (hf : IsBoxFn f) (c : ℂ) : IsBoxFn fun x => c * f x :=
  hf.mul_left continuous_const

lemma IsBoxFn.div_const {f : E → ℂ} (hf : IsBoxFn f) (c : ℂ) : IsBoxFn fun x => f x / c := by
  simpa [div_eq_mul_inv, mul_comm] using hf.const_mul c⁻¹

lemma IsBoxFn.sub {f g : E → ℂ} (hf : IsBoxFn f) (hg : IsBoxFn g) :
    IsBoxFn fun x => f x - g x := by simpa [sub_eq_add_neg] using hf.add hg.neg

lemma isBoxFn_coordDeriv {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (k : Fin 3) : IsBoxFn (coordDeriv k f) :=
  ⟨(hf.continuous_fderiv one_ne_zero).clm_apply continuous_const,
    (hc.fderiv (𝕜 := ℝ)).mono' fun x hx => subset_tsupport _ (by
      simp only [coordDeriv, Function.mem_support] at hx ⊢
      exact fun h => hx (by rw [h]; rfl))⟩

lemma isBoxFn_of_contDiff {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    IsBoxFn f := ⟨hf.continuous, hc⟩

/-- `𝓕 (∂_k f) = i (2π ν_k) 𝓕 f` for a compactly supported `C¹` function. -/
theorem fourier_coordDeriv_box {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (k : Fin 3) (ν : E) :
    𝓕 (coordDeriv k f) ν = Complex.I * ((2 * Real.pi * ν k : ℝ) : ℂ) * 𝓕 f ν := by
  have hf'_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hf' : Integrable (fderiv ℝ f) :=
    hf'_cont.integrable_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ))
  have h1 := congrFun (Real.fourier_fderiv (hf.continuous.integrable_of_hasCompactSupport hc)
    (hf.differentiable one_ne_zero) hf') ν
  have hev := congrArg (fun T : E →L[ℝ] ℂ => T (EuclideanSpace.single k (1 : ℝ))) h1
  have hcomm :
      (𝓕 (fderiv ℝ f) ν) (EuclideanSpace.single k (1 : ℝ)) = 𝓕 (coordDeriv k f) ν := by
    change (∫ x : E, Real.fourierChar (-inner ℝ x ν) • fderiv ℝ f x)
        (EuclideanSpace.single k (1 : ℝ)) =
      ∫ x : E, Real.fourierChar (-inner ℝ x ν) • fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))
    have hi : Integrable (fun x : E => Real.fourierChar (-inner ℝ x ν) • fderiv ℝ f x) := by
      refine hf'.mono ?_ (.of_forall fun x => ?_)
      · exact (Real.continuous_fourierChar.comp (continuous_inner.comp
          (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
          hf'_cont.aestronglyMeasurable
      · have hsmul : Real.fourierChar (-inner ℝ x ν) • fderiv ℝ f x =
            (Real.fourierChar (-inner ℝ x ν) : ℂ) • fderiv ℝ f x := by
          ext v; rfl
        rw [hsmul, norm_smul, Circle.norm_coe, one_mul]
    have hL :=
      (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single k (1 : ℝ))).integral_comp_comm hi
    simpa [ContinuousLinearMap.apply_apply, Circle.smul_def, Complex.real_smul] using hL.symm
  rw [← hcomm, hev]
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply,
    Complex.real_smul]
  have h_in : (innerSL ℝ) ν (EuclideanSpace.single k (1 : ℝ)) = ν k := by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp
  rw [h_in]
  push_cast
  ring

/-- A derivative costs one order: `negSob3 (∂_k r) ≤ halfNorm(r) / 2`. -/
theorem negSob3_coordDeriv_le {F : ℝ} (hF : 0 < F) {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hc : HasCompactSupport r) (k : Fin 3) :
    negSob3 F (coordDeriv k fun x => (r x : ℂ)) ≤ halfNorm (F ^ 2 / 4) r / 2 := by
  have hrc : ContDiff ℝ 1 fun x => (r x : ℂ) := Complex.ofRealCLM.contDiff.comp hr
  have hcc : HasCompactSupport fun x => (r x : ℂ) := hc.comp_left Complex.ofReal_zero
  have hb := isBoxFn_of_contDiff hrc hcc
  have hsq : Integrable fun ν => ‖𝓕 (fun x => (r x : ℂ)) ν‖ ^ 2 :=
    (memLp_two_fourier hb.integrable hb.memLp).integrable_norm_pow two_ne_zero
  have i2 : Integrable fun ν => ‖𝓕 (fun x => (r x : ℂ)) ν‖ ^ 2 / jw F ν := by
    refine (hsq.bdd_mul (c := F⁻¹) ?_ (.of_forall fun ν => ?_)).congr
      (.of_forall fun ν => by simp only; rw [div_eq_inv_mul])
    · exact ((continuous_jw F).inv₀ fun ν => (jw_pos hF ν).ne').aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (jw_pos hF ν).le)]
      exact inv_anti₀ hF (F_le_jw hF ν)
  rw [halfNorm_eq, show 2 * (∫ ν, ‖𝓕 (fun x => (r x : ℂ)) ν‖ ^ 2 / jw F ν) / 2 =
    ∫ ν, ‖𝓕 (fun x => (r x : ℂ)) ν‖ ^ 2 / jw F ν by ring]
  have hdb := isBoxFn_coordDeriv hrc hcc k
  unfold negSob3
  refine integral_mono (integrable_negSob3 hF hdb.integrable hdb.memLp) i2 fun ν => ?_
  simp only
  rw [fourier_coordDeriv_box hrc hcc k ν, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hj := jw_pos hF ν
  have hk : (2 * Real.pi * ν k) ^ 2 ≤ jw F ν ^ 2 := by
    rw [jw]; rw [Real.sq_sqrt (by positivity)]
    fin_cases k <;> simp <;> nlinarith [sq_nonneg (2 * π * ν 0), sq_nonneg (2 * π * ν 1),
      sq_nonneg (2 * π * ν 2), sq_nonneg F]
  have hw : 1 / jw F ν ^ 3 * (2 * Real.pi * ν k) ^ 2 ≤ 1 / jw F ν := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hj]
    nlinarith [mul_le_mul_of_nonneg_right hk hj.le]
  calc 1 / jw F ν ^ 3 * ((2 * Real.pi * ν k) ^ 2 * ‖𝓕 (fun x => (r x : ℂ)) ν‖ ^ 2)
      = (1 / jw F ν ^ 3 * (2 * Real.pi * ν k) ^ 2) * ‖𝓕 (fun x => (r x : ℂ)) ν‖ ^ 2 := by ring
    _ ≤ 1 / jw F ν * ‖𝓕 (fun x => (r x : ℂ)) ν‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = _ := by ring


/-! ## The true divergence in the box, and the named multiplier hypothesis -/

/-- **Named hypothesis (discharged in rung 4e-ii).** Multiplication by `c` is bounded on the
`H^{-3/2}_F` quantity with constant `W`: `negSob3 (c w) ≤ W² negSob3 w` for every box field `w`.
4e-ii is to prove it from the Wiener-type norm `∫ |𝓕(ψ c)| ⟨η⟩^{3/2}` (Peetre's inequality and
`Real.fourier_mul_convolution_eq`), where `W ≈ sup |c| ≈ x_j R` for the frame-freezing error. -/
def NegSobMult (F : ℝ) (c : E → ℝ) (W : ℝ) : Prop :=
  ∀ w : E → ℂ, IsBoxFn w → negSob3 F (fun x => (c x : ℂ) * w x) ≤ W ^ 2 * negSob3 F w

/-- The hypothesis is satisfiable: a constant multiplier `κ` has `W = |κ|`. -/
theorem negSobMult_const (F κ : ℝ) : NegSobMult F (fun _ => κ) |κ| := fun w _ => by
  rw [negSob3_const_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The freezing error of the divergence in a box:
`(E u)_j = Σ_{i,k} c_{jik} ∂_k u_i + Σ_i d_{ji} u_i`. -/
def errOp (c : Fin 3 → Fin 6 → Fin 3 → E → ℝ) (d : Fin 3 → Fin 6 → E → ℝ)
    (u : Fin 6 → E → ℂ) : Fin 3 → E → ℂ := fun j x =>
  (∑ i, ∑ k, (c j i k x : ℂ) * coordDeriv k (u i) x) + ∑ i, (d j i x : ℂ) * u i x

/-- The true (variable-coefficient) divergence in box coordinates: the frozen `divScatCurvedOp`
plus the freezing error. -/
def trueDiv (F a₁ a₂ b : ℝ) (c : Fin 3 → Fin 6 → Fin 3 → E → ℝ) (d : Fin 3 → Fin 6 → E → ℝ)
    (u : Fin 6 → E → ℂ) : Fin 3 → E → ℂ := fun j x =>
  divScatCurvedOp F a₁ a₂ b u j x + errOp c d u j x

/-- The commutator of the freezing error with the cutoff: `Σ_{i,k} c_{jik} (∂_k φ) u_i`. -/
def errComm (c : Fin 3 → Fin 6 → Fin 3 → E → ℝ) (φ : E → ℝ) (u : Fin 6 → E → ℂ) :
    Fin 3 → E → ℂ := fun j x => ∑ i, ∑ k, (c j i k x : ℂ) * ((dphi φ k x : ℂ) * u i x)

/-- **Pointwise decomposition** of the frozen divergence of the cut field:
`δ_j(φu) = φ δu - ∇φ ⌟ u + Σ c (∂φ) u - E(φu)`. -/
theorem divScatCurvedOp_cut_eq (F a₁ a₂ b : ℝ) (c : Fin 3 → Fin 6 → Fin 3 → E → ℝ)
    (d : Fin 3 → Fin 6 → E → ℝ) {φ : E → ℝ} {u : Fin 6 → E → ℂ}
    (hφ : Differentiable ℝ φ) (hu : ∀ i, Differentiable ℝ (u i)) (j : Fin 3) (x : E) :
    divScatCurvedOp F a₁ a₂ b (cut φ u) j x =
      ((φ x : ℂ) * trueDiv F a₁ a₂ b c d u j x - gradContract φ u j x) +
        (errComm c φ u j x - errOp c d (cut φ u) j x) := by
  rw [divScatCurvedOp_cut F a₁ a₂ b hφ hu j x]
  have hd : ∀ i k, coordDeriv k (cut φ u i) x =
      (φ x : ℂ) * coordDeriv k (u i) x + (dphi φ k x : ℂ) * u i x := fun i k =>
    coordDeriv_mul (hφ x) (hu i x) k
  simp only [trueDiv, errOp, errComm, hd, cut, mul_add, Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  ring_nf

/-! ## The vector penalty as a sum of components -/

theorem negThreeHalf_eq_sum {F : ℝ} (hF : 0 < F) {w : Fin 3 → E → ℂ} (hw : ∀ j, IsBoxFn (w j)) :
    negThreeHalfSobolevNormSq3 F w = ∑ j, negSob3 F (w j) := by
  have hi := fun j => integrable_negSob3 hF (hw j).integrable (hw j).memLp
  unfold negThreeHalfSobolevNormSq3 negSob3
  have h01 : Integrable fun ν =>
      1 / jw F ν ^ 3 * ‖𝓕 (w 0) ν‖ ^ 2 + 1 / jw F ν ^ 3 * ‖𝓕 (w 1) ν‖ ^ 2 := (hi 0).add (hi 1)
  rw [Fin.sum_univ_three, ← integral_add (hi 0) (hi 1), ← integral_add h01 (hi 2)]
  refine integral_congr_ae (.of_forall fun ν => ?_)
  simp only [normSq3, jw]; ring


/-! ## The commutator term with the neighbour sum -/

/-- Index tables of `∇φ ⌟ u`: component `j`, term `t` is `cT t · ∂_{kT j t} φ · u_{iT j t}`. -/
def kT : Fin 3 → Fin 3 → Fin 3 := ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]]
def iT : Fin 3 → Fin 3 → Fin 6 := ![![0, 3, 4], ![1, 3, 5], ![2, 4, 5]]
def cT : Fin 3 → ℝ := ![1, 1 / Real.sqrt 2, 1 / Real.sqrt 2]

lemma abs_cT_le (t : Fin 3) : |cT t| ≤ 1 := by
  have h2 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have : |1 / Real.sqrt 2| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact (div_le_one (by positivity)).2 h2
  fin_cases t
  · simp [cT]
  · simpa [cT] using this
  · simpa [cT] using this

lemma gradContract_eq_real (φ : E → ℝ) (u : Fin 6 → E → ℝ) (j : Fin 3) (x : E) :
    gradContract φ (fun i x => (u i x : ℂ)) j x =
      ((∑ t, cT t * (dphi φ (kT j t) x * u (iT j t) x) : ℝ) : ℂ) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  fin_cases j <;> simp [gradContract, Fin.sum_univ_three, kT, iT, cT] <;> field_simp <;> ring

lemma dphi_eq_zero_of_notMem {φ : E → ℝ} {x : E} (hx : x ∉ tsupport φ) (k : Fin 3) :
    dphi φ k x = 0 := by
  have : fderiv ℝ φ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ (f := φ) (Function.mem_support.2 h))
  simp [dphi, this]

/-- The neighbour expansion `∂φ · v = Σ_m (∂φ ψ_m)(ψ_m v)` from `Σ_m ψ_m² = 1` on `supp φ`. -/
lemma dphi_mul_eq_sum {ι : Type} {φ : E → ℝ} (S : Finset ι) (ψ : ι → E → ℝ)
    (hcover : ∀ x ∈ tsupport φ, ∑ m ∈ S, ψ m x ^ 2 = 1) (k : Fin 3) (v : E → ℝ) (x : E) :
    dphi φ k x * v x = ∑ m ∈ S, (dphi φ k x * ψ m x) * (ψ m x * v x) := by
  by_cases hx : x ∈ tsupport φ
  · have h := hcover x hx
    calc dphi φ k x * v x = dphi φ k x * v x * ∑ m ∈ S, ψ m x ^ 2 := by rw [h, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  · simp [dphi_eq_zero_of_notMem hx]

/-- Hypotheses on the cutoff `φ_j` and its neighbours `ψ_m` (= the `φ_m` whose boxes meet box
`j`), as rung 4a provides them, with `|∂φ| ≤ G/R` and `|∂²φ| ≤ G/R²`. -/
structure CutoffData (ι : Type) (G R : ℝ) (φ : E → ℝ) (S : Finset ι) (ψ : ι → E → ℝ) : Prop where
  one_le_R : 1 ≤ R
  G_nonneg : 0 ≤ G
  contDiff : ContDiff ℝ 2 φ
  dphi_le : ∀ k x, |dphi φ k x| ≤ G / R
  ddphi_le : ∀ k x, ‖fderiv ℝ (dphi φ k) x‖ ≤ G / R ^ 2
  contDiff_nb : ∀ m, ContDiff ℝ 1 (ψ m)
  nb_le : ∀ m x, |ψ m x| ≤ 1
  dnb_le : ∀ m x, ‖fderiv ℝ (ψ m) x‖ ≤ G / R
  cover : ∀ x ∈ tsupport φ, ∑ m ∈ S, ψ m x ^ 2 = 1

lemma CutoffData.contDiff_dphi {ι : Type} {G R : ℝ} {φ : E → ℝ} {S : Finset ι}
    {ψ : ι → E → ℝ} (h : CutoffData ι G R φ S ψ) (k : Fin 3) : ContDiff ℝ 1 (dphi φ k) :=
  (h.contDiff.fderiv_right (by norm_num)).clm_apply contDiff_const

/-- `‖∇(c · ∂φ · ψ)‖ ≤ (G + G²)/R²` for `|c| ≤ 1`. -/
lemma CutoffData.weight_bounds {ι : Type} {G R : ℝ} {φ : E → ℝ} {S : Finset ι}
    {ψ : ι → E → ℝ} (h : CutoffData ι G R φ S ψ) {c : ℝ} (hc : |c| ≤ 1) (k : Fin 3) (m : ι) :
    ContDiff ℝ 1 (fun x => c * (dphi φ k x * ψ m x)) ∧
      (∀ x, |c * (dphi φ k x * ψ m x)| ≤ G / R) ∧
      (∀ x, ‖fderiv ℝ (fun x => c * (dphi φ k x * ψ m x)) x‖ ≤ (G + G ^ 2) / R ^ 2) := by
  have hR : 0 < R := zero_lt_one.trans_le h.one_le_R
  have hG := h.G_nonneg
  have hd := h.contDiff_dphi k
  have hp := h.contDiff_nb m
  refine ⟨contDiff_const.mul (hd.mul hp), fun x => ?_, fun x => ?_⟩
  · rw [abs_mul, abs_mul]
    calc |c| * (|dphi φ k x| * |ψ m x|) ≤ 1 * (G / R * 1) := by
          gcongr
          · exact h.dphi_le k x
          · exact h.nb_le m x
      _ = G / R := by ring
  · have hdx := (hd.differentiable one_ne_zero x).hasFDerivAt
    have hpx := (hp.differentiable one_ne_zero x).hasFDerivAt
    have hf := (hdx.mul hpx).const_mul c
    rw [show (fun x => c * (dphi φ k x * ψ m x)) = (fun y => c * (dphi φ k * ψ m) y) from rfl,
      hf.fderiv, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖dphi φ k x • fderiv ℝ (ψ m) x + ψ m x • fderiv ℝ (dphi φ k) x‖
        ≤ 1 * (|dphi φ k x| * ‖fderiv ℝ (ψ m) x‖ + |ψ m x| * ‖fderiv ℝ (dphi φ k) x‖) := by
          refine mul_le_mul hc ((norm_add_le _ _).trans ?_) (norm_nonneg _) zero_le_one
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * (G / R * (G / R) + 1 * (G / R ^ 2)) := by
          gcongr
          · exact h.dphi_le k x
          · exact h.dnb_le m x
          · exact h.nb_le m x
          · exact h.ddphi_le k x
      _ = (G + G ^ 2) / R ^ 2 := by field_simp; ring


lemma CutoffData.alpha_bound {ι : Type} {G R : ℝ} {φ : E → ℝ} {S : Finset ι}
    {ψ : ι → E → ℝ} (h : CutoffData ι G R φ S ψ) :
    (G / R) ^ 2 + G / R * ((G + G ^ 2) / R ^ 2) ≤ G ^ 2 * (2 + G) / R ^ 2 := by
  have hR1 := h.one_le_R
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hG := h.G_nonneg
  have e1 : G / R * ((G + G ^ 2) / R ^ 2) ≤ G * (G + G ^ 2) / R ^ 2 := by
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  calc (G / R) ^ 2 + G / R * ((G + G ^ 2) / R ^ 2)
      ≤ G ^ 2 / R ^ 2 + G * (G + G ^ 2) / R ^ 2 := by rw [div_pow]; linarith
    _ = G ^ 2 * (2 + G) / R ^ 2 := by field_simp; ring

/-- **The commutator term, localized** (rung 4e-i (a)): for every component `j`,
`negSob3 (∇φ ⌟ u)_j ≤ C · G²(2+G)/R² · #S · Σ_{m ∈ S} Σ_i halfNorm(ψ_m u_i)`, `C = C(F)`.
The right side runs over the neighbouring boxes: it cannot be `halfNorm(φ u)` (see
`PAPER_CHECK_4E.md` §1). -/
theorem exists_comm_bound {F : ℝ} (hF : 0 < F) : ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} {G R : ℝ} {φ : E → ℝ} {S : Finset ι} {ψ : ι → E → ℝ},
      CutoffData ι G R φ S ψ → ∀ (u : Fin 6 → E → ℝ), (∀ i, IsBoxFn fun x => (u i x : ℂ)) →
      ∀ j, negSob3 F (gradContract φ (fun i x => (u i x : ℂ)) j) ≤
        C * (G ^ 2 * (2 + G) / R ^ 2) * S.card *
          ∑ m ∈ S, ∑ i, halfNorm (F ^ 2 / 4) (fun x => ψ m x * u i x) := by
  obtain ⟨C₁, hC₁, hcore⟩ := exists_comm_core hF
  refine ⟨9 * C₁, by positivity, ?_⟩
  intro ι G R φ S ψ h u hu j
  have hR : 0 < R := zero_lt_one.trans_le h.one_le_R
  have hG := h.G_nonneg
  let a : Fin 3 × ι → E → ℝ := fun n x => cT n.1 * (dphi φ (kT j n.1) x * ψ n.2 x)
  let ρ : Fin 3 × ι → E → ℝ := fun n x => ψ n.2 x * u (iT j n.1) x
  have hρ : ∀ n, IsBoxFn fun x => (ρ n x : ℂ) := fun n => by
    have := (hu (iT j n.1)).mul_left
      (Complex.continuous_ofReal.comp (h.contDiff_nb n.2).continuous)
    simpa [ρ] using this
  have heq : gradContract φ (fun i x => (u i x : ℂ)) j =
      fun x => ((∑ n ∈ (Finset.univ : Finset (Fin 3)) ×ˢ S, a n x * ρ n x : ℝ) : ℂ) := by
    funext x
    rw [gradContract_eq_real, Finset.sum_product]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [dphi_mul_eq_sum S ψ h.cover (kT j t) (u (iT j t)) x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by simp only [a, ρ]; ring
  have hcore' := hcore ((Finset.univ : Finset (Fin 3)) ×ˢ S) a ρ (G / R) ((G + G ^ 2) / R ^ 2)
    (by positivity) (by positivity)
    (fun n => (h.weight_bounds (abs_cT_le n.1) (kT j n.1) n.2).1)
    (fun n => (h.weight_bounds (abs_cT_le n.1) (kT j n.1) n.2).2.1)
    (fun n => (h.weight_bounds (abs_cT_le n.1) (kT j n.1) n.2).2.2) hρ
  rw [heq]
  refine hcore'.trans ?_
  have hN : ∀ m i, 0 ≤ halfNorm (F ^ 2 / 4) (fun x => ψ m x * u i x) := fun m i =>
    halfNorm_nonneg _ _
  have hsum : ∑ n ∈ (Finset.univ : Finset (Fin 3)) ×ˢ S, halfNorm (F ^ 2 / 4) (ρ n) ≤
      3 * ∑ m ∈ S, ∑ i, halfNorm (F ^ 2 / 4) (fun x => ψ m x * u i x) := by
    rw [Finset.sum_product]
    calc ∑ t : Fin 3, ∑ m ∈ S, halfNorm (F ^ 2 / 4) (ρ (t, m))
        ≤ ∑ _t : Fin 3, ∑ m ∈ S, ∑ i, halfNorm (F ^ 2 / 4) (fun x => ψ m x * u i x) := by
          refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun m _ => ?_
          exact Finset.single_le_sum (f := fun i => halfNorm (F ^ 2 / 4)
            (fun x => ψ m x * u i x)) (fun i _ => hN m i) (Finset.mem_univ (iT j t))
      _ = _ := by simp
  have hcard : (((Finset.univ : Finset (Fin 3)) ×ˢ S).card : ℝ) = 3 * S.card := by
    rw [Finset.card_product]; simp
  rw [hcard]
  have hs0 : 0 ≤ ∑ n ∈ (Finset.univ : Finset (Fin 3)) ×ˢ S, halfNorm (F ^ 2 / 4) (ρ n) :=
    Finset.sum_nonneg fun n _ => halfNorm_nonneg _ _
  calc C₁ * ((G / R) ^ 2 + G / R * ((G + G ^ 2) / R ^ 2)) * (3 * S.card) *
        ∑ n ∈ (Finset.univ : Finset (Fin 3)) ×ˢ S, halfNorm (F ^ 2 / 4) (ρ n)
      ≤ C₁ * (G ^ 2 * (2 + G) / R ^ 2) * (3 * S.card) *
          (3 * ∑ m ∈ S, ∑ i, halfNorm (F ^ 2 / 4) (fun x => ψ m x * u i x)) := by
        gcongr
        exact h.alpha_bound
    _ = _ := by ring


/-! ## Box-ness of the pieces -/

lemma isBoxFn_ofReal_mul {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) : ContDiff ℝ 1 (fun x => ((f x * g x : ℝ) : ℂ)) ∧
      HasCompactSupport (fun x => ((f x * g x : ℝ) : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp (hf.mul hg),
    (HasCompactSupport.mul_left (f := f) hgc).comp_left Complex.ofReal_zero⟩

lemma isBoxFn_divScatCurvedOp (F a₁ a₂ b : ℝ) {V : Fin 6 → E → ℂ}
    (hV : ∀ i, ContDiff ℝ 1 (V i)) (hVc : ∀ i, HasCompactSupport (V i)) (j : Fin 3) :
    IsBoxFn (divScatCurvedOp F a₁ a₂ b V j) := by
  have hb : ∀ i, IsBoxFn (V i) := fun i => isBoxFn_of_contDiff (hV i) (hVc i)
  have hd : ∀ i k, IsBoxFn (coordDeriv k (V i)) := fun i k => isBoxFn_coordDeriv (hV i) (hVc i) k
  fin_cases j <;> simp only [divScatCurvedOp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    apply_rules [IsBoxFn.add, IsBoxFn.sub, IsBoxFn.neg, IsBoxFn.div_const, IsBoxFn.const_mul]

lemma isBoxFn_errOp {c : Fin 3 → Fin 6 → Fin 3 → E → ℝ} {d : Fin 3 → Fin 6 → E → ℝ}
    (hc : ∀ j i k, Continuous (c j i k)) (hd : ∀ j i, Continuous (d j i)) {V : Fin 6 → E → ℂ}
    (hV : ∀ i, ContDiff ℝ 1 (V i)) (hVc : ∀ i, HasCompactSupport (V i)) (j : Fin 3) :
    IsBoxFn (errOp c d V j) :=
  (IsBoxFn.sum _ fun i _ => IsBoxFn.sum _ fun k _ =>
      (isBoxFn_coordDeriv (hV i) (hVc i) k).mul_left
        (Complex.continuous_ofReal.comp (hc j i k))).add
    (IsBoxFn.sum _ fun i _ => (isBoxFn_of_contDiff (hV i) (hVc i)).mul_left
      (Complex.continuous_ofReal.comp (hd j i)))

lemma isBoxFn_dphi_mul {ι : Type} {G R : ℝ} {φ : E → ℝ} {S : Finset ι} {ψ : ι → E → ℝ}
    (h : CutoffData ι G R φ S ψ) {v : E → ℂ} (hv : IsBoxFn v) (k : Fin 3) :
    IsBoxFn fun x => (dphi φ k x : ℂ) * v x :=
  hv.mul_left (Complex.continuous_ofReal.comp (h.contDiff_dphi k).continuous)

lemma isBoxFn_errComm {ι : Type} {G R : ℝ} {φ : E → ℝ} {S : Finset ι} {ψ : ι → E → ℝ}
    (h : CutoffData ι G R φ S ψ) {c : Fin 3 → Fin 6 → Fin 3 → E → ℝ}
    (hc : ∀ j i k, Continuous (c j i k)) {V : Fin 6 → E → ℂ} (hV : ∀ i, IsBoxFn (V i))
    (j : Fin 3) : IsBoxFn (errComm c φ V j) :=
  IsBoxFn.sum _ fun i _ => IsBoxFn.sum _ fun k _ =>
    (isBoxFn_dphi_mul h (hV i) k).mul_left (Complex.continuous_ofReal.comp (hc j i k))

lemma isBoxFn_gradContract {ι : Type} {G R : ℝ} {φ : E → ℝ} {S : Finset ι} {ψ : ι → E → ℝ}
    (h : CutoffData ι G R φ S ψ) {V : Fin 6 → E → ℂ} (hV : ∀ i, IsBoxFn (V i)) (j : Fin 3) :
    IsBoxFn (gradContract φ V j) := by
  have := fun i k => isBoxFn_dphi_mul h (hV i) k
  fin_cases j <;> simp only [gradContract, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    apply_rules [IsBoxFn.add, IsBoxFn.div_const]

/-! ## The freezing terms under the named hypothesis -/

/-- A double sum over `Fin 6 × Fin 3` costs the factor `18`. -/
lemma negSob3_sum63_le {F : ℝ} (hF : 0 < F) {f : Fin 6 → Fin 3 → E → ℂ}
    (hf : ∀ i k, IsBoxFn (f i k)) :
    negSob3 F (fun x => ∑ i, ∑ k, f i k x) ≤ 18 * ∑ i, ∑ k, negSob3 F (f i k) := by
  have e : (fun x => ∑ i, ∑ k, f i k x) =
      fun x => ∑ n ∈ (Finset.univ : Finset (Fin 6 × Fin 3)), f n.1 n.2 x := by
    funext x; rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [e]
  refine (negSob3_sum_le hF _ fun n _ => hf n.1 n.2).trans_eq ?_
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.card_product]
  norm_num

/-- **The cutoff commutator of the freezing error** (`errComm`), under `NegSobMult`. -/
theorem exists_errComm_bound {F : ℝ} (hF : 0 < F) : ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} {G R : ℝ} {φ : E → ℝ} {S : Finset ι} {ψ : ι → E → ℝ},
      CutoffData ι G R φ S ψ → ∀ (u : Fin 6 → E → ℝ), (∀ i, IsBoxFn fun x => (u i x : ℂ)) →
      ∀ (c : Fin 3 → Fin 6 → Fin 3 → E → ℝ) (Wc : ℝ), (∀ j i k, Continuous (c j i k)) →
      (∀ j i k, NegSobMult F (c j i k) Wc) →
      ∀ j, negSob3 F (errComm c φ (fun i x => (u i x : ℂ)) j) ≤
        C * Wc ^ 2 * (G ^ 2 * (2 + G) / R ^ 2) * S.card *
          ∑ m ∈ S, ∑ i, halfNorm (F ^ 2 / 4) (fun x => ψ m x * u i x) := by
  obtain ⟨C₁, hC₁, hcore⟩ := exists_comm_core hF
  refine ⟨54 * C₁, by positivity, ?_⟩
  intro ι G R φ S ψ h u hu c Wc hc hW j
  have hR : 0 < R := zero_lt_one.trans_le h.one_le_R
  have hG := h.G_nonneg
  set X := G ^ 2 * (2 + G) / R ^ 2
  have hX : 0 ≤ X := by positivity
  set N : ι → Fin 6 → ℝ := fun m i => halfNorm (F ^ 2 / 4) (fun x => ψ m x * u i x)
  have hN : ∀ m i, 0 ≤ N m i := fun m i => halfNorm_nonneg _ _
  -- one term `∂_k φ · u_i`
  have hone : ∀ i k, negSob3 F (fun x => (dphi φ k x : ℂ) * (u i x : ℂ)) ≤
      C₁ * X * S.card * ∑ m ∈ S, N m i := fun i k => by
    have heq : (fun x => (dphi φ k x : ℂ) * (u i x : ℂ)) =
        fun x => ((∑ m ∈ S, (1 * (dphi φ k x * ψ m x)) * (ψ m x * u i x) : ℝ) : ℂ) := by
      funext x
      simp only [one_mul]
      rw [← dphi_mul_eq_sum S ψ h.cover k (u i) x]
      push_cast; ring
    rw [heq]
    have hb : ∀ m, IsBoxFn fun x => ((ψ m x * u i x : ℝ) : ℂ) := fun m => by
      have := (hu i).mul_left (Complex.continuous_ofReal.comp (h.contDiff_nb m).continuous)
      simpa using this
    refine (hcore S (fun m x => 1 * (dphi φ k x * ψ m x)) (fun m x => ψ m x * u i x)
      (G / R) ((G + G ^ 2) / R ^ 2) (by positivity) (by positivity)
      (fun m => (h.weight_bounds (by norm_num) k m).1)
      (fun m => (h.weight_bounds (by norm_num) k m).2.1)
      (fun m => (h.weight_bounds (by norm_num) k m).2.2) hb).trans ?_
    have hs0 : 0 ≤ ∑ m ∈ S, N m i := Finset.sum_nonneg fun m _ => hN m i
    gcongr
    exact h.alpha_bound
  have hbox : ∀ i k, IsBoxFn fun x => (dphi φ k x : ℂ) * (u i x : ℂ) := fun i k =>
    isBoxFn_dphi_mul h (hu i) k
  unfold errComm
  refine (negSob3_sum63_le hF fun i k => (hbox i k).mul_left
    (Complex.continuous_ofReal.comp (hc j i k))).trans ?_
  have hstep : ∑ i, ∑ k, negSob3 F (fun x => (c j i k x : ℂ) * ((dphi φ k x : ℂ) * (u i x : ℂ)))
      ≤ ∑ i : Fin 6, ∑ _k : Fin 3, Wc ^ 2 * (C₁ * X * S.card * ∑ m ∈ S, N m i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
      (hW j i k _ (hbox i k)).trans (mul_le_mul_of_nonneg_left (hone i k) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hstep (by norm_num)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [N]
  rw [Finset.sum_comm (s := S) (t := (Finset.univ : Finset (Fin 6)))]
  rw [← Finset.mul_sum]
  simp_rw [← Finset.mul_sum]
  push_cast; ring

/-- **The freezing error of the cut field** (`errOp (φ u)`), under `NegSobMult`. -/
theorem errOp_cut_bound {F : ℝ} (hF : 0 < F) {ι : Type} {G R : ℝ} {φ : E → ℝ} {S : Finset ι}
    {ψ : ι → E → ℝ} (h : CutoffData ι G R φ S ψ) (u : Fin 6 → E → ℝ)
    (hu1 : ∀ i, ContDiff ℝ 1 (u i)) (hu2 : ∀ i, HasCompactSupport (u i))
    (c : Fin 3 → Fin 6 → Fin 3 → E → ℝ) (d : Fin 3 → Fin 6 → E → ℝ) (Wc Wd : ℝ)
    (hc : ∀ j i k, Continuous (c j i k)) (hd : ∀ j i, Continuous (d j i))
    (hWc : ∀ j i k, NegSobMult F (c j i k) Wc) (hWd : ∀ j i, NegSobMult F (d j i) Wd) (j : Fin 3) :
    negSob3 F (errOp c d (cut φ fun i x => (u i x : ℂ)) j) ≤
      (54 * Wc ^ 2 + 6 * Wd ^ 2 / F ^ 2) *
        ∑ i, halfNorm (F ^ 2 / 4) (fun x => φ x * u i x) := by
  have hφ1 : ContDiff ℝ 1 φ := h.contDiff.of_le (by norm_num)
  have hV := fun i => isBoxFn_ofReal_mul hφ1 (hu1 i) (hu2 i)
  have hVe : ∀ i, cut φ (fun i x => (u i x : ℂ)) i = fun x => ((φ x * u i x : ℝ) : ℂ) :=
    fun i => by funext x; simp [cut]
  set N : Fin 6 → ℝ := fun i => halfNorm (F ^ 2 / 4) (fun x => φ x * u i x)
  have hN : ∀ i, 0 ≤ N i := fun i => halfNorm_nonneg _ _
  have hA1 : ∀ i k, IsBoxFn (coordDeriv k (cut φ (fun i x => (u i x : ℂ)) i)) := fun i k => by
    rw [hVe]; exact isBoxFn_coordDeriv (hV i).1 (hV i).2 k
  have hB1 : ∀ i, IsBoxFn (cut φ (fun i x => (u i x : ℂ)) i) := fun i => by
    rw [hVe]; exact isBoxFn_of_contDiff (hV i).1 (hV i).2
  have hAbox : IsBoxFn fun x => ∑ i, ∑ k,
      (c j i k x : ℂ) * coordDeriv k (cut φ (fun i x => (u i x : ℂ)) i) x :=
    IsBoxFn.sum _ fun i _ => IsBoxFn.sum _ fun k _ =>
      (hA1 i k).mul_left (Complex.continuous_ofReal.comp (hc j i k))
  have hBbox : IsBoxFn fun x => ∑ i, (d j i x : ℂ) * cut φ (fun i x => (u i x : ℂ)) i x :=
    IsBoxFn.sum _ fun i _ => (hB1 i).mul_left (Complex.continuous_ofReal.comp (hd j i))
  have hA : negSob3 F (fun x => ∑ i, ∑ k,
      (c j i k x : ℂ) * coordDeriv k (cut φ (fun i x => (u i x : ℂ)) i) x) ≤
      27 * Wc ^ 2 * ∑ i, N i := by
    refine (negSob3_sum63_le hF fun i k => (hA1 i k).mul_left
      (Complex.continuous_ofReal.comp (hc j i k))).trans ?_
    have : ∑ i, ∑ k, negSob3 F (fun x =>
        (c j i k x : ℂ) * coordDeriv k (cut φ (fun i x => (u i x : ℂ)) i) x) ≤
        ∑ i : Fin 6, ∑ _k : Fin 3, Wc ^ 2 * (N i / 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
        refine (hWc j i k _ (hA1 i k)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        rw [hVe]
        exact negSob3_coordDeriv_le hF (hφ1.mul (hu1 i)) ((hu2 i).mul_left) k
    refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_div]
    push_cast; ring
  have hB : negSob3 F (fun x => ∑ i, (d j i x : ℂ) * cut φ (fun i x => (u i x : ℂ)) i x) ≤
      3 * Wd ^ 2 / F ^ 2 * ∑ i, N i := by
    refine (negSob3_sum_le hF Finset.univ fun i _ => (hB1 i).mul_left
      (Complex.continuous_ofReal.comp (hd j i))).trans ?_
    have : ∑ i, negSob3 F (fun x => (d j i x : ℂ) * cut φ (fun i x => (u i x : ℂ)) i x) ≤
        ∑ i : Fin 6, Wd ^ 2 * ((2 * F ^ 2)⁻¹ * N i) :=
      Finset.sum_le_sum fun i _ => by
        refine (hWd j i _ (hB1 i)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        rw [hVe]
        exact negSob3_le_halfNorm hF (isBoxFn_of_contDiff (hV i).1 (hV i).2)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    simp only [Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    field_simp; ring
  unfold errOp
  refine (negSob3_add_le hF one_pos hAbox hBbox).trans ?_
  have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hN i
  calc (1 + 1) * negSob3 F (fun x => ∑ i, ∑ k,
          (c j i k x : ℂ) * coordDeriv k (cut φ (fun i x => (u i x : ℂ)) i) x) +
        (1 + 1⁻¹) * negSob3 F (fun x => ∑ i, (d j i x : ℂ) * cut φ (fun i x => (u i x : ℂ)) i x)
      ≤ (1 + 1) * (27 * Wc ^ 2 * ∑ i, N i) + (1 + 1⁻¹) * (3 * Wd ^ 2 / F ^ 2 * ∑ i, N i) := by
        gcongr
    _ = _ := by ring


/-! ## The localization theorem -/

/-- **Gauge-penalty localization in box `j` (rung 4e-i).** For the frozen penalty
`pen_j(v) = ‖⟨D⟩^{-3/2} δ_j v‖²` (`negThreeHalfSobolevNormSq3` of `divScatCurvedOp`) and the true
divergence `δ = δ_j + E` in box coordinates,
`pen_j(φ u) ≤ (1 + ε) ‖⟨D⟩^{-3/2}(φ δu)‖²
  + (1 + ε⁻¹) C [(1 + W_c²) G²(2+G)/R² #S Σ_{m∈S} Σ_i 𝒩(ψ_m u_i) + (W_c² + W_d²) Σ_i 𝒩(φ u_i)]`
with `𝒩 = halfNorm (F²/4)` and `C = C(F)`. The first term is the box-wise penalty of `φ δu`; the
second is the commutator `[δ, φ]` (neighbour sum, factor `R⁻²`), and the third the freezing error,
small when the multiplier constants `W_c, W_d` (`NegSobMult`, rung 4e-ii) are `O(x_j R)`. -/
theorem gauge_penalty_localization {F : ℝ} (hF : 0 < F) : ∃ C : ℝ, 0 < C ∧
    ∀ (a₁ a₂ b ε : ℝ), 0 < ε →
    ∀ {ι : Type} {G R : ℝ} {φ : E → ℝ} {S : Finset ι} {ψ : ι → E → ℝ},
      CutoffData ι G R φ S ψ →
    ∀ (u : Fin 6 → E → ℝ), (∀ i, ContDiff ℝ 1 (u i)) → (∀ i, HasCompactSupport (u i)) →
    ∀ (c : Fin 3 → Fin 6 → Fin 3 → E → ℝ) (d : Fin 3 → Fin 6 → E → ℝ) (Wc Wd : ℝ),
      (∀ j i k, Continuous (c j i k)) → (∀ j i, Continuous (d j i)) →
      (∀ j i k, NegSobMult F (c j i k) Wc) → (∀ j i, NegSobMult F (d j i) Wd) →
      negThreeHalfSobolevNormSq3 F
          (divScatCurvedOp F a₁ a₂ b (cut φ fun i x => (u i x : ℂ))) ≤
        (1 + ε) * negThreeHalfSobolevNormSq3 F
            (fun j x => (φ x : ℂ) * trueDiv F a₁ a₂ b c d (fun i x => (u i x : ℂ)) j x) +
          (1 + ε⁻¹) * C *
            ((1 + Wc ^ 2) * (G ^ 2 * (2 + G) / R ^ 2) * S.card *
                ∑ m ∈ S, ∑ i, halfNorm (F ^ 2 / 4) (fun x => ψ m x * u i x) +
              (Wc ^ 2 + Wd ^ 2) * ∑ i, halfNorm (F ^ 2 / 4) (fun x => φ x * u i x)) := by
  obtain ⟨Cg, hCg, hgc⟩ := exists_comm_bound hF
  obtain ⟨Ce, hCe, hec⟩ := exists_errComm_bound hF
  refine ⟨9 * (Cg + Ce + 54 + 6 / F ^ 2), by positivity, ?_⟩
  intro a₁ a₂ b ε hε ι G R φ S ψ h u hu1 hu2 c d Wc Wd hc hd hWc hWd
  have hR : 0 < R := zero_lt_one.trans_le h.one_le_R
  have hG := h.G_nonneg
  set U : Fin 6 → E → ℂ := fun i x => (u i x : ℂ)
  have hU1 : ∀ i, ContDiff ℝ 1 (U i) := fun i => Complex.ofRealCLM.contDiff.comp (hu1 i)
  have hU2 : ∀ i, HasCompactSupport (U i) := fun i => (hu2 i).comp_left Complex.ofReal_zero
  have hUb : ∀ i, IsBoxFn (U i) := fun i => isBoxFn_of_contDiff (hU1 i) (hU2 i)
  have hφ1 : ContDiff ℝ 1 φ := h.contDiff.of_le (by norm_num)
  have hVe : ∀ i, cut φ U i = fun x => ((φ x * u i x : ℝ) : ℂ) := fun i => by
    funext x; simp [cut, U]
  have hV1 : ∀ i, ContDiff ℝ 1 (cut φ U i) := fun i => by
    rw [hVe]; exact (isBoxFn_ofReal_mul hφ1 (hu1 i) (hu2 i)).1
  have hV2 : ∀ i, HasCompactSupport (cut φ U i) := fun i => by
    rw [hVe]; exact (isBoxFn_ofReal_mul hφ1 (hu1 i) (hu2 i)).2
  set X := G ^ 2 * (2 + G) / R ^ 2
  have hX : 0 ≤ X := by positivity
  set Nψ := ∑ m ∈ S, ∑ i, halfNorm (F ^ 2 / 4) (fun x => ψ m x * u i x)
  set Nφ := ∑ i, halfNorm (F ^ 2 / 4) (fun x => φ x * u i x)
  have hNψ : 0 ≤ Nψ := Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ =>
    halfNorm_nonneg _ _
  have hNφ : 0 ≤ Nφ := Finset.sum_nonneg fun i _ => halfNorm_nonneg _ _
  -- the pieces of component `j`
  set A : Fin 3 → E → ℂ := fun j x => (φ x : ℂ) * trueDiv F a₁ a₂ b c d U j x
  set B : Fin 3 → E → ℂ := fun j x =>
    -gradContract φ U j x + errComm c φ U j x + -errOp c d (cut φ U) j x
  have hsplit : ∀ j, divScatCurvedOp F a₁ a₂ b (cut φ U) j = fun x => A j x + B j x := fun j => by
    funext x
    rw [divScatCurvedOp_cut_eq F a₁ a₂ b c d (hφ1.differentiable one_ne_zero)
      (fun i => (hU1 i).differentiable one_ne_zero) j x]
    simp only [A, B]; ring
  have hGb := fun j => isBoxFn_gradContract h hUb j
  have hEb := fun j => isBoxFn_errComm h hc hUb j
  have hOb := fun j => isBoxFn_errOp hc hd hV1 hV2 j
  have hBb : ∀ j, IsBoxFn (B j) := fun j => ((hGb j).neg.add (hEb j)).add (hOb j).neg
  have hDb : ∀ j, IsBoxFn (divScatCurvedOp F a₁ a₂ b (cut φ U) j) := fun j =>
    isBoxFn_divScatCurvedOp F a₁ a₂ b hV1 hV2 j
  have hAb : ∀ j, IsBoxFn (A j) := fun j => by
    have := (hDb j).sub (hBb j)
    refine ⟨?_, ?_⟩
    · have e : A j = fun x => divScatCurvedOp F a₁ a₂ b (cut φ U) j x - B j x := by
        funext x; rw [hsplit]; ring
      rw [e]; exact this.1
    · have e : A j = fun x => divScatCurvedOp F a₁ a₂ b (cut φ U) j x - B j x := by
        funext x; rw [hsplit]; ring
      rw [e]; exact this.2
  -- bound for `B j`
  have hneg : ∀ f : E → ℂ, negSob3 F (fun x => -f x) = negSob3 F f := fun f => by
    have := negSob3_const_mul F (-1) f
    simpa using this
  have hB : ∀ j, negSob3 F (B j) ≤
      3 * ((Cg + Ce + 54 + 6 / F ^ 2) * ((1 + Wc ^ 2) * X * S.card * Nψ +
        (Wc ^ 2 + Wd ^ 2) * Nφ)) := fun j => by
    let f : Fin 3 → E → ℂ := ![fun x => -gradContract φ U j x, errComm c φ U j,
      fun x => -errOp c d (cut φ U) j x]
    have hf : ∀ n ∈ (Finset.univ : Finset (Fin 3)), IsBoxFn (f n) := fun n _ => by
      fin_cases n
      · exact (hGb j).neg
      · exact hEb j
      · exact (hOb j).neg
    have e : B j = fun x => ∑ n ∈ (Finset.univ : Finset (Fin 3)), f n x := by
      funext x; simp [B, f, Fin.sum_univ_three]
    rw [e]
    refine (negSob3_sum_le hF _ hf).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three, f,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hneg]
    have b1 : negSob3 F (gradContract φ U j) ≤ Cg * X * S.card * Nψ := hgc h u hUb j
    have b2 : negSob3 F (errComm c φ U j) ≤ Ce * Wc ^ 2 * X * S.card * Nψ :=
      hec h u hUb c Wc hc hWc j
    have b3 : negSob3 F (errOp c d (cut φ U) j) ≤ (54 * Wc ^ 2 + 6 * Wd ^ 2 / F ^ 2) * Nφ :=
      errOp_cut_bound hF h u hu1 hu2 c d Wc Wd hc hd hWc hWd j
    have hS : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hcard : 0 ≤ X * S.card * Nψ := by positivity
    push_cast
    have k12 : Cg * X * S.card * Nψ + Ce * Wc ^ 2 * X * S.card * Nψ ≤
        (Cg + Ce + 54 + 6 / F ^ 2) * ((1 + Wc ^ 2) * X * S.card * Nψ) := by
      have : Cg + Ce * Wc ^ 2 ≤ (Cg + Ce + 54 + 6 / F ^ 2) * (1 + Wc ^ 2) := by
        nlinarith [sq_nonneg Wc, (by positivity : (0 : ℝ) ≤ 6 / F ^ 2),
          mul_nonneg hCg.le (sq_nonneg Wc), mul_nonneg (by positivity : (0 : ℝ) ≤ 6 / F ^ 2)
            (sq_nonneg Wc)]
      calc Cg * X * S.card * Nψ + Ce * Wc ^ 2 * X * S.card * Nψ
          = (Cg + Ce * Wc ^ 2) * (X * S.card * Nψ) := by ring
        _ ≤ (Cg + Ce + 54 + 6 / F ^ 2) * (1 + Wc ^ 2) * (X * S.card * Nψ) := by gcongr
        _ = _ := by ring
    have k3 : (54 * Wc ^ 2 + 6 * Wd ^ 2 / F ^ 2) * Nφ ≤
        (Cg + Ce + 54 + 6 / F ^ 2) * ((Wc ^ 2 + Wd ^ 2) * Nφ) := by
      have : 54 * Wc ^ 2 + 6 * Wd ^ 2 / F ^ 2 ≤ (Cg + Ce + 54 + 6 / F ^ 2) * (Wc ^ 2 + Wd ^ 2) := by
        have e6 : 6 * Wd ^ 2 / F ^ 2 = 6 / F ^ 2 * Wd ^ 2 := by ring
        rw [e6]
        nlinarith [sq_nonneg Wc, sq_nonneg Wd, (by positivity : (0 : ℝ) ≤ 6 / F ^ 2),
          mul_nonneg (by positivity : (0 : ℝ) ≤ 6 / F ^ 2) (sq_nonneg Wc),
          mul_nonneg (add_nonneg hCg.le hCe.le) (sq_nonneg Wc),
          mul_nonneg (add_nonneg hCg.le hCe.le) (sq_nonneg Wd),
          mul_nonneg (by norm_num : (0 : ℝ) ≤ 54) (sq_nonneg Wd)]
      exact (mul_le_mul_of_nonneg_right this hNφ).trans_eq (by ring)
    have hP : 0 ≤ (Cg + Ce + 54 + 6 / F ^ 2) * ((1 + Wc ^ 2) * X * S.card * Nψ) := by positivity
    have hQ : 0 ≤ (Cg + Ce + 54 + 6 / F ^ 2) * ((Wc ^ 2 + Wd ^ 2) * Nφ) := by positivity
    nlinarith [b1, b2, b3, k12, k3]
  -- assemble over the three components
  have hT : ∀ j, negSob3 F (divScatCurvedOp F a₁ a₂ b (cut φ U) j) ≤
      (1 + ε) * negSob3 F (A j) + (1 + ε⁻¹) * negSob3 F (B j) := fun j => by
    rw [hsplit]; exact negSob3_add_le hF hε (hAb j) (hBb j)
  rw [negThreeHalf_eq_sum hF hDb, negThreeHalf_eq_sum hF hAb, Finset.mul_sum]
  calc ∑ j, negSob3 F (divScatCurvedOp F a₁ a₂ b (cut φ U) j)
      ≤ ∑ j, ((1 + ε) * negSob3 F (A j) + (1 + ε⁻¹) * negSob3 F (B j)) :=
        Finset.sum_le_sum fun j _ => hT j
    _ ≤ ∑ j, ((1 + ε) * negSob3 F (A j) + (1 + ε⁻¹) *
          (3 * ((Cg + Ce + 54 + 6 / F ^ 2) * ((1 + Wc ^ 2) * X * S.card * Nψ +
            (Wc ^ 2 + Wd ^ 2) * Nφ)))) :=
        Finset.sum_le_sum fun j _ => by gcongr; exact hB j
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring


/-! ## The box-wise penalty -/

/-- **The box-wise gauge penalty** `scatPen = Σ_{j ∈ T} ‖⟨D⟩^{-3/2}_F (φ_j · δ^true_j u)‖²`: box `j`
has its own cutoff `φ j`, frozen constants `(a₁ j, a₂ j, b j)` and freezing errors `(c j, d j)`.
The `H^{-3/2}` norm is taken after the cutoff, so no IMS step is needed to split it into boxes. -/
def scatPenBox {κ : Type} (F : ℝ) (T : Finset κ) (a₁ a₂ b : κ → ℝ)
    (c : κ → Fin 3 → Fin 6 → Fin 3 → E → ℝ) (d : κ → Fin 3 → Fin 6 → E → ℝ)
    (φ : κ → E → ℝ) (u : Fin 6 → E → ℂ) : ℝ :=
  ∑ j ∈ T, negThreeHalfSobolevNormSq3 F
    (fun k x => (φ j x : ℂ) * trueDiv F (a₁ j) (a₂ j) (b j) (c j) (d j) u k x)

/-- **Summed localization**: the frozen penalties of the cut fields `φ_j u` are controlled by the
box-wise penalty plus the commutator (`R⁻²` neighbour sums) and freezing terms. -/
theorem sum_frozen_le_scatPenBox {F : ℝ} (hF : 0 < F) : ∃ C : ℝ, 0 < C ∧
    ∀ (ε : ℝ), 0 < ε → ∀ {κ ι : Type} (T : Finset κ) (a₁ a₂ b : κ → ℝ)
      (c : κ → Fin 3 → Fin 6 → Fin 3 → E → ℝ) (d : κ → Fin 3 → Fin 6 → E → ℝ)
      (φ : κ → E → ℝ) {G R : ℝ} (S : κ → Finset ι) (ψ : ι → E → ℝ),
      (∀ j ∈ T, CutoffData ι G R (φ j) (S j) ψ) →
    ∀ (u : Fin 6 → E → ℝ), (∀ i, ContDiff ℝ 1 (u i)) → (∀ i, HasCompactSupport (u i)) →
    ∀ (Wc Wd : ℝ), (∀ j ∈ T, ∀ j' i k, Continuous (c j j' i k)) →
      (∀ j ∈ T, ∀ j' i, Continuous (d j j' i)) →
      (∀ j ∈ T, ∀ j' i k, NegSobMult F (c j j' i k) Wc) →
      (∀ j ∈ T, ∀ j' i, NegSobMult F (d j j' i) Wd) →
      ∑ j ∈ T, negThreeHalfSobolevNormSq3 F
          (divScatCurvedOp F (a₁ j) (a₂ j) (b j) (cut (φ j) fun i x => (u i x : ℂ))) ≤
        (1 + ε) * scatPenBox F T a₁ a₂ b c d φ (fun i x => (u i x : ℂ)) +
          (1 + ε⁻¹) * C * ∑ j ∈ T,
            ((1 + Wc ^ 2) * (G ^ 2 * (2 + G) / R ^ 2) * (S j).card *
                ∑ m ∈ S j, ∑ i, halfNorm (F ^ 2 / 4) (fun x => ψ m x * u i x) +
              (Wc ^ 2 + Wd ^ 2) * ∑ i, halfNorm (F ^ 2 / 4) (fun x => φ j x * u i x)) := by
  obtain ⟨C, hC, hloc⟩ := gauge_penalty_localization hF
  refine ⟨C, hC, ?_⟩
  intro ε hε κ ι T a₁ a₂ b c d φ G R S ψ hcut u hu1 hu2 Wc Wd hc hd hWc hWd
  rw [scatPenBox, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj => hloc (a₁ j) (a₂ j) (b j) ε hε (hcut j hj) u hu1 hu2
    (c j) (d j) Wc Wd (hc j hj) (hd j hj) (hWc j hj) (hWd j hj)

/-! ## Controls -/

/-- A box field with `negSob3 = 0` is zero. -/
lemma eq_zero_of_negSob3_eq_zero {F : ℝ} (hF : 0 < F) {w : E → ℂ} (hw : IsBoxFn w)
    (h0 : negSob3 F w = 0) : w = 0 := by
  have hi := integrable_negSob3 hF hw.integrable hw.memLp
  have hae := (integral_eq_zero_iff_of_nonneg (fun ν => by have := jw_pos hF ν; positivity)
    hi).1 h0
  have hsq : ∫ ν, ‖𝓕 w ν‖ ^ 2 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with ν hν
    have hj : 0 < 1 / jw F ν ^ 3 := by have := jw_pos hF ν; positivity
    exact (mul_eq_zero.1 hν).resolve_left hj.ne'
  rw [integral_norm_sq_fourier_eq hw.integrable hw.memLp] at hsq
  have hint : Integrable fun x => ‖w x‖ ^ 2 := hw.memLp.integrable_norm_pow two_ne_zero
  have hae2 := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).1 hsq
  have hc : Continuous fun x => ‖w x‖ ^ 2 := hw.1.norm.pow 2
  have h2 : (fun x => ‖w x‖ ^ 2) = 0 := (hc.ae_eq_iff_eq volume continuous_const).1 hae2
  funext x
  have := congrFun h2 x
  simpa using this

lemma negSob3_pos {F : ℝ} (hF : 0 < F) {w : E → ℂ} (hw : IsBoxFn w) (hne : w ≠ 0) :
    0 < negSob3 F w :=
  (negSob3_nonneg hF w).lt_of_ne fun h => hne (eq_zero_of_negSob3_eq_zero hF hw h.symm)

/-- **Control: the commutator term cannot be dropped.** There are a cutoff `φ` and a field `u`
(only `u₀ = e^{-F x₀} χ ≠ 0`, `χ = 1` near `supp φ`, no bend, no freezing error) with
`φ δu = 0` identically but `pen(φ u) > 0`. So no bound `pen(φu) ≤ (1+ε) pen(φ δu) + (freezing
terms)` holds without the `[δ, φ] = -∇φ ⌟` term. -/
theorem commutator_term_needed {F : ℝ} (hF : 0 < F) :
    ∃ (φ : E → ℝ) (u : Fin 6 → E → ℝ), ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
      (∀ i, ContDiff ℝ 1 (u i)) ∧ (∀ i, HasCompactSupport (u i)) ∧
      negThreeHalfSobolevNormSq3 F
          (fun j x => (φ x : ℂ) * divScatCurvedOp F 0 0 0 (fun i x => (u i x : ℂ)) j x) = 0 ∧
      0 < negThreeHalfSobolevNormSq3 F
          (divScatCurvedOp F 0 0 0 (cut φ fun i x => (u i x : ℂ))) := by
  let χb : ContDiffBump (0 : E) := ⟨2, 3, by norm_num, by norm_num⟩
  let φb : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : E → ℝ := φb
  let u0 : E → ℝ := fun x => Real.exp (-F * x 0) * χb x
  let u : Fin 6 → E → ℝ := fun i => if i = 0 then u0 else 0
  have hχ : ContDiff ℝ 2 (χb : E → ℝ) := χb.contDiff
  have hφ : ContDiff ℝ 2 φ := φb.contDiff
  have hx0 : ContDiff ℝ 2 fun x : E => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hu0 : ContDiff ℝ 2 u0 := ((contDiff_const.mul hx0).exp).mul hχ
  have hu0c : HasCompactSupport u0 := χb.hasCompactSupport.mul_left
  have hu1 : ∀ i, ContDiff ℝ 1 (u i) := fun i => by
    by_cases hi : i = 0
    · simp only [u, hi, ite_true]; exact hu0.of_le (by norm_num)
    · simp only [u, hi, ite_false]; exact contDiff_const
  have hu2 : ∀ i, HasCompactSupport (u i) := fun i => by
    by_cases hi : i = 0
    · simp only [u, hi, ite_true]; exact hu0c
    · simp only [u, hi, ite_false]; exact HasCompactSupport.zero
  set U : Fin 6 → E → ℂ := fun i x => (u i x : ℂ)
  have hU1 : ∀ i, ContDiff ℝ 1 (U i) := fun i => Complex.ofRealCLM.contDiff.comp (hu1 i)
  -- `δ u = 0` on the ball of radius 2, where `χ = 1`
  have hcd0 : ∀ i, i ≠ 0 → ∀ k x, coordDeriv k (U i) x = 0 := fun i hi k x => by
    have : U i = fun _ => (0 : ℂ) := by funext y; simp [U, u, hi]
    simp [coordDeriv, this]
  have hU0 : ∀ i, i ≠ 0 → ∀ x, U i x = 0 := fun i hi x => by simp [U, u, hi]
  have hball : ∀ x : E, ‖x‖ < 2 → coordDeriv 0 (U 0) x + (F : ℂ) * U 0 x = 0 := fun x hx => by
    have hev : U 0 =ᶠ[𝓝 x] fun y => ((Real.exp (-F * y 0) : ℝ) : ℂ) := by
      have hmem : Metric.ball (0 : E) 2 ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (by simpa using hx)
      filter_upwards [hmem] with y hy
      have : χb y = 1 := χb.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [U, u, u0, this]
    have hfd := hev.fderiv_eq (𝕜 := ℝ)
    have h1 : HasFDerivAt (fun y : E => -F * y 0)
        ((-F) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt).const_mul (-F)
    have hE := (Complex.ofRealCLM.hasFDerivAt (x := Real.exp (-F * x 0))).comp x h1.exp
    unfold coordDeriv
    rw [hfd, show (fun y : E => ((Real.exp (-F * y 0) : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ (fun y : E => Real.exp (-F * y 0)) from rfl, hE.fderiv]
    have : χb x = 1 := χb.one_of_mem_closedBall (by simpa using hx.le)
    simp [U, u, u0, this]
    ring
  have hφsupp : ∀ x : E, φ x ≠ 0 → ‖x‖ < 1 := fun x hx => by
    have := φb.support_eq ▸ (Function.mem_support.2 hx)
    simpa using this
  have hzero : ∀ j x, (φ x : ℂ) * divScatCurvedOp F 0 0 0 U j x = 0 := fun j x => by
    by_cases hx : φ x = 0
    · simp [hx]
    · have hx2 : ‖x‖ < 2 := (hφsupp x hx).trans (by norm_num)
      have hb := hball x hx2
      fin_cases j <;> simp only [divScatCurvedOp, Fin.isValue, neg_add_rev, Complex.ofReal_zero,
        mul_zero, ne_eq, one_ne_zero, not_false_eq_true, hU0, add_zero, Fin.reduceEq, hcd0,
        zero_div, sub_zero, neg_zero, sub_self, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        mul_eq_zero, Complex.ofReal_eq_zero]
      right; linear_combination -hb
  have hUb : ∀ i, IsBoxFn (U i) := fun i =>
    isBoxFn_of_contDiff (hU1 i) ((hu2 i).comp_left Complex.ofReal_zero)
  refine ⟨φ, u, hφ, φb.hasCompactSupport, hu1, hu2, ?_, ?_⟩
  · have : (fun j x => (φ x : ℂ) * divScatCurvedOp F 0 0 0 U j x) = fun _ _ => 0 := by
      funext j x; exact hzero j x
    rw [this]
    have h0 : ∀ ν, 𝓕 (fun _ : E => (0 : ℂ)) ν = 0 := fun ν => by
      simpa using fourier_const_mul_fn 0 (fun _ : E => (0 : ℂ)) ν
    simp [negThreeHalfSobolevNormSq3, normSq3, h0]
  · -- `δ(φu)_0 = -∂₀φ · u₀ ≠ 0`
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hV1 : ∀ i, ContDiff ℝ 1 (cut φ U i) := fun i => by
      have : cut φ U i = fun x => ((φ x * u i x : ℝ) : ℂ) := by funext x; simp [cut, U]
      rw [this]; exact (isBoxFn_ofReal_mul hφ1 (hu1 i) (hu2 i)).1
    have hV2 : ∀ i, HasCompactSupport (cut φ U i) := fun i => by
      have : cut φ U i = fun x => ((φ x * u i x : ℝ) : ℂ) := by funext x; simp [cut, U]
      rw [this]; exact (isBoxFn_ofReal_mul hφ1 (hu1 i) (hu2 i)).2
    have hDb := fun j => isBoxFn_divScatCurvedOp F 0 0 0 hV1 hV2 j
    rw [negThreeHalf_eq_sum hF hDb, Fin.sum_univ_three]
    have h1 := negSob3_nonneg hF (divScatCurvedOp F 0 0 0 (cut φ U) 1)
    have h2 := negSob3_nonneg hF (divScatCurvedOp F 0 0 0 (cut φ U) 2)
    suffices h0 : 0 < negSob3 F (divScatCurvedOp F 0 0 0 (cut φ U) 0) by linarith
    refine negSob3_pos hF (hDb 0) fun hEq => ?_
    -- there is a point with `∂₀φ ≠ 0`
    obtain ⟨t, ht⟩ : ∃ t : ℝ, dphi φ 0 (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      let g : ℝ → ℝ := fun t => φ (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      have hg : ∀ t, HasDerivAt g 0 t := fun t => by
        have hl : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
          simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        have h' := ((hφ1.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hl
        have h'' : (fderiv ℝ φ (t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := hall t
        rw [h''] at h'
        exact h'
      have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
        (fun t => (hg t).deriv) 0 2
      have e0 : g 0 = 1 := by
        change φb ((0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1
        rw [zero_smul]
        exact φb.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      have e2 : g 2 = 0 := by
        change φb ((2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0
        refine φb.zero_of_le_dist ?_
        rw [dist_zero_right, norm_smul, EuclideanSpace.single, PiLp.norm_single]
        norm_num
      rw [e0, e2] at hconst; norm_num at hconst
    set x := t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have hval := congrFun hEq x
    rw [divScatCurvedOp_cut F 0 0 0 (hφ1.differentiable one_ne_zero)
      (fun i => (hU1 i).differentiable one_ne_zero)] at hval
    have hxsupp : ‖x‖ ≤ 1 := by
      by_contra hge
      have hnb : x ∉ tsupport φ := by
        rw [show tsupport φ = Metric.closedBall 0 1 from φb.tsupport_eq, Metric.mem_closedBall,
          dist_zero_right]
        exact hge
      exact ht (dphi_eq_zero_of_notMem hnb 0)
    have hu0x : 0 < u0 x := by
      have : χb x = 1 := χb.one_of_mem_closedBall
        (Metric.mem_closedBall.2 (by rw [dist_zero_right]; change ‖x‖ ≤ 2; linarith))
      simp only [u0, this, mul_one]
      exact Real.exp_pos _
    have hz := hzero 0 x
    simp only [Pi.zero_apply] at hval
    rw [hz, zero_sub, neg_eq_zero] at hval
    have hval' : ((dphi φ 0 x * u0 x : ℝ) : ℂ) = 0 := by
      rw [← hval]
      simp [gradContract, U, u]
    have := Complex.ofReal_eq_zero.1 hval'
    rcases mul_eq_zero.1 this with h | h
    · exact ht h
    · exact hu0x.ne' h

end MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D
