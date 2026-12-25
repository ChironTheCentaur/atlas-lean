/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D

/-!
# Sharp Single-Logarithmic `H⁻¹(Q_L)` Stability and Simultaneous Uniqueness for 3D Nonlinear
# Magnetic / Convection-Reaction Schrödinger Calderón

**Track G (`NONLINEAR-MAG-SCHROD-STAB-3D`) Rung 1 — Explicit `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)`
Stability and Simultaneous Inductive Uniqueness for**
$$-\Delta u + \sum_{k=1}^N \big(u^k \langle A_k(x), \nabla u \rangle + q_{k+1}(x) u^{k+1}\big) = 0
  \quad \text{in } Q_L = (-L/2, L/2)^3, \qquad u|_{\partial Q_L} = g.$$

Key features:
1. **Unconditional `L²(Q_L)` Dirichlet Green's operator & small-data Banach fixed-point solver:**
   Works directly on `Lp ℝ 2 (μBox3 L)` (representing `f = -Δ w`) with **ZERO `C¹`**, **ZERO
   `div A_k = 0`**, **ZERO boundary-vanishing** assumptions on the convection/magnetic fields
   `A_k : R3 → R3` (only `Continuous A_k` and `Continuous q_{k+1}` bounded on `closedBox3 L`!).
2. **Exact trace-invariant weak DtN pairing & one-line Alessandrini identity:**
   For every harmonic `C²` test `h`,
   `weakConvSchrodDtN(A, q; g, h) - weakConvSchrodDtN(B, p; g, h) = ⟪f_{B,p}^* - f_{A,q}^*, h⟫`.
3. **Exact inductive higher-order linearization (`fin_inclusion_exclusion_pow_mul_sum`):**
   Differentiating the combinatorial inclusion-exclusion identity recovers the exact multilinear
   pairing `k! ⟨A_k - B_k, g₂ ∇g₁ + g₁ ∇g₂⟩ + (k + 1)! (q_{k+1} - p_{k+1}) g₁ g₂` with explicit
   `O(δ^{1/(k+2)})` control.
4. **4-configuration choice-free complex harmonic exponentials (`cgoFrame ξ`, ZERO CGOs!):**
   Recovers ALL 3 components of `A_k - B_k` (with **ZERO gauge ambiguity**) AND `q_{k+1} - p_{k+1}`
   simultaneously for every `ξ ∈ R3` (including `ξ = 0`) with explicit exponential-Fourier bounds
   `≤ C_F * exp(c_F * ‖ξ‖) * δ^{1/(k+2)}`.
5. **Sharp single-logarithmic `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)` stability**
   (`nonlinear_convection_schrodinger_log_Hminus1_stability_3D`), **simultaneous inductive
   uniqueness** (`nonlinear_convection_schrodinger_uniqueness_3D`), and a **non-vacuous concrete
   witness** (`concrete_nonlinear_convection_schrodinger_stability_witness_3D`).
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.DisjointFaceSemilinearStability3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)

namespace MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D

/-- `R3`-valued spatial gradient `WithLp.toLp 2 (gradVec u x)` matching `h1GradLp_embH1_coeFn`. -/
noncomputable def gradR3 (u : R3 → ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 (gradVec u x)

/-! ### Section 1: `L²(μBox3 L)` Dirichlet Green's Operator & `dotLp` Helpers -/

section L2GreenAndDotLp

/-- Helper: Pythagoras for finite sums of pairwise orthogonal vectors in any real inner product
space. -/
private lemma ncs_norm_finset_sum_sq_of_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} (v : ι → E)
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) (s : Finset ι) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih]
    have hinner : ⟪v a, ∑ i ∈ s, v i⟫_ℝ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi => horth a i (fun heq => ha (heq ▸ hi))
    rw [hinner]; ring

/-- Helper: Orthogonal `Summable` criterion in any complete real Hilbert space. -/
private lemma ncs_summable_of_orth_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ι : Type*} (v : ι → E)
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0)
    (hsq : Summable (fun i => ‖v i‖ ^ 2)) :
    Summable v := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hsq) (ε ^ 2 / 2) (by positivity)
  refine ⟨s, fun t ht => ?_⟩
  have hsum_nn : 0 ≤ ∑ i ∈ t, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ∑ i ∈ t, ‖v i‖ ^ 2 < ε ^ 2 / 2 := by
    have h := hs t ht
    rwa [Real.norm_eq_abs, abs_of_nonneg hsum_nn] at h
  have hnorm_sq : ‖∑ i ∈ t, v i‖ ^ 2 < ε ^ 2 := by
    rw [ncs_norm_finset_sum_sq_of_orth v horth t]
    nlinarith
  nlinarith [norm_nonneg (∑ i ∈ t, v i)]

/-- `L²(μBox3 L)` realization of the orthonormal Dirichlet sine mode `dirSine3D L n`. -/
noncomputable def dirSineLp {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℕ) : Lp ℝ 2 (μBox3 L) :=
  h1ValLp L (dirSineH10 hL n).1

lemma inner_dirSineLp {L : ℝ} (hL : 0 < L) (n m : Fin 3 → ℕ) :
    ⟪dirSineLp hL n, dirSineLp hL m⟫_ℝ = if n = m then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x => ⟪(dirSineLp hL n) x, (dirSineLp hL m) x⟫_ℝ) =ᵐ[μBox3 L]
      fun x => dirSine3D L n x * dirSine3D L m x := by
    filter_upwards [
      h1ValLp_embH1_coeFn L hL (dirSine3D L n) ((dirSine3D_contDiff L n).of_le (by simp)),
      h1ValLp_embH1_coeFn L hL (dirSine3D L m) ((dirSine3D_contDiff L m).of_le (by simp))]
      with x h1 h2
    dsimp only [dirSineLp, dirSineH10]
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae]
  exact integral_dirSine3D_mul hL n m

lemma norm_dirSineLp {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℕ) :
    ‖dirSineLp hL n‖ = 1 := by
  have hsq : ‖dirSineLp hL n‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_dirSineLp hL n n]; simp
  nlinarith [norm_nonneg (dirSineLp hL n)]

/-- `L²(μBox3 L)` Dirichlet sine Fourier coefficient `⟪f, dirSineLp hL n⟫_ℝ`. -/
noncomputable def dirSineCoeffL2 {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L))
    (n : Fin 3 → ℕ) : ℝ :=
  ⟪f, dirSineLp hL n⟫_ℝ

lemma dirSineCoeffL2_zero {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℕ) :
    dirSineCoeffL2 hL 0 n = 0 := by
  unfold dirSineCoeffL2; exact inner_zero_left _

lemma dirSineCoeffL2_add {L : ℝ} (hL : 0 < L) (f g : Lp ℝ 2 (μBox3 L)) (n : Fin 3 → ℕ) :
    dirSineCoeffL2 hL (f + g) n = dirSineCoeffL2 hL f n + dirSineCoeffL2 hL g n := by
  unfold dirSineCoeffL2; exact inner_add_left _ _ _

lemma dirSineCoeffL2_sub {L : ℝ} (hL : 0 < L) (f g : Lp ℝ 2 (μBox3 L)) (n : Fin 3 → ℕ) :
    dirSineCoeffL2 hL (f - g) n = dirSineCoeffL2 hL f n - dirSineCoeffL2 hL g n := by
  unfold dirSineCoeffL2; exact inner_sub_left _ _ _

lemma dirSineCoeffL2_toLp_eq {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f)
    (n : Fin 3 → ℕ) :
    dirSineCoeffL2 hL ((memLp_two_μBox3_of_continuous L hf).toLp f) n =
      dirSineCoeff L f n := by
  unfold dirSineCoeffL2 dirSineCoeff
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L hf).coeFn_toLp,
    h1ValLp_embH1_coeFn L hL (dirSine3D L n) ((dirSine3D_contDiff L n).of_le (by simp))]
    with x h1 h2
  dsimp only [dirSineLp, dirSineH10]
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Finite-sum Bessel identity for `dirSineLp`:
`‖f - ∑_{n ∈ s} c_n • e_n‖² = ‖f‖² - ∑_{n ∈ s} c_n²`. -/
lemma norm_sub_dirSineLp_sum_sq {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L))
    (s : Finset (Fin 3 → ℕ)) :
    ‖f - ∑ n ∈ s, dirSineCoeffL2 hL f n • dirSineLp hL n‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ n ∈ s, dirSineCoeffL2 hL f n ^ 2 := by
  set v := ∑ n ∈ s, dirSineCoeffL2 hL f n • dirSineLp hL n
  rw [norm_sub_sq_real]
  have hinner : ⟪f, v⟫_ℝ = ∑ n ∈ s, dirSineCoeffL2 hL f n ^ 2 := by
    dsimp only [v]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_right]
    dsimp only [dirSineCoeffL2]
    ring
  have hnorm_v : ‖v‖ ^ 2 = ∑ n ∈ s, dirSineCoeffL2 hL f n ^ 2 := by
    dsimp only [v]
    rw [ncs_norm_finset_sum_sq_of_orth
      (fun n => dirSineCoeffL2 hL f n • dirSineLp hL n)
      (fun n m hnm => by
        rw [inner_smul_left, inner_smul_right, inner_dirSineLp hL n m]; simp [hnm]) s]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [norm_smul, Real.norm_eq_abs, norm_dirSineLp hL n, mul_one, sq_abs]
  rw [hinner, hnorm_v]; ring

/-- **Bessel's Inequality on ALL of `Lp ℝ 2 (μBox3 L)`:**
`Summable (fun n => dirSineCoeffL2 hL f n ^ 2)` and `∑' n, (dirSineCoeffL2 hL f n)^2 ≤ ‖f‖^2`. -/
theorem bessel_dirSineCoeffL2 {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    Summable (fun n : Fin 3 → ℕ => dirSineCoeffL2 hL f n ^ 2) ∧
      (∑' n : Fin 3 → ℕ, dirSineCoeffL2 hL f n ^ 2) ≤ ‖f‖ ^ 2 := by
  have hfin : ∀ s : Finset (Fin 3 → ℕ), ∑ n ∈ s, dirSineCoeffL2 hL f n ^ 2 ≤ ‖f‖ ^ 2 := fun s => by
    have h := norm_sub_dirSineLp_sum_sq hL f s
    nlinarith [sq_nonneg ‖f - ∑ n ∈ s, dirSineCoeffL2 hL f n • dirSineLp hL n‖]
  have hsum : Summable (fun n : Fin 3 → ℕ => dirSineCoeffL2 hL f n ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- **`L²(μBox3 L)` Parseval Expansion for Any Continuous Function `ψ`:**
`HasSum (fun n => dirSineCoeff L ψ n • dirSineLp hL n) (toLp ψ)`. -/
theorem hasSum_dirSineLp_of_continuous {L : ℝ} (hL : 0 < L) {ψ : R3 → ℝ} (hψ : Continuous ψ) :
    HasSum (fun n : Fin 3 → ℕ => dirSineCoeff L ψ n • dirSineLp hL n)
      ((memLp_two_μBox3_of_continuous L hψ).toLp ψ) := by
  set ψLp : Lp ℝ 2 (μBox3 L) := (memLp_two_μBox3_of_continuous L hψ).toLp ψ
  have hnorm_sq : ‖ψLp‖ ^ 2 = ∫ x in boxSetND b3 L, ψ x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L hψ).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hcoeff : ∀ n, dirSineCoeffL2 hL ψLp n = dirSineCoeff L ψ n :=
    fun n => dirSineCoeffL2_toLp_eq hL hψ n
  have hbessel := dirSine3D_bessel hL hψ
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hbessel
  obtain ⟨s₀, hs₀⟩ := hbessel (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s₀, fun s hs => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hsub := norm_sub_dirSineLp_sum_sq hL ψLp s
  simp_rw [hcoeff] at hsub
  have hdist := hs₀ s hs
  rw [Real.dist_eq, abs_lt] at hdist
  have hdiff : ‖ψLp - ∑ n ∈ s, dirSineCoeff L ψ n • dirSineLp hL n‖ ^ 2 < ε ^ 2 := by
    rw [hsub, hnorm_sq]; linarith
  nlinarith [norm_nonneg (ψLp - ∑ n ∈ s, dirSineCoeff L ψ n • dirSineLp hL n)]

/-- **`L²`-Parseval Pairing of ANY `f ∈ Lp ℝ 2 (μBox3 L)` Against ANY Continuous `ψ`:**
`HasSum (fun n => dirSineCoeffL2 hL f n * dirSineCoeff L ψ n) ⟪f, toLp ψ⟫_ℝ`. -/
theorem hasSum_dirSineCoeffL2_mul_continuous {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L))
    {ψ : R3 → ℝ} (hψ : Continuous ψ) :
    HasSum (fun n : Fin 3 → ℕ => dirSineCoeffL2 hL f n * dirSineCoeff L ψ n)
      ⟪f, (memLp_two_μBox3_of_continuous L hψ).toLp ψ⟫_ℝ := by
  have h := (hasSum_dirSineLp_of_continuous hL hψ).mapL (innerSL ℝ f)
  refine h.congr_fun fun n => ?_
  simp only [innerSL_apply_apply, inner_smul_right]
  unfold dirSineCoeffL2
  ring

/-- Summability of `|dirSineCoeffL2 hL f n / dirEig3D L n|` for every `f ∈ Lp ℝ 2 (μBox3 L)`. -/
lemma summable_abs_dirSineCoeffL2_div_eig {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    Summable (fun n : Fin 3 → ℕ => |dirSineCoeffL2 hL f n / dirEig3D L n|) := by
  have h1 := (bessel_dirSineCoeffL2 hL f).1
  have h2 := summable_inv_dirEig3D_sq hL
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    ((h1.add h2).mul_left (1 / 2 : ℝ))
  have hpos := dirEig3D_pos hL n
  rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have hsq : 0 ≤ (|dirSineCoeffL2 hL f n| - (dirEig3D L n)⁻¹) ^ 2 := sq_nonneg _
  nlinarith [sq_abs (dirSineCoeffL2 hL f n), hsq]

/-- **`L²(μBox3 L) → C(R3)` Dirichlet Green's Operator `greenC_L2`:**
`(G₀ f)(x) = ∑' n, (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x`. -/
noncomputable def greenC_L2 {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) (x : R3) : ℝ :=
  ∑' n : Fin 3 → ℕ, (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x

theorem continuous_greenC_L2 {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    Continuous (greenC_L2 hL f) := by
  unfold greenC_L2
  refine continuous_tsum
    (fun n => continuous_const.mul (dirSine3D_contDiff L n).continuous)
    ((summable_abs_dirSineCoeffL2_div_eig hL f).mul_right (Real.sqrt (2 / L) ^ 3))
    (fun n x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)

lemma greenC_L2_zero {L : ℝ} (hL : 0 < L) (x : R3) :
    greenC_L2 hL 0 x = 0 := by
  unfold greenC_L2
  simp [dirSineCoeffL2_zero]

lemma greenC_L2_sub {L : ℝ} (hL : 0 < L) (f g : Lp ℝ 2 (μBox3 L)) (x : R3) :
    greenC_L2 hL (f - g) x = greenC_L2 hL f x - greenC_L2 hL g x := by
  unfold greenC_L2
  have hsf : Summable (fun n : Fin 3 → ℕ =>
      (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x) :=
    Summable.of_norm_bounded
      ((summable_abs_dirSineCoeffL2_div_eig hL f).mul_right (Real.sqrt (2 / L) ^ 3))
      fun n => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)
  have hsg : Summable (fun n : Fin 3 → ℕ =>
      (dirSineCoeffL2 hL g n / dirEig3D L n) * dirSine3D L n x) :=
    Summable.of_norm_bounded
      ((summable_abs_dirSineCoeffL2_div_eig hL g).mul_right (Real.sqrt (2 / L) ^ 3))
      fun n => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)
  have hpt : (fun n : Fin 3 → ℕ =>
      (dirSineCoeffL2 hL (f - g) n / dirEig3D L n) * dirSine3D L n x) =
      fun n => (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x -
        (dirSineCoeffL2 hL g n / dirEig3D L n) * dirSine3D L n x := funext fun n => by
    rw [dirSineCoeffL2_sub]; ring
  rw [hpt, hsf.tsum_sub hsg]

/-- **Sharp `L²(μBox3 L) → L^∞(R3)` Bound for `greenC_L2`:**
`|greenC_L2 hL f x| ≤ dirGreenLinfConst L * ‖f‖`. -/
theorem abs_greenC_L2_le {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) (x : R3) :
    |greenC_L2 hL f x| ≤ dirGreenLinfConst L * ‖f‖ := by
  unfold greenC_L2 dirGreenLinfConst
  have hsum_maj := (summable_abs_dirSineCoeffL2_div_eig hL f).mul_right (Real.sqrt (2 / L) ^ 3)
  have hbd_n : ∀ n : Fin 3 → ℕ,
      |(dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x| ≤
        |dirSineCoeffL2 hL f n / dirEig3D L n| * Real.sqrt (2 / L) ^ 3 := fun n => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)
  have habs_le : |∑' n : Fin 3 → ℕ, (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x| ≤
      Real.sqrt (2 / L) ^ 3 * ∑' n : Fin 3 → ℕ, |dirSineCoeffL2 hL f n / dirEig3D L n| := by
    have h1 : |∑' n : Fin 3 → ℕ, (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x| ≤
        ∑' n : Fin 3 → ℕ, |(dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x| := by
      have h := norm_tsum_le_tsum_norm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => by rw [Real.norm_eq_abs]; exact hbd_n n) hsum_maj)
      simpa only [Real.norm_eq_abs] using h
    have h2 : ∑' n : Fin 3 → ℕ, |(dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x| ≤
        ∑' n : Fin 3 → ℕ, |dirSineCoeffL2 hL f n / dirEig3D L n| * Real.sqrt (2 / L) ^ 3 :=
      Summable.tsum_le_tsum hbd_n
        (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbd_n hsum_maj) hsum_maj
    rw [tsum_mul_right, mul_comm _ (Real.sqrt (2 / L) ^ 3)] at h2
    exact h1.trans h2
  -- Discrete Cauchy-Schwarz via AM-GM for `∑' n, |c_n| * λ_n⁻¹`:
  have hcs : ∑' n : Fin 3 → ℕ, |dirSineCoeffL2 hL f n / dirEig3D L n| ≤
      Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) * ‖f‖ := by
    have ⟨hsum_c, htsum_c⟩ := bessel_dirSineCoeffL2 hL f
    have hsum_e := summable_inv_dirEig3D_sq hL
    have hA_nn : 0 ≤ ∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2 :=
      tsum_nonneg fun _ => sq_nonneg _
    have hfin : ∀ s : Finset (Fin 3 → ℕ),
        ∑ n ∈ s, |dirSineCoeffL2 hL f n / dirEig3D L n| ≤
          Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) * ‖f‖ := fun s => by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun n => (dirEig3D L n)⁻¹) (fun n => |dirSineCoeffL2 hL f n|)
      have hrew : ∑ n ∈ s, (dirEig3D L n)⁻¹ * |dirSineCoeffL2 hL f n| =
          ∑ n ∈ s, |dirSineCoeffL2 hL f n / dirEig3D L n| :=
        Finset.sum_congr rfl fun n _ => by
          rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr (dirEig3D_pos hL n)), mul_comm]
      rw [hrew] at hsq
      have h1 : ∑ n ∈ s, (dirEig3D L n)⁻¹ ^ 2 ≤ ∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2 :=
        hsum_e.sum_le_tsum s fun _ _ => sq_nonneg _
      have h2 : ∑ n ∈ s, |dirSineCoeffL2 hL f n| ^ 2 ≤ ‖f‖ ^ 2 := by
        simp_rw [sq_abs]
        exact (hsum_c.sum_le_tsum s fun _ _ => sq_nonneg _).trans htsum_c
      have hprod : (∑ n ∈ s, |dirSineCoeffL2 hL f n / dirEig3D L n|) ^ 2 ≤
          (Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA_nn]
        exact hsq.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA_nn)
      have hnn1 : 0 ≤ ∑ n ∈ s, |dirSineCoeffL2 hL f n / dirEig3D L n| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hnn2 : 0 ≤ Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) * ‖f‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      nlinarith
    exact (summable_abs_dirSineCoeffL2_div_eig hL f).tsum_le_of_sum_le hfin
  calc |∑' n : Fin 3 → ℕ, (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x|
      ≤ Real.sqrt (2 / L) ^ 3 * ∑' n : Fin 3 → ℕ, |dirSineCoeffL2 hL f n / dirEig3D L n| := habs_le
    _ ≤ Real.sqrt (2 / L) ^ 3 *
          (Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = _ := by ring

/-- **`L²(μBox3 L) → H¹₀(Q_L)` Dirichlet Green's Operator `greenH10_L2`:**
`∑' n, (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineH10 hL n`. -/
noncomputable def greenH10_L2 {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) : H10Box3 L hL :=
  ∑' n : Fin 3 → ℕ, (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineH10 hL n

theorem hasSum_greenH10_L2 {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    HasSum (fun n : Fin 3 → ℕ => (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineH10 hL n)
      (greenH10_L2 hL f) := by
  have : CompleteSpace (H10Box3 L hL) := (isClosed_H10Box3 L hL).completeSpace_coe
  have hsum : Summable (fun n : Fin 3 → ℕ =>
      (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineH10 hL n) := by
    refine ncs_summable_of_orth_sq _ (fun n m hnm => ?_) ?_
    · rw [inner_smul_left, inner_smul_right, inner_dirSineH10 hL n m]; simp [hnm]
    · set lam0 : ℝ := 3 * (Real.pi / L) ^ 2
      have hlam0_pos : 0 < lam0 := by dsimp only [lam0]; positivity
      have hlam_ge : ∀ n : Fin 3 → ℕ, lam0 ≤ dirEig3D L n := fun n => by
        unfold dirEig3D; dsimp only [lam0]
        have h0 : (1 : ℝ) ≤ ((n 0 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (n 0)]
        have h1 : (1 : ℝ) ≤ ((n 1 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (n 1)]
        have h2 : (1 : ℝ) ≤ ((n 2 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (n 2)]
        nlinarith [sq_nonneg (Real.pi / L)]
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
        ((bessel_dirSineCoeffL2 hL f).1.mul_left ((lam0⁻¹ + 1) * lam0⁻¹))
      have hnorm_sq : ‖(dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineH10 hL n‖ ^ 2 =
          dirSineCoeffL2 hL f n ^ 2 * ((dirEig3D L n)⁻¹ + 1) * (dirEig3D L n)⁻¹ := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
          inner_dirSineH10 hL n n]
        simp only [↓reduceIte]
        have hpos := (dirEig3D_pos hL n).ne'
        field_simp [hpos]
      rw [hnorm_sq]
      have hinv_le : (dirEig3D L n)⁻¹ ≤ lam0⁻¹ := inv_anti₀ hlam0_pos (hlam_ge n)
      have hpos_inv : 0 ≤ (dirEig3D L n)⁻¹ := inv_nonneg.mpr (dirEig3D_pos hL n).le
      have hprod_le : ((dirEig3D L n)⁻¹ + 1) * (dirEig3D L n)⁻¹ ≤ (lam0⁻¹ + 1) * lam0⁻¹ :=
        mul_le_mul (by linarith) hinv_le hpos_inv (by positivity)
      calc dirSineCoeffL2 hL f n ^ 2 * ((dirEig3D L n)⁻¹ + 1) * (dirEig3D L n)⁻¹
          = ((dirEig3D L n)⁻¹ + 1) * (dirEig3D L n)⁻¹ * dirSineCoeffL2 hL f n ^ 2 := by ring
        _ ≤ (lam0⁻¹ + 1) * lam0⁻¹ * dirSineCoeffL2 hL f n ^ 2 :=
            mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _)
  exact hsum.hasSum

lemma greenH10_L2_zero {L : ℝ} (hL : 0 < L) :
    greenH10_L2 hL 0 = 0 := by
  unfold greenH10_L2
  simp [dirSineCoeffL2_zero]

lemma greenH10_L2_sub {L : ℝ} (hL : 0 < L) (f g : Lp ℝ 2 (μBox3 L)) :
    greenH10_L2 hL (f - g) = greenH10_L2 hL f - greenH10_L2 hL g := by
  have h1 := hasSum_greenH10_L2 hL f
  have h2 := hasSum_greenH10_L2 hL g
  have h3 := hasSum_greenH10_L2 hL (f - g)
  have hsub := h1.sub h2
  have hpt : (fun n : Fin 3 → ℕ =>
      (dirSineCoeffL2 hL (f - g) n / dirEig3D L n) • dirSineH10 hL n) =
      fun n => (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineH10 hL n -
        (dirSineCoeffL2 hL g n / dirEig3D L n) • dirSineH10 hL n := funext fun n => by
    rw [dirSineCoeffL2_sub, sub_div, sub_smul]
  rw [hpt] at h3
  exact h3.unique hsub

/-- **Gradient `L²` Bound for `greenH10_L2`:**
`‖h1GradLp L (greenH10_L2 hL f).1‖ ≤ (L / Real.pi) * ‖f‖`. -/
theorem norm_h1GradLp_greenH10_L2_le {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    ‖h1GradLp L (greenH10_L2 hL f).1‖ ≤ (L / Real.pi) * ‖f‖ := by
  let G : H10Box3 L hL →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) :=
    (h1GradLp L).comp (H10Box3 L hL).subtypeL
  have hsumG : HasSum (fun n : Fin 3 → ℕ =>
      (dirSineCoeffL2 hL f n / dirEig3D L n) • h1GradLp L (dirSineH10 hL n).1)
      (h1GradLp L (greenH10_L2 hL f).1) :=
    ((hasSum_greenH10_L2 hL f).mapL G).congr_fun fun n => by simp [G]
  have hgrad_inner : ∀ n m : Fin 3 → ℕ,
      ⟪h1GradLp L (dirSineH10 hL n).1, h1GradLp L (dirSineH10 hL m).1⟫_ℝ =
        if n = m then dirEig3D L n else 0 := fun n m => by
    dsimp only [dirSineH10]
    rw [grad_inner_dirSine3D_eq hL n ((dirSine3D_contDiff L m).of_le (by simp))
      (dirSine3D_vanishesBoxBdry hL m)]
    unfold dirSineCoeff
    have hcomm : (fun x : R3 => dirSine3D L m x * dirSine3D L n x) =
        fun x => dirSine3D L n x * dirSine3D L m x := funext fun x => mul_comm _ _
    rw [hcomm, integral_dirSine3D_mul hL n m]
    split_ifs <;> ring
  have hnorm_sq_lim : Tendsto (fun s : Finset (Fin 3 → ℕ) =>
      ‖∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) • h1GradLp L (dirSineH10 hL n).1‖ ^ 2)
      atTop (nhds (‖h1GradLp L (greenH10_L2 hL f).1‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp hsumG
  have hle_fin : ∀ s : Finset (Fin 3 → ℕ),
      ‖∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) • h1GradLp L (dirSineH10 hL n).1‖ ^ 2 ≤
        ((L / Real.pi) * ‖f‖) ^ 2 := fun s => by
    rw [ncs_norm_finset_sum_sq_of_orth
      (fun n => (dirSineCoeffL2 hL f n / dirEig3D L n) • h1GradLp L (dirSineH10 hL n).1)
      (fun n m hnm => by
        rw [inner_smul_left, inner_smul_right, hgrad_inner n m]; simp [hnm]) s]
    have hterm_le : ∀ n : Fin 3 → ℕ,
        ‖(dirSineCoeffL2 hL f n / dirEig3D L n) • h1GradLp L (dirSineH10 hL n).1‖ ^ 2 ≤
          (L / Real.pi) ^ 2 * dirSineCoeffL2 hL f n ^ 2 := fun n => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
        hgrad_inner n n]
      simp only [↓reduceIte]
      have hpos := dirEig3D_pos hL n
      have heig_ge : (Real.pi / L) ^ 2 ≤ dirEig3D L n := by
        unfold dirEig3D
        have h0 : (1 : ℝ) ≤ ((n 0 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (n 0)]
        have h1 : (0 : ℝ) ≤ ((n 1 : ℝ) + 1) ^ 2 := sq_nonneg _
        have h2 : (0 : ℝ) ≤ ((n 2 : ℝ) + 1) ^ 2 := sq_nonneg _
        nlinarith [sq_nonneg (Real.pi / L)]
      have hinv_le : (dirEig3D L n)⁻¹ ≤ (L / Real.pi) ^ 2 := by
        have hpiL : 0 < (Real.pi / L) ^ 2 := by positivity
        have hinv := inv_anti₀ hpiL heig_ge
        refine hinv.trans_eq ?_
        field_simp [hL.ne', Real.pi_ne_zero]
      have hrew : (dirSineCoeffL2 hL f n / dirEig3D L n) ^ 2 * dirEig3D L n =
          (dirEig3D L n)⁻¹ * dirSineCoeffL2 hL f n ^ 2 := by
        field_simp [hpos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
    calc ∑ n ∈ s, ‖(dirSineCoeffL2 hL f n / dirEig3D L n) • h1GradLp L (dirSineH10 hL n).1‖ ^ 2
        ≤ ∑ n ∈ s, (L / Real.pi) ^ 2 * dirSineCoeffL2 hL f n ^ 2 :=
          Finset.sum_le_sum fun n _ => hterm_le n
      _ = (L / Real.pi) ^ 2 * ∑ n ∈ s, dirSineCoeffL2 hL f n ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (L / Real.pi) ^ 2 * ‖f‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have ⟨hsum_c, htsum_c⟩ := bessel_dirSineCoeffL2 hL f
          exact (hsum_c.sum_le_tsum s fun _ _ => sq_nonneg _).trans htsum_c
      _ = ((L / Real.pi) * ‖f‖) ^ 2 := by ring
  have hsq_le : ‖h1GradLp L (greenH10_L2 hL f).1‖ ^ 2 ≤ ((L / Real.pi) * ‖f‖) ^ 2 :=
    le_of_tendsto hnorm_sq_lim (Eventually.of_forall hle_fin)
  have hnn : 0 ≤ (L / Real.pi) * ‖f‖ := mul_nonneg (by positivity) (norm_nonneg _)
  nlinarith [norm_nonneg (h1GradLp L (greenH10_L2 hL f).1)]

/-- **Exact Weak Poisson Identity on ALL of `H10Box3 L hL` for ANY `f ∈ Lp ℝ 2 (μBox3 L)`:**
`⟪h1GradLp L (greenH10_L2 hL f).1, h1GradLp L φ.1⟫_ℝ = ⟪f, h1ValLp L φ.1⟫_ℝ`. -/
theorem greenH10_L2_weak_poisson {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L))
    (φ : H10Box3 L hL) :
    ⟪h1GradLp L (greenH10_L2 hL f).1, h1GradLp L φ.1⟫_ℝ = ⟪f, h1ValLp L φ.1⟫_ℝ := by
  let u : H1Box3 L := (greenH10_L2 hL f).1
  have hclosed : IsClosed {w : H1Box3 L |
      ⟪h1GradLp L u, h1GradLp L w⟫_ℝ = ⟪f, h1ValLp L w⟫_ℝ} :=
    isClosed_eq
      (continuous_const.inner (h1GradLp L).continuous)
      (continuous_const.inner (h1ValLp L).continuous)
  exact H10Box3_closed_prop hL hclosed (fun ψ hψ hψ_bdry => by
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
    let T : H10Box3 L hL →L[ℝ] ℝ :=
      (innerSL ℝ (h1GradLp L (embH1 L hL ψ hψ1))).comp
        ((h1GradLp L).comp (H10Box3 L hL).subtypeL)
    have hsum_T := (hasSum_greenH10_L2 hL f).mapL T
    have hT_eq : T (greenH10_L2 hL f) =
        ⟪h1GradLp L u, h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ := by
      dsimp only [T, u, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.subtype_apply, innerSL_apply_apply]
      exact real_inner_comm _ _
    have hterm : ∀ n : Fin 3 → ℕ,
        dirSineCoeffL2 hL f n * dirSineCoeff L ψ n =
          T ((dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineH10 hL n) := fun n => by
      rw [map_smul, smul_eq_mul]
      dsimp only [T, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.subtype_apply, innerSL_apply_apply]
      rw [real_inner_comm]
      dsimp only [dirSineH10]
      rw [grad_inner_dirSine3D_eq hL n hψ1 hψ_bdry]
      have hpos := (dirEig3D_pos hL n).ne'
      field_simp [hpos]
    have hsum_pars := hasSum_dirSineCoeffL2_mul_continuous hL f hψ.continuous
    have hlhs_eq : ⟪h1GradLp L u, h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ =
        ⟪f, (memLp_two_μBox3_of_continuous L hψ.continuous).toLp ψ⟫_ℝ := by
      rw [← hT_eq]
      exact (hsum_T.congr_fun hterm).unique hsum_pars
    have hψLp_eq : h1ValLp L (embH1 L hL ψ hψ1) =
        (memLp_two_μBox3_of_continuous L hψ.continuous).toLp ψ := by
      rw [Lp.ext_iff]
      filter_upwards [h1ValLp_embH1_coeFn L hL ψ hψ1,
        (memLp_two_μBox3_of_continuous L hψ.continuous).coeFn_toLp] with x h1 h2
      rw [h1, h2]
    rw [hlhs_eq, hψLp_eq]) φ.1 φ.2

/-- Exact `L²` identification `h1ValLp L (greenH10_L2 hL f).1 = toLp (greenC_L2 hL f)`. -/
theorem h1ValLp_greenH10_L2_eq {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    h1ValLp L (greenH10_L2 hL f).1 =
      (memLp_two_μBox3_of_continuous L (continuous_greenC_L2 hL f)).toLp (greenC_L2 hL f) := by
  let gLp : Lp ℝ 2 (μBox3 L) :=
    (memLp_two_μBox3_of_continuous L (continuous_greenC_L2 hL f)).toLp (greenC_L2 hL f)
  let V : H10Box3 L hL →L[ℝ] Lp ℝ 2 (μBox3 L) := (h1ValLp L).comp (H10Box3 L hL).subtypeL
  have hsum1 : HasSum
      (fun n : Fin 3 → ℕ => (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineLp hL n)
      (h1ValLp L (greenH10_L2 hL f).1) :=
    ((hasSum_greenH10_L2 hL f).mapL V).congr_fun fun n => by simp [V, dirSineLp]
  have hsum2 : HasSum
      (fun n : Fin 3 → ℕ => (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineLp hL n) gLp := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hmaj := (summable_abs_dirSineCoeffL2_div_eig hL f).mul_right (Real.sqrt (2 / L) ^ 3)
    have hvol_pos : 0 < Real.sqrt (L ^ 3) := Real.sqrt_pos.mpr (pow_pos hL 3)
    obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.mp hmaj) (ε / (2 * Real.sqrt (L ^ 3)))
      (by positivity)
    refine ⟨s₀, fun s hs => ?_⟩
    rw [dist_eq_norm]
    have hpw : ∀ x : R3,
        |(∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x) -
          greenC_L2 hL f x| ≤ ε / (2 * Real.sqrt (L ^ 3)) := fun x => by
      have hsumm_x : Summable (fun n : Fin 3 → ℕ =>
          (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x) :=
        Summable.of_norm_bounded hmaj fun n => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)
      have hdiff_eq : greenC_L2 hL f x -
          ∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x =
          ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            (dirSineCoeffL2 hL f n.1 / dirEig3D L n.1) * dirSine3D L n.1 x := by
        unfold greenC_L2
        have h := hsumm_x.sum_add_tsum_compl (s := s)
        linarith
      rw [abs_sub_comm, hdiff_eq]
      have hcompl_maj : Summable (fun n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)) =>
          |dirSineCoeffL2 hL f n.1 / dirEig3D L n.1| * Real.sqrt (2 / L) ^ 3) :=
        hmaj.subtype _
      have hcompl_x : Summable (fun n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)) =>
          (dirSineCoeffL2 hL f n.1 / dirEig3D L n.1) * dirSine3D L n.1 x) :=
        hsumm_x.subtype _
      have hle1 : |∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
          (dirSineCoeffL2 hL f n.1 / dirEig3D L n.1) * dirSine3D L n.1 x| ≤
          ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            |dirSineCoeffL2 hL f n.1 / dirEig3D L n.1| * Real.sqrt (2 / L) ^ 3 := by
        have hnt := norm_tsum_le_tsum_norm hcompl_x.norm
        simp only [Real.norm_eq_abs] at hnt
        exact hnt.trans (Summable.tsum_le_tsum
          (fun n => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n.1 x) (abs_nonneg _))
          hcompl_x.abs hcompl_maj)
      have hle2 : ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
          |dirSineCoeffL2 hL f n.1 / dirEig3D L n.1| * Real.sqrt (2 / L) ^ 3 ≤
          ε / (2 * Real.sqrt (L ^ 3)) := by
        refine le_of_tendsto hcompl_maj.hasSum (Eventually.of_forall fun t => ?_)
        let t' : Finset (Fin 3 → ℕ) := t.map ⟨Subtype.val, Subtype.val_injective⟩
        have hdisj : Disjoint t' s₀ := by
          rw [Finset.disjoint_left]
          intro a ha ha0
          obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_map.mp ha
          exact hb (Finset.mem_coe.mpr (hs ha0))
        have hsum_t := hs₀ t' hdisj
        have heq_t : ∑ x ∈ t, |dirSineCoeffL2 hL f x.1 / dirEig3D L x.1| * Real.sqrt (2 / L) ^ 3 =
            ∑ x ∈ t', |dirSineCoeffL2 hL f x / dirEig3D L x| * Real.sqrt (2 / L) ^ 3 := by
          simp [t']
        rw [heq_t]
        have hnn : 0 ≤ ∑ x ∈ t', |dirSineCoeffL2 hL f x / dirEig3D L x| * Real.sqrt (2 / L) ^ 3 :=
          Finset.sum_nonneg fun _ _ => by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hsum_t
        exact hsum_t.le
      exact hle1.trans hle2
    have hsum_ae : ∀ t : Finset (Fin 3 → ℕ),
        (∑ n ∈ t, (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineLp hL n : Lp ℝ 2 (μBox3 L)) =ᵐ[
          μBox3 L]
        fun x => ∑ n ∈ t, (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 (μBox3 L)] with x hx; simpa using hx
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [
          Lp.coeFn_add ((dirSineCoeffL2 hL f a / dirEig3D L a) • dirSineLp hL a)
            (∑ n ∈ t, (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineLp hL n),
          Lp.coeFn_smul (dirSineCoeffL2 hL f a / dirEig3D L a) (dirSineLp hL a),
          h1ValLp_embH1_coeFn L hL (dirSine3D L a) ((dirSine3D_contDiff L a).of_le (by simp)),
          ih] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h4, Finset.sum_insert ha]
        dsimp only [dirSineLp, dirSineH10]
        rw [h3]
    have hfn_sub : ((∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineLp hL n) - gLp :
        Lp ℝ 2 (μBox3 L)) =ᵐ[μBox3 L]
        fun x => (∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x) -
          greenC_L2 hL f x := by
      filter_upwards [
        Lp.coeFn_sub (∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineLp hL n) gLp,
        hsum_ae s,
        (memLp_two_μBox3_of_continuous L (continuous_greenC_L2 hL f)).coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hnorm_sq : ‖(∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineLp hL n) -
        gLp‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have hint_eq : ∫ x, ⟪((∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineLp hL n) -
            gLp) x,
          ((∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineLp hL n) - gLp) x⟫_ℝ ∂μBox3 L =
          ∫ x in boxSetND b3 L,
            ((∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x) -
              greenC_L2 hL f x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hfn_sub] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rw [hint_eq]
      have hcont_diff : Continuous (fun x : R3 =>
          ((∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) * dirSine3D L n x) -
            greenC_L2 hL f x) ^ 2) :=
        ((sl_cont_finset_sum s fun n _ =>
          continuous_const.mul (dirSine3D_contDiff L n).continuous).sub
            (continuous_greenC_L2 hL f)).pow 2
      have hle_int := setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L hcont_diff)
        (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
        (measurableSet_boxSetND b3 L)
        (fun x _ => by
          have h := hpw x
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
          rwa [sq_abs] at hsq)
      have hvol : ∫ _x in boxSetND b3 L, (ε / (2 * Real.sqrt (L ^ 3))) ^ 2 = (ε / 2) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
          ENNReal.toReal_ofReal (by positivity), div_pow, mul_pow,
          Real.sq_sqrt (by positivity)]
        field_simp [hL.ne']
      linarith
    nlinarith [norm_nonneg ((∑ n ∈ s, (dirSineCoeffL2 hL f n / dirEig3D L n) • dirSineLp hL n) -
      gLp)]
  exact hsum1.unique hsum2

/-- `MemLp` for the pointwise inner product `x ↦ ⟪V x, G x⟫_ℝ` of a continuous vector field
`V : R3 → R3` against any `G ∈ Lp R3 2 (μBox3 L)`. -/
lemma memLp_two_dotLp {L : ℝ} {V : R3 → R3} (hV : Continuous V) (G : Lp R3 2 (μBox3 L)) :
    MemLp (fun x : R3 => ⟪V x, G x⟫_ℝ) 2 (μBox3 L) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hV.continuousOn
  set C0 : ℝ := max C 0
  have hmeas : AEStronglyMeasurable (fun x : R3 => ⟪V x, G x⟫_ℝ) (μBox3 L) :=
    continuous_inner.comp_aestronglyMeasurable
      (hV.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable G))
  have hdom : MemLp (fun x : R3 => C0 * ‖G x‖) 2 (μBox3 L) :=
    (Lp.memLp G).norm.const_mul C0
  refine hdom.mono' hmeas ?_
  have hmem_ae : ∀ᵐ x ∂μBox3 L, x ∈ boxSetND b3 L :=
    ae_restrict_mem (measurableSet_boxSetND b3 L)
  filter_upwards [hmem_ae] with x hx
  have hVx : ‖V x‖ ≤ C0 := (hC x (boxSetND_subset_closedBox3 L hx)).trans (le_max_left _ _)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (V x) (G x)).trans (mul_le_mul_of_nonneg_right hVx (norm_nonneg _))

/-- Pointwise inner product `dotLp L V hV G ∈ Lp ℝ 2 (μBox3 L)` representing `x ↦ ⟪V x, G x⟫_ℝ`. -/
noncomputable def dotLp (L : ℝ) (V : R3 → R3) (hV : Continuous V)
    (G : Lp R3 2 (μBox3 L)) : Lp ℝ 2 (μBox3 L) :=
  (memLp_two_dotLp (L := L) hV G).toLp (fun x => ⟪V x, G x⟫_ℝ)

lemma dotLp_coeFn (L : ℝ) {V : R3 → R3} (hV : Continuous V) (G : Lp R3 2 (μBox3 L)) :
    (dotLp L V hV G : R3 → ℝ) =ᵐ[μBox3 L] fun x => ⟪V x, G x⟫_ℝ :=
  (memLp_two_dotLp (L := L) hV G).coeFn_toLp

/-- `L²` norm bound for `dotLp`: if `‖V x‖ ≤ M` on `closedBox3 L` (`0 ≤ M`), then
`‖dotLp L V hV G‖ ≤ M * ‖G‖`. -/
lemma norm_dotLp_le {L M : ℝ} (hM : 0 ≤ M) {V : R3 → R3} (hV : Continuous V)
    (hVb : ∀ x ∈ closedBox3 L, ‖V x‖ ≤ M) (G : Lp R3 2 (μBox3 L)) :
    ‖dotLp L V hV G‖ ≤ M * ‖G‖ := by
  have hsq : ‖dotLp L V hV G‖ ^ 2 ≤ (M * ‖G‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, mul_pow,
      ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, ← integral_const_mul]
    have hi1 : Integrable (fun x => ⟪(dotLp L V hV G) x, (dotLp L V hV G) x⟫_ℝ) (μBox3 L) :=
      MeasureTheory.L2.integrable_inner _ _
    have hi2 : Integrable (fun x => M ^ 2 * ⟪G x, G x⟫_ℝ) (μBox3 L) :=
      (MeasureTheory.L2.integrable_inner G G).const_mul (M ^ 2)
    refine integral_mono_ae hi1 hi2 ?_
    filter_upwards [dotLp_coeFn L hV G, ae_restrict_mem (measurableSet_boxSetND b3 L)]
      with x h1 hx
    rw [h1, RCLike.inner_apply, conj_trivial, real_inner_self_eq_norm_sq, ← sq, ← sq_abs]
    have hle : |⟪V x, G x⟫_ℝ| ≤ M * ‖G x‖ :=
      (abs_real_inner_le_norm (V x) (G x)).trans
        (mul_le_mul_of_nonneg_right (hVb x (boxSetND_subset_closedBox3 L hx)) (norm_nonneg _))
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rwa [mul_pow] at hpow
  nlinarith [norm_nonneg (dotLp L V hV G), mul_nonneg hM (norm_nonneg G)]

/-- `L²` norm bound for `toLp` of a continuous scalar `f : R3 → ℝ` bounded by `M` on
`closedBox3 L`. -/
lemma norm_toLp_continuous_le {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) {f : R3 → ℝ}
    (hf : Continuous f) (hfb : ∀ x ∈ closedBox3 L, |f x| ≤ M) :
    ‖(memLp_two_μBox3_of_continuous L hf).toLp f‖ ≤ M * Real.sqrt (L ^ 3) := by
  have hsq : ‖(memLp_two_μBox3_of_continuous L hf).toLp f‖ ^ 2 ≤ (M * Real.sqrt (L ^ 3)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have heq : ∫ x, ⟪((memLp_two_μBox3_of_continuous L hf).toLp f) x,
          ((memLp_two_μBox3_of_continuous L hf).toLp f) x⟫_ℝ ∂μBox3 L =
        ∫ x in boxSetND b3 L, f x ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_μBox3_of_continuous L hf).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, sq]
    rw [heq]
    have hmono := setIntegral_mono_on
      (integrableOn_boxSetND_of_continuousR b3 L (hf.pow 2))
      (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
      (measurableSet_boxSetND b3 L)
      (fun x hx => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hfb x (boxSetND_subset_closedBox3 L hx)) 2
        rwa [sq_abs] at h)
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
      ENNReal.toReal_ofReal (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    ring
  nlinarith [norm_nonneg ((memLp_two_μBox3_of_continuous L hf).toLp f),
    mul_nonneg hM (Real.sqrt_nonneg (L ^ 3))]

/-- Helper: finite-sum `coeFn` for `Lp ℝ 2 (μBox3 L)`. -/
lemma coeFn_finset_sum_Lp {L : ℝ} {ι : Type*} (s : Finset ι) (F : ι → Lp ℝ 2 (μBox3 L)) :
    ((∑ i ∈ s, F i : Lp ℝ 2 (μBox3 L)) : R3 → ℝ) =ᵐ[μBox3 L] fun x => ∑ i ∈ s, (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (μBox3 L)] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

lemma dotLp_sub_left {L : ℝ} {V₁ V₂ : R3 → R3} (hV₁ : Continuous V₁) (hV₂ : Continuous V₂)
    (G : Lp R3 2 (μBox3 L)) :
    dotLp L (fun x => V₁ x - V₂ x) (hV₁.sub hV₂) G =
      dotLp L V₁ hV₁ G - dotLp L V₂ hV₂ G := by
  rw [Lp.ext_iff]
  filter_upwards [dotLp_coeFn L (V := fun x => V₁ x - V₂ x) (hV₁.sub hV₂) G,
    Lp.coeFn_sub (dotLp L V₁ hV₁ G) (dotLp L V₂ hV₂ G),
    dotLp_coeFn L hV₁ G, dotLp_coeFn L hV₂ G] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4, inner_sub_left]

lemma dotLp_add_left {L : ℝ} {V₁ V₂ : R3 → R3} (hV₁ : Continuous V₁) (hV₂ : Continuous V₂)
    (G : Lp R3 2 (μBox3 L)) :
    dotLp L (fun x => V₁ x + V₂ x) (hV₁.add hV₂) G =
      dotLp L V₁ hV₁ G + dotLp L V₂ hV₂ G := by
  rw [Lp.ext_iff]
  filter_upwards [dotLp_coeFn L (V := fun x => V₁ x + V₂ x) (hV₁.add hV₂) G,
    Lp.coeFn_add (dotLp L V₁ hV₁ G) (dotLp L V₂ hV₂ G),
    dotLp_coeFn L hV₁ G, dotLp_coeFn L hV₂ G] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, inner_add_left]

lemma toLp_sub_continuous {L : ℝ} {f₁ f₂ : R3 → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    (memLp_two_μBox3_of_continuous L (f := fun x => f₁ x - f₂ x) (hf₁.sub hf₂)).toLp
        (fun x => f₁ x - f₂ x) =
      (memLp_two_μBox3_of_continuous L hf₁).toLp f₁ -
        (memLp_two_μBox3_of_continuous L hf₂).toLp f₂ := by
  rw [Lp.ext_iff]
  filter_upwards [
    (memLp_two_μBox3_of_continuous L (f := fun x => f₁ x - f₂ x) (hf₁.sub hf₂)).coeFn_toLp,
    Lp.coeFn_sub ((memLp_two_μBox3_of_continuous L hf₁).toLp f₁)
      ((memLp_two_μBox3_of_continuous L hf₂).toLp f₂),
    (memLp_two_μBox3_of_continuous L hf₁).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L hf₂).coeFn_toLp] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4]

lemma dotLp_sub_right {L : ℝ} {V : R3 → R3} (hV : Continuous V) (G₁ G₂ : Lp R3 2 (μBox3 L)) :
    dotLp L V hV (G₁ - G₂) = dotLp L V hV G₁ - dotLp L V hV G₂ := by
  rw [Lp.ext_iff]
  filter_upwards [dotLp_coeFn L hV (G₁ - G₂),
    Lp.coeFn_sub (dotLp L V hV G₁) (dotLp L V hV G₂),
    Lp.coeFn_sub G₁ G₂,
    dotLp_coeFn L hV G₁, dotLp_coeFn L hV G₂] with x h1 h2 hG h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4, hG, Pi.sub_apply, inner_sub_right]

lemma dotLp_congr_on_closedBox3 {L : ℝ} {V₁ V₂ : R3 → R3} (hV₁ : Continuous V₁)
    (hV₂ : Continuous V₂) (heq : ∀ x ∈ closedBox3 L, V₁ x = V₂ x) (G : Lp R3 2 (μBox3 L)) :
    dotLp L V₁ hV₁ G = dotLp L V₂ hV₂ G := by
  rw [Lp.ext_iff]
  filter_upwards [dotLp_coeFn L hV₁ G, dotLp_coeFn L hV₂ G,
    ae_restrict_mem (measurableSet_boxSetND b3 L)] with x h1 h2 hx
  rw [h1, h2, heq x (boxSetND_subset_closedBox3 L hx)]

lemma toLp_congr_on_closedBox3 {L : ℝ} {f₁ f₂ : R3 → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (heq : ∀ x ∈ closedBox3 L, f₁ x = f₂ x) :
    (memLp_two_μBox3_of_continuous L hf₁).toLp f₁ =
      (memLp_two_μBox3_of_continuous L hf₂).toLp f₂ := by
  rw [Lp.ext_iff]
  filter_upwards [(memLp_two_μBox3_of_continuous L hf₁).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L hf₂).coeFn_toLp,
    ae_restrict_mem (measurableSet_boxSetND b3 L)] with x h1 h2 hx
  rw [h1, h2, heq x (boxSetND_subset_closedBox3 L hx)]

end L2GreenAndDotLp

/-! ### Section 2: Unconditional Small-Data Banach Fixed-Point Solver & Weak DtN Pairing -/

section WeakConvSchrodSolver3D

/-- Combined `L² → (C⁰, ∇L²)` Green's operator constant `≥ 1`. -/
noncomputable def convGreenConst (L : ℝ) : ℝ :=
  max 1 (max (dirGreenLinfConst L) (L / Real.pi))

/-- Volume scaling constant `max 1 √(L³) ≥ 1`. -/
noncomputable def convVolConst (L : ℝ) : ℝ :=
  max 1 (Real.sqrt (L ^ 3))

/-- Master geometry constant `convK0 L := convGreenConst L * convVolConst L ≥ 1`. -/
noncomputable def convK0 (L : ℝ) : ℝ :=
  convGreenConst L * convVolConst L

lemma one_le_convGreenConst (L : ℝ) : 1 ≤ convGreenConst L := le_max_left _ _
lemma convGreenConst_pos (L : ℝ) : 0 < convGreenConst L :=
  lt_of_lt_of_le zero_lt_one (one_le_convGreenConst L)
lemma dirGreenLinfConst_le_convGreenConst (L : ℝ) : dirGreenLinfConst L ≤ convGreenConst L :=
  (le_max_left _ _).trans (le_max_right _ _)
lemma div_pi_le_convGreenConst (L : ℝ) : L / Real.pi ≤ convGreenConst L :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma one_le_convVolConst (L : ℝ) : 1 ≤ convVolConst L := le_max_left _ _
lemma convVolConst_pos (L : ℝ) : 0 < convVolConst L :=
  lt_of_lt_of_le zero_lt_one (one_le_convVolConst L)
lemma sqrt_cube_le_convVolConst (L : ℝ) : Real.sqrt (L ^ 3) ≤ convVolConst L := le_max_right _ _

lemma one_le_convK0 (L : ℝ) : 1 ≤ convK0 L := by
  unfold convK0
  have h1 := one_le_convGreenConst L
  have h2 := one_le_convVolConst L
  nlinarith

lemma convK0_pos (L : ℝ) : 0 < convK0 L := lt_of_lt_of_le zero_lt_one (one_le_convK0 L)
lemma convGreenConst_le_convK0 (L : ℝ) : convGreenConst L ≤ convK0 L := by
  unfold convK0
  have h1 := convGreenConst_pos L
  have h2 := one_le_convVolConst L
  nlinarith

lemma convVolConst_le_convK0 (L : ℝ) : convVolConst L ≤ convK0 L := by
  unfold convK0
  have h1 := one_le_convGreenConst L
  have h2 := convVolConst_pos L
  nlinarith

/-- Explicit `C⁰ × ∇L²` norm of the realizable weak harmonic lift of a `C²` boundary trace `g`. -/
noncomputable def harmLiftC1Norm {L : ℝ} (hL : 0 < L) (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) : ℝ :=
  max ‖weakHarmLiftCB hL g hg‖ ‖h1GradLp L (weakHarmLiftH1 hL g hg)‖

lemma harmLiftC1Norm_nonneg {L : ℝ} (hL : 0 < L) (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) :
    0 ≤ harmLiftC1Norm hL g hg :=
  le_trans (norm_nonneg _) (le_max_left _ _)

lemma abs_weakHarmLiftC_le_harmLiftC1Norm {L : ℝ} (hL : 0 < L) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    {x : R3} (hx : x ∈ closedBox3 L) :
    |weakHarmLiftC L g x| ≤ harmLiftC1Norm hL g hg := by
  have h1 : |weakHarmLiftC L g x| ≤ ‖weakHarmLiftCB hL g hg‖ := by
    have h := ContinuousMap.norm_coe_le_norm (weakHarmLiftCB hL g hg) ⟨x, hx⟩
    simpa [weakHarmLiftCB, Real.norm_eq_abs] using h
  exact h1.trans (le_max_left _ _)

lemma norm_h1GradLp_weakHarmLiftH1_le {L : ℝ} (hL : 0 < L) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    ‖h1GradLp L (weakHarmLiftH1 hL g hg)‖ ≤ harmLiftC1Norm hL g hg :=
  le_max_right _ _

/-- Explicit small-data radius for the nonlinear convection-reaction Schrödinger Calderón solver:
`1 / (16 * convK0 L * (N + 1)² * (M_A + M_q + 1))`. -/
noncomputable def convSchrodRadius (L M_A M_q : ℝ) (N : ℕ) : ℝ :=
  1 / (16 * convK0 L * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1))

lemma convSchrodRadius_pos {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) :
    0 < convSchrodRadius L M_A M_q N := by
  unfold convSchrodRadius
  have hK := convK0_pos L
  positivity

lemma convSchrodRadius_le_one_sixteenth {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) :
    convSchrodRadius L M_A M_q N ≤ 1 / 16 := by
  unfold convSchrodRadius
  have hK := one_le_convK0 L
  have hN : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hM : (1 : ℝ) ≤ M_A + M_q + 1 := by linarith
  have hden : (16 : ℝ) ≤ 16 * convK0 L * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) := by
    have h1 : (1 : ℝ) ≤ convK0 L * ((N : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hden

/-- Combined convection vector field `∑_{k=1}^N u(x)^k • A_k(x)`. -/
noncomputable def convNonlinVec (N : ℕ) (A : ℕ → R3 → R3) (u : R3 → ℝ) (x : R3) : R3 :=
  ∑ k ∈ Finset.Icc 1 N, (u x) ^ k • A k x

/-- Combined reaction potential `∑_{k=1}^N q_{k+1}(x) u(x)^{k+1}`. -/
noncomputable def convNonlinReact (N : ℕ) (q : ℕ → R3 → ℝ) (u : R3 → ℝ) (x : R3) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, q (k + 1) x * (u x) ^ (k + 1)

lemma continuous_convNonlinVec {N : ℕ} {A : ℕ → R3 → R3}
    (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k)) {u : R3 → ℝ} (hu : Continuous u) :
    Continuous (convNonlinVec N A u) := by
  unfold convNonlinVec
  exact sl_cont_finset_sum (Finset.Icc 1 N) fun k hk => (hu.pow k).smul (hA_c k hk)

lemma continuous_convNonlinReact {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1))) {u : R3 → ℝ} (hu : Continuous u) :
    Continuous (convNonlinReact N q u) := by
  unfold convNonlinReact
  exact sl_cont_finset_sum (Finset.Icc 1 N) fun k hk => (hq_c k hk).mul (hu.pow (k + 1))

/-- Nonlinear fixed-point map `Φ_{A,q,g} : Lp ℝ 2 (μBox3 L) → Lp ℝ 2 (μBox3 L)` sending
`f = -Δ w` to `-(∑_{k=1}^N u^k ⟨A_k, ∇u⟩ + ∑_{k=1}^N q_{k+1} u^{k+1})` where `u = u₀ + G₀ f`. -/
noncomputable def convOp {L : ℝ} (hL : 0 < L) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (f : Lp ℝ 2 (μBox3 L)) : Lp ℝ 2 (μBox3 L) :=
  let uC : R3 → ℝ := fun x => weakHarmLiftC L g x + greenC_L2 hL f x
  let huC : Continuous uC := (continuous_weakHarmLiftC hL hg).add (continuous_greenC_L2 hL f)
  let gradU : Lp R3 2 (μBox3 L) :=
    h1GradLp L (weakHarmLiftH1 hL g hg + (greenH10_L2 hL f).1);
  -(dotLp L (convNonlinVec N A uC) (continuous_convNonlinVec hA_c huC) gradU +
    (memLp_two_μBox3_of_continuous L (continuous_convNonlinReact hq_c huC)).toLp
      (convNonlinReact N q uC))

/-- Quadratic a priori bound constant `4 (N + 1) (M_A + M_q + 1) convVolConst L`. -/
noncomputable def convQuadConst (L M_A M_q : ℝ) (N : ℕ) : ℝ :=
  4 * ((N : ℝ) + 1) * (M_A + M_q + 1) * convVolConst L

lemma convQuadConst_nonneg {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) :
    0 ≤ convQuadConst L M_A M_q N := by
  unfold convQuadConst
  have hV := convVolConst_pos L
  positivity

/-- Helper: if `‖f‖ ≤ r / (2 * convGreenConst L)` with `0 ≤ r`, then `|u_C(f) x| ≤ 2 * r` on
`closedBox3 L` and `‖∇u(f)‖ ≤ 2 * r`. -/
private lemma convOp_u_grad_bounds {L : ℝ} (hL : 0 < L)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) {f : Lp ℝ 2 (μBox3 L)}
    (hf : ‖f‖ ≤ harmLiftC1Norm hL g hg / (2 * convGreenConst L)) :
    (∀ x ∈ closedBox3 L, |weakHarmLiftC L g x + greenC_L2 hL f x| ≤ 2 * harmLiftC1Norm hL g hg) ∧
      ‖h1GradLp L (weakHarmLiftH1 hL g hg + (greenH10_L2 hL f).1)‖ ≤
        2 * harmLiftC1Norm hL g hg := by
  set r := harmLiftC1Norm hL g hg
  have hr_nn : 0 ≤ r := harmLiftC1Norm_nonneg hL g hg
  have hG_pos : 0 < convGreenConst L := convGreenConst_pos L
  constructor
  · intro x hx
    have h1 : |weakHarmLiftC L g x| ≤ r := abs_weakHarmLiftC_le_harmLiftC1Norm hL hg hx
    have h2 : |greenC_L2 hL f x| ≤ r / 2 := by
      calc |greenC_L2 hL f x|
          ≤ dirGreenLinfConst L * ‖f‖ := abs_greenC_L2_le hL f x
        _ ≤ convGreenConst L * (r / (2 * convGreenConst L)) :=
            mul_le_mul (dirGreenLinfConst_le_convGreenConst L) hf (norm_nonneg _) hG_pos.le
        _ = r / 2 := by field_simp [hG_pos.ne']
    calc |weakHarmLiftC L g x + greenC_L2 hL f x|
        ≤ |weakHarmLiftC L g x| + |greenC_L2 hL f x| := abs_add_le _ _
      _ ≤ r + r / 2 := add_le_add h1 h2
      _ ≤ 2 * r := by linarith
  · rw [map_add]
    have h1 : ‖h1GradLp L (weakHarmLiftH1 hL g hg)‖ ≤ r := norm_h1GradLp_weakHarmLiftH1_le hL hg
    have h2 : ‖h1GradLp L (greenH10_L2 hL f).1‖ ≤ r / 2 := by
      calc ‖h1GradLp L (greenH10_L2 hL f).1‖
          ≤ (L / Real.pi) * ‖f‖ := norm_h1GradLp_greenH10_L2_le hL f
        _ ≤ convGreenConst L * (r / (2 * convGreenConst L)) :=
            mul_le_mul (div_pi_le_convGreenConst L) hf (norm_nonneg _) hG_pos.le
        _ = r / 2 := by field_simp [hG_pos.ne']
    calc ‖h1GradLp L (weakHarmLiftH1 hL g hg) + h1GradLp L (greenH10_L2 hL f).1‖
        ≤ ‖h1GradLp L (weakHarmLiftH1 hL g hg)‖ + ‖h1GradLp L (greenH10_L2 hL f).1‖ :=
          norm_add_le _ _
      _ ≤ r + r / 2 := add_le_add h1 h2
      _ ≤ 2 * r := by linarith

/-- Quadratic bound on `convOp`: for any `f` in the ball `‖f‖ ≤ r / (2 * convGreenConst L)` with
`2 * r ≤ 1`, `‖convOp ... f‖ ≤ convQuadConst L M_A M_q N * r ^ 2`. -/
lemma norm_convOp_le {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (h2r : 2 * harmLiftC1Norm hL g hg ≤ 1)
    {f : Lp ℝ 2 (μBox3 L)} (hf : ‖f‖ ≤ harmLiftC1Norm hL g hg / (2 * convGreenConst L)) :
    ‖convOp hL N hA_c hq_c hg f‖ ≤ convQuadConst L M_A M_q N * harmLiftC1Norm hL g hg ^ 2 := by
  set r := harmLiftC1Norm hL g hg
  have hr_nn : 0 ≤ r := harmLiftC1Norm_nonneg hL g hg
  have ⟨hu_b, hgrad_b⟩ := convOp_u_grad_bounds hL hg hf
  set uC : R3 → ℝ := fun x => weakHarmLiftC L g x + greenC_L2 hL f x
  have huC : Continuous uC := (continuous_weakHarmLiftC hL hg).add (continuous_greenC_L2 hL f)
  set gradU : Lp R3 2 (μBox3 L) := h1GradLp L (weakHarmLiftH1 hL g hg + (greenH10_L2 hL f).1)
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by
    rw [Nat.card_Icc]; simp
  have hvec_b : ∀ x ∈ closedBox3 L, ‖convNonlinVec N A uC x‖ ≤ (N : ℝ) * (2 * r) * M_A := by
    intro x hx
    unfold convNonlinVec
    calc ‖∑ k ∈ Finset.Icc 1 N, (uC x) ^ k • A k x‖
        ≤ ∑ k ∈ Finset.Icc 1 N, ‖(uC x) ^ k • A k x‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 N, (2 * r) * M_A := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
          have hpow1 : |uC x| ^ k ≤ (2 * r) ^ k :=
            pow_le_pow_left₀ (abs_nonneg _) (hu_b x hx) k
          have hpow2 : (2 * r) ^ k ≤ (2 * r) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) h2r hk1
          rw [pow_one] at hpow2
          exact mul_le_mul (hpow1.trans hpow2) (hA_b k hk x hx) (norm_nonneg _) (by positivity)
      _ = (N : ℝ) * (2 * r) * M_A := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hreact_b : ∀ x ∈ closedBox3 L, |convNonlinReact N q uC x| ≤ (N : ℝ) * M_q * (2 * r) ^ 2 := by
    intro x hx
    unfold convNonlinReact
    calc |∑ k ∈ Finset.Icc 1 N, q (k + 1) x * (uC x) ^ (k + 1)|
        ≤ ∑ k ∈ Finset.Icc 1 N, |q (k + 1) x * (uC x) ^ (k + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 N, M_q * (2 * r) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [abs_mul, abs_pow]
          have hpow1 : |uC x| ^ (k + 1) ≤ (2 * r) ^ (k + 1) :=
            pow_le_pow_left₀ (abs_nonneg _) (hu_b x hx) (k + 1)
          have hpow2 : (2 * r) ^ (k + 1) ≤ (2 * r) ^ 2 :=
            pow_le_pow_of_le_one (by positivity) h2r (by omega)
          exact mul_le_mul (hq_b k hk x hx) (hpow1.trans hpow2) (pow_nonneg (abs_nonneg _) _) hMq
      _ = (N : ℝ) * M_q * (2 * r) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hdot : ‖dotLp L (convNonlinVec N A uC) (continuous_convNonlinVec hA_c huC) gradU‖ ≤
      4 * (N : ℝ) * M_A * r ^ 2 := by
    calc ‖dotLp L (convNonlinVec N A uC) (continuous_convNonlinVec hA_c huC) gradU‖
        ≤ ((N : ℝ) * (2 * r) * M_A) * ‖gradU‖ :=
          norm_dotLp_le (by positivity) (continuous_convNonlinVec hA_c huC) hvec_b gradU
      _ ≤ ((N : ℝ) * (2 * r) * M_A) * (2 * r) :=
          mul_le_mul_of_nonneg_left hgrad_b (by positivity)
      _ = 4 * (N : ℝ) * M_A * r ^ 2 := by ring
  have hre : ‖(memLp_two_μBox3_of_continuous L (continuous_convNonlinReact hq_c huC)).toLp
      (convNonlinReact N q uC)‖ ≤ 4 * (N : ℝ) * M_q * convVolConst L * r ^ 2 := by
    calc ‖(memLp_two_μBox3_of_continuous L (continuous_convNonlinReact hq_c huC)).toLp
          (convNonlinReact N q uC)‖
        ≤ ((N : ℝ) * M_q * (2 * r) ^ 2) * Real.sqrt (L ^ 3) :=
          norm_toLp_continuous_le hL (by positivity) (continuous_convNonlinReact hq_c huC) hreact_b
      _ ≤ ((N : ℝ) * M_q * (2 * r) ^ 2) * convVolConst L :=
          mul_le_mul_of_nonneg_left (sqrt_cube_le_convVolConst L) (by positivity)
      _ = 4 * (N : ℝ) * M_q * convVolConst L * r ^ 2 := by ring
  unfold convOp
  dsimp only
  rw [norm_neg]
  have hV1 := one_le_convVolConst L
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc ‖dotLp L (convNonlinVec N A uC) (continuous_convNonlinVec hA_c huC) gradU +
        (memLp_two_μBox3_of_continuous L (continuous_convNonlinReact hq_c huC)).toLp
          (convNonlinReact N q uC)‖
      ≤ ‖dotLp L (convNonlinVec N A uC) (continuous_convNonlinVec hA_c huC) gradU‖ +
          ‖(memLp_two_μBox3_of_continuous L (continuous_convNonlinReact hq_c huC)).toLp
            (convNonlinReact N q uC)‖ := norm_add_le _ _
    _ ≤ 4 * (N : ℝ) * M_A * r ^ 2 + 4 * (N : ℝ) * M_q * convVolConst L * r ^ 2 :=
        add_le_add hdot hre
    _ ≤ 4 * (N : ℝ) * M_A * convVolConst L * r ^ 2 +
          4 * (N : ℝ) * M_q * convVolConst L * r ^ 2 := by
        have h1 : 4 * (N : ℝ) * M_A * r ^ 2 ≤ 4 * (N : ℝ) * M_A * convVolConst L * r ^ 2 := by
          have : 0 ≤ 4 * (N : ℝ) * M_A * r ^ 2 := by positivity
          nlinarith
        exact add_le_add h1 le_rfl
    _ ≤ convQuadConst L M_A M_q N * r ^ 2 := by
        unfold convQuadConst
        have hV_nn : 0 ≤ convVolConst L := (convVolConst_pos L).le
        have hsum_le : (N : ℝ) * (M_A + M_q) ≤ ((N : ℝ) + 1) * (M_A + M_q + 1) := by nlinarith
        have h4 : 4 * ((N : ℝ) * (M_A + M_q)) * convVolConst L ≤
            4 * (((N : ℝ) + 1) * (M_A + M_q + 1)) * convVolConst L := by nlinarith
        have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg r)
        linarith

/-- Explicit `O(r)`-Lipschitz bound on `convOp` over the closed ball
`‖f‖ ≤ r / (2 * convGreenConst L)` whenever `2 * r ≤ 1`. -/
lemma norm_convOp_sub_le {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (h2r : 2 * harmLiftC1Norm hL g hg ≤ 1)
    {f₁ f₂ : Lp ℝ 2 (μBox3 L)}
    (hf₁ : ‖f₁‖ ≤ harmLiftC1Norm hL g hg / (2 * convGreenConst L))
    (hf₂ : ‖f₂‖ ≤ harmLiftC1Norm hL g hg / (2 * convGreenConst L)) :
    ‖convOp hL N hA_c hq_c hg f₁ - convOp hL N hA_c hq_c hg f₂‖ ≤
      2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L * harmLiftC1Norm hL g hg * ‖f₁ - f₂‖ := by
  set r := harmLiftC1Norm hL g hg
  set d := ‖f₁ - f₂‖
  have hr_nn : 0 ≤ r := harmLiftC1Norm_nonneg hL g hg
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hG_pos : 0 < convGreenConst L := convGreenConst_pos L
  have ⟨hu₁_b, hgrad₁_b⟩ := convOp_u_grad_bounds hL hg hf₁
  have ⟨hu₂_b, _⟩ := convOp_u_grad_bounds hL hg hf₂
  set u₁ : R3 → ℝ := fun x => weakHarmLiftC L g x + greenC_L2 hL f₁ x
  set u₂ : R3 → ℝ := fun x => weakHarmLiftC L g x + greenC_L2 hL f₂ x
  have hu₁ : Continuous u₁ := (continuous_weakHarmLiftC hL hg).add (continuous_greenC_L2 hL f₁)
  have hu₂ : Continuous u₂ := (continuous_weakHarmLiftC hL hg).add (continuous_greenC_L2 hL f₂)
  set G₁ : Lp R3 2 (μBox3 L) := h1GradLp L (weakHarmLiftH1 hL g hg + (greenH10_L2 hL f₁).1)
  set G₂ : Lp R3 2 (μBox3 L) := h1GradLp L (weakHarmLiftH1 hL g hg + (greenH10_L2 hL f₂).1)
  have hdu : ∀ x : R3, |u₁ x - u₂ x| ≤ convGreenConst L * d := fun x => by
    have hpt : u₁ x - u₂ x = greenC_L2 hL (f₁ - f₂) x := by
      dsimp only [u₁, u₂]; rw [greenC_L2_sub]; ring
    rw [hpt]
    exact (abs_greenC_L2_le hL (f₁ - f₂) x).trans
      (mul_le_mul_of_nonneg_right (dirGreenLinfConst_le_convGreenConst L) hd_nn)
  have hdG : ‖G₁ - G₂‖ ≤ convGreenConst L * d := by
    have hGeq : G₁ - G₂ = h1GradLp L (greenH10_L2 hL (f₁ - f₂)).1 := by
      dsimp only [G₁, G₂]
      rw [greenH10_L2_sub, Submodule.coe_sub, map_add, map_add, map_sub]
      abel
    rw [hGeq]
    exact (norm_h1GradLp_greenH10_L2_le hL (f₁ - f₂)).trans
      (mul_le_mul_of_nonneg_right (div_pi_le_convGreenConst L) hd_nn)
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by rw [Nat.card_Icc]; simp
  -- Split `convOp f₁ - convOp f₂` into vector diff, grad diff, and reaction diff:
  have hsplit : convOp hL N hA_c hq_c hg f₁ - convOp hL N hA_c hq_c hg f₂ =
      -(dotLp L (fun x => convNonlinVec N A u₁ x - convNonlinVec N A u₂ x)
          ((continuous_convNonlinVec hA_c hu₁).sub (continuous_convNonlinVec hA_c hu₂)) G₁ +
        dotLp L (convNonlinVec N A u₂) (continuous_convNonlinVec hA_c hu₂) (G₁ - G₂) +
        (memLp_two_μBox3_of_continuous L
          ((continuous_convNonlinReact hq_c hu₁).sub (continuous_convNonlinReact hq_c hu₂))).toLp
          (fun x => convNonlinReact N q u₁ x - convNonlinReact N q u₂ x)) := by
    rw [dotLp_sub_left (continuous_convNonlinVec hA_c hu₁) (continuous_convNonlinVec hA_c hu₂) G₁,
      dotLp_sub_right (continuous_convNonlinVec hA_c hu₂) G₁ G₂,
      toLp_sub_continuous (continuous_convNonlinReact hq_c hu₁)
        (continuous_convNonlinReact hq_c hu₂)]
    unfold convOp
    dsimp only
    abel
  -- Term 1: `‖(V(u₁) - V(u₂)) · G₁‖`:
  have hdv_b : ∀ x ∈ closedBox3 L,
      ‖convNonlinVec N A u₁ x - convNonlinVec N A u₂ x‖ ≤
        (N : ℝ) * (N : ℝ) * M_A * convGreenConst L * d := fun x hx => by
    unfold convNonlinVec
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.Icc 1 N, ((u₁ x) ^ k • A k x - (u₂ x) ^ k • A k x)‖
        ≤ ∑ k ∈ Finset.Icc 1 N, ‖(u₁ x) ^ k • A k x - (u₂ x) ^ k • A k x‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 N, (N : ℝ) * M_A * convGreenConst L * d := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
          have hp := abs_pow_sub_pow_le (by positivity) (hu₁_b x hx) (hu₂_b x hx) k
          have hpow1 : (2 * r) ^ (k - 1) ≤ 1 := pow_le_one₀ (by positivity) h2r
          have h1 : |(u₁ x) ^ k - (u₂ x) ^ k| ≤ (N : ℝ) * convGreenConst L * d := by
            calc |(u₁ x) ^ k - (u₂ x) ^ k|
                ≤ (k : ℝ) * (2 * r) ^ (k - 1) * |u₁ x - u₂ x| := hp
              _ ≤ (N : ℝ) * 1 * (convGreenConst L * d) := by
                  have hka : (k : ℝ) * (2 * r) ^ (k - 1) ≤ (N : ℝ) * 1 :=
                    mul_le_mul hkN hpow1 (pow_nonneg (by positivity) _) (Nat.cast_nonneg N)
                  exact mul_le_mul hka (hdu x) (abs_nonneg _) (by positivity)
              _ = (N : ℝ) * convGreenConst L * d := by ring
          calc |(u₁ x) ^ k - (u₂ x) ^ k| * ‖A k x‖
              ≤ ((N : ℝ) * convGreenConst L * d) * M_A :=
                mul_le_mul h1 (hA_b k hk x hx) (norm_nonneg _) (by positivity)
            _ = (N : ℝ) * M_A * convGreenConst L * d := by ring
      _ = (N : ℝ) * (N : ℝ) * M_A * convGreenConst L * d := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hT1 : ‖dotLp L (fun x => convNonlinVec N A u₁ x - convNonlinVec N A u₂ x)
      ((continuous_convNonlinVec hA_c hu₁).sub (continuous_convNonlinVec hA_c hu₂)) G₁‖ ≤
      (N : ℝ) * (N : ℝ) * M_A * convGreenConst L * (2 * r) * d := by
    calc _ ≤ ((N : ℝ) * (N : ℝ) * M_A * convGreenConst L * d) * ‖G₁‖ :=
          norm_dotLp_le (by positivity) _ hdv_b G₁
      _ ≤ ((N : ℝ) * (N : ℝ) * M_A * convGreenConst L * d) * (2 * r) :=
          mul_le_mul_of_nonneg_left hgrad₁_b (by positivity)
      _ = _ := by ring
  -- Term 2: `‖V(u₂) · (G₁ - G₂)‖`:
  have hv₂_b : ∀ x ∈ closedBox3 L, ‖convNonlinVec N A u₂ x‖ ≤ (N : ℝ) * (2 * r) * M_A :=
    fun x hx => by
    unfold convNonlinVec
    calc ‖∑ k ∈ Finset.Icc 1 N, (u₂ x) ^ k • A k x‖
        ≤ ∑ k ∈ Finset.Icc 1 N, ‖(u₂ x) ^ k • A k x‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 N, (2 * r) * M_A := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
          have hpow := (pow_le_pow_left₀ (abs_nonneg _) (hu₂_b x hx) k).trans
            ((pow_le_pow_of_le_one (by positivity) h2r hk1).trans_eq (pow_one _))
          exact mul_le_mul hpow (hA_b k hk x hx) (norm_nonneg _) (by positivity)
      _ = (N : ℝ) * (2 * r) * M_A := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hT2 : ‖dotLp L (convNonlinVec N A u₂) (continuous_convNonlinVec hA_c hu₂) (G₁ - G₂)‖ ≤
      (N : ℝ) * M_A * convGreenConst L * (2 * r) * d := by
    calc _ ≤ ((N : ℝ) * (2 * r) * M_A) * ‖G₁ - G₂‖ :=
          norm_dotLp_le (by positivity) _ hv₂_b (G₁ - G₂)
      _ ≤ ((N : ℝ) * (2 * r) * M_A) * (convGreenConst L * d) :=
          mul_le_mul_of_nonneg_left hdG (by positivity)
      _ = _ := by ring
  -- Term 3: `‖R(u₁) - R(u₂)‖`:
  have hdr_b : ∀ x ∈ closedBox3 L,
      |convNonlinReact N q u₁ x - convNonlinReact N q u₂ x| ≤
        (N : ℝ) * ((N : ℝ) + 1) * M_q * (2 * r) * convGreenConst L * d := fun x hx => by
    unfold convNonlinReact
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Icc 1 N, (q (k + 1) x * (u₁ x) ^ (k + 1) - q (k + 1) x * (u₂ x) ^ (k + 1))|
        ≤ ∑ k ∈ Finset.Icc 1 N, |q (k + 1) x * (u₁ x) ^ (k + 1) - q (k + 1) x * (u₂ x) ^ (k + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 N, ((N : ℝ) + 1) * M_q * (2 * r) * convGreenConst L * d := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
            have : k ≤ N := (Finset.mem_Icc.mp hk).2
            exact_mod_cast (by omega : k + 1 ≤ N + 1)
          rw [← mul_sub, abs_mul]
          have hp := abs_pow_sub_pow_le (by positivity) (hu₁_b x hx) (hu₂_b x hx) (k + 1)
          rw [Nat.add_sub_cancel] at hp
          have hpow : (2 * r) ^ k ≤ 2 * r :=
            (pow_le_pow_of_le_one (by positivity) h2r hk1).trans_eq (pow_one _)
          have h1 : |(u₁ x) ^ (k + 1) - (u₂ x) ^ (k + 1)| ≤
              ((N : ℝ) + 1) * (2 * r) * convGreenConst L * d := by
            calc |(u₁ x) ^ (k + 1) - (u₂ x) ^ (k + 1)|
                ≤ ((k + 1 : ℕ) : ℝ) * (2 * r) ^ k * |u₁ x - u₂ x| := hp
              _ ≤ (((N : ℝ) + 1) * (2 * r)) * (convGreenConst L * d) :=
                  mul_le_mul (mul_le_mul hkN hpow (pow_nonneg (by positivity) _) (by positivity))
                    (hdu x) (abs_nonneg _) (by positivity)
              _ = _ := by ring
          calc |q (k + 1) x| * |(u₁ x) ^ (k + 1) - (u₂ x) ^ (k + 1)|
              ≤ M_q * (((N : ℝ) + 1) * (2 * r) * convGreenConst L * d) :=
                mul_le_mul (hq_b k hk x hx) h1 (abs_nonneg _) hMq
            _ = _ := by ring
      _ = (N : ℝ) * ((N : ℝ) + 1) * M_q * (2 * r) * convGreenConst L * d := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hT3 : ‖(memLp_two_μBox3_of_continuous L
      ((continuous_convNonlinReact hq_c hu₁).sub (continuous_convNonlinReact hq_c hu₂))).toLp
      (fun x => convNonlinReact N q u₁ x - convNonlinReact N q u₂ x)‖ ≤
      (N : ℝ) * ((N : ℝ) + 1) * M_q * convK0 L * (2 * r) * d := by
    calc _ ≤ ((N : ℝ) * ((N : ℝ) + 1) * M_q * (2 * r) * convGreenConst L * d) *
          Real.sqrt (L ^ 3) :=
          norm_toLp_continuous_le hL (by positivity)
            ((continuous_convNonlinReact hq_c hu₁).sub (continuous_convNonlinReact hq_c hu₂)) hdr_b
      _ ≤ ((N : ℝ) * ((N : ℝ) + 1) * M_q * (2 * r) * convGreenConst L * d) * convVolConst L :=
          mul_le_mul_of_nonneg_left (sqrt_cube_le_convVolConst L) (by positivity)
      _ = (N : ℝ) * ((N : ℝ) + 1) * M_q * convK0 L * (2 * r) * d := by unfold convK0; ring
  rw [hsplit, norm_neg]
  have hGK := convGreenConst_le_convK0 L
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hK_nn : 0 ≤ convK0 L := (convK0_pos L).le
  have h12 : (N : ℝ) * (N : ℝ) * M_A * convGreenConst L * (2 * r) * d +
      (N : ℝ) * M_A * convGreenConst L * (2 * r) * d ≤
      (N : ℝ) * ((N : ℝ) + 1) * M_A * convK0 L * (2 * r) * d := by
    have hcoeff : (N : ℝ) * ((N : ℝ) + 1) * M_A * (2 * r) * d ≥ 0 := by positivity
    nlinarith
  have hsum : (N : ℝ) * ((N : ℝ) + 1) * M_A * convK0 L * (2 * r) * d +
      (N : ℝ) * ((N : ℝ) + 1) * M_q * convK0 L * (2 * r) * d ≤
      2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L * r * d := by
    have h1 : (N : ℝ) * ((N : ℝ) + 1) * (M_A + M_q) ≤ ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) := by
      nlinarith
    have h2 : 0 ≤ convK0 L * (2 * r) * d := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    linarith
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith

/-- **Unconditional Small-Data Banach Fixed-Point Existence & Uniqueness in `Lp ℝ 2 (μBox3 L)`:**
With ZERO `C¹`, ZERO `div A_k = 0`, and ZERO boundary-vanishing hypothesis on `A_k`, for every
`C²` trace `g` with `harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N`, there exists a UNIQUE
`f ∈ Lp ℝ 2 (μBox3 L)` with `‖f‖ ≤ harmLiftC1Norm hL g hg / (2 * convGreenConst L)` solving
`f = convOp hL N hA_c hq_c hg f`! -/
theorem exists_unique_convSchrod_fixedPoint
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N) :
    ∃! f : Lp ℝ 2 (μBox3 L),
      ‖f‖ ≤ harmLiftC1Norm hL g hg / (2 * convGreenConst L) ∧
      f = convOp hL N hA_c hq_c hg f := by
  set r := harmLiftC1Norm hL g hg
  set ρ := r / (2 * convGreenConst L)
  have hr_nn : 0 ≤ r := harmLiftC1Norm_nonneg hL g hg
  have hG_pos : 0 < convGreenConst L := convGreenConst_pos L
  have hV_pos : 0 < convVolConst L := convVolConst_pos L
  have hK_pos : 0 < convK0 L := convK0_pos L
  have h2r : 2 * r ≤ 1 := by
    have h := hsm.trans (convSchrodRadius_le_one_sixteenth (L := L) hMA hMq N)
    linarith
  let B : Set (Lp ℝ 2 (μBox3 L)) := Metric.closedBall 0 ρ
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have hT_mem : ∀ f : Lp ℝ 2 (μBox3 L), f ∈ B → convOp hL N hA_c hq_c hg f ∈ B := by
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
    have hq_bd := norm_convOp_le hL hMA hMq N hA_c hA_b hq_c hq_b hg h2r hf
    have hcoeff : convQuadConst L M_A M_q N * r ≤ 1 / (2 * convGreenConst L) := by
      have hden_pos : 0 < 16 * convK0 L * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) := by positivity
      have h1 : convQuadConst L M_A M_q N * r ≤
          convQuadConst L M_A M_q N * convSchrodRadius L M_A M_q N :=
        mul_le_mul_of_nonneg_left hsm (convQuadConst_nonneg hMA hMq N)
      refine h1.trans ?_
      unfold convQuadConst convSchrodRadius convK0
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hfac : 4 * ((N : ℝ) + 1) * (M_A + M_q + 1) * convVolConst L *
          (1 / (16 * (convGreenConst L * convVolConst L) * ((N : ℝ) + 1) ^ 2 *
            (M_A + M_q + 1))) =
          1 / (4 * convGreenConst L * ((N : ℝ) + 1)) := by
        have hM_ne : M_A + M_q + 1 ≠ 0 := by positivity
        have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hG_pos.ne', hV_pos.ne', hM_ne, hN_ne]; ring
      rw [hfac]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    calc ‖convOp hL N hA_c hq_c hg f‖
        ≤ convQuadConst L M_A M_q N * r ^ 2 := hq_bd
      _ = (convQuadConst L M_A M_q N * r) * r := by ring
      _ ≤ (1 / (2 * convGreenConst L)) * r := mul_le_mul_of_nonneg_right hcoeff hr_nn
      _ = ρ := by dsimp only [ρ]; ring
  let T : B → B := fun f => ⟨convOp hL N hA_c hq_c hg f.1, hT_mem f.1 f.2⟩
  have hcontr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
    refine ⟨NNReal.coe_lt_coe.mp (by norm_num : (1 / 2 : ℝ) < 1),
      LipschitzWith.of_dist_le_mul fun f₁ f₂ => ?_⟩
    change dist (convOp hL N hA_c hq_c hg f₁.1) (convOp hL N hA_c hq_c hg f₂.1) ≤
      (1 / 2 : ℝ) * dist f₁.1 f₂.1
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := mem_closedBall_zero_iff.mp f₁.2
    have h2 := mem_closedBall_zero_iff.mp f₂.2
    have hlip := norm_convOp_sub_le hL hMA hMq N hA_c hA_b hq_c hq_b hg h2r h1 h2
    have hcoeff : 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L * r ≤ 1 / 2 := by
      have hbound := mul_le_mul_of_nonneg_left hsm (by positivity :
        0 ≤ 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L)
      refine hbound.trans ?_
      unfold convSchrodRadius
      have hM_ne : M_A + M_q + 1 ≠ 0 := by positivity
      have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
      have heq : 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L *
          (1 / (16 * convK0 L * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1))) = 1 / 8 := by
        field_simp [hK_pos.ne', hM_ne, hN_ne]; ring
      linarith
    exact hlip.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  have h0_mem : (0 : Lp ℝ 2 (μBox3 L)) ∈ B := by
    rw [Metric.mem_closedBall, dist_self]; dsimp only [ρ]; positivity
  have : Nonempty B := ⟨⟨0, h0_mem⟩⟩
  let fB : B := hcontr.fixedPoint T
  have hfp : T fB = fB := hcontr.fixedPoint_isFixedPt
  refine ⟨fB.1, ⟨mem_closedBall_zero_iff.mp fB.2, ?_⟩, ?_⟩
  · exact (congrArg Subtype.val hfp).symm
  · intro w ⟨hw_bd, hw_eq⟩
    have hw_mem : w ∈ B := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hw_bd
    have hTw : T ⟨w, hw_mem⟩ = ⟨w, hw_mem⟩ := Subtype.ext hw_eq.symm
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hTw)

/-- Unique small-data `L²(μBox3 L)` source `f^* = -Δ w` of the nonlinear convection-reaction
Schrödinger BVP. -/
noncomputable def weakConvSchrodSolF
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N) : Lp ℝ 2 (μBox3 L) :=
  (exists_unique_convSchrod_fixedPoint hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm).choose

lemma weakConvSchrodSolF_norm_le
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N) :
    ‖weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm‖ ≤
      harmLiftC1Norm hL g hg / (2 * convGreenConst L) :=
  (exists_unique_convSchrod_fixedPoint hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm).choose_spec.1.1

lemma weakConvSchrodSolF_eq
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N) :
    weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm =
      convOp hL N hA_c hq_c hg (weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm) :=
  (exists_unique_convSchrod_fixedPoint hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm).choose_spec.1.2

/-- Continuous realization `u_C = weakHarmLiftC L g + greenC_L2 f^*` of the nonlinear solution. -/
noncomputable def weakConvSchrodSolC
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N) (x : R3) : ℝ :=
  weakHarmLiftC L g x +
    greenC_L2 hL (weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm) x

/-- Weak `H1Box3 L` realization `u_H = weakHarmLiftH1 g + greenH10_L2 f^*` of the nonlinear
solution. -/
noncomputable def weakConvSchrodSolH1
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N) : H1Box3 L :=
  weakHarmLiftH1 hL g hg +
    (greenH10_L2 hL (weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm)).1

/-- Exact Dirichlet boundary trace condition: `u_H - embH1 g ∈ H10Box3 L hL`. -/
theorem weakConvSchrodSolH1_sub_mem
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N) :
    weakConvSchrodSolH1 hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm -
      embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL := by
  unfold weakConvSchrodSolH1
  have heq : weakHarmLiftH1 hL g hg +
      (greenH10_L2 hL (weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm)).1 -
      embH1 L hL g (hg.of_le (by norm_num)) =
      (weakHarmLiftH1 hL g hg - embH1 L hL g (hg.of_le (by norm_num))) +
      (greenH10_L2 hL (weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm)).1 := by abel
  rw [heq]
  exact (H10Box3 L hL).add_mem (weakHarmLiftH1_sub_mem hL hg) (greenH10_L2 hL _).2

/-- **Exact Weak Nonlinear Convection-Reaction Schrödinger PDE on ALL of `H10Box3 L hL`:**
`⟪∇u_H, ∇φ⟫ + ⟪(∑_{k=1}^N u_C^k A_k) · ∇u_H + ∑_{k=1}^N q_{k+1} u_C^{k+1}, φ⟫ = 0`! -/
theorem weakConvSchrodSolH1_weak_pde
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
    (φ : H10Box3 L hL) :
    ⟪h1GradLp L (weakConvSchrodSolH1 hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm),
      h1GradLp L φ.1⟫_ℝ -
    ⟪weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm, h1ValLp L φ.1⟫_ℝ = 0 := by
  unfold weakConvSchrodSolH1
  rw [map_add, inner_add_left, weakHarmLiftH1_harmonic hL hg φ, zero_add,
    greenH10_L2_weak_poisson hL _ φ, sub_self]

/-- **Realizable Weak DtN Pairing for 3D Nonlinear Convection-Reaction Schrödinger:**
`weakConvSchrodDtN(A, q; g, h) := ⟪∇u_H, ∇h⟫ - ⟪f^*, h⟫`
`= ⟪∇u_H, ∇h⟫ + ⟪(∑ u_C^k A_k) · ∇u_H + ∑ q_{k+1} u_C^{k+1}, h⟫`. -/
noncomputable def weakConvSchrodDtN
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
    (h : H1Box3 L) : ℝ :=
  ⟪h1GradLp L (weakConvSchrodSolH1 hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm), h1GradLp L h⟫_ℝ -
    ⟪weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm, h1ValLp L h⟫_ℝ

/-- Exact trace invariance of `weakConvSchrodDtN` in the test function `h`:
if `h₁ - h₂ ∈ H10Box3 L hL`, then `weakConvSchrodDtN ... h₁ = weakConvSchrodDtN ... h₂`. -/
theorem weakConvSchrodDtN_congr_test
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
    {h₁ h₂ : H1Box3 L} (hd : h₁ - h₂ ∈ H10Box3 L hL) :
    weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm h₁ =
      weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm h₂ := by
  have hpde := weakConvSchrodSolH1_weak_pde hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm ⟨h₁ - h₂, hd⟩
  unfold weakConvSchrodDtN
  dsimp only at hpde ⊢
  rw [map_sub, map_sub, inner_sub_right, inner_sub_right] at hpde
  linarith

/-- Exact harmonic-test formula for `weakConvSchrodDtN`:
for any harmonic `C²` test `h`,
`weakConvSchrodDtN(A, q; g, embH1 h) = ⟪∇(weakHarmLiftH1 g), ∇(embH1 h)⟫ -
  ⟪f^*, h1ValLp (embH1 h)⟫`. -/
theorem weakConvSchrodDtN_harmonic_test_eq
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
    {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) (hharm : ∀ x ∈ closedBox3 L, laplacianR h x = 0) :
    weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
        (embH1 L hL h (hh.of_le (by norm_num))) =
      ⟪h1GradLp L (weakHarmLiftH1 hL g hg),
        h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ -
      ⟪weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm,
        h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ := by
  unfold weakConvSchrodDtN weakConvSchrodSolH1
  rw [map_add, inner_add_left]
  have horth : ⟪h1GradLp L (greenH10_L2 hL
      (weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm)).1,
      h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ = 0 := by
    rw [real_inner_comm, ← weakHarmLiftH1_eq_of_harmonic hL hh hharm]
    exact weakHarmLiftH1_harmonic hL hh _
  rw [horth, add_zero]

/-- **One-Line Nonlinear Alessandrini Identity:**
For every harmonic `C²` test `h`,
`weakConvSchrodDtN(A, q; g, embH1 h) - weakConvSchrodDtN(B, p; g, embH1 h) = ⟪f_B^* - f_A^*, h⟫`. -/
theorem weakConvSchrodDtN_alessandrini
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A B : ℕ → R3 → R3}
    (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    (hB_c : ∀ k ∈ Finset.Icc 1 N, Continuous (B k))
    (hB_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B k x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    (hp_c : ∀ k ∈ Finset.Icc 1 N, Continuous (p (k + 1)))
    (hp_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
    {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) (hharm : ∀ x ∈ closedBox3 L, laplacianR h x = 0) :
    weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
        (embH1 L hL h (hh.of_le (by norm_num))) -
      weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
        (embH1 L hL h (hh.of_le (by norm_num))) =
      ⟪weakConvSchrodSolF hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm -
          weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm,
        h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ := by
  rw [weakConvSchrodDtN_harmonic_test_eq hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm hh hharm,
    weakConvSchrodDtN_harmonic_test_eq hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm hh hharm,
    inner_sub_left]
  ring

/-- Explicit leading-order remainder constant for `convSchrod_leading_diff_approx_L2`. -/
noncomputable def convRemConst (L M_A M_q : ℝ) (N k : ℕ) : ℝ :=
  4 * (2 : ℝ) ^ (k + 2) * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L *
    convQuadConst L M_A M_q N

lemma convRemConst_nonneg {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N k : ℕ) :
    0 ≤ convRemConst L M_A M_q N k := by
  unfold convRemConst
  have hK := convK0_pos L
  have hQ := convQuadConst_nonneg (L := L) hMA hMq N
  positivity

/-- Helper: difference of `convOp` between two media `(B, p)` and `(A, q)` at the same input `f`
when `(A_j, q_{j+1}) = (B_j, p_{j+1})` on `closedBox3 L` for all `1 ≤ j < k`. -/
private lemma norm_convOp_media_diff_le
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) {k : ℕ}
    (_hk : k ∈ Finset.Icc 1 N)
    {A B : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B j x)
    (heqq : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (h2r : 2 * harmLiftC1Norm hL g hg ≤ 1)
    {f : Lp ℝ 2 (μBox3 L)} (hf : ‖f‖ ≤ harmLiftC1Norm hL g hg / (2 * convGreenConst L)) :
    ‖convOp hL N hB_c hp_c hg f - convOp hL N hA_c hq_c hg f‖ ≤
      2 * (N : ℝ) * (M_A + M_q + 1) * convVolConst L * (2 * harmLiftC1Norm hL g hg) ^ (k + 1) := by
  set r := harmLiftC1Norm hL g hg
  have hr_nn : 0 ≤ r := harmLiftC1Norm_nonneg hL g hg
  have ⟨hu_b, hgrad_b⟩ := convOp_u_grad_bounds hL hg hf
  set uC : R3 → ℝ := fun x => weakHarmLiftC L g x + greenC_L2 hL f x
  have huC : Continuous uC := (continuous_weakHarmLiftC hL hg).add (continuous_greenC_L2 hL f)
  set G : Lp R3 2 (μBox3 L) := h1GradLp L (weakHarmLiftH1 hL g hg + (greenH10_L2 hL f).1)
  have hdiff_eq : convOp hL N hB_c hp_c hg f - convOp hL N hA_c hq_c hg f =
      dotLp L (fun x => convNonlinVec N A uC x - convNonlinVec N B uC x)
        ((continuous_convNonlinVec hA_c huC).sub (continuous_convNonlinVec hB_c huC)) G +
      (memLp_two_μBox3_of_continuous L
        ((continuous_convNonlinReact hq_c huC).sub (continuous_convNonlinReact hp_c huC))).toLp
        (fun x => convNonlinReact N q uC x - convNonlinReact N p uC x) := by
    rw [dotLp_sub_left (continuous_convNonlinVec hA_c huC) (continuous_convNonlinVec hB_c huC) G,
      toLp_sub_continuous (continuous_convNonlinReact hq_c huC)
        (continuous_convNonlinReact hp_c huC)]
    unfold convOp; dsimp only; abel
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by rw [Nat.card_Icc]; simp
  have hv_b : ∀ x ∈ closedBox3 L,
      ‖convNonlinVec N A uC x - convNonlinVec N B uC x‖ ≤
        (N : ℝ) * (2 * M_A) * (2 * r) ^ k := fun x hx => by
    unfold convNonlinVec
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.Icc 1 N, ((uC x) ^ j • A j x - (uC x) ^ j • B j x)‖
        ≤ ∑ j ∈ Finset.Icc 1 N, ‖(uC x) ^ j • A j x - (uC x) ^ j • B j x‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 N, (2 * M_A) * (2 * r) ^ k := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← smul_sub]
          by_cases hlt : j < k
          · rw [heqA j (Finset.mem_Icc.mp hj).1 hlt x hx, sub_self, smul_zero, norm_zero]
            positivity
          · have hge : k ≤ j := Nat.le_of_not_lt hlt
            rw [norm_smul, Real.norm_eq_abs, abs_pow]
            have hpow := (pow_le_pow_left₀ (abs_nonneg _) (hu_b x hx) j).trans
              (pow_le_pow_of_le_one (by positivity) h2r hge)
            have hAB : ‖A j x - B j x‖ ≤ 2 * M_A :=
              (norm_sub_le _ _).trans (by linarith [hA_b j hj x hx, hB_b j hj x hx])
            calc |uC x| ^ j * ‖A j x - B j x‖
                ≤ (2 * r) ^ k * (2 * M_A) :=
                  mul_le_mul hpow hAB (norm_nonneg _) (by positivity)
              _ = _ := by ring
      _ = (N : ℝ) * (2 * M_A) * (2 * r) ^ k := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hr_b : ∀ x ∈ closedBox3 L,
      |convNonlinReact N q uC x - convNonlinReact N p uC x| ≤
        (N : ℝ) * (2 * M_q) * (2 * r) ^ (k + 1) := fun x hx => by
    unfold convNonlinReact
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.Icc 1 N, (q (j + 1) x * (uC x) ^ (j + 1) - p (j + 1) x * (uC x) ^ (j + 1))|
        ≤ ∑ j ∈ Finset.Icc 1 N,
            |q (j + 1) x * (uC x) ^ (j + 1) - p (j + 1) x * (uC x) ^ (j + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 N, (2 * M_q) * (2 * r) ^ (k + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← sub_mul]
          by_cases hlt : j < k
          · rw [heqq j (Finset.mem_Icc.mp hj).1 hlt x hx, sub_self, zero_mul, abs_zero]
            positivity
          · have hge : k + 1 ≤ j + 1 := by omega
            rw [abs_mul, abs_pow]
            have hpow := (pow_le_pow_left₀ (abs_nonneg _) (hu_b x hx) (j + 1)).trans
              (pow_le_pow_of_le_one (by positivity) h2r hge)
            have hqp : |q (j + 1) x - p (j + 1) x| ≤ 2 * M_q :=
              (abs_sub _ _).trans (by linarith [hq_b j hj x hx, hp_b j hj x hx])
            exact mul_le_mul hqp hpow (pow_nonneg (abs_nonneg _) _) (by positivity)
      _ = (N : ℝ) * (2 * M_q) * (2 * r) ^ (k + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  rw [hdiff_eq]
  have h1 : ‖dotLp L (fun x => convNonlinVec N A uC x - convNonlinVec N B uC x)
      ((continuous_convNonlinVec hA_c huC).sub (continuous_convNonlinVec hB_c huC)) G‖ ≤
      2 * (N : ℝ) * M_A * (2 * r) ^ (k + 1) := by
    calc _ ≤ ((N : ℝ) * (2 * M_A) * (2 * r) ^ k) * ‖G‖ := norm_dotLp_le (by positivity) _ hv_b G
      _ ≤ ((N : ℝ) * (2 * M_A) * (2 * r) ^ k) * (2 * r) :=
          mul_le_mul_of_nonneg_left hgrad_b (by positivity)
      _ = 2 * (N : ℝ) * M_A * (2 * r) ^ (k + 1) := by rw [pow_succ]; ring
  have h2 : ‖(memLp_two_μBox3_of_continuous L
      ((continuous_convNonlinReact hq_c huC).sub (continuous_convNonlinReact hp_c huC))).toLp
      (fun x => convNonlinReact N q uC x - convNonlinReact N p uC x)‖ ≤
      2 * (N : ℝ) * M_q * convVolConst L * (2 * r) ^ (k + 1) := by
    calc _ ≤ ((N : ℝ) * (2 * M_q) * (2 * r) ^ (k + 1)) * Real.sqrt (L ^ 3) :=
          norm_toLp_continuous_le hL (by positivity)
            ((continuous_convNonlinReact hq_c huC).sub (continuous_convNonlinReact hp_c huC)) hr_b
      _ ≤ ((N : ℝ) * (2 * M_q) * (2 * r) ^ (k + 1)) * convVolConst L :=
          mul_le_mul_of_nonneg_left (sqrt_cube_le_convVolConst L) (by positivity)
      _ = _ := by ring
  have hV1 := one_le_convVolConst L
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hpow_nn : 0 ≤ (2 * r) ^ (k + 1) := by positivity
  calc _ ≤ 2 * (N : ℝ) * M_A * (2 * r) ^ (k + 1) +
        2 * (N : ℝ) * M_q * convVolConst L * (2 * r) ^ (k + 1) :=
      (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ 2 * (N : ℝ) * M_A * convVolConst L * (2 * r) ^ (k + 1) +
        2 * (N : ℝ) * M_q * convVolConst L * (2 * r) ^ (k + 1) := by
      have : 0 ≤ 2 * (N : ℝ) * M_A * (2 * r) ^ (k + 1) := by positivity
      nlinarith
    _ ≤ 2 * (N : ℝ) * (M_A + M_q + 1) * convVolConst L * (2 * r) ^ (k + 1) := by
      have : 0 ≤ 2 * (N : ℝ) * convVolConst L * (2 * r) ^ (k + 1) := by
        have := convVolConst_pos L; positivity
      nlinarith

/-- Helper: algebraic `L²` decomposition of `(convOp B p fB - convOp A q fB) - lead` into
four perturbation terms. -/
private lemma convSchrod_media_pert_decomp
    {L : ℝ} (hL : 0 < L) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (fB : Lp ℝ 2 (μBox3 L)) :
    let u0 := weakHarmLiftC L g
    let hu0 := continuous_weakHarmLiftC hL hg
    let G0 := h1GradLp L (weakHarmLiftH1 hL g hg)
    let uB : R3 → ℝ := fun x => u0 x + greenC_L2 hL fB x
    let huB : Continuous uB := hu0.add (continuous_greenC_L2 hL fB)
    let GB : Lp R3 2 (μBox3 L) := h1GradLp L (weakHarmLiftH1 hL g hg + (greenH10_L2 hL fB).1)
    let vBk : R3 → R3 := fun x => (uB x) ^ k • (A k x - B k x)
    let leadV : R3 → R3 := fun x => (u0 x) ^ k • (A k x - B k x)
    let leadR : R3 → ℝ := fun x => (q (k + 1) x - p (k + 1) x) * (u0 x) ^ (k + 1)
    let dV_hi : R3 → R3 := fun x => (convNonlinVec N A uB x - convNonlinVec N B uB x) - vBk x
    let dV_k : R3 → R3 := fun x => ((uB x) ^ k - (u0 x) ^ k) • (A k x - B k x)
    let dR_all : R3 → ℝ :=
      fun x => (convNonlinReact N q uB x - convNonlinReact N p uB x) - leadR x
    (convOp hL N hB_c hp_c hg fB - convOp hL N hA_c hq_c hg fB) -
        (dotLp L leadV ((hu0.pow k).smul ((hA_c k hk).sub (hB_c k hk))) G0 +
          (memLp_two_μBox3_of_continuous L
            (((hq_c k hk).sub (hp_c k hk)).mul (hu0.pow (k + 1)))).toLp leadR) =
      dotLp L dV_hi
        (((continuous_convNonlinVec hA_c huB).sub (continuous_convNonlinVec hB_c huB)).sub
          ((huB.pow k).smul ((hA_c k hk).sub (hB_c k hk)))) GB +
      dotLp L dV_k (((huB.pow k).sub (hu0.pow k)).smul ((hA_c k hk).sub (hB_c k hk))) GB +
      dotLp L leadV ((hu0.pow k).smul ((hA_c k hk).sub (hB_c k hk))) (GB - G0) +
      (memLp_two_μBox3_of_continuous L
        (((continuous_convNonlinReact hq_c huB).sub (continuous_convNonlinReact hp_c huB)).sub
          (((hq_c k hk).sub (hp_c k hk)).mul (hu0.pow (k + 1))))).toLp dR_all := by
  intro u0 hu0 G0 uB huB GB vBk leadV leadR dV_hi dV_k dR_all
  have hvBk_c : Continuous vBk := (huB.pow k).smul ((hA_c k hk).sub (hB_c k hk))
  have hleadV_c : Continuous leadV := (hu0.pow k).smul ((hA_c k hk).sub (hB_c k hk))
  have hleadR_c : Continuous leadR := ((hq_c k hk).sub (hp_c k hk)).mul (hu0.pow (k + 1))
  have hdV_hi_c : Continuous dV_hi :=
    ((continuous_convNonlinVec hA_c huB).sub (continuous_convNonlinVec hB_c huB)).sub hvBk_c
  have hdV_k_c : Continuous dV_k :=
    ((huB.pow k).sub (hu0.pow k)).smul ((hA_c k hk).sub (hB_c k hk))
  have hdR_all_c : Continuous dR_all :=
    ((continuous_convNonlinReact hq_c huB).sub (continuous_convNonlinReact hp_c huB)).sub hleadR_c
  have hV_hi : dotLp L dV_hi hdV_hi_c GB =
      (dotLp L (convNonlinVec N A uB) (continuous_convNonlinVec hA_c huB) GB -
        dotLp L (convNonlinVec N B uB) (continuous_convNonlinVec hB_c huB) GB) -
      dotLp L vBk hvBk_c GB := by
    have h1 := dotLp_sub_left
      (V₁ := fun x => convNonlinVec N A uB x - convNonlinVec N B uB x)
      (V₂ := vBk)
      ((continuous_convNonlinVec hA_c huB).sub (continuous_convNonlinVec hB_c huB)) hvBk_c GB
    have h2 := dotLp_sub_left (V₁ := convNonlinVec N A uB) (V₂ := convNonlinVec N B uB)
      (continuous_convNonlinVec hA_c huB) (continuous_convNonlinVec hB_c huB) GB
    exact h1.trans (by rw [h2])
  have hV_k : dotLp L dV_k hdV_k_c GB =
      dotLp L vBk hvBk_c GB - dotLp L leadV hleadV_c GB := by
    have h1 := dotLp_sub_left (V₁ := vBk) (V₂ := leadV) hvBk_c hleadV_c GB
    have h2 : dotLp L dV_k hdV_k_c GB =
        dotLp L (fun x => vBk x - leadV x) (hvBk_c.sub hleadV_c) GB :=
      dotLp_congr_on_closedBox3 hdV_k_c (hvBk_c.sub hleadV_c)
        (fun x _ => by dsimp only [dV_k, vBk, leadV]; rw [sub_smul]; rfl) GB
    exact h2.trans h1
  have hV_G : dotLp L leadV hleadV_c (GB - G0) =
      dotLp L leadV hleadV_c GB - dotLp L leadV hleadV_c G0 :=
    dotLp_sub_right hleadV_c GB G0
  have hR_all : (memLp_two_μBox3_of_continuous L hdR_all_c).toLp dR_all =
      ((memLp_two_μBox3_of_continuous L (continuous_convNonlinReact hq_c huB)).toLp
          (convNonlinReact N q uB) -
        (memLp_two_μBox3_of_continuous L (continuous_convNonlinReact hp_c huB)).toLp
          (convNonlinReact N p uB)) -
      (memLp_two_μBox3_of_continuous L hleadR_c).toLp leadR := by
    have h1 := toLp_sub_continuous (L := L)
      (f₁ := fun x => convNonlinReact N q uB x - convNonlinReact N p uB x) (f₂ := leadR)
      ((continuous_convNonlinReact hq_c huB).sub (continuous_convNonlinReact hp_c huB)) hleadR_c
    have h2 := toLp_sub_continuous (L := L)
      (f₁ := convNonlinReact N q uB) (f₂ := convNonlinReact N p uB)
      (continuous_convNonlinReact hq_c huB) (continuous_convNonlinReact hp_c huB)
    exact h1.trans (by rw [h2])
  rw [hV_hi, hV_k, hV_G, hR_all]
  unfold convOp
  dsimp only
  abel

/-- Helper: perturbation bound `‖(convOp B p fB - convOp A q fB) - lead‖ ≤ 3 M₀ (2 r)^{k+2}`. -/
private lemma convSchrod_media_pert_approx_L2
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 N)
    {A B : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B j x)
    (heqq : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (h2r : 2 * harmLiftC1Norm hL g hg ≤ 1)
    {fB : Lp ℝ 2 (μBox3 L)} (hfB_bd : ‖fB‖ ≤ harmLiftC1Norm hL g hg / (2 * convGreenConst L))
    (hfB_quad : ‖fB‖ ≤ convQuadConst L M_A M_q N * harmLiftC1Norm hL g hg ^ 2) :
    let u0 := weakHarmLiftC L g
    let hu0 := continuous_weakHarmLiftC hL hg
    let G0 := h1GradLp L (weakHarmLiftH1 hL g hg)
    let leadV : R3 → R3 := fun x => (u0 x) ^ k • (A k x - B k x)
    let leadR : R3 → ℝ := fun x => (q (k + 1) x - p (k + 1) x) * (u0 x) ^ (k + 1)
    let M0 := ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L * convQuadConst L M_A M_q N
    ‖(convOp hL N hB_c hp_c hg fB - convOp hL N hA_c hq_c hg fB) -
        (dotLp L leadV ((hu0.pow k).smul ((hA_c k hk).sub (hB_c k hk))) G0 +
          (memLp_two_μBox3_of_continuous L
            (((hq_c k hk).sub (hp_c k hk)).mul (hu0.pow (k + 1)))).toLp leadR)‖ ≤
      3 * M0 * (2 * harmLiftC1Norm hL g hg) ^ (k + 2) := by
  intro u0 hu0 G0 leadV leadR M0
  set r := harmLiftC1Norm hL g hg
  have hr_nn : 0 ≤ r := harmLiftC1Norm_nonneg hL g hg
  set Cq := convQuadConst L M_A M_q N
  have hCq_nn : 0 ≤ Cq := convQuadConst_nonneg hMA hMq N
  have hK_pos : 0 < convK0 L := convK0_pos L
  have hG_pos : 0 < convGreenConst L := convGreenConst_pos L
  set uB : R3 → ℝ := fun x => u0 x + greenC_L2 hL fB x
  have huB : Continuous uB := hu0.add (continuous_greenC_L2 hL fB)
  set GB : Lp R3 2 (μBox3 L) := h1GradLp L (weakHarmLiftH1 hL g hg + (greenH10_L2 hL fB).1)
  have ⟨huB_b, hGB_b⟩ := convOp_u_grad_bounds hL hg hfB_bd
  set Cp := convGreenConst L * Cq
  have hCp_eq : convVolConst L * Cp = convK0 L * Cq := by dsimp only [Cp]; unfold convK0; ring
  have hduB : ∀ x : R3, |uB x - u0 x| ≤ Cp * r ^ 2 := fun x => by
    have hpt : uB x - u0 x = greenC_L2 hL fB x := by dsimp only [uB]; ring
    rw [hpt]
    calc |greenC_L2 hL fB x| ≤ dirGreenLinfConst L * ‖fB‖ := abs_greenC_L2_le hL fB x
      _ ≤ convGreenConst L * (Cq * r ^ 2) :=
          mul_le_mul (dirGreenLinfConst_le_convGreenConst L) hfB_quad (norm_nonneg _) hG_pos.le
      _ = Cp * r ^ 2 := by dsimp only [Cp]; ring
  have hdGB : ‖GB - G0‖ ≤ Cp * r ^ 2 := by
    have hpt : GB - G0 = h1GradLp L (greenH10_L2 hL fB).1 := by
      dsimp only [GB, G0]; rw [map_add]; abel
    rw [hpt]
    calc ‖h1GradLp L (greenH10_L2 hL fB).1‖ ≤ (L / Real.pi) * ‖fB‖ :=
          norm_h1GradLp_greenH10_L2_le hL fB
      _ ≤ convGreenConst L * (Cq * r ^ 2) :=
          mul_le_mul (div_pi_le_convGreenConst L) hfB_quad (norm_nonneg _) hG_pos.le
      _ = Cp * r ^ 2 := by dsimp only [Cp]; ring
  set vBk : R3 → R3 := fun x => (uB x) ^ k • (A k x - B k x)
  have hvBk_c : Continuous vBk := (huB.pow k).smul ((hA_c k hk).sub (hB_c k hk))
  have hleadV_c : Continuous leadV := (hu0.pow k).smul ((hA_c k hk).sub (hB_c k hk))
  have hleadR_c : Continuous leadR := ((hq_c k hk).sub (hp_c k hk)).mul (hu0.pow (k + 1))
  set dV_hi : R3 → R3 := fun x => (convNonlinVec N A uB x - convNonlinVec N B uB x) - vBk x
  set dV_k : R3 → R3 := fun x => ((uB x) ^ k - (u0 x) ^ k) • (A k x - B k x)
  set dR_all : R3 → ℝ := fun x => (convNonlinReact N q uB x - convNonlinReact N p uB x) - leadR x
  have hdV_hi_c : Continuous dV_hi :=
    ((continuous_convNonlinVec hA_c huB).sub (continuous_convNonlinVec hB_c huB)).sub hvBk_c
  have hdV_k_c : Continuous dV_k :=
    ((huB.pow k).sub (hu0.pow k)).smul ((hA_c k hk).sub (hB_c k hk))
  have hdR_all_c : Continuous dR_all :=
    ((continuous_convNonlinReact hq_c huB).sub (continuous_convNonlinReact hp_c huB)).sub hleadR_c
  have hP23_eq : (convOp hL N hB_c hp_c hg fB - convOp hL N hA_c hq_c hg fB) -
      (dotLp L leadV hleadV_c G0 +
        (memLp_two_μBox3_of_continuous L hleadR_c).toLp leadR) =
      dotLp L dV_hi hdV_hi_c GB + dotLp L dV_k hdV_k_c GB +
      dotLp L leadV hleadV_c (GB - G0) +
      (memLp_two_μBox3_of_continuous L hdR_all_c).toLp dR_all :=
    convSchrod_media_pert_decomp hL N hk hA_c hB_c hq_c hp_c hg fB
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by rw [Nat.card_Icc]; simp
  have hdV_hi_b : ∀ x ∈ closedBox3 L, ‖dV_hi x‖ ≤ (N : ℝ) * (2 * M_A) * (2 * r) ^ (k + 1) := by
    intro x hx
    have hrew : dV_hi x = ∑ j ∈ (Finset.Icc 1 N).erase k, (uB x) ^ j • (A j x - B j x) := by
      dsimp only [dV_hi, vBk]; unfold convNonlinVec
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ j, (uB x) ^ j • A j x - (uB x) ^ j • B j x = (uB x) ^ j • (A j x - B j x) :=
        fun j => (smul_sub _ _ _).symm
      simp_rw [h1]
      rw [← Finset.add_sum_erase _ _ hk]; abel
    rw [hrew]
    calc ‖∑ j ∈ (Finset.Icc 1 N).erase k, (uB x) ^ j • (A j x - B j x)‖
        ≤ ∑ j ∈ (Finset.Icc 1 N).erase k, ‖(uB x) ^ j • (A j x - B j x)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ (Finset.Icc 1 N).erase k, (2 * M_A) * (2 * r) ^ (k + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hne : j ≠ k := (Finset.mem_erase.mp hj).1
          have hj_in : j ∈ Finset.Icc 1 N := (Finset.mem_erase.mp hj).2
          by_cases hlt : j < k
          · rw [heqA j (Finset.mem_Icc.mp hj_in).1 hlt x hx, sub_self, smul_zero, norm_zero]
            positivity
          · have hge : k + 1 ≤ j := by omega
            rw [norm_smul, Real.norm_eq_abs, abs_pow]
            have hpow := (pow_le_pow_left₀ (abs_nonneg _) (huB_b x hx) j).trans
              (pow_le_pow_of_le_one (by positivity) h2r hge)
            have hAB : ‖A j x - B j x‖ ≤ 2 * M_A :=
              (norm_sub_le _ _).trans (by linarith [hA_b j hj_in x hx, hB_b j hj_in x hx])
            calc |uB x| ^ j * ‖A j x - B j x‖
                ≤ (2 * r) ^ (k + 1) * (2 * M_A) :=
                  mul_le_mul hpow hAB (norm_nonneg _) (by positivity)
              _ = _ := by ring
      _ ≤ (N : ℝ) * (2 * M_A) * (2 * r) ^ (k + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hle_c : (((Finset.Icc 1 N).erase k).card : ℝ) ≤ (N : ℝ) := by
            rw [← hcard]; exact_mod_cast Finset.card_erase_le
          have hnn : 0 ≤ (2 * M_A) * (2 * r) ^ (k + 1) := by positivity
          nlinarith
  have hQ1 : ‖dotLp L dV_hi hdV_hi_c GB‖ ≤ 2 * (N : ℝ) * M_A * (2 * r) ^ (k + 2) := by
    calc _ ≤ ((N : ℝ) * (2 * M_A) * (2 * r) ^ (k + 1)) * ‖GB‖ :=
          norm_dotLp_le (by positivity) hdV_hi_c hdV_hi_b GB
      _ ≤ ((N : ℝ) * (2 * M_A) * (2 * r) ^ (k + 1)) * (2 * r) :=
          mul_le_mul_of_nonneg_left hGB_b (by positivity)
      _ = 2 * (N : ℝ) * M_A * (2 * r) ^ (k + 2) := by rw [pow_succ]; ring
  have hdV_k_b : ∀ x ∈ closedBox3 L,
      ‖dV_k x‖ ≤ (k : ℝ) * (2 * r) ^ (k - 1) * (Cp * r ^ 2) * (2 * M_A) := fun x hx => by
    dsimp only [dV_k]
    rw [norm_smul, Real.norm_eq_abs]
    have hu0_b : |u0 x| ≤ 2 * r :=
      (abs_weakHarmLiftC_le_harmLiftC1Norm hL hg hx).trans (by linarith)
    have hp := (abs_pow_sub_pow_le (by positivity) (huB_b x hx) hu0_b k).trans
      (mul_le_mul_of_nonneg_left (hduB x) (by positivity))
    have hAB : ‖A k x - B k x‖ ≤ 2 * M_A :=
      (norm_sub_le _ _).trans (by linarith [hA_b k hk x hx, hB_b k hk x hx])
    exact mul_le_mul hp hAB (norm_nonneg _) (by positivity)
  have hQ2 : ‖dotLp L dV_k hdV_k_c GB‖ ≤ (k : ℝ) * M_A * Cp * (2 * r) ^ (k + 2) := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow_k : (2 * r) ^ (k - 1) * (2 * r) = (2 * r) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have h1 := norm_dotLp_le (M := (k : ℝ) * (2 * r) ^ (k - 1) * (Cp * r ^ 2) * (2 * M_A))
      (by positivity) hdV_k_c hdV_k_b GB
    have h2 : ((k : ℝ) * (2 * r) ^ (k - 1) * (Cp * r ^ 2) * (2 * M_A)) * ‖GB‖ ≤
        ((k : ℝ) * (2 * r) ^ (k - 1) * (Cp * r ^ 2) * (2 * M_A)) * (2 * r) :=
      mul_le_mul_of_nonneg_left hGB_b (by positivity)
    have h3 : ((k : ℝ) * (2 * r) ^ (k - 1) * (Cp * r ^ 2) * (2 * M_A)) * (2 * r) =
        (1 / 2) * (k : ℝ) * M_A * Cp * (2 * r) ^ (k + 2) := by
      calc _ = (1 / 2) * (k : ℝ) * M_A * Cp * ((2 * r) ^ (k - 1) * (2 * r)) * (2 * r) ^ 2 := by ring
        _ = (1 / 2) * (k : ℝ) * M_A * Cp * (2 * r) ^ (k + 2) := by
          rw [hpow_k, mul_assoc, ← pow_add]
    have hnn : 0 ≤ (k : ℝ) * M_A * Cp * (2 * r) ^ (k + 2) := by positivity
    linarith
  have hleadV_b : ∀ x ∈ closedBox3 L, ‖leadV x‖ ≤ (2 * r) ^ k * (2 * M_A) := fun x hx => by
    dsimp only [leadV]
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have hu0_b : |u0 x| ≤ 2 * r :=
      (abs_weakHarmLiftC_le_harmLiftC1Norm hL hg hx).trans (by linarith)
    have hAB : ‖A k x - B k x‖ ≤ 2 * M_A :=
      (norm_sub_le _ _).trans (by linarith [hA_b k hk x hx, hB_b k hk x hx])
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu0_b k) hAB (norm_nonneg _) (by positivity)
  have hQ3 : ‖dotLp L leadV hleadV_c (GB - G0)‖ ≤ M_A * Cp * (2 * r) ^ (k + 2) := by
    have h1 := norm_dotLp_le (M := (2 * r) ^ k * (2 * M_A)) (by positivity)
      hleadV_c hleadV_b (GB - G0)
    have h2 : ((2 * r) ^ k * (2 * M_A)) * ‖GB - G0‖ ≤ ((2 * r) ^ k * (2 * M_A)) * (Cp * r ^ 2) :=
      mul_le_mul_of_nonneg_left hdGB (by positivity)
    have h3 : ((2 * r) ^ k * (2 * M_A)) * (Cp * r ^ 2) =
        (1 / 2) * M_A * Cp * (2 * r) ^ (k + 2) := by
      calc _ = (1 / 2) * M_A * Cp * ((2 * r) ^ k * (2 * r) ^ 2) := by ring
        _ = (1 / 2) * M_A * Cp * (2 * r) ^ (k + 2) := by rw [← pow_add]
    have hnn : 0 ≤ M_A * Cp * (2 * r) ^ (k + 2) := by positivity
    linarith
  have hdR_all_b : ∀ x ∈ closedBox3 L,
      |dR_all x| ≤ (2 * (N : ℝ) * M_q + ((k : ℝ) + 1) * M_q * Cp) * (2 * r) ^ (k + 2) := by
    intro x hx
    have hrew : dR_all x =
        (∑ j ∈ (Finset.Icc 1 N).erase k, (q (j + 1) x - p (j + 1) x) * (uB x) ^ (j + 1)) +
        (q (k + 1) x - p (k + 1) x) * ((uB x) ^ (k + 1) - (u0 x) ^ (k + 1)) := by
      dsimp only [dR_all, leadR]; unfold convNonlinReact
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ j, q (j + 1) x * (uB x) ^ (j + 1) - p (j + 1) x * (uB x) ^ (j + 1) =
          (q (j + 1) x - p (j + 1) x) * (uB x) ^ (j + 1) := fun j => (sub_mul _ _ _).symm
      simp_rw [h1]
      rw [← Finset.add_sum_erase _ _ hk]; ring
    rw [hrew]
    have hhi : |∑ j ∈ (Finset.Icc 1 N).erase k, (q (j + 1) x - p (j + 1) x) * (uB x) ^ (j + 1)| ≤
        2 * (N : ℝ) * M_q * (2 * r) ^ (k + 2) := by
      calc _ ≤ ∑ j ∈ (Finset.Icc 1 N).erase k, |(q (j + 1) x - p (j + 1) x) * (uB x) ^ (j + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ (Finset.Icc 1 N).erase k, (2 * M_q) * (2 * r) ^ (k + 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hne : j ≠ k := (Finset.mem_erase.mp hj).1
            have hj_in : j ∈ Finset.Icc 1 N := (Finset.mem_erase.mp hj).2
            by_cases hlt : j < k
            · rw [heqq j (Finset.mem_Icc.mp hj_in).1 hlt x hx, sub_self, zero_mul, abs_zero]
              positivity
            · have hge : k + 2 ≤ j + 1 := by omega
              rw [abs_mul, abs_pow]
              have hpow := (pow_le_pow_left₀ (abs_nonneg _) (huB_b x hx) (j + 1)).trans
                (pow_le_pow_of_le_one (by positivity) h2r hge)
              have hqp : |q (j + 1) x - p (j + 1) x| ≤ 2 * M_q :=
                (abs_sub _ _).trans (by linarith [hq_b j hj_in x hx, hp_b j hj_in x hx])
              exact mul_le_mul hqp hpow (pow_nonneg (abs_nonneg _) _) (by positivity)
        _ ≤ 2 * (N : ℝ) * M_q * (2 * r) ^ (k + 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hle_c : (((Finset.Icc 1 N).erase k).card : ℝ) ≤ (N : ℝ) := by
              rw [← hcard]; exact_mod_cast Finset.card_erase_le
            have hnn : 0 ≤ (2 * M_q) * (2 * r) ^ (k + 2) := by positivity
            nlinarith
    have hpert : |(q (k + 1) x - p (k + 1) x) * ((uB x) ^ (k + 1) - (u0 x) ^ (k + 1))| ≤
        ((k : ℝ) + 1) * M_q * Cp * (2 * r) ^ (k + 2) := by
      rw [abs_mul]
      have hu0_b : |u0 x| ≤ 2 * r :=
        (abs_weakHarmLiftC_le_harmLiftC1Norm hL hg hx).trans (by linarith)
      have hqp : |q (k + 1) x - p (k + 1) x| ≤ 2 * M_q :=
        (abs_sub _ _).trans (by linarith [hq_b k hk x hx, hp_b k hk x hx])
      have hp := abs_pow_sub_pow_le (by positivity) (huB_b x hx) hu0_b (k + 1)
      rw [Nat.add_sub_cancel] at hp
      have hp' := hp.trans (mul_le_mul_of_nonneg_left (hduB x) (by positivity))
      calc |q (k + 1) x - p (k + 1) x| * |(uB x) ^ (k + 1) - (u0 x) ^ (k + 1)|
          ≤ (2 * M_q) * (((k + 1 : ℕ) : ℝ) * (2 * r) ^ k * (Cp * r ^ 2)) :=
            mul_le_mul hqp hp' (abs_nonneg _) (by positivity)
        _ = (1 / 2) * ((k : ℝ) + 1) * M_q * Cp * ((2 * r) ^ k * (2 * r) ^ 2) := by
            push_cast; ring
        _ = (1 / 2) * ((k : ℝ) + 1) * M_q * Cp * (2 * r) ^ (k + 2) := by rw [← pow_add]
        _ ≤ ((k : ℝ) + 1) * M_q * Cp * (2 * r) ^ (k + 2) := by
            have : 0 ≤ ((k : ℝ) + 1) * M_q * Cp * (2 * r) ^ (k + 2) := by positivity
            linarith
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * (N : ℝ) * M_q * (2 * r) ^ (k + 2) +
            ((k : ℝ) + 1) * M_q * Cp * (2 * r) ^ (k + 2) := add_le_add hhi hpert
      _ = _ := by ring
  have hQ4 : ‖(memLp_two_μBox3_of_continuous L hdR_all_c).toLp dR_all‖ ≤
      (2 * (N : ℝ) * M_q * convVolConst L + ((k : ℝ) + 1) * M_q * convK0 L * Cq) *
        (2 * r) ^ (k + 2) := by
    calc _ ≤ ((2 * (N : ℝ) * M_q + ((k : ℝ) + 1) * M_q * Cp) * (2 * r) ^ (k + 2)) *
          Real.sqrt (L ^ 3) := norm_toLp_continuous_le hL (by positivity) hdR_all_c hdR_all_b
      _ ≤ ((2 * (N : ℝ) * M_q + ((k : ℝ) + 1) * M_q * Cp) * (2 * r) ^ (k + 2)) *
          convVolConst L := mul_le_mul_of_nonneg_left (sqrt_cube_le_convVolConst L) (by positivity)
      _ = (2 * (N : ℝ) * M_q * convVolConst L +
            ((k : ℝ) + 1) * M_q * (convVolConst L * Cp)) * (2 * r) ^ (k + 2) := by ring
      _ = _ := by rw [hCp_eq]; ring
  rw [hP23_eq]
  have hV1 := one_le_convVolConst L
  have hK1 := one_le_convK0 L
  have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hpow_nn : 0 ≤ (2 * r) ^ (k + 2) := by positivity
  have hCp_le : Cp ≤ convK0 L * Cq :=
    mul_le_mul_of_nonneg_right (convGreenConst_le_convK0 L) hCq_nn
  have hA_hi : 2 * (N : ℝ) * M_A + 2 * (N : ℝ) * M_q * convVolConst L ≤ Cq := by
    dsimp only [Cq]; unfold convQuadConst
    have h1 : 2 * (N : ℝ) * M_A ≤ 2 * (N : ℝ) * M_A * convVolConst L :=
      le_mul_of_one_le_right (by positivity) hV1
    have h2 : 2 * (N : ℝ) * (M_A + M_q) ≤ 4 * ((N : ℝ) + 1) * (M_A + M_q + 1) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (convVolConst_pos L).le
    linarith
  have hCq_le_M0 : Cq ≤ M0 := by
    dsimp only [M0]
    have ha : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
      rw [sq]; exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hc : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) :=
      one_le_mul_of_one_le_of_one_le ha (by linarith)
    have h1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L :=
      one_le_mul_of_one_le_of_one_le hc hK1
    exact le_mul_of_one_le_left hCq_nn h1
  have hpert_le_M0 : ((k : ℝ) + 1) * M_A * Cp + ((k : ℝ) + 1) * M_q * convK0 L * Cq ≤ M0 := by
    dsimp only [M0]
    have h1 : ((k : ℝ) + 1) * M_A * Cp ≤ ((k : ℝ) + 1) * M_A * (convK0 L * Cq) :=
      mul_le_mul_of_nonneg_left hCp_le (by positivity)
    have hk1 : (k : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 2 := by
      rw [sq]
      exact (by linarith : (k : ℝ) + 1 ≤ (N : ℝ) + 1).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    have h2 : ((k : ℝ) + 1) * (M_A + M_q) ≤ ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) :=
      mul_le_mul hk1 (by linarith) (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hK_pos.le hCq_nn)
    linarith
  have hsum_coeff :
      (2 * (N : ℝ) * M_A + (k : ℝ) * M_A * Cp + M_A * Cp +
        (2 * (N : ℝ) * M_q * convVolConst L + ((k : ℝ) + 1) * M_q * convK0 L * Cq)) ≤
        3 * M0 := by
    have hM0_nn : 0 ≤ M0 := by dsimp only [M0]; positivity
    linarith
  have hsum_mul := mul_le_mul_of_nonneg_right hsum_coeff hpow_nn
  refine ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
  linarith

/-- **Key Inductive Leading-Order `L²` Approximation (`O(r^{k+2})`):**
If `k ∈ Finset.Icc 1 N` and `(A_j, q_{j+1}) = (B_j, p_{j+1})` on `closedBox3 L` for `1 ≤ j < k`,
then for every `C²` trace `g` with `r := harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N`:
`‖(f_B^* - f_A^*) - (u₀^k ⟨A_k - B_k, ∇u₀⟩ + (q_{k+1} - p_{k+1}) u₀^{k+1})‖_{L²}`
`≤ convRemConst L M_A M_q N k * r^{k+2}`! -/
theorem convSchrod_leading_diff_approx_L2
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 N)
    {A B : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B j x)
    (heqq : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N) :
    let fA := weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
    let fB := weakConvSchrodSolF hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
    let u0 := weakHarmLiftC L g
    let hu0 := continuous_weakHarmLiftC hL hg
    let G0 := h1GradLp L (weakHarmLiftH1 hL g hg)
    let leadV : R3 → R3 := fun x => (u0 x) ^ k • (A k x - B k x)
    let leadR : R3 → ℝ := fun x => (q (k + 1) x - p (k + 1) x) * (u0 x) ^ (k + 1)
    ‖(fB - fA) - (dotLp L leadV ((hu0.pow k).smul ((hA_c k hk).sub (hB_c k hk))) G0 +
        (memLp_two_μBox3_of_continuous L (((hq_c k hk).sub (hp_c k hk)).mul (hu0.pow (k + 1)))).toLp
          leadR)‖ ≤
      convRemConst L M_A M_q N k * harmLiftC1Norm hL g hg ^ (k + 2) := by
  intro fA fB u0 hu0 G0 leadV leadR
  set r := harmLiftC1Norm hL g hg
  have hr_nn : 0 ≤ r := harmLiftC1Norm_nonneg hL g hg
  have h2r : 2 * r ≤ 1 := by
    have h := hsm.trans (convSchrodRadius_le_one_sixteenth (L := L) hMA hMq N)
    linarith
  have hfA_bd : ‖fA‖ ≤ r / (2 * convGreenConst L) :=
    weakConvSchrodSolF_norm_le hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
  have hfB_bd : ‖fB‖ ≤ r / (2 * convGreenConst L) :=
    weakConvSchrodSolF_norm_le hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
  have hfA_eq : fA = convOp hL N hA_c hq_c hg fA :=
    weakConvSchrodSolF_eq hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
  have hfB_eq : fB = convOp hL N hB_c hp_c hg fB :=
    weakConvSchrodSolF_eq hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
  set Cq := convQuadConst L M_A M_q N
  set M0 := ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L * Cq
  have hK_pos : 0 < convK0 L := convK0_pos L
  have hfB_quad : ‖fB‖ ≤ Cq * r ^ 2 := by
    rw [hfB_eq]
    exact norm_convOp_le hL hMA hMq N hB_c hB_b hp_c hp_b hg h2r hfB_bd
  have hmedia_bd := norm_convOp_media_diff_le hL hMA hMq N hk hA_c hA_b hB_c hB_b
    hq_c hq_b hp_c hp_b heqA heqq hg h2r hfB_bd
  have hlip_AB := norm_convOp_sub_le hL hMA hMq N hA_c hA_b hq_c hq_b hg h2r hfB_bd hfA_bd
  have hlip_half : 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L * r ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsm (by positivity :
      0 ≤ 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L)
    refine h1.trans ?_
    unfold convSchrodRadius
    have hM_ne : M_A + M_q + 1 ≠ 0 := by positivity
    have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    have heq : 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L *
        (1 / (16 * convK0 L * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1))) = 1 / 8 := by
      field_simp [hK_pos.ne', hM_ne, hN_ne]; ring
    linarith
  have hfBA_bd : ‖fB - fA‖ ≤ Cq * (2 * r) ^ (k + 1) := by
    have htri : ‖fB - fA‖ ≤ ‖convOp hL N hB_c hp_c hg fB - convOp hL N hA_c hq_c hg fB‖ +
        ‖convOp hL N hA_c hq_c hg fB - convOp hL N hA_c hq_c hg fA‖ := by
      conv_lhs => rw [hfB_eq, hfA_eq]
      have hrew : convOp hL N hB_c hp_c hg fB - convOp hL N hA_c hq_c hg fA =
          (convOp hL N hB_c hp_c hg fB - convOp hL N hA_c hq_c hg fB) +
          (convOp hL N hA_c hq_c hg fB - convOp hL N hA_c hq_c hg fA) := by abel
      rw [hrew]; exact norm_add_le _ _
    have hhalf : ‖convOp hL N hA_c hq_c hg fB - convOp hL N hA_c hq_c hg fA‖ ≤
        (1 / 2) * ‖fB - fA‖ :=
      hlip_AB.trans (mul_le_mul_of_nonneg_right hlip_half (norm_nonneg _))
    have h2m : 2 * (2 * (N : ℝ) * (M_A + M_q + 1) * convVolConst L * (2 * r) ^ (k + 1)) ≤
        Cq * (2 * r) ^ (k + 1) := by
      dsimp only [Cq]; unfold convQuadConst
      have hpos : 0 ≤ (M_A + M_q + 1) * convVolConst L * (2 * r) ^ (k + 1) := by
        have := convVolConst_pos L; positivity
      nlinarith
    linarith
  have hP1 : ‖convOp hL N hA_c hq_c hg fB - convOp hL N hA_c hq_c hg fA‖ ≤
      M0 * (2 * r) ^ (k + 2) := by
    calc _ ≤ 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L * r * ‖fB - fA‖ := hlip_AB
      _ ≤ 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convK0 L * r * (Cq * (2 * r) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hfBA_bd (by positivity)
      _ = M0 * (2 * r) ^ (k + 2) := by dsimp only [M0]; rw [pow_succ]; ring
  have hP23 := convSchrod_media_pert_approx_L2 hL hMA hMq N hk hA_c hA_b hB_c hB_b
    hq_c hq_b hp_c hp_b heqA heqq hg h2r hfB_bd hfB_quad
  have hfinal_eq : (fB - fA) - (dotLp L leadV ((hu0.pow k).smul ((hA_c k hk).sub (hB_c k hk))) G0 +
      (memLp_two_μBox3_of_continuous L
        (((hq_c k hk).sub (hp_c k hk)).mul (hu0.pow (k + 1)))).toLp leadR) =
      (convOp hL N hA_c hq_c hg fB - convOp hL N hA_c hq_c hg fA) +
      ((convOp hL N hB_c hp_c hg fB - convOp hL N hA_c hq_c hg fB) -
        (dotLp L leadV ((hu0.pow k).smul ((hA_c k hk).sub (hB_c k hk))) G0 +
          (memLp_two_μBox3_of_continuous L
            (((hq_c k hk).sub (hp_c k hk)).mul (hu0.pow (k + 1)))).toLp leadR)) := by
    conv_lhs => rw [hfB_eq, hfA_eq]
    abel
  rw [hfinal_eq]
  have h4 : 4 * M0 * (2 * r) ^ (k + 2) = convRemConst L M_A M_q N k * r ^ (k + 2) := by
    dsimp only [M0, Cq]; unfold convRemConst; rw [mul_pow]; ring
  exact (norm_add_le _ _).trans (by linarith)

end WeakConvSchrodSolver3D

/-! ### Section 3: Multilinear Polarization & Inductive Higher-Order Linearization -/

section HigherOrderConvLinearization3D

/-- **Exact Derivative-Polarized Inclusion-Exclusion Identity:**
For every `k : ℕ` and `a b : Fin (k + 1) → ℝ`,
`∑_{S ⊆ Fin (k + 1)} (-1)^{k + 1 - |S|} (∑_{j ∈ S} a_j)^k (∑_{j ∈ S} b_j)`
`= k! * ∑_{i : Fin (k + 1)} b_i * ∏_{j ≠ i} a_j`. -/
theorem fin_inclusion_exclusion_pow_mul_sum (k : ℕ) (a b : Fin (k + 1) → ℝ) :
    ∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) *
        ((∑ j ∈ S, a j) ^ k * (∑ j ∈ S, b j)) =
      (k.factorial : ℝ) * ∑ i : Fin (k + 1), b i * ∏ j ∈ Finset.univ.erase i, a j := by
  let F : ℝ → ℝ := fun t =>
    ∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) *
      (∑ j ∈ S, (a j + t * b j)) ^ (k + 1)
  let G : ℝ → ℝ := fun t =>
    ((k + 1).factorial : ℝ) * ∏ j : Fin (k + 1), (a j + t * b j)
  have hFG : F = G := funext fun t =>
    fin_inclusion_exclusion_pow (k + 1) (fun j => a j + t * b j)
  have hd_lin : ∀ j : Fin (k + 1), HasDerivAt (fun t : ℝ => a j + t * b j) (b j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b j)).const_add (a j)
  have hd_sum_aux : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ),
      (∀ i ∈ s, HasDerivAt (f i) (f' i) 0) →
      HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) 0 := by
    intro ι s f f' hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | insert x s hx ih =>
      have h1 : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t :=
        funext fun t => Finset.sum_insert hx
      rw [h1, Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hd_prod_aux : ∀ (s : Finset (Fin (k + 1))),
      HasDerivAt (fun t : ℝ => ∏ j ∈ s, (a j + t * b j))
        (∑ i ∈ s, (∏ j ∈ s.erase i, a j) * b i) 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | insert x s hx ih =>
      have h1 : (fun t : ℝ => ∏ j ∈ insert x s, (a j + t * b j)) =
          fun t => (a x + t * b x) * ∏ j ∈ s, (a j + t * b j) :=
        funext fun t => Finset.prod_insert hx
      rw [h1]
      have hmul := (hd_lin x).mul ih
      refine hmul.congr_deriv ?_
      rw [Finset.sum_insert hx, Finset.erase_insert hx]
      have hval0 : ∏ j ∈ s, (a j + (0 : ℝ) * b j) = ∏ j ∈ s, a j := by simp
      have hterm : ∑ i ∈ s, (∏ j ∈ (insert x s).erase i, a j) * b i =
          a x * ∑ i ∈ s, (∏ j ∈ s.erase i, a j) * b i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : x ≠ i := fun heq => hx (heq ▸ hi)
        rw [Finset.erase_insert_of_ne hne,
          Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
        ring
      rw [hval0, hterm]; ring
  have hdF : HasDerivAt F
      (∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) *
        (((k + 1 : ℕ) : ℝ) * (∑ j ∈ S, a j) ^ k * (∑ j ∈ S, b j))) 0 := by
    refine hd_sum_aux (Finset.univ : Finset (Finset (Fin (k + 1)))) _ _ fun S _ => ?_
    have hsum : HasDerivAt (fun t : ℝ => ∑ j ∈ S, (a j + t * b j)) (∑ j ∈ S, b j) 0 :=
      hd_sum_aux S _ _ fun j _ => hd_lin j
    have hpow := hsum.pow (k + 1)
    have hval0 : (∑ j ∈ S, (a j + (0 : ℝ) * b j)) = ∑ j ∈ S, a j := by simp
    rw [hval0, Nat.add_sub_cancel] at hpow
    exact hpow.const_mul ((-1 : ℝ) ^ (k + 1 - S.card))
  have hdG : HasDerivAt G
      (((k + 1).factorial : ℝ) *
        ∑ i : Fin (k + 1), (∏ j ∈ Finset.univ.erase i, a j) * b i) 0 :=
    (hd_prod_aux Finset.univ).const_mul ((k + 1).factorial : ℝ)
  rw [hFG] at hdF
  have heq := hdF.unique hdG
  have hL : (∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) *
      (((k + 1 : ℕ) : ℝ) * (∑ j ∈ S, a j) ^ k * (∑ j ∈ S, b j))) =
      ((k : ℝ) + 1) * ∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) *
        ((∑ j ∈ S, a j) ^ k * (∑ j ∈ S, b j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    push_cast; ring
  have hR : ((k + 1).factorial : ℝ) *
      (∑ i : Fin (k + 1), (∏ j ∈ Finset.univ.erase i, a j) * b i) =
      ((k : ℝ) + 1) * ((k.factorial : ℝ) *
        ∑ i : Fin (k + 1), b i * ∏ j ∈ Finset.univ.erase i, a j) := by
    rw [Nat.factorial_succ]
    push_cast
    have hcomm : (∑ i : Fin (k + 1), (∏ j ∈ Finset.univ.erase i, a j) * b i) =
        ∑ i : Fin (k + 1), b i * ∏ j ∈ Finset.univ.erase i, a j :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]; ring
  rw [hL, hR] at heq
  have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  exact mul_left_cancel₀ hk1_ne heq

/-- Atomic functions `f_0 = g₁`, `f_1 = g₂`, `f_i = 1` (`i ≥ 2`) for `(k + 1)`-th order
polarization (`1 ≤ k`). -/
def convPolAtom (k : ℕ) (g₁ g₂ : R3 → ℝ) (i : Fin (k + 1)) (x : R3) : ℝ :=
  if i.val = 0 then g₁ x else if i.val = 1 then g₂ x else 1

/-- Subset sum `∑_{i ∈ S} convPolAtom k g₁ g₂ i x`. -/
def convPolSum (k : ℕ) (g₁ g₂ : R3 → ℝ) (S : Finset (Fin (k + 1))) (x : R3) : ℝ :=
  ∑ i ∈ S, convPolAtom k g₁ g₂ i x

lemma contDiff_convPolAtom {k : ℕ} {g₁ g₂ : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁)
    (hg₂ : ContDiff ℝ 2 g₂) (i : Fin (k + 1)) :
    ContDiff ℝ 2 (convPolAtom k g₁ g₂ i) := by
  unfold convPolAtom
  split_ifs
  · exact hg₁
  · exact hg₂
  · exact contDiff_const

lemma contDiff_convPolSum {k : ℕ} {g₁ g₂ : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁)
    (hg₂ : ContDiff ℝ 2 g₂) (S : Finset (Fin (k + 1))) :
    ContDiff ℝ 2 (convPolSum k g₁ g₂ S) := by
  unfold convPolSum
  exact ContDiff.sum fun i _ => contDiff_convPolAtom hg₁ hg₂ i

lemma laplacianR_const_one (x : R3) : laplacianR (fun _ : R3 => (1 : ℝ)) x = 0 := by
  unfold laplacianR dirDerivR
  have h0 : ∀ j : Fin 3, (fun y : R3 => fderiv ℝ (fun _ : R3 => (1 : ℝ)) y (b3 j)) =
      fun _ => (0 : ℝ) := fun j => funext fun y => by
    rw [(hasFDerivAt_const (1 : ℝ) y).fderiv]; simp
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [h0 j, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp

lemma laplacianR_add {f₁ f₂ : R3 → ℝ} (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (x : R3) :
    laplacianR (fun y => f₁ y + f₂ y) x = laplacianR f₁ x + laplacianR f₂ x := by
  have hd1 : ∀ j : Fin 3, dirDerivR b3 j (fun y => f₁ y + f₂ y) =
      fun y => dirDerivR b3 j f₁ y + dirDerivR b3 j f₂ y := fun j => funext fun y => by
    unfold dirDerivR
    have h := ((hf₁.differentiable (by norm_num) y).hasFDerivAt.fun_add
      (hf₂.differentiable (by norm_num) y).hasFDerivAt).fderiv
    rw [h]; simp
  have hd2 : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => f₁ y + f₂ y)) x =
      dirDerivR b3 j (dirDerivR b3 j f₁) x + dirDerivR b3 j (dirDerivR b3 j f₂) x := fun j => by
    rw [hd1 j]
    have hc1 : ContDiff ℝ 1 (dirDerivR b3 j f₁) := by
      unfold dirDerivR
      exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp (hf₁.fderiv_right (by norm_num))
    have hc2 : ContDiff ℝ 1 (dirDerivR b3 j f₂) := by
      unfold dirDerivR
      exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp (hf₂.fderiv_right (by norm_num))
    have h := ((hc1.differentiable (by norm_num) x).hasFDerivAt.fun_add
      (hc2.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => dirDerivR b3 j f₁ y + dirDerivR b3 j f₂ y) x (b3 j) =
      fderiv ℝ (dirDerivR b3 j f₁) x (b3 j) + fderiv ℝ (dirDerivR b3 j f₂) x (b3 j)
    rw [h]; simp
  unfold laplacianR
  simp_rw [hd2]
  exact Finset.sum_add_distrib

lemma laplacianR_const_mul (c : ℝ) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (x : R3) :
    laplacianR (fun y => c * f y) x = c * laplacianR f x := by
  have hd1 : ∀ j : Fin 3, dirDerivR b3 j (fun y => c * f y) =
      fun y => c * dirDerivR b3 j f y := fun j => funext fun y => by
    unfold dirDerivR
    have h := ((hf.differentiable (by norm_num) y).hasFDerivAt.const_mul c).fderiv
    rw [h]; simp
  have hd2 : ∀ j : Fin 3, dirDerivR b3 j (dirDerivR b3 j (fun y => c * f y)) x =
      c * dirDerivR b3 j (dirDerivR b3 j f) x := fun j => by
    rw [hd1 j]
    have hc1 : ContDiff ℝ 1 (dirDerivR b3 j f) := by
      unfold dirDerivR
      exact (ContinuousLinearMap.apply ℝ ℝ (b3 j)).contDiff.comp (hf.fderiv_right (by norm_num))
    have h := ((hc1.differentiable (by norm_num) x).hasFDerivAt.const_mul c).fderiv
    change fderiv ℝ (fun y => c * dirDerivR b3 j f y) x (b3 j) =
      c * fderiv ℝ (dirDerivR b3 j f) x (b3 j)
    rw [h]; simp
  unfold laplacianR
  simp_rw [hd2, ← Finset.mul_sum]

lemma laplacianR_convPolSum_eq_zero {L : ℝ} {k : ℕ} {g₁ g₂ : R3 → ℝ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hh₁ : ∀ x ∈ closedBox3 L, laplacianR g₁ x = 0)
    (hh₂ : ∀ x ∈ closedBox3 L, laplacianR g₂ x = 0)
    (S : Finset (Fin (k + 1))) {x : R3} (hx : x ∈ closedBox3 L) :
    laplacianR (convPolSum k g₁ g₂ S) x = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : convPolSum k g₁ g₂ ∅ = fun _ => (0 : ℝ) := funext fun y => by simp [convPolSum]
    rw [h0]
    unfold laplacianR dirDerivR
    have hz : ∀ j : Fin 3, (fun y : R3 => fderiv ℝ (fun _ : R3 => (0 : ℝ)) y (b3 j)) =
        fun _ => (0 : ℝ) := fun j => funext fun y => by
      rw [(hasFDerivAt_const (0 : ℝ) y).fderiv]; simp
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hz j, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp
  | insert a S ha ih =>
    have hpt : convPolSum k g₁ g₂ (insert a S) =
        fun y => convPolAtom k g₁ g₂ a y + convPolSum k g₁ g₂ S y :=
      funext fun y => Finset.sum_insert ha
    rw [hpt, laplacianR_add (contDiff_convPolAtom hg₁ hg₂ a) (contDiff_convPolSum hg₁ hg₂ S) x, ih,
      add_zero]
    unfold convPolAtom
    split_ifs
    · exact hh₁ x hx
    · exact hh₂ x hx
    · exact laplacianR_const_one x

/-- Exact `R3`-gradient of `convPolAtom k g₁ g₂ i` at `x`: `gradR3 g₁ x` for `i = 0`,
`gradR3 g₂ x` for `i = 1`, and `0` for `i ≥ 2`. -/
lemma gradR3_convPolAtom {k : ℕ} {g₁ g₂ : R3 → ℝ} (i : Fin (k + 1)) (x : R3) :
    gradR3 (convPolAtom k g₁ g₂ i) x =
      if i.val = 0 then gradR3 g₁ x else if i.val = 1 then gradR3 g₂ x else 0 := by
  unfold convPolAtom
  split_ifs
  · rfl
  · rfl
  · ext j
    change fderiv ℝ (fun _ : R3 => (1 : ℝ)) x (EuclideanSpace.single j 1) = 0
    rw [(hasFDerivAt_const (1 : ℝ) x).fderiv]; simp

/-- Exact `R3`-gradient of `convPolSum k g₁ g₂ S`: `∑ i ∈ S, gradR3 (convPolAtom k g₁ g₂ i) x`. -/
lemma gradR3_convPolSum {k : ℕ} {g₁ g₂ : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (S : Finset (Fin (k + 1))) (x : R3) :
    gradR3 (convPolSum k g₁ g₂ S) x = ∑ i ∈ S, gradR3 (convPolAtom k g₁ g₂ i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : convPolSum k g₁ g₂ ∅ = fun _ => (0 : ℝ) := funext fun y => by simp [convPolSum]
    rw [h0, Finset.sum_empty]
    ext j
    change fderiv ℝ (fun _ : R3 => (0 : ℝ)) x (EuclideanSpace.single j 1) = 0
    rw [(hasFDerivAt_const (0 : ℝ) x).fderiv]; simp
  | insert a S ha ih =>
    have hpt : convPolSum k g₁ g₂ (insert a S) =
        fun y => convPolAtom k g₁ g₂ a y + convPolSum k g₁ g₂ S y :=
      funext fun y => Finset.sum_insert ha
    rw [hpt, Finset.sum_insert ha, ← ih]
    ext j
    change fderiv ℝ (fun y => convPolAtom k g₁ g₂ a y + convPolSum k g₁ g₂ S y) x
        (EuclideanSpace.single j 1) =
      fderiv ℝ (convPolAtom k g₁ g₂ a) x (EuclideanSpace.single j 1) +
      fderiv ℝ (convPolSum k g₁ g₂ S) x (EuclideanSpace.single j 1)
    have hfd := (((contDiff_convPolAtom hg₁ hg₂ a).differentiable (by norm_num) x).hasFDerivAt
      |>.fun_add
      ((contDiff_convPolSum hg₁ hg₂ S).differentiable (by norm_num) x).hasFDerivAt).fderiv
    rw [hfd]; simp

/-- Exact `harmLiftC1Norm` bound for `ε * convPolSum k g₁ g₂ S` when `g₁, g₂` are harmonic with
`harmLiftC1Norm ≤ B` and `1 ≤ B`. -/
lemma harmLiftC1Norm_mul_convPolSum_le {L B ε : ℝ} (hL : 0 < L) (hB1 : 1 ≤ B) (hε : 0 ≤ ε)
    {k : ℕ} {g₁ g₂ : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hh₁ : ∀ x ∈ closedBox3 L, laplacianR g₁ x = 0)
    (hh₂ : ∀ x ∈ closedBox3 L, laplacianR g₂ x = 0)
    (hB₁ : harmLiftC1Norm hL g₁ hg₁ ≤ B) (hB₂ : harmLiftC1Norm hL g₂ hg₂ ≤ B)
    (S : Finset (Fin (k + 1))) :
    harmLiftC1Norm hL (fun x => ε * convPolSum k g₁ g₂ S x)
        (contDiff_const.mul (contDiff_convPolSum hg₁ hg₂ S)) ≤
      ε * ((k : ℝ) + 1) * B := by
  have hB_nn : 0 ≤ B := by linarith
  have hhgS : ContDiff ℝ 2 (fun x => ε * convPolSum k g₁ g₂ S x) :=
    contDiff_const.mul (contDiff_convPolSum hg₁ hg₂ S)
  have hharmS : ∀ x ∈ closedBox3 L, laplacianR (fun y => ε * convPolSum k g₁ g₂ S y) x = 0 :=
    fun x hx => by
      rw [laplacianR_const_mul ε (contDiff_convPolSum hg₁ hg₂ S) x,
        laplacianR_convPolSum_eq_zero hg₁ hg₂ hh₁ hh₂ S hx, mul_zero]
  have hcard : (S.card : ℝ) ≤ (k : ℝ) + 1 := by
    have hc : S.card ≤ k + 1 := by simpa using Finset.card_le_univ S
    exact_mod_cast hc
  -- Bound both components of `max`:
  refine max_le ?_ ?_
  · -- Component 1: `‖weakHarmLiftCB‖`:
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨x, hx⟩ => ?_
    change |weakHarmLiftC L (fun y => ε * convPolSum k g₁ g₂ S y) x| ≤ _
    rw [weakHarmLiftC_eq_of_harmonic hL hharmS x, abs_mul, abs_of_nonneg hε]
    have hsum_le : |convPolSum k g₁ g₂ S x| ≤ (S.card : ℝ) * B := by
      unfold convPolSum
      calc |∑ i ∈ S, convPolAtom k g₁ g₂ i x|
          ≤ ∑ i ∈ S, |convPolAtom k g₁ g₂ i x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ S, B := by
            refine Finset.sum_le_sum fun i _ => ?_
            unfold convPolAtom
            split_ifs
            · have h1 := abs_weakHarmLiftC_le_harmLiftC1Norm hL hg₁ hx
              rw [weakHarmLiftC_eq_of_harmonic hL hh₁ x] at h1
              exact h1.trans hB₁
            · have h2 := abs_weakHarmLiftC_le_harmLiftC1Norm hL hg₂ hx
              rw [weakHarmLiftC_eq_of_harmonic hL hh₂ x] at h2
              exact h2.trans hB₂
            · rw [abs_one]; exact hB1
        _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ε * |convPolSum k g₁ g₂ S x|
        ≤ ε * ((S.card : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le hε
      _ ≤ ε * (((k : ℝ) + 1) * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hB_nn) hε
      _ = _ := by ring
  · -- Component 2: `‖h1GradLp (weakHarmLiftH1)‖`:
    rw [weakHarmLiftH1_eq_of_harmonic hL hhgS hharmS]
    have hgrad_eq : h1GradLp L (embH1 L hL (fun y => ε * convPolSum k g₁ g₂ S y)
        (hhgS.of_le (by norm_num))) =
        ε • ∑ i ∈ S, h1GradLp L (embH1 L hL (convPolAtom k g₁ g₂ i)
          ((contDiff_convPolAtom hg₁ hg₂ i).of_le (by norm_num))) := by
      rw [Lp.ext_iff]
      have hsum_ae : ∀ t : Finset (Fin (k + 1)),
          ((∑ i ∈ t, h1GradLp L (embH1 L hL (convPolAtom k g₁ g₂ i)
              ((contDiff_convPolAtom hg₁ hg₂ i).of_le (by norm_num))) :
            Lp R3 2 (μBox3 L)) : R3 → R3) =ᵐ[μBox3 L]
          fun x => ∑ i ∈ t, gradR3 (convPolAtom k g₁ g₂ i) x := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero R3 2 (μBox3 L)] with x hx; simpa using hx
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [
            Lp.coeFn_add (h1GradLp L (embH1 L hL (convPolAtom k g₁ g₂ a)
              ((contDiff_convPolAtom hg₁ hg₂ a).of_le (by norm_num))))
              (∑ i ∈ t, h1GradLp L (embH1 L hL (convPolAtom k g₁ g₂ i)
                ((contDiff_convPolAtom hg₁ hg₂ i).of_le (by norm_num)))),
            h1GradLp_embH1_coeFn L hL (convPolAtom k g₁ g₂ a)
              ((contDiff_convPolAtom hg₁ hg₂ a).of_le (by norm_num)), ih] with x h1 h2 h3
          rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]; rfl
      filter_upwards [
        h1GradLp_embH1_coeFn L hL (fun y => ε * convPolSum k g₁ g₂ S y) (hhgS.of_le (by norm_num)),
        Lp.coeFn_smul ε (∑ i ∈ S, h1GradLp L (embH1 L hL (convPolAtom k g₁ g₂ i)
          ((contDiff_convPolAtom hg₁ hg₂ i).of_le (by norm_num)))),
        hsum_ae S] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, ← gradR3_convPolSum hg₁ hg₂ S x]
      ext j
      change fderiv ℝ (fun y => ε * convPolSum k g₁ g₂ S y) x (EuclideanSpace.single j 1) =
        ε * fderiv ℝ (convPolSum k g₁ g₂ S) x (EuclideanSpace.single j 1)
      have hfd := (((contDiff_convPolSum hg₁ hg₂ S).differentiable (by norm_num) x).hasFDerivAt
        |>.const_mul
        ε).fderiv
      rw [hfd]; simp
    rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    have hsum_le : ‖∑ i ∈ S, h1GradLp L (embH1 L hL (convPolAtom k g₁ g₂ i)
        ((contDiff_convPolAtom hg₁ hg₂ i).of_le (by norm_num)))‖ ≤ (S.card : ℝ) * B := by
      calc _ ≤ ∑ i ∈ S, ‖h1GradLp L (embH1 L hL (convPolAtom k g₁ g₂ i)
              ((contDiff_convPolAtom hg₁ hg₂ i).of_le (by norm_num)))‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ S, B := by
            refine Finset.sum_le_sum fun i _ => ?_
            unfold convPolAtom
            split_ifs
            · have h1 := norm_h1GradLp_weakHarmLiftH1_le hL hg₁
              rw [weakHarmLiftH1_eq_of_harmonic hL hg₁ hh₁] at h1
              exact h1.trans hB₁
            · have h2 := norm_h1GradLp_weakHarmLiftH1_le hL hg₂
              rw [weakHarmLiftH1_eq_of_harmonic hL hg₂ hh₂] at h2
              exact h2.trans hB₂
            · have hc1 : ContDiff ℝ 1 (fun _ : R3 => (1 : ℝ)) := contDiff_const
              have h0 : h1GradLp L (embH1 L hL (fun _ : R3 => (1 : ℝ)) hc1) = 0 := by
                rw [Lp.ext_iff]
                filter_upwards [
                  h1GradLp_embH1_coeFn L hL (fun _ : R3 => (1 : ℝ)) hc1,
                  Lp.coeFn_zero R3 2 (μBox3 L)] with x h1 h2
                rw [h1, h2]
                ext j
                change fderiv ℝ (fun _ : R3 => (1 : ℝ)) x (EuclideanSpace.single j 1) = 0
                rw [(hasFDerivAt_const (1 : ℝ) x).fderiv]; simp
              have h0' : h1GradLp L (embH1 L hL (fun _ : R3 => (1 : ℝ))
                  ((contDiff_const (c := (1 : ℝ)) : ContDiff ℝ 2 _).of_le (by norm_num))) = 0 := h0
              rw [h0', norm_zero]; exact hB_nn
        _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ε * ‖∑ i ∈ S, h1GradLp L (embH1 L hL (convPolAtom k g₁ g₂ i)
          ((contDiff_convPolAtom hg₁ hg₂ i).of_le (by norm_num)))‖
        ≤ ε * ((S.card : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le hε
      _ ≤ ε * (((k : ℝ) + 1) * B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hB_nn) hε
      _ = _ := by ring

/-- Pointwise specialization of `fin_inclusion_exclusion_pow` and
`fin_inclusion_exclusion_pow_mul_sum` to `convPolAtom k g₁ g₂` (`1 ≤ k`). -/
lemma convPolSum_polarized_identities {k : ℕ} (hk1 : 1 ≤ k) (A_diff : R3 → R3)
    {g₁ g₂ : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (x : R3) :
    (∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) *
        (convPolSum k g₁ g₂ S x) ^ (k + 1) =
      ((k + 1).factorial : ℝ) * g₁ x * g₂ x) ∧
    (∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) *
        ((convPolSum k g₁ g₂ S x) ^ k * ⟪A_diff x, gradR3 (convPolSum k g₁ g₂ S) x⟫_ℝ) =
      (k.factorial : ℝ) * ⟪A_diff x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ) := by
  let a : Fin (k + 1) → ℝ := fun i => convPolAtom k g₁ g₂ i x
  let b : Fin (k + 1) → ℝ := fun i => ⟪A_diff x, gradR3 (convPolAtom k g₁ g₂ i) x⟫_ℝ
  let i0 : Fin (k + 1) := ⟨0, by omega⟩
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have ha0 : a i0 = g₁ x := by simp [a, convPolAtom, i0]
  have ha1 : a i1 = g₂ x := by simp [a, convPolAtom, i1]
  have ha_ge : ∀ i : Fin (k + 1), i ≠ i0 → i ≠ i1 → a i = 1 := fun i h0 h1 => by
    have hv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
    have hv1 : i.val ≠ 1 := fun h => h1 (Fin.ext h)
    simp only [a, convPolAtom, hv0, hv1, ↓reduceIte]
  have hb0 : b i0 = ⟪A_diff x, gradR3 g₁ x⟫_ℝ := by
    simp [b, gradR3_convPolAtom, i0]
  have hb1 : b i1 = ⟪A_diff x, gradR3 g₂ x⟫_ℝ := by
    simp [b, gradR3_convPolAtom, i1]
  have hb_ge : ∀ i : Fin (k + 1), i ≠ i0 → i ≠ i1 → b i = 0 := fun i h0 h1 => by
    have hv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
    have hv1 : i.val ≠ 1 := fun h => h1 (Fin.ext h)
    have hg0 : gradR3 (convPolAtom k g₁ g₂ i) x = 0 := by
      rw [gradR3_convPolAtom]; simp only [hv0, hv1, ↓reduceIte]
    simp only [b, hg0, inner_zero_right]
  constructor
  · have h := fin_inclusion_exclusion_pow (k + 1) a
    have hprod : ∏ j : Fin (k + 1), a j = g₁ x * g₂ x := by
      rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i0)]
      have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i0) a hi1_mem]
      have hrest : ∏ j ∈ (Finset.univ.erase i0).erase i1, a j = 1 :=
        Finset.prod_eq_one fun j hj =>
          ha_ge j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
      rw [ha0, ha1, hrest, mul_one]
    rw [hprod] at h
    simpa [a, convPolSum, mul_assoc] using h
  · have h := fin_inclusion_exclusion_pow_mul_sum k a b
    have hrew_lhs : ∀ S : Finset (Fin (k + 1)),
        ⟪A_diff x, gradR3 (convPolSum k g₁ g₂ S) x⟫_ℝ = ∑ j ∈ S, b j := fun S => by
      rw [gradR3_convPolSum hg₁ hg₂ S x, inner_sum]
    simp_rw [hrew_lhs]
    have hprod0 : ∏ j ∈ Finset.univ.erase i0, a j = g₂ x := by
      have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i0) a hi1_mem]
      have hrest : ∏ j ∈ (Finset.univ.erase i0).erase i1, a j = 1 :=
        Finset.prod_eq_one fun j hj =>
          ha_ge j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
      rw [ha1, hrest, mul_one]
    have hprod1 : ∏ j ∈ Finset.univ.erase i1, a j = g₁ x := by
      have hi0_mem : i0 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i1) a hi0_mem]
      have hrest : ∏ j ∈ (Finset.univ.erase i1).erase i0, a j = 1 :=
        Finset.prod_eq_one fun j hj =>
          ha_ge j (Finset.mem_erase.mp hj).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [ha0, hrest, mul_one]
    have hsum_rhs : ∑ i : Fin (k + 1), b i * ∏ j ∈ Finset.univ.erase i, a j =
        ⟪A_diff x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i0) _ hi1_mem]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
          b i * ∏ j ∈ Finset.univ.erase i, a j = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [hb_ge i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            (Finset.mem_erase.mp hi).1, zero_mul]
      rw [hrest, add_zero, hprod0, hprod1, hb0, hb1, inner_add_right, inner_smul_right,
        inner_smul_right]
      ring
    rw [hsum_rhs] at h
    exact h

/-- Explicit higher-order linearization constant `convLinConst L M_A M_q N k`. -/
noncomputable def convLinConst (L M_A M_q : ℝ) (N k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ (k + 1) *
    ((convSchrodRadius L M_A M_q N)⁻¹ ^ (k + 1) +
      convRemConst L M_A M_q N k * convSchrodRadius L M_A M_q N)

lemma convLinConst_nonneg {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N k : ℕ) :
    0 ≤ convLinConst L M_A M_q N k := by
  unfold convLinConst
  have hR := convSchrodRadius_pos (L := L) hMA hMq N
  have hC := convRemConst_nonneg (L := L) hMA hMq N k
  positivity

/-- **Inductive Higher-Order Linearization Bound (`O(δ^{1/(k+2)})`):**
If `k ∈ Finset.Icc 1 N`, `(A_j, q_{j+1}) = (B_j, p_{j+1})` on `closedBox3 L` for `1 ≤ j < k`,
and the DtN difference is bounded by `δ * ‖embH1 h‖` (`0 < δ ≤ 1`), then for EVERY pair of
harmonic `C²` functions `g₁, g₂` with `harmLiftC1Norm ≤ B` (`1 ≤ B`) and EVERY harmonic `C²`
test function `h`,
`|∫_{Q_L} (k! ⟨A_k - B_k, g₂ ∇g₁ + g₁ ∇g₂⟩ + (k + 1)! (q_{k+1} - p_{k+1}) g₁ g₂) h dx|`
`≤ convLinConst L M_A M_q N k * B^{k+1} * δ^{1/(k+2)} * ‖embH1 h‖`! -/
theorem convSchrod_multilinear_bound_of_DtN
    {L M_A M_q δ B : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB1 : 1 ≤ B) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h),
      |weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {g₁ g₂ h : R3 → ℝ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (hh : ContDiff ℝ 2 h)
    (hh₁ : ∀ x ∈ closedBox3 L, laplacianR g₁ x = 0)
    (hh₂ : ∀ x ∈ closedBox3 L, laplacianR g₂ x = 0)
    (hhh : ∀ x ∈ closedBox3 L, laplacianR h x = 0)
    (hB₁ : harmLiftC1Norm hL g₁ hg₁ ≤ B) (hB₂ : harmLiftC1Norm hL g₂ hg₂ ≤ B) :
    |∫ x in boxSetND b3 L,
        ((k.factorial : ℝ) *
            ⟪A k x - B_vec k x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          ((k + 1).factorial : ℝ) * (q (k + 1) x - p (k + 1) x) * g₁ x * g₂ x) * h x| ≤
      convLinConst L M_A M_q N k * B ^ (k + 1) * δ ^ (1 / ((k : ℝ) + 2)) *
        ‖embH1 L hL h (hh.of_le (by norm_num))‖ := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  set R0 := convSchrodRadius L M_A M_q N
  have hR0_pos : 0 < R0 := convSchrodRadius_pos hMA hMq N
  have hB_pos : 0 < B := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set α : ℝ := 1 / ((k : ℝ) + 2)
  set ε : ℝ := (R0 / (((k : ℝ) + 1) * B)) * δ ^ α
  have hδα_pos : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  have hδα_le1 : δ ^ α ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by dsimp only [α]; positivity)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  set hEmb := embH1 L hL h (hh.of_le (by norm_num))
  have hhVal_le : ‖h1ValLp L hEmb‖ ≤ ‖hEmb‖ := by
    have hsq := h1_norm_sq_eq L hEmb
    simp only [h1ValNormSq, h1GradNormSq] at hsq
    nlinarith [norm_nonneg (h1ValLp L hEmb), norm_nonneg hEmb, sq_nonneg ‖h1GradLp L hEmb‖]
  -- For each subset `S`, evaluate `g_S := ε * convPolSum k g₁ g₂ S`:
  let gS : Finset (Fin (k + 1)) → R3 → ℝ := fun S x => ε * convPolSum k g₁ g₂ S x
  have hgS_cd : ∀ S, ContDiff ℝ 2 (gS S) := fun S =>
    contDiff_const.mul (contDiff_convPolSum hg₁ hg₂ S)
  have hgS_harm : ∀ S, ∀ x ∈ closedBox3 L, laplacianR (gS S) x = 0 := fun S x hx => by
    dsimp only [gS]
    rw [laplacianR_const_mul ε (contDiff_convPolSum hg₁ hg₂ S) x,
      laplacianR_convPolSum_eq_zero hg₁ hg₂ hh₁ hh₂ S hx, mul_zero]
  have hgS_norm : ∀ S, harmLiftC1Norm hL (gS S) (hgS_cd S) ≤ ε * ((k : ℝ) + 1) * B := fun S =>
    harmLiftC1Norm_mul_convPolSum_le hL hB1 hε_pos.le hg₁ hg₂ hh₁ hh₂ hB₁ hB₂ S
  have hgS_sm : ∀ S, harmLiftC1Norm hL (gS S) (hgS_cd S) ≤ R0 := fun S => by
    have h1 := hgS_norm S
    have h2 : ε * ((k : ℝ) + 1) * B = R0 * δ ^ α := by
      dsimp only [ε]; field_simp [hk1_pos.ne', hB_pos.ne']
    rw [h2] at h1
    exact h1.trans (by nlinarith)
  -- Define leading box integral `L_S` for each `S`:
  let leadInt : Finset (Fin (k + 1)) → ℝ := fun S =>
    ∫ x in boxSetND b3 L,
      ((convPolSum k g₁ g₂ S x) ^ k *
          ⟪A k x - B_vec k x, gradR3 (convPolSum k g₁ g₂ S) x⟫_ℝ +
        (q (k + 1) x - p (k + 1) x) * (convPolSum k g₁ g₂ S x) ^ (k + 1)) * h x
  -- Show `|ε^{k+1} * leadInt S| ≤ (δ + convRemConst * (ε * (k + 1) * B)^{k+2}) * ‖hEmb‖`:
  have hper_S : ∀ S : Finset (Fin (k + 1)),
      |ε ^ (k + 1) * leadInt S| ≤
        (δ + convRemConst L M_A M_q N k * (ε * ((k : ℝ) + 1) * B) ^ (k + 2)) * ‖hEmb‖ := by
    intro S
    have hDtN_S := hDtN (gS S) (hgS_cd S) (hgS_sm S) h hh
    have hal := weakConvSchrodDtN_alessandrini hL hMA hMq N hA_c hA_b hB_c hB_b
      hq_c hq_b hp_c hp_b (hgS_cd S) (hgS_sm S) hh hhh
    have happ := convSchrod_leading_diff_approx_L2 hL hMA hMq N hk hA_c hA_b hB_c hB_b
      hq_c hq_b hp_c hp_b heqA heqq (hgS_cd S) (hgS_sm S)
    dsimp only at happ
    -- Identify the inner product of the leading term with `h1ValLp L hEmb`:
    set u0 := weakHarmLiftC L (gS S)
    have hu0 := continuous_weakHarmLiftC hL (hgS_cd S)
    set G0 := h1GradLp L (weakHarmLiftH1 hL (gS S) (hgS_cd S))
    set leadV : R3 → R3 := fun x => (u0 x) ^ k • (A k x - B_vec k x)
    set leadR : R3 → ℝ := fun x => (q (k + 1) x - p (k + 1) x) * (u0 x) ^ (k + 1)
    set leadLp : Lp ℝ 2 (μBox3 L) :=
      dotLp L leadV ((hu0.pow k).smul ((hA_c k hk).sub (hB_c k hk))) G0 +
      (memLp_two_μBox3_of_continuous L (((hq_c k hk).sub (hp_c k hk)).mul (hu0.pow (k + 1)))).toLp
        leadR
    have hlead_inner : ⟪leadLp, h1ValLp L hEmb⟫_ℝ = ε ^ (k + 1) * leadInt S := by
      dsimp only [leadLp]
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      have hG0_ae : (G0 : R3 → R3) =ᵐ[μBox3 L] fun x => gradR3 (gS S) x := by
        dsimp only [G0]
        rw [weakHarmLiftH1_eq_of_harmonic hL (hgS_cd S) (hgS_harm S)]
        exact h1GradLp_embH1_coeFn L hL (gS S) ((hgS_cd S).of_le (by norm_num))
      filter_upwards [
        Lp.coeFn_add (dotLp L leadV ((hu0.pow k).smul ((hA_c k hk).sub (hB_c k hk))) G0)
          ((memLp_two_μBox3_of_continuous L
            (((hq_c k hk).sub (hp_c k hk)).mul (hu0.pow (k + 1)))).toLp leadR),
        dotLp_coeFn L (V := leadV) ((hu0.pow k).smul ((hA_c k hk).sub (hB_c k hk))) G0,
        (memLp_two_μBox3_of_continuous L (f := leadR)
          (((hq_c k hk).sub (hp_c k hk)).mul (hu0.pow (k + 1)))).coeFn_toLp,
        hG0_ae, h1ValLp_embH1_coeFn L hL h (hh.of_le (by norm_num))]
        with x h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3, h4, h5, RCLike.inner_apply, conj_trivial]
      have hu0_x : u0 x = ε * convPolSum k g₁ g₂ S x :=
        weakHarmLiftC_eq_of_harmonic hL (hgS_harm S) x
      have hgrad_x : gradR3 (gS S) x = ε • gradR3 (convPolSum k g₁ g₂ S) x := by
        ext j
        dsimp only [gS]
        change fderiv ℝ (fun y => ε * convPolSum k g₁ g₂ S y) x (EuclideanSpace.single j 1) =
          ε * fderiv ℝ (convPolSum k g₁ g₂ S) x (EuclideanSpace.single j 1)
        have hfd := (((contDiff_convPolSum hg₁ hg₂ S).differentiable (by norm_num) x).hasFDerivAt
          |>.const_mul
          ε).fderiv
        rw [hfd]; simp
      dsimp only [leadV, leadR]
      rw [hu0_x, hgrad_x, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, mul_pow, pow_succ]
      ring
    set fA := weakConvSchrodSolF hL hMA hMq N hA_c hA_b hq_c hq_b (hgS_cd S) (hgS_sm S)
    set fB := weakConvSchrodSolF hL hMA hMq N hB_c hB_b hp_c hp_b (hgS_cd S) (hgS_sm S)
    have hcs : |⟪(fB - fA) - leadLp, h1ValLp L hEmb⟫_ℝ| ≤
        convRemConst L M_A M_q N k * (ε * ((k : ℝ) + 1) * B) ^ (k + 2) * ‖hEmb‖ := by
      have h1 := abs_real_inner_le_norm ((fB - fA) - leadLp) (h1ValLp L hEmb)
      have h2 : convRemConst L M_A M_q N k * harmLiftC1Norm hL (gS S) (hgS_cd S) ^ (k + 2) ≤
          convRemConst L M_A M_q N k * (ε * ((k : ℝ) + 1) * B) ^ (k + 2) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (harmLiftC1Norm_nonneg hL _ _) (hgS_norm S) (k + 2))
          (convRemConst_nonneg hMA hMq N k)
      exact h1.trans (mul_le_mul (happ.trans h2) hhVal_le (norm_nonneg _) (by
        have := convRemConst_nonneg (L := L) hMA hMq N k; positivity))
    have htri : |ε ^ (k + 1) * leadInt S| ≤
        |⟪fB - fA, h1ValLp L hEmb⟫_ℝ| + |⟪(fB - fA) - leadLp, h1ValLp L hEmb⟫_ℝ| := by
      rw [← hlead_inner]
      have hrew : ⟪leadLp, h1ValLp L hEmb⟫_ℝ =
          ⟪fB - fA, h1ValLp L hEmb⟫_ℝ - ⟪(fB - fA) - leadLp, h1ValLp L hEmb⟫_ℝ := by
        rw [inner_sub_left (fB - fA) leadLp]; ring
      rw [hrew]
      exact abs_sub _ _
    rw [← hal] at htri
    linarith
  -- Sum over all `S : Finset (Fin (k + 1))` with `(-1)^{k + 1 - |S|}`:
  have hpol_int : ∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) * leadInt S =
      ∫ x in boxSetND b3 L,
        ((k.factorial : ℝ) *
            ⟪A k x - B_vec k x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
          ((k + 1).factorial : ℝ) * (q (k + 1) x - p (k + 1) x) * g₁ x * g₂ x) * h x := by
    have hint_S : ∀ S : Finset (Fin (k + 1)),
        IntegrableOn (fun x : R3 => (-1 : ℝ) ^ (k + 1 - S.card) *
          (((convPolSum k g₁ g₂ S x) ^ k *
              ⟪A k x - B_vec k x, gradR3 (convPolSum k g₁ g₂ S) x⟫_ℝ +
            (q (k + 1) x - p (k + 1) x) * (convPolSum k g₁ g₂ S x) ^ (k + 1)) * h x))
          (boxSetND b3 L) volume := fun S => by
      refine integrableOn_boxSetND_of_continuousR b3 L ?_
      have hcS := (contDiff_convPolSum hg₁ hg₂ S).continuous
      have hgcS : Continuous (gradR3 (convPolSum k g₁ g₂ S)) := by
        unfold gradR3 gradVec
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          (((contDiff_convPolSum hg₁ hg₂ S).of_le (by norm_num)).continuous_fderiv one_ne_zero)
      exact continuous_const.mul
        ((((hcS.pow k).mul (((hA_c k hk).sub (hB_c k hk)).inner hgcS)).add
          (((hq_c k hk).sub (hp_c k hk)).mul (hcS.pow (k + 1)))).mul hh.continuous)
    have hmul : ∀ S : Finset (Fin (k + 1)),
        (-1 : ℝ) ^ (k + 1 - S.card) * leadInt S =
          ∫ x in boxSetND b3 L, (-1 : ℝ) ^ (k + 1 - S.card) *
            (((convPolSum k g₁ g₂ S x) ^ k *
                ⟪A k x - B_vec k x, gradR3 (convPolSum k g₁ g₂ S) x⟫_ℝ +
              (q (k + 1) x - p (k + 1) x) * (convPolSum k g₁ g₂ S x) ^ (k + 1)) * h x) :=
      fun S => (integral_const_mul _ _).symm
    simp_rw [hmul]
    rw [← sl_integral_finset_sum Finset.univ (fun S _ => hint_S S)]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    have ⟨h1, h2⟩ := convPolSum_polarized_identities hk1 (fun y => A k y - B_vec k y) hg₁ hg₂ x
    have hsplit : ∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) *
        (((convPolSum k g₁ g₂ S x) ^ k *
            ⟪A k x - B_vec k x, gradR3 (convPolSum k g₁ g₂ S) x⟫_ℝ +
          (q (k + 1) x - p (k + 1) x) * (convPolSum k g₁ g₂ S x) ^ (k + 1)) * h x) =
        ((∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) *
            ((convPolSum k g₁ g₂ S x) ^ k *
              ⟪A k x - B_vec k x, gradR3 (convPolSum k g₁ g₂ S) x⟫_ℝ)) +
          (q (k + 1) x - p (k + 1) x) *
            (∑ S : Finset (Fin (k + 1)), (-1 : ℝ) ^ (k + 1 - S.card) *
              (convPolSum k g₁ g₂ S x) ^ (k + 1))) * h x := by
      rw [add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hsplit, h1, h2]; ring
  -- Bound `|ε^{k+1} * (RHS of hpol_int)|`:
  have hcard_univ : ((Finset.univ : Finset (Finset (Fin (k + 1)))).card : ℝ) =
      (2 : ℝ) ^ (k + 1) := by
    have hc : (Finset.univ : Finset (Finset (Fin (k + 1)))).card = 2 ^ (k + 1) := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast hc
  have hscaled : ε ^ (k + 1) * |∫ x in boxSetND b3 L,
      ((k.factorial : ℝ) *
          ⟪A k x - B_vec k x, g₂ x • gradR3 g₁ x + g₁ x • gradR3 g₂ x⟫_ℝ +
        ((k + 1).factorial : ℝ) * (q (k + 1) x - p (k + 1) x) * g₁ x * g₂ x) * h x| ≤
      (2 : ℝ) ^ (k + 1) *
        (δ + convRemConst L M_A M_q N k * (ε * ((k : ℝ) + 1) * B) ^ (k + 2)) * ‖hEmb‖ := by
    rw [← abs_of_pos (pow_pos hε_pos (k + 1)), ← abs_mul, ← hpol_int, Finset.mul_sum]
    calc |∑ S : Finset (Fin (k + 1)), ε ^ (k + 1) * ((-1 : ℝ) ^ (k + 1 - S.card) * leadInt S)|
        ≤ ∑ S : Finset (Fin (k + 1)),
            |ε ^ (k + 1) * ((-1 : ℝ) ^ (k + 1 - S.card) * leadInt S)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin (k + 1)),
            (δ + convRemConst L M_A M_q N k * (ε * ((k : ℝ) + 1) * B) ^ (k + 2)) * ‖hEmb‖ := by
          refine Finset.sum_le_sum fun S _ => ?_
          have hrew : |ε ^ (k + 1) * ((-1 : ℝ) ^ (k + 1 - S.card) * leadInt S)| =
              |ε ^ (k + 1) * leadInt S| := by
            rw [show ε ^ (k + 1) * ((-1 : ℝ) ^ (k + 1 - S.card) * leadInt S) =
                (-1 : ℝ) ^ (k + 1 - S.card) * (ε ^ (k + 1) * leadInt S) by ring,
              abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rw [hrew]; exact hper_S S
      _ = (2 : ℝ) ^ (k + 1) *
            (δ + convRemConst L M_A M_q N k * (ε * ((k : ℝ) + 1) * B) ^ (k + 2)) * ‖hEmb‖ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_univ]; ring
  -- Divide by `ε ^ (k + 1) > 0` and simplify to `convLinConst * B^{k+1} * δ^{1/(k+2)} * ‖hEmb‖`:
  have hdiv := (le_div_iff₀' (pow_pos hε_pos (k + 1))).mpr hscaled
  refine hdiv.trans_eq ?_
  -- Exact algebraic simplification of the balanced `ε` choice:
  have hδ_split : δ / (δ ^ α) ^ (k + 1) = δ ^ α := by
    rw [← Real.rpow_natCast (δ ^ α) (k + 1), ← Real.rpow_mul hδ.le]
    conv_lhs => arg 1; rw [← Real.rpow_one δ]
    rw [← Real.rpow_sub hδ]
    congr 1
    dsimp only [α]
    push_cast
    field_simp [hk2_pos.ne']
    ring
  have hε_pow : ε ^ (k + 1) = (R0 / (((k : ℝ) + 1) * B)) ^ (k + 1) * (δ ^ α) ^ (k + 1) := by
    dsimp only [ε]; rw [mul_pow]
  have hεB_pow : (ε * ((k : ℝ) + 1) * B) ^ (k + 2) / ε ^ (k + 1) =
      (((k : ℝ) + 1) * B) ^ (k + 1) * R0 * δ ^ α := by
    have h1 : ε * ((k : ℝ) + 1) * B = R0 * δ ^ α := by
      dsimp only [ε]; field_simp [hk1_pos.ne', hB_pos.ne']
    have h2 : (ε * ((k : ℝ) + 1) * B) ^ (k + 2) =
        ε ^ (k + 1) * (((k : ℝ) + 1) * B) ^ (k + 1) * (ε * ((k : ℝ) + 1) * B) := by
      rw [pow_succ, show ε * ((k : ℝ) + 1) * B = ε * (((k : ℝ) + 1) * B) by ring, mul_pow]
    rw [h2, h1]
    have hne : ε ^ (k + 1) ≠ 0 := (pow_pos hε_pos (k + 1)).ne'
    field_simp [hne]
  have hδ_term : δ / ε ^ (k + 1) = (((k : ℝ) + 1) * B) ^ (k + 1) * R0⁻¹ ^ (k + 1) * δ ^ α := by
    rw [hε_pow]
    have h1 : δ / ((R0 / (((k : ℝ) + 1) * B)) ^ (k + 1) * (δ ^ α) ^ (k + 1)) =
        (δ / (δ ^ α) ^ (k + 1)) / (R0 / (((k : ℝ) + 1) * B)) ^ (k + 1) := by ring
    rw [h1, hδ_split, div_pow, div_div_eq_mul_div, inv_pow]
    field_simp [hR0_pos.ne', hk1_pos.ne', hB_pos.ne']
  unfold convLinConst
  have hrew : (2 : ℝ) ^ (k + 1) *
      (δ + convRemConst L M_A M_q N k * (ε * ((k : ℝ) + 1) * B) ^ (k + 2)) * ‖hEmb‖ /
      ε ^ (k + 1) =
      (2 : ℝ) ^ (k + 1) *
        (δ / ε ^ (k + 1) +
          convRemConst L M_A M_q N k * ((ε * ((k : ℝ) + 1) * B) ^ (k + 2) / ε ^ (k + 1))) *
        ‖hEmb‖ := by ring
  rw [hrew, hδ_term, hεB_pow, mul_pow]
  ring

end HigherOrderConvLinearization3D

/-! ### Section 4: 4-Configuration Choice-Free Complex Harmonic Exponential Fourier Recovery -/

section ComplexHarmonicFourierRecovery3D

/-- Every point `x ∈ closedBox3 L` satisfies `‖x‖ ≤ L` (since `‖x‖² ≤ 3 (L/2)² ≤ L²`). -/
lemma norm_le_of_mem_closedBox3 {L : ℝ} (hL : 0 < L) {x : R3} (hx : x ∈ closedBox3 L) :
    ‖x‖ ≤ L := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hsq : ‖boxCoordEquiv b3 c‖ ^ 2 ≤ L ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ j : Fin 3, (boxCoordEquiv b3 c) j = c j := fun j => by
      rw [boxCoordEquiv_apply]
      have h1 : (b3.repr.symm (WithLp.toLp 2 c)) j = ⟪b3 j, b3.repr.symm (WithLp.toLp 2 c)⟫_ℝ :=
        (sl_inner_b3 j _).symm
      rw [h1, ← b3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    have hle : ∀ j : Fin 3, ‖(boxCoordEquiv b3 c) j‖ ^ 2 ≤ (L / 2) ^ 2 := fun j => by
      rw [hcoord j, Real.norm_eq_abs, sq_abs]
      have hmem := hc j (Set.mem_univ j)
      have habs : |c j| ≤ L / 2 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
      have hp := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hp
    calc ∑ j : Fin 3, ‖(boxCoordEquiv b3 c) j‖ ^ 2
        ≤ ∑ _j : Fin 3, (L / 2) ^ 2 := Finset.sum_le_sum fun j _ => hle j
      _ = 3 * (L / 2) ^ 2 := by simp
      _ ≤ L ^ 2 := by nlinarith
  nlinarith [norm_nonneg (boxCoordEquiv b3 c)]

/-- Exact `gradR3` of `harmCosExp a b`: `harmCosExp a b x • b - harmSinExp a b x • a`. -/
lemma gradR3_harmCosExp (a b : R3) (x : R3) :
    gradR3 (harmCosExp a b) x = harmCosExp a b x • b - harmSinExp a b x • a := by
  ext j
  have hgd : gradR3 (harmCosExp a b) x j = dirDerivR b3 j (harmCosExp a b) x := by
    change fderiv ℝ (harmCosExp a b) x (EuclideanSpace.single j 1) =
      fderiv ℝ (harmCosExp a b) x (b3 j)
    congr 1; simp [b3, EuclideanSpace.basisFun_apply]
  rw [hgd, dirDerivR_harmCosExp a b j x]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Exact `gradR3` of `harmSinExp a b`: `harmSinExp a b x • b + harmCosExp a b x • a`. -/
lemma gradR3_harmSinExp (a b : R3) (x : R3) :
    gradR3 (harmSinExp a b) x = harmSinExp a b x • b + harmCosExp a b x • a := by
  ext j
  have hgd : gradR3 (harmSinExp a b) x j = dirDerivR b3 j (harmSinExp a b) x := by
    change fderiv ℝ (harmSinExp a b) x (EuclideanSpace.single j 1) =
      fderiv ℝ (harmSinExp a b) x (b3 j)
    congr 1; simp [b3, EuclideanSpace.basisFun_apply]
  rw [hgd, dirDerivR_harmSinExp a b j x]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Pointwise and gradient bounds for `harmCosExp a b` and `harmSinExp a b` on `closedBox3 L`
whenever `‖a‖ ≤ R` and `‖b‖ ≤ R`. -/
lemma harmExp_pointwise_bounds {L R : ℝ} (hL : 0 < L) {a b : R3} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    {x : R3} (hx : x ∈ closedBox3 L) :
    |harmCosExp a b x| ≤ Real.exp (R * L) ∧
    |harmSinExp a b x| ≤ Real.exp (R * L) ∧
    ‖gradR3 (harmCosExp a b) x‖ ≤ 2 * R * Real.exp (R * L) ∧
    ‖gradR3 (harmSinExp a b) x‖ ≤ 2 * R * Real.exp (R * L) := by
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg a) ha
  have hbx : ⟪b, x⟫_ℝ ≤ R * L := by
    have h1 := (le_abs_self _).trans (abs_real_inner_le_norm b x)
    exact h1.trans (mul_le_mul hb (norm_le_of_mem_closedBox3 hL hx) (norm_nonneg x) hR_nn)
  have hexp : Real.exp ⟪b, x⟫_ℝ ≤ Real.exp (R * L) := Real.exp_le_exp.mpr hbx
  have hcos : |harmCosExp a b x| ≤ Real.exp (R * L) := by
    unfold harmCosExp
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp ⟪b, x⟫_ℝ * |Real.cos ⟪a, x⟫_ℝ|
        ≤ Real.exp ⟪b, x⟫_ℝ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = Real.exp ⟪b, x⟫_ℝ := mul_one _
      _ ≤ Real.exp (R * L) := hexp
  have hsin : |harmSinExp a b x| ≤ Real.exp (R * L) := by
    unfold harmSinExp
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp ⟪b, x⟫_ℝ * |Real.sin ⟪a, x⟫_ℝ|
        ≤ Real.exp ⟪b, x⟫_ℝ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le
      _ = Real.exp ⟪b, x⟫_ℝ := mul_one _
      _ ≤ Real.exp (R * L) := hexp
  have hgc : ‖gradR3 (harmCosExp a b) x‖ ≤ 2 * R * Real.exp (R * L) := by
    rw [gradR3_harmCosExp]
    have h1 : ‖harmCosExp a b x • b‖ ≤ R * Real.exp (R * L) := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm R _]
      exact mul_le_mul hcos hb (norm_nonneg b) (Real.exp_pos _).le
    have h2 : ‖harmSinExp a b x • a‖ ≤ R * Real.exp (R * L) := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm R _]
      exact mul_le_mul hsin ha (norm_nonneg a) (Real.exp_pos _).le
    exact (norm_sub_le _ _).trans (by linarith)
  have hgs : ‖gradR3 (harmSinExp a b) x‖ ≤ 2 * R * Real.exp (R * L) := by
    rw [gradR3_harmSinExp]
    have h1 : ‖harmSinExp a b x • b‖ ≤ R * Real.exp (R * L) := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm R _]
      exact mul_le_mul hsin hb (norm_nonneg b) (Real.exp_pos _).le
    have h2 : ‖harmCosExp a b x • a‖ ≤ R * Real.exp (R * L) := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm R _]
      exact mul_le_mul hcos ha (norm_nonneg a) (Real.exp_pos _).le
    exact (norm_add_le _ _).trans (by linarith)
  exact ⟨hcos, hsin, hgc, hgs⟩

/-- Selector between `harmCosExp a b` (`false`) and `harmSinExp a b` (`true`). -/
noncomputable def harmExpPick (a b : R3) (p : Bool) (x : R3) : ℝ :=
  if p then harmSinExp a b x else harmCosExp a b x

lemma contDiff_harmExpPick (a b : R3) (p : Bool) : ContDiff ℝ 2 (harmExpPick a b p) := by
  cases p
  · exact contDiff_harmCosExp a b
  · exact contDiff_harmSinExp a b

lemma laplacianR_harmExpPick_eq_zero {a b : R3} (horth : ⟪a, b⟫_ℝ = 0) (hnorm : ‖a‖ = ‖b‖)
    (p : Bool) (x : R3) : laplacianR (harmExpPick a b p) x = 0 := by
  cases p
  · exact laplacianR_harmCosExp_eq_zero horth hnorm x
  · exact laplacianR_harmSinExp_eq_zero horth hnorm x

/-- Unified `harmLiftC1Norm` and `‖embH1‖` bound for `harmExpPick a b p`:
both are `≤ (1 + 2 * R) * convVolConst L * exp (R * L)` whenever `⟪a, b⟫ = 0`, `‖a‖ = ‖b‖ ≤ R`. -/
lemma harmExpPick_norms_le {L R : ℝ} (hL : 0 < L) {a b : R3} (horth : ⟪a, b⟫_ℝ = 0)
    (hnorm : ‖a‖ = ‖b‖) (ha : ‖a‖ ≤ R) (p : Bool) :
    harmLiftC1Norm hL (harmExpPick a b p) (contDiff_harmExpPick a b p) ≤
      (1 + 2 * R) * convVolConst L * Real.exp (R * L) ∧
    ‖embH1 L hL (harmExpPick a b p) ((contDiff_harmExpPick a b p).of_le (by norm_num))‖ ≤
      (1 + 2 * R) * convVolConst L * Real.exp (R * L) := by
  have hb : ‖b‖ ≤ R := hnorm ▸ ha
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg a) ha
  have hV1 : 1 ≤ convVolConst L := one_le_convVolConst L
  have hV_nn : 0 ≤ convVolConst L := (convVolConst_pos L).le
  have hharm : ∀ x ∈ closedBox3 L, laplacianR (harmExpPick a b p) x = 0 :=
    fun x _ => laplacianR_harmExpPick_eq_zero horth hnorm p x
  have hval_pt : ∀ x ∈ closedBox3 L, |harmExpPick a b p x| ≤ Real.exp (R * L) := fun x hx => by
    have ⟨hc, hs, _, _⟩ := harmExp_pointwise_bounds hL ha hb hx
    cases p <;> [exact hc; exact hs]
  have hgrad_pt : ∀ x ∈ closedBox3 L,
      ‖gradR3 (harmExpPick a b p) x‖ ≤ 2 * R * Real.exp (R * L) := fun x hx => by
    have ⟨_, _, hgc, hgs⟩ := harmExp_pointwise_bounds hL ha hb hx
    cases p <;> [exact hgc; exact hgs]
  set f := harmExpPick a b p
  have hf2 : ContDiff ℝ 2 f := contDiff_harmExpPick a b p
  have hf1 : ContDiff ℝ 1 f := hf2.of_le (by norm_num)
  have hval_L2 : ‖h1ValLp L (embH1 L hL f hf1)‖ ≤ Real.exp (R * L) * Real.sqrt (L ^ 3) := by
    have heq : h1ValLp L (embH1 L hL f hf1) =
        (memLp_two_μBox3_of_continuous L hf1.continuous).toLp f := by
      rw [Lp.ext_iff]
      filter_upwards [h1ValLp_embH1_coeFn L hL f hf1,
        (memLp_two_μBox3_of_continuous L hf1.continuous).coeFn_toLp] with x h1 h2
      rw [h1, h2]
    rw [heq]
    exact norm_toLp_continuous_le hL (Real.exp_pos _).le hf1.continuous hval_pt
  have hgrad_L2 : ‖h1GradLp L (embH1 L hL f hf1)‖ ≤
      2 * R * Real.exp (R * L) * Real.sqrt (L ^ 3) := by
    have hsq : ‖h1GradLp L (embH1 L hL f hf1)‖ ^ 2 ≤
        (2 * R * Real.exp (R * L) * Real.sqrt (L ^ 3)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have heq : ∫ x, ⟪(h1GradLp L (embH1 L hL f hf1)) x,
            (h1GradLp L (embH1 L hL f hf1)) x⟫_ℝ ∂μBox3 L =
          ∫ x in boxSetND b3 L, ‖gradR3 f x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [h1GradLp_embH1_coeFn L hL f hf1] with x hx
        rw [hx, real_inner_self_eq_norm_sq]; rfl
      rw [heq]
      have hcont_g : Continuous (fun x => ‖gradR3 f x‖ ^ 2) := by
        have hgc : Continuous (gradR3 f) := by
          unfold gradR3 gradVec
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
          exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
            (hf1.continuous_fderiv one_ne_zero)
        exact hgc.norm.pow 2
      have hmono := setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L hcont_g)
        (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
        (measurableSet_boxSetND b3 L)
        (fun x hx => pow_le_pow_left₀ (norm_nonneg _)
          (hgrad_pt x (boxSetND_subset_closedBox3 L hx)) 2)
      refine hmono.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity), mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      ring
    nlinarith [norm_nonneg (h1GradLp L (embH1 L hL f hf1)),
      mul_nonneg (by positivity : 0 ≤ 2 * R * Real.exp (R * L)) (Real.sqrt_nonneg (L ^ 3))]
  constructor
  · refine max_le ?_ ?_
    · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨x, hx⟩ => ?_
      change |weakHarmLiftC L f x| ≤ _
      rw [weakHarmLiftC_eq_of_harmonic hL hharm x]
      have h1 := hval_pt x hx
      have h2 : Real.exp (R * L) ≤ (1 + 2 * R) * convVolConst L * Real.exp (R * L) := by
        have hc : (1 : ℝ) ≤ (1 + 2 * R) * convVolConst L := by nlinarith
        nlinarith [Real.exp_pos (R * L)]
      exact h1.trans h2
    · rw [weakHarmLiftH1_eq_of_harmonic hL hf2 hharm]
      calc ‖h1GradLp L (embH1 L hL f hf1)‖
          ≤ 2 * R * Real.exp (R * L) * Real.sqrt (L ^ 3) := hgrad_L2
        _ ≤ 2 * R * Real.exp (R * L) * convVolConst L :=
            mul_le_mul_of_nonneg_left (sqrt_cube_le_convVolConst L) (by positivity)
        _ ≤ (1 + 2 * R) * convVolConst L * Real.exp (R * L) := by
            have : 0 ≤ convVolConst L * Real.exp (R * L) := by positivity
            nlinarith
  · have hsq := h1_norm_sq_eq L (embH1 L hL f hf1)
    simp only [h1ValNormSq, h1GradNormSq] at hsq
    have h1 : ‖h1ValLp L (embH1 L hL f hf1)‖ ^ 2 ≤ (Real.exp (R * L) * convVolConst L) ^ 2 := by
      have hv := hval_L2.trans (mul_le_mul_of_nonneg_left (sqrt_cube_le_convVolConst L)
        (Real.exp_pos _).le)
      exact pow_le_pow_left₀ (norm_nonneg _) hv 2
    have h2 : ‖h1GradLp L (embH1 L hL f hf1)‖ ^ 2 ≤
        (2 * R * Real.exp (R * L) * convVolConst L) ^ 2 := by
      have hg := hgrad_L2.trans (mul_le_mul_of_nonneg_left (sqrt_cube_le_convVolConst L)
        (by positivity))
      exact pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hsum : (Real.exp (R * L) * convVolConst L) ^ 2 +
        (2 * R * Real.exp (R * L) * convVolConst L) ^ 2 ≤
        ((1 + 2 * R) * convVolConst L * Real.exp (R * L)) ^ 2 := by
      have hpos : 0 ≤ 4 * R * (convVolConst L * Real.exp (R * L)) ^ 2 := by positivity
      nlinarith
    have hle_sq : ‖embH1 L hL f hf1‖ ^ 2 ≤
        ((1 + 2 * R) * convVolConst L * Real.exp (R * L)) ^ 2 := by linarith
    nlinarith [norm_nonneg (embH1 L hL f hf1),
      (by positivity : 0 ≤ (1 + 2 * R) * convVolConst L * Real.exp (R * L))]

/-- Pointwise complex harmonic exponential identity:
for `b₀ + b₁ + b₂ = 0` and `a₀ + a₁ + a₂ = ξ`, the 8-term complex linear combination of real
harmonic pairings equals `exp(i ⟪ξ, x⟫) * (⟪V x, -b₀⟫ + i ⟪V x, ξ - a₀⟫ + Q x)`. -/
private lemma complex_harmExp_probe_pointwise (V : R3 → R3) (Q : R3 → ℝ)
    {a₀ b₀ a₁ b₁ a₂ b₂ ξ : R3} (hb_sum : b₀ + b₁ + b₂ = 0) (ha_sum : a₀ + a₁ + a₂ = ξ) (x : R3) :
    let pair (p₀ p₁ p₂ : Bool) : ℝ :=
      (⟪V x, harmExpPick a₂ b₂ p₂ x • gradR3 (harmExpPick a₁ b₁ p₁) x +
          harmExpPick a₁ b₁ p₁ x • gradR3 (harmExpPick a₂ b₂ p₂) x⟫_ℝ +
        Q x * harmExpPick a₁ b₁ p₁ x * harmExpPick a₂ b₂ p₂ x) * harmExpPick a₀ b₀ p₀ x
    let phase (p : Bool) : ℂ := if p then Complex.I else 1
    (∑ p₀ : Bool, ∑ p₁ : Bool, ∑ p₂ : Bool,
      phase p₀ * phase p₁ * phase p₂ * (pair p₀ p₁ p₂ : ℂ)) =
      Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
        ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ)) := by
  intro pair phase
  -- Expand the `2 × 2 × 2 = 8` Bool sum explicitly:
  have hpc : ∀ a b, harmExpPick a b false = harmCosExp a b := fun _ _ => rfl
  have hps : ∀ a b, harmExpPick a b true = harmSinExp a b := fun _ _ => rfl
  simp only [Fintype.sum_bool, phase, pair, ↓reduceIte, Bool.false_eq_true, hpc, hps]
  simp only [gradR3_harmCosExp, gradR3_harmSinExp, inner_add_right, inner_sub_right,
    inner_smul_right]
  -- Express `Complex.exp (I * ⟪ξ, x⟫)` as product of the 3 complex exponentials:
  have hexp_prod : Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) =
      ((harmCosExp a₀ b₀ x : ℂ) + Complex.I * (harmSinExp a₀ b₀ x : ℂ)) *
      ((harmCosExp a₁ b₁ x : ℂ) + Complex.I * (harmSinExp a₁ b₁ x : ℂ)) *
      ((harmCosExp a₂ b₂ x : ℂ) + Complex.I * (harmSinExp a₂ b₂ x : ℂ)) := by
    have hE : ∀ (a b : R3),
        (harmCosExp a b x : ℂ) + Complex.I * (harmSinExp a b x : ℂ) =
          Complex.exp ((⟪b, x⟫_ℝ : ℂ) + Complex.I * (⟪a, x⟫_ℝ : ℂ)) := fun a b => by
      unfold harmCosExp harmSinExp
      rw [Complex.exp_add, ← Complex.ofReal_exp,
        show Complex.I * (⟪a, x⟫_ℝ : ℂ) = (⟪a, x⟫_ℝ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
      push_cast; ring
    rw [hE a₀ b₀, hE a₁ b₁, hE a₂ b₂, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hre : ⟪b₀, x⟫_ℝ + ⟪b₁, x⟫_ℝ + ⟪b₂, x⟫_ℝ = 0 := by
      rw [← inner_add_left, ← inner_add_left, hb_sum, inner_zero_left]
    have him : ⟪a₀, x⟫_ℝ + ⟪a₁, x⟫_ℝ + ⟪a₂, x⟫_ℝ = ⟪ξ, x⟫_ℝ := by
      rw [← inner_add_left, ← inner_add_left, ha_sum]
    have hreC : (⟪b₀, x⟫_ℝ : ℂ) + (⟪b₁, x⟫_ℝ : ℂ) + (⟪b₂, x⟫_ℝ : ℂ) = 0 := by
      exact_mod_cast hre
    have himC : (⟪a₀, x⟫_ℝ : ℂ) + (⟪a₁, x⟫_ℝ : ℂ) + (⟪a₂, x⟫_ℝ : ℂ) = (⟪ξ, x⟫_ℝ : ℂ) := by
      exact_mod_cast him
    linear_combination -hreC - Complex.I * himC
  have hb12 : (⟪V x, -b₀⟫_ℝ : ℂ) = (⟪V x, b₁⟫_ℝ : ℂ) + (⟪V x, b₂⟫_ℝ : ℂ) := by
    have h' : b₁ + b₂ = -b₀ := by
      have h0 : b₀ + (b₁ + b₂) = 0 := by rwa [← add_assoc]
      exact eq_neg_of_add_eq_zero_right h0
    rw [← h', inner_add_right]; push_cast; rfl
  have ha12 : ((⟪V x, ξ⟫_ℝ - ⟪V x, a₀⟫_ℝ : ℝ) : ℂ) = (⟪V x, a₁⟫_ℝ : ℂ) + (⟪V x, a₂⟫_ℝ : ℂ) := by
    have h' : a₁ + a₂ = ξ - a₀ := by
      have h0 : a₀ + (a₁ + a₂) = ξ := by rwa [← add_assoc]
      exact eq_sub_of_add_eq' h0
    have hr : ⟪V x, ξ⟫_ℝ - ⟪V x, a₀⟫_ℝ = ⟪V x, a₁⟫_ℝ + ⟪V x, a₂⟫_ℝ := by
      rw [← inner_sub_right, ← h', inner_add_right]
    rw [hr]; push_cast; rfl
  rw [hexp_prod, hb12, ha12]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im] <;>
    ring

/-- Complex harmonic probe bound: from any real multilinear pairing bound `≤ M_real` on the 8
harmonic exponentials, we bound the complex exponential probe integral by `8 * M_real`! -/
lemma norm_complex_harmExp_probe_le {L M_real : ℝ} (_hM : 0 ≤ M_real)
    {V : R3 → R3} (hV : Continuous V) {Q : R3 → ℝ} (hQ : Continuous Q)
    {a₀ b₀ a₁ b₁ a₂ b₂ ξ : R3} (hb_sum : b₀ + b₁ + b₂ = 0) (ha_sum : a₀ + a₁ + a₂ = ξ)
    (hreal : ∀ p₀ p₁ p₂ : Bool,
      |∫ x in boxSetND b3 L,
        (⟪V x, harmExpPick a₂ b₂ p₂ x • gradR3 (harmExpPick a₁ b₁ p₁) x +
            harmExpPick a₁ b₁ p₁ x • gradR3 (harmExpPick a₂ b₂ p₂) x⟫_ℝ +
          Q x * harmExpPick a₁ b₁ p₁ x * harmExpPick a₂ b₂ p₂ x) * harmExpPick a₀ b₀ p₀ x| ≤
        M_real) :
    ‖∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
          ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ))‖ ≤
      8 * M_real := by
  let pair (p₀ p₁ p₂ : Bool) (x : R3) : ℝ :=
    (⟪V x, harmExpPick a₂ b₂ p₂ x • gradR3 (harmExpPick a₁ b₁ p₁) x +
        harmExpPick a₁ b₁ p₁ x • gradR3 (harmExpPick a₂ b₂ p₂) x⟫_ℝ +
      Q x * harmExpPick a₁ b₁ p₁ x * harmExpPick a₂ b₂ p₂ x) * harmExpPick a₀ b₀ p₀ x
  let phase (p : Bool) : ℂ := if p then Complex.I else 1
  have hcont_pair : ∀ p₀ p₁ p₂ : Bool, Continuous (pair p₀ p₁ p₂) := fun p₀ p₁ p₂ => by
    dsimp only [pair]
    have hc0 := (contDiff_harmExpPick a₀ b₀ p₀).continuous
    have hc1 := (contDiff_harmExpPick a₁ b₁ p₁).continuous
    have hc2 := (contDiff_harmExpPick a₂ b₂ p₂).continuous
    have hg1 : Continuous (gradR3 (harmExpPick a₁ b₁ p₁)) := by
      cases p₁
      · have hfn : gradR3 (harmExpPick a₁ b₁ false) =
            fun x => harmCosExp a₁ b₁ x • b₁ - harmSinExp a₁ b₁ x • a₁ :=
          funext (gradR3_harmCosExp a₁ b₁)
        rw [hfn]
        exact ((contDiff_harmCosExp a₁ b₁).continuous.smul continuous_const).sub
          ((contDiff_harmSinExp a₁ b₁).continuous.smul continuous_const)
      · have hfn : gradR3 (harmExpPick a₁ b₁ true) =
            fun x => harmSinExp a₁ b₁ x • b₁ + harmCosExp a₁ b₁ x • a₁ :=
          funext (gradR3_harmSinExp a₁ b₁)
        rw [hfn]
        exact ((contDiff_harmSinExp a₁ b₁).continuous.smul continuous_const).add
          ((contDiff_harmCosExp a₁ b₁).continuous.smul continuous_const)
    have hg2 : Continuous (gradR3 (harmExpPick a₂ b₂ p₂)) := by
      cases p₂
      · have hfn : gradR3 (harmExpPick a₂ b₂ false) =
            fun x => harmCosExp a₂ b₂ x • b₂ - harmSinExp a₂ b₂ x • a₂ :=
          funext (gradR3_harmCosExp a₂ b₂)
        rw [hfn]
        exact ((contDiff_harmCosExp a₂ b₂).continuous.smul continuous_const).sub
          ((contDiff_harmSinExp a₂ b₂).continuous.smul continuous_const)
      · have hfn : gradR3 (harmExpPick a₂ b₂ true) =
            fun x => harmSinExp a₂ b₂ x • b₂ + harmCosExp a₂ b₂ x • a₂ :=
          funext (gradR3_harmSinExp a₂ b₂)
        rw [hfn]
        exact ((contDiff_harmSinExp a₂ b₂).continuous.smul continuous_const).add
          ((contDiff_harmCosExp a₂ b₂).continuous.smul continuous_const)
    exact ((hV.inner ((hc2.smul hg1).add (hc1.smul hg2))).add ((hQ.mul hc1).mul hc2)).mul hc0
  have hint_C : ∀ p₀ p₁ p₂ : Bool,
      IntegrableOn (fun x : R3 => phase p₀ * phase p₁ * phase p₂ * (pair p₀ p₁ p₂ x : ℂ))
        (boxSetND b3 L) volume := fun p₀ p₁ p₂ =>
    integrableOn_boxSetND_of_continuousC b3 L
      (continuous_const.mul (Complex.continuous_ofReal.comp (hcont_pair p₀ p₁ p₂)))
  have hsum_eq : (∫ x in boxSetND b3 L,
      Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
        ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ))) =
      ∑ p₀ : Bool, ∑ p₁ : Bool, ∑ p₂ : Bool,
        phase p₀ * phase p₁ * phase p₂ * ((∫ x in boxSetND b3 L, pair p₀ p₁ p₂ x : ℝ) : ℂ) := by
    have hpt : ∀ x ∈ boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
          ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ)) =
        ∑ p₀ : Bool, ∑ p₁ : Bool, ∑ p₂ : Bool,
          phase p₀ * phase p₁ * phase p₂ * (pair p₀ p₁ p₂ x : ℂ) := fun x _ =>
      (complex_harmExp_probe_pointwise V Q hb_sum ha_sum x).symm
    rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) hpt]
    rw [sl_integral_finset_sum Finset.univ (fun p₀ _ =>
      sl_integrable_finset_sum Finset.univ fun p₁ _ =>
        sl_integrable_finset_sum Finset.univ fun p₂ _ => hint_C p₀ p₁ p₂)]
    refine Finset.sum_congr rfl fun p₀ _ => ?_
    rw [sl_integral_finset_sum Finset.univ (fun p₁ _ =>
      sl_integrable_finset_sum Finset.univ fun p₂ _ => hint_C p₀ p₁ p₂)]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [sl_integral_finset_sum Finset.univ (fun p₂ _ => hint_C p₀ p₁ p₂)]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [integral_const_mul]
    congr 1
    exact integral_ofReal
  rw [hsum_eq]
  have hphase_norm : ∀ p : Bool, ‖phase p‖ = 1 := fun p => by
    cases p <;> simp [phase]
  have hterm : ∀ p₀ p₁ p₂ : Bool,
      ‖phase p₀ * phase p₁ * phase p₂ * ((∫ x in boxSetND b3 L, pair p₀ p₁ p₂ x : ℝ) : ℂ)‖ ≤
        M_real :=
    fun p₀ p₁ p₂ => by
      rw [norm_mul, norm_mul, norm_mul, hphase_norm p₀, hphase_norm p₁, hphase_norm p₂,
        one_mul, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hreal p₀ p₁ p₂
  calc ‖∑ p₀ : Bool, ∑ p₁ : Bool, ∑ p₂ : Bool,
        phase p₀ * phase p₁ * phase p₂ * ((∫ x in boxSetND b3 L, pair p₀ p₁ p₂ x : ℝ) : ℂ)‖
      ≤ ∑ p₀ : Bool, ‖∑ p₁ : Bool, ∑ p₂ : Bool,
          phase p₀ * phase p₁ * phase p₂ * ((∫ x in boxSetND b3 L, pair p₀ p₁ p₂ x : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p₀ : Bool, ∑ p₁ : Bool, ∑ p₂ : Bool, M_real := by
        refine Finset.sum_le_sum fun p₀ _ => (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun p₁ _ => (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun p₂ _ => hterm p₀ p₁ p₂
    _ = 8 * M_real := by simp; ring

/-- Choice-free expansion `ξ = ‖ξ‖ • cgoFrame ξ 0` valid for ALL `ξ : R3` (including `ξ = 0`). -/
lemma eq_norm_smul_cgoFrame_zero (ξ : R3) : ξ = ‖ξ‖ • cgoFrame ξ 0 := by
  have h := (cgoFrame ξ).sum_repr' ξ
  rw [Fin.sum_univ_three] at h
  have h0 : ⟪cgoFrame ξ 0, ξ⟫_ℝ = ‖ξ‖ := by rw [real_inner_comm]; exact cgoFrame_inner_zero ξ
  have h1 : ⟪cgoFrame ξ 1, ξ⟫_ℝ = 0 := by rw [real_inner_comm]; exact cgoFrame_inner_one ξ
  have h2 : ⟪cgoFrame ξ 2, ξ⟫_ℝ = 0 := by rw [real_inner_comm]; exact cgoFrame_inner_two ξ
  rw [h0, h1, h2, zero_smul, zero_smul, add_zero, add_zero] at h
  exact h.symm

/-- Unified exponential-Fourier constant `convFourierConst L M_A M_q N k`. -/
noncomputable def convFourierConst (L M_A M_q : ℝ) (N k : ℕ) : ℝ :=
  96 * convLinConst L M_A M_q N k *
    (2 * convVolConst L * Real.exp (L / 2)) ^ (k + 1) * convVolConst L * Real.exp L

/-- Unified exponential-Fourier growth rate `convFourierRate L k := (k + 1) * (L + 1) / 2 + 2`. -/
noncomputable def convFourierRate (L : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * (L + 1) / 2 + 2

lemma convFourierConst_nonneg {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N k : ℕ) :
    0 ≤ convFourierConst L M_A M_q N k := by
  unfold convFourierConst
  have h1 := convLinConst_nonneg (L := L) hMA hMq N k
  have h2 := convVolConst_pos L
  positivity

lemma convFourierRate_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < convFourierRate L k := by
  unfold convFourierRate; positivity

/-- Helper 4a: transverse component bound `‖F_V ep‖ ≤ M_I` for orthonormal `(e0, eq, ep)`. -/
private lemma fourier_extract_transverse {L M_I : ℝ} {V : R3 → R3} {Q : R3 → ℝ}
    {ξ e0 eq ep : R3} (hξ_eq : ξ = ‖ξ‖ • e0)
    (he0 : ‖e0‖ = 1) (heq : ‖eq‖ = 1) (hep : ‖ep‖ = 1)
    (h0q : ⟪e0, eq⟫_ℝ = 0) (h0p : ⟪e0, ep⟫_ℝ = 0) (hqp : ⟪eq, ep⟫_ℝ = 0)
    (hI_eval : ∀ (a₀ b₀ : R3),
      (∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
          ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ))) =
        (∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, -b₀⟫_ℝ : ℂ)) +
        Complex.I *
          (∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, ξ - a₀⟫_ℝ : ℂ)) +
        ∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (Q x : ℂ))
    (hprobe : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : R3),
      ⟪a₀, b₀⟫_ℝ = 0 → ‖a₀‖ = ‖b₀‖ → ‖a₀‖ ≤ 1 →
      ⟪a₁, b₁⟫_ℝ = 0 → ‖a₁‖ = ‖b₁‖ → ‖a₁‖ ≤ (‖ξ‖ + 1) / 2 →
      ⟪a₂, b₂⟫_ℝ = 0 → ‖a₂‖ = ‖b₂‖ → ‖a₂‖ ≤ (‖ξ‖ + 1) / 2 →
      b₀ + b₁ + b₂ = 0 → a₀ + a₁ + a₂ = ξ →
      ‖∫ x in boxSetND b3 L,
          Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
            ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ))‖ ≤ M_I) :
    ‖∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, ep⟫_ℝ : ℂ)‖ ≤ M_I := by
  set r := ‖ξ‖
  have hr_nn : 0 ≤ r := norm_nonneg ξ
  have hi0 : ⟪e0, e0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he0, one_pow]
  have hiq : ⟪eq, eq⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, heq, one_pow]
  have hip : ⟪ep, ep⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hep, one_pow]
  have hq0 : ⟪eq, e0⟫_ℝ = 0 := by rw [real_inner_comm]; exact h0q
  set sD := Real.sqrt (r ^ 2 + 1)
  have hsD_sq : sD ^ 2 = r ^ 2 + 1 := Real.sq_sqrt (by positivity)
  set uPerp : R3 := (1 / sD) • (e0 + r • eq)
  set a1 : R3 := (r / 2) • e0 - ((1 : ℝ) / 2) • eq
  have ha1_sq : ‖a1‖ ^ 2 = (r ^ 2 + 1) / 4 := by
    dsimp only [a1]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hi0, hiq, h0q, hq0]
    ring
  have ha1_le : ‖a1‖ ≤ (r + 1) / 2 := by
    have hsq : ‖a1‖ ^ 2 ≤ ((r + 1) / 2) ^ 2 := by
      have hid : ((r + 1) / 2) ^ 2 = (r ^ 2 + 1) / 4 + r / 2 := by ring
      rw [ha1_sq, hid]; linarith
    exact (sq_le_sq₀ (norm_nonneg a1) (by positivity)).mp hsq
  have hu_norm_sq : ⟪uPerp, uPerp⟫_ℝ = 1 := by
    dsimp only [uPerp]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hi0, hiq, h0q, hq0]
    have h1 : (1 / sD) * ((1 / sD) * (1 + r * 0) + r * ((1 / sD) * (0 + r * 1))) =
        (r ^ 2 + 1) / sD ^ 2 := by ring
    rw [h1, hsD_sq, div_self (by positivity)]
  have ha1_u : ⟪a1, uPerp⟫_ℝ = 0 := by
    dsimp only [a1, uPerp]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hi0, hiq, h0q, hq0]
    ring
  have ha1_p : ⟪a1, ep⟫_ℝ = 0 := by
    dsimp only [a1]
    simp only [inner_sub_left, real_inner_smul_left, h0p, hqp]; ring
  have hu_p : ⟪uPerp, ep⟫_ℝ = 0 := by
    dsimp only [uPerp]
    simp only [inner_add_left, real_inner_smul_left, h0p, hqp]; ring
  have hp_u : ⟪ep, uPerp⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu_p
  let F_V (w : R3) : ℂ :=
    ∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, w⟫_ℝ : ℂ)
  let F_Q : ℂ := ∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (Q x : ℂ)
  have hI_F : ∀ (a₀ b₀ : R3),
      (∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
          ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ))) =
        F_V (-b₀) + Complex.I * F_V (ξ - a₀) + F_Q := hI_eval
  have hsign : ∀ s : ℝ, s ^ 2 = 1 →
      ‖F_V (-(s • ep)) + Complex.I * F_V (ξ - eq) + F_Q‖ ≤ M_I := fun s hs => by
    set b1 : R3 := (-(s / 2)) • ep + (r / 2) • uPerp
    set b2 : R3 := (-(s / 2)) • ep - (r / 2) • uPerp
    have hb1_sq : ‖b1‖ ^ 2 = (r ^ 2 + 1) / 4 := by
      dsimp only [b1]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hip, hu_norm_sq, hp_u, hu_p]
      calc _ = (r ^ 2 + s ^ 2) / 4 := by ring
        _ = (r ^ 2 + 1) / 4 := by rw [hs]
    have hb2_sq : ‖b2‖ ^ 2 = (r ^ 2 + 1) / 4 := by
      dsimp only [b2]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hip, hu_norm_sq, hp_u, hu_p]
      calc _ = (r ^ 2 + s ^ 2) / 4 := by ring
        _ = (r ^ 2 + 1) / 4 := by rw [hs]
    have hnb1 : ‖a1‖ = ‖b1‖ :=
      (sq_eq_sq₀ (norm_nonneg a1) (norm_nonneg b1)).mp (ha1_sq.trans hb1_sq.symm)
    have hnb2 : ‖a1‖ = ‖b2‖ :=
      (sq_eq_sq₀ (norm_nonneg a1) (norm_nonneg b2)).mp (ha1_sq.trans hb2_sq.symm)
    have hns : ‖s • ep‖ = 1 := by
      rw [norm_smul, hep, mul_one, Real.norm_eq_abs]
      exact (sq_eq_sq₀ (abs_nonneg s) zero_le_one).mp (by rw [sq_abs, hs, one_pow])
    have hbsum : s • ep + b1 + b2 = 0 := by
      dsimp only [b1, b2]
      have h1 : (-(s / 2)) • ep + (r / 2) • uPerp + ((-(s / 2)) • ep - (r / 2) • uPerp) =
          (-(s / 2) + -(s / 2)) • ep := by
        rw [add_smul]; abel
      rw [add_assoc, h1, ← add_smul, show s + (-(s / 2) + -(s / 2)) = 0 by ring, zero_smul]
    have hasum : eq + a1 + a1 = ξ := by
      dsimp only [a1]
      have h1 : eq + ((r / 2) • e0 - ((1 : ℝ) / 2) • eq) +
          ((r / 2) • e0 - ((1 : ℝ) / 2) • eq) =
          ((r / 2) • e0 + (r / 2) • e0) +
            (eq - (((1 : ℝ) / 2) • eq + ((1 : ℝ) / 2) • eq)) := by
        abel
      rw [h1, ← add_smul, ← add_smul, show r / 2 + r / 2 = r by ring,
        show (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 by norm_num, one_smul, sub_self, add_zero, hξ_eq]
    have h := hprobe eq (s • ep) a1 b1 a1 b2
      (by rw [inner_smul_right, hqp, mul_zero]) (by rw [heq, hns]) (by rw [heq])
      (by dsimp only [b1]; simp only [inner_add_right, real_inner_smul_right, ha1_p, ha1_u]; ring)
      hnb1 ha1_le
      (by dsimp only [b2]; simp only [inner_sub_right, real_inner_smul_right, ha1_p, ha1_u]; ring)
      hnb2 ha1_le hbsum hasum
    rwa [hI_F] at h
  have hplus := hsign 1 (by norm_num)
  have hminus := hsign (-1) (by norm_num)
  have hF_neg : F_V (-((1 : ℝ) • ep)) = -F_V ep := by
    dsimp only [F_V]; rw [one_smul, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [inner_neg_right]; push_cast; ring
  have hF_pos : F_V (-((-1 : ℝ) • ep)) = F_V ep := by
    dsimp only [F_V]; rw [neg_smul, one_smul, neg_neg]
  rw [hF_neg] at hplus; rw [hF_pos] at hminus
  have hdiff : (2 : ℂ) * F_V ep =
      (F_V ep + Complex.I * F_V (ξ - eq) + F_Q) -
      (-F_V ep + Complex.I * F_V (ξ - eq) + F_Q) := by ring
  have h2 : 2 * ‖F_V ep‖ ≤ 2 * M_I := by
    have h2eq : 2 * ‖F_V ep‖ = ‖(2 : ℂ) * F_V ep‖ := by rw [norm_mul, Complex.norm_ofNat]
    rw [h2eq, hdiff]
    exact (norm_sub_le _ _).trans (by linarith)
  linarith

/-- Helper 4b: longitudinal `e 0` shifted-frequency bound
`‖I * (‖ξ‖ + 1) * F_V (e 0) + F_Q‖ ≤ M_I`. -/
private lemma fourier_extract_longitudinal_shifted {L M_I : ℝ} {V : R3 → R3} {Q : R3 → ℝ}
    (ξ : R3)
    (hI_eval : ∀ (a₀ b₀ : R3),
      (∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
          ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ))) =
        (∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, -b₀⟫_ℝ : ℂ)) +
        Complex.I *
          (∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, ξ - a₀⟫_ℝ : ℂ)) +
        ∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (Q x : ℂ))
    (hprobe : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : R3),
      ⟪a₀, b₀⟫_ℝ = 0 → ‖a₀‖ = ‖b₀‖ → ‖a₀‖ ≤ 1 →
      ⟪a₁, b₁⟫_ℝ = 0 → ‖a₁‖ = ‖b₁‖ → ‖a₁‖ ≤ (‖ξ‖ + 1) / 2 →
      ⟪a₂, b₂⟫_ℝ = 0 → ‖a₂‖ = ‖b₂‖ → ‖a₂‖ ≤ (‖ξ‖ + 1) / 2 →
      b₀ + b₁ + b₂ = 0 → a₀ + a₁ + a₂ = ξ →
      ‖∫ x in boxSetND b3 L,
          Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
            ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ))‖ ≤ M_I) :
    ‖Complex.I * ((‖ξ‖ + 1 : ℝ) : ℂ) *
        (∫ x in boxSetND b3 L,
          Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, cgoFrame ξ 0⟫_ℝ : ℂ)) +
      ∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (Q x : ℂ)‖ ≤ M_I := by
  set e := cgoFrame ξ
  set r := ‖ξ‖
  have hr_nn : 0 ≤ r := norm_nonneg ξ
  have hξ_eq : ξ = r • e 0 := eq_norm_smul_cgoFrame_zero ξ
  have he0 : ‖e 0‖ = 1 := e.orthonormal.1 0
  have he1 : ‖e 1‖ = 1 := e.orthonormal.1 1
  have he2 : ‖e 2‖ = 1 := e.orthonormal.1 2
  have h01 : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
  have h02 : ⟪e 0, e 2⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)
  have h12 : ⟪e 1, e 2⟫_ℝ = 0 := e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  have h21 : ⟪e 2, e 1⟫_ℝ = 0 := by rw [real_inner_comm]; exact h12
  have hi1 : ⟪e 1, e 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he1, one_pow]
  have hi2 : ⟪e 2, e 2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he2, one_pow]
  let F_V (w : R3) : ℂ :=
    ∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, w⟫_ℝ : ℂ)
  let F_Q : ℂ := ∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (Q x : ℂ)
  have hCfg_e0_sign : ∀ s : ℝ, s ^ 2 = 1 →
      ‖F_V (-(s • e 1)) + Complex.I * ((r + 1 : ℝ) : ℂ) * F_V (e 0) + F_Q‖ ≤ M_I := fun s hs => by
    set a1 : R3 := ((r + 1) / 2) • e 0
    set t : ℝ := Real.sqrt (r ^ 2 + 2 * r) / 2
    have ht_sq : t ^ 2 = (r ^ 2 + 2 * r) / 4 := by
      dsimp only [t]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    set b1 : R3 := (-(s / 2)) • e 1 + t • e 2
    set b2 : R3 := (-(s / 2)) • e 1 - t • e 2
    have ha1_norm : ‖a1‖ = (r + 1) / 2 := by
      dsimp only [a1]; rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hb1_sq : ‖b1‖ ^ 2 = ((r + 1) / 2) ^ 2 := by
      dsimp only [b1]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hi1, hi2, h12, h21]
      linear_combination (1 / 4 : ℝ) * hs + ht_sq
    have hb2_sq : ‖b2‖ ^ 2 = ((r + 1) / 2) ^ 2 := by
      dsimp only [b2]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hi1, hi2, h12, h21]
      linear_combination (1 / 4 : ℝ) * hs + ht_sq
    have hnb1 : ‖a1‖ = ‖b1‖ := by rw [ha1_norm]; nlinarith [norm_nonneg b1]
    have hnb2 : ‖a1‖ = ‖b2‖ := by rw [ha1_norm]; nlinarith [norm_nonneg b2]
    have hns : ‖s • e 1‖ = 1 := by
      rw [norm_smul, he1, mul_one, Real.norm_eq_abs]
      have : |s| ^ 2 = 1 := by rw [sq_abs, hs]
      nlinarith [abs_nonneg s]
    have hbsum : s • e 1 + b1 + b2 = 0 := by
      dsimp only [b1, b2]
      have h1 : (-(s / 2)) • e 1 + t • e 2 + ((-(s / 2)) • e 1 - t • e 2) =
          (-(s / 2) + -(s / 2)) • e 1 := by rw [add_smul]; abel
      rw [add_assoc, h1, ← add_smul, show s + (-(s / 2) + -(s / 2)) = 0 by ring, zero_smul]
    have hasum : -e 0 + a1 + a1 = ξ := by
      dsimp only [a1]
      have h1 : -e 0 + ((r + 1) / 2) • e 0 + ((r + 1) / 2) • e 0 =
          (-1 + (r + 1) / 2 + (r + 1) / 2) • e 0 := by
        rw [add_smul, add_smul, neg_smul, one_smul]
      rw [h1, show -1 + (r + 1) / 2 + (r + 1) / 2 = r by ring, hξ_eq]
    have h := hprobe (-e 0) (s • e 1) a1 b1 a1 b2
      (by rw [inner_neg_left, inner_smul_right, h01]; ring)
      (by rw [norm_neg, he0, hns]) (by rw [norm_neg, he0])
      (by dsimp only [a1, b1]
          simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, h01, h02]; ring)
      hnb1 (by rw [ha1_norm])
      (by dsimp only [a1, b2]
          simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right, h01, h02]; ring)
      hnb2 (by rw [ha1_norm]) hbsum hasum
    rw [hI_eval] at h
    change ‖F_V (-(s • e 1)) + Complex.I * F_V (ξ - -e 0) + F_Q‖ ≤ M_I at h
    have hξF : F_V (ξ - -e 0) = ((r + 1 : ℝ) : ℂ) * F_V (e 0) := by
      dsimp only [F_V]
      rw [sub_neg_eq_add, hξ_eq, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [inner_add_right, inner_smul_right]; push_cast; ring
    rw [hξF] at h
    simpa [mul_assoc] using h
  have hp := hCfg_e0_sign 1 (by norm_num)
  have hm := hCfg_e0_sign (-1) (by norm_num)
  have h1 : F_V (-((1 : ℝ) • e 1)) = -F_V (e 1) := by
    dsimp only [F_V]; rw [one_smul, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [inner_neg_right]; push_cast; ring
  have h2 : F_V (-((-1 : ℝ) • e 1)) = F_V (e 1) := by
    dsimp only [F_V]; rw [neg_smul, one_smul, neg_neg]
  rw [h1] at hp; rw [h2] at hm
  have hsum : (2 : ℂ) * (Complex.I * ((r + 1 : ℝ) : ℂ) * F_V (e 0) + F_Q) =
      (-F_V (e 1) + Complex.I * ((r + 1 : ℝ) : ℂ) * F_V (e 0) + F_Q) +
      (F_V (e 1) + Complex.I * ((r + 1 : ℝ) : ℂ) * F_V (e 0) + F_Q) := by ring
  have h2b : 2 * ‖Complex.I * ((r + 1 : ℝ) : ℂ) * F_V (e 0) + F_Q‖ ≤ 2 * M_I := by
    have h2eq : 2 * ‖Complex.I * ((r + 1 : ℝ) : ℂ) * F_V (e 0) + F_Q‖ =
        ‖(2 : ℂ) * (Complex.I * ((r + 1 : ℝ) : ℂ) * F_V (e 0) + F_Q)‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    rw [h2eq, hsum]
    exact (norm_add_le _ _).trans (by linarith)
  linarith

/-- Helper: general 4-configuration Fourier extraction from an abstract complex probe bound
`M_I ≥ 0` valid whenever `⟪a_j, b_j⟫ = 0`, `‖a_j‖ = ‖b_j‖`, `‖a₀‖ ≤ 1`,
`‖a₁‖, ‖a₂‖ ≤ (‖ξ‖ + 1) / 2`, `b₀ + b₁ + b₂ = 0`, and `a₀ + a₁ + a₂ = ξ`. -/
private lemma fourier_extract_from_probe_bound {L M_I : ℝ} (_hMI : 0 ≤ M_I)
    {V : R3 → R3} (hV : Continuous V) {Q : R3 → ℝ} (hQ : Continuous Q) (ξ : R3)
    (hprobe : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : R3),
      ⟪a₀, b₀⟫_ℝ = 0 → ‖a₀‖ = ‖b₀‖ → ‖a₀‖ ≤ 1 →
      ⟪a₁, b₁⟫_ℝ = 0 → ‖a₁‖ = ‖b₁‖ → ‖a₁‖ ≤ (‖ξ‖ + 1) / 2 →
      ⟪a₂, b₂⟫_ℝ = 0 → ‖a₂‖ = ‖b₂‖ → ‖a₂‖ ≤ (‖ξ‖ + 1) / 2 →
      b₀ + b₁ + b₂ = 0 → a₀ + a₁ + a₂ = ξ →
      ‖∫ x in boxSetND b3 L,
          Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
            ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ))‖ ≤ M_I) :
    (∀ j : Fin 3,
      ‖∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (V x j : ℂ)‖ ≤
        4 * M_I) ∧
    ‖∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (Q x : ℂ)‖ ≤
      (1 + 2 * ‖ξ‖) * M_I := by
  set e := cgoFrame ξ
  set r := ‖ξ‖
  have hr_nn : 0 ≤ r := norm_nonneg ξ
  have hξ_eq : ξ = r • e 0 := eq_norm_smul_cgoFrame_zero ξ
  have he0 : ‖e 0‖ = 1 := e.orthonormal.1 0
  have he1 : ‖e 1‖ = 1 := e.orthonormal.1 1
  have he2 : ‖e 2‖ = 1 := e.orthonormal.1 2
  have h01 : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
  have h02 : ⟪e 0, e 2⟫_ℝ = 0 := e.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)
  have h12 : ⟪e 1, e 2⟫_ℝ = 0 := e.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  have h21 : ⟪e 2, e 1⟫_ℝ = 0 := by rw [real_inner_comm]; exact h12
  have hcont_exp : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ ξ).continuous))
  have hint_V : ∀ w : R3, IntegrableOn (fun x : R3 =>
      Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, w⟫_ℝ : ℂ)) (boxSetND b3 L) volume :=
    fun w => integrableOn_boxSetND_of_continuousC b3 L
      (hcont_exp.mul (Complex.continuous_ofReal.comp (hV.inner continuous_const)))
  have hint_Q : IntegrableOn (fun x : R3 =>
      Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (Q x : ℂ)) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuousC b3 L (hcont_exp.mul (Complex.continuous_ofReal.comp hQ))
  let F_V (w : R3) : ℂ := ∫ x in boxSetND b3 L,
    Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, w⟫_ℝ : ℂ)
  let F_Q : ℂ := ∫ x in boxSetND b3 L,
    Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (Q x : ℂ)
  have hI_eval : ∀ (a₀ b₀ : R3),
      (∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
          ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ))) =
        F_V (-b₀) + Complex.I * F_V (ξ - a₀) + F_Q := fun a₀ b₀ => by
    have hsplit : (fun x : R3 =>
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
          ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ))) =
        fun x => (Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, -b₀⟫_ℝ : ℂ) +
          Complex.I * (Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, ξ - a₀⟫_ℝ : ℂ))) +
          Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (Q x : ℂ) := funext fun x => by ring
    have h12i : IntegrableOn (fun x : R3 =>
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, -b₀⟫_ℝ : ℂ) +
        Complex.I * (Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, ξ - a₀⟫_ℝ : ℂ)))
        (boxSetND b3 L) volume :=
      (hint_V (-b₀)).add ((hint_V (ξ - a₀)).const_mul Complex.I)
    rw [hsplit, integral_add h12i hint_Q,
      integral_add (hint_V (-b₀)) ((hint_V (ξ - a₀)).const_mul Complex.I), integral_const_mul]
  have hCfg0 : ‖Complex.I * (r : ℂ) * F_V (e 0) + F_Q‖ ≤ M_I := by
    have h := hprobe 0 0 ((r / 2) • e 0) ((r / 2) • e 1) ((r / 2) • e 0) ((-(r / 2)) • e 1)
      (by simp) (by simp) (by simp)
      (by rw [inner_smul_left, inner_smul_right, h01]; simp)
      (by rw [norm_smul, norm_smul, he0, he1])
      (by rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith)
      (by rw [inner_smul_left, inner_smul_right, h01]; simp)
      (by rw [norm_smul, norm_smul, he0, he1, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg])
      (by rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith)
      (by simp [neg_smul])
      (by rw [zero_add, ← add_smul, hξ_eq]; congr 1; ring)
    rw [hI_eval] at h
    have h0 : F_V (-0) = 0 := by dsimp only [F_V]; simp
    have hξF : F_V (ξ - 0) = (r : ℂ) * F_V (e 0) := by
      dsimp only [F_V]
      rw [sub_zero, hξ_eq, ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [inner_smul_right]; push_cast; ring
    rw [h0, zero_add, hξF] at h
    simpa [mul_assoc] using h
  have hFe1 : ‖F_V (e 1)‖ ≤ M_I :=
    fourier_extract_transverse hξ_eq he0 he2 he1 h02 h01 h21 hI_eval hprobe
  have hFe2 : ‖F_V (e 2)‖ ≤ M_I :=
    fourier_extract_transverse hξ_eq he0 he1 he2 h01 h02 h12 hI_eval hprobe
  have hCfg_e0_avg : ‖Complex.I * ((r + 1 : ℝ) : ℂ) * F_V (e 0) + F_Q‖ ≤ M_I :=
    fourier_extract_longitudinal_shifted ξ hI_eval hprobe
  have hFe0 : ‖F_V (e 0)‖ ≤ 2 * M_I := by
    have hdiff : Complex.I * F_V (e 0) =
        (Complex.I * ((r + 1 : ℝ) : ℂ) * F_V (e 0) + F_Q) -
        (Complex.I * (r : ℂ) * F_V (e 0) + F_Q) := by push_cast; ring
    have h1 : ‖F_V (e 0)‖ = ‖Complex.I * F_V (e 0)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    rw [h1, hdiff]
    exact (norm_sub_le _ _).trans (by linarith)
  have hFQ_bd : ‖F_Q‖ ≤ (1 + 2 * r) * M_I := by
    have hcomb : F_Q = ((1 + r : ℝ) : ℂ) * (Complex.I * (r : ℂ) * F_V (e 0) + F_Q) -
        (r : ℂ) * (Complex.I * ((r + 1 : ℝ) : ℂ) * F_V (e 0) + F_Q) := by push_cast; ring
    rw [hcomb]
    have h1 : ‖((1 + r : ℝ) : ℂ) * (Complex.I * (r : ℂ) * F_V (e 0) + F_Q)‖ ≤ (1 + r) * M_I := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hCfg0 (by linarith)
    have h2 : ‖(r : ℂ) * (Complex.I * ((r + 1 : ℝ) : ℂ) * F_V (e 0) + F_Q)‖ ≤ r * M_I := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nn]
      exact mul_le_mul_of_nonneg_left hCfg_e0_avg hr_nn
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨fun j => ?_, hFQ_bd⟩
  have hbj : b3 j = ∑ l : Fin 3, ⟪e l, b3 j⟫_ℝ • e l := (e.sum_repr' (b3 j)).symm
  have hcomp : (∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (V x j : ℂ)) =
      ∑ l : Fin 3, (⟪e l, b3 j⟫_ℝ : ℂ) * F_V (e l) := by
    have hpt : ∀ x ∈ boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (V x j : ℂ) =
        ∑ l : Fin 3, (⟪e l, b3 j⟫_ℝ : ℂ) *
          (Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (⟪V x, e l⟫_ℝ : ℂ)) := fun x _ => by
      have hvj : V x j = ⟪V x, b3 j⟫_ℝ := by rw [real_inner_comm, sl_inner_b3 j]
      conv_lhs => rw [hvj, hbj, inner_sum]
      simp_rw [inner_smul_right]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) hpt,
      sl_integral_finset_sum Finset.univ (fun l _ => (hint_V (e l)).const_mul _)]
    refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  rw [hcomp, Fin.sum_univ_three]
  have hc_le : ∀ l : Fin 3, ‖(⟪e l, b3 j⟫_ℝ : ℂ)‖ ≤ 1 := fun l => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |⟪e l, b3 j⟫_ℝ| ≤ ‖e l‖ * ‖b3 j‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [e.orthonormal.1 l, b3.orthonormal.1 j, mul_one]
  have h0 : ‖(⟪e 0, b3 j⟫_ℝ : ℂ) * F_V (e 0)‖ ≤ 2 * M_I := by
    rw [norm_mul]
    exact (mul_le_mul (hc_le 0) hFe0 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h1 : ‖(⟪e 1, b3 j⟫_ℝ : ℂ) * F_V (e 1)‖ ≤ M_I := by
    rw [norm_mul]
    exact (mul_le_mul (hc_le 1) hFe1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2 : ‖(⟪e 2, b3 j⟫_ℝ : ℂ) * F_V (e 2)‖ ≤ M_I := by
    rw [norm_mul]
    exact (mul_le_mul (hc_le 2) hFe2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

/-- **Simultaneous Exponential-Fourier Stability Bound for ALL 3 Components of `A_k - B_k`
(ZERO Gauge Ambiguity!) AND `q_{k+1} - p_{k+1}`:**
Valid for EVERY `ξ : R3` (including `ξ = 0`) and EVERY `0 < δ ≤ 1`! -/
theorem convSchrod_fourier_bound_3D
    {L M_A M_q δ : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h),
      |weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    (ξ : R3) :
    (∀ j : Fin 3,
      ‖∫ x in boxSetND b3 L,
          Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * ((A k x j - B_vec k x j : ℝ) : ℂ)‖ ≤
        convFourierConst L M_A M_q N k * Real.exp (convFourierRate L k * ‖ξ‖) *
          δ ^ (1 / ((k : ℝ) + 2))) ∧
    ‖∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * ((q (k + 1) x - p (k + 1) x : ℝ) : ℂ)‖ ≤
      convFourierConst L M_A M_q N k * Real.exp (convFourierRate L k * ‖ξ‖) *
        δ ^ (1 / ((k : ℝ) + 2)) := by
  set r := ‖ξ‖
  have hr_nn : 0 ≤ r := norm_nonneg ξ
  set R_ξ : ℝ := (r + 1) / 2
  set B : ℝ := (1 + 2 * R_ξ) * convVolConst L * Real.exp (R_ξ * L)
  set Bh : ℝ := 3 * convVolConst L * Real.exp L
  have hB1 : 1 ≤ B := by
    dsimp only [B, R_ξ]
    have h1 : (1 : ℝ) ≤ 1 + 2 * ((r + 1) / 2) := by linarith
    have h2 : (1 : ℝ) ≤ convVolConst L := one_le_convVolConst L
    have h3 : (1 : ℝ) ≤ Real.exp (((r + 1) / 2) * L) := Real.one_le_exp (by positivity)
    have h12 : (1 : ℝ) ≤ (1 + 2 * ((r + 1) / 2)) * convVolConst L := by nlinarith
    nlinarith
  set M_real : ℝ := convLinConst L M_A M_q N k * B ^ (k + 1) * δ ^ (1 / ((k : ℝ) + 2)) * Bh
  have hM_real_nn : 0 ≤ M_real := by
    dsimp only [M_real, B, Bh]
    have h1 := convLinConst_nonneg (L := L) hMA hMq N k
    have h2 := convVolConst_pos L
    have h3 := Real.rpow_nonneg hδ.le (1 / ((k : ℝ) + 2))
    positivity
  set V : R3 → R3 := fun x => (k.factorial : ℝ) • (A k x - B_vec k x)
  set Q : R3 → ℝ := fun x => ((k + 1).factorial : ℝ) * (q (k + 1) x - p (k + 1) x)
  have hV_c : Continuous V := ((hA_c k hk).sub (hB_c k hk)).const_smul (k.factorial : ℝ)
  have hQ_c : Continuous Q := continuous_const.mul ((hq_c k hk).sub (hp_c k hk))
  -- Verify the probe bound with `M_I := 8 * M_real`:
  have hprobe : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : R3),
      ⟪a₀, b₀⟫_ℝ = 0 → ‖a₀‖ = ‖b₀‖ → ‖a₀‖ ≤ 1 →
      ⟪a₁, b₁⟫_ℝ = 0 → ‖a₁‖ = ‖b₁‖ → ‖a₁‖ ≤ R_ξ →
      ⟪a₂, b₂⟫_ℝ = 0 → ‖a₂‖ = ‖b₂‖ → ‖a₂‖ ≤ R_ξ →
      b₀ + b₁ + b₂ = 0 → a₀ + a₁ + a₂ = ξ →
      ‖∫ x in boxSetND b3 L,
          Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) *
            ((⟪V x, -b₀⟫_ℝ : ℂ) + Complex.I * (⟪V x, ξ - a₀⟫_ℝ : ℂ) + (Q x : ℂ))‖ ≤
        8 * M_real := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ ho0 hn0 ha0 ho1 hn1 ha1 ho2 hn2 ha2 hbs has
    refine norm_complex_harmExp_probe_le hM_real_nn hV_c hQ_c hbs has fun p₀ p₁ p₂ => ?_
    have ⟨hB₁, _⟩ := harmExpPick_norms_le hL ho1 hn1 ha1 p₁
    have ⟨hB₂, _⟩ := harmExpPick_norms_le hL ho2 hn2 ha2 p₂
    have ⟨_, hBh⟩ := harmExpPick_norms_le hL ho0 hn0 ha0 p₀
    have hBh' : ‖embH1 L hL (harmExpPick a₀ b₀ p₀)
        ((contDiff_harmExpPick a₀ b₀ p₀).of_le (by norm_num))‖ ≤ Bh := by
      dsimp only [Bh]; norm_num at hBh ⊢; exact hBh
    have hml := convSchrod_multilinear_bound_of_DtN hL hMA hMq hδ hδ1 hB1 N hk
      hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN
      (contDiff_harmExpPick a₁ b₁ p₁) (contDiff_harmExpPick a₂ b₂ p₂)
      (contDiff_harmExpPick a₀ b₀ p₀)
      (fun x _ => laplacianR_harmExpPick_eq_zero ho1 hn1 p₁ x)
      (fun x _ => laplacianR_harmExpPick_eq_zero ho2 hn2 p₂ x)
      (fun x _ => laplacianR_harmExpPick_eq_zero ho0 hn0 p₀ x)
      hB₁ hB₂
    have hrew : (fun x : R3 =>
        (⟪V x, harmExpPick a₂ b₂ p₂ x • gradR3 (harmExpPick a₁ b₁ p₁) x +
            harmExpPick a₁ b₁ p₁ x • gradR3 (harmExpPick a₂ b₂ p₂) x⟫_ℝ +
          Q x * harmExpPick a₁ b₁ p₁ x * harmExpPick a₂ b₂ p₂ x) * harmExpPick a₀ b₀ p₀ x) =
        fun x => ((k.factorial : ℝ) *
            ⟪A k x - B_vec k x, harmExpPick a₂ b₂ p₂ x • gradR3 (harmExpPick a₁ b₁ p₁) x +
              harmExpPick a₁ b₁ p₁ x • gradR3 (harmExpPick a₂ b₂ p₂) x⟫_ℝ +
          ((k + 1).factorial : ℝ) * (q (k + 1) x - p (k + 1) x) *
            harmExpPick a₁ b₁ p₁ x * harmExpPick a₂ b₂ p₂ x) * harmExpPick a₀ b₀ p₀ x :=
      funext fun x => by dsimp only [V, Q]; rw [inner_smul_left]; simp only [conj_trivial]
    rw [hrew]
    exact hml.trans (mul_le_mul_of_nonneg_left hBh' (by
      have h1 := convLinConst_nonneg (L := L) hMA hMq N k
      have h3 := Real.rpow_nonneg hδ.le (1 / ((k : ℝ) + 2))
      positivity))
  have ⟨hV_bd, hQ_bd⟩ := fourier_extract_from_probe_bound (by positivity) hV_c hQ_c ξ hprobe
  -- Bound `4 * (8 * M_real)` and `(1 + 2 * r) * (8 * M_real)` by the unified exponential RHS:
  have hB_exp : B ≤ 2 * convVolConst L * Real.exp (L / 2) * Real.exp (((L + 1) / 2) * r) := by
    dsimp only [B, R_ξ]
    have hr2 : 1 + 2 * ((r + 1) / 2) ≤ 2 * Real.exp (r / 2) := by
      have h := Real.add_one_le_exp (r / 2)
      linarith
    have hV_nn : 0 ≤ convVolConst L := (convVolConst_pos L).le
    calc (1 + 2 * ((r + 1) / 2)) * convVolConst L * Real.exp (((r + 1) / 2) * L)
        ≤ (2 * Real.exp (r / 2)) * convVolConst L * Real.exp (((r + 1) / 2) * L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr2 hV_nn) (Real.exp_pos _).le
      _ = 2 * convVolConst L * (Real.exp (r / 2) * Real.exp (((r + 1) / 2) * L)) := by ring
      _ = 2 * convVolConst L * Real.exp (L / 2 + ((L + 1) / 2) * r) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = 2 * convVolConst L * Real.exp (L / 2) * Real.exp (((L + 1) / 2) * r) := by
          rw [Real.exp_add]; ring
  have hB_pow : B ^ (k + 1) ≤
      (2 * convVolConst L * Real.exp (L / 2)) ^ (k + 1) *
        Real.exp ((((k : ℝ) + 1) * (L + 1) / 2) * r) := by
    calc B ^ (k + 1)
        ≤ (2 * convVolConst L * Real.exp (L / 2) * Real.exp (((L + 1) / 2) * r)) ^ (k + 1) :=
          pow_le_pow_left₀ (by linarith) hB_exp (k + 1)
      _ = (2 * convVolConst L * Real.exp (L / 2)) ^ (k + 1) *
            Real.exp (((L + 1) / 2) * r) ^ (k + 1) := mul_pow _ _ _
      _ = (2 * convVolConst L * Real.exp (L / 2)) ^ (k + 1) *
            Real.exp ((((k : ℝ) + 1) * (L + 1) / 2) * r) := by
          rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hmain_bound : 4 * Real.exp (2 * r) * (8 * M_real) ≤
      convFourierConst L M_A M_q N k * Real.exp (convFourierRate L k * r) *
        δ ^ (1 / ((k : ℝ) + 2)) := by
    dsimp only [M_real, Bh]
    have hV_nn : 0 ≤ convVolConst L := (convVolConst_pos L).le
    have hL_nn : 0 ≤ convLinConst L M_A M_q N k := convLinConst_nonneg hMA hMq N k
    have hδ_nn : 0 ≤ δ ^ (1 / ((k : ℝ) + 2)) := Real.rpow_nonneg hδ.le _
    calc 4 * Real.exp (2 * r) *
          (8 * (convLinConst L M_A M_q N k * B ^ (k + 1) * δ ^ (1 / ((k : ℝ) + 2)) *
            (3 * convVolConst L * Real.exp L)))
        = 96 * convLinConst L M_A M_q N k * convVolConst L * Real.exp L *
            δ ^ (1 / ((k : ℝ) + 2)) * Real.exp (2 * r) * B ^ (k + 1) := by ring
      _ ≤ 96 * convLinConst L M_A M_q N k * convVolConst L * Real.exp L *
            δ ^ (1 / ((k : ℝ) + 2)) * Real.exp (2 * r) *
            ((2 * convVolConst L * Real.exp (L / 2)) ^ (k + 1) *
              Real.exp ((((k : ℝ) + 1) * (L + 1) / 2) * r)) :=
          mul_le_mul_of_nonneg_left hB_pow (by positivity)
      _ = convFourierConst L M_A M_q N k *
            (Real.exp ((((k : ℝ) + 1) * (L + 1) / 2) * r) * Real.exp (2 * r)) *
            δ ^ (1 / ((k : ℝ) + 2)) := by unfold convFourierConst; ring
      _ = convFourierConst L M_A M_q N k * Real.exp (convFourierRate L k * r) *
            δ ^ (1 / ((k : ℝ) + 2)) := by
          rw [← Real.exp_add]; unfold convFourierRate; congr 3; ring
  have hkfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk1fac_ge1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (k + 1)
  constructor
  · intro j
    have hscale : (∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (V x j : ℂ)) =
        (k.factorial : ℂ) * ∫ x in boxSetND b3 L,
          Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * ((A k x j - B_vec k x j : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      dsimp only [V]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      push_cast; ring
    have h1 := hV_bd j
    rw [hscale, norm_mul, Complex.norm_natCast] at h1
    have hdiv : ‖∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * ((A k x j - B_vec k x j : ℝ) : ℂ)‖ ≤
        4 * (8 * M_real) := by
      have hnn := norm_nonneg (∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * ((A k x j - B_vec k x j : ℝ) : ℂ))
      nlinarith
    have h2 : 4 * (8 * M_real) ≤ 4 * Real.exp (2 * r) * (8 * M_real) := by
      have he1 : (1 : ℝ) ≤ Real.exp (2 * r) := Real.one_le_exp (by positivity)
      nlinarith
    exact (hdiv.trans h2).trans hmain_bound
  · have hscale : (∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (Q x : ℂ)) =
        ((k + 1).factorial : ℂ) * ∫ x in boxSetND b3 L,
          Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * ((q (k + 1) x - p (k + 1) x : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      dsimp only [Q]; push_cast; ring
    rw [hscale, norm_mul, Complex.norm_natCast] at hQ_bd
    have hdiv : ‖∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * ((q (k + 1) x - p (k + 1) x : ℝ) : ℂ)‖ ≤
        (1 + 2 * r) * (8 * M_real) := by
      have hnn := norm_nonneg (∫ x in boxSetND b3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * ((q (k + 1) x - p (k + 1) x : ℝ) : ℂ))
      nlinarith
    have h2 : (1 + 2 * r) * (8 * M_real) ≤ 4 * Real.exp (2 * r) * (8 * M_real) := by
      have he : 1 + 2 * r ≤ Real.exp (2 * r) := by linarith [Real.add_one_le_exp (2 * r)]
      have he4 : 1 + 2 * r ≤ 4 * Real.exp (2 * r) := by linarith [Real.exp_pos (2 * r)]
      exact mul_le_mul_of_nonneg_right he4 (by positivity)
    exact (hdiv.trans h2).trans hmain_bound

end ComplexHarmonicFourierRecovery3D

/-! ### Section 5: Sharp Single-Logarithmic `H⁻¹(Q_L)` Stability, Simultaneous Uniqueness, &
Concrete Non-Vacuous Witness -/

section SharpLogStabilityAndUniqueness3D

/-- Euler's formula in `ℂ` for `sin θ` as a sum of two unit-modulus-scaled exponentials. -/
private lemma real_sin_eq_sum_exp (θ : ℝ) :
    (Real.sin θ : ℂ) =
      (1 / (2 * Complex.I)) * Complex.exp (Complex.I * (θ : ℂ)) +
      (-(1 / (2 * Complex.I))) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I]
    push_cast; rfl
  have h2 : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [h1, h2]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]
  ring

/-- Conversion from exponential-Fourier bounds on `Q_L` to low-mode Dirichlet-sine coefficient
bounds: if `‖∫_{Q_L} e^{i ⟪ξ, x⟫} W(x) dx‖ ≤ C_F * exp(c_F * ‖ξ‖) * ε_F` for all `ξ : R3`,
then for every `n : Fin 3 → ℕ` with `∀ j, n j < M`:
`|dirSineCoeff L W n| ≤ √(2/L)³ * C_F * exp(c_F * (2 π / L) * M) * ε_F`. -/
lemma abs_dirSineCoeff_le_of_fourier_bound
    {L C_F c_F ε_F : ℝ} (hL : 0 < L) (hCF : 0 ≤ C_F) (hcF : 0 ≤ c_F) (hε : 0 ≤ ε_F)
    {W : R3 → ℝ} (hW : Continuous W)
    (hF : ∀ ξ : R3,
      ‖∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (W x : ℂ)‖ ≤
        C_F * Real.exp (c_F * ‖ξ‖) * ε_F)
    (M : ℕ) {n : Fin 3 → ℕ} (hn : ∀ j : Fin 3, n j < M) :
    |dirSineCoeff L W n| ≤
      Real.sqrt (2 / L) ^ 3 * C_F * Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) * ε_F := by
  let sgn (b : Bool) : ℝ := if b then -1 else 1
  let ω (j : Fin 3) : ℝ := ((n j : ℝ) + 1) * Real.pi / L
  let α (j : Fin 3) : ℝ := ((n j : ℝ) + 1) * Real.pi / 2
  let c1 (j : Fin 3) (b : Bool) : ℂ :=
    ((sgn b : ℂ) / (2 * Complex.I)) * Complex.exp (Complex.I * ((sgn b * α j : ℝ) : ℂ))
  have hc1_norm : ∀ (j : Fin 3) (b : Bool), ‖c1 j b‖ = 1 / 2 := fun j b => by
    dsimp only [c1, sgn]
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    cases b <;> simp
  have hsin_j : ∀ (j : Fin 3) (x : R3),
      (Real.sin (((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L) : ℂ) =
        ∑ b : Bool, c1 j b * Complex.exp (Complex.I * ((sgn b * ω j * x j : ℝ) : ℂ)) := by
    intro j x
    have harg : ((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L = ω j * x j + α j := by
      dsimp only [ω, α]; field_simp [hL.ne']
    rw [harg, real_sin_eq_sum_exp, Fintype.sum_bool]
    dsimp only [c1, sgn]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hneg : -((ω j * x j + α j : ℝ)) = (-1) * ω j * x j + (-1) * α j := by ring
    have hpos : ω j * x j + α j = 1 * ω j * x j + 1 * α j := by ring
    rw [hneg]
    conv_lhs => arg 1; arg 2; rw [hpos]
    have hexp_s : ∀ (u v : ℝ),
        Complex.exp (Complex.I * ((u + v : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (v : ℂ)) * Complex.exp (Complex.I * (u : ℂ)) := fun u v => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_s, hexp_s]
    push_cast; ring
  let ξvec (b0 b1 b2 : Bool) : R3 :=
    WithLp.toLp 2 ![sgn b0 * ω 0, sgn b1 * ω 1, sgn b2 * ω 2]
  have hξ_norm : ∀ b0 b1 b2 : Bool, ‖ξvec b0 b1 b2‖ ≤ (2 * Real.pi / L) * (M : ℝ) := by
    intro b0 b1 b2
    have hs2 : ∀ b : Bool, (sgn b) ^ 2 = 1 := fun b => by cases b <;> norm_num [sgn]
    have hω_le : ∀ j : Fin 3, ω j ≤ (Real.pi / L) * (M : ℝ) := fun j => by
      dsimp only [ω]
      have hnj : (n j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (hn j)
      have hpiL : 0 ≤ Real.pi / L := by positivity
      calc ((n j : ℝ) + 1) * Real.pi / L
          = (Real.pi / L) * ((n j : ℝ) + 1) := by ring
        _ ≤ (Real.pi / L) * (M : ℝ) := mul_le_mul_of_nonneg_left hnj hpiL
    have hsq : ‖ξvec b0 b1 b2‖ ^ 2 ≤ ((2 * Real.pi / L) * (M : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hx0 : ξvec b0 b1 b2 0 = sgn b0 * ω 0 := rfl
      have hx1 : ξvec b0 b1 b2 1 = sgn b1 * ω 1 := rfl
      have hx2 : ξvec b0 b1 b2 2 = sgn b2 * ω 2 := rfl
      rw [hx0, hx1, hx2]
      simp only [Real.norm_eq_abs, sq_abs, mul_pow, hs2, one_mul]
      have h0 : ω 0 ^ 2 ≤ ((Real.pi / L) * (M : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [ω]; positivity) (hω_le 0) 2
      have h1 : ω 1 ^ 2 ≤ ((Real.pi / L) * (M : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [ω]; positivity) (hω_le 1) 2
      have h2 : ω 2 ^ 2 ≤ ((Real.pi / L) * (M : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [ω]; positivity) (hω_le 2) 2
      have h34 : 3 * ((Real.pi / L) * (M : ℝ)) ^ 2 ≤ ((2 * Real.pi / L) * (M : ℝ)) ^ 2 := by
        have : ((2 * Real.pi / L) * (M : ℝ)) ^ 2 = 4 * ((Real.pi / L) * (M : ℝ)) ^ 2 := by ring
        rw [this]; nlinarith [sq_nonneg ((Real.pi / L) * (M : ℝ))]
      linarith
    nlinarith [norm_nonneg (ξvec b0 b1 b2),
      (by positivity : 0 ≤ (2 * Real.pi / L) * (M : ℝ))]
  have hpt : ∀ x : R3, ((W x * dirSine3D L n x : ℝ) : ℂ) =
      (Real.sqrt (2 / L) ^ 3 : ℂ) *
        ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
          (c1 0 b0 * c1 1 b1 * c1 2 b2) *
            (Complex.exp (Complex.I * (⟪ξvec b0 b1 b2, x⟫_ℝ : ℂ)) * (W x : ℂ)) := fun x => by
    unfold dirSine3D dirSine1D
    have hsw : ∀ j : Fin 3,
        Real.pi * ((n j : ℝ) + 1) * (x j + L / 2) / L =
          ((n j : ℝ) + 1) * Real.pi * (x j + L / 2) / L := fun _ => by ring
    simp_rw [hsw]
    simp only [Complex.ofReal_mul]
    rw [hsin_j 0 x, hsin_j 1 x, hsin_j 2 x]
    simp only [Finset.sum_mul, Finset.mul_sum]
    have hinner : ∀ b0 b1 b2 : Bool,
        ⟪ξvec b0 b1 b2, x⟫_ℝ =
          sgn b0 * ω 0 * x 0 + sgn b1 * ω 1 * x 1 + sgn b2 * ω 2 * x 2 := fun b0 b1 b2 => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [ξvec]; ring
    have hexp3 : ∀ b0 b1 b2 : Bool,
        Complex.exp (Complex.I * (⟪ξvec b0 b1 b2, x⟫_ℝ : ℂ)) =
          Complex.exp (Complex.I * ((sgn b0 * ω 0 * x 0 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((sgn b1 * ω 1 * x 1 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((sgn b2 * ω 2 * x 2 : ℝ) : ℂ)) := fun b0 b1 b2 => by
      rw [← Complex.exp_add, ← Complex.exp_add, hinner]
      congr 1; push_cast; ring
    simp_rw [hexp3]
    simp only [Fintype.sum_bool]
    ring
  have hint_term : ∀ b0 b1 b2 : Bool,
      IntegrableOn (fun x : R3 =>
        (c1 0 b0 * c1 1 b1 * c1 2 b2) *
          (Complex.exp (Complex.I * (⟪ξvec b0 b1 b2, x⟫_ℝ : ℂ)) * (W x : ℂ)))
        (boxSetND b3 L) volume := fun b0 b1 b2 => by
    refine integrableOn_boxSetND_of_continuousC b3 L ?_
    have hexp_c : Continuous (fun x : R3 =>
        Complex.exp (Complex.I * (⟪ξvec b0 b1 b2, x⟫_ℝ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (innerSL ℝ (ξvec b0 b1 b2)).continuous))
    exact continuous_const.mul (hexp_c.mul (Complex.continuous_ofReal.comp hW))
  have hcoeff_C : ((dirSineCoeff L W n : ℝ) : ℂ) =
      (Real.sqrt (2 / L) ^ 3 : ℂ) *
        ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
          (c1 0 b0 * c1 1 b1 * c1 2 b2) *
            (∫ x in boxSetND b3 L,
              Complex.exp (Complex.I * (⟪ξvec b0 b1 b2, x⟫_ℝ : ℂ)) * (W x : ℂ)) := by
    unfold dirSineCoeff
    have hofR : ((∫ x in boxSetND b3 L, W x * dirSine3D L n x : ℝ) : ℂ) =
        ∫ x in boxSetND b3 L, ((W x * dirSine3D L n x : ℝ) : ℂ) :=
      (integral_ofReal (f := fun x : R3 => W x * dirSine3D L n x)).symm
    rw [hofR, setIntegral_congr_fun (measurableSet_boxSetND b3 L) (fun x _ => hpt x),
      integral_const_mul]
    congr 1
    rw [sl_integral_finset_sum Finset.univ (fun b0 _ =>
      sl_integrable_finset_sum Finset.univ fun b1 _ =>
        sl_integrable_finset_sum Finset.univ fun b2 _ => hint_term b0 b1 b2)]
    refine Finset.sum_congr rfl fun b0 _ => ?_
    rw [sl_integral_finset_sum Finset.univ (fun b1 _ =>
      sl_integrable_finset_sum Finset.univ fun b2 _ => hint_term b0 b1 b2)]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [sl_integral_finset_sum Finset.univ (fun b2 _ => hint_term b0 b1 b2)]
    refine Finset.sum_congr rfl fun b2 _ => integral_const_mul _ _
  have hnorm_eq : |dirSineCoeff L W n| = ‖((dirSineCoeff L W n : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hcoeff_C, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsum_bd : ‖∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        (c1 0 b0 * c1 1 b1 * c1 2 b2) *
          (∫ x in boxSetND b3 L,
            Complex.exp (Complex.I * (⟪ξvec b0 b1 b2, x⟫_ℝ : ℂ)) * (W x : ℂ))‖ ≤
      C_F * Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) * ε_F := by
    have hterm : ∀ b0 b1 b2 : Bool,
        ‖(c1 0 b0 * c1 1 b1 * c1 2 b2) *
          (∫ x in boxSetND b3 L,
            Complex.exp (Complex.I * (⟪ξvec b0 b1 b2, x⟫_ℝ : ℂ)) * (W x : ℂ))‖ ≤
          (1 / 8 : ℝ) * (C_F * Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) * ε_F) := by
      intro b0 b1 b2
      rw [norm_mul, norm_mul, norm_mul, hc1_norm 0 b0, hc1_norm 1 b1, hc1_norm 2 b2]
      have h1 := hF (ξvec b0 b1 b2)
      have hexp : Real.exp (c_F * ‖ξvec b0 b1 b2‖) ≤
          Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have h := mul_le_mul_of_nonneg_left (hξ_norm b0 b1 b2) hcF
        linarith
      have h2 : C_F * Real.exp (c_F * ‖ξvec b0 b1 b2‖) * ε_F ≤
          C_F * Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) * ε_F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hCF) hε
      calc (1 / 2 : ℝ) * (1 / 2) * (1 / 2) *
            ‖∫ x in boxSetND b3 L,
              Complex.exp (Complex.I * (⟪ξvec b0 b1 b2, x⟫_ℝ : ℂ)) * (W x : ℂ)‖
          = (1 / 8 : ℝ) * ‖∫ x in boxSetND b3 L,
              Complex.exp (Complex.I * (⟪ξvec b0 b1 b2, x⟫_ℝ : ℂ)) * (W x : ℂ)‖ := by ring
        _ ≤ (1 / 8 : ℝ) * (C_F * Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) * ε_F) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
    calc _ ≤ ∑ b0 : Bool, ‖∑ b1 : Bool, ∑ b2 : Bool,
            (c1 0 b0 * c1 1 b1 * c1 2 b2) *
              (∫ x in boxSetND b3 L,
                Complex.exp (Complex.I * (⟪ξvec b0 b1 b2, x⟫_ℝ : ℂ)) * (W x : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
            (1 / 8 : ℝ) * (C_F * Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) * ε_F) := by
          refine Finset.sum_le_sum fun b0 _ => (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun b1 _ => (norm_sum_le _ _).trans ?_
          exact Finset.sum_le_sum fun b2 _ => hterm b0 b1 b2
      _ = C_F * Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) * ε_F := by simp; ring
  calc Real.sqrt (2 / L) ^ 3 * ‖∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, _‖
      ≤ Real.sqrt (2 / L) ^ 3 * (C_F * Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) * ε_F) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = _ := by ring

/-- Elementary exponential tail inequality `t ^ 3 * exp (-t) ≤ 6` for all `0 ≤ t`. -/
private lemma cube_mul_exp_neg_le_six {t : ℝ} (ht : 0 ≤ t) :
    t ^ 3 * Real.exp (-t) ≤ 6 := by
  have hsum := Real.sum_le_exp_of_nonneg ht 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  norm_num [Nat.factorial] at hsum
  have hcube : t ^ 3 / 6 ≤ Real.exp t := by nlinarith [sq_nonneg t]
  rw [Real.exp_neg]
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have h1 : t ^ 3 ≤ 6 * Real.exp t := by linarith
  calc t ^ 3 * (Real.exp t)⁻¹ ≤ (6 * Real.exp t) * (Real.exp t)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hexp_pos.le)
    _ = 6 := by field_simp [hexp_pos.ne']

/-- **Sharp Single-Logarithmic `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)` Stability From Exponential-Fourier
Bounds:**
Valid for ALL `0 < δ ≤ 1 / 3` with zero threshold assumption on `δ`! -/
lemma abs_boxIntegral_le_log_of_fourier_bound
    {L M_W C_F c_F δ : ℝ} (hL : 0 < L) (hMW : 0 ≤ M_W) (hCF : 0 ≤ C_F) (hcF : 0 < c_F)
    (hδ : 0 < δ) (hδ3 : δ ≤ 1 / 3) (k : ℕ)
    {W : R3 → ℝ} (hW : Continuous W) (hW_b : ∀ x ∈ closedBox3 L, |W x| ≤ M_W)
    (hF : ∀ ξ : R3,
      ‖∫ x in boxSetND b3 L, Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (W x : ℂ)‖ ≤
        C_F * Real.exp (c_F * ‖ξ‖) * δ ^ (1 / ((k : ℝ) + 2)))
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    let α := c_F * (2 * Real.pi / L) + 1
    |∫ x in boxSetND b3 L, W x * φ x| ≤
      (Real.sqrt (2 / L) ^ 3 * C_F * (12 * ((k : ℝ) + 2) / α ^ 2) +
        (4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3)) *
        (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
  intro α
  have hα_gt1 : 1 < α := by
    dsimp only [α]; linarith [show 0 < c_F * (2 * Real.pi / L) by positivity]
  have hα_pos : 0 < α := lt_trans zero_lt_one hα_gt1
  have hinvδ_ge3 : 3 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by linarith)
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  set t : ℝ := Real.log (1 / δ) / (2 * ((k : ℝ) + 2))
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  set M : ℕ := Nat.floor (t / α)
  by_cases hM : 1 ≤ M
  · -- Case 1: `1 ≤ M`, apply `abs_boxIntegral_le_of_dirSineCoeff_bound`:
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM_le : (M : ℝ) ≤ t / α := Nat.floor_le (by positivity)
    have hM_gt : t / α < (M : ℝ) + 1 := Nat.lt_floor_add_one (t / α)
    set E_low : ℝ := Real.sqrt (2 / L) ^ 3 * C_F *
      Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) * δ ^ (1 / ((k : ℝ) + 2))
    have hE_nn : 0 ≤ E_low := by
      dsimp only [E_low]
      have h1 := Real.rpow_nonneg hδ.le (1 / ((k : ℝ) + 2))
      positivity
    have hlow : ∀ n : Fin 3 → ℕ, (∀ j : Fin 3, n j < M) → |dirSineCoeff L W n| ≤ E_low :=
      fun n hn => abs_dirSineCoeff_le_of_fourier_bound hL hCF hcF.le
        (Real.rpow_nonneg hδ.le _) hW hF M hn
    have hH1 := abs_boxIntegral_le_of_dirSineCoeff_bound hL hMW hE_nn hW hW_b M hM hlow hφ hφ_bdry
    -- Bound low-mode term `E_low * √(M³)`:
    have hδ_exp : δ ^ (1 / ((k : ℝ) + 2)) = Real.exp (-2 * t) := by
      rw [Real.rpow_def_of_pos hδ]
      congr 1
      have hlogδ : Real.log δ = -Real.log (1 / δ) := by
        rw [one_div, Real.log_inv, neg_neg]
      rw [hlogδ]; dsimp only [t]; field_simp [hk2_pos.ne']
    have hexp_decay : Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) * δ ^ (1 / ((k : ℝ) + 2)) ≤
        Real.exp (-t) := by
      rw [hδ_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : c_F * (2 * Real.pi / L) * (M : ℝ) ≤ α * (M : ℝ) := by
        dsimp only [α]; nlinarith
      have h2 : α * (M : ℝ) ≤ t := by
        have h := mul_le_mul_of_nonneg_left hM_le hα_pos.le
        rwa [mul_div_cancel₀ _ hα_pos.ne'] at h
      linarith
    have hsqrtM3 : Real.sqrt ((M : ℝ) ^ 3) ≤ (t / α) ^ 2 := by
      have h1 : (M : ℝ) ^ 3 ≤ ((M : ℝ) ^ 2) ^ 2 := by
        have : ((M : ℝ) ^ 2) ^ 2 = (M : ℝ) ^ 3 * (M : ℝ) := by ring
        rw [this]; nlinarith [pow_nonneg hM_pos.le 3]
      have h2 : Real.sqrt ((M : ℝ) ^ 3) ≤ (M : ℝ) ^ 2 :=
        (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (sq_nonneg _))
      exact h2.trans (pow_le_pow_left₀ hM_pos.le hM_le 2)
    have ht2_exp : (t / α) ^ 2 * Real.exp (-t) ≤
        (12 * ((k : ℝ) + 2) / α ^ 2) * (Real.log (1 / δ))⁻¹ := by
      have hcube := cube_mul_exp_neg_le_six ht_pos.le
      have ht2 : t ^ 2 * Real.exp (-t) ≤ 6 / t := by
        rw [le_div_iff₀ ht_pos]
        linarith
      have h6t : 6 / t = 12 * ((k : ℝ) + 2) * (Real.log (1 / δ))⁻¹ := by
        dsimp only [t]; field_simp [hlog_pos.ne', hk2_pos.ne']; ring
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hα_pos)]
      calc t ^ 2 * Real.exp (-t) ≤ 6 / t := ht2
        _ = 12 * ((k : ℝ) + 2) * (Real.log (1 / δ))⁻¹ := h6t
        _ = 12 * ((k : ℝ) + 2) / α ^ 2 * (Real.log (1 / δ))⁻¹ * α ^ 2 := by
            field_simp [hα_pos.ne']
    have hlow_final : E_low * Real.sqrt ((M : ℝ) ^ 3) ≤
        Real.sqrt (2 / L) ^ 3 * C_F * (12 * ((k : ℝ) + 2) / α ^ 2) * (Real.log (1 / δ))⁻¹ := by
      dsimp only [E_low]
      have hprod : (Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) * δ ^ (1 / ((k : ℝ) + 2))) *
          Real.sqrt ((M : ℝ) ^ 3) ≤ Real.exp (-t) * (t / α) ^ 2 :=
        mul_le_mul hexp_decay hsqrtM3 (Real.sqrt_nonneg _) (Real.exp_pos _).le
      calc Real.sqrt (2 / L) ^ 3 * C_F * Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) *
            δ ^ (1 / ((k : ℝ) + 2)) * Real.sqrt ((M : ℝ) ^ 3)
          = Real.sqrt (2 / L) ^ 3 * C_F *
              ((Real.exp (c_F * (2 * Real.pi / L) * (M : ℝ)) * δ ^ (1 / ((k : ℝ) + 2))) *
                Real.sqrt ((M : ℝ) ^ 3)) := by ring
        _ ≤ Real.sqrt (2 / L) ^ 3 * C_F * (Real.exp (-t) * (t / α) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = Real.sqrt (2 / L) ^ 3 * C_F * ((t / α) ^ 2 * Real.exp (-t)) := by ring
        _ ≤ Real.sqrt (2 / L) ^ 3 * C_F *
              ((12 * ((k : ℝ) + 2) / α ^ 2) * (Real.log (1 / δ))⁻¹) :=
            mul_le_mul_of_nonneg_left ht2_exp (by positivity)
        _ = _ := by ring
    -- Bound high-mode term `(L / (π * M)) * M_W * √(L³)`:
    have hinvM : (M : ℝ)⁻¹ ≤ 4 * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ := by
      have h2M : t / α ≤ 2 * (M : ℝ) := by linarith
      have hM_ge : Real.log (1 / δ) / (4 * ((k : ℝ) + 2) * α) ≤ (M : ℝ) := by
        have heq : t / (2 * α) = Real.log (1 / δ) / (4 * ((k : ℝ) + 2) * α) := by
          dsimp only [t]; field_simp [hk2_pos.ne', hα_pos.ne']; ring
        rw [← heq, div_le_iff₀ (by positivity)]
        have h := mul_le_mul_of_nonneg_left h2M hα_pos.le
        rw [mul_div_cancel₀ _ hα_pos.ne'] at h
        linarith
      have hinv := inv_anti₀ (by positivity : 0 < Real.log (1 / δ) / (4 * ((k : ℝ) + 2) * α)) hM_ge
      refine hinv.trans_eq ?_
      field_simp [hlog_pos.ne', hk2_pos.ne', hα_pos.ne']
    have hhigh_final : (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3) ≤
        (4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3) *
          (Real.log (1 / δ))⁻¹ := by
      have h1 : L / (Real.pi * (M : ℝ)) ≤
          (4 * L / Real.pi) * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ := by
        rw [show L / (Real.pi * (M : ℝ)) = (L / Real.pi) * (M : ℝ)⁻¹ by ring]
        calc (L / Real.pi) * (M : ℝ)⁻¹
            ≤ (L / Real.pi) * (4 * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹) :=
              mul_le_mul_of_nonneg_left hinvM (by positivity)
          _ = _ := by ring
      have h2 : (4 * L / Real.pi) * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ ≤
          (4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ := by
        have hpos : 0 ≤ 2 * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ := by positivity
        linarith
      calc (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3)
          ≤ ((4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹) *
              M_W * Real.sqrt (L ^ 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (h1.trans h2) hMW) (Real.sqrt_nonneg _)
        _ = _ := by ring
    refine hH1.trans ?_
    have hsum : E_low * Real.sqrt ((M : ℝ) ^ 3) +
        (L / (Real.pi * (M : ℝ))) * M_W * Real.sqrt (L ^ 3) ≤
        (Real.sqrt (2 / L) ^ 3 * C_F * (12 * ((k : ℝ) + 2) / α ^ 2) +
          (4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3)) *
          (Real.log (1 / δ))⁻¹ := by linarith
    exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
  · -- Case 2: `M = 0`, so `t / α < 1`, i.e., `1 < 2 * (k + 2) * α * (log (1 / δ))⁻¹`:
    have hM0 : M = 0 := by omega
    have hlt1 : t / α < 1 := by
      have h := Nat.lt_floor_add_one (t / α)
      have h0 : (M : ℝ) = 0 := by exact_mod_cast hM0
      dsimp only [M] at h0
      linarith
    have hone_le : 1 ≤ 2 * ((k : ℝ) + 2) * α * (Real.log (1 / δ))⁻¹ := by
      have h1 : t < α := (div_lt_one hα_pos).mp hlt1
      have h2 : Real.log (1 / δ) < 2 * ((k : ℝ) + 2) * α := by
        dsimp only [t] at h1
        have h' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 2))).mp h1
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2.le (inv_nonneg.mpr hlog_pos.le)
      rwa [mul_inv_cancel₀ hlog_pos.ne'] at h3
    -- Direct `L²` Cauchy-Schwarz bound `|∫_{Q_L} W φ| ≤ M_W * √(L³) * ‖embH1 φ‖`:
    have hW_int : ∫ x in boxSetND b3 L, W x * φ x =
        ⟪(memLp_two_μBox3_of_continuous L hW).toLp W, h1ValLp L (embH1 L hL φ hφ)⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_μBox3_of_continuous L hW).coeFn_toLp,
        h1ValLp_embH1_coeFn L hL φ hφ] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    have hval_le : ‖h1ValLp L (embH1 L hL φ hφ)‖ ≤ ‖embH1 L hL φ hφ‖ := by
      have hsq := h1_norm_sq_eq L (embH1 L hL φ hφ)
      simp only [h1ValNormSq, h1GradNormSq] at hsq
      nlinarith [norm_nonneg (h1ValLp L (embH1 L hL φ hφ)), norm_nonneg (embH1 L hL φ hφ),
        sq_nonneg ‖h1GradLp L (embH1 L hL φ hφ)‖]
    have htriv : |∫ x in boxSetND b3 L, W x * φ x| ≤
        M_W * Real.sqrt (L ^ 3) * ‖embH1 L hL φ hφ‖ := by
      rw [hW_int]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (norm_toLp_continuous_le hL hMW hW hW_b) hval_le (norm_nonneg _)
          (mul_nonneg hMW (Real.sqrt_nonneg _)))
    have hcoeff : M_W * Real.sqrt (L ^ 3) ≤
        (Real.sqrt (2 / L) ^ 3 * C_F * (12 * ((k : ℝ) + 2) / α ^ 2) +
          (4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3)) *
          (Real.log (1 / δ))⁻¹ := by
      have h1 : M_W * Real.sqrt (L ^ 3) ≤
          2 * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3) * (Real.log (1 / δ))⁻¹ := by
        have h := mul_le_mul_of_nonneg_right hone_le (mul_nonneg hMW (Real.sqrt_nonneg (L ^ 3)))
        linarith
      have h2 : 0 ≤ Real.sqrt (2 / L) ^ 3 * C_F * (12 * ((k : ℝ) + 2) / α ^ 2) *
          (Real.log (1 / δ))⁻¹ := by positivity
      have h3 : 0 ≤ (4 * L / Real.pi) * ((k : ℝ) + 2) * α * M_W * Real.sqrt (L ^ 3) *
          (Real.log (1 / δ))⁻¹ := by positivity
      linarith
    exact htriv.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

/-- Unified explicit sharp single-logarithmic `H⁻¹(Q_L)` stability constant for BOTH
`(A_k - B_k)_j` (`j : Fin 3`) and `q_{k+1} - p_{k+1}`. -/
noncomputable def convLogStabConst (L M_A M_q : ℝ) (N k : ℕ) : ℝ :=
  let α := convFourierRate L k * (2 * Real.pi / L) + 1
  Real.sqrt (2 / L) ^ 3 * convFourierConst L M_A M_q N k * (12 * ((k : ℝ) + 2) / α ^ 2) +
    (4 * L / Real.pi + 2) * ((k : ℝ) + 2) * α * (2 * (M_A + M_q)) * Real.sqrt (L ^ 3)

lemma convLogStabConst_pos {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (N k : ℕ) : 0 < convLogStabConst L M_A M_q N k := by
  unfold convLogStabConst
  dsimp only
  have hR_pos : 0 < convFourierRate L k := convFourierRate_pos hL k
  have hα_pos : 0 < convFourierRate L k * (2 * Real.pi / L) + 1 := by positivity
  have hF_pos : 0 < convFourierConst L M_A M_q N k := by
    unfold convFourierConst convLinConst
    have hRad := convSchrodRadius_pos (L := L) hMA hMq N
    have hRem := convRemConst_nonneg (L := L) hMA hMq N k
    have hV := convVolConst_pos L
    have hpos1 : 0 < (convSchrodRadius L M_A M_q N)⁻¹ ^ (k + 1) +
        convRemConst L M_A M_q N k * convSchrodRadius L M_A M_q N := by positivity
    positivity
  have h1 : 0 < Real.sqrt (2 / L) ^ 3 * convFourierConst L M_A M_q N k *
      (12 * ((k : ℝ) + 2) / (convFourierRate L k * (2 * Real.pi / L) + 1) ^ 2) := by positivity
  have h2 : 0 ≤ (4 * L / Real.pi + 2) * ((k : ℝ) + 2) *
      (convFourierRate L k * (2 * Real.pi / L) + 1) * (2 * (M_A + M_q)) *
      Real.sqrt (L ^ 3) := by positivity
  linarith

/-- **HEADLINE THEOREM 1 — Sharp Single-Logarithmic `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)` Stability for
3D Nonlinear Magnetic / Convection-Reaction Schrödinger Calderón (ZERO Gauge Ambiguity, ZERO
`C¹`/`div A_k = 0`/Boundary-Vanishing Assumption, ZERO CGOs!):**
For any `0 < δ ≤ 1/3`, `k ∈ Finset.Icc 1 N`, and continuous bounded `(A, q), (B, p)` agreeing
on `closedBox3 L` at all lower orders `1 ≤ j < k`, if the realizable weak DtN pairings satisfy
`|Λ_{A,q}(g, embH1 h) - Λ_{B,p}(g, embH1 h)| ≤ δ * ‖embH1 h‖`, then for EVERY `C¹` test function
`φ` vanishing on `∂Q_L`, ALL 3 Cartesian components `(A_k - B_k)_j` (`j : Fin 3`) AND the
reaction potential difference `q_{k+1} - p_{k+1}` satisfy:
- `|∫_{Q_L} (A_k x j - B_k x j) φ x dx| ≤ convLogStabConst ... * (log(1/δ))⁻¹ * ‖embH1 φ‖`,
- `|∫_{Q_L} (q_{k+1} x - p_{k+1} x) φ x dx| ≤ convLogStabConst ... * (log(1/δ))⁻¹ * ‖embH1 φ‖`. -/
theorem nonlinear_convection_schrodinger_log_Hminus1_stability_3D
    {L M_A M_q δ : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (hδ : 0 < δ) (hδ3 : δ ≤ 1 / 3) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    {A B_vec : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x)
    (heqq : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h),
      |weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    (∀ j : Fin 3,
      |∫ x in boxSetND b3 L, (A k x j - B_vec k x j) * φ x| ≤
        convLogStabConst L M_A M_q N k * (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖) ∧
    |∫ x in boxSetND b3 L, (q (k + 1) x - p (k + 1) x) * φ x| ≤
      convLogStabConst L M_A M_q N k * (Real.log (1 / δ))⁻¹ * ‖embH1 L hL φ hφ‖ := by
  have hδ1 : δ ≤ 1 := by linarith
  have hF_all : ∀ ξ : R3,
      (∀ j : Fin 3,
        ‖∫ x in boxSetND b3 L,
            Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * ((A k x j - B_vec k x j : ℝ) : ℂ)‖ ≤
          convFourierConst L M_A M_q N k * Real.exp (convFourierRate L k * ‖ξ‖) *
            δ ^ (1 / ((k : ℝ) + 2))) ∧
      ‖∫ x in boxSetND b3 L,
          Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * ((q (k + 1) x - p (k + 1) x : ℝ) : ℂ)‖ ≤
        convFourierConst L M_A M_q N k * Real.exp (convFourierRate L k * ‖ξ‖) *
          δ ^ (1 / ((k : ℝ) + 2)) := fun ξ =>
    convSchrod_fourier_bound_3D hL hMA hMq hδ hδ1 N hk
      hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN ξ
  have hCF_nn : 0 ≤ convFourierConst L M_A M_q N k := convFourierConst_nonneg hMA hMq N k
  have hcF_pos : 0 < convFourierRate L k := convFourierRate_pos hL k
  constructor
  · intro j
    have hWj_c : Continuous (fun x => A k x j - B_vec k x j) := by
      have heval : Continuous (fun v : R3 => v j) := EuclideanSpace.proj j |>.continuous
      exact (heval.comp (hA_c k hk)).sub (heval.comp (hB_c k hk))
    have hWj_b : ∀ x ∈ closedBox3 L, |A k x j - B_vec k x j| ≤ 2 * (M_A + M_q) := fun x hx => by
      have h1 : |A k x j| ≤ M_A := by
        have hle := PiLp.norm_apply_le (A k x) j
        rw [Real.norm_eq_abs] at hle
        exact hle.trans (hA_b k hk x hx)
      have h2 : |B_vec k x j| ≤ M_A := by
        have hle := PiLp.norm_apply_le (B_vec k x) j
        rw [Real.norm_eq_abs] at hle
        exact hle.trans (hB_b k hk x hx)
      exact (abs_sub _ _).trans (by linarith)
    exact abs_boxIntegral_le_log_of_fourier_bound hL (by positivity) hCF_nn hcF_pos
      hδ hδ3 k hWj_c hWj_b (fun ξ => (hF_all ξ).1 j) hφ hφ_bdry
  · have hWq_c : Continuous (fun x => q (k + 1) x - p (k + 1) x) :=
      (hq_c k hk).sub (hp_c k hk)
    have hWq_b : ∀ x ∈ closedBox3 L, |q (k + 1) x - p (k + 1) x| ≤ 2 * (M_A + M_q) := fun x hx =>
      (abs_sub _ _).trans (by linarith [hq_b k hk x hx, hp_b k hk x hx])
    exact abs_boxIntegral_le_log_of_fourier_bound hL (by positivity) hCF_nn hcF_pos
      hδ hδ3 k hWq_c hWq_b (fun ξ => (hF_all ξ).2) hφ hφ_bdry

/-- Helper: if a continuous function `W : R3 → ℝ` satisfies `dirSineCoeff L W n = 0` for all
`n : Fin 3 → ℕ`, then `W x = 0` for every `x ∈ closedBox3 L`. -/
private lemma continuous_eq_zero_on_closedBox3_of_dirSineCoeff_zero
    {L : ℝ} (hL : 0 < L) {W : R3 → ℝ} (hW : Continuous W)
    (h0 : ∀ n : Fin 3 → ℕ, dirSineCoeff L W n = 0) :
    ∀ x ∈ closedBox3 L, W x = 0 := by
  have hint0 : ∫ x in boxSetND b3 L, W x ^ 2 = 0 := by
    have h := (dirSine3D_bessel hL hW).tsum_eq
    simp_rw [h0] at h
    simpa using h.symm
  -- Step 1: `W x = 0` on the open cube `U := {x : R3 | ∀ j : Fin 3, |x j| < L / 2}`:
  let U : Set R3 := {x : R3 | ∀ j : Fin 3, |x j| < L / 2}
  have hU_open : IsOpen U := by
    have hrew : U = ⋂ j : Fin 3, {x : R3 | |x j| < L / 2} := by
      ext x; simp [U]
    rw [hrew]
    refine isOpen_iInter_of_finite fun j => ?_
    exact isOpen_lt ((EuclideanSpace.proj j).continuous.abs) continuous_const
  have hU_sub : U ⊆ boxSetND b3 L := fun x hx j => by
    have h := abs_lt.mp (hx j)
    rw [sl_inner_b3 j]
    exact ⟨by linarith [h.1], h.2.le⟩
  have hW_U : ∀ x ∈ U, W x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < W x ^ 2 := sq_pos_of_ne_zero hne
    let V : Set R3 := U ∩ {y : R3 | W x ^ 2 / 2 < W y ^ 2}
    have hV_open : IsOpen V :=
      hU_open.inter (isOpen_lt continuous_const (hW.pow 2))
    have hV_nonempty : V.Nonempty := ⟨x, hx, by change W x ^ 2 / 2 < W x ^ 2; linarith⟩
    have hV_sub : V ⊆ boxSetND b3 L := Set.inter_subset_left.trans hU_sub
    have hV_pos : 0 < volume V := hV_open.measure_pos volume hV_nonempty
    have hV_lt_top : volume V < ⊤ :=
      lt_of_le_of_lt (measure_mono (hV_sub.trans (boxSetND_subset_closedBox3 L)))
        (isCompact_closedBox3 L).measure_lt_top
    have hV_real_pos : 0 < (volume V).toReal :=
      ENNReal.toReal_pos hV_pos.ne' hV_lt_top.ne
    have hint_ge : (W x ^ 2 / 2) * (volume V).toReal ≤ ∫ y in boxSetND b3 L, W y ^ 2 := by
      have h1 : ∫ _y in V, (W x ^ 2 / 2) ≤ ∫ y in V, W y ^ 2 :=
        setIntegral_mono_on
          ((integrableOn_boxSetND_of_continuousR b3 L continuous_const).mono_set hV_sub)
          ((integrableOn_boxSetND_of_continuousR b3 L (hW.pow 2)).mono_set hV_sub)
          hV_open.measurableSet
          (fun y hy => hy.2.le)
      have h2 : ∫ y in V, W y ^ 2 ≤ ∫ y in boxSetND b3 L, W y ^ 2 :=
        setIntegral_mono_set
          (integrableOn_boxSetND_of_continuousR b3 L (hW.pow 2))
          (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall hV_sub)
      have h3 : ∫ _y in V, (W x ^ 2 / 2) = (W x ^ 2 / 2) * (volume V).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      linarith
    have hprod_pos : 0 < (W x ^ 2 / 2) * (volume V).toReal := by positivity
    linarith
  -- Step 2: radial contraction `(m / (m + 1)) • x ∈ U` → `x` for any `x ∈ closedBox3 L`:
  intro x hx
  obtain ⟨c, hc, rfl⟩ := hx
  set y := boxCoordEquiv b3 c
  have hy_coord : ∀ j : Fin 3, |y j| ≤ L / 2 := fun j => by
    have hcoord : y j = c j := by
      dsimp only [y]; rw [boxCoordEquiv_apply]
      have h1 : (b3.repr.symm (WithLp.toLp 2 c)) j =
          ⟪b3 j, b3.repr.symm (WithLp.toLp 2 c)⟫_ℝ := (sl_inner_b3 j _).symm
      rw [h1, ← b3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hcoord]
    have hmem := hc j (Set.mem_univ j)
    exact abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
  let seq : ℕ → R3 := fun m => ((m : ℝ) / ((m : ℝ) + 1)) • y
  have hseq_mem : ∀ m : ℕ, seq m ∈ U := fun m j => by
    dsimp only [seq]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hlt : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    calc ((m : ℝ) / ((m : ℝ) + 1)) * |y j|
        ≤ ((m : ℝ) / ((m : ℝ) + 1)) * (L / 2) :=
          mul_le_mul_of_nonneg_left (hy_coord j) (by positivity)
      _ < 1 * (L / 2) := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = L / 2 := one_mul _
  have hseq_lim : Tendsto seq atTop (nhds y) := by
    have hratio : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (nhds (1 : ℝ)) := by
      have hrew : (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) =
          fun m : ℕ => 1 - 1 / ((m : ℝ) + 1) := funext fun m => by
        have hne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [hrew]
      have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    simpa [seq] using hratio.smul (tendsto_const_nhds (x := y))
  have hW_lim : Tendsto (fun m => W (seq m)) atTop (nhds (W y)) :=
    (hW.tendsto y).comp hseq_lim
  have hW_zero : (fun m => W (seq m)) = fun _ => (0 : ℝ) :=
    funext fun m => hW_U (seq m) (hseq_mem m)
  rw [hW_zero] at hW_lim
  exact tendsto_nhds_unique hW_lim tendsto_const_nhds

/-- **HEADLINE THEOREM 2 — Simultaneous Inductive Uniqueness for ALL Convection/Magnetic Fields
`A_1, ..., A_N` (ALL 3 Components, ZERO Gauge Ambiguity!) AND ALL Reaction Potentials
`q_2, ..., q_{N+1}`:**
If two admissible nonlinear convection-reaction Schrödinger media `(A, q)` and `(B, p)` have
identical realizable weak DtN pairings `weakConvSchrodDtN`, then
`A k x = B k x ∧ q (k + 1) x = p (k + 1) x` for ALL `k ∈ Finset.Icc 1 N` and ALL
`x ∈ closedBox3 L`! -/
theorem nonlinear_convection_schrodinger_uniqueness_3D
    {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A B_vec : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_vec j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_vec j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hDtN_eq : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g)
      (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
      (h : R3 → ℝ) (hh : ContDiff ℝ 2 h),
      weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L,
      A k x = B_vec k x ∧ q (k + 1) x = p (k + 1) x := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have heqA : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B_vec j x := fun j hj1 hjk =>
      fun x hx => (ih j hjk
        (Finset.mem_Icc.mpr ⟨hj1, le_trans hjk.le (Finset.mem_Icc.mp hk).2⟩) x hx).1
    have heqq : ∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x :=
      fun j hj1 hjk =>
      fun x hx => (ih j hjk
        (Finset.mem_Icc.mpr ⟨hj1, le_trans hjk.le (Finset.mem_Icc.mp hk).2⟩) x hx).2
    -- Helper: if `|a| ≤ C * (log (1 / δ))⁻¹` for all `0 < δ ≤ 1/3`, then `a = 0`:
    have hzero_of_log : ∀ {a C : ℝ}, 0 ≤ C →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 3 → |a| ≤ C * (Real.log (1 / δ))⁻¹) → a = 0 := by
      intro a C hC hbd
      by_contra ha
      have ha_pos : 0 < |a| := abs_pos.mpr ha
      set t : ℝ := max 2 (2 * C / |a| + 1)
      set δ : ℝ := Real.exp (-t)
      have hδ_pos : 0 < δ := Real.exp_pos _
      have ht_ge2 : 2 ≤ t := le_max_left _ _
      have hδ3 : δ ≤ 1 / 3 := by
        dsimp only [δ]
        rw [Real.exp_neg]
        have h3 : (3 : ℝ) ≤ Real.exp t := by
          have h1 := Real.add_one_le_exp t
          linarith
        exact (inv_anti₀ (by norm_num) h3).trans_eq (by norm_num)
      have hlog : Real.log (1 / δ) = t := by
        dsimp only [δ]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
      have hle := hbd δ hδ_pos hδ3
      rw [hlog] at hle
      have ht_pos : 0 < t := by linarith
      have hmul : |a| * t ≤ C := by
        have h := mul_le_mul_of_nonneg_right hle ht_pos.le
        rwa [mul_assoc, inv_mul_cancel₀ ht_pos.ne', mul_one] at h
      have ht_big : 2 * C / |a| + 1 ≤ t := le_max_right _ _
      have hmul2 : 2 * C + |a| ≤ |a| * t := by
        have h := mul_le_mul_of_nonneg_left ht_big ha_pos.le
        have heq : |a| * (2 * C / |a| + 1) = 2 * C + |a| := by field_simp [ha_pos.ne']
        linarith
      linarith
    have hstab_δ : ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 3 → ∀ (n : Fin 3 → ℕ),
        (∀ j : Fin 3,
          |dirSineCoeff L (fun x => A k x j - B_vec k x j) n| ≤
            convLogStabConst L M_A M_q N k *
              ‖embH1 L hL (dirSine3D L n) ((dirSine3D_contDiff L n).of_le (by simp))‖ *
              (Real.log (1 / δ))⁻¹) ∧
        |dirSineCoeff L (fun x => q (k + 1) x - p (k + 1) x) n| ≤
          convLogStabConst L M_A M_q N k *
            ‖embH1 L hL (dirSine3D L n) ((dirSine3D_contDiff L n).of_le (by simp))‖ *
            (Real.log (1 / δ))⁻¹ := by
      intro δ hδ hδ3 n
      have hDtN_δ : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g)
          (hsm : harmLiftC1Norm hL g hg ≤ convSchrodRadius L M_A M_q N)
          (h : R3 → ℝ) (hh : ContDiff ℝ 2 h),
          |weakConvSchrodDtN hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num))) -
            weakConvSchrodDtN hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
              (embH1 L hL h (hh.of_le (by norm_num)))| ≤
            δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖ := fun g hg hsm h hh => by
        rw [hDtN_eq g hg hsm h hh, sub_self, abs_zero]
        exact mul_nonneg hδ.le (norm_nonneg _)
      have hst := nonlinear_convection_schrodinger_log_Hminus1_stability_3D hL hMA hMq hδ hδ3 N hk
        hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN_δ
        ((dirSine3D_contDiff L n).of_le (by simp)) (dirSine3D_vanishesBoxBdry hL n)
      refine ⟨fun j => ?_, ?_⟩
      · simpa only [dirSineCoeff, mul_assoc, mul_comm, mul_left_comm] using hst.1 j
      · simpa only [dirSineCoeff, mul_assoc, mul_comm, mul_left_comm] using hst.2
    have hAj_eq : ∀ j : Fin 3, ∀ x ∈ closedBox3 L, A k x j = B_vec k x j := by
      intro j
      have hWj_c : Continuous (fun x => A k x j - B_vec k x j) :=
        ((EuclideanSpace.proj j).continuous.comp (hA_c k hk)).sub
          ((EuclideanSpace.proj j).continuous.comp (hB_c k hk))
      have hcoeff0 : ∀ n : Fin 3 → ℕ, dirSineCoeff L (fun x => A k x j - B_vec k x j) n = 0 :=
        fun n => hzero_of_log
          (mul_nonneg (convLogStabConst_pos hL hMA hMq N k).le (norm_nonneg _))
          (fun δ hδ hδ3 => (hstab_δ δ hδ hδ3 n).1 j)
      intro x hx
      exact sub_eq_zero.mp
        (continuous_eq_zero_on_closedBox3_of_dirSineCoeff_zero hL hWj_c hcoeff0 x hx)
    have hq_eq : ∀ x ∈ closedBox3 L, q (k + 1) x = p (k + 1) x := by
      have hWq_c : Continuous (fun x => q (k + 1) x - p (k + 1) x) := (hq_c k hk).sub (hp_c k hk)
      have hcoeff0 : ∀ n : Fin 3 → ℕ, dirSineCoeff L (fun x => q (k + 1) x - p (k + 1) x) n = 0 :=
        fun n => hzero_of_log
          (mul_nonneg (convLogStabConst_pos hL hMA hMq N k).le (norm_nonneg _))
          (fun δ hδ hδ3 => (hstab_δ δ hδ hδ3 n).2)
      intro x hx
      exact sub_eq_zero.mp
        (continuous_eq_zero_on_closedBox3_of_dirSineCoeff_zero hL hWq_c hcoeff0 x hx)
    intro x hx
    exact ⟨by ext j; exact hAj_eq j x hx, hq_eq x hx⟩

/-- **HEADLINE THEOREM 3 — Concrete Non-Vacuous Witness for 3D Nonlinear Magnetic /
Convection-Reaction Schrödinger Stability & Uniqueness:**
Constructs explicit nontrivial constant-coefficient media `(A, q)` and `(B, p)` on `Q_1` (`N = 2`,
`M_A = 1`, `M_q = 1`) with non-vanishing boundary values (`A_1 = B_1 = (1/2, 1/3, 1/4) ≠ 0`,
`q_2 = p_2 = 1/2`, `A_2 = (1/4, -1/5, 1/6) ≠ 0 = B_2`, `q_3 = 1/3 ≠ 0 = p_3`), proving BOTH:
1. Non-vacuous satisfaction of all hypotheses of the stability theorem
   with strictly positive stability constants `0 < convLogStabConst 1 1 1 2 k` (`k = 1, 2`), AND
2. Genuine DtN separation: there exist admissible `g` (`harmLiftC1Norm ≤ convSchrodRadius 1 1 1 2`)
   and `h` (`ContDiff ℝ 2`) with `weakConvSchrodDtN(A, q) ≠ weakConvSchrodDtN(B, p)`! -/
theorem concrete_nonlinear_convection_schrodinger_stability_witness_3D :
    ∃ (A B_vec : ℕ → R3 → R3) (q p : ℕ → R3 → ℝ)
      (hA_c : ∀ j ∈ Finset.Icc 1 2, Continuous (A j))
      (hA_b : ∀ j ∈ Finset.Icc 1 2, ∀ x ∈ closedBox3 1, ‖A j x‖ ≤ (1 : ℝ))
      (hB_c : ∀ j ∈ Finset.Icc 1 2, Continuous (B_vec j))
      (hB_b : ∀ j ∈ Finset.Icc 1 2, ∀ x ∈ closedBox3 1, ‖B_vec j x‖ ≤ (1 : ℝ))
      (hq_c : ∀ j ∈ Finset.Icc 1 2, Continuous (q (j + 1)))
      (hq_b : ∀ j ∈ Finset.Icc 1 2, ∀ x ∈ closedBox3 1, |q (j + 1) x| ≤ (1 : ℝ))
      (hp_c : ∀ j ∈ Finset.Icc 1 2, Continuous (p (j + 1)))
      (hp_b : ∀ j ∈ Finset.Icc 1 2, ∀ x ∈ closedBox3 1, |p (j + 1) x| ≤ (1 : ℝ)),
      (∀ x ∈ closedBox3 1, A 1 x = B_vec 1 x ∧ A 1 x ≠ 0 ∧ q 2 x = p 2 x) ∧
      (A 2 0 ≠ B_vec 2 0 ∧ q 3 0 ≠ p 3 0) ∧
      (0 < convLogStabConst 1 1 1 2 1 ∧ 0 < convLogStabConst 1 1 1 2 2) ∧
      (∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g)
        (hsm : harmLiftC1Norm (L := 1) zero_lt_one g hg ≤ convSchrodRadius 1 1 1 2)
        (h : R3 → ℝ) (hh : ContDiff ℝ 2 h),
        weakConvSchrodDtN (L := 1) zero_lt_one zero_le_one zero_le_one 2 hA_c hA_b hq_c hq_b hg hsm
            (embH1 1 zero_lt_one h (hh.of_le (by norm_num))) ≠
          weakConvSchrodDtN (L := 1) zero_lt_one zero_le_one zero_le_one 2
            hB_c hB_b hp_c hp_b hg hsm
            (embH1 1 zero_lt_one h (hh.of_le (by norm_num)))) := by
  let v1 : R3 := WithLp.toLp 2 ![((1 : ℝ) / 2), ((1 : ℝ) / 3), ((1 : ℝ) / 4)]
  let v2 : R3 := WithLp.toLp 2 ![((1 : ℝ) / 4), (-((1 : ℝ) / 5)), ((1 : ℝ) / 6)]
  let A : ℕ → R3 → R3 := fun j _ => if j = 1 then v1 else v2
  let B_vec : ℕ → R3 → R3 := fun j _ => if j = 1 then v1 else 0
  let q : ℕ → R3 → ℝ := fun m _ => if m = 2 then (1 / 2 : ℝ) else (1 / 3 : ℝ)
  let p : ℕ → R3 → ℝ := fun m _ => if m = 2 then (1 / 2 : ℝ) else 0
  have hv1_norm : ‖v1‖ ≤ (1 : ℝ) := by
    have hsq : ‖v1‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [v1]; norm_num
    nlinarith [norm_nonneg v1]
  have hv2_norm : ‖v2‖ ≤ (1 : ℝ) := by
    have hsq : ‖v2‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [v2]; norm_num
    nlinarith [norm_nonneg v2]
  have hA_c : ∀ j ∈ Finset.Icc 1 2, Continuous (A j) := fun _ _ => continuous_const
  have hA_b : ∀ j ∈ Finset.Icc 1 2, ∀ x ∈ closedBox3 1, ‖A j x‖ ≤ (1 : ℝ) := fun j _ _ _ => by
    dsimp only [A]; split_ifs <;> [exact hv1_norm; exact hv2_norm]
  have hB_c : ∀ j ∈ Finset.Icc 1 2, Continuous (B_vec j) := fun _ _ => continuous_const
  have hB_b : ∀ j ∈ Finset.Icc 1 2, ∀ x ∈ closedBox3 1, ‖B_vec j x‖ ≤ (1 : ℝ) := fun j _ _ _ => by
    dsimp only [B_vec]; split_ifs
    · exact hv1_norm
    · rw [norm_zero]; exact zero_le_one
  have hq_c : ∀ j ∈ Finset.Icc 1 2, Continuous (q (j + 1)) := fun _ _ => continuous_const
  have hq_b : ∀ j ∈ Finset.Icc 1 2, ∀ x ∈ closedBox3 1, |q (j + 1) x| ≤ (1 : ℝ) := fun j _ _ _ => by
    dsimp only [q]; split_ifs <;> norm_num
  have hp_c : ∀ j ∈ Finset.Icc 1 2, Continuous (p (j + 1)) := fun _ _ => continuous_const
  have hp_b : ∀ j ∈ Finset.Icc 1 2, ∀ x ∈ closedBox3 1, |p (j + 1) x| ≤ (1 : ℝ) := fun j _ _ _ => by
    dsimp only [p]; split_ifs <;> norm_num
  have hv1_ne : v1 ≠ 0 := by
    intro h; have h0 := congrArg (fun w : R3 => w 0) h; simp [v1] at h0
  have hv2_ne : v2 ≠ 0 := by
    intro h; have h0 := congrArg (fun w : R3 => w 0) h; simp [v2] at h0
  refine ⟨A, B_vec, q, p, hA_c, hA_b, hB_c, hB_b, hq_c, hq_b, hp_c, hp_b, ?_, ?_, ?_, ?_⟩
  · intro x _
    exact ⟨by simp [A, B_vec], by simpa [A] using hv1_ne, by simp [q, p]⟩
  · exact ⟨by simpa [A, B_vec] using hv2_ne, by simp [q, p]⟩
  · exact ⟨convLogStabConst_pos zero_lt_one zero_le_one zero_le_one 2 1,
      convLogStabConst_pos zero_lt_one zero_le_one zero_le_one 2 2⟩
  · by_contra hall
    push Not at hall
    have huniq := nonlinear_convection_schrodinger_uniqueness_3D zero_lt_one zero_le_one zero_le_one
      2 hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b hall
    have h0_mem : (0 : R3) ∈ closedBox3 1 := by
      refine ⟨fun _ => 0, fun _ _ => by norm_num, ?_⟩
      rw [boxCoordEquiv_apply]
      have hz : WithLp.toLp 2 (fun _ : Fin 3 => (0 : ℝ)) = 0 := by ext j; rfl
      rw [hz, map_zero]
    have h2 : v2 = 0 := by
      have h := (huniq 2 (by decide) 0 h0_mem).1
      simpa [A, B_vec] using h
    exact hv2_ne h2

end SharpLogStabilityAndUniqueness3D

end MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D
