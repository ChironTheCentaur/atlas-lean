/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.WesterveltHelmholtzIncreasingStability3D

/-!
# High-Frequency Increasing Stability for the 3D Nonlinear Convection / Magnetic Helmholtz Problem

We prove **simultaneous gauge-free uniform-in-wavenumber (`k`-increasing) `H⁻¹(Q_L)` stability**,
**simultaneous inductive uniqueness**, and a **concrete gauge-free 3D witness** for the 3D
nonlinear convection / magnetic Helmholtz equation on `Q_L = (-L/2, L/2]³`:
$$-\Delta u - k^2 u + \sum_{m=1}^{N}
  \bigl(u^m \langle A_m(x), \nabla u \rangle + q_{m+1}(x)\, u^{m+1}\bigr) = 0,
  \qquad u - g \in H^1_0(Q_L),$$
directly from the **realizable weak `H¹(Q_L) ∩ C(closedBox3 L)` nonlinear Dirichlet-to-Neumann
(DtN) map** `Λ_{A,q,k}` at any spectral-gap wavenumber `k ≥ π / L` satisfying
`IsHelmholtzSpectralGap L k` (canonically realized by `halfIntWavenumber L M` for all `M ≥ 1`).

## Main Results
1. **Spectral-Gap `L² → C × H¹₀` Helmholtz Green Engine (`helmGreenC_L2`, `helmGreenH10_L2`):**
   - `abs_helmGreenC_L2_le`: `|G_k f(x)| ≤ helmGreenLinfConst L k * ‖f‖_{L²}` (`O((1 + k)²)`).
   - `norm_h1GradLp_helmGreenH10_L2_le`: `‖∇(G_k f)‖_{L²} ≤ helmGreenGradConst L k * ‖f‖_{L²}`
     (`O(1 + k)`).
   - `helmGreenH10_L2_weak_helmholtz`: exact weak Helmholtz identity on all of `H¹₀(Q_L)`.
2. **Realizable `L²` Banach Fixed-Point Solver, Full Weak `H¹` Uniqueness & Weak DtN Map:**
   - `exists_unique_convHelm_fixedPoint` (`r ~ c / (1 + k)²`), `weakConvHelmSolH1`,
     `weakConvHelmSolH1_weak_pde`, full weak-`H¹` small-solution uniqueness
     `weakConvHelmSolH1_unique_of_weak_pde`, and boundary-trace-only weak DtN pairing
     `weakConvHelmDtN` (`weakConvHelmDtN_congr_test`, `weakConvHelmDtN_alessandrini`).
3. **Unified `(m + 2)`-Probe Higher-Order Linearization & Test-Swap Separation:**
   - `convHelm_linearized_probe_bound_of_decomp`: for any `(m + 2)` Helmholtz exponential probes
     `f_0, ..., f_{m+1}` with `∑ a_j = ξ` and `∑ b_j = 0`, testing against `f_r` extracts
     `⟪(ΔA_m)^(-ξ), (-b_r) + i(ξ - a_r)⟫ + (m + 1) (Δq_{m+1})^(-ξ)`.
   - **Test-Swap Subtraction (`r` vs `s`):** cancels `Δq_{m+1}` identically and isolates
     `⟪(ΔA_m)^(-ξ), (b_s - b_r) + i(a_s - a_r)⟫` in all 3 directions of `ℝ³`, both in **Regime A**
     (`‖ξ‖ ≤ m k`, pure real plane waves, zero exponential blowup) and **Regime B** (`‖ξ‖ > m k`,
     two conjugate evanescent CGOs + `m` real plane waves with `‖b_0‖ ≤ (3/2) ‖ξ‖ + 1`).
4. **Headline Theorem 1 (`nonlinear_convection_helmholtz_increasing_stability_3D`):**
   Simultaneous uniform-in-`k` wavenumber-increasing `H⁻¹(Q_L)` stability for BOTH every vector
   component `(A_m - B_m)_d` (`d : Fin 3`) AND the scalar reaction `(q_{m+1} - p_{m+1})`, with zero
   gauge ambiguity and zero `e^{c k}` blowup.
5. **Headline Theorem 2 (`nonlinear_convection_helmholtz_uniqueness_3D`):**
   Simultaneous gauge-free inductive uniqueness `A_m = B_m` and `q_{m+1} = p_{m+1}` on
   `closedBox3 L` for all `1 ≤ m ≤ N` at any single spectral-gap wavenumber `k ≥ π / L`.
6. **Headline Theorem 3 (`concrete_nonlinear_convection_helmholtz_witness_3D`):**
   Concrete gauge-free 3D witness on `Q_1` with compactly supported exact gradient field
   `A_1 = ∇(x ↦ x_0 * slBump3D x)` (pure gauge in linear inverse scattering!) across all
   `k_M = halfIntWavenumber 1 M` (`M ≥ 1`), verifying `cornerSqTrace 1` weak `H¹ ∩ C` solvability,
   full weak `H¹` uniqueness, and genuine `weakConvHelmDtN` separation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped BigOperators RealInnerProductSpace _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D (VanishesBoxBdryR)
open MathlibExt.Analysis.Scattering.WeakH1CalderonStability3D
open MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearCalderon3D
open MathlibExt.Analysis.Scattering.SemilinearPolynomialCalderon3D
open MathlibExt.Analysis.Scattering.NonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.PartialDataNonlinearHelmholtzIncreasingStability3D
open MathlibExt.Analysis.Scattering.WesterveltHelmholtzIncreasingStability3D

namespace MathlibExt.Analysis.Scattering.NonlinearConvectionHelmholtzIncreasingStability3D

/-- `R3`-valued spatial gradient `WithLp.toLp 2 (gradVec u x)` matching `h1GradLp_embH1_coeFn`. -/
def gradR3 (u : R3 → ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 (gradVec u x)

private lemma ch_cont_finset_sum {X E ι : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ch_cont_finset_prod {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ch_integrableOn_finset_sum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {S : Set α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S μ) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) S μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ch_continuous_gradR3 {u : R3 → ℝ} (hu : ContDiff ℝ 2 u) : Continuous (gradR3 u) := by
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hpi : Continuous (gradVec u) := continuous_pi fun d => hfd.clm_apply continuous_const
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

private lemma ch_h1_val_norm_le (L : ℝ) (u : H1Box3 L) : ‖h1ValLp L u‖ ≤ ‖u‖ := by
  have hsq : ‖h1ValLp L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [h1_norm_sq_eq L u]; unfold h1ValNormSq h1GradNormSq
    linarith [sq_nonneg ‖h1GradLp L u‖]
  nlinarith [norm_nonneg (h1ValLp L u), norm_nonneg u]

private lemma ch_H1Box3_ext {L : ℝ} {u v : H1Box3 L}
    (hv : h1ValLp L u = h1ValLp L v) (hg : h1GradLp L u = h1GradLp L v) : u = v := by
  have h0 : ‖u - v‖ ^ 2 = 0 := by
    rw [h1_norm_sq_eq L (u - v)]; unfold h1ValNormSq h1GradNormSq
    rw [map_sub, map_sub, hv, hg, sub_self, sub_self, norm_zero]; norm_num
  have hnorm0 : ‖u - v‖ = 0 := sq_eq_zero_iff.mp h0
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private lemma ch_contDiff_dirDerivR_one {u : R3 → ℝ} (d : Fin 3) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (dirDerivR b3 d u) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := by
    have h := hu.fderiv_right (m := 1) (by norm_num)
    exact h
  exact h1.clm_apply contDiff_const

private lemma ch_sum_ofLp_apply {ι : Type*} (s : Finset ι) (f : ι → R3) (d : Fin 3) :
    (∑ i ∈ s, f i) d = ∑ i ∈ s, f i d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma ch_norm_le_of_mem_closedBox3 {L : ℝ} (hL : 0 < L) {x : R3} (hx : x ∈ closedBox3 L) :
    ‖x‖ ≤ Real.sqrt 3 * L / 2 := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * L / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hcb : ∀ d : Fin 3, |x d| ≤ L / 2 := fun d => by
      rcases hx with ⟨t, ht, rfl⟩
      have heq : (boxCoordEquiv b3 t) d = t d := by rw [← sl_inner_b3 d, boxCoordEquiv_inner]
      rw [heq]
      exact abs_le.mpr ⟨by linarith [(ht d (Set.mem_univ d)).1], (ht d (Set.mem_univ d)).2⟩
    have s0 : ‖x 0‖ ^ 2 ≤ (L / 2) ^ 2 := by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb 0) 2
    have s1 : ‖x 1‖ ^ 2 ≤ (L / 2) ^ 2 := by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb 1) 2
    have s2 : ‖x 2‖ ^ 2 ≤ (L / 2) ^ 2 := by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb 2) 2
    have hr : (Real.sqrt 3 * L / 2) ^ 2 = 3 * (L / 2) ^ 2 := by
      rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hnn : 0 ≤ Real.sqrt 3 * L / 2 := by positivity
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt ((Real.sqrt 3 * L / 2) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 3 * L / 2 := Real.sqrt_sq hnn

/-! ### Section 1: Spectral-Gap `L² → C × H¹₀` Helmholtz Green Engine & `dotLp` Helpers -/

section L2HelmholtzGreenAndDotLp

private lemma ch_norm_finset_sum_sq_of_orth {E : Type*} [NormedAddCommGroup E]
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

private lemma ch_summable_of_orth_sq {E : Type*} [NormedAddCommGroup E]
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
    rw [ch_norm_finset_sum_sq_of_orth v horth t]
    nlinarith
  nlinarith [norm_nonneg (∑ i ∈ t, v i)]

/-- `L²(μBox3 L)` realization of the orthonormal Dirichlet sine mode `dirSine3D L n`. -/
def chDirSineLp {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℕ) : Lp ℝ 2 (μBox3 L) :=
  h1ValLp L (dirSineH10 hL n).1

lemma inner_chDirSineLp {L : ℝ} (hL : 0 < L) (n m : Fin 3 → ℕ) :
    ⟪chDirSineLp hL n, chDirSineLp hL m⟫_ℝ = if n = m then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x => ⟪(chDirSineLp hL n) x, (chDirSineLp hL m) x⟫_ℝ) =ᵐ[μBox3 L]
      fun x => dirSine3D L n x * dirSine3D L m x := by
    filter_upwards [
      h1ValLp_embH1_coeFn L hL (dirSine3D L n) ((dirSine3D_contDiff L n).of_le (by simp)),
      h1ValLp_embH1_coeFn L hL (dirSine3D L m) ((dirSine3D_contDiff L m).of_le (by simp))]
      with x h1 h2
    dsimp only [chDirSineLp, dirSineH10]
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae]
  exact integral_dirSine3D_mul hL n m

lemma norm_chDirSineLp {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℕ) :
    ‖chDirSineLp hL n‖ = 1 := by
  have hsq : ‖chDirSineLp hL n‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_chDirSineLp hL n n]; simp
  nlinarith [norm_nonneg (chDirSineLp hL n)]

/-- `L²(μBox3 L)` Dirichlet sine Fourier coefficient `⟪f, chDirSineLp hL n⟫_ℝ`. -/
def chDirSineCoeffL2 {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L))
    (n : Fin 3 → ℕ) : ℝ :=
  ⟪f, chDirSineLp hL n⟫_ℝ

lemma chDirSineCoeffL2_zero {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℕ) :
    chDirSineCoeffL2 hL 0 n = 0 := by
  unfold chDirSineCoeffL2; exact inner_zero_left _

lemma chDirSineCoeffL2_sub {L : ℝ} (hL : 0 < L) (f g : Lp ℝ 2 (μBox3 L)) (n : Fin 3 → ℕ) :
    chDirSineCoeffL2 hL (f - g) n = chDirSineCoeffL2 hL f n - chDirSineCoeffL2 hL g n := by
  unfold chDirSineCoeffL2; exact inner_sub_left _ _ _

lemma chDirSineCoeffL2_toLp_eq {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f)
    (n : Fin 3 → ℕ) :
    chDirSineCoeffL2 hL ((memLp_two_μBox3_of_continuous L hf).toLp f) n =
      dirSineCoeff L f n := by
  unfold chDirSineCoeffL2 dirSineCoeff
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L hf).coeFn_toLp,
    h1ValLp_embH1_coeFn L hL (dirSine3D L n) ((dirSine3D_contDiff L n).of_le (by simp))]
    with x h1 h2
  dsimp only [chDirSineLp, dirSineH10]
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

lemma norm_sub_chDirSineLp_sum_sq {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L))
    (s : Finset (Fin 3 → ℕ)) :
    ‖f - ∑ n ∈ s, chDirSineCoeffL2 hL f n • chDirSineLp hL n‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ n ∈ s, chDirSineCoeffL2 hL f n ^ 2 := by
  set v := ∑ n ∈ s, chDirSineCoeffL2 hL f n • chDirSineLp hL n
  rw [norm_sub_sq_real]
  have hinner : ⟪f, v⟫_ℝ = ∑ n ∈ s, chDirSineCoeffL2 hL f n ^ 2 := by
    dsimp only [v]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_right]
    dsimp only [chDirSineCoeffL2]
    ring
  have hnorm_v : ‖v‖ ^ 2 = ∑ n ∈ s, chDirSineCoeffL2 hL f n ^ 2 := by
    dsimp only [v]
    rw [ch_norm_finset_sum_sq_of_orth
      (fun n => chDirSineCoeffL2 hL f n • chDirSineLp hL n)
      (fun n m hnm => by
        rw [inner_smul_left, inner_smul_right, inner_chDirSineLp hL n m]; simp [hnm]) s]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [norm_smul, Real.norm_eq_abs, norm_chDirSineLp hL n, mul_one, sq_abs]
  rw [hinner, hnorm_v]; ring

/-- **Bessel's Inequality on ALL of `Lp ℝ 2 (μBox3 L)`:** -/
theorem bessel_chDirSineCoeffL2 {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    Summable (fun n : Fin 3 → ℕ => chDirSineCoeffL2 hL f n ^ 2) ∧
      (∑' n : Fin 3 → ℕ, chDirSineCoeffL2 hL f n ^ 2) ≤ ‖f‖ ^ 2 := by
  have hfin : ∀ s : Finset (Fin 3 → ℕ),
      ∑ n ∈ s, chDirSineCoeffL2 hL f n ^ 2 ≤ ‖f‖ ^ 2 := fun s => by
    have h := norm_sub_chDirSineLp_sum_sq hL f s
    nlinarith [sq_nonneg ‖f - ∑ n ∈ s, chDirSineCoeffL2 hL f n • chDirSineLp hL n‖]
  have hsum : Summable (fun n : Fin 3 → ℕ => chDirSineCoeffL2 hL f n ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- **`L²(μBox3 L)` Parseval Expansion for Any Continuous Function `ψ`:** -/
theorem hasSum_chDirSineLp_of_continuous {L : ℝ} (hL : 0 < L) {ψ : R3 → ℝ} (hψ : Continuous ψ) :
    HasSum (fun n : Fin 3 → ℕ => dirSineCoeff L ψ n • chDirSineLp hL n)
      ((memLp_two_μBox3_of_continuous L hψ).toLp ψ) := by
  set ψLp : Lp ℝ 2 (μBox3 L) := (memLp_two_μBox3_of_continuous L hψ).toLp ψ
  have hnorm_sq : ‖ψLp‖ ^ 2 = ∫ x in boxSetND b3 L, ψ x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L hψ).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hpars := dirSine3D_bessel hL hψ
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  have htp := (Metric.tendsto_atTop.mp hpars) (ε ^ 2) (by positivity)
  obtain ⟨s₀, hs₀⟩ := htp
  refine ⟨s₀, fun s hs => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hcoeff_eq : ∑ n ∈ s, dirSineCoeff L ψ n • chDirSineLp hL n =
      ∑ n ∈ s, chDirSineCoeffL2 hL ψLp n • chDirSineLp hL n :=
    Finset.sum_congr rfl fun n _ => by rw [chDirSineCoeffL2_toLp_eq hL hψ n]
  rw [hcoeff_eq]
  have hsq : ‖ψLp - ∑ n ∈ s, chDirSineCoeffL2 hL ψLp n • chDirSineLp hL n‖ ^ 2 =
      (∫ x in boxSetND b3 L, ψ x ^ 2) - ∑ n ∈ s, dirSineCoeff L ψ n ^ 2 := by
    rw [norm_sub_chDirSineLp_sum_sq hL ψLp s, hnorm_sq]
    congr 1
    exact Finset.sum_congr rfl fun n _ => by rw [chDirSineCoeffL2_toLp_eq hL hψ n]
  have hlt := hs₀ s hs
  rw [Real.dist_eq] at hlt
  have hdiff_lt : (∫ x in boxSetND b3 L, ψ x ^ 2) - ∑ n ∈ s, dirSineCoeff L ψ n ^ 2 < ε ^ 2 := by
    have h := (abs_lt.mp hlt).1; linarith
  have hnorm_sq_lt : ‖ψLp - ∑ n ∈ s, chDirSineCoeffL2 hL ψLp n • chDirSineLp hL n‖ ^ 2 < ε ^ 2 := by
    linarith
  nlinarith [norm_nonneg (ψLp - ∑ n ∈ s, chDirSineCoeffL2 hL ψLp n • chDirSineLp hL n)]

/-- **`L²(μBox3 L)` Parseval Inner-Product Expansion:** -/
theorem hasSum_chDirSineCoeffL2_mul_continuous {L : ℝ} (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L))
    {ψ : R3 → ℝ} (hψ : Continuous ψ) :
    HasSum (fun n : Fin 3 → ℕ => chDirSineCoeffL2 hL f n * dirSineCoeff L ψ n)
      ⟪f, (memLp_two_μBox3_of_continuous L hψ).toLp ψ⟫_ℝ := by
  have h := (hasSum_chDirSineLp_of_continuous hL hψ).mapL (innerSL ℝ f)
  refine h.congr_fun fun n => ?_
  simp only [innerSL_apply_apply, inner_smul_right]
  unfold chDirSineCoeffL2
  ring

/-- Summability of `|chDirSineCoeffL2 hL f n / (dirEig3D L n - k²)|` for every `f ∈ Lp ℝ 2`. -/
lemma summable_abs_chDirSineCoeffL2_div_helmEig {L k : ℝ} (hL : 0 < L)
    (hk : IsHelmholtzSpectralGap L k) (f : Lp ℝ 2 (μBox3 L)) :
    Summable (fun n : Fin 3 → ℕ => |chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)|) := by
  have h1 := (bessel_chDirSineCoeffL2 hL f).1
  have h2 := summable_inv_helmEig_sq hL hk
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    ((h1.add h2).mul_left (1 / 2 : ℝ))
  rw [div_eq_mul_inv, abs_mul, abs_inv]
  have hsq : 0 ≤ (|chDirSineCoeffL2 hL f n| - |dirEig3D L n - k ^ 2|⁻¹) ^ 2 := sq_nonneg _
  have hinv_sq : |dirEig3D L n - k ^ 2|⁻¹ ^ 2 = (dirEig3D L n - k ^ 2)⁻¹ ^ 2 := by
    rw [inv_pow, inv_pow, sq_abs]
  nlinarith [sq_abs (chDirSineCoeffL2 hL f n), hsq, hinv_sq]

/-- **`L²(μBox3 L) → C(R3)` Spectral-Gap Helmholtz Green's Operator `helmGreenC_L2`:** -/
def helmGreenC_L2 {L : ℝ} (hL : 0 < L) (k : ℝ) (f : Lp ℝ 2 (μBox3 L)) (x : R3) : ℝ :=
  ∑' n : Fin 3 → ℕ, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x

theorem continuous_helmGreenC_L2 {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (f : Lp ℝ 2 (μBox3 L)) : Continuous (helmGreenC_L2 hL k f) := by
  unfold helmGreenC_L2
  refine continuous_tsum
    (fun n => continuous_const.mul (dirSine3D_contDiff L n).continuous)
    ((summable_abs_chDirSineCoeffL2_div_helmEig hL hk f).mul_right (Real.sqrt (2 / L) ^ 3))
    (fun n x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)

lemma helmGreenC_L2_zero {L : ℝ} (hL : 0 < L) (k : ℝ) (x : R3) :
    helmGreenC_L2 hL k 0 x = 0 := by
  unfold helmGreenC_L2
  simp [chDirSineCoeffL2_zero]

lemma helmGreenC_L2_sub {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (f g : Lp ℝ 2 (μBox3 L)) (x : R3) :
    helmGreenC_L2 hL k (f - g) x = helmGreenC_L2 hL k f x - helmGreenC_L2 hL k g x := by
  unfold helmGreenC_L2
  have hsf : Summable (fun n : Fin 3 → ℕ =>
      (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) :=
    Summable.of_norm_bounded
      ((summable_abs_chDirSineCoeffL2_div_helmEig hL hk f).mul_right (Real.sqrt (2 / L) ^ 3))
      fun n => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)
  have hsg : Summable (fun n : Fin 3 → ℕ =>
      (chDirSineCoeffL2 hL g n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) :=
    Summable.of_norm_bounded
      ((summable_abs_chDirSineCoeffL2_div_helmEig hL hk g).mul_right (Real.sqrt (2 / L) ^ 3))
      fun n => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)
  have hpt : (fun n : Fin 3 → ℕ =>
      (chDirSineCoeffL2 hL (f - g) n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) =
      fun n => (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x -
        (chDirSineCoeffL2 hL g n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x := funext fun n => by
    rw [chDirSineCoeffL2_sub]; ring
  rw [hpt, hsf.tsum_sub hsg]

private lemma ch_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- **Polynomial-in-`k` `L²(μBox3 L) → L^∞(R3)` Bound for `helmGreenC_L2` (`O((1 + k)²)`):** -/
theorem abs_helmGreenC_L2_le {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (f : Lp ℝ 2 (μBox3 L)) (x : R3) :
    |helmGreenC_L2 hL k f x| ≤ helmGreenLinfConst L k * ‖f‖ := by
  unfold helmGreenC_L2
  have hsum_maj :=
    (summable_abs_chDirSineCoeffL2_div_helmEig hL hk f).mul_right (Real.sqrt (2 / L) ^ 3)
  have hbd_n : ∀ n : Fin 3 → ℕ,
      |(chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x| ≤
        |chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)| * Real.sqrt (2 / L) ^ 3 := fun n => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)
  have habs_le : |∑' n : Fin 3 → ℕ,
      (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x| ≤
      Real.sqrt (2 / L) ^ 3 *
        ∑' n : Fin 3 → ℕ, |chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)| := by
    have h1 : |∑' n : Fin 3 → ℕ,
        (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x| ≤
        ∑' n : Fin 3 → ℕ,
          |(chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x| := by
      have h := norm_tsum_le_tsum_norm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => by rw [Real.norm_eq_abs]; exact hbd_n n) hsum_maj)
      simpa only [Real.norm_eq_abs] using h
    have h2 : ∑' n : Fin 3 → ℕ,
          |(chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x| ≤
        ∑' n : Fin 3 → ℕ,
          |chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)| * Real.sqrt (2 / L) ^ 3 :=
      Summable.tsum_le_tsum hbd_n
        (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbd_n hsum_maj) hsum_maj
    rw [tsum_mul_right, mul_comm _ (Real.sqrt (2 / L) ^ 3)] at h2
    exact h1.trans h2
  have hcs : ∑' n : Fin 3 → ℕ, |chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)| ≤
      Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2) * ‖f‖ := by
    have ⟨hsum_c, htsum_c⟩ := bessel_chDirSineCoeffL2 hL f
    have hsum_e := summable_inv_helmEig_sq hL hk
    have hA_nn : 0 ≤ ∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2 :=
      tsum_nonneg fun _ => sq_nonneg _
    have hfin : ∀ s : Finset (Fin 3 → ℕ),
        ∑ n ∈ s, |chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)| ≤
          Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2) * ‖f‖ := fun s => by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun n => |dirEig3D L n - k ^ 2|⁻¹) (fun n => |chDirSineCoeffL2 hL f n|)
      have hrew : ∑ n ∈ s, |dirEig3D L n - k ^ 2|⁻¹ * |chDirSineCoeffL2 hL f n| =
          ∑ n ∈ s, |chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)| :=
        Finset.sum_congr rfl fun n _ => by rw [div_eq_mul_inv, abs_mul, abs_inv, mul_comm]
      rw [hrew] at hsq
      have h1 : ∑ n ∈ s, |dirEig3D L n - k ^ 2|⁻¹ ^ 2 ≤
          ∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2 := by
        have hrew2 : ∀ n, |dirEig3D L n - k ^ 2|⁻¹ ^ 2 = (dirEig3D L n - k ^ 2)⁻¹ ^ 2 := fun n => by
          rw [inv_pow, inv_pow, sq_abs]
        simp_rw [hrew2]
        exact hsum_e.sum_le_tsum s fun _ _ => sq_nonneg _
      have h2 : ∑ n ∈ s, |chDirSineCoeffL2 hL f n| ^ 2 ≤ ‖f‖ ^ 2 := by
        simp_rw [sq_abs]
        exact (hsum_c.sum_le_tsum s fun _ _ => sq_nonneg _).trans htsum_c
      have hprod : (∑ n ∈ s, |chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)|) ^ 2 ≤
          (Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2) * ‖f‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA_nn]
        exact hsq.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA_nn)
      have hnn1 : 0 ≤ ∑ n ∈ s, |chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hnn2 : 0 ≤ Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2) * ‖f‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      nlinarith
    exact (summable_abs_chDirSineCoeffL2_div_helmEig hL hk f).tsum_le_of_sum_le hfin
  have hrt_le : Real.sqrt (2 / L) ^ 3 *
      Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2) ≤ helmGreenLinfConst L k := by
    have hsplit := tsum_inv_helmEig_sq_le hL hk
    have hA1_nn : 0 ≤ 4 * (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) :=
      mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _)
    have hA2_nn : 0 ≤ 4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3 := by
      have hk0 := hk.1.le; positivity
    have hrt1 : Real.sqrt (4 * (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2)) =
        2 * Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrt2 : Real.sqrt (4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3) ≤
        2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ 2 * L * k / Real.pi + 1 := by
        have hk0 := hk.1.le; linarith [show (0 : ℝ) ≤ 2 * L * k / Real.pi by positivity]
      have hpow34 : (2 * L * k / Real.pi + 1) ^ 3 ≤ (2 * L * k / Real.pi + 1) ^ 4 :=
        pow_le_pow_right₀ hge1 (by norm_num)
      have hle_sq : 4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3 ≤
          (2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) ^ 2 := by
        calc 4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3
            ≤ 4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 4 :=
              mul_le_mul_of_nonneg_left hpow34 (by positivity)
          _ = (2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) ^ 2 := by ring
      calc Real.sqrt (4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3)
          ≤ Real.sqrt ((2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt hle_sq
        _ = 2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2 :=
            Real.sqrt_sq (by positivity)
    have hsum_rt : Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2) ≤
        2 * Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) +
          2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2 := by
      calc Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2)
          ≤ Real.sqrt (4 * (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2) +
              4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3) := Real.sqrt_le_sqrt hsplit
        _ ≤ Real.sqrt (4 * (∑' n : Fin 3 → ℕ, (dirEig3D L n)⁻¹ ^ 2)) +
              Real.sqrt (4 * (L / Real.pi) ^ 4 * (2 * L * k / Real.pi + 1) ^ 3) :=
            ch_sqrt_add_le hA1_nn hA2_nn
        _ ≤ _ := by rw [hrt1]; linarith
    unfold helmGreenLinfConst dirGreenLinfConst
    have hmul := mul_le_mul_of_nonneg_left hsum_rt (by positivity : 0 ≤ Real.sqrt (2 / L) ^ 3)
    linarith
  calc |∑' n : Fin 3 → ℕ, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x|
      ≤ Real.sqrt (2 / L) ^ 3 *
          ∑' n : Fin 3 → ℕ, |chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)| := habs_le
    _ ≤ Real.sqrt (2 / L) ^ 3 *
          (Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (Real.sqrt (2 / L) ^ 3 *
          Real.sqrt (∑' n : Fin 3 → ℕ, (dirEig3D L n - k ^ 2)⁻¹ ^ 2)) * ‖f‖ := by ring
    _ ≤ helmGreenLinfConst L k * ‖f‖ := mul_le_mul_of_nonneg_right hrt_le (norm_nonneg _)

/-- Explicit `O(1 + k)` gradient `L² → L²` resolvent bound constant for `G_k = (-Δ - k²)⁻¹`. -/
def helmGreenGradConst (L k : ℝ) : ℝ :=
  max (2 * L / Real.pi) (2 * Real.sqrt 2 * (L / Real.pi) ^ 2 * k)

lemma helmGreenGradConst_nonneg {L k : ℝ} (hL : 0 < L) (_hk : 0 ≤ k) :
    0 ≤ helmGreenGradConst L k :=
  le_trans (by positivity : (0 : ℝ) ≤ 2 * L / Real.pi) (le_max_left _ _)

/-- Pointwise spectral multiplier bound `λ_n / (λ_n - k²)² ≤ (helmGreenGradConst L k)²`. -/
lemma dirEig3D_div_helmEig_sq_le {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (n : Fin 3 → ℕ) :
    dirEig3D L n / (dirEig3D L n - k ^ 2) ^ 2 ≤ helmGreenGradConst L k ^ 2 := by
  have hpi : 0 < Real.pi / L := div_pos Real.pi_pos hL
  have hlam_pos : 0 < dirEig3D L n := dirEig3D_pos hL n
  have hne : dirEig3D L n - k ^ 2 ≠ 0 := helmEigDiff_ne_zero hL hk n
  by_cases hhi : 2 * k ^ 2 ≤ dirEig3D L n
  · have hdiff : dirEig3D L n / 2 ≤ dirEig3D L n - k ^ 2 := by linarith
    have hsq_ge : (dirEig3D L n / 2) ^ 2 ≤ (dirEig3D L n - k ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff 2
    have h1 : dirEig3D L n / (dirEig3D L n - k ^ 2) ^ 2 ≤ 4 / dirEig3D L n := by
      rw [div_le_div_iff₀ (by positivity) hlam_pos]
      nlinarith
    have heig_ge : (Real.pi / L) ^ 2 ≤ dirEig3D L n := by
      unfold dirEig3D
      have h0 : (1 : ℝ) ≤ ((n 0 : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (n 0)]
      nlinarith [sq_nonneg (Real.pi / L), sq_nonneg ((n 1 : ℝ) + 1), sq_nonneg ((n 2 : ℝ) + 1)]
    have h2 : 4 / dirEig3D L n ≤ (2 * L / Real.pi) ^ 2 := by
      rw [div_le_iff₀ hlam_pos]
      have h3 : (2 * L / Real.pi) ^ 2 * (Real.pi / L) ^ 2 = 4 := by
        field_simp [hL.ne', Real.pi_ne_zero]; ring
      nlinarith [mul_le_mul_of_nonneg_left heig_ge (sq_nonneg (2 * L / Real.pi))]
    have h3 : (2 * L / Real.pi) ^ 2 ≤ helmGreenGradConst L k ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2
    exact h1.trans (h2.trans h3)
  · push Not at hhi
    have hgap := hk.2 n
    have hsq_ge : ((Real.pi / L) ^ 2 / 2) ^ 2 ≤ (dirEig3D L n - k ^ 2) ^ 2 := by
      rw [← sq_abs (dirEig3D L n - k ^ 2)]
      exact pow_le_pow_left₀ (by positivity) hgap 2
    have h1 : dirEig3D L n / (dirEig3D L n - k ^ 2) ^ 2 ≤
        (2 * k ^ 2) / ((Real.pi / L) ^ 2 / 2) ^ 2 :=
      div_le_div₀ (by positivity) hhi.le (by positivity) hsq_ge
    have h2 : (2 * k ^ 2) / ((Real.pi / L) ^ 2 / 2) ^ 2 =
        (2 * Real.sqrt 2 * (L / Real.pi) ^ 2 * k) ^ 2 := by
      have hrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [mul_pow, mul_pow, mul_pow, hrt]
      field_simp [hL.ne', Real.pi_ne_zero]
    have h3 : (2 * Real.sqrt 2 * (L / Real.pi) ^ 2 * k) ^ 2 ≤ helmGreenGradConst L k ^ 2 :=
      pow_le_pow_left₀ (by have := hk.1.le; positivity) (le_max_right _ _) 2
    exact h1.trans (by rw [h2]; exact h3)

/-- **`L²(μBox3 L) → H¹₀(Q_L)` Spectral-Gap Helmholtz Green's Operator `helmGreenH10_L2`:** -/
def helmGreenH10_L2 {L : ℝ} (hL : 0 < L) (k : ℝ) (f : Lp ℝ 2 (μBox3 L)) : H10Box3 L hL :=
  ∑' n : Fin 3 → ℕ, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) • dirSineH10 hL n

theorem hasSum_helmGreenH10_L2 {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (f : Lp ℝ 2 (μBox3 L)) :
    HasSum (fun n : Fin 3 → ℕ =>
      (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) • dirSineH10 hL n)
      (helmGreenH10_L2 hL k f) := by
  have : CompleteSpace (H10Box3 L hL) := (isClosed_H10Box3 L hL).completeSpace_coe
  have hsum : Summable (fun n : Fin 3 → ℕ =>
      (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) • dirSineH10 hL n) := by
    refine ch_summable_of_orth_sq _ (fun n m hnm => ?_) ?_
    · rw [inner_smul_left, inner_smul_right, inner_dirSineH10 hL n m]; simp [hnm]
    · set C : ℝ := 4 * (L / Real.pi) ^ 4 + helmGreenGradConst L k ^ 2
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
        ((bessel_chDirSineCoeffL2 hL f).1.mul_left C)
      have hnorm_sq : ‖(chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
            dirSineH10 hL n‖ ^ 2 =
          ((1 + dirEig3D L n) / (dirEig3D L n - k ^ 2) ^ 2) * chDirSineCoeffL2 hL f n ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
          inner_dirSineH10 hL n n]
        simp only [↓reduceIte]
        have hne := helmEigDiff_ne_zero hL hk n
        field_simp [hne]
      rw [hnorm_sq]
      have hinv1 : 1 / (dirEig3D L n - k ^ 2) ^ 2 ≤ 4 * (L / Real.pi) ^ 4 := by
        have hgap := hk.2 n
        have hsq_ge : ((Real.pi / L) ^ 2 / 2) ^ 2 ≤ (dirEig3D L n - k ^ 2) ^ 2 := by
          rw [← sq_abs (dirEig3D L n - k ^ 2)]
          exact pow_le_pow_left₀ (by positivity) hgap 2
        have h1 : 1 / (dirEig3D L n - k ^ 2) ^ 2 ≤ 1 / ((Real.pi / L) ^ 2 / 2) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) hsq_ge
        refine h1.trans_eq ?_
        field_simp [hL.ne', Real.pi_ne_zero]; ring
      have hinv2 := dirEig3D_div_helmEig_sq_le hL hk n
      have hmult : (1 + dirEig3D L n) / (dirEig3D L n - k ^ 2) ^ 2 ≤ C := by
        rw [add_div]; dsimp only [C]; linarith
      exact mul_le_mul_of_nonneg_right hmult (sq_nonneg _)
  exact hsum.hasSum

lemma helmGreenH10_L2_zero {L : ℝ} (hL : 0 < L) (k : ℝ) :
    helmGreenH10_L2 hL k 0 = 0 := by
  unfold helmGreenH10_L2
  simp [chDirSineCoeffL2_zero]

lemma helmGreenH10_L2_sub {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (f g : Lp ℝ 2 (μBox3 L)) :
    helmGreenH10_L2 hL k (f - g) = helmGreenH10_L2 hL k f - helmGreenH10_L2 hL k g := by
  have h1 := hasSum_helmGreenH10_L2 hL hk f
  have h2 := hasSum_helmGreenH10_L2 hL hk g
  have h3 := hasSum_helmGreenH10_L2 hL hk (f - g)
  have hsub := h1.sub h2
  have hpt : (fun n : Fin 3 → ℕ =>
      (chDirSineCoeffL2 hL (f - g) n / (dirEig3D L n - k ^ 2)) • dirSineH10 hL n) =
      fun n => (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) • dirSineH10 hL n -
        (chDirSineCoeffL2 hL g n / (dirEig3D L n - k ^ 2)) • dirSineH10 hL n := funext fun n => by
    rw [chDirSineCoeffL2_sub, sub_div, sub_smul]
  rw [hpt] at h3
  exact h3.unique hsub

/-- **Gradient `L²` Bound for `helmGreenH10_L2` (`O(1 + k)`):**
`‖h1GradLp L (helmGreenH10_L2 hL k f).1‖ ≤ helmGreenGradConst L k * ‖f‖`. -/
theorem norm_h1GradLp_helmGreenH10_L2_le {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (f : Lp ℝ 2 (μBox3 L)) :
    ‖h1GradLp L (helmGreenH10_L2 hL k f).1‖ ≤ helmGreenGradConst L k * ‖f‖ := by
  let G : H10Box3 L hL →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) :=
    (h1GradLp L).comp (H10Box3 L hL).subtypeL
  have hsumG : HasSum (fun n : Fin 3 → ℕ =>
      (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) • h1GradLp L (dirSineH10 hL n).1)
      (h1GradLp L (helmGreenH10_L2 hL k f).1) :=
    ((hasSum_helmGreenH10_L2 hL hk f).mapL G).congr_fun fun n => by simp [G]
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
      ‖∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
        h1GradLp L (dirSineH10 hL n).1‖ ^ 2)
      atTop (nhds (‖h1GradLp L (helmGreenH10_L2 hL k f).1‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp hsumG
  have hle_fin : ∀ s : Finset (Fin 3 → ℕ),
      ‖∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
        h1GradLp L (dirSineH10 hL n).1‖ ^ 2 ≤ (helmGreenGradConst L k * ‖f‖) ^ 2 := fun s => by
    rw [ch_norm_finset_sum_sq_of_orth
      (fun n => (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
        h1GradLp L (dirSineH10 hL n).1)
      (fun n m hnm => by
        rw [inner_smul_left, inner_smul_right, hgrad_inner n m]; simp [hnm]) s]
    have hterm_le : ∀ n : Fin 3 → ℕ,
        ‖(chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
          h1GradLp L (dirSineH10 hL n).1‖ ^ 2 ≤
          helmGreenGradConst L k ^ 2 * chDirSineCoeffL2 hL f n ^ 2 := fun n => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
        hgrad_inner n n]
      simp only [↓reduceIte]
      have hrew : (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) ^ 2 * dirEig3D L n =
          (dirEig3D L n / (dirEig3D L n - k ^ 2) ^ 2) * chDirSineCoeffL2 hL f n ^ 2 := by
        rw [div_pow]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (dirEig3D_div_helmEig_sq_le hL hk n) (sq_nonneg _)
    calc ∑ n ∈ s, ‖(chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
            h1GradLp L (dirSineH10 hL n).1‖ ^ 2
        ≤ ∑ n ∈ s, helmGreenGradConst L k ^ 2 * chDirSineCoeffL2 hL f n ^ 2 :=
          Finset.sum_le_sum fun n _ => hterm_le n
      _ = helmGreenGradConst L k ^ 2 * ∑ n ∈ s, chDirSineCoeffL2 hL f n ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ helmGreenGradConst L k ^ 2 * ‖f‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have ⟨hsum_c, htsum_c⟩ := bessel_chDirSineCoeffL2 hL f
          exact (hsum_c.sum_le_tsum s fun _ _ => sq_nonneg _).trans htsum_c
      _ = (helmGreenGradConst L k * ‖f‖) ^ 2 := by ring
  have hsq_le : ‖h1GradLp L (helmGreenH10_L2 hL k f).1‖ ^ 2 ≤
      (helmGreenGradConst L k * ‖f‖) ^ 2 :=
    le_of_tendsto hnorm_sq_lim (Eventually.of_forall hle_fin)
  have hnn : 0 ≤ helmGreenGradConst L k * ‖f‖ :=
    mul_nonneg (helmGreenGradConst_nonneg hL hk.1.le) (norm_nonneg _)
  nlinarith [norm_nonneg (h1GradLp L (helmGreenH10_L2 hL k f).1)]

/-- **Exact Weak Helmholtz Identity on ALL of `H10Box3 L hL` for ANY `f ∈ Lp ℝ 2 (μBox3 L)`:**
`⟪∇(G_k f), ∇φ⟫ - k² ⟪G_k f, φ⟫ = ⟪f, φ⟫`. -/
theorem helmGreenH10_L2_weak_helmholtz {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (f : Lp ℝ 2 (μBox3 L)) (φ : H10Box3 L hL) :
    ⟪h1GradLp L (helmGreenH10_L2 hL k f).1, h1GradLp L φ.1⟫_ℝ -
      k ^ 2 * ⟪h1ValLp L (helmGreenH10_L2 hL k f).1, h1ValLp L φ.1⟫_ℝ =
      ⟪f, h1ValLp L φ.1⟫_ℝ := by
  let u : H1Box3 L := (helmGreenH10_L2 hL k f).1
  have hclosed : IsClosed {w : H1Box3 L |
      ⟪h1GradLp L u, h1GradLp L w⟫_ℝ - k ^ 2 * ⟪h1ValLp L u, h1ValLp L w⟫_ℝ =
        ⟪f, h1ValLp L w⟫_ℝ} :=
    isClosed_eq
      ((continuous_const.inner (h1GradLp L).continuous).sub
        (continuous_const.mul (continuous_const.inner (h1ValLp L).continuous)))
      (continuous_const.inner (h1ValLp L).continuous)
  exact H10Box3_closed_prop hL hclosed (fun ψ hψ hψ_bdry => by
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
    let T : H10Box3 L hL →L[ℝ] ℝ :=
      ((innerSL ℝ (h1GradLp L (embH1 L hL ψ hψ1))).comp
        ((h1GradLp L).comp (H10Box3 L hL).subtypeL)) -
      (k ^ 2) • ((innerSL ℝ (h1ValLp L (embH1 L hL ψ hψ1))).comp
        ((h1ValLp L).comp (H10Box3 L hL).subtypeL))
    have hsum_T := (hasSum_helmGreenH10_L2 hL hk f).mapL T
    have hT_apply : ∀ w : H10Box3 L hL, T w =
        ⟪h1GradLp L w.1, h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ -
          k ^ 2 * ⟪h1ValLp L w.1, h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ := fun w => by
      simp only [T, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.subtype_apply, innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_comm (h1GradLp L (embH1 L hL ψ hψ1)),
        real_inner_comm (h1ValLp L (embH1 L hL ψ hψ1))]
    have hT_eq : T (helmGreenH10_L2 hL k f) =
        ⟪h1GradLp L u, h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ -
          k ^ 2 * ⟪h1ValLp L u, h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ :=
      hT_apply (helmGreenH10_L2 hL k f)
    have hval_inner : ∀ n : Fin 3 → ℕ,
        ⟪h1ValLp L (dirSineH10 hL n).1, h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ =
          dirSineCoeff L ψ n := fun n => by
      rw [MeasureTheory.L2.inner_def]
      unfold dirSineCoeff
      refine integral_congr_ae ?_
      filter_upwards [
        h1ValLp_embH1_coeFn L hL (dirSine3D L n) ((dirSine3D_contDiff L n).of_le (by simp)),
        h1ValLp_embH1_coeFn L hL ψ hψ1] with x h1 h2
      dsimp only [dirSineH10]
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
    have hterm : ∀ n : Fin 3 → ℕ,
        chDirSineCoeffL2 hL f n * dirSineCoeff L ψ n =
          T ((chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) • dirSineH10 hL n) := fun n => by
      rw [map_smul, smul_eq_mul, hT_apply (dirSineH10 hL n), hval_inner n]
      dsimp only [dirSineH10]
      rw [grad_inner_dirSine3D_eq hL n hψ1 hψ_bdry]
      have hne := helmEigDiff_ne_zero hL hk n
      field_simp [hne]
    have hsum_pars := hasSum_chDirSineCoeffL2_mul_continuous hL f hψ.continuous
    have hlhs_eq : ⟪h1GradLp L u, h1GradLp L (embH1 L hL ψ hψ1)⟫_ℝ -
        k ^ 2 * ⟪h1ValLp L u, h1ValLp L (embH1 L hL ψ hψ1)⟫_ℝ =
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

/-- Exact `L²` identification `h1ValLp (helmGreenH10_L2 f) = toLp (helmGreenC_L2 f)`. -/
theorem h1ValLp_helmGreenH10_L2_eq {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (f : Lp ℝ 2 (μBox3 L)) :
    h1ValLp L (helmGreenH10_L2 hL k f).1 =
      (memLp_two_μBox3_of_continuous L (continuous_helmGreenC_L2 hL hk f)).toLp
        (helmGreenC_L2 hL k f) := by
  let gLp : Lp ℝ 2 (μBox3 L) :=
    (memLp_two_μBox3_of_continuous L (continuous_helmGreenC_L2 hL hk f)).toLp
      (helmGreenC_L2 hL k f)
  let V : H10Box3 L hL →L[ℝ] Lp ℝ 2 (μBox3 L) := (h1ValLp L).comp (H10Box3 L hL).subtypeL
  have hsum1 : HasSum
      (fun n : Fin 3 → ℕ =>
        (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) • chDirSineLp hL n)
      (h1ValLp L (helmGreenH10_L2 hL k f).1) :=
    ((hasSum_helmGreenH10_L2 hL hk f).mapL V).congr_fun fun n => by simp [V, chDirSineLp]
  have hsum2 : HasSum
      (fun n : Fin 3 → ℕ =>
        (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) • chDirSineLp hL n) gLp := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hmaj :=
      (summable_abs_chDirSineCoeffL2_div_helmEig hL hk f).mul_right (Real.sqrt (2 / L) ^ 3)
    have hvol_pos : 0 < Real.sqrt (L ^ 3) := Real.sqrt_pos.mpr (pow_pos hL 3)
    obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.mp hmaj) (ε / (2 * Real.sqrt (L ^ 3)))
      (by positivity)
    refine ⟨s₀, fun s hs => ?_⟩
    rw [dist_eq_norm]
    have hpw : ∀ x : R3,
        |(∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) -
          helmGreenC_L2 hL k f x| ≤ ε / (2 * Real.sqrt (L ^ 3)) := fun x => by
      have hsumm_x : Summable (fun n : Fin 3 → ℕ =>
          (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x) :=
        Summable.of_norm_bounded hmaj fun n => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n x) (abs_nonneg _)
      have hdiff_eq : helmGreenC_L2 hL k f x -
          ∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) * dirSine3D L n x =
          ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            (chDirSineCoeffL2 hL f n.1 / (dirEig3D L n.1 - k ^ 2)) * dirSine3D L n.1 x := by
        unfold helmGreenC_L2
        have h := hsumm_x.sum_add_tsum_compl (s := s)
        linarith
      rw [abs_sub_comm, hdiff_eq]
      have hcompl_maj : Summable (fun n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)) =>
          |chDirSineCoeffL2 hL f n.1 / (dirEig3D L n.1 - k ^ 2)| * Real.sqrt (2 / L) ^ 3) :=
        hmaj.subtype _
      have hcompl_x : Summable (fun n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)) =>
          (chDirSineCoeffL2 hL f n.1 / (dirEig3D L n.1 - k ^ 2)) * dirSine3D L n.1 x) :=
        hsumm_x.subtype _
      have hle1 : |∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
          (chDirSineCoeffL2 hL f n.1 / (dirEig3D L n.1 - k ^ 2)) * dirSine3D L n.1 x| ≤
          ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
            |chDirSineCoeffL2 hL f n.1 / (dirEig3D L n.1 - k ^ 2)| * Real.sqrt (2 / L) ^ 3 := by
        have hnt := norm_tsum_le_tsum_norm hcompl_x.norm
        simp only [Real.norm_eq_abs] at hnt
        exact hnt.trans (Summable.tsum_le_tsum
          (fun n => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_dirSine3D_le hL n.1 x) (abs_nonneg _))
          hcompl_x.abs hcompl_maj)
      have hle2 : ∑' n : ((↑s : Set (Fin 3 → ℕ))ᶜ : Set (Fin 3 → ℕ)),
          |chDirSineCoeffL2 hL f n.1 / (dirEig3D L n.1 - k ^ 2)| * Real.sqrt (2 / L) ^ 3 ≤
          ε / (2 * Real.sqrt (L ^ 3)) := by
        refine le_of_tendsto hcompl_maj.hasSum (Eventually.of_forall fun t => ?_)
        let t' : Finset (Fin 3 → ℕ) := t.map ⟨Subtype.val, Subtype.val_injective⟩
        have hdisj : Disjoint t' s₀ := by
          rw [Finset.disjoint_left]
          intro a ha ha0
          obtain ⟨⟨b, hb⟩, _, rfl⟩ := Finset.mem_map.mp ha
          exact hb (Finset.mem_coe.mpr (hs ha0))
        have hsum_t := hs₀ t' hdisj
        have heq_t : ∑ x ∈ t,
            |chDirSineCoeffL2 hL f x.1 / (dirEig3D L x.1 - k ^ 2)| * Real.sqrt (2 / L) ^ 3 =
            ∑ x ∈ t',
              |chDirSineCoeffL2 hL f x / (dirEig3D L x - k ^ 2)| * Real.sqrt (2 / L) ^ 3 := by
          simp [t']
        rw [heq_t]
        have hnn : 0 ≤ ∑ x ∈ t',
            |chDirSineCoeffL2 hL f x / (dirEig3D L x - k ^ 2)| * Real.sqrt (2 / L) ^ 3 :=
          Finset.sum_nonneg fun _ _ => by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hsum_t
        exact hsum_t.le
      exact hle1.trans hle2
    have hsum_ae : ∀ t : Finset (Fin 3 → ℕ),
        (∑ n ∈ t, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
          chDirSineLp hL n : Lp ℝ 2 (μBox3 L)) =ᵐ[μBox3 L]
        fun x => ∑ n ∈ t, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) *
          dirSine3D L n x := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 (μBox3 L)] with x hx; simpa using hx
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [
          Lp.coeFn_add ((chDirSineCoeffL2 hL f a / (dirEig3D L a - k ^ 2)) • chDirSineLp hL a)
            (∑ n ∈ t, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) • chDirSineLp hL n),
          Lp.coeFn_smul (chDirSineCoeffL2 hL f a / (dirEig3D L a - k ^ 2)) (chDirSineLp hL a),
          h1ValLp_embH1_coeFn L hL (dirSine3D L a) ((dirSine3D_contDiff L a).of_le (by simp)),
          ih] with x h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h4, Finset.sum_insert ha]
        dsimp only [chDirSineLp, dirSineH10]
        rw [h3]
    have hfn_sub : ((∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
          chDirSineLp hL n) - gLp : Lp ℝ 2 (μBox3 L)) =ᵐ[μBox3 L]
        fun x => (∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) *
          dirSine3D L n x) - helmGreenC_L2 hL k f x := by
      filter_upwards [
        Lp.coeFn_sub (∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
          chDirSineLp hL n) gLp,
        hsum_ae s,
        (memLp_two_μBox3_of_continuous L (continuous_helmGreenC_L2 hL hk f)).coeFn_toLp]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hnorm_sq : ‖(∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
          chDirSineLp hL n) - gLp‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have hint_eq : ∫ x, ⟪((∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
            chDirSineLp hL n) - gLp) x,
          ((∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
            chDirSineLp hL n) - gLp) x⟫_ℝ ∂μBox3 L =
          ∫ x in boxSetND b3 L,
            ((∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) *
              dirSine3D L n x) - helmGreenC_L2 hL k f x) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hfn_sub] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, ← sq]
      rw [hint_eq]
      have hcont_diff : Continuous (fun x : R3 =>
          ((∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) *
            dirSine3D L n x) - helmGreenC_L2 hL k f x) ^ 2) :=
        ((sl_cont_finset_sum s fun n _ =>
          continuous_const.mul (dirSine3D_contDiff L n).continuous).sub
            (continuous_helmGreenC_L2 hL hk f)).pow 2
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
    nlinarith [norm_nonneg ((∑ n ∈ s, (chDirSineCoeffL2 hL f n / (dirEig3D L n - k ^ 2)) •
      chDirSineLp hL n) - gLp)]
  exact hsum1.unique hsum2

/-- `MemLp` for the pointwise inner product `x ↦ ⟪V x, G x⟫_ℝ`. -/
lemma memLp_two_chDotLp {L : ℝ} {V : R3 → R3} (hV : Continuous V) (G : Lp R3 2 (μBox3 L)) :
    MemLp (fun x => ⟪V x, G x⟫_ℝ) 2 (μBox3 L) := by
  have hmeas : AEStronglyMeasurable (fun x => ⟪V x, G x⟫_ℝ) (μBox3 L) :=
    hV.aestronglyMeasurable.inner (Lp.aestronglyMeasurable G)
  obtain ⟨C, hC⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hV.continuousOn
  set C0 : ℝ := max C 0
  have hdom : MemLp (fun x => C0 * ‖G x‖) 2 (μBox3 L) :=
    (Lp.memLp G).norm.const_mul C0
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
  have hVx : ‖V x‖ ≤ C0 := (hC x (boxSetND_subset_closedBox3 L hx)).trans (le_max_left _ _)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (V x) (G x)).trans (mul_le_mul_of_nonneg_right hVx (norm_nonneg _))

/-- Pointwise inner product `chDotLp L V hV G ∈ Lp ℝ 2 (μBox3 L)` representing `⟪V x, G x⟫_ℝ`. -/
def chDotLp (L : ℝ) (V : R3 → R3) (hV : Continuous V)
    (G : Lp R3 2 (μBox3 L)) : Lp ℝ 2 (μBox3 L) :=
  (memLp_two_chDotLp (L := L) hV G).toLp (fun x => ⟪V x, G x⟫_ℝ)

lemma chDotLp_coeFn (L : ℝ) {V : R3 → R3} (hV : Continuous V) (G : Lp R3 2 (μBox3 L)) :
    (chDotLp L V hV G : R3 → ℝ) =ᵐ[μBox3 L] fun x => ⟪V x, G x⟫_ℝ :=
  (memLp_two_chDotLp (L := L) hV G).coeFn_toLp

lemma norm_chDotLp_le {L M : ℝ} (hM : 0 ≤ M) {V : R3 → R3} (hV : Continuous V)
    (hVb : ∀ x ∈ closedBox3 L, ‖V x‖ ≤ M) (G : Lp R3 2 (μBox3 L)) :
    ‖chDotLp L V hV G‖ ≤ M * ‖G‖ := by
  have hsq : ‖chDotLp L V hV G‖ ^ 2 ≤ (M * ‖G‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, mul_pow,
      ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, ← integral_const_mul]
    refine integral_mono_ae (MeasureTheory.L2.integrable_inner _ _)
      ((MeasureTheory.L2.integrable_inner G G).const_mul (M ^ 2)) ?_
    filter_upwards [chDotLp_coeFn L hV G, ae_restrict_mem (measurableSet_boxSetND b3 L)]
      with x h1 hx
    rw [h1, RCLike.inner_apply, conj_trivial, real_inner_self_eq_norm_sq, ← sq, ← sq_abs]
    have hle : |⟪V x, G x⟫_ℝ| ≤ M * ‖G x‖ :=
      (abs_real_inner_le_norm (V x) (G x)).trans
        (mul_le_mul_of_nonneg_right (hVb x (boxSetND_subset_closedBox3 L hx)) (norm_nonneg _))
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rwa [mul_pow] at hpow
  nlinarith [norm_nonneg (chDotLp L V hV G), mul_nonneg hM (norm_nonneg G)]

lemma norm_chToLp_continuous_le {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) {f : R3 → ℝ}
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

lemma chDotLp_sub_left {L : ℝ} {V₁ V₂ : R3 → R3} (hV₁ : Continuous V₁) (hV₂ : Continuous V₂)
    (G : Lp R3 2 (μBox3 L)) :
    chDotLp L (fun x => V₁ x - V₂ x) (hV₁.sub hV₂) G =
      chDotLp L V₁ hV₁ G - chDotLp L V₂ hV₂ G := by
  rw [Lp.ext_iff]
  filter_upwards [chDotLp_coeFn L (V := fun x => V₁ x - V₂ x) (hV₁.sub hV₂) G,
    Lp.coeFn_sub (chDotLp L V₁ hV₁ G) (chDotLp L V₂ hV₂ G),
    chDotLp_coeFn L hV₁ G, chDotLp_coeFn L hV₂ G] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4, inner_sub_left]

lemma chDotLp_sub_right {L : ℝ} {V : R3 → R3} (hV : Continuous V) (G₁ G₂ : Lp R3 2 (μBox3 L)) :
    chDotLp L V hV (G₁ - G₂) = chDotLp L V hV G₁ - chDotLp L V hV G₂ := by
  rw [Lp.ext_iff]
  filter_upwards [chDotLp_coeFn L hV (G₁ - G₂),
    Lp.coeFn_sub (chDotLp L V hV G₁) (chDotLp L V hV G₂),
    Lp.coeFn_sub G₁ G₂,
    chDotLp_coeFn L hV G₁, chDotLp_coeFn L hV G₂] with x h1 h2 hG h3 h4
  rw [h1, h2, Pi.sub_apply, h3, h4, hG, Pi.sub_apply, inner_sub_right]

lemma chToLp_sub_continuous {L : ℝ} {f₁ f₂ : R3 → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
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

lemma chDotLp_congr_on_closedBox3 {L : ℝ} {V₁ V₂ : R3 → R3} (hV₁ : Continuous V₁)
    (hV₂ : Continuous V₂) (heq : ∀ x ∈ closedBox3 L, V₁ x = V₂ x) (G : Lp R3 2 (μBox3 L)) :
    chDotLp L V₁ hV₁ G = chDotLp L V₂ hV₂ G := by
  rw [Lp.ext_iff]
  filter_upwards [chDotLp_coeFn L hV₁ G, chDotLp_coeFn L hV₂ G,
    ae_restrict_mem (measurableSet_boxSetND b3 L)] with x h1 h2 hx
  rw [h1, h2, heq x (boxSetND_subset_closedBox3 L hx)]

lemma chToLp_congr_on_closedBox3 {L : ℝ} {f₁ f₂ : R3 → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (heq : ∀ x ∈ closedBox3 L, f₁ x = f₂ x) :
    (memLp_two_μBox3_of_continuous L hf₁).toLp f₁ =
      (memLp_two_μBox3_of_continuous L hf₂).toLp f₂ := by
  rw [Lp.ext_iff]
  filter_upwards [(memLp_two_μBox3_of_continuous L hf₁).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L hf₂).coeFn_toLp,
    ae_restrict_mem (measurableSet_boxSetND b3 L)] with x h1 h2 hx
  rw [h1, h2, heq x (boxSetND_subset_closedBox3 L hx)]

end L2HelmholtzGreenAndDotLp

/-! ### Section 2: Small-Data `L²` Banach Fixed-Point Solver, Weak `H¹` Uniqueness & Weak DtN -/

section WeakConvHelmSolver3D

/-- Unified spectral-gap Green constant `max 1 (max helmGreenLinfConst helmGreenGradConst)`
(`O((1 + k)²)`). -/
def convHelmGreenConst (L k : ℝ) : ℝ :=
  max 1 (max (helmGreenLinfConst L k) (helmGreenGradConst L k))

/-- Volume constant `max 1 √(L³)`. -/
def convHelmVolConst (L : ℝ) : ℝ :=
  max 1 (Real.sqrt (L ^ 3))

/-- Product constant `convHelmGreenConst L k * convHelmVolConst L` (`O((1 + k)²)`). -/
def convHelmK0 (L k : ℝ) : ℝ :=
  convHelmGreenConst L k * convHelmVolConst L

lemma one_le_convHelmGreenConst (L k : ℝ) : 1 ≤ convHelmGreenConst L k := le_max_left _ _
lemma convHelmGreenConst_pos (L k : ℝ) : 0 < convHelmGreenConst L k :=
  lt_of_lt_of_le zero_lt_one (one_le_convHelmGreenConst L k)
lemma helmGreenLinfConst_le_convHelmGreenConst (L k : ℝ) :
    helmGreenLinfConst L k ≤ convHelmGreenConst L k :=
  (le_max_left _ _).trans (le_max_right _ _)
lemma helmGreenGradConst_le_convHelmGreenConst (L k : ℝ) :
    helmGreenGradConst L k ≤ convHelmGreenConst L k :=
  (le_max_right _ _).trans (le_max_right _ _)

lemma one_le_convHelmVolConst (L : ℝ) : 1 ≤ convHelmVolConst L := le_max_left _ _
lemma convHelmVolConst_pos (L : ℝ) : 0 < convHelmVolConst L :=
  lt_of_lt_of_le zero_lt_one (one_le_convHelmVolConst L)
lemma sqrt_cube_le_convHelmVolConst (L : ℝ) : Real.sqrt (L ^ 3) ≤ convHelmVolConst L :=
  le_max_right _ _

lemma one_le_convHelmK0 (L k : ℝ) : 1 ≤ convHelmK0 L k := by
  unfold convHelmK0
  exact one_le_mul_of_one_le_of_one_le (one_le_convHelmGreenConst L k) (one_le_convHelmVolConst L)

lemma convHelmK0_pos (L k : ℝ) : 0 < convHelmK0 L k :=
  lt_of_lt_of_le zero_lt_one (one_le_convHelmK0 L k)

lemma convHelmGreenConst_le_convHelmK0 (L k : ℝ) :
    convHelmGreenConst L k ≤ convHelmK0 L k := by
  unfold convHelmK0
  exact le_mul_of_one_le_right (convHelmGreenConst_pos L k).le (one_le_convHelmVolConst L)

/-- `k`-independent polynomial prefactor for `convHelmGreenConst L k ≤ C_G(L) * (1 + k)²`. -/
def convHelmGreenPolyCoeff (L : ℝ) : ℝ :=
  max 1 (max
    (2 * dirGreenLinfConst L +
      Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2) * (max (2 * L / Real.pi) 1) ^ 2)
    (2 * L / Real.pi + 2 * Real.sqrt 2 * (L / Real.pi) ^ 2))

lemma one_le_convHelmGreenPolyCoeff (L : ℝ) : 1 ≤ convHelmGreenPolyCoeff L := le_max_left _ _
lemma convHelmGreenPolyCoeff_pos (L : ℝ) : 0 < convHelmGreenPolyCoeff L :=
  lt_of_lt_of_le zero_lt_one (one_le_convHelmGreenPolyCoeff L)

lemma convHelmGreenConst_le_poly {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k) :
    convHelmGreenConst L k ≤ convHelmGreenPolyCoeff L * (1 + k) ^ 2 := by
  have h1k : (1 : ℝ) ≤ (1 + k) ^ 2 := by nlinarith
  have hk_le : k ≤ (1 + k) ^ 2 := by nlinarith
  unfold convHelmGreenConst
  refine max_le ?_ (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (one_le_convHelmGreenPolyCoeff L) h1k
  · have hlin : 2 * L * k / Real.pi + 1 ≤ max (2 * L / Real.pi) 1 * (1 + k) := by
      have ha : 2 * L / Real.pi ≤ max (2 * L / Real.pi) 1 := le_max_left _ _
      have hb : (1 : ℝ) ≤ max (2 * L / Real.pi) 1 := le_max_right _ _
      have h1 : 2 * L * k / Real.pi = (2 * L / Real.pi) * k := by ring
      rw [h1, mul_add, mul_one]
      linarith [mul_le_mul_of_nonneg_right ha hk]
    have hsq : (2 * L * k / Real.pi + 1) ^ 2 ≤
        (max (2 * L / Real.pi) 1) ^ 2 * (1 + k) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlin 2
    have hpart1 : 2 * dirGreenLinfConst L ≤ 2 * dirGreenLinfConst L * (1 + k) ^ 2 := by
      have := dirGreenLinfConst_nonneg L; nlinarith
    have hpart2 : Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2 * (2 * L * k / Real.pi + 1) ^ 2) ≤
        Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2) * (max (2 * L / Real.pi) 1) ^ 2 *
          (1 + k) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2) by positivity)
      linarith
    have hA : helmGreenLinfConst L k ≤
        (2 * dirGreenLinfConst L +
          Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2) * (max (2 * L / Real.pi) 1) ^ 2) *
          (1 + k) ^ 2 := by
      unfold helmGreenLinfConst; linarith
    have hle_c : 2 * dirGreenLinfConst L +
        Real.sqrt (2 / L) ^ 3 * (2 * (L / Real.pi) ^ 2) * (max (2 * L / Real.pi) 1) ^ 2 ≤
        convHelmGreenPolyCoeff L :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact hA.trans (mul_le_mul_of_nonneg_right hle_c (sq_nonneg _))
  · have hgrad : helmGreenGradConst L k ≤
        (2 * L / Real.pi + 2 * Real.sqrt 2 * (L / Real.pi) ^ 2) * (1 + k) ^ 2 := by
      unfold helmGreenGradConst
      refine max_le ?_ ?_
      · have h1 : 2 * L / Real.pi ≤ 2 * L / Real.pi * (1 + k) ^ 2 := by
          have : (0 : ℝ) ≤ 2 * L / Real.pi := by positivity
          nlinarith
        have h2 : (0 : ℝ) ≤ 2 * Real.sqrt 2 * (L / Real.pi) ^ 2 * (1 + k) ^ 2 := by positivity
        linarith
      · have h1 : 2 * Real.sqrt 2 * (L / Real.pi) ^ 2 * k ≤
            2 * Real.sqrt 2 * (L / Real.pi) ^ 2 * (1 + k) ^ 2 :=
          mul_le_mul_of_nonneg_left hk_le (by positivity)
        have h2 : (0 : ℝ) ≤ 2 * L / Real.pi * (1 + k) ^ 2 := by positivity
        linarith
    have hle_c : 2 * L / Real.pi + 2 * Real.sqrt 2 * (L / Real.pi) ^ 2 ≤
        convHelmGreenPolyCoeff L :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact hgrad.trans (mul_le_mul_of_nonneg_right hle_c (sq_nonneg _))

/-- `k`-independent polynomial prefactor for `convHelmK0 L k ≤ convHelmK0PolyCoeff L * (1 + k)²`. -/
def convHelmK0PolyCoeff (L : ℝ) : ℝ :=
  convHelmGreenPolyCoeff L * convHelmVolConst L

lemma one_le_convHelmK0PolyCoeff (L : ℝ) : 1 ≤ convHelmK0PolyCoeff L :=
  one_le_mul_of_one_le_of_one_le (one_le_convHelmGreenPolyCoeff L) (one_le_convHelmVolConst L)

lemma convHelmK0PolyCoeff_pos (L : ℝ) : 0 < convHelmK0PolyCoeff L :=
  lt_of_lt_of_le zero_lt_one (one_le_convHelmK0PolyCoeff L)

lemma convHelmK0_le_poly {L k : ℝ} (hL : 0 < L) (hk : 0 ≤ k) :
    convHelmK0 L k ≤ convHelmK0PolyCoeff L * (1 + k) ^ 2 := by
  unfold convHelmK0 convHelmK0PolyCoeff
  calc convHelmGreenConst L k * convHelmVolConst L
      ≤ (convHelmGreenPolyCoeff L * (1 + k) ^ 2) * convHelmVolConst L :=
        mul_le_mul_of_nonneg_right (convHelmGreenConst_le_poly hL hk) (convHelmVolConst_pos L).le
    _ = convHelmGreenPolyCoeff L * convHelmVolConst L * (1 + k) ^ 2 := by ring

/-- Combined `C(closedBox3 L) × H¹(Q_L)` norm of the Helmholtz lift `weakHelmLift(g)`. -/
def helmLiftC1Norm {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) : ℝ :=
  max ‖weakHelmLiftCB hL hk g hg‖ ‖h1GradLp L (weakHelmLiftH1 hL k g hg)‖

lemma helmLiftC1Norm_nonneg {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) : 0 ≤ helmLiftC1Norm hL hk g hg :=
  le_trans (norm_nonneg _) (le_max_left _ _)

lemma abs_weakHelmLiftC_le_helmLiftC1Norm {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) {x : R3} (hx : x ∈ closedBox3 L) :
    |weakHelmLiftC L k g x| ≤ helmLiftC1Norm hL hk g hg := by
  have h1 : |weakHelmLiftC L k g x| ≤ ‖weakHelmLiftCB hL hk g hg‖ := by
    simpa [weakHelmLiftCB, Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (weakHelmLiftCB hL hk g hg) ⟨x, hx⟩
  exact h1.trans (le_max_left _ _)

lemma norm_h1GradLp_weakHelmLiftH1_le {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    ‖h1GradLp L (weakHelmLiftH1 hL k g hg)‖ ≤ helmLiftC1Norm hL hk g hg :=
  le_max_right _ _

/-- Polynomial-in-`k` (`O((1 + k)⁻²)`) small-data contraction threshold for the 3D nonlinear
convection / magnetic Helmholtz problem. -/
def convHelmRadius (L M_A M_q : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  1 / (16 * convHelmK0 L k * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1))

lemma convHelmRadius_pos {L M_A M_q k : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) :
    0 < convHelmRadius L M_A M_q N k := by
  unfold convHelmRadius
  have hK := convHelmK0_pos L k
  positivity

lemma convHelmRadius_le_one_sixteenth {L M_A M_q k : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) :
    convHelmRadius L M_A M_q N k ≤ 1 / 16 := by
  unfold convHelmRadius
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have hK := one_le_convHelmK0 L k
  have hN : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith
  have hM : (1 : ℝ) ≤ M_A + M_q + 1 := by linarith
  have h1 : (1 : ℝ) ≤ convHelmK0 L k * ((N : ℝ) + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hK hN
  have h2 : (1 : ℝ) ≤ convHelmK0 L k * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) :=
    one_le_mul_of_one_le_of_one_le h1 hM
  linarith

/-- `k`-independent polynomial lower-bound prefactor for `convHelmRadius`:
`convHelmRadiusPolyCoeff L M_A M_q N / (1 + k)² ≤ convHelmRadius L M_A M_q N k`. -/
def convHelmRadiusPolyCoeff (L M_A M_q : ℝ) (N : ℕ) : ℝ :=
  1 / (16 * convHelmK0PolyCoeff L * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1))

lemma convHelmRadiusPolyCoeff_pos {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) :
    0 < convHelmRadiusPolyCoeff L M_A M_q N := by
  unfold convHelmRadiusPolyCoeff
  have := convHelmK0PolyCoeff_pos L
  positivity

lemma convHelmRadiusPolyCoeff_div_le {L M_A M_q k : ℝ} (hL : 0 < L) (hk : 0 ≤ k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) :
    convHelmRadiusPolyCoeff L M_A M_q N / (1 + k) ^ 2 ≤ convHelmRadius L M_A M_q N k := by
  unfold convHelmRadiusPolyCoeff convHelmRadius
  rw [div_div]
  refine one_div_le_one_div_of_le (by have := convHelmK0_pos L k; positivity) ?_
  have hK := convHelmK0_le_poly hL hk
  have hmul := mul_le_mul_of_nonneg_right hK
    (show 0 ≤ 16 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) by positivity)
  linarith

/-- Vector-valued convection coefficient `∑_{j=1}^N u(x)^j • A_j(x)`. -/
def chNonlinVec (N : ℕ) (A : ℕ → R3 → R3) (u : R3 → ℝ) (x : R3) : R3 :=
  ∑ j ∈ Finset.Icc 1 N, (u x) ^ j • A j x

/-- Scalar reaction nonlinearity `∑_{j=1}^N q_{j+1}(x) u(x)^{j+1}`. -/
def chNonlinReact (N : ℕ) (q : ℕ → R3 → ℝ) (u : R3 → ℝ) (x : R3) : ℝ :=
  ∑ j ∈ Finset.Icc 1 N, q (j + 1) x * (u x) ^ (j + 1)

lemma continuous_chNonlinVec {N : ℕ} {A : ℕ → R3 → R3}
    (hA : ∀ j ∈ Finset.Icc 1 N, Continuous (A j)) {u : R3 → ℝ} (hu : Continuous u) :
    Continuous (chNonlinVec N A u) := by
  unfold chNonlinVec
  exact ch_cont_finset_sum _ fun j hj => (hu.pow j).smul (hA j hj)

lemma continuous_chNonlinReact {N : ℕ} {q : ℕ → R3 → ℝ}
    (hq : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1))) {u : R3 → ℝ} (hu : Continuous u) :
    Continuous (chNonlinReact N q u) := by
  unfold chNonlinReact
  exact ch_cont_finset_sum _ fun j hj => (hq j hj).mul (hu.pow (j + 1))

/-- Nonlinear fixed-point operator `T_{A,q,k}(f) = -((∑ u^j A_j) · ∇u + ∑ q_{j+1} u^{j+1})`
on `Lp ℝ 2 (μBox3 L)`, where `u = weakHelmLiftC + helmGreenC_L2 f` and
`∇u = ∇(weakHelmLiftH1) + ∇(helmGreenH10_L2 f)`. -/
def convHelmOp {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (f : Lp ℝ 2 (μBox3 L)) : Lp ℝ 2 (μBox3 L) :=
  -(chDotLp L (chNonlinVec N A
      (fun x => weakHelmLiftC L k g x + helmGreenC_L2 hL k f x))
      (continuous_chNonlinVec hA_c
        ((continuous_weakHelmLiftC hL hk hg).add (continuous_helmGreenC_L2 hL hk f)))
      (h1GradLp L (weakHelmLiftH1 hL k g hg + (helmGreenH10_L2 hL k f).1)) +
    (memLp_two_μBox3_of_continuous L
      (continuous_chNonlinReact hq_c
        ((continuous_weakHelmLiftC hL hk hg).add (continuous_helmGreenC_L2 hL hk f)))).toLp
      (chNonlinReact N q (fun x => weakHelmLiftC L k g x + helmGreenC_L2 hL k f x)))

/-- Explicit quadratic constant for `convHelmOp` (`k`-independent!). -/
def convHelmQuadConst (L M_A M_q : ℝ) (N : ℕ) : ℝ :=
  4 * ((N : ℝ) + 1) * (M_A + M_q + 1) * convHelmVolConst L

lemma convHelmQuadConst_nonneg {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) :
    0 ≤ convHelmQuadConst L M_A M_q N := by
  unfold convHelmQuadConst
  have := convHelmVolConst_pos L
  positivity

private lemma ch_norm_nonlin_le_quad {L M_A M_q r : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A)
    (hMq : 0 ≤ M_q) (hr : 0 ≤ r) (h2r : 2 * r ≤ 1) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {uC : R3 → ℝ} (huC : Continuous uC) (hu_b : ∀ x ∈ closedBox3 L, |uC x| ≤ 2 * r)
    {G : Lp R3 2 (μBox3 L)} (hG_b : ‖G‖ ≤ 2 * r) :
    ‖-(chDotLp L (chNonlinVec N A uC) (continuous_chNonlinVec hA_c huC) G +
      (memLp_two_μBox3_of_continuous L (continuous_chNonlinReact hq_c huC)).toLp
        (chNonlinReact N q uC))‖ ≤ convHelmQuadConst L M_A M_q N * r ^ 2 := by
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by rw [Nat.card_Icc]; simp
  have hvec_b : ∀ x ∈ closedBox3 L, ‖chNonlinVec N A uC x‖ ≤ (N : ℝ) * (2 * r) * M_A := by
    intro x hx; unfold chNonlinVec
    calc ‖∑ j ∈ Finset.Icc 1 N, (uC x) ^ j • A j x‖
        ≤ ∑ j ∈ Finset.Icc 1 N, ‖(uC x) ^ j • A j x‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 N, (2 * r) * M_A := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
          have hpow := (pow_le_pow_left₀ (abs_nonneg _) (hu_b x hx) j).trans
            ((pow_le_pow_of_le_one (by positivity) h2r hj1).trans_eq (pow_one _))
          exact mul_le_mul hpow (hA_b j hj x hx) (norm_nonneg _) (by positivity)
      _ = (N : ℝ) * (2 * r) * M_A := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hreact_b : ∀ x ∈ closedBox3 L,
      |chNonlinReact N q uC x| ≤ (N : ℝ) * M_q * (2 * r) ^ 2 := by
    intro x hx; unfold chNonlinReact
    calc |∑ j ∈ Finset.Icc 1 N, q (j + 1) x * (uC x) ^ (j + 1)|
        ≤ ∑ j ∈ Finset.Icc 1 N, |q (j + 1) x * (uC x) ^ (j + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 N, M_q * (2 * r) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hj2 : 2 ≤ j + 1 := by omega
          rw [abs_mul, abs_pow]
          have hpow := (pow_le_pow_left₀ (abs_nonneg _) (hu_b x hx) (j + 1)).trans
            (pow_le_pow_of_le_one (by positivity) h2r hj2)
          exact mul_le_mul (hq_b j hj x hx) hpow (pow_nonneg (abs_nonneg _) _) hMq
      _ = (N : ℝ) * M_q * (2 * r) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hdot : ‖chDotLp L (chNonlinVec N A uC) (continuous_chNonlinVec hA_c huC) G‖ ≤
      4 * (N : ℝ) * M_A * r ^ 2 := by
    calc _ ≤ ((N : ℝ) * (2 * r) * M_A) * ‖G‖ :=
          norm_chDotLp_le (by positivity) (continuous_chNonlinVec hA_c huC) hvec_b G
      _ ≤ ((N : ℝ) * (2 * r) * M_A) * (2 * r) := mul_le_mul_of_nonneg_left hG_b (by positivity)
      _ = 4 * (N : ℝ) * M_A * r ^ 2 := by ring
  have hre : ‖(memLp_two_μBox3_of_continuous L (continuous_chNonlinReact hq_c huC)).toLp
      (chNonlinReact N q uC)‖ ≤ 4 * (N : ℝ) * M_q * convHelmVolConst L * r ^ 2 := by
    calc _ ≤ ((N : ℝ) * M_q * (2 * r) ^ 2) * Real.sqrt (L ^ 3) :=
          norm_chToLp_continuous_le hL (by positivity) (continuous_chNonlinReact hq_c huC) hreact_b
      _ ≤ ((N : ℝ) * M_q * (2 * r) ^ 2) * convHelmVolConst L :=
          mul_le_mul_of_nonneg_left (sqrt_cube_le_convHelmVolConst L) (by positivity)
      _ = 4 * (N : ℝ) * M_q * convHelmVolConst L * r ^ 2 := by ring
  rw [norm_neg]
  have hV1 := one_le_convHelmVolConst L
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hV_nn : 0 ≤ convHelmVolConst L := (convHelmVolConst_pos L).le
  refine (norm_add_le _ _).trans ?_
  have h1 : 4 * (N : ℝ) * M_A * r ^ 2 ≤ 4 * (N : ℝ) * M_A * convHelmVolConst L * r ^ 2 := by
    have := le_mul_of_one_le_right (show 0 ≤ 4 * (N : ℝ) * M_A * r ^ 2 by positivity) hV1
    linarith
  unfold convHelmQuadConst
  have hsum_le : (N : ℝ) * (M_A + M_q) ≤ ((N : ℝ) + 1) * (M_A + M_q + 1) := by nlinarith
  have h4 : 4 * ((N : ℝ) * (M_A + M_q)) * convHelmVolConst L ≤
      4 * (((N : ℝ) + 1) * (M_A + M_q + 1)) * convHelmVolConst L := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg r)
  linarith

private lemma convHelmOp_u_grad_bounds {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) {f : Lp ℝ 2 (μBox3 L)}
    (hf : ‖f‖ ≤ helmLiftC1Norm hL hk g hg / (2 * convHelmGreenConst L k)) :
    (∀ x ∈ closedBox3 L,
        |weakHelmLiftC L k g x + helmGreenC_L2 hL k f x| ≤ 2 * helmLiftC1Norm hL hk g hg) ∧
      ‖h1GradLp L (weakHelmLiftH1 hL k g hg + (helmGreenH10_L2 hL k f).1)‖ ≤
        2 * helmLiftC1Norm hL hk g hg := by
  set r := helmLiftC1Norm hL hk g hg
  have hG_pos : 0 < convHelmGreenConst L k := convHelmGreenConst_pos L k
  constructor
  · intro x hx
    have h1 : |weakHelmLiftC L k g x| ≤ r := abs_weakHelmLiftC_le_helmLiftC1Norm hL hk hg hx
    have h2 : |helmGreenC_L2 hL k f x| ≤ r / 2 := by
      calc |helmGreenC_L2 hL k f x|
          ≤ helmGreenLinfConst L k * ‖f‖ := abs_helmGreenC_L2_le hL hk f x
        _ ≤ convHelmGreenConst L k * (r / (2 * convHelmGreenConst L k)) :=
            mul_le_mul (helmGreenLinfConst_le_convHelmGreenConst L k) hf (norm_nonneg _) hG_pos.le
        _ = r / 2 := by field_simp [hG_pos.ne']
    calc |weakHelmLiftC L k g x + helmGreenC_L2 hL k f x|
        ≤ |weakHelmLiftC L k g x| + |helmGreenC_L2 hL k f x| := abs_add_le _ _
      _ ≤ r + r / 2 := add_le_add h1 h2
      _ ≤ 2 * r := by linarith [helmLiftC1Norm_nonneg hL hk g hg]
  · rw [map_add]
    have h1 : ‖h1GradLp L (weakHelmLiftH1 hL k g hg)‖ ≤ r :=
      norm_h1GradLp_weakHelmLiftH1_le hL hk hg
    have h2 : ‖h1GradLp L (helmGreenH10_L2 hL k f).1‖ ≤ r / 2 := by
      calc ‖h1GradLp L (helmGreenH10_L2 hL k f).1‖
          ≤ helmGreenGradConst L k * ‖f‖ := norm_h1GradLp_helmGreenH10_L2_le hL hk f
        _ ≤ convHelmGreenConst L k * (r / (2 * convHelmGreenConst L k)) :=
            mul_le_mul (helmGreenGradConst_le_convHelmGreenConst L k) hf (norm_nonneg _) hG_pos.le
        _ = r / 2 := by field_simp [hG_pos.ne']
    calc ‖h1GradLp L (weakHelmLiftH1 hL k g hg) + h1GradLp L (helmGreenH10_L2 hL k f).1‖
        ≤ ‖h1GradLp L (weakHelmLiftH1 hL k g hg)‖ + ‖h1GradLp L (helmGreenH10_L2 hL k f).1‖ :=
          norm_add_le _ _
      _ ≤ r + r / 2 := add_le_add h1 h2
      _ ≤ 2 * r := by linarith [helmLiftC1Norm_nonneg hL hk g hg]

lemma norm_convHelmOp_le {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (h2r : 2 * helmLiftC1Norm hL hk g hg ≤ 1)
    {f : Lp ℝ 2 (μBox3 L)}
    (hf : ‖f‖ ≤ helmLiftC1Norm hL hk g hg / (2 * convHelmGreenConst L k)) :
    ‖convHelmOp hL hk N hA_c hq_c hg f‖ ≤
      convHelmQuadConst L M_A M_q N * helmLiftC1Norm hL hk g hg ^ 2 := by
  have ⟨hu_b, hgrad_b⟩ := convHelmOp_u_grad_bounds hL hk hg hf
  unfold convHelmOp
  exact ch_norm_nonlin_le_quad hL hMA hMq (helmLiftC1Norm_nonneg hL hk g hg) h2r N
    hA_c hA_b hq_c hq_b
    ((continuous_weakHelmLiftC hL hk hg).add (continuous_helmGreenC_L2 hL hk f)) hu_b hgrad_b

lemma norm_convHelmOp_sub_le {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (h2r : 2 * helmLiftC1Norm hL hk g hg ≤ 1)
    {f₁ f₂ : Lp ℝ 2 (μBox3 L)}
    (hf₁ : ‖f₁‖ ≤ helmLiftC1Norm hL hk g hg / (2 * convHelmGreenConst L k))
    (hf₂ : ‖f₂‖ ≤ helmLiftC1Norm hL hk g hg / (2 * convHelmGreenConst L k)) :
    ‖convHelmOp hL hk N hA_c hq_c hg f₁ - convHelmOp hL hk N hA_c hq_c hg f₂‖ ≤
      2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k *
        helmLiftC1Norm hL hk g hg * ‖f₁ - f₂‖ := by
  set r := helmLiftC1Norm hL hk g hg
  set d := ‖f₁ - f₂‖
  have hr_nn : 0 ≤ r := helmLiftC1Norm_nonneg hL hk g hg
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hG_pos : 0 < convHelmGreenConst L k := convHelmGreenConst_pos L k
  have ⟨hu₁_b, hgrad₁_b⟩ := convHelmOp_u_grad_bounds hL hk hg hf₁
  have ⟨hu₂_b, _⟩ := convHelmOp_u_grad_bounds hL hk hg hf₂
  set u₁ : R3 → ℝ := fun x => weakHelmLiftC L k g x + helmGreenC_L2 hL k f₁ x
  set u₂ : R3 → ℝ := fun x => weakHelmLiftC L k g x + helmGreenC_L2 hL k f₂ x
  have hu₁ : Continuous u₁ :=
    (continuous_weakHelmLiftC hL hk hg).add (continuous_helmGreenC_L2 hL hk f₁)
  have hu₂ : Continuous u₂ :=
    (continuous_weakHelmLiftC hL hk hg).add (continuous_helmGreenC_L2 hL hk f₂)
  set G₁ : Lp R3 2 (μBox3 L) :=
    h1GradLp L (weakHelmLiftH1 hL k g hg + (helmGreenH10_L2 hL k f₁).1)
  set G₂ : Lp R3 2 (μBox3 L) :=
    h1GradLp L (weakHelmLiftH1 hL k g hg + (helmGreenH10_L2 hL k f₂).1)
  have hdu : ∀ x : R3, |u₁ x - u₂ x| ≤ convHelmGreenConst L k * d := fun x => by
    have hpt : u₁ x - u₂ x = helmGreenC_L2 hL k (f₁ - f₂) x := by
      dsimp only [u₁, u₂]; rw [helmGreenC_L2_sub hL hk]; ring
    rw [hpt]
    exact (abs_helmGreenC_L2_le hL hk (f₁ - f₂) x).trans
      (mul_le_mul_of_nonneg_right (helmGreenLinfConst_le_convHelmGreenConst L k) hd_nn)
  have hdG : ‖G₁ - G₂‖ ≤ convHelmGreenConst L k * d := by
    have hGeq : G₁ - G₂ = h1GradLp L (helmGreenH10_L2 hL k (f₁ - f₂)).1 := by
      dsimp only [G₁, G₂]
      rw [helmGreenH10_L2_sub hL hk, Submodule.coe_sub, map_add, map_add, map_sub]
      abel
    rw [hGeq]
    exact (norm_h1GradLp_helmGreenH10_L2_le hL hk (f₁ - f₂)).trans
      (mul_le_mul_of_nonneg_right (helmGreenGradConst_le_convHelmGreenConst L k) hd_nn)
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by rw [Nat.card_Icc]; simp
  have hsplit : convHelmOp hL hk N hA_c hq_c hg f₁ - convHelmOp hL hk N hA_c hq_c hg f₂ =
      -(chDotLp L (fun x => chNonlinVec N A u₁ x - chNonlinVec N A u₂ x)
          ((continuous_chNonlinVec hA_c hu₁).sub (continuous_chNonlinVec hA_c hu₂)) G₁ +
        chDotLp L (chNonlinVec N A u₂) (continuous_chNonlinVec hA_c hu₂) (G₁ - G₂) +
        (memLp_two_μBox3_of_continuous L
          ((continuous_chNonlinReact hq_c hu₁).sub (continuous_chNonlinReact hq_c hu₂))).toLp
          (fun x => chNonlinReact N q u₁ x - chNonlinReact N q u₂ x)) := by
    rw [chDotLp_sub_left (continuous_chNonlinVec hA_c hu₁) (continuous_chNonlinVec hA_c hu₂) G₁,
      chDotLp_sub_right (continuous_chNonlinVec hA_c hu₂) G₁ G₂,
      chToLp_sub_continuous (continuous_chNonlinReact hq_c hu₁)
        (continuous_chNonlinReact hq_c hu₂)]
    unfold convHelmOp; abel
  have hdv_b : ∀ x ∈ closedBox3 L,
      ‖chNonlinVec N A u₁ x - chNonlinVec N A u₂ x‖ ≤
        (N : ℝ) * (N : ℝ) * M_A * convHelmGreenConst L k * d := fun x hx => by
    unfold chNonlinVec; rw [← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.Icc 1 N, ((u₁ x) ^ j • A j x - (u₂ x) ^ j • A j x)‖
        ≤ ∑ j ∈ Finset.Icc 1 N, ‖(u₁ x) ^ j • A j x - (u₂ x) ^ j • A j x‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 N, (N : ℝ) * M_A * convHelmGreenConst L k * d := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
          have hp := abs_pow_sub_pow_le (by positivity) (hu₁_b x hx) (hu₂_b x hx) j
          have hpow1 : (2 * r) ^ (j - 1) ≤ 1 := pow_le_one₀ (by positivity) h2r
          have h1 : |(u₁ x) ^ j - (u₂ x) ^ j| ≤ (N : ℝ) * convHelmGreenConst L k * d := by
            calc |(u₁ x) ^ j - (u₂ x) ^ j|
                ≤ (j : ℝ) * (2 * r) ^ (j - 1) * |u₁ x - u₂ x| := hp
              _ ≤ (N : ℝ) * 1 * (convHelmGreenConst L k * d) :=
                  mul_le_mul (mul_le_mul hjN hpow1 (pow_nonneg (by positivity) _)
                    (Nat.cast_nonneg N)) (hdu x) (abs_nonneg _) (by positivity)
              _ = (N : ℝ) * convHelmGreenConst L k * d := by ring
          calc |(u₁ x) ^ j - (u₂ x) ^ j| * ‖A j x‖
              ≤ ((N : ℝ) * convHelmGreenConst L k * d) * M_A :=
                mul_le_mul h1 (hA_b j hj x hx) (norm_nonneg _) (by positivity)
            _ = (N : ℝ) * M_A * convHelmGreenConst L k * d := by ring
      _ = (N : ℝ) * (N : ℝ) * M_A * convHelmGreenConst L k * d := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hT1 : ‖chDotLp L (fun x => chNonlinVec N A u₁ x - chNonlinVec N A u₂ x)
      ((continuous_chNonlinVec hA_c hu₁).sub (continuous_chNonlinVec hA_c hu₂)) G₁‖ ≤
      (N : ℝ) * (N : ℝ) * M_A * convHelmGreenConst L k * (2 * r) * d := by
    calc _ ≤ ((N : ℝ) * (N : ℝ) * M_A * convHelmGreenConst L k * d) * ‖G₁‖ :=
          norm_chDotLp_le (by positivity) _ hdv_b G₁
      _ ≤ ((N : ℝ) * (N : ℝ) * M_A * convHelmGreenConst L k * d) * (2 * r) :=
          mul_le_mul_of_nonneg_left hgrad₁_b (by positivity)
      _ = _ := by ring
  have hv₂_b : ∀ x ∈ closedBox3 L, ‖chNonlinVec N A u₂ x‖ ≤ (N : ℝ) * (2 * r) * M_A :=
    fun x hx => by
    unfold chNonlinVec
    calc ‖∑ j ∈ Finset.Icc 1 N, (u₂ x) ^ j • A j x‖
        ≤ ∑ j ∈ Finset.Icc 1 N, ‖(u₂ x) ^ j • A j x‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 N, (2 * r) * M_A := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
          have hpow := (pow_le_pow_left₀ (abs_nonneg _) (hu₂_b x hx) j).trans
            ((pow_le_pow_of_le_one (by positivity) h2r hj1).trans_eq (pow_one _))
          exact mul_le_mul hpow (hA_b j hj x hx) (norm_nonneg _) (by positivity)
      _ = (N : ℝ) * (2 * r) * M_A := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hT2 : ‖chDotLp L (chNonlinVec N A u₂) (continuous_chNonlinVec hA_c hu₂) (G₁ - G₂)‖ ≤
      (N : ℝ) * M_A * convHelmGreenConst L k * (2 * r) * d := by
    calc _ ≤ ((N : ℝ) * (2 * r) * M_A) * ‖G₁ - G₂‖ :=
          norm_chDotLp_le (by positivity) _ hv₂_b (G₁ - G₂)
      _ ≤ ((N : ℝ) * (2 * r) * M_A) * (convHelmGreenConst L k * d) :=
          mul_le_mul_of_nonneg_left hdG (by positivity)
      _ = _ := by ring
  have hdr_b : ∀ x ∈ closedBox3 L,
      |chNonlinReact N q u₁ x - chNonlinReact N q u₂ x| ≤
        (N : ℝ) * ((N : ℝ) + 1) * M_q * (2 * r) * convHelmGreenConst L k * d := fun x hx => by
    unfold chNonlinReact; rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.Icc 1 N, (q (j + 1) x * (u₁ x) ^ (j + 1) - q (j + 1) x * (u₂ x) ^ (j + 1))|
        ≤ ∑ j ∈ Finset.Icc 1 N,
            |q (j + 1) x * (u₁ x) ^ (j + 1) - q (j + 1) x * (u₂ x) ^ (j + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 N, ((N : ℝ) + 1) * M_q * (2 * r) * convHelmGreenConst L k * d := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjN : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
            have : j ≤ N := (Finset.mem_Icc.mp hj).2; exact_mod_cast Nat.add_le_add_right this 1
          rw [← mul_sub, abs_mul]
          have hp := abs_pow_sub_pow_le (by positivity) (hu₁_b x hx) (hu₂_b x hx) (j + 1)
          rw [Nat.add_sub_cancel] at hp
          have hpow : (2 * r) ^ j ≤ 2 * r :=
            (pow_le_pow_of_le_one (by positivity) h2r hj1).trans_eq (pow_one _)
          have h1 : |(u₁ x) ^ (j + 1) - (u₂ x) ^ (j + 1)| ≤
              ((N : ℝ) + 1) * (2 * r) * convHelmGreenConst L k * d := by
            calc _ ≤ ((j + 1 : ℕ) : ℝ) * (2 * r) ^ j * |u₁ x - u₂ x| := hp
              _ ≤ (((N : ℝ) + 1) * (2 * r)) * (convHelmGreenConst L k * d) :=
                  mul_le_mul (mul_le_mul hjN hpow (pow_nonneg (by positivity) _) (by positivity))
                    (hdu x) (abs_nonneg _) (by positivity)
              _ = _ := by ring
          calc |q (j + 1) x| * |(u₁ x) ^ (j + 1) - (u₂ x) ^ (j + 1)|
              ≤ M_q * (((N : ℝ) + 1) * (2 * r) * convHelmGreenConst L k * d) :=
                mul_le_mul (hq_b j hj x hx) h1 (abs_nonneg _) hMq
            _ = _ := by ring
      _ = (N : ℝ) * ((N : ℝ) + 1) * M_q * (2 * r) * convHelmGreenConst L k * d := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hT3 : ‖(memLp_two_μBox3_of_continuous L
      ((continuous_chNonlinReact hq_c hu₁).sub (continuous_chNonlinReact hq_c hu₂))).toLp
      (fun x => chNonlinReact N q u₁ x - chNonlinReact N q u₂ x)‖ ≤
      (N : ℝ) * ((N : ℝ) + 1) * M_q * convHelmK0 L k * (2 * r) * d := by
    calc _ ≤ ((N : ℝ) * ((N : ℝ) + 1) * M_q * (2 * r) * convHelmGreenConst L k * d) *
          Real.sqrt (L ^ 3) :=
          norm_chToLp_continuous_le hL (by positivity)
            ((continuous_chNonlinReact hq_c hu₁).sub (continuous_chNonlinReact hq_c hu₂)) hdr_b
      _ ≤ ((N : ℝ) * ((N : ℝ) + 1) * M_q * (2 * r) * convHelmGreenConst L k * d) *
          convHelmVolConst L :=
          mul_le_mul_of_nonneg_left (sqrt_cube_le_convHelmVolConst L) (by positivity)
      _ = (N : ℝ) * ((N : ℝ) + 1) * M_q * convHelmK0 L k * (2 * r) * d := by
          unfold convHelmK0; ring
  rw [hsplit, norm_neg]
  have hGK := convHelmGreenConst_le_convHelmK0 L k
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hK_nn : 0 ≤ convHelmK0 L k := (convHelmK0_pos L k).le
  have h12 : (N : ℝ) * (N : ℝ) * M_A * convHelmGreenConst L k * (2 * r) * d +
      (N : ℝ) * M_A * convHelmGreenConst L k * (2 * r) * d ≤
      (N : ℝ) * ((N : ℝ) + 1) * M_A * convHelmK0 L k * (2 * r) * d := by
    have hcoeff : (N : ℝ) * ((N : ℝ) + 1) * M_A * (2 * r) * d ≥ 0 := by positivity
    nlinarith
  have hsum : (N : ℝ) * ((N : ℝ) + 1) * M_A * convHelmK0 L k * (2 * r) * d +
      (N : ℝ) * ((N : ℝ) + 1) * M_q * convHelmK0 L k * (2 * r) * d ≤
      2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k * r * d := by
    have h1 : (N : ℝ) * ((N : ℝ) + 1) * (M_A + M_q) ≤ ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) := by
      nlinarith
    have h2 : 0 ≤ convHelmK0 L k * (2 * r) * d := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    linarith
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith

/-- **Unconditional Small-Data Banach Fixed-Point Existence & Uniqueness in `Lp ℝ 2 (μBox3 L)`:** -/
theorem exists_unique_convHelm_fixedPoint
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k) :
    ∃! f : Lp ℝ 2 (μBox3 L),
      ‖f‖ ≤ helmLiftC1Norm hL hk g hg / (2 * convHelmGreenConst L k) ∧
      f = convHelmOp hL hk N hA_c hq_c hg f := by
  set r := helmLiftC1Norm hL hk g hg
  set ρ := r / (2 * convHelmGreenConst L k)
  have hr_nn : 0 ≤ r := helmLiftC1Norm_nonneg hL hk g hg
  have hG_pos : 0 < convHelmGreenConst L k := convHelmGreenConst_pos L k
  have hV_pos : 0 < convHelmVolConst L := convHelmVolConst_pos L
  have hK_pos : 0 < convHelmK0 L k := convHelmK0_pos L k
  have h2r : 2 * r ≤ 1 := by
    have h := hsm.trans (convHelmRadius_le_one_sixteenth (L := L) (k := k) hMA hMq N)
    linarith
  let B : Set (Lp ℝ 2 (μBox3 L)) := Metric.closedBall 0 ρ
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have hT_mem : ∀ f : Lp ℝ 2 (μBox3 L), f ∈ B → convHelmOp hL hk N hA_c hq_c hg f ∈ B := by
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
    have hq_bd := norm_convHelmOp_le hL hk hMA hMq N hA_c hA_b hq_c hq_b hg h2r hf
    have hcoeff : convHelmQuadConst L M_A M_q N * r ≤ 1 / (2 * convHelmGreenConst L k) := by
      have h1 : convHelmQuadConst L M_A M_q N * r ≤
          convHelmQuadConst L M_A M_q N * convHelmRadius L M_A M_q N k :=
        mul_le_mul_of_nonneg_left hsm (convHelmQuadConst_nonneg hMA hMq N)
      refine h1.trans ?_
      unfold convHelmQuadConst convHelmRadius convHelmK0
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hfac : 4 * ((N : ℝ) + 1) * (M_A + M_q + 1) * convHelmVolConst L *
          (1 / (16 * (convHelmGreenConst L k * convHelmVolConst L) * ((N : ℝ) + 1) ^ 2 *
            (M_A + M_q + 1))) =
          1 / (4 * convHelmGreenConst L k * ((N : ℝ) + 1)) := by
        have hM_ne : M_A + M_q + 1 ≠ 0 := by positivity
        have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hG_pos.ne', hV_pos.ne', hM_ne, hN_ne]; ring
      rw [hfac]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    calc ‖convHelmOp hL hk N hA_c hq_c hg f‖
        ≤ convHelmQuadConst L M_A M_q N * r ^ 2 := hq_bd
      _ = (convHelmQuadConst L M_A M_q N * r) * r := by ring
      _ ≤ (1 / (2 * convHelmGreenConst L k)) * r := mul_le_mul_of_nonneg_right hcoeff hr_nn
      _ = ρ := by dsimp only [ρ]; ring
  let T : B → B := fun f => ⟨convHelmOp hL hk N hA_c hq_c hg f.1, hT_mem f.1 f.2⟩
  have hcontr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
    refine ⟨NNReal.coe_lt_coe.mp (by norm_num : (1 / 2 : ℝ) < 1),
      LipschitzWith.of_dist_le_mul fun f₁ f₂ => ?_⟩
    change dist (convHelmOp hL hk N hA_c hq_c hg f₁.1) (convHelmOp hL hk N hA_c hq_c hg f₂.1) ≤
      (1 / 2 : ℝ) * dist f₁.1 f₂.1
    rw [dist_eq_norm, dist_eq_norm]
    have h1 := mem_closedBall_zero_iff.mp f₁.2
    have h2 := mem_closedBall_zero_iff.mp f₂.2
    have hlip := norm_convHelmOp_sub_le hL hk hMA hMq N hA_c hA_b hq_c hq_b hg h2r h1 h2
    have hcoeff : 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k * r ≤ 1 / 2 := by
      have hbound := mul_le_mul_of_nonneg_left hsm (by positivity :
        0 ≤ 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k)
      refine hbound.trans ?_
      unfold convHelmRadius
      have hM_ne : M_A + M_q + 1 ≠ 0 := by positivity
      have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
      have heq : 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k *
          (1 / (16 * convHelmK0 L k * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1))) = 1 / 8 := by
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

/-- Unique small-data `L²(μBox3 L)` source `f^* = (-Δ - k²) u` of the nonlinear convection
Helmholtz BVP. -/
def weakConvHelmSolF
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k) : Lp ℝ 2 (μBox3 L) :=
  (exists_unique_convHelm_fixedPoint hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm).choose

lemma weakConvHelmSolF_norm_le
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k) :
    ‖weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm‖ ≤
      helmLiftC1Norm hL hk g hg / (2 * convHelmGreenConst L k) :=
  (exists_unique_convHelm_fixedPoint hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm).choose_spec.1.1

lemma weakConvHelmSolF_eq
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k) :
    weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm =
      convHelmOp hL hk N hA_c hq_c hg
        (weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm) :=
  (exists_unique_convHelm_fixedPoint hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm).choose_spec.1.2

/-- Continuous realization `u_C = weakHelmLiftC + helmGreenC_L2 f^*`. -/
def weakConvHelmSolC
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k) (x : R3) : ℝ :=
  weakHelmLiftC L k g x +
    helmGreenC_L2 hL k (weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm) x

/-- Weak `H¹(Q_L)` realization `u_H = weakHelmLiftH1 + helmGreenH10_L2 f^*`. -/
def weakConvHelmSolH1
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k) : H1Box3 L :=
  weakHelmLiftH1 hL k g hg +
    (helmGreenH10_L2 hL k (weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm)).1

theorem weakConvHelmSolH1_sub_mem
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k) :
    weakConvHelmSolH1 hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm -
      embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL := by
  unfold weakConvHelmSolH1
  have heq : weakHelmLiftH1 hL k g hg +
      (helmGreenH10_L2 hL k (weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm)).1 -
      embH1 L hL g (hg.of_le (by norm_num)) =
      (weakHelmLiftH1 hL k g hg - embH1 L hL g (hg.of_le (by norm_num))) +
      (helmGreenH10_L2 hL k (weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm)).1 := by
    abel
  rw [heq]
  exact (H10Box3 L hL).add_mem (weakHelmLiftH1_sub_mem hL k hg) (helmGreenH10_L2 hL k _).2

/-- **Exact Weak Nonlinear Convection / Magnetic Helmholtz PDE on ALL of `H10Box3 L hL`:** -/
theorem weakConvHelmSolH1_weak_pde
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k)
    (φ : H10Box3 L hL) :
    ⟪h1GradLp L (weakConvHelmSolH1 hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm),
      h1GradLp L φ.1⟫_ℝ -
    k ^ 2 * ⟪h1ValLp L (weakConvHelmSolH1 hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm),
      h1ValLp L φ.1⟫_ℝ -
    ⟪weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm, h1ValLp L φ.1⟫_ℝ = 0 := by
  unfold weakConvHelmSolH1
  rw [map_add, map_add, inner_add_left, inner_add_left]
  have h1 := weakHelmLiftH1_helmholtz hL hk hg φ
  have h2 := helmGreenH10_L2_weak_helmholtz hL hk
    (weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm) φ
  linarith

/-- **Full Weak `H¹(Q_L)` Small-Solution Uniqueness:**
Any weak `H¹` solution `w` with `w - embH1 g ∈ H10Box3 L hL`, continuous value `wC` bounded by
`2 r`, `‖∇w‖_{L²} ≤ 2 r`, solving the weak nonlinear convection Helmholtz PDE MUST equal
`weakConvHelmSolH1`! -/
theorem weakConvHelmSolH1_unique_of_weak_pde
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k)
    {w : H1Box3 L} {wC : R3 → ℝ} (hwC : Continuous wC)
    (hw_val : h1ValLp L w = (memLp_two_μBox3_of_continuous L hwC).toLp wC)
    (hw_tr : w - embH1 L hL g (hg.of_le (by norm_num)) ∈ H10Box3 L hL)
    (hw_b : ∀ x ∈ closedBox3 L, |wC x| ≤ 2 * helmLiftC1Norm hL hk g hg)
    (hw_g : ‖h1GradLp L w‖ ≤ 2 * helmLiftC1Norm hL hk g hg)
    (hw_pde : ∀ φ : H10Box3 L hL,
      ⟪h1GradLp L w, h1GradLp L φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp L w, h1ValLp L φ.1⟫_ℝ +
        ⟪chDotLp L (chNonlinVec N A wC) (continuous_chNonlinVec hA_c hwC) (h1GradLp L w) +
          (memLp_two_μBox3_of_continuous L (continuous_chNonlinReact hq_c hwC)).toLp
            (chNonlinReact N q wC), h1ValLp L φ.1⟫_ℝ = 0) :
    w = weakConvHelmSolH1 hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm := by
  set r := helmLiftC1Norm hL hk g hg
  have hr_nn : 0 ≤ r := helmLiftC1Norm_nonneg hL hk g hg
  have h2r : 2 * r ≤ 1 := by
    have h := hsm.trans (convHelmRadius_le_one_sixteenth (L := L) (k := k) hMA hMq N); linarith
  set fw : Lp ℝ 2 (μBox3 L) :=
    -(chDotLp L (chNonlinVec N A wC) (continuous_chNonlinVec hA_c hwC) (h1GradLp L w) +
      (memLp_two_μBox3_of_continuous L (continuous_chNonlinReact hq_c hwC)).toLp
        (chNonlinReact N q wC))
  have hv_mem : (w - weakHelmLiftH1 hL k g hg) - (helmGreenH10_L2 hL k fw).1 ∈ H10Box3 L hL := by
    have h1 : w - weakHelmLiftH1 hL k g hg ∈ H10Box3 L hL := by
      have heq : w - weakHelmLiftH1 hL k g hg =
          (w - embH1 L hL g (hg.of_le (by norm_num))) -
            (weakHelmLiftH1 hL k g hg - embH1 L hL g (hg.of_le (by norm_num))) := by abel
      rw [heq]
      exact (H10Box3 L hL).sub_mem hw_tr (weakHelmLiftH1_sub_mem hL k hg)
    exact (H10Box3 L hL).sub_mem h1 (helmGreenH10_L2 hL k fw).2
  let z1 : H1Box3 L := (w - weakHelmLiftH1 hL k g hg) - (helmGreenH10_L2 hL k fw).1
  let fc : R3 → ℝ := fun x => wC x - weakHelmLiftC L k g x - helmGreenC_L2 hL k fw x
  have hfc_c : Continuous fc :=
    (hwC.sub (continuous_weakHelmLiftC hL hk hg)).sub (continuous_helmGreenC_L2 hL hk fw)
  have hz_val : h1ValLp L z1 = (memLp_two_μBox3_of_continuous L hfc_c).toLp fc := by
    dsimp only [z1]
    rw [map_sub, map_sub, hw_val, h1ValLp_weakHelmLiftH1_eq hL hk hg,
      h1ValLp_helmGreenH10_L2_eq hL hk fw]
    apply Lp.ext
    filter_upwards [
      Lp.coeFn_sub
        ((memLp_two_μBox3_of_continuous L hwC).toLp wC -
          (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).toLp
            (weakHelmLiftC L k g))
        ((memLp_two_μBox3_of_continuous L (continuous_helmGreenC_L2 hL hk fw)).toLp
          (helmGreenC_L2 hL k fw)),
      Lp.coeFn_sub ((memLp_two_μBox3_of_continuous L hwC).toLp wC)
        ((memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).toLp
          (weakHelmLiftC L k g)),
      (memLp_two_μBox3_of_continuous L hwC).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L (continuous_helmGreenC_L2 hL hk fw)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L hfc_c).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5, h6]
  have hz_pde : ∀ φ : H10Box3 L hL,
      ⟪h1GradLp L z1, h1GradLp L φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp L z1, h1ValLp L φ.1⟫_ℝ = 0 := by
    intro φ
    dsimp only [z1]
    rw [map_sub, map_sub, map_sub, map_sub, inner_sub_left, inner_sub_left, inner_sub_left,
      inner_sub_left]
    have hp1 := hw_pde φ
    have hp2 := weakHelmLiftH1_helmholtz hL hk hg φ
    have hp3 := helmGreenH10_L2_weak_helmholtz hL hk fw φ
    have hfw_inner : ⟪fw, h1ValLp L φ.1⟫_ℝ =
        -⟪chDotLp L (chNonlinVec N A wC) (continuous_chNonlinVec hA_c hwC) (h1GradLp L w) +
          (memLp_two_μBox3_of_continuous L (continuous_chNonlinReact hq_c hwC)).toLp
            (chNonlinReact N q wC), h1ValLp L φ.1⟫_ℝ := inner_neg_left _ _
    linarith
  have ⟨hz0, hfc0⟩ := eq_zero_of_H10_weak_helmholtz_zero hL hk ⟨z1, hv_mem⟩ hfc_c hz_val hz_pde
  have hw_eq : w = weakHelmLiftH1 hL k g hg + (helmGreenH10_L2 hL k fw).1 := by
    have hsub : w - (weakHelmLiftH1 hL k g hg + (helmGreenH10_L2 hL k fw).1) = 0 := by
      have hrew : w - (weakHelmLiftH1 hL k g hg + (helmGreenH10_L2 hL k fw).1) = z1 := by
        dsimp only [z1]; abel
      rw [hrew]; exact hz0
    exact sub_eq_zero.mp hsub
  have hwC_eq : ∀ x ∈ closedBox3 L, wC x = weakHelmLiftC L k g x + helmGreenC_L2 hL k fw x := by
    intro x hx
    have h0 := hfc0 x hx
    dsimp only [fc] at h0
    linarith
  have hfw_fp : fw = convHelmOp hL hk N hA_c hq_c hg fw := by
    unfold convHelmOp
    conv_lhs => dsimp only [fw]
    rw [← hw_eq]
    congr 1; congr 1
    · refine chDotLp_congr_on_closedBox3 _ _ (fun x hx => ?_) _
      unfold chNonlinVec
      refine Finset.sum_congr rfl fun j _ => by dsimp only; rw [hwC_eq x hx]
    · refine chToLp_congr_on_closedBox3 (continuous_chNonlinReact hq_c hwC)
        (continuous_chNonlinReact hq_c
          ((continuous_weakHelmLiftC hL hk hg).add (continuous_helmGreenC_L2 hL hk fw)))
        (fun x hx => ?_)
      unfold chNonlinReact
      refine Finset.sum_congr rfl fun j _ => by rw [hwC_eq x hx, Pi.add_apply]
  -- Bound `‖fw‖ ≤ r / (2 * convHelmGreenConst L k)`:
  have hfw_norm : ‖fw‖ ≤ r / (2 * convHelmGreenConst L k) := by
    have hfw_quad : ‖fw‖ ≤ convHelmQuadConst L M_A M_q N * r ^ 2 :=
      ch_norm_nonlin_le_quad hL hMA hMq hr_nn h2r N hA_c hA_b hq_c hq_b hwC hw_b hw_g
    have hG_pos := convHelmGreenConst_pos L k
    have hV_pos := convHelmVolConst_pos L
    have hcoeff : convHelmQuadConst L M_A M_q N * r ≤ 1 / (2 * convHelmGreenConst L k) := by
      have h1 := mul_le_mul_of_nonneg_left hsm (convHelmQuadConst_nonneg (L := L) hMA hMq N)
      refine h1.trans ?_
      unfold convHelmQuadConst convHelmRadius convHelmK0
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hM_ne : M_A + M_q + 1 ≠ 0 := by positivity
      have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
      have hfac : 4 * ((N : ℝ) + 1) * (M_A + M_q + 1) * convHelmVolConst L *
          (1 / (16 * (convHelmGreenConst L k * convHelmVolConst L) * ((N : ℝ) + 1) ^ 2 *
            (M_A + M_q + 1))) = 1 / (4 * convHelmGreenConst L k * ((N : ℝ) + 1)) := by
        field_simp [hG_pos.ne', hV_pos.ne', hM_ne, hN_ne]; ring
      rw [hfac]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    calc ‖fw‖ ≤ convHelmQuadConst L M_A M_q N * r ^ 2 := hfw_quad
      _ = (convHelmQuadConst L M_A M_q N * r) * r := by ring
      _ ≤ (1 / (2 * convHelmGreenConst L k)) * r := mul_le_mul_of_nonneg_right hcoeff hr_nn
      _ = r / (2 * convHelmGreenConst L k) := by ring
  have hfw_eq : fw = weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm :=
    (exists_unique_convHelm_fixedPoint hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm).choose_spec.2
      fw ⟨hfw_norm, hfw_fp⟩
  rw [hw_eq, hfw_eq]; rfl

/-- **Realizable Weak DtN Pairing for 3D Nonlinear Convection / Magnetic Helmholtz:**
`weakConvHelmDtN(A, q, k; g, h) := ⟪∇u_H, ∇h⟫ - k² ⟪u_H, h⟫ - ⟪f^*, h⟫`. -/
def weakConvHelmDtN
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k)
    (h : H1Box3 L) : ℝ :=
  ⟪h1GradLp L (weakConvHelmSolH1 hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm), h1GradLp L h⟫_ℝ -
    k ^ 2 * ⟪h1ValLp L (weakConvHelmSolH1 hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm),
      h1ValLp L h⟫_ℝ -
    ⟪weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm, h1ValLp L h⟫_ℝ

/-- Exact boundary-trace invariance of `weakConvHelmDtN` in the test function `h`. -/
theorem weakConvHelmDtN_congr_test
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k)
    {h₁ h₂ : H1Box3 L} (hd : h₁ - h₂ ∈ H10Box3 L hL) :
    weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm h₁ =
      weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm h₂ := by
  have hpde := weakConvHelmSolH1_weak_pde hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm ⟨h₁ - h₂, hd⟩
  unfold weakConvHelmDtN
  dsimp only at hpde ⊢
  rw [map_sub, map_sub, inner_sub_right, inner_sub_right, inner_sub_right] at hpde
  linarith

/-- Exact Helmholtz-test formula for `weakConvHelmDtN`: for any `C²` Helmholtz test `h`
(`helmOpR k h = 0` on `closedBox3 L`),
`weakConvHelmDtN(A, q, k; g, embH1 h) = (⟪∇u₀, ∇h⟫ - k² ⟪u₀, h⟫) - ⟪f^*, h⟫`. -/
theorem weakConvHelmDtN_helmholtz_test_eq
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k)
    {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) (hhelm : ∀ x ∈ closedBox3 L, helmOpR k h x = 0) :
    weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
        (embH1 L hL h (hh.of_le (by norm_num))) =
      ⟪h1GradLp L (weakHelmLiftH1 hL k g hg),
        h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ -
      k ^ 2 * ⟪h1ValLp L (weakHelmLiftH1 hL k g hg),
        h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ -
      ⟪weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm,
        h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ := by
  unfold weakConvHelmDtN weakConvHelmSolH1
  rw [map_add, map_add, inner_add_left, inner_add_left]
  have horth : ⟪h1GradLp L (helmGreenH10_L2 hL k
      (weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm)).1,
      h1GradLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ -
      k ^ 2 * ⟪h1ValLp L (helmGreenH10_L2 hL k
        (weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm)).1,
        h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ = 0 := by
    rw [real_inner_comm (h1GradLp L _), real_inner_comm (h1ValLp L _),
      ← weakHelmLiftH1_eq_of_helmholtz hL hh hhelm]
    exact weakHelmLiftH1_helmholtz hL hk hh _
  linarith

/-- **One-Line Nonlinear Helmholtz Alessandrini Identity:** -/
theorem weakConvHelmDtN_alessandrini
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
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
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k)
    {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) (hhelm : ∀ x ∈ closedBox3 L, helmOpR k h x = 0) :
    weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
        (embH1 L hL h (hh.of_le (by norm_num))) -
      weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
        (embH1 L hL h (hh.of_le (by norm_num))) =
      ⟪weakConvHelmSolF hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm -
          weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm,
        h1ValLp L (embH1 L hL h (hh.of_le (by norm_num)))⟫_ℝ := by
  rw [weakConvHelmDtN_helmholtz_test_eq hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm hh hhelm,
    weakConvHelmDtN_helmholtz_test_eq hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm hh hhelm,
    inner_sub_left]
  ring

end WeakConvHelmSolver3D

/-! ### Section 3: Inductive Leading-Order `L²` Approximation, Polarization & Test-Swap Engine -/

section HigherOrderConvHelmLinearization3D

/-- Polynomial-in-`k` (`O((1 + k)²)`) leading-order linearization remainder constant. -/
def convHelmRemConst (L M_A M_q : ℝ) (N m : ℕ) (k : ℝ) : ℝ :=
  4 * (2 : ℝ) ^ (m + 2) * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k *
    convHelmQuadConst L M_A M_q N

lemma convHelmRemConst_nonneg {L M_A M_q k : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N m : ℕ) :
    0 ≤ convHelmRemConst L M_A M_q N m k := by
  unfold convHelmRemConst
  have hK := convHelmK0_pos L k
  have hQ := convHelmQuadConst_nonneg (L := L) hMA hMq N
  positivity

/-- `k`-independent prefactor for `convHelmRemConst L M_A M_q N m k ≤ C_rem * (1 + k)²`. -/
def convHelmRemPolyCoeff (L M_A M_q : ℝ) (N m : ℕ) : ℝ :=
  4 * (2 : ℝ) ^ (m + 2) * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0PolyCoeff L *
    convHelmQuadConst L M_A M_q N

lemma convHelmRemPolyCoeff_nonneg {L M_A M_q : ℝ} (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N m : ℕ) :
    0 ≤ convHelmRemPolyCoeff L M_A M_q N m := by
  unfold convHelmRemPolyCoeff
  have hK := convHelmK0PolyCoeff_pos L
  have hQ := convHelmQuadConst_nonneg (L := L) hMA hMq N
  positivity

lemma convHelmRemConst_le_poly {L M_A M_q k : ℝ} (hL : 0 < L) (hk : 0 ≤ k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N m : ℕ) :
    convHelmRemConst L M_A M_q N m k ≤ convHelmRemPolyCoeff L M_A M_q N m * (1 + k) ^ 2 := by
  unfold convHelmRemConst convHelmRemPolyCoeff
  have hK := convHelmK0_le_poly hL hk
  have hQ := convHelmQuadConst_nonneg (L := L) hMA hMq N
  have hmul := mul_le_mul_of_nonneg_left hK
    (show 0 ≤ 4 * (2 : ℝ) ^ (m + 2) * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_right hmul hQ
  linarith

private lemma norm_convHelmOp_media_diff_le
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) {m : ℕ} (_hm : m ∈ Finset.Icc 1 N)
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
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (h2r : 2 * helmLiftC1Norm hL hk g hg ≤ 1)
    {f : Lp ℝ 2 (μBox3 L)}
    (hf : ‖f‖ ≤ helmLiftC1Norm hL hk g hg / (2 * convHelmGreenConst L k)) :
    ‖convHelmOp hL hk N hB_c hp_c hg f - convHelmOp hL hk N hA_c hq_c hg f‖ ≤
      2 * (N : ℝ) * (M_A + M_q + 1) * convHelmVolConst L *
        (2 * helmLiftC1Norm hL hk g hg) ^ (m + 1) := by
  set r := helmLiftC1Norm hL hk g hg
  have hr_nn : 0 ≤ r := helmLiftC1Norm_nonneg hL hk g hg
  have ⟨hu_b, hgrad_b⟩ := convHelmOp_u_grad_bounds hL hk hg hf
  set uC : R3 → ℝ := fun x => weakHelmLiftC L k g x + helmGreenC_L2 hL k f x
  have huC : Continuous uC :=
    (continuous_weakHelmLiftC hL hk hg).add (continuous_helmGreenC_L2 hL hk f)
  set G : Lp R3 2 (μBox3 L) :=
    h1GradLp L (weakHelmLiftH1 hL k g hg + (helmGreenH10_L2 hL k f).1)
  have hdiff_eq : convHelmOp hL hk N hB_c hp_c hg f - convHelmOp hL hk N hA_c hq_c hg f =
      chDotLp L (fun x => chNonlinVec N A uC x - chNonlinVec N B uC x)
        ((continuous_chNonlinVec hA_c huC).sub (continuous_chNonlinVec hB_c huC)) G +
      (memLp_two_μBox3_of_continuous L
        ((continuous_chNonlinReact hq_c huC).sub (continuous_chNonlinReact hp_c huC))).toLp
        (fun x => chNonlinReact N q uC x - chNonlinReact N p uC x) := by
    rw [chDotLp_sub_left (continuous_chNonlinVec hA_c huC) (continuous_chNonlinVec hB_c huC) G,
      chToLp_sub_continuous (continuous_chNonlinReact hq_c huC)
        (continuous_chNonlinReact hp_c huC)]
    unfold convHelmOp; abel
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by rw [Nat.card_Icc]; simp
  have hv_b : ∀ x ∈ closedBox3 L,
      ‖chNonlinVec N A uC x - chNonlinVec N B uC x‖ ≤
        (N : ℝ) * (2 * M_A) * (2 * r) ^ m := fun x hx => by
    unfold chNonlinVec; rw [← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.Icc 1 N, ((uC x) ^ j • A j x - (uC x) ^ j • B j x)‖
        ≤ ∑ j ∈ Finset.Icc 1 N, ‖(uC x) ^ j • A j x - (uC x) ^ j • B j x‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 N, (2 * M_A) * (2 * r) ^ m := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← smul_sub]
          by_cases hlt : j < m
          · rw [heqA j (Finset.mem_Icc.mp hj).1 hlt x hx, sub_self, smul_zero, norm_zero]
            positivity
          · have hge : m ≤ j := Nat.le_of_not_lt hlt
            rw [norm_smul, Real.norm_eq_abs, abs_pow]
            have hpow := (pow_le_pow_left₀ (abs_nonneg _) (hu_b x hx) j).trans
              (pow_le_pow_of_le_one (by positivity) h2r hge)
            have hAB : ‖A j x - B j x‖ ≤ 2 * M_A :=
              (norm_sub_le _ _).trans (by linarith [hA_b j hj x hx, hB_b j hj x hx])
            calc |uC x| ^ j * ‖A j x - B j x‖
                ≤ (2 * r) ^ m * (2 * M_A) :=
                  mul_le_mul hpow hAB (norm_nonneg _) (by positivity)
              _ = _ := by ring
      _ = (N : ℝ) * (2 * M_A) * (2 * r) ^ m := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hr_b : ∀ x ∈ closedBox3 L,
      |chNonlinReact N q uC x - chNonlinReact N p uC x| ≤
        (N : ℝ) * (2 * M_q) * (2 * r) ^ (m + 1) := fun x hx => by
    unfold chNonlinReact; rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.Icc 1 N,
            (q (j + 1) x * (uC x) ^ (j + 1) - p (j + 1) x * (uC x) ^ (j + 1))|
        ≤ ∑ j ∈ Finset.Icc 1 N,
            |q (j + 1) x * (uC x) ^ (j + 1) - p (j + 1) x * (uC x) ^ (j + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 N, (2 * M_q) * (2 * r) ^ (m + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← sub_mul]
          by_cases hlt : j < m
          · rw [heqq j (Finset.mem_Icc.mp hj).1 hlt x hx, sub_self, zero_mul, abs_zero]
            positivity
          · have hge : m + 1 ≤ j + 1 := by omega
            rw [abs_mul, abs_pow]
            have hpow := (pow_le_pow_left₀ (abs_nonneg _) (hu_b x hx) (j + 1)).trans
              (pow_le_pow_of_le_one (by positivity) h2r hge)
            have hqp : |q (j + 1) x - p (j + 1) x| ≤ 2 * M_q :=
              (abs_sub _ _).trans (by linarith [hq_b j hj x hx, hp_b j hj x hx])
            exact mul_le_mul hqp hpow (pow_nonneg (abs_nonneg _) _) (by positivity)
      _ = (N : ℝ) * (2 * M_q) * (2 * r) ^ (m + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have h1 : ‖chDotLp L (fun x => chNonlinVec N A uC x - chNonlinVec N B uC x)
      ((continuous_chNonlinVec hA_c huC).sub (continuous_chNonlinVec hB_c huC)) G‖ ≤
      2 * (N : ℝ) * M_A * (2 * r) ^ (m + 1) := by
    calc _ ≤ ((N : ℝ) * (2 * M_A) * (2 * r) ^ m) * ‖G‖ :=
          norm_chDotLp_le (by positivity) _ hv_b G
      _ ≤ ((N : ℝ) * (2 * M_A) * (2 * r) ^ m) * (2 * r) :=
          mul_le_mul_of_nonneg_left hgrad_b (by positivity)
      _ = 2 * (N : ℝ) * M_A * (2 * r) ^ (m + 1) := by rw [pow_succ]; ring
  have h2 : ‖(memLp_two_μBox3_of_continuous L
      ((continuous_chNonlinReact hq_c huC).sub (continuous_chNonlinReact hp_c huC))).toLp
      (fun x => chNonlinReact N q uC x - chNonlinReact N p uC x)‖ ≤
      2 * (N : ℝ) * M_q * convHelmVolConst L * (2 * r) ^ (m + 1) := by
    calc _ ≤ ((N : ℝ) * (2 * M_q) * (2 * r) ^ (m + 1)) * Real.sqrt (L ^ 3) :=
          norm_chToLp_continuous_le hL (by positivity)
            ((continuous_chNonlinReact hq_c huC).sub (continuous_chNonlinReact hp_c huC)) hr_b
      _ ≤ ((N : ℝ) * (2 * M_q) * (2 * r) ^ (m + 1)) * convHelmVolConst L :=
          mul_le_mul_of_nonneg_left (sqrt_cube_le_convHelmVolConst L) (by positivity)
      _ = _ := by ring
  rw [hdiff_eq]
  have hV1 := one_le_convHelmVolConst L
  have h1V : 2 * (N : ℝ) * M_A * (2 * r) ^ (m + 1) ≤
      2 * (N : ℝ) * M_A * convHelmVolConst L * (2 * r) ^ (m + 1) := by
    have := le_mul_of_one_le_right
      (show 0 ≤ 2 * (N : ℝ) * M_A * (2 * r) ^ (m + 1) by positivity) hV1
    linarith
  have hnn : 0 ≤ 2 * (N : ℝ) * convHelmVolConst L * (2 * r) ^ (m + 1) := by
    have := convHelmVolConst_pos L; positivity
  refine (norm_add_le _ _).trans ?_
  linarith

private lemma convHelm_media_pert_decomp
    {L k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k) (N : ℕ) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 N)
    {A B : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j))
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (fB : Lp ℝ 2 (μBox3 L)) :
    let u0 := weakHelmLiftC L k g
    let hu0 := continuous_weakHelmLiftC hL hk hg
    let G0 := h1GradLp L (weakHelmLiftH1 hL k g hg)
    let uB : R3 → ℝ := fun x => u0 x + helmGreenC_L2 hL k fB x
    let huB : Continuous uB := hu0.add (continuous_helmGreenC_L2 hL hk fB)
    let GB : Lp R3 2 (μBox3 L) :=
      h1GradLp L (weakHelmLiftH1 hL k g hg + (helmGreenH10_L2 hL k fB).1)
    let leadV : R3 → R3 := fun x => (u0 x) ^ m • (A m x - B m x)
    let leadR : R3 → ℝ := fun x => (q (m + 1) x - p (m + 1) x) * (u0 x) ^ (m + 1)
    let vBm : R3 → R3 := fun x => (uB x) ^ m • (A m x - B m x)
    let dV_hi : R3 → R3 := fun x => (chNonlinVec N A uB x - chNonlinVec N B uB x) - vBm x
    let dV_m : R3 → R3 := fun x => ((uB x) ^ m - (u0 x) ^ m) • (A m x - B m x)
    let dR_all : R3 → ℝ := fun x => (chNonlinReact N q uB x - chNonlinReact N p uB x) - leadR x
    (convHelmOp hL hk N hB_c hp_c hg fB - convHelmOp hL hk N hA_c hq_c hg fB) -
      (chDotLp L leadV ((hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))) G0 +
        (memLp_two_μBox3_of_continuous L
          (((hq_c m hm).sub (hp_c m hm)).mul (hu0.pow (m + 1)))).toLp leadR) =
      chDotLp L dV_hi (((continuous_chNonlinVec hA_c huB).sub (continuous_chNonlinVec hB_c huB)).sub
          ((huB.pow m).smul ((hA_c m hm).sub (hB_c m hm)))) GB +
      chDotLp L dV_m (((huB.pow m).sub (hu0.pow m)).smul ((hA_c m hm).sub (hB_c m hm))) GB +
      chDotLp L leadV ((hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))) (GB - G0) +
      (memLp_two_μBox3_of_continuous L
        (((continuous_chNonlinReact hq_c huB).sub (continuous_chNonlinReact hp_c huB)).sub
          (((hq_c m hm).sub (hp_c m hm)).mul (hu0.pow (m + 1))))).toLp dR_all := by
  intro u0 hu0 G0 uB huB GB leadV leadR vBm dV_hi dV_m dR_all
  have hvBm_c : Continuous vBm := (huB.pow m).smul ((hA_c m hm).sub (hB_c m hm))
  have hleadV_c : Continuous leadV := (hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))
  have hleadR_c : Continuous leadR := ((hq_c m hm).sub (hp_c m hm)).mul (hu0.pow (m + 1))
  have hV_hi : chDotLp L dV_hi (((continuous_chNonlinVec hA_c huB).sub
      (continuous_chNonlinVec hB_c huB)).sub hvBm_c) GB =
      (chDotLp L (chNonlinVec N A uB) (continuous_chNonlinVec hA_c huB) GB -
        chDotLp L (chNonlinVec N B uB) (continuous_chNonlinVec hB_c huB) GB) -
      chDotLp L vBm hvBm_c GB := by
    have h1 := chDotLp_sub_left (L := L)
      (V₁ := fun x => chNonlinVec N A uB x - chNonlinVec N B uB x) (V₂ := vBm)
      ((continuous_chNonlinVec hA_c huB).sub (continuous_chNonlinVec hB_c huB)) hvBm_c GB
    have h2 := chDotLp_sub_left (L := L)
      (V₁ := chNonlinVec N A uB) (V₂ := chNonlinVec N B uB)
      (continuous_chNonlinVec hA_c huB) (continuous_chNonlinVec hB_c huB) GB
    exact h1.trans (by rw [h2])
  have hV_m : chDotLp L dV_m (((huB.pow m).sub (hu0.pow m)).smul
      ((hA_c m hm).sub (hB_c m hm))) GB =
      chDotLp L vBm hvBm_c GB - chDotLp L leadV hleadV_c GB := by
    have hpt : ∀ x ∈ closedBox3 L, dV_m x = vBm x - leadV x := fun x _ => by
      dsimp only [dV_m, vBm, leadV]; exact sub_smul _ _ _
    exact (chDotLp_congr_on_closedBox3 _ (hvBm_c.sub hleadV_c) hpt GB).trans
      (chDotLp_sub_left hvBm_c hleadV_c GB)
  have hV_G : chDotLp L leadV hleadV_c (GB - G0) =
      chDotLp L leadV hleadV_c GB - chDotLp L leadV hleadV_c G0 :=
    chDotLp_sub_right hleadV_c GB G0
  have hR_all : (memLp_two_μBox3_of_continuous L
      (((continuous_chNonlinReact hq_c huB).sub (continuous_chNonlinReact hp_c huB)).sub
        hleadR_c)).toLp dR_all =
      ((memLp_two_μBox3_of_continuous L (continuous_chNonlinReact hq_c huB)).toLp
          (chNonlinReact N q uB) -
        (memLp_two_μBox3_of_continuous L (continuous_chNonlinReact hp_c huB)).toLp
          (chNonlinReact N p uB)) -
      (memLp_two_μBox3_of_continuous L hleadR_c).toLp leadR := by
    have h1 := chToLp_sub_continuous (L := L)
      (f₁ := fun x => chNonlinReact N q uB x - chNonlinReact N p uB x) (f₂ := leadR)
      ((continuous_chNonlinReact hq_c huB).sub (continuous_chNonlinReact hp_c huB)) hleadR_c
    have h2 := chToLp_sub_continuous (L := L)
      (f₁ := chNonlinReact N q uB) (f₂ := chNonlinReact N p uB)
      (continuous_chNonlinReact hq_c huB) (continuous_chNonlinReact hp_c huB)
    exact h1.trans (by rw [h2])
  rw [hV_hi, hV_m, hV_G, hR_all]
  unfold convHelmOp; abel

private lemma convHelm_media_pert_approx_L2
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) {m : ℕ} (hm : m ∈ Finset.Icc 1 N)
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
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (h2r : 2 * helmLiftC1Norm hL hk g hg ≤ 1)
    {fB : Lp ℝ 2 (μBox3 L)}
    (hfB_bd : ‖fB‖ ≤ helmLiftC1Norm hL hk g hg / (2 * convHelmGreenConst L k))
    (hfB_quad : ‖fB‖ ≤ convHelmQuadConst L M_A M_q N * helmLiftC1Norm hL hk g hg ^ 2) :
    let u0 := weakHelmLiftC L k g
    let hu0 := continuous_weakHelmLiftC hL hk hg
    let G0 := h1GradLp L (weakHelmLiftH1 hL k g hg)
    let leadV : R3 → R3 := fun x => (u0 x) ^ m • (A m x - B m x)
    let leadR : R3 → ℝ := fun x => (q (m + 1) x - p (m + 1) x) * (u0 x) ^ (m + 1)
    let M0 := ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k * convHelmQuadConst L M_A M_q N
    ‖(convHelmOp hL hk N hB_c hp_c hg fB - convHelmOp hL hk N hA_c hq_c hg fB) -
        (chDotLp L leadV ((hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))) G0 +
          (memLp_two_μBox3_of_continuous L
            (((hq_c m hm).sub (hp_c m hm)).mul (hu0.pow (m + 1)))).toLp leadR)‖ ≤
      3 * M0 * (2 * helmLiftC1Norm hL hk g hg) ^ (m + 2) := by
  intro u0 hu0 G0 leadV leadR M0
  set r := helmLiftC1Norm hL hk g hg
  have hr_nn : 0 ≤ r := helmLiftC1Norm_nonneg hL hk g hg
  set Cq := convHelmQuadConst L M_A M_q N
  have hCq_nn : 0 ≤ Cq := convHelmQuadConst_nonneg hMA hMq N
  have hK_pos : 0 < convHelmK0 L k := convHelmK0_pos L k
  have hG_pos : 0 < convHelmGreenConst L k := convHelmGreenConst_pos L k
  set uB : R3 → ℝ := fun x => u0 x + helmGreenC_L2 hL k fB x
  have huB : Continuous uB := hu0.add (continuous_helmGreenC_L2 hL hk fB)
  set GB : Lp R3 2 (μBox3 L) := h1GradLp L (weakHelmLiftH1 hL k g hg + (helmGreenH10_L2 hL k fB).1)
  have ⟨huB_b, hGB_b⟩ := convHelmOp_u_grad_bounds hL hk hg hfB_bd
  set Cp := convHelmGreenConst L k * Cq
  have hCp_eq : convHelmVolConst L * Cp = convHelmK0 L k * Cq := by
    dsimp only [Cp]; unfold convHelmK0; ring
  have hduB : ∀ x : R3, |uB x - u0 x| ≤ Cp * r ^ 2 := fun x => by
    have hpt : uB x - u0 x = helmGreenC_L2 hL k fB x := by dsimp only [uB]; ring
    rw [hpt]
    calc |helmGreenC_L2 hL k fB x| ≤ helmGreenLinfConst L k * ‖fB‖ :=
          abs_helmGreenC_L2_le hL hk fB x
      _ ≤ convHelmGreenConst L k * (Cq * r ^ 2) :=
          mul_le_mul (helmGreenLinfConst_le_convHelmGreenConst L k) hfB_quad (norm_nonneg _)
            hG_pos.le
      _ = Cp * r ^ 2 := by dsimp only [Cp]; ring
  have hdGB : ‖GB - G0‖ ≤ Cp * r ^ 2 := by
    have hpt : GB - G0 = h1GradLp L (helmGreenH10_L2 hL k fB).1 := by
      dsimp only [GB, G0]; rw [map_add]; abel
    rw [hpt]
    calc ‖h1GradLp L (helmGreenH10_L2 hL k fB).1‖ ≤ helmGreenGradConst L k * ‖fB‖ :=
          norm_h1GradLp_helmGreenH10_L2_le hL hk fB
      _ ≤ convHelmGreenConst L k * (Cq * r ^ 2) :=
          mul_le_mul (helmGreenGradConst_le_convHelmGreenConst L k) hfB_quad (norm_nonneg _)
            hG_pos.le
      _ = Cp * r ^ 2 := by dsimp only [Cp]; ring
  set vBm : R3 → R3 := fun x => (uB x) ^ m • (A m x - B m x)
  have hvBm_c : Continuous vBm := (huB.pow m).smul ((hA_c m hm).sub (hB_c m hm))
  have hleadV_c : Continuous leadV := (hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))
  have hleadR_c : Continuous leadR := ((hq_c m hm).sub (hp_c m hm)).mul (hu0.pow (m + 1))
  set dV_hi : R3 → R3 := fun x => (chNonlinVec N A uB x - chNonlinVec N B uB x) - vBm x
  set dV_m : R3 → R3 := fun x => ((uB x) ^ m - (u0 x) ^ m) • (A m x - B m x)
  set dR_all : R3 → ℝ := fun x => (chNonlinReact N q uB x - chNonlinReact N p uB x) - leadR x
  have hdV_hi_c : Continuous dV_hi :=
    ((continuous_chNonlinVec hA_c huB).sub (continuous_chNonlinVec hB_c huB)).sub hvBm_c
  have hdV_m_c : Continuous dV_m :=
    ((huB.pow m).sub (hu0.pow m)).smul ((hA_c m hm).sub (hB_c m hm))
  have hdR_all_c : Continuous dR_all :=
    ((continuous_chNonlinReact hq_c huB).sub (continuous_chNonlinReact hp_c huB)).sub hleadR_c
  have hP23_eq := convHelm_media_pert_decomp hL hk N hm hA_c hB_c hq_c hp_c hg fB
  have hcard : ((Finset.Icc 1 N).card : ℝ) = (N : ℝ) := by rw [Nat.card_Icc]; simp
  have hdV_hi_b : ∀ x ∈ closedBox3 L, ‖dV_hi x‖ ≤ (N : ℝ) * (2 * M_A) * (2 * r) ^ (m + 1) := by
    intro x hx
    have hrew : dV_hi x = ∑ j ∈ (Finset.Icc 1 N).erase m, (uB x) ^ j • (A j x - B j x) := by
      dsimp only [dV_hi, vBm]; unfold chNonlinVec; rw [← Finset.sum_sub_distrib]
      have h1 : ∀ j, (uB x) ^ j • A j x - (uB x) ^ j • B j x = (uB x) ^ j • (A j x - B j x) :=
        fun j => (smul_sub _ _ _).symm
      simp_rw [h1]; rw [← Finset.add_sum_erase _ _ hm]; abel
    rw [hrew]
    calc ‖∑ j ∈ (Finset.Icc 1 N).erase m, (uB x) ^ j • (A j x - B j x)‖
        ≤ ∑ j ∈ (Finset.Icc 1 N).erase m, ‖(uB x) ^ j • (A j x - B j x)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ (Finset.Icc 1 N).erase m, (2 * M_A) * (2 * r) ^ (m + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hne : j ≠ m := (Finset.mem_erase.mp hj).1
          have hj_in : j ∈ Finset.Icc 1 N := (Finset.mem_erase.mp hj).2
          by_cases hlt : j < m
          · rw [heqA j (Finset.mem_Icc.mp hj_in).1 hlt x hx, sub_self, smul_zero, norm_zero]
            positivity
          · have hge : m + 1 ≤ j := by omega
            rw [norm_smul, Real.norm_eq_abs, abs_pow]
            have hpow := (pow_le_pow_left₀ (abs_nonneg _) (huB_b x hx) j).trans
              (pow_le_pow_of_le_one (by positivity) h2r hge)
            have hAB : ‖A j x - B j x‖ ≤ 2 * M_A :=
              (norm_sub_le _ _).trans (by linarith [hA_b j hj_in x hx, hB_b j hj_in x hx])
            calc |uB x| ^ j * ‖A j x - B j x‖
                ≤ (2 * r) ^ (m + 1) * (2 * M_A) :=
                  mul_le_mul hpow hAB (norm_nonneg _) (by positivity)
              _ = _ := by ring
      _ ≤ (N : ℝ) * (2 * M_A) * (2 * r) ^ (m + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hle_c : (((Finset.Icc 1 N).erase m).card : ℝ) ≤ (N : ℝ) := by
            rw [← hcard]; exact_mod_cast Finset.card_erase_le
          have hnn : 0 ≤ (2 * M_A) * (2 * r) ^ (m + 1) := by positivity
          nlinarith
  have hQ1 : ‖chDotLp L dV_hi hdV_hi_c GB‖ ≤ 2 * (N : ℝ) * M_A * (2 * r) ^ (m + 2) := by
    calc _ ≤ ((N : ℝ) * (2 * M_A) * (2 * r) ^ (m + 1)) * ‖GB‖ :=
          norm_chDotLp_le (by positivity) hdV_hi_c hdV_hi_b GB
      _ ≤ ((N : ℝ) * (2 * M_A) * (2 * r) ^ (m + 1)) * (2 * r) :=
          mul_le_mul_of_nonneg_left hGB_b (by positivity)
      _ = 2 * (N : ℝ) * M_A * (2 * r) ^ (m + 2) := by rw [pow_succ]; ring
  have hdV_m_b : ∀ x ∈ closedBox3 L,
      ‖dV_m x‖ ≤ (m : ℝ) * M_A * Cp * (2 * r) ^ (m + 1) := fun x hx => by
    dsimp only [dV_m]; rw [norm_smul, Real.norm_eq_abs]
    have hu0_b : |u0 x| ≤ 2 * r :=
      (abs_weakHelmLiftC_le_helmLiftC1Norm hL hk hg hx).trans (by linarith)
    have hp := abs_pow_sub_pow_le (by positivity) (huB_b x hx) hu0_b m
    have hp' := hp.trans (mul_le_mul_of_nonneg_left (hduB x) (by positivity))
    have hAB : ‖A m x - B m x‖ ≤ 2 * M_A :=
      (norm_sub_le _ _).trans (by linarith [hA_b m hm x hx, hB_b m hm x hx])
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hpow_id : (2 * r) ^ (m - 1) * (2 * r) ^ 2 = (2 * r) ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    calc |(uB x) ^ m - (u0 x) ^ m| * ‖A m x - B m x‖
        ≤ ((m : ℝ) * (2 * r) ^ (m - 1) * (Cp * r ^ 2)) * (2 * M_A) :=
          mul_le_mul hp' hAB (norm_nonneg _) (by positivity)
      _ = (1 / 2) * (m : ℝ) * M_A * Cp * ((2 * r) ^ (m - 1) * (2 * r) ^ 2) := by ring
      _ = (1 / 2) * (m : ℝ) * M_A * Cp * (2 * r) ^ (m + 1) := by rw [hpow_id]
      _ ≤ (m : ℝ) * M_A * Cp * (2 * r) ^ (m + 1) := by
          have : 0 ≤ (m : ℝ) * M_A * Cp * (2 * r) ^ (m + 1) := by positivity
          linarith
  have hQ2 : ‖chDotLp L dV_m hdV_m_c GB‖ ≤ (m : ℝ) * M_A * Cp * (2 * r) ^ (m + 2) := by
    calc _ ≤ ((m : ℝ) * M_A * Cp * (2 * r) ^ (m + 1)) * ‖GB‖ :=
          norm_chDotLp_le (by positivity) hdV_m_c hdV_m_b GB
      _ ≤ ((m : ℝ) * M_A * Cp * (2 * r) ^ (m + 1)) * (2 * r) :=
          mul_le_mul_of_nonneg_left hGB_b (by positivity)
      _ = (m : ℝ) * M_A * Cp * (2 * r) ^ (m + 2) := by rw [pow_succ]; ring
  have hleadV_b : ∀ x ∈ closedBox3 L, ‖leadV x‖ ≤ (2 * r) ^ m * (2 * M_A) := fun x hx => by
    dsimp only [leadV]; rw [norm_smul, Real.norm_eq_abs, abs_pow]
    have hu0_b : |u0 x| ≤ 2 * r :=
      (abs_weakHelmLiftC_le_helmLiftC1Norm hL hk hg hx).trans (by linarith)
    have hAB : ‖A m x - B m x‖ ≤ 2 * M_A :=
      (norm_sub_le _ _).trans (by linarith [hA_b m hm x hx, hB_b m hm x hx])
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu0_b m) hAB (norm_nonneg _) (by positivity)
  have hQ3 : ‖chDotLp L leadV hleadV_c (GB - G0)‖ ≤ M_A * Cp * (2 * r) ^ (m + 2) := by
    have h1 := norm_chDotLp_le (M := (2 * r) ^ m * (2 * M_A)) (by positivity)
      hleadV_c hleadV_b (GB - G0)
    have h2 : ((2 * r) ^ m * (2 * M_A)) * ‖GB - G0‖ ≤
        ((2 * r) ^ m * (2 * M_A)) * (Cp * r ^ 2) :=
      mul_le_mul_of_nonneg_left hdGB (by positivity)
    have h3 : ((2 * r) ^ m * (2 * M_A)) * (Cp * r ^ 2) =
        (1 / 2) * M_A * Cp * (2 * r) ^ (m + 2) := by
      calc _ = (1 / 2) * M_A * Cp * ((2 * r) ^ m * (2 * r) ^ 2) := by ring
        _ = (1 / 2) * M_A * Cp * (2 * r) ^ (m + 2) := by rw [← pow_add]
    have hnn : 0 ≤ M_A * Cp * (2 * r) ^ (m + 2) := by positivity
    linarith
  have hdR_all_b : ∀ x ∈ closedBox3 L,
      |dR_all x| ≤ (2 * (N : ℝ) * M_q + ((m : ℝ) + 1) * M_q * Cp) * (2 * r) ^ (m + 2) := by
    intro x hx
    have hrew : dR_all x =
        (∑ j ∈ (Finset.Icc 1 N).erase m, (q (j + 1) x - p (j + 1) x) * (uB x) ^ (j + 1)) +
        (q (m + 1) x - p (m + 1) x) * ((uB x) ^ (m + 1) - (u0 x) ^ (m + 1)) := by
      dsimp only [dR_all, leadR]; unfold chNonlinReact; rw [← Finset.sum_sub_distrib]
      have h1 : ∀ j, q (j + 1) x * (uB x) ^ (j + 1) - p (j + 1) x * (uB x) ^ (j + 1) =
          (q (j + 1) x - p (j + 1) x) * (uB x) ^ (j + 1) := fun j => (sub_mul _ _ _).symm
      simp_rw [h1]; rw [← Finset.add_sum_erase _ _ hm]; ring
    rw [hrew]
    have hhi : |∑ j ∈ (Finset.Icc 1 N).erase m, (q (j + 1) x - p (j + 1) x) * (uB x) ^ (j + 1)| ≤
        2 * (N : ℝ) * M_q * (2 * r) ^ (m + 2) := by
      calc _ ≤ ∑ j ∈ (Finset.Icc 1 N).erase m,
            |(q (j + 1) x - p (j + 1) x) * (uB x) ^ (j + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ (Finset.Icc 1 N).erase m, (2 * M_q) * (2 * r) ^ (m + 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hne : j ≠ m := (Finset.mem_erase.mp hj).1
            have hj_in : j ∈ Finset.Icc 1 N := (Finset.mem_erase.mp hj).2
            by_cases hlt : j < m
            · rw [heqq j (Finset.mem_Icc.mp hj_in).1 hlt x hx, sub_self, zero_mul, abs_zero]
              positivity
            · have hge : m + 2 ≤ j + 1 := by omega
              rw [abs_mul, abs_pow]
              have hpow := (pow_le_pow_left₀ (abs_nonneg _) (huB_b x hx) (j + 1)).trans
                (pow_le_pow_of_le_one (by positivity) h2r hge)
              have hqp : |q (j + 1) x - p (j + 1) x| ≤ 2 * M_q :=
                (abs_sub _ _).trans (by linarith [hq_b j hj_in x hx, hp_b j hj_in x hx])
              exact mul_le_mul hqp hpow (pow_nonneg (abs_nonneg _) _) (by positivity)
        _ ≤ 2 * (N : ℝ) * M_q * (2 * r) ^ (m + 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hle_c : (((Finset.Icc 1 N).erase m).card : ℝ) ≤ (N : ℝ) := by
              rw [← hcard]; exact_mod_cast Finset.card_erase_le
            have hnn : 0 ≤ (2 * M_q) * (2 * r) ^ (m + 2) := by positivity
            nlinarith
    have hpert : |(q (m + 1) x - p (m + 1) x) * ((uB x) ^ (m + 1) - (u0 x) ^ (m + 1))| ≤
        ((m : ℝ) + 1) * M_q * Cp * (2 * r) ^ (m + 2) := by
      rw [abs_mul]
      have hu0_b : |u0 x| ≤ 2 * r :=
        (abs_weakHelmLiftC_le_helmLiftC1Norm hL hk hg hx).trans (by linarith)
      have hqp : |q (m + 1) x - p (m + 1) x| ≤ 2 * M_q :=
        (abs_sub _ _).trans (by linarith [hq_b m hm x hx, hp_b m hm x hx])
      have hp := abs_pow_sub_pow_le (by positivity) (huB_b x hx) hu0_b (m + 1)
      rw [Nat.add_sub_cancel] at hp
      have hp' := hp.trans (mul_le_mul_of_nonneg_left (hduB x) (by positivity))
      calc |q (m + 1) x - p (m + 1) x| * |(uB x) ^ (m + 1) - (u0 x) ^ (m + 1)|
          ≤ (2 * M_q) * (((m + 1 : ℕ) : ℝ) * (2 * r) ^ m * (Cp * r ^ 2)) :=
            mul_le_mul hqp hp' (abs_nonneg _) (by positivity)
        _ = (1 / 2) * ((m : ℝ) + 1) * M_q * Cp * ((2 * r) ^ m * (2 * r) ^ 2) := by
            push_cast; ring
        _ = (1 / 2) * ((m : ℝ) + 1) * M_q * Cp * (2 * r) ^ (m + 2) := by rw [← pow_add]
        _ ≤ ((m : ℝ) + 1) * M_q * Cp * (2 * r) ^ (m + 2) := by
            have : 0 ≤ ((m : ℝ) + 1) * M_q * Cp * (2 * r) ^ (m + 2) := by positivity
            linarith
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * (N : ℝ) * M_q * (2 * r) ^ (m + 2) +
            ((m : ℝ) + 1) * M_q * Cp * (2 * r) ^ (m + 2) := add_le_add hhi hpert
      _ = _ := by ring
  have hQ4 : ‖(memLp_two_μBox3_of_continuous L hdR_all_c).toLp dR_all‖ ≤
      (2 * (N : ℝ) * M_q * convHelmVolConst L + ((m : ℝ) + 1) * M_q * convHelmK0 L k * Cq) *
        (2 * r) ^ (m + 2) := by
    calc _ ≤ ((2 * (N : ℝ) * M_q + ((m : ℝ) + 1) * M_q * Cp) * (2 * r) ^ (m + 2)) *
          Real.sqrt (L ^ 3) := norm_chToLp_continuous_le hL (by positivity) hdR_all_c hdR_all_b
      _ ≤ ((2 * (N : ℝ) * M_q + ((m : ℝ) + 1) * M_q * Cp) * (2 * r) ^ (m + 2)) *
          convHelmVolConst L :=
          mul_le_mul_of_nonneg_left (sqrt_cube_le_convHelmVolConst L) (by positivity)
      _ = (2 * (N : ℝ) * M_q * convHelmVolConst L +
            ((m : ℝ) + 1) * M_q * (convHelmVolConst L * Cp)) * (2 * r) ^ (m + 2) := by ring
      _ = _ := by rw [hCp_eq]; ring
  rw [hP23_eq]
  have hV1 := one_le_convHelmVolConst L
  have hK1 := one_le_convHelmK0 L k
  have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hpow_nn : 0 ≤ (2 * r) ^ (m + 2) := by positivity
  have hCp_le : Cp ≤ convHelmK0 L k * Cq :=
    mul_le_mul_of_nonneg_right (convHelmGreenConst_le_convHelmK0 L k) hCq_nn
  have hA_hi : 2 * (N : ℝ) * M_A + 2 * (N : ℝ) * M_q * convHelmVolConst L ≤ Cq := by
    dsimp only [Cq]; unfold convHelmQuadConst
    have h1 : 2 * (N : ℝ) * M_A ≤ 2 * (N : ℝ) * M_A * convHelmVolConst L :=
      le_mul_of_one_le_right (by positivity) hV1
    have h2 : 2 * (N : ℝ) * (M_A + M_q) ≤ 4 * ((N : ℝ) + 1) * (M_A + M_q + 1) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (convHelmVolConst_pos L).le
    linarith
  have hCq_le_M0 : Cq ≤ M0 := by
    dsimp only [M0]
    have ha : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
      rw [sq]; exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hc : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) :=
      one_le_mul_of_one_le_of_one_le ha (by linarith)
    have h1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k :=
      one_le_mul_of_one_le_of_one_le hc hK1
    exact le_mul_of_one_le_left hCq_nn h1
  have hpert_le_M0 : ((m : ℝ) + 1) * M_A * Cp + ((m : ℝ) + 1) * M_q * convHelmK0 L k * Cq ≤ M0 := by
    dsimp only [M0]
    have h1 : ((m : ℝ) + 1) * M_A * Cp ≤ ((m : ℝ) + 1) * M_A * (convHelmK0 L k * Cq) :=
      mul_le_mul_of_nonneg_left hCp_le (by positivity)
    have hm1 : (m : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 2 := by
      rw [sq]
      exact (by linarith : (m : ℝ) + 1 ≤ (N : ℝ) + 1).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    have h2 : ((m : ℝ) + 1) * (M_A + M_q) ≤ ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) :=
      mul_le_mul hm1 (by linarith) (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hK_pos.le hCq_nn)
    linarith
  have hsum_coeff :
      (2 * (N : ℝ) * M_A + (m : ℝ) * M_A * Cp + M_A * Cp +
        (2 * (N : ℝ) * M_q * convHelmVolConst L + ((m : ℝ) + 1) * M_q * convHelmK0 L k * Cq)) ≤
        3 * M0 := by
    have hM0_nn : 0 ≤ M0 := by dsimp only [M0]; positivity
    linarith
  have hsum_mul := mul_le_mul_of_nonneg_right hsum_coeff hpow_nn
  refine ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)).trans ?_
  linarith

/-- **Key Inductive Leading-Order `L²` Approximation (`O(r^{m+2})`):** -/
theorem convHelm_leading_diff_approx_L2
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) {m : ℕ} (hm : m ∈ Finset.Icc 1 N)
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
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k) :
    let fA := weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
    let fB := weakConvHelmSolF hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
    let u0 := weakHelmLiftC L k g
    let hu0 := continuous_weakHelmLiftC hL hk hg
    let G0 := h1GradLp L (weakHelmLiftH1 hL k g hg)
    let leadV : R3 → R3 := fun x => (u0 x) ^ m • (A m x - B m x)
    let leadR : R3 → ℝ := fun x => (q (m + 1) x - p (m + 1) x) * (u0 x) ^ (m + 1)
    ‖(fB - fA) - (chDotLp L leadV ((hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))) G0 +
        (memLp_two_μBox3_of_continuous L (((hq_c m hm).sub (hp_c m hm)).mul (hu0.pow (m + 1)))).toLp
          leadR)‖ ≤
      convHelmRemConst L M_A M_q N m k * helmLiftC1Norm hL hk g hg ^ (m + 2) := by
  intro fA fB u0 hu0 G0 leadV leadR
  set r := helmLiftC1Norm hL hk g hg
  have hr_nn : 0 ≤ r := helmLiftC1Norm_nonneg hL hk g hg
  have h2r : 2 * r ≤ 1 := by
    have h := hsm.trans (convHelmRadius_le_one_sixteenth (L := L) (k := k) hMA hMq N); linarith
  have hfA_bd := weakConvHelmSolF_norm_le hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
  have hfB_bd := weakConvHelmSolF_norm_le hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
  have hfA_eq := weakConvHelmSolF_eq hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
  have hfB_eq := weakConvHelmSolF_eq hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
  set Cq := convHelmQuadConst L M_A M_q N
  set M0 := ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k * Cq
  have hK_pos : 0 < convHelmK0 L k := convHelmK0_pos L k
  have hfB_quad : ‖fB‖ ≤ Cq * r ^ 2 := by
    dsimp only [fB]
    rw [hfB_eq]
    exact norm_convHelmOp_le hL hk hMA hMq N hB_c hB_b hp_c hp_b hg h2r hfB_bd
  have hmedia_bd := norm_convHelmOp_media_diff_le hL hk hMA hMq N hm hA_c hA_b hB_c hB_b
    hq_c hq_b hp_c hp_b heqA heqq hg h2r hfB_bd
  have hlip_AB := norm_convHelmOp_sub_le hL hk hMA hMq N hA_c hA_b hq_c hq_b hg h2r hfB_bd hfA_bd
  have hlip_half : 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k * r ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsm (by positivity :
      0 ≤ 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k)
    refine h1.trans ?_
    unfold convHelmRadius
    have hM_ne : M_A + M_q + 1 ≠ 0 := by positivity
    have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
    have heq : 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k *
        (1 / (16 * convHelmK0 L k * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1))) = 1 / 8 := by
      field_simp [hK_pos.ne', hM_ne, hN_ne]; ring
    linarith
  have hfBA_bd : ‖fB - fA‖ ≤ Cq * (2 * r) ^ (m + 1) := by
    have htri : ‖fB - fA‖ ≤
        ‖convHelmOp hL hk N hB_c hp_c hg fB - convHelmOp hL hk N hA_c hq_c hg fB‖ +
        ‖convHelmOp hL hk N hA_c hq_c hg fB - convHelmOp hL hk N hA_c hq_c hg fA‖ := by
      conv_lhs => dsimp only [fA, fB]; rw [hfB_eq, hfA_eq]
      have hrew : convHelmOp hL hk N hB_c hp_c hg fB - convHelmOp hL hk N hA_c hq_c hg fA =
          (convHelmOp hL hk N hB_c hp_c hg fB - convHelmOp hL hk N hA_c hq_c hg fB) +
          (convHelmOp hL hk N hA_c hq_c hg fB - convHelmOp hL hk N hA_c hq_c hg fA) := by abel
      rw [hrew]; exact norm_add_le _ _
    have hhalf : ‖convHelmOp hL hk N hA_c hq_c hg fB - convHelmOp hL hk N hA_c hq_c hg fA‖ ≤
        (1 / 2) * ‖fB - fA‖ :=
      hlip_AB.trans (mul_le_mul_of_nonneg_right hlip_half (norm_nonneg _))
    have h2m : 2 * (2 * (N : ℝ) * (M_A + M_q + 1) * convHelmVolConst L * (2 * r) ^ (m + 1)) ≤
        Cq * (2 * r) ^ (m + 1) := by
      dsimp only [Cq]; unfold convHelmQuadConst
      have hpos : 0 ≤ (M_A + M_q + 1) * convHelmVolConst L * (2 * r) ^ (m + 1) := by
        have := convHelmVolConst_pos L; positivity
      nlinarith
    linarith
  have hP1 : ‖convHelmOp hL hk N hA_c hq_c hg fB - convHelmOp hL hk N hA_c hq_c hg fA‖ ≤
      M0 * (2 * r) ^ (m + 2) := by
    calc _ ≤ 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k * r * ‖fB - fA‖ := hlip_AB
      _ ≤ 2 * ((N : ℝ) + 1) ^ 2 * (M_A + M_q + 1) * convHelmK0 L k * r *
            (Cq * (2 * r) ^ (m + 1)) := mul_le_mul_of_nonneg_left hfBA_bd (by positivity)
      _ = M0 * (2 * r) ^ (m + 2) := by dsimp only [M0]; rw [pow_succ]; ring
  have hP23 := convHelm_media_pert_approx_L2 hL hk hMA hMq N hm hA_c hA_b hB_c hB_b
    hq_c hq_b hp_c hp_b heqA heqq hg h2r hfB_bd hfB_quad
  have hfinal_eq : (fB - fA) -
      (chDotLp L leadV ((hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))) G0 +
      (memLp_two_μBox3_of_continuous L
        (((hq_c m hm).sub (hp_c m hm)).mul (hu0.pow (m + 1)))).toLp leadR) =
      (convHelmOp hL hk N hA_c hq_c hg fB - convHelmOp hL hk N hA_c hq_c hg fA) +
      ((convHelmOp hL hk N hB_c hp_c hg fB - convHelmOp hL hk N hA_c hq_c hg fB) -
        (chDotLp L leadV ((hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))) G0 +
          (memLp_two_μBox3_of_continuous L
            (((hq_c m hm).sub (hp_c m hm)).mul (hu0.pow (m + 1)))).toLp leadR)) := by
    conv_lhs => dsimp only [fA, fB]; rw [hfB_eq, hfA_eq]
    abel
  rw [hfinal_eq]
  have h4 : 4 * M0 * (2 * r) ^ (m + 2) = convHelmRemConst L M_A M_q N m k * r ^ (m + 2) := by
    dsimp only [M0, Cq]; unfold convHelmRemConst; rw [mul_pow]; ring
  exact (norm_add_le _ _).trans (by linarith)

/-- **Exact Derivative-Polarized Inclusion-Exclusion Identity:** -/
theorem ch_fin_inclusion_exclusion_pow_mul_sum (m : ℕ) (a b : Fin (m + 1) → ℝ) :
    ∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) *
        ((∑ j ∈ S, a j) ^ m * (∑ j ∈ S, b j)) =
      (m.factorial : ℝ) * ∑ i : Fin (m + 1), b i * ∏ j ∈ Finset.univ.erase i, a j := by
  let F : ℝ → ℝ := fun t =>
    ∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) *
      (∑ j ∈ S, (a j + t * b j)) ^ (m + 1)
  let G : ℝ → ℝ := fun t =>
    ((m + 1).factorial : ℝ) * ∏ j : Fin (m + 1), (a j + t * b j)
  have hFG : F = G := funext fun t =>
    fin_inclusion_exclusion_pow (m + 1) (fun j => a j + t * b j)
  have hd_lin : ∀ j : Fin (m + 1), HasDerivAt (fun t : ℝ => a j + t * b j) (b j) 0 := fun j => by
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
  have hd_prod_aux : ∀ (s : Finset (Fin (m + 1))),
      HasDerivAt (fun t : ℝ => ∏ j ∈ s, (a j + t * b j))
        (∑ i ∈ s, (∏ j ∈ s.erase i, a j) * b i) 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | insert x s hx ih =>
      have h1 : (fun t => ∏ j ∈ insert x s, (a j + t * b j)) =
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
      (∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) *
        (((m + 1 : ℕ) : ℝ) * (∑ j ∈ S, a j) ^ m * (∑ j ∈ S, b j))) 0 := by
    refine hd_sum_aux (Finset.univ : Finset (Finset (Fin (m + 1)))) _ _ fun S _ => ?_
    have hsum : HasDerivAt (fun t : ℝ => ∑ j ∈ S, (a j + t * b j)) (∑ j ∈ S, b j) 0 :=
      hd_sum_aux S _ _ fun j _ => hd_lin j
    have hpow := hsum.pow (m + 1)
    have hval0 : (∑ j ∈ S, (a j + (0 : ℝ) * b j)) = ∑ j ∈ S, a j := by simp
    rw [hval0, Nat.add_sub_cancel] at hpow
    exact hpow.const_mul ((-1 : ℝ) ^ (m + 1 - S.card))
  have hdG : HasDerivAt G
      (((m + 1).factorial : ℝ) *
        ∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, a j) * b i) 0 :=
    (hd_prod_aux Finset.univ).const_mul ((m + 1).factorial : ℝ)
  rw [hFG] at hdF
  have heq := hdF.unique hdG
  have hL : (∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) *
      (((m + 1 : ℕ) : ℝ) * (∑ j ∈ S, a j) ^ m * (∑ j ∈ S, b j))) =
      ((m : ℝ) + 1) * ∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) *
        ((∑ j ∈ S, a j) ^ m * (∑ j ∈ S, b j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by push_cast; ring
  have hR : ((m + 1).factorial : ℝ) *
      (∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, a j) * b i) =
      ((m : ℝ) + 1) * ((m.factorial : ℝ) *
        ∑ i : Fin (m + 1), b i * ∏ j ∈ Finset.univ.erase i, a j) := by
    rw [Nat.factorial_succ]; push_cast
    have hcomm : (∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, a j) * b i) =
        ∑ i : Fin (m + 1), b i * ∏ j ∈ Finset.univ.erase i, a j :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]; ring
  rw [hL, hR] at heq
  exact mul_left_cancel₀ (by positivity : ((m : ℝ) + 1) ≠ 0) heq

private lemma laplacianR_const_mul {c : ℝ} {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (x : R3) :
    laplacianR (fun y => c * g y) x = c * laplacianR g x := by
  unfold laplacianR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : dirDerivR b3 d (fun y => c * g y) = fun y => c * dirDerivR b3 d g y := by
    funext y; unfold dirDerivR
    rw [fderiv_const_mul (hg.differentiable (by norm_num) y)]; simp
  rw [h1]
  have hd := ch_contDiff_dirDerivR_one d hg
  change (fderiv ℝ (fun y => c * dirDerivR b3 d g y) x) (b3 d) =
    c * (fderiv ℝ (dirDerivR b3 d g) x) (b3 d)
  rw [fderiv_const_mul (hd.differentiable one_ne_zero x)]; simp

private lemma helmOpR_smul_finset_sum_zero {L k ε : ℝ} {ι : Type*} (S : Finset ι)
    {gs : ι → R3 → ℝ} (hgs_cd : ∀ i, ContDiff ℝ 2 (gs i))
    (hgs_helm : ∀ i, ∀ x ∈ closedBox3 L, helmOpR k (gs i) x = 0)
    {x : R3} (hx : x ∈ closedBox3 L) :
    helmOpR k (fun y => ε * ∑ i ∈ S, gs i y) x = 0 := by
  classical
  have hsum_cd : ∀ T : Finset ι, ContDiff ℝ 2 (fun y => ∑ i ∈ T, gs i y) := fun T =>
    ContDiff.sum fun i _ => hgs_cd i
  have hhelm_fin : ∀ T : Finset ι, helmOpR k (fun y => ∑ i ∈ T, gs i y) x = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : ∀ y : R3, fderiv ℝ (fun _ : R3 => (0 : ℝ)) y = 0 := fun y =>
        (hasFDerivAt_const (0 : ℝ) y).fderiv
      unfold helmOpR laplacianR dirDerivR
      simp [h0]
    | insert a T ha ih =>
      have hfun : (fun y => ∑ i ∈ insert a T, gs i y) =
          fun y => gs a y + ∑ i ∈ T, gs i y := funext fun y => Finset.sum_insert ha
      rw [hfun]
      unfold helmOpR
      have hlap : laplacianR (fun y => gs a y + ∑ i ∈ T, gs i y) x =
          laplacianR (gs a) x + laplacianR (fun y => ∑ i ∈ T, gs i y) x := by
        unfold laplacianR
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        have h1 : dirDerivR b3 d (fun y => gs a y + ∑ i ∈ T, gs i y) =
            fun y => dirDerivR b3 d (gs a) y + dirDerivR b3 d (fun z => ∑ i ∈ T, gs i z) y := by
          funext y; unfold dirDerivR
          rw [fderiv_fun_add ((hgs_cd a).differentiable (by norm_num) y)
            ((hsum_cd T).differentiable (by norm_num) y)]
          simp
        rw [h1]
        have hd1 : ContDiff ℝ 1 (dirDerivR b3 d (gs a)) := ch_contDiff_dirDerivR_one d (hgs_cd a)
        have hd2 : ContDiff ℝ 1 (dirDerivR b3 d (fun z => ∑ i ∈ T, gs i z)) :=
          ch_contDiff_dirDerivR_one d (hsum_cd T)
        change (fderiv ℝ (fun y => dirDerivR b3 d (gs a) y +
            dirDerivR b3 d (fun z => ∑ i ∈ T, gs i z) y) x) (b3 d) =
          (fderiv ℝ (dirDerivR b3 d (gs a)) x) (b3 d) +
            (fderiv ℝ (dirDerivR b3 d (fun z => ∑ i ∈ T, gs i z)) x) (b3 d)
        rw [fderiv_fun_add (hd1.differentiable one_ne_zero x) (hd2.differentiable one_ne_zero x)]
        simp
      rw [hlap]
      have ha0 := hgs_helm a x hx
      unfold helmOpR at ha0 ih
      linarith
  unfold helmOpR
  rw [laplacianR_const_mul (hsum_cd S) x]
  have h0 := hhelm_fin S
  unfold helmOpR at h0
  linear_combination ε * h0

/-- **Multilinear Higher-Order Linearization Bound for Real Helmholtz Probes:**
Given ANY `(m + 1)` real `C²` Helmholtz solutions `gs : Fin (m + 1) → R3 → ℝ` and any real `C²`
Helmholtz test `h`, polarization extracts the exact convection + reaction integral with explicit
`δ / ε^{m+1}` + `O(ε)` error bound. -/
theorem convHelm_multilinear_bound_of_DtN
    {L M_A M_q k R_g ε δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (hRg : 0 ≤ R_g) (hε : 0 < ε) (_hδ : 0 ≤ δ)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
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
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    (gs : Fin (m + 1) → R3 → ℝ)
    (hgs_cd : ∀ i : Fin (m + 1), ContDiff ℝ 2 (gs i))
    (hgs_helm : ∀ i : Fin (m + 1), ∀ x ∈ closedBox3 L, helmOpR k (gs i) x = 0)
    (hgs_norm : ∀ i : Fin (m + 1),
      (∀ x ∈ closedBox3 L, |gs i x| ≤ R_g) ∧
      ‖h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))‖ ≤ R_g)
    (h : R3 → ℝ) (hh_cd : ContDiff ℝ 2 h) (hh_helm : ∀ x ∈ closedBox3 L, helmOpR k h x = 0)
    (hsmall : ε * ((m : ℝ) + 1) * R_g ≤ convHelmRadius L M_A M_q N k) :
    let H1h := ‖embH1 L hL h (hh_cd.of_le (by norm_num))‖
    |∫ x in boxSetND b3 L,
      h x * ((∑ i : Fin (m + 1),
        (∏ j ∈ Finset.univ.erase i, gs j x) * ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
        ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x)| ≤
      ((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H1h) +
      ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H1h) * ε := by
  intro H1h
  set gS : Finset (Fin (m + 1)) → R3 → ℝ := fun S x => ε * ∑ i ∈ S, gs i x
  have hgS_cd : ∀ S : Finset (Fin (m + 1)), ContDiff ℝ 2 (gS S) := fun S =>
    contDiff_const.mul (ContDiff.sum fun i _ => hgs_cd i)
  have hhelm_sum : ∀ S : Finset (Fin (m + 1)), ∀ x ∈ closedBox3 L, helmOpR k (gS S) x = 0 :=
    fun S _ hx => helmOpR_smul_finset_sum_zero S hgs_cd hgs_helm hx
  have hgS_grad_sum : ∀ S : Finset (Fin (m + 1)),
      h1GradLp L (embH1 L hL (gS S) ((hgS_cd S).of_le (by norm_num))) =
        ε • ∑ i ∈ S, h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num))) := by
    intro S
    rw [Lp.ext_iff]
    have hgrad_pt : ∀ x : R3, gradR3 (gS S) x = ε • ∑ i ∈ S, gradR3 (gs i) x := by
      intro x; ext d
      change gradVec (gS S) x d = ε * (∑ i ∈ S, gradR3 (gs i) x) d
      rw [ch_sum_ofLp_apply]
      unfold gradVec gradR3
      have hfsum : fderiv ℝ (fun y => ∑ i ∈ S, gs i y) x =
          ∑ i ∈ S, fderiv ℝ (gs i) x :=
        fderiv_fun_sum fun i _ => (hgs_cd i).differentiable (by norm_num) x
      have hfg : fderiv ℝ (gS S) x = ε • ∑ i ∈ S, fderiv ℝ (gs i) x := by
        unfold gS
        rw [fderiv_const_mul (DifferentiableAt.fun_sum fun i _ =>
          (hgs_cd i).differentiable (by norm_num) x), hfsum]
      rw [hfg, smul_apply, sum_apply, smul_eq_mul]; rfl
    have hsum_ae : ∀ T : Finset (Fin (m + 1)),
        ((∑ i ∈ T, h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num))) :
            Lp R3 2 (μBox3 L)) : R3 → R3) =ᵐ[μBox3 L]
          fun x => ∑ i ∈ T, gradR3 (gs i) x := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero R3 2 (μBox3 L)] with x hx; simpa using hx
      | insert a T ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [
          Lp.coeFn_add (h1GradLp L (embH1 L hL (gs a) ((hgs_cd a).of_le (by norm_num))))
            (∑ i ∈ T, h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))),
          h1GradLp_embH1_coeFn L hL (gs a) ((hgs_cd a).of_le (by norm_num)), ih]
          with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]; rfl
    filter_upwards [
      h1GradLp_embH1_coeFn L hL (gS S) ((hgS_cd S).of_le (by norm_num)),
      Lp.coeFn_smul ε (∑ i ∈ S, h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))),
      hsum_ae S] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; exact hgrad_pt x
  have hgS_norm : ∀ S : Finset (Fin (m + 1)),
      helmLiftC1Norm hL hk (gS S) (hgS_cd S) ≤ ε * ((m : ℝ) + 1) * R_g := fun S => by
    have hcard_le : (S.card : ℝ) ≤ (m : ℝ) + 1 := by
      have h1 : S.card ≤ m + 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      exact_mod_cast h1
    unfold helmLiftC1Norm
    refine max_le ?_ ?_
    · rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      change |weakHelmLiftC L k (gS S) x.1| ≤ ε * ((m : ℝ) + 1) * R_g
      rw [weakHelmLiftC_eq_of_helmholtz (hhelm_sum S)]
      unfold gS
      rw [abs_mul, abs_of_pos hε]
      calc ε * |∑ i ∈ S, gs i x.1|
          ≤ ε * ∑ i ∈ S, |gs i x.1| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hε.le
        _ ≤ ε * ∑ _i ∈ S, R_g :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hgs_norm i).1 x.1 x.2) hε.le
        _ = ε * (S.card : ℝ) * R_g := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ε * ((m : ℝ) + 1) * R_g := by
            have := mul_le_mul_of_nonneg_left hcard_le hε.le
            exact mul_le_mul_of_nonneg_right this hRg
    · rw [weakHelmLiftH1_eq_of_helmholtz hL (hgS_cd S) (hhelm_sum S), hgS_grad_sum S,
        norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      calc ε * ‖∑ i ∈ S, h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))‖
          ≤ ε * ∑ i ∈ S, ‖h1GradLp L (embH1 L hL (gs i) ((hgs_cd i).of_le (by norm_num)))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hε.le
        _ ≤ ε * ∑ _i ∈ S, R_g :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hgs_norm i).2) hε.le
        _ = ε * (S.card : ℝ) * R_g := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ε * ((m : ℝ) + 1) * R_g := by
            have := mul_le_mul_of_nonneg_left hcard_le hε.le
            exact mul_le_mul_of_nonneg_right this hRg
  have hgS_sm : ∀ S : Finset (Fin (m + 1)),
      helmLiftC1Norm hL hk (gS S) (hgS_cd S) ≤ convHelmRadius L M_A M_q N k :=
    fun S => (hgS_norm S).trans hsmall
  have hH1h_val : ‖h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))‖ ≤ H1h :=
    ch_h1_val_norm_le L (embH1 L hL h (hh_cd.of_le (by norm_num)))
  -- For each `S`, approximate the DtN difference by the leading-order integral:
  let leadInt : Finset (Fin (m + 1)) → ℝ := fun S =>
    ∫ x in boxSetND b3 L,
      h x * ((gS S x) ^ m * ⟪A m x - B m x, gradR3 (gS S) x⟫_ℝ +
        (q (m + 1) x - p (m + 1) x) * (gS S x) ^ (m + 1))
  have hS_bd : ∀ S : Finset (Fin (m + 1)),
      |leadInt S| ≤ δ * H1h +
        convHelmRemConst L M_A M_q N m k * (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) * H1h := by
    intro S
    set fA := weakConvHelmSolF hL hk hMA hMq N hA_c hA_b hq_c hq_b (hgS_cd S) (hgS_sm S)
    set fB := weakConvHelmSolF hL hk hMA hMq N hB_c hB_b hp_c hp_b (hgS_cd S) (hgS_sm S)
    have hale := weakConvHelmDtN_alessandrini hL hk hMA hMq N hA_c hA_b hB_c hB_b
      hq_c hq_b hp_c hp_b (hgS_cd S) (hgS_sm S) hh_cd hh_helm
    have hdtn_S := hDtN (gS S) h (hgS_cd S) hh_cd (hgS_sm S)
    rw [hale] at hdtn_S
    have happrox := convHelm_leading_diff_approx_L2 hL hk hMA hMq N hm hA_c hA_b hB_c hB_b
      hq_c hq_b hp_c hp_b heqA heqq (hgS_cd S) (hgS_sm S)
    set u0 := weakHelmLiftC L k (gS S)
    set hu0 := continuous_weakHelmLiftC hL hk (hgS_cd S)
    set G0 := h1GradLp L (weakHelmLiftH1 hL k (gS S) (hgS_cd S))
    set leadV : R3 → R3 := fun x => (u0 x) ^ m • (A m x - B m x)
    set leadR : R3 → ℝ := fun x => (q (m + 1) x - p (m + 1) x) * (u0 x) ^ (m + 1)
    have hleadR_mem : MeasureTheory.MemLp leadR 2 (μBox3 L) :=
      memLp_two_μBox3_of_continuous L (((hq_c m hm).sub (hp_c m hm)).mul (hu0.pow (m + 1)))
    set L_S : Lp ℝ 2 (μBox3 L) :=
      chDotLp L leadV ((hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))) G0 +
      hleadR_mem.toLp leadR
    have hinner_eq : ⟪L_S, h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))⟫_ℝ = leadInt S := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      have hG0_eq : G0 = h1GradLp L (embH1 L hL (gS S) ((hgS_cd S).of_le (by norm_num))) := by
        dsimp only [G0]; rw [weakHelmLiftH1_eq_of_helmholtz hL (hgS_cd S) (hhelm_sum S)]
      have hG0_ae : (G0 : R3 → R3) =ᵐ[μBox3 L] gradR3 (gS S) := by
        rw [hG0_eq]; exact h1GradLp_embH1_coeFn L hL (gS S) ((hgS_cd S).of_le (by norm_num))
      filter_upwards [
        Lp.coeFn_add (chDotLp L leadV ((hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))) G0)
          (hleadR_mem.toLp leadR),
        chDotLp_coeFn (V := leadV) L ((hu0.pow m).smul ((hA_c m hm).sub (hB_c m hm))) G0,
        hleadR_mem.coeFn_toLp,
        hG0_ae,
        h1ValLp_embH1_coeFn L hL h (hh_cd.of_le (by norm_num))] with x h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3, h4, h5, RCLike.inner_apply, conj_trivial]
      dsimp only [leadV, leadR, u0]
      rw [weakHelmLiftC_eq_of_helmholtz (hhelm_sum S), inner_smul_left]
      simp only [conj_trivial]
    have hcs : |⟪(fB - fA) - L_S, h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))⟫_ℝ| ≤
        convHelmRemConst L M_A M_q N m k * (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) * H1h := by
      have h1 := abs_real_inner_le_norm ((fB - fA) - L_S)
        (h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num))))
      have hpow : helmLiftC1Norm hL hk (gS S) (hgS_cd S) ^ (m + 2) ≤
          (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) :=
        pow_le_pow_left₀ (helmLiftC1Norm_nonneg hL hk (gS S) (hgS_cd S)) (hgS_norm S) (m + 2)
      have hrem : ‖(fB - fA) - L_S‖ ≤
          convHelmRemConst L M_A M_q N m k * (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) :=
        happrox.trans (mul_le_mul_of_nonneg_left hpow
          (convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m))
      exact h1.trans (mul_le_mul hrem hH1h_val (norm_nonneg _)
        (mul_nonneg (convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m) (by positivity)))
    rw [inner_sub_left, hinner_eq] at hcs
    have htri : |leadInt S| ≤
        |⟪fB - fA, h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))⟫_ℝ| +
        |⟪fB - fA, h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))⟫_ℝ - leadInt S| := by
      have hrew : leadInt S = ⟪fB - fA, h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))⟫_ℝ -
          (⟪fB - fA, h1ValLp L (embH1 L hL h (hh_cd.of_le (by norm_num)))⟫_ℝ - leadInt S) := by ring
      conv_lhs => rw [hrew]
      exact abs_sub _ _
    linarith
  -- Sum `(-1)^{m+1-|S|} leadInt S` over `S ⊆ Fin (m + 1)` and apply inclusion-exclusion:
  have hcont_S : ∀ S : Finset (Fin (m + 1)),
      Continuous (fun x => (-1 : ℝ) ^ (m + 1 - S.card) *
        (h x * ((gS S x) ^ m * ⟪A m x - B m x, gradR3 (gS S) x⟫_ℝ +
          (q (m + 1) x - p (m + 1) x) * (gS S x) ^ (m + 1)))) := fun S => by
    have hgrad_c : Continuous (gradR3 (gS S)) := ch_continuous_gradR3 (hgS_cd S)
    exact continuous_const.mul (hh_cd.continuous.mul
      ((((hgS_cd S).continuous.pow m).mul
        (((hA_c m hm).sub (hB_c m hm)).inner hgrad_c)).add
        (((hq_c m hm).sub (hp_c m hm)).mul ((hgS_cd S).continuous.pow (m + 1)))))
  have hsum_int : ∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) * leadInt S =
      (m.factorial : ℝ) * ε ^ (m + 1) *
        ∫ x in boxSetND b3 L,
          h x * ((∑ i : Fin (m + 1),
            (∏ j ∈ Finset.univ.erase i, gs j x) * ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ) +
            ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x) := by
    have h1 : ∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) * leadInt S =
        ∫ x in boxSetND b3 L, ∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) *
          (h x * ((gS S x) ^ m * ⟪A m x - B m x, gradR3 (gS S) x⟫_ℝ +
            (q (m + 1) x - p (m + 1) x) * (gS S x) ^ (m + 1))) := by
      rw [sl_integral_finset_sum _ fun S _ => integrableOn_boxSetND_of_continuousR b3 L (hcont_S S)]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [leadInt]; rw [← integral_const_mul]
    rw [h1, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    have hgrad_pt : ∀ S : Finset (Fin (m + 1)),
        ⟪A m x - B m x, gradR3 (gS S) x⟫_ℝ =
          ε * ∑ i ∈ S, ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ := fun S => by
      have hge : gradR3 (gS S) x = ε • ∑ i ∈ S, gradR3 (gs i) x := by
        ext d
        change gradVec (gS S) x d = ε * (∑ i ∈ S, gradR3 (gs i) x) d
        rw [ch_sum_ofLp_apply]
        unfold gradVec gradR3 gS
        have hfsum : fderiv ℝ (fun y => ∑ i ∈ S, gs i y) x = ∑ i ∈ S, fderiv ℝ (gs i) x :=
          fderiv_fun_sum fun i _ => (hgs_cd i).differentiable (by norm_num) x
        rw [fderiv_const_mul (DifferentiableAt.fun_sum fun i _ =>
          (hgs_cd i).differentiable (by norm_num) x), hfsum,
          smul_apply, sum_apply, smul_eq_mul]; rfl
      rw [hge, inner_smul_right, inner_sum]
    have hsplit_S : ∀ S : Finset (Fin (m + 1)),
        (-1 : ℝ) ^ (m + 1 - S.card) *
          (h x * ((gS S x) ^ m * ⟪A m x - B m x, gradR3 (gS S) x⟫_ℝ +
            (q (m + 1) x - p (m + 1) x) * (gS S x) ^ (m + 1))) =
        (h x * ε ^ (m + 1)) * ((-1 : ℝ) ^ (m + 1 - S.card) *
          ((∑ j ∈ S, gs j x) ^ m * (∑ j ∈ S, ⟪A m x - B m x, gradR3 (gs j) x⟫_ℝ))) +
        (h x * (q (m + 1) x - p (m + 1) x) * ε ^ (m + 1)) *
          ((-1 : ℝ) ^ (m + 1 - S.card) * (∑ j ∈ S, gs j x) ^ (m + 1)) := fun S => by
      rw [hgrad_pt S]; dsimp only [gS]; rw [mul_pow, mul_pow, pow_succ ε m]; ring
    simp_rw [hsplit_S]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ch_fin_inclusion_exclusion_pow_mul_sum m (fun j => gs j x)
        (fun j => ⟪A m x - B m x, gradR3 (gs j) x⟫_ℝ),
      fin_inclusion_exclusion_pow (m + 1) (fun j => gs j x), Nat.factorial_succ]
    have hcomm : ∑ i : Fin (m + 1), ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ *
          ∏ j ∈ Finset.univ.erase i, gs j x =
        ∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
          ⟪A m x - B m x, gradR3 (gs i) x⟫_ℝ :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]; push_cast; ring
  have hsum_bd : |∑ S : Finset (Fin (m + 1)), (-1 : ℝ) ^ (m + 1 - S.card) * leadInt S| ≤
      (2 : ℝ) ^ (m + 1) * (δ * H1h +
        convHelmRemConst L M_A M_q N m k * (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) * H1h) := by
    calc _ ≤ ∑ S : Finset (Fin (m + 1)), |(-1 : ℝ) ^ (m + 1 - S.card) * leadInt S| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S : Finset (Fin (m + 1)), (δ * H1h +
            convHelmRemConst L M_A M_q N m k * (ε * ((m : ℝ) + 1) * R_g) ^ (m + 2) * H1h) := by
          refine Finset.sum_le_sum fun S _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hS_bd S
      _ = (2 : ℝ) ^ (m + 1) * _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsum_int, abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)),
    abs_of_pos (pow_pos hε (m + 1))] at hsum_bd
  have hden_pos : 0 < (m.factorial : ℝ) * ε ^ (m + 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos hε (m + 1))
  have hdiv := (le_div_iff₀' hden_pos).mpr hsum_bd
  refine hdiv.trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, pow_succ ε (m + 1)]
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp [hfac_ne, hε_ne]

/-- Pointwise single-index Euler gradient identity for `helmExpProbe`. -/
lemma sum_bool_helmExpProbe_gradR3_eq (a b : R3) (d : Fin 3) (x : R3) :
    ∑ s : Bool, (if s then (1 : ℂ) else Complex.I) *
        (gradR3 (helmExpProbe a b s) x d : ℂ) =
      ((b d : ℂ) + Complex.I * (a d : ℂ)) *
        Complex.exp ((⟪b, x⟫_ℝ : ℂ) + (⟪a, x⟫_ℝ : ℂ) * Complex.I) := by
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul]
  have htr : helmExpProbe a b true = harmCosExp a b := funext fun y => by simp [helmExpProbe]
  have hfl : helmExpProbe a b false = harmSinExp a b := funext fun y => by simp [helmExpProbe]
  have hg_cos : gradR3 (helmExpProbe a b true) x d =
      b d * harmCosExp a b x - a d * harmSinExp a b x := by
    have hgd : gradR3 (helmExpProbe a b true) x d = dirDerivR b3 d (harmCosExp a b) x := by
      rw [htr]; simp [gradR3, gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
    rw [hgd, dirDerivR_harmCosExp]
  have hg_sin : gradR3 (helmExpProbe a b false) x d =
      b d * harmSinExp a b x + a d * harmCosExp a b x := by
    have hgd : gradR3 (helmExpProbe a b false) x d = dirDerivR b3 d (harmSinExp a b) x := by
      rw [hfl]; simp [gradR3, gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
    rw [hgd, dirDerivR_harmSinExp]
  rw [hg_cos, hg_sin, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold harmCosExp harmSinExp
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Pointwise Euler gradient product identity over `Fin M → Bool` when `∑ b_j = 0`. -/
lemma cexp_I_sum_grad_eq_bool_sum {M : ℕ} (av bv : Fin M → R3)
    (hb0 : ∑ j : Fin M, bv j = 0) (r : Fin M) (V : R3 → R3) (x : R3) :
    (∑ d : Fin 3, ((-(bv r d : ℂ) + Complex.I * (((∑ j : Fin M, av j) d - av r d : ℝ) : ℂ)) *
        (V x d : ℂ))) * Complex.exp (Complex.I * (⟪∑ j : Fin M, av j, x⟫_ℝ : ℂ)) =
      ∑ σ : Fin M → Bool,
        (∏ j : Fin M, if σ j then (1 : ℂ) else Complex.I) *
        ((helmExpProbe (av r) (bv r) (σ r) x *
          ∑ i ∈ Finset.univ.erase r,
            (∏ j ∈ (Finset.univ.erase r).erase i, helmExpProbe (av j) (bv j) (σ j) x) *
              ⟪V x, gradR3 (helmExpProbe (av i) (bv i) (σ i)) x⟫_ℝ : ℝ) : ℂ) := by
  let E : Fin M → ℂ := fun j => Complex.exp ((⟪bv j, x⟫_ℝ : ℂ) + (⟪av j, x⟫_ℝ : ℂ) * Complex.I)
  have hprodE : ∏ j : Fin M, E j = Complex.exp (Complex.I * (⟪∑ j : Fin M, av j, x⟫_ℝ : ℂ)) := by
    dsimp only [E]
    rw [← Complex.exp_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    have ha : (⟪∑ j : Fin M, av j, x⟫_ℝ : ℂ) = ∑ j : Fin M, (⟪av j, x⟫_ℝ : ℂ) := by
      rw [sum_inner, Complex.ofReal_sum]
    have hb : ∑ j : Fin M, (⟪bv j, x⟫_ℝ : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, ← sum_inner, hb0, inner_zero_left, Complex.ofReal_zero]
    rw [ha, hb, zero_add, mul_comm]
  have hfacE : ∀ j : Fin M,
      E j = ∑ s : Bool, (if s then (1 : ℂ) else Complex.I) *
        ((helmExpProbe (av j) (bv j) s x : ℝ) : ℂ) := fun j => by
    dsimp only [E]
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Fintype.sum_bool]
    unfold helmExpProbe harmCosExp harmSinExp
    simp only [↓reduceIte, Bool.false_eq_true, one_mul, Complex.ofReal_mul]; ring
  -- For each `i ∈ univ.erase r` and `d : Fin 3`, expand `((bv i d) + I * (av i d)) * ∏ E j`:
  have hterm_id : ∀ (i : Fin M) (_hi : i ∈ Finset.univ.erase r) (d : Fin 3),
      ((bv i d : ℂ) + Complex.I * (av i d : ℂ)) * (∏ j : Fin M, E j) =
        ∑ σ : Fin M → Bool,
          (∏ j : Fin M, if σ j then (1 : ℂ) else Complex.I) *
          ((∏ j ∈ Finset.univ.erase i, helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ) *
          (gradR3 (helmExpProbe (av i) (bv i) (σ i)) x d : ℂ) := by
    intro i _ d
    rw [← Finset.mul_prod_erase Finset.univ E (Finset.mem_univ i), ← mul_assoc,
      ← sum_bool_helmExpProbe_gradR3_eq (av i) (bv i) d x]
    let f : Fin M → Bool → ℂ := fun j s =>
      (if s then (1 : ℂ) else Complex.I) *
        if j = i then (gradR3 (helmExpProbe (av i) (bv i) s) x d : ℂ)
        else (helmExpProbe (av j) (bv j) s x : ℂ)
    have hprod_f : (∑ s : Bool, (if s then (1 : ℂ) else Complex.I) *
          (gradR3 (helmExpProbe (av i) (bv i) s) x d : ℂ)) *
          (∏ j ∈ Finset.univ.erase i, E j) = ∏ j : Fin M, ∑ s : Bool, f j s := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ s : Bool, f j s) (Finset.mem_univ i)]
      congr 1
      · refine Finset.sum_congr rfl fun s _ => by dsimp only [f]; simp
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [hfacE j]
        refine Finset.sum_congr rfl fun s _ => by dsimp only [f]; simp [hne]
    rw [hprod_f, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [f]
    rw [Finset.prod_mul_distrib,
      ← Finset.mul_prod_erase Finset.univ
        (fun j => if j = i then (gradR3 (helmExpProbe (av i) (bv i) (σ j)) x d : ℂ)
          else (helmExpProbe (av j) (bv j) (σ j) x : ℂ)) (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∏ j ∈ Finset.univ.erase i,
        (if j = i then (gradR3 (helmExpProbe (av i) (bv i) (σ j)) x d : ℂ)
          else (helmExpProbe (av j) (bv j) (σ j) x : ℂ)) =
        ((∏ j ∈ Finset.univ.erase i, helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [hrest]; ring
  -- Rewrite the LHS sum using `∑_{i ≠ r} bv i = -bv r` and `∑_{i ≠ r} av i = (∑ av) - av r`:
  have hsum_bv : ∀ d : Fin 3, ∑ i ∈ Finset.univ.erase r, bv i d = -(bv r d) := fun d => by
    have h1 := Finset.add_sum_erase Finset.univ (fun j => bv j d) (Finset.mem_univ r)
    have h0 : ∑ j : Fin M, bv j d = 0 := by
      have := congrArg (fun v : R3 => v d) hb0
      rw [ch_sum_ofLp_apply] at this; simpa using this
    linarith
  have hsum_av : ∀ d : Fin 3,
      ∑ i ∈ Finset.univ.erase r, av i d = (∑ j : Fin M, av j) d - av r d := fun d => by
    have h1 := Finset.add_sum_erase Finset.univ (fun j => av j d) (Finset.mem_univ r)
    have h2 : (∑ j : Fin M, av j) d = ∑ j : Fin M, av j d := ch_sum_ofLp_apply _ _ d
    linarith
  rw [← hprodE, Finset.sum_mul]
  have hlhs_d : ∀ d : Fin 3,
      ((-(bv r d : ℂ) + Complex.I * (((∑ j : Fin M, av j) d - av r d : ℝ) : ℂ)) * (V x d : ℂ)) *
        (∏ j : Fin M, E j) =
      ∑ i ∈ Finset.univ.erase r, (V x d : ℂ) *
        (((bv i d : ℂ) + Complex.I * (av i d : ℂ)) * (∏ j : Fin M, E j)) := fun d => by
    have hb_c : -(bv r d : ℂ) = ∑ i ∈ Finset.univ.erase r, (bv i d : ℂ) := by
      rw [← Complex.ofReal_sum, hsum_bv d, Complex.ofReal_neg]
    have ha_c : (((∑ j : Fin M, av j) d - av r d : ℝ) : ℂ) =
        ∑ i ∈ Finset.univ.erase r, (av i d : ℂ) := by
      rw [← Complex.ofReal_sum, hsum_av d]
    rw [hb_c, ha_c, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hlhs_d]
  have hsub_t : ∑ d : Fin 3, ∑ i ∈ Finset.univ.erase r, (V x d : ℂ) *
        (((bv i d : ℂ) + Complex.I * (av i d : ℂ)) * (∏ j : Fin M, E j)) =
      ∑ σ : Fin M → Bool, (∏ j : Fin M, if σ j then (1 : ℂ) else Complex.I) *
        ∑ i ∈ Finset.univ.erase r,
          ((∏ j ∈ Finset.univ.erase i, helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ) *
          (∑ d : Fin 3, (V x d : ℂ) * (gradR3 (helmExpProbe (av i) (bv i) (σ i)) x d : ℂ)) := by
    calc ∑ d : Fin 3, ∑ i ∈ Finset.univ.erase r, (V x d : ℂ) *
            (((bv i d : ℂ) + Complex.I * (av i d : ℂ)) * (∏ j : Fin M, E j))
        = ∑ d : Fin 3, ∑ i ∈ Finset.univ.erase r, ∑ σ : Fin M → Bool,
            (V x d : ℂ) * ((∏ j : Fin M, if σ j then (1 : ℂ) else Complex.I) *
              ((∏ j ∈ Finset.univ.erase i, helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ) *
              (gradR3 (helmExpProbe (av i) (bv i) (σ i)) x d : ℂ)) := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i hi => ?_
          rw [hterm_id i hi d, Finset.mul_sum]
      _ = ∑ σ : Fin M → Bool, ∑ i ∈ Finset.univ.erase r, ∑ d : Fin 3,
            (V x d : ℂ) * ((∏ j : Fin M, if σ j then (1 : ℂ) else Complex.I) *
              ((∏ j ∈ Finset.univ.erase i, helmExpProbe (av j) (bv j) (σ j) x : ℝ) : ℂ) *
              (gradR3 (helmExpProbe (av i) (bv i) (σ i)) x d : ℂ)) := by
          refine (Finset.sum_congr rfl fun d _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
  rw [hsub_t]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hr_mem : r ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, Finset.mem_univ r⟩
  have hprod_split : ∏ j ∈ Finset.univ.erase i, helmExpProbe (av j) (bv j) (σ j) x =
      helmExpProbe (av r) (bv r) (σ r) x *
        ∏ j ∈ (Finset.univ.erase r).erase i, helmExpProbe (av j) (bv j) (σ j) x := by
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hr_mem, Finset.erase_right_comm]
  have hinner_c : (⟪V x, gradR3 (helmExpProbe (av i) (bv i) (σ i)) x⟫_ℝ : ℂ) =
      ∑ d : Fin 3, (V x d : ℂ) * (gradR3 (helmExpProbe (av i) (bv i) (σ i)) x d : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [star_trivial, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [← Complex.ofReal_prod, hprod_split, hinner_c]; push_cast; ring

/-- **Unified `(m + 2)`-Probe Higher-Order Linearization Engine:**
For ANY `(m + 2)` Helmholtz exponential probes `(av, bv)` summing to `(ξ, 0)` and ANY chosen test
index `r : Fin (m + 2)`, bounds
`‖(∑ d, (-bv r d + i(ξ d - av r d)) * (ΔA_m d)^(-ξ)) + (m + 1) (Δq_{m+1})^(-ξ)‖`! -/
theorem convHelm_linearized_probe_bound_of_decomp
    {L M_A M_q k B Λ ε δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (hB1 : 1 ≤ B) (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {A B_f : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_f j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_f j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B_f j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    (ξ : R3) (av bv : Fin (m + 2) → R3)
    (hsum_a : ∑ j : Fin (m + 2), av j = ξ)
    (hsum_b : ∑ j : Fin (m + 2), bv j = 0)
    (horth : ∀ j : Fin (m + 2), ⟪av j, bv j⟫_ℝ = 0)
    (hhelm_norm : ∀ j : Fin (m + 2), ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2)
    (hexp_b : ∀ j : Fin (m + 2), ∀ x ∈ closedBox3 L, Real.exp ⟪bv j, x⟫_ℝ ≤ B)
    (hgrad_all : ∀ j : Fin (m + 2), 2 * (‖av j‖ ^ 2 + ‖bv j‖ ^ 2) ≤ Λ ^ 2)
    (hsmall_eps :
      ε * ((m : ℝ) + 1) * (max 1 (Real.sqrt (L ^ 3) * Λ) * B) ≤ convHelmRadius L M_A M_q N k)
    (r : Fin (m + 2)) :
    let R_g : ℝ := max 1 (Real.sqrt (L ^ 3) * Λ) * B
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + Λ) * B
    ‖(∑ d : Fin 3, ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
        boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ))) +
      ((m : ℝ) + 1 : ℂ) * boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ)‖ ≤
      (2 : ℝ) ^ (m + 2) *
        (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H) +
          ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
            (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H) * ε) := by
  intro R_g H
  have hB0 : 0 ≤ B := by linarith
  have hRg_nn : 0 ≤ R_g := by dsimp only [R_g]; positivity
  have hprobe_cd : ∀ (j : Fin (m + 2)) (s : Bool), ContDiff ℝ 2 (helmExpProbe (av j) (bv j) s) :=
    fun j s => by
      cases s
      · exact contDiff_harmSinExp _ _
      · exact contDiff_harmCosExp _ _
  have hprobe_helm : ∀ (j : Fin (m + 2)) (s : Bool), ∀ x ∈ closedBox3 L,
      helmOpR k (helmExpProbe (av j) (bv j) s) x = 0 := fun j s x _ => by
    cases s
    · exact helmOpR_harmSinExp_eq_zero (horth j) (hhelm_norm j) x
    · exact helmOpR_harmCosExp_eq_zero (horth j) (hhelm_norm j) x
  have hprobe_b : ∀ (j : Fin (m + 2)) (s : Bool), ∀ x ∈ closedBox3 L,
      |helmExpProbe (av j) (bv j) s x| ≤ B := fun j s x hx => by
    cases s
    · unfold helmExpProbe harmSinExp
      simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le).trans_eq
        (mul_one _)).trans (hexp_b j x hx)
    · unfold helmExpProbe harmCosExp
      simp only [↓reduceIte, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq
        (mul_one _)).trans (hexp_b j x hx)
  have hprobe_grad_L2 : ∀ (j : Fin (m + 2)) (s : Bool),
      ‖h1GradLp L (embH1 L hL (helmExpProbe (av j) (bv j) s)
        ((hprobe_cd j s).of_le (by norm_num)))‖ ≤ Real.sqrt (L ^ 3) * Λ * B := by
    intro j s
    have hgrad_pt : ∀ x ∈ closedBox3 L,
        ∑ d : Fin 3, (gradVec (helmExpProbe (av j) (bv j) s) x d) ^ 2 ≤ Λ ^ 2 * B ^ 2 := by
      intro x hx
      have hc2 : (harmCosExp (av j) (bv j) x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hprobe_b j true x hx) 2
        simpa [helmExpProbe, sq_abs] using h
      have hs2 : (harmSinExp (av j) (bv j) x) ^ 2 ≤ B ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hprobe_b j false x hx) 2
        simpa [helmExpProbe, sq_abs] using h
      have hsq_d : ∀ d : Fin 3,
          (gradVec (helmExpProbe (av j) (bv j) s) x d) ^ 2 ≤
            2 * (bv j d ^ 2 + av j d ^ 2) * B ^ 2 := fun d => by
        have hgd : gradVec (helmExpProbe (av j) (bv j) s) x d =
            dirDerivR b3 d (helmExpProbe (av j) (bv j) s) x := by
          simp [gradVec, dirDerivR, b3, EuclideanSpace.basisFun_apply]
        rw [hgd]
        cases s
        · change (dirDerivR b3 d (harmSinExp (av j) (bv j)) x) ^ 2 ≤ _
          rw [dirDerivR_harmSinExp]
          have h1 : (bv j d * harmSinExp (av j) (bv j) x +
              av j d * harmCosExp (av j) (bv j) x) ^ 2 ≤
              2 * ((bv j d * harmSinExp (av j) (bv j) x) ^ 2 +
                (av j d * harmCosExp (av j) (bv j) x) ^ 2) := by
            nlinarith [sq_nonneg (bv j d * harmSinExp (av j) (bv j) x -
              av j d * harmCosExp (av j) (bv j) x)]
          have h2 : (bv j d * harmSinExp (av j) (bv j) x) ^ 2 ≤ bv j d ^ 2 * B ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
          have h3 : (av j d * harmCosExp (av j) (bv j) x) ^ 2 ≤ av j d ^ 2 * B ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
          linarith
        · change (dirDerivR b3 d (harmCosExp (av j) (bv j)) x) ^ 2 ≤ _
          rw [dirDerivR_harmCosExp]
          have h1 : (bv j d * harmCosExp (av j) (bv j) x -
              av j d * harmSinExp (av j) (bv j) x) ^ 2 ≤
              2 * ((bv j d * harmCosExp (av j) (bv j) x) ^ 2 +
                (av j d * harmSinExp (av j) (bv j) x) ^ 2) := by
            nlinarith [sq_nonneg (bv j d * harmCosExp (av j) (bv j) x +
              av j d * harmSinExp (av j) (bv j) x)]
          have h2 : (bv j d * harmCosExp (av j) (bv j) x) ^ 2 ≤ bv j d ^ 2 * B ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
          have h3 : (av j d * harmSinExp (av j) (bv j) x) ^ 2 ≤ av j d ^ 2 * B ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
          linarith
      calc ∑ d : Fin 3, (gradVec (helmExpProbe (av j) (bv j) s) x d) ^ 2
          ≤ ∑ d : Fin 3, 2 * (bv j d ^ 2 + av j d ^ 2) * B ^ 2 :=
            Finset.sum_le_sum fun d _ => hsq_d d
        _ = 2 * ((∑ d : Fin 3, bv j d ^ 2) + (∑ d : Fin 3, av j d ^ 2)) * B ^ 2 := by
            rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; ring
        _ = 2 * (‖bv j‖ ^ 2 + ‖av j‖ ^ 2) * B ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq (bv j), EuclideanSpace.norm_sq_eq (av j)]
            simp only [Real.norm_eq_abs, sq_abs]
        _ ≤ Λ ^ 2 * B ^ 2 := by
            have h := hgrad_all j
            exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)
    have hsq : ‖h1GradLp L (embH1 L hL (helmExpProbe (av j) (bv j) s)
        ((hprobe_cd j s).of_le (by norm_num)))‖ ^ 2 ≤ (Real.sqrt (L ^ 3) * Λ * B) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have heq : ∫ x, ⟪(h1GradLp L (embH1 L hL (helmExpProbe (av j) (bv j) s)
            ((hprobe_cd j s).of_le (by norm_num)))) x,
          (h1GradLp L (embH1 L hL (helmExpProbe (av j) (bv j) s)
            ((hprobe_cd j s).of_le (by norm_num)))) x⟫_ℝ ∂μBox3 L =
          ∫ x in boxSetND b3 L, ∑ d : Fin 3, (gradVec (helmExpProbe (av j) (bv j) s) x d) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [h1GradLp_embH1_coeFn L hL (helmExpProbe (av j) (bv j) s)
          ((hprobe_cd j s).of_le (by norm_num))] with x hx
        rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun d _ => by
          change ‖gradVec (helmExpProbe (av j) (bv j) s) x d‖ ^ 2 = _
          rw [Real.norm_eq_abs, sq_abs]
      rw [heq]
      have hfd : Continuous (fderiv ℝ (helmExpProbe (av j) (bv j) s)) :=
        (hprobe_cd j s).continuous_fderiv (by norm_num)
      have hcont_g : Continuous (fun x => ∑ d : Fin 3,
          (gradVec (helmExpProbe (av j) (bv j) s) x d) ^ 2) :=
        ch_cont_finset_sum _ fun d _ => (hfd.clm_apply continuous_const).pow 2
      have hmono := setIntegral_mono_on
        (integrableOn_boxSetND_of_continuousR b3 L hcont_g)
        (integrableOn_boxSetND_of_continuousR b3 L continuous_const)
        (measurableSet_boxSetND b3 L)
        (fun x hx => hgrad_pt x (boxSetND_subset_closedBox3 L hx))
      refine hmono.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND b3 hL,
        ENNReal.toReal_ofReal (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    nlinarith [norm_nonneg (h1GradLp L (embH1 L hL (helmExpProbe (av j) (bv j) s)
      ((hprobe_cd j s).of_le (by norm_num)))),
      show 0 ≤ Real.sqrt (L ^ 3) * Λ * B by positivity]
  have hH1_r : ∀ s : Bool,
      ‖embH1 L hL (helmExpProbe (av r) (bv r) s) ((hprobe_cd r s).of_le (by norm_num))‖ ≤ H := by
    intro s
    have hval_sq : ‖h1ValLp L (embH1 L hL (helmExpProbe (av r) (bv r) s)
        ((hprobe_cd r s).of_le (by norm_num)))‖ ^ 2 ≤ L ^ 3 * B ^ 2 := by
      have h := norm_chToLp_continuous_le hL hB0 (hprobe_cd r s).continuous (hprobe_b r s)
      have heq_lp : h1ValLp L (embH1 L hL (helmExpProbe (av r) (bv r) s)
          ((hprobe_cd r s).of_le (by norm_num))) =
          (memLp_two_μBox3_of_continuous L (hprobe_cd r s).continuous).toLp
            (helmExpProbe (av r) (bv r) s) := by
        rw [Lp.ext_iff]
        filter_upwards [
          h1ValLp_embH1_coeFn L hL (helmExpProbe (av r) (bv r) s)
            ((hprobe_cd r s).of_le (by norm_num)),
          (memLp_two_μBox3_of_continuous L (hprobe_cd r s).continuous).coeFn_toLp] with x h1 h2
        rw [h1, h2]
      rw [heq_lp]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hgrad_sq : ‖h1GradLp L (embH1 L hL (helmExpProbe (av r) (bv r) s)
        ((hprobe_cd r s).of_le (by norm_num)))‖ ^ 2 ≤ L ^ 3 * Λ ^ 2 * B ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hprobe_grad_L2 r s) 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    have htot_sq : ‖embH1 L hL (helmExpProbe (av r) (bv r) s)
        ((hprobe_cd r s).of_le (by norm_num))‖ ^ 2 ≤ H ^ 2 := by
      rw [h1_norm_sq_eq]; unfold h1ValNormSq h1GradNormSq
      dsimp only [H]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hcross : 0 ≤ 2 * L ^ 3 * Λ * B ^ 2 := by positivity
      nlinarith
    nlinarith [norm_nonneg (embH1 L hL (helmExpProbe (av r) (bv r) s)
      ((hprobe_cd r s).of_le (by norm_num))), show 0 ≤ H by dsimp only [H]; positivity]
  -- Map `Fin (m + 1) ≃ {j : Fin (m + 2) // j ≠ r}` via `r.succAbove`:
  have hsucc_inj : Function.Injective r.succAbove := r.succAbove_right_injective
  have hsucc_ne : ∀ i : Fin (m + 1), r.succAbove i ≠ r := r.succAbove_ne
  have hsucc_image : Finset.univ.image r.succAbove = Finset.univ.erase r := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨r.succAbove_ne i, trivial⟩
    · intro hne; exact Fin.exists_succAbove_eq hne.1
  -- Bound each `σ : Fin (m + 2) → Bool` real integral via `convHelm_multilinear_bound_of_DtN`:
  let J : (Fin (m + 2) → Bool) → ℝ := fun σ =>
    ∫ x in boxSetND b3 L,
      helmExpProbe (av r) (bv r) (σ r) x *
        ((∑ i ∈ Finset.univ.erase r,
          (∏ j ∈ (Finset.univ.erase r).erase i, helmExpProbe (av j) (bv j) (σ j) x) *
            ⟪A m x - B_f m x, gradR3 (helmExpProbe (av i) (bv i) (σ i)) x⟫_ℝ) +
        ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) *
          ∏ j ∈ Finset.univ.erase r, helmExpProbe (av j) (bv j) (σ j) x)
  have hJ_bd : ∀ σ : Fin (m + 2) → Bool,
      |J σ| ≤ ((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H) +
        ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H) * ε := by
    intro σ
    let gs : Fin (m + 1) → R3 → ℝ := fun i =>
      helmExpProbe (av (r.succAbove i)) (bv (r.succAbove i)) (σ (r.succAbove i))
    have hgs_n : ∀ i : Fin (m + 1),
        (∀ x ∈ closedBox3 L, |gs i x| ≤ R_g) ∧
        ‖h1GradLp L (embH1 L hL (gs i) ((hprobe_cd (r.succAbove i) _).of_le (by norm_num)))‖ ≤
          R_g := fun i => by
      constructor
      · intro x hx
        have h1 := hprobe_b (r.succAbove i) (σ (r.succAbove i)) x hx
        have h1m : (1 : ℝ) ≤ max 1 (Real.sqrt (L ^ 3) * Λ) := le_max_left _ _
        dsimp only [R_g]; nlinarith
      · have h1 := hprobe_grad_L2 (r.succAbove i) (σ (r.succAbove i))
        have h2m : Real.sqrt (L ^ 3) * Λ ≤ max 1 (Real.sqrt (L ^ 3) * Λ) := le_max_right _ _
        dsimp only [R_g]
        exact h1.trans (by
          calc Real.sqrt (L ^ 3) * Λ * B = (Real.sqrt (L ^ 3) * Λ) * B := rfl
            _ ≤ max 1 (Real.sqrt (L ^ 3) * Λ) * B := mul_le_mul_of_nonneg_right h2m hB0)
    have hmb := convHelm_multilinear_bound_of_DtN hL hk hMA hMq hRg_nn hε hδ hm
      hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN
      gs (fun i => hprobe_cd _ _) (fun i => hprobe_helm _ _) hgs_n
      (helmExpProbe (av r) (bv r) (σ r)) (hprobe_cd r (σ r)) (hprobe_helm r (σ r)) hsmall_eps
    dsimp only at hmb
    have hJ_eq : J σ = ∫ x in boxSetND b3 L,
        helmExpProbe (av r) (bv r) (σ r) x *
          ((∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, gs j x) *
              ⟪A m x - B_f m x, gradR3 (gs i) x⟫_ℝ) +
            ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) * ∏ j : Fin (m + 1), gs j x) := by
      dsimp only [J]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      congr 1; congr 1
      · rw [← hsucc_image, Finset.sum_image (fun _ _ _ _ h => hsucc_inj h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have him_er : (Finset.univ.erase i).image r.succAbove =
            (Finset.univ.image r.succAbove).erase (r.succAbove i) :=
          Finset.image_erase hsucc_inj Finset.univ i
        rw [← him_er, Finset.prod_image (fun _ _ _ _ h => hsucc_inj h)]
      · rw [← hsucc_image, Finset.prod_image (fun _ _ _ _ h => hsucc_inj h)]
    rw [hJ_eq]
    have hH1_le := hH1_r (σ r)
    have hterm1 : ((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) *
          (δ * ‖embH1 L hL (helmExpProbe (av r) (bv r) (σ r))
            ((hprobe_cd r (σ r)).of_le (by norm_num))‖) ≤
        ((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH1_le hδ) (by positivity)
    have hterm2 : ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) *
            ‖embH1 L hL (helmExpProbe (av r) (bv r) (σ r))
              ((hprobe_cd r (σ r)).of_le (by norm_num))‖) * ε ≤
        ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H) * ε := by
      have hrem_nn := convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH1_le (by positivity))
          (by positivity)) hε.le
    linarith
  -- Combine `cexp_I_sum_grad_eq_bool_sum` and `cexp_I_sum_eq_harmExp_bool_sum`:
  have hcomb_eq : (∑ d : Fin 3, ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
        boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ))) +
      ((m : ℝ) + 1 : ℂ) * boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ) =
      ∑ σ : Fin (m + 2) → Bool,
        (∏ j : Fin (m + 2), if σ j then (1 : ℂ) else Complex.I) * ((J σ : ℝ) : ℂ) := by
    have hbox_eq : ∀ f : R3 → ℝ,
        boxFourier3D L f (-ξ) =
          ∫ x in boxSetND b3 L, (f x : ℂ) * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) := fun f => by
      unfold boxFourier3D
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [neg_neg, mul_comm]
    have hA_int : ∀ d : Fin 3, IntegrableOn
        (fun x => ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
          ((A m x - B_f m x) d : ℂ)) * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)))
        (boxSetND b3 L) := fun d => by
      have hc : Continuous (fun x => ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
          ((A m x - B_f m x) d : ℂ)) * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))) :=
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp
            ((hA_c m hm).sub (hB_c m hm))))).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
      exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hq_int : IntegrableOn
        (fun x => (((m : ℝ) + 1 : ℂ) * ((q (m + 1) x - p (m + 1) x : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))) (boxSetND b3 L) := by
      have hc : Continuous (fun x => (((m : ℝ) + 1 : ℂ) * ((q (m + 1) x - p (m + 1) x : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))) :=
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((hq_c m hm).sub (hp_c m hm)))).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
      exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hJ_int : ∀ σ : Fin (m + 2) → Bool, IntegrableOn
        (fun x => (∏ j : Fin (m + 2), if σ j then (1 : ℂ) else Complex.I) *
          ((helmExpProbe (av r) (bv r) (σ r) x *
            ((∑ i ∈ Finset.univ.erase r,
              (∏ j ∈ (Finset.univ.erase r).erase i, helmExpProbe (av j) (bv j) (σ j) x) *
                ⟪A m x - B_f m x, gradR3 (helmExpProbe (av i) (bv i) (σ i)) x⟫_ℝ) +
            ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) *
              ∏ j ∈ Finset.univ.erase r, helmExpProbe (av j) (bv j) (σ j) x) : ℝ) : ℂ))
        (boxSetND b3 L) := fun σ => by
      have hc_real : Continuous (fun x => helmExpProbe (av r) (bv r) (σ r) x *
            ((∑ i ∈ Finset.univ.erase r,
              (∏ j ∈ (Finset.univ.erase r).erase i, helmExpProbe (av j) (bv j) (σ j) x) *
                ⟪A m x - B_f m x, gradR3 (helmExpProbe (av i) (bv i) (σ i)) x⟫_ℝ) +
            ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) *
              ∏ j ∈ Finset.univ.erase r, helmExpProbe (av j) (bv j) (σ j) x)) := by
        have hgrad_c : ∀ i : Fin (m + 2),
            Continuous (gradR3 (helmExpProbe (av i) (bv i) (σ i))) := fun i =>
          ch_continuous_gradR3 (hprobe_cd i (σ i))
        exact (hprobe_cd r (σ r)).continuous.mul
          ((ch_cont_finset_sum _ fun i _ =>
            (ch_cont_finset_prod _ fun j _ => (hprobe_cd j (σ j)).continuous).mul
              (((hA_c m hm).sub (hB_c m hm)).inner (hgrad_c i))).add
            ((continuous_const.mul ((hq_c m hm).sub (hp_c m hm))).mul
              (ch_cont_finset_prod _ fun j _ => (hprobe_cd j (σ j)).continuous)))
      have hc : Continuous (fun x =>
          (∏ j : Fin (m + 2), if σ j then (1 : ℂ) else Complex.I) * ((_ : ℝ) : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp hc_real)
      exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
        (boxSetND_subset_closedBox3 L)
    have hlhs_int : (∑ d : Fin 3, ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
          boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ))) +
        ((m : ℝ) + 1 : ℂ) * boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ) =
        ∫ x in boxSetND b3 L,
          ((∑ d : Fin 3, ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
              ((A m x - B_f m x) d : ℂ))) * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) +
          (((m : ℝ) + 1 : ℂ) * ((q (m + 1) x - p (m + 1) x : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))) := by
      have h1 : ∑ d : Fin 3, ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
            boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ)) =
          ∫ x in boxSetND b3 L, (∑ d : Fin 3, ((-(bv r d : ℂ) +
              Complex.I * ((ξ d - av r d : ℝ) : ℂ)) * ((A m x - B_f m x) d : ℂ))) *
            Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) := by
        have hrew : ∀ d : Fin 3, ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
              boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ)) =
            ∫ x in boxSetND b3 L, ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
              ((A m x - B_f m x) d : ℂ)) * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) := fun d => by
          rw [hbox_eq, ← integral_const_mul]
          refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
        simp_rw [hrew]
        rw [← sl_integral_finset_sum _ fun d _ => hA_int d]
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
          (Finset.sum_mul _ _ _).symm
      have h2 : ((m : ℝ) + 1 : ℂ) * boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ) =
          ∫ x in boxSetND b3 L, (((m : ℝ) + 1 : ℂ) * ((q (m + 1) x - p (m + 1) x : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) := by
        rw [hbox_eq, ← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
      rw [h1, h2, ← integral_add ((ch_integrableOn_finset_sum _ fun d _ => hA_int d).congr
        (Eventually.of_forall fun x => (Finset.sum_mul _ _ _).symm)) hq_int]
    have hrhs_int : ∑ σ : Fin (m + 2) → Bool,
          (∏ j : Fin (m + 2), if σ j then (1 : ℂ) else Complex.I) * ((J σ : ℝ) : ℂ) =
        ∫ x in boxSetND b3 L, ∑ σ : Fin (m + 2) → Bool,
          (∏ j : Fin (m + 2), if σ j then (1 : ℂ) else Complex.I) *
            ((helmExpProbe (av r) (bv r) (σ r) x *
              ((∑ i ∈ Finset.univ.erase r,
                (∏ j ∈ (Finset.univ.erase r).erase i, helmExpProbe (av j) (bv j) (σ j) x) *
                  ⟪A m x - B_f m x, gradR3 (helmExpProbe (av i) (bv i) (σ i)) x⟫_ℝ) +
              ((m : ℝ) + 1) * (q (m + 1) x - p (m + 1) x) *
                ∏ j ∈ Finset.univ.erase r, helmExpProbe (av j) (bv j) (σ j) x) : ℝ) : ℂ) := by
      rw [sl_integral_finset_sum _ fun σ _ => hJ_int σ]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [J]
      rw [integral_const_mul]; congr 1; exact integral_ofReal.symm
    rw [hlhs_int, hrhs_int]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    have h1 := cexp_I_sum_grad_eq_bool_sum av bv hsum_b r (fun y => A m y - B_f m y) x
    have h2 := cexp_I_sum_eq_harmExp_bool_sum av bv hsum_b x
    rw [hsum_a] at h1 h2
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod_r : ∏ j : Fin (m + 2), helmExpProbe (av j) (bv j) (σ j) x =
        helmExpProbe (av r) (bv r) (σ r) x *
          ∏ j ∈ Finset.univ.erase r, helmExpProbe (av j) (bv j) (σ j) x :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)).symm
    rw [hprod_r]; push_cast; ring
  rw [hcomb_eq]
  have hnorm_w : ∀ σ : Fin (m + 2) → Bool,
      ‖∏ j : Fin (m + 2), if σ j then (1 : ℂ) else Complex.I‖ = 1 := fun σ => by
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => by cases σ j <;> simp
  calc ‖∑ σ : Fin (m + 2) → Bool,
          (∏ j : Fin (m + 2), if σ j then (1 : ℂ) else Complex.I) * ((J σ : ℝ) : ℂ)‖
      ≤ ∑ σ : Fin (m + 2) → Bool,
          ‖(∏ j : Fin (m + 2), if σ j then (1 : ℂ) else Complex.I) * ((J σ : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Fin (m + 2) → Bool,
          (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H) +
            ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
              (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H) * ε) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_mul, hnorm_w σ, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hJ_bd σ
    _ = (2 : ℝ) ^ (m + 2) * _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **Test-Swap Subtraction Corollary (Cancels `q_{m+1} - p_{m+1}` Identically!):**
For any two test indices `r, s : Fin (m + 2)` in the same `(m + 2)`-probe configuration,
subtracting `I_r` from `I_s` eliminates the scalar reaction term `q_{m+1} - p_{m+1}` identically
and isolates `⟪(ΔA_m)^(-ξ), (b_s - b_r) + i(a_s - a_r)⟫`! -/
theorem convHelm_test_swap_bound
    {L M_A M_q k B Λ ε δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (hB1 : 1 ≤ B) (hΛ : 0 ≤ Λ) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {A B_f : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_f j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_f j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B_f j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    (ξ : R3) (av bv : Fin (m + 2) → R3)
    (hsum_a : ∑ j : Fin (m + 2), av j = ξ)
    (hsum_b : ∑ j : Fin (m + 2), bv j = 0)
    (horth : ∀ j : Fin (m + 2), ⟪av j, bv j⟫_ℝ = 0)
    (hhelm_norm : ∀ j : Fin (m + 2), ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2)
    (hexp_b : ∀ j : Fin (m + 2), ∀ x ∈ closedBox3 L, Real.exp ⟪bv j, x⟫_ℝ ≤ B)
    (hgrad_all : ∀ j : Fin (m + 2), 2 * (‖av j‖ ^ 2 + ‖bv j‖ ^ 2) ≤ Λ ^ 2)
    (hsmall_eps :
      ε * ((m : ℝ) + 1) * (max 1 (Real.sqrt (L ^ 3) * Λ) * B) ≤ convHelmRadius L M_A M_q N k)
    (r s : Fin (m + 2)) :
    let R_g : ℝ := max 1 (Real.sqrt (L ^ 3) * Λ) * B
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + Λ) * B
    ‖∑ d : Fin 3, (((bv s d - bv r d : ℝ) : ℂ) + Complex.I * ((av s d - av r d : ℝ) : ℂ)) *
        boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ)‖ ≤
      2 * ((2 : ℝ) ^ (m + 2) *
        (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H) +
          ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
            (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H) * ε)) := by
  intro R_g H
  have hr := convHelm_linearized_probe_bound_of_decomp hL hk hMA hMq hB1 hΛ hε hδ hm
    hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN
    ξ av bv hsum_a hsum_b horth hhelm_norm hexp_b hgrad_all hsmall_eps r
  have hs := convHelm_linearized_probe_bound_of_decomp hL hk hMA hMq hB1 hΛ hε hδ hm
    hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN
    ξ av bv hsum_a hsum_b horth hhelm_norm hexp_b hgrad_all hsmall_eps s
  dsimp only at hr hs
  have hdiff : ∑ d : Fin 3,
        (((bv s d - bv r d : ℝ) : ℂ) + Complex.I * ((av s d - av r d : ℝ) : ℂ)) *
          boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ) =
      ((∑ d : Fin 3, ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
          boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ))) +
        ((m : ℝ) + 1 : ℂ) * boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ)) -
      ((∑ d : Fin 3, ((-(bv s d : ℂ) + Complex.I * ((ξ d - av s d : ℝ) : ℂ)) *
          boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ))) +
        ((m : ℝ) + 1 : ℂ) * boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ)) := by
    have h1 : ∀ a b c : ℂ, (a + c) - (b + c) = a - b := fun a b c => by ring
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by push_cast; ring
  rw [hdiff]
  exact (norm_sub_le _ _).trans (by linarith)

end HigherOrderConvHelmLinearization3D

/-! ### Section 4: Regime A (Real Plane Waves) & Regime B (Evanescent CGOs) Simultaneous Fourier
Recovery of Both `A_m` and `q_{m+1}` -/

section SimultaneousFourierRecovery3D

/-- Orthonormal-basis coordinate bound: if `‖∑ d, e_j(d) * v_d‖ ≤ M` for all `j : Fin 3` in any
orthonormal basis `e` of `R3`, then `‖v_d‖ ≤ 3 * M` for every Cartesian coordinate `d : Fin 3`. -/
lemma norm_comp_le_three_mul_of_orthonormalBasis (e : OrthonormalBasis (Fin 3) ℝ R3)
    (v : Fin 3 → ℂ) {M : ℝ} (_hM : 0 ≤ M)
    (hb : ∀ j : Fin 3, ‖∑ d : Fin 3, ((e j d : ℝ) : ℂ) * v d‖ ≤ M) (d : Fin 3) :
    ‖v d‖ ≤ 3 * M := by
  have hrecon : v d = ∑ j : Fin 3, ((e j d : ℝ) : ℂ) * ∑ l : Fin 3, ((e j l : ℝ) : ℂ) * v l := by
    have hsum_e : ∀ l : Fin 3, ∑ j : Fin 3, e j d * e j l = if l = d then 1 else 0 := fun l => by
      have hr := e.sum_repr' (EuclideanSpace.single d (1 : ℝ))
      have hcoord := congrArg (fun u : R3 => u l) hr
      rw [ch_sum_ofLp_apply] at hcoord
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right, one_mul,
        starRingEnd_apply, star_trivial] at hcoord
      have hs : (EuclideanSpace.single d (1 : ℝ)) l = if l = d then 1 else 0 := by
        change (Pi.single d (1 : ℝ) : Fin 3 → ℝ) l = _
        simp [Pi.single_apply]
      rwa [hs] at hcoord
    have hswap : ∑ j : Fin 3, ((e j d : ℝ) : ℂ) * ∑ l : Fin 3, ((e j l : ℝ) : ℂ) * v l =
        ∑ l : Fin 3, ((∑ j : Fin 3, e j d * e j l : ℝ) : ℂ) * v l := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hswap]
    have hkr : ∀ l : Fin 3, ((∑ j : Fin 3, e j d * e j l : ℝ) : ℂ) * v l =
        if l = d then v d else 0 := fun l => by
      rw [hsum_e l]; split_ifs with hld
      · subst hld; simp
      · simp
    simp_rw [hkr]
    simp
  rw [hrecon]
  calc ‖∑ j : Fin 3, ((e j d : ℝ) : ℂ) * ∑ l : Fin 3, ((e j l : ℝ) : ℂ) * v l‖
      ≤ ∑ j : Fin 3, ‖((e j d : ℝ) : ℂ) * ∑ l : Fin 3, ((e j l : ℝ) : ℂ) * v l‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, M := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hed : |e j d| ≤ 1 := by
          have h1 : |e j d| ≤ ‖e j‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e j) d
          rwa [e.orthonormal.1 j] at h1
        calc |e j d| * ‖∑ l : Fin 3, ((e j l : ℝ) : ℂ) * v l‖
            ≤ 1 * M := mul_le_mul hed (hb j) (norm_nonneg _) zero_le_one
          _ = M := one_mul M
    _ = 3 * M := by simp

/-- Exact identity `ξ = ‖ξ‖ • cgoFrame ξ 0` for every `ξ : R3`. -/
lemma ch_eq_norm_smul_cgoFrame_zero (ξ : R3) : ξ = ‖ξ‖ • cgoFrame ξ 0 := by
  have hr := ((cgoFrame ξ).sum_repr' ξ).symm
  rw [Fin.sum_univ_three] at hr
  have h0 : ⟪cgoFrame ξ 0, ξ⟫_ℝ = ‖ξ‖ := by rw [real_inner_comm]; exact cgoFrame_inner_zero ξ
  have h1 : ⟪cgoFrame ξ 1, ξ⟫_ℝ = 0 := by rw [real_inner_comm]; exact cgoFrame_inner_one ξ
  have h2 : ⟪cgoFrame ξ 2, ξ⟫_ℝ = 0 := by rw [real_inner_comm]; exact cgoFrame_inner_two ξ
  rw [h0, h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hr
  exact hr

/-- Helper: extract a scalar `q`-Fourier bound from a single probe bound `M_I` and componentwise
`A`-Fourier bound `M_A_hat`. -/
lemma norm_q_fourier_of_probe_and_A {m : ℕ} {a b ξ : R3} {v : Fin 3 → ℂ} {qhat : ℂ}
    {M_I M_A_hat : ℝ} (_hMA : 0 ≤ M_A_hat)
    (hI : ‖(∑ d : Fin 3, ((-(b d : ℂ) + Complex.I * ((ξ d - a d : ℝ) : ℂ)) * v d)) +
        ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I)
    (hA : ∀ d : Fin 3, ‖v d‖ ≤ M_A_hat) :
    ‖qhat‖ ≤ M_I + 3 * (‖b‖ + ‖ξ‖ + ‖a‖) * M_A_hat := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsum_bd : ‖∑ d : Fin 3, ((-(b d : ℂ) + Complex.I * ((ξ d - a d : ℝ) : ℂ)) * v d)‖ ≤
      3 * (‖b‖ + ‖ξ‖ + ‖a‖) * M_A_hat := by
    calc _ ≤ ∑ d : Fin 3, ‖(-(b d : ℂ) + Complex.I * ((ξ d - a d : ℝ) : ℂ)) * v d‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _d : Fin 3, (‖b‖ + ‖ξ‖ + ‖a‖) * M_A_hat := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [norm_mul]
          have hc : ‖-(b d : ℂ) + Complex.I * ((ξ d - a d : ℝ) : ℂ)‖ ≤ ‖b‖ + ‖ξ‖ + ‖a‖ := by
            have h1 : ‖-(b d : ℂ)‖ ≤ ‖b‖ := by
              rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le b d
            have h2 : ‖Complex.I * ((ξ d - a d : ℝ) : ℂ)‖ ≤ ‖ξ‖ + ‖a‖ := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
              have hξd : |ξ d| ≤ ‖ξ‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ d
              have had : |a d| ≤ ‖a‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a d
              exact (abs_sub _ _).trans (add_le_add hξd had)
            exact (norm_add_le _ _).trans (by linarith)
          exact mul_le_mul hc (hA d) (norm_nonneg _) (by positivity)
      _ = 3 * (‖b‖ + ‖ξ‖ + ‖a‖) * M_A_hat := by simp; ring
  have hq_scaled : ‖((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I + 3 * (‖b‖ + ‖ξ‖ + ‖a‖) * M_A_hat := by
    have hrew : ((m : ℝ) + 1 : ℂ) * qhat =
        ((∑ d : Fin 3, ((-(b d : ℂ) + Complex.I * ((ξ d - a d : ℝ) : ℂ)) * v d)) +
          ((m : ℝ) + 1 : ℂ) * qhat) -
        (∑ d : Fin 3, ((-(b d : ℂ) + Complex.I * ((ξ d - a d : ℝ) : ℂ)) * v d)) := by ring
    rw [hrew]
    exact (norm_sub_le _ _).trans (add_le_add hI hsum_bd)
  have hnorm_m1 : ‖((m : ℝ) + 1 : ℂ) * qhat‖ = ((m : ℝ) + 1) * ‖qhat‖ := by
    rw [norm_mul, show ((m : ℝ) + 1 : ℂ) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnorm_m1] at hq_scaled
  have hle1 : ‖qhat‖ ≤ ((m : ℝ) + 1) * ‖qhat‖ := le_mul_of_one_le_left (norm_nonneg _) hm1
  linarith

/-- Explicit `k`-independent prefactor for Regime A (`‖ξ‖ ≤ m k`) real plane-wave Fourier bounds
(both `A_m` and `q_{m+1}`). -/
def convHelmLowFreqConst (L M_A M_q : ℝ) (N m : ℕ) : ℝ :=
  let cV : ℝ := max 1 (2 * Real.sqrt (L ^ 3))
  let cR : ℝ := convHelmRadiusPolyCoeff L M_A M_q N
  let M0 : ℝ :=
    (2 : ℝ) ^ (m + 2) *
      (((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          ((2 * ((m : ℝ) + 1) * cV / cR) ^ (m + 1) * (3 * Real.sqrt (L ^ 3))) +
        ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV) ^ (m + 2) *
            (3 * Real.sqrt (L ^ 3)) * (cR / (2 * ((m : ℝ) + 1) * cV))))
  max (6 * (L / Real.pi)) (37 + 3 * (m : ℝ)) * M0

lemma convHelmLowFreqConst_nonneg {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (N m : ℕ) : 0 ≤ convHelmLowFreqConst L M_A M_q N m := by
  unfold convHelmLowFreqConst
  have hcR := convHelmRadiusPolyCoeff_pos (L := L) hMA hMq N
  have hrem := convHelmRemPolyCoeff_nonneg (L := L) hMA hMq N m
  positivity

private lemma convHelm_low_freq_ge2 {L k M_I : ℝ} {m : ℕ} (hm2 : 2 ≤ m)
    (hL : 0 < L) (hk_pos : 0 < k) (hk_ge : Real.pi / L ≤ k) (hMI_nn : 0 ≤ M_I)
    {ξ : R3} (hξ : ‖ξ‖ ≤ (m : ℝ) * k) {v : Fin 3 → ℂ} {qhat : ℂ}
    (hreal_probe : ∀ (av : Fin (m + 2) → R3),
      (∑ j : Fin (m + 2), av j = ξ) → (∀ j : Fin (m + 2), ‖av j‖ = k) →
      ∀ r : Fin (m + 2),
        ‖(∑ d : Fin 3, (Complex.I * ((ξ d - av r d : ℝ) : ℂ)) * v d) +
          ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I) :
    (∀ d : Fin 3, ‖v d‖ ≤ 6 * (L / Real.pi) * M_I) ∧
    ‖qhat‖ ≤ (37 + 3 * (m : ℝ)) * M_I := by
  have hk_inv_le : 1 / k ≤ L / Real.pi := by
    have h1 := one_div_le_one_div_of_le (div_pos Real.pi_pos hL) hk_ge
    rwa [one_div_div] at h1
  obtain ⟨w, hw_norm, hw_sum⟩ := exists_sphere_sum_eq m hm2 hk_pos ξ hξ
  have hAd : ∀ d : Fin 3, ‖v d‖ ≤ M_I / k := fun d => by
    let ed : R3 := EuclideanSpace.single d (1 : ℝ)
    have hed_norm : ‖ed‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hpt : ∀ l : Fin 3, (ed l) ^ 2 = if l = d then 1 else 0 := fun l => by
        change ((Pi.single d (1 : ℝ) : Fin 3 → ℝ) l) ^ 2 = _
        by_cases hld : l = d <;> simp [hld]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_congr rfl fun l _ => hpt l]
      simp
    let av : Fin (m + 2) → R3 := fun j =>
      if j.val = 0 then k • ed else if j.val = 1 then (-k) • ed else w ⟨j.val - 2, by omega⟩
    have hnorm_a : ∀ j : Fin (m + 2), ‖av j‖ = k := fun j => by
      dsimp only [av]
      split_ifs
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos, hed_norm, mul_one]
      · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hk_pos, hed_norm, mul_one]
      · exact hw_norm ⟨j.val - 2, by omega⟩
    have hsum_a : ∑ j : Fin (m + 2), av j = ξ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : av 0 = k • ed := by simp [av]
      have h1 : av (Fin.succ 0) = (-k) • ed := by simp [av]
      have hrest : ∑ j : Fin m, av (Fin.succ (Fin.succ j)) = ∑ j : Fin m, w j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [av]
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_eq_right]
        congr 1
      rw [h0, h1, hrest, hw_sum, neg_smul, add_neg_cancel_left]
    have hI0 := hreal_probe av hsum_a hnorm_a 0
    have hI1 := hreal_probe av hsum_a hnorm_a (Fin.succ 0)
    have hdiff : Complex.I * ((2 * k : ℝ) : ℂ) * v d =
        ((∑ l : Fin 3, (Complex.I * ((ξ l - av (Fin.succ 0) l : ℝ) : ℂ)) * v l) +
          ((m : ℝ) + 1 : ℂ) * qhat) -
        ((∑ l : Fin 3, (Complex.I * ((ξ l - av 0 l : ℝ) : ℂ)) * v l) +
          ((m : ℝ) + 1 : ℂ) * qhat) := by
      have h1 : ∀ x y z : ℂ, (x + z) - (y + z) = x - y := fun x y z => by ring
      rw [h1, ← Finset.sum_sub_distrib]
      have hpt : ∀ l : Fin 3,
          (Complex.I * ((ξ l - av (Fin.succ 0) l : ℝ) : ℂ)) * v l -
          (Complex.I * ((ξ l - av 0 l : ℝ) : ℂ)) * v l =
          if l = d then Complex.I * ((2 * k : ℝ) : ℂ) * v d else 0 := fun l => by
        have hed_l : ed l = if l = d then 1 else 0 := by
          change (Pi.single d (1 : ℝ) : Fin 3 → ℝ) l = _; simp [Pi.single_apply]
        have ha0 : av 0 l = if l = d then k else 0 := by
          have : av 0 = k • ed := by simp [av]
          rw [this, PiLp.smul_apply, smul_eq_mul, hed_l]; split_ifs <;> ring
        have ha1 : av (Fin.succ 0) l = if l = d then -k else 0 := by
          have : av (Fin.succ 0) = (-k) • ed := by simp [av]
          rw [this, PiLp.smul_apply, smul_eq_mul, hed_l]; split_ifs <;> ring
        rw [ha0, ha1]
        split_ifs with hld
        · subst hld; push_cast; ring
        · push_cast; ring
      simp_rw [hpt]; simp
    have h2k_bd : 2 * k * ‖v d‖ ≤ 2 * M_I := by
      have h1 : ‖Complex.I * ((2 * k : ℝ) : ℂ) * v d‖ ≤ 2 * M_I := by
        rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)] at h1
      exact h1
    rw [le_div_iff₀ hk_pos]; linarith
  have hA_bd : ∀ d : Fin 3, ‖v d‖ ≤ 6 * (L / Real.pi) * M_I := fun d => by
    calc ‖v d‖ ≤ M_I / k := hAd d
      _ = (1 / k) * M_I := by ring
      _ ≤ (L / Real.pi) * M_I := mul_le_mul_of_nonneg_right hk_inv_le hMI_nn
      _ ≤ 6 * (L / Real.pi) * M_I := by
          have : 0 ≤ (L / Real.pi) * M_I := by positivity
          linarith
  let e0 : R3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hpt : ∀ l : Fin 3, (e0 l) ^ 2 = if l = (0 : Fin 3) then 1 else 0 := fun l => by
      change ((Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) l) ^ 2 = _
      by_cases hl0 : l = 0 <;> simp [hl0]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl fun l _ => hpt l]
    simp
  let av0 : Fin (m + 2) → R3 := fun j =>
    if j.val = 0 then k • e0 else if j.val = 1 then (-k) • e0 else w ⟨j.val - 2, by omega⟩
  have hnorm_a0 : ∀ j : Fin (m + 2), ‖av0 j‖ = k := fun j => by
    dsimp only [av0]
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos, he0_norm, mul_one]
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hk_pos, he0_norm, mul_one]
    · exact hw_norm ⟨j.val - 2, by omega⟩
  have hsum_a0 : ∑ j : Fin (m + 2), av0 j = ξ := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : av0 0 = k • e0 := by simp [av0]
    have h1 : av0 (Fin.succ 0) = (-k) • e0 := by simp [av0]
    have hrest : ∑ j : Fin m, av0 (Fin.succ (Fin.succ j)) = ∑ j : Fin m, w j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [av0]
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_eq_right]
      congr 1
    rw [h0, h1, hrest, hw_sum, neg_smul, add_neg_cancel_left]
  have hI0' : ‖(∑ d : Fin 3, ((-(((0 : R3) d : ℝ) : ℂ) +
        Complex.I * ((ξ d - av0 0 d : ℝ) : ℂ)) * v d)) +
      ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I := by
    simpa using hreal_probe av0 hsum_a0 hnorm_a0 0
  have hq_raw := norm_q_fourier_of_probe_and_A (by positivity : 0 ≤ M_I / k) hI0' hAd
  rw [norm_zero, zero_add, hnorm_a0 0] at hq_raw
  have hq_bd : ‖qhat‖ ≤ (37 + 3 * (m : ℝ)) * M_I := by
    have h1 : 3 * (‖ξ‖ + k) * (M_I / k) ≤ 3 * ((m : ℝ) * k + k) * (M_I / k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
        (by positivity)
    have h2 : 3 * ((m : ℝ) * k + k) * (M_I / k) = (3 * (m : ℝ) + 3) * M_I := by
      field_simp [hk_pos.ne']
    linarith
  exact ⟨hA_bd, hq_bd⟩

private lemma convHelm_low_freq_one {L k M_I : ℝ}
    (hL : 0 < L) (hk_pos : 0 < k) (hk_ge : Real.pi / L ≤ k) (hMI_nn : 0 ≤ M_I)
    {ξ : R3} (hξ : ‖ξ‖ ≤ k) {v : Fin 3 → ℂ} {qhat : ℂ}
    (hreal_probe : ∀ (av : Fin 3 → R3),
      (∑ j : Fin 3, av j = ξ) → (∀ j : Fin 3, ‖av j‖ = k) →
      ∀ r : Fin 3,
        ‖(∑ d : Fin 3, (Complex.I * ((ξ d - av r d : ℝ) : ℂ)) * v d) +
          (((1 : ℕ) : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I) :
    (∀ d : Fin 3, ‖v d‖ ≤ 6 * (L / Real.pi) * M_I) ∧
    ‖qhat‖ ≤ (37 + 3 * ((1 : ℕ) : ℝ)) * M_I := by
  have hk_inv_le : 1 / k ≤ L / Real.pi := by
    have h1 := one_div_le_one_div_of_le (div_pos Real.pi_pos hL) hk_ge
    rwa [one_div_div] at h1
  set e := cgoFrame ξ
  set u0 : R3 := e 0
  set u1 : R3 := e 1
  set u2 : R3 := e 2
  have hξ_eq : ξ = ‖ξ‖ • u0 := ch_eq_norm_smul_cgoFrame_zero ξ
  set t : ℝ := (‖ξ‖ - k) / 2
  have ht_sq : t ^ 2 ≤ k ^ 2 / 4 := by
    have ht1 : -k / 2 ≤ t := by dsimp only [t]; linarith [norm_nonneg ξ]
    have ht2 : t ≤ 0 := by dsimp only [t]; linarith
    nlinarith
  set s : ℝ := Real.sqrt (k ^ 2 - t ^ 2)
  have hs_sq : s ^ 2 = k ^ 2 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs_ge : k / 2 ≤ s := by
    have hnn : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith [hs_sq, ht_sq]
  have htriple : ∀ (w : R3), ‖w‖ = 1 → ⟪u0, w⟫_ℝ = 0 →
      ‖∑ d : Fin 3, ((w d : ℝ) : ℂ) * v d‖ ≤ 2 * M_I / k ∧
      ‖∑ d : Fin 3, ((u0 d : ℝ) : ℂ) * v d‖ ≤ 2 * M_I / k := by
    intro w hw_norm hu0w
    have hu0_norm : ‖u0‖ = 1 := e.orthonormal.1 0
    let av : Fin 3 → R3 := fun j =>
      if j = 0 then t • u0 + s • w else if j = 1 then t • u0 - s • w else k • u0
    have hnorm_a : ∀ j : Fin 3, ‖av j‖ = k := fun j => by
      fin_cases j
      · change ‖t • u0 + s • w‖ = k
        have hsq : ‖t • u0 + s • w‖ ^ 2 = k ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            hu0_norm, hw_norm, mul_one, mul_one, inner_smul_left, inner_smul_right, hu0w]
          simp only [conj_trivial, mul_zero, sq_abs]; linarith [hs_sq]
        nlinarith [norm_nonneg (t • u0 + s • w)]
      · change ‖t • u0 - s • w‖ = k
        have hsq : ‖t • u0 - s • w‖ ^ 2 = k ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            hu0_norm, hw_norm, mul_one, mul_one, inner_smul_left, inner_smul_right, hu0w]
          simp only [conj_trivial, mul_zero, sq_abs]; linarith [hs_sq]
        nlinarith [norm_nonneg (t • u0 - s • w)]
      · change ‖k • u0‖ = k
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos, hu0_norm, mul_one]
    have hsum_a : ∑ j : Fin 3, av j = ξ := by
      rw [Fin.sum_univ_three]
      change (t • u0 + s • w) + (t • u0 - s • w) + k • u0 = ξ
      rw [hξ_eq]
      have h1 : (t • u0 + s • w) + (t • u0 - s • w) + k • u0 = (2 * t + k) • u0 := by module
      rw [h1]; congr 1; dsimp only [t]; ring
    have hI0 := hreal_probe av hsum_a hnorm_a 0
    have hI1 := hreal_probe av hsum_a hnorm_a 1
    have hI2 := hreal_probe av hsum_a hnorm_a 2
    have hw_bd : ‖∑ d : Fin 3, ((w d : ℝ) : ℂ) * v d‖ ≤ 2 * M_I / k := by
      have hdiff : Complex.I * ((2 * s : ℝ) : ℂ) * ∑ d : Fin 3, ((w d : ℝ) : ℂ) * v d =
          ((∑ d : Fin 3, (Complex.I * ((ξ d - av 1 d : ℝ) : ℂ)) * v d) +
            (((1 : ℕ) : ℝ) + 1 : ℂ) * qhat) -
          ((∑ d : Fin 3, (Complex.I * ((ξ d - av 0 d : ℝ) : ℂ)) * v d) +
            (((1 : ℕ) : ℝ) + 1 : ℂ) * qhat) := by
        have h1 : ∀ x y z : ℂ, (x + z) - (y + z) = x - y := fun x y z => by ring
        rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        have ha0 : av 0 d = t * u0 d + s * w d := by simp [av]
        have ha1 : av 1 d = t * u0 d - s * w d := by simp [av]
        rw [ha0, ha1]; push_cast; ring
      have hbd1 : 2 * s * ‖∑ d : Fin 3, ((w d : ℝ) : ℂ) * v d‖ ≤ 2 * M_I := by
        have h1 : ‖Complex.I * ((2 * s : ℝ) : ℂ) * ∑ d : Fin 3, ((w d : ℝ) : ℂ) * v d‖ ≤
            2 * M_I := by
          rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)] at h1
        exact h1
      rw [le_div_iff₀ hk_pos]
      have hks : k * ‖∑ d : Fin 3, ((w d : ℝ) : ℂ) * v d‖ ≤
          2 * s * ‖∑ d : Fin 3, ((w d : ℝ) : ℂ) * v d‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      linarith
    have hu0_bd : ‖∑ d : Fin 3, ((u0 d : ℝ) : ℂ) * v d‖ ≤ 2 * M_I / k := by
      have hdiff : Complex.I * ((3 * k - ‖ξ‖ : ℝ) : ℂ) *
            ∑ d : Fin 3, ((u0 d : ℝ) : ℂ) * v d =
          (((∑ d : Fin 3, (Complex.I * ((ξ d - av 0 d : ℝ) : ℂ)) * v d) +
            (((1 : ℕ) : ℝ) + 1 : ℂ) * qhat) -
           ((∑ d : Fin 3, (Complex.I * ((ξ d - av 2 d : ℝ) : ℂ)) * v d) +
            (((1 : ℕ) : ℝ) + 1 : ℂ) * qhat)) +
          (((∑ d : Fin 3, (Complex.I * ((ξ d - av 1 d : ℝ) : ℂ)) * v d) +
            (((1 : ℕ) : ℝ) + 1 : ℂ) * qhat) -
           ((∑ d : Fin 3, (Complex.I * ((ξ d - av 2 d : ℝ) : ℂ)) * v d) +
            (((1 : ℕ) : ℝ) + 1 : ℂ) * qhat)) := by
        have h1 : ∀ x y z : ℂ, (x + z) - (y + z) = x - y := fun x y z => by ring
        rw [h1, h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        have ha0 : av 0 d = t * u0 d + s * w d := by simp [av]
        have ha1 : av 1 d = t * u0 d - s * w d := by simp [av]
        have ha2 : av 2 d = k * u0 d := by simp [av]
        rw [ha0, ha1, ha2]; dsimp only [t]; push_cast; ring
      have hbd1 : (3 * k - ‖ξ‖) * ‖∑ d : Fin 3, ((u0 d : ℝ) : ℂ) * v d‖ ≤ 4 * M_I := by
        have h1 : ‖Complex.I * ((3 * k - ‖ξ‖ : ℝ) : ℂ) *
            ∑ d : Fin 3, ((u0 d : ℝ) : ℂ) * v d‖ ≤ 4 * M_I := by
          rw [hdiff]
          have h02 := (norm_sub_le
            ((∑ d : Fin 3, (Complex.I * ((ξ d - av 0 d : ℝ) : ℂ)) * v d) +
              (((1 : ℕ) : ℝ) + 1 : ℂ) * qhat)
            ((∑ d : Fin 3, (Complex.I * ((ξ d - av 2 d : ℝ) : ℂ)) * v d) +
              (((1 : ℕ) : ℝ) + 1 : ℂ) * qhat)).trans (add_le_add hI0 hI2)
          have h12 := (norm_sub_le
            ((∑ d : Fin 3, (Complex.I * ((ξ d - av 1 d : ℝ) : ℂ)) * v d) +
              (((1 : ℕ) : ℝ) + 1 : ℂ) * qhat)
            ((∑ d : Fin 3, (Complex.I * ((ξ d - av 2 d : ℝ) : ℂ)) * v d) +
              (((1 : ℕ) : ℝ) + 1 : ℂ) * qhat)).trans (add_le_add hI1 hI2)
          exact (norm_add_le _ _).trans (by linarith)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)] at h1
        exact h1
      rw [le_div_iff₀ hk_pos]
      have h2k : 2 * k * ‖∑ d : Fin 3, ((u0 d : ℝ) : ℂ) * v d‖ ≤
          (3 * k - ‖ξ‖) * ‖∑ d : Fin 3, ((u0 d : ℝ) : ℂ) * v d‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      linarith
    exact ⟨hw_bd, hu0_bd⟩
  have ⟨hu1_bd, hu0_bd⟩ := htriple u1 (e.orthonormal.1 1) (e.orthonormal.2 (by decide))
  have ⟨hu2_bd, _⟩ := htriple u2 (e.orthonormal.1 2) (e.orthonormal.2 (by decide))
  have he_bd : ∀ j : Fin 3, ‖∑ d : Fin 3, ((e j d : ℝ) : ℂ) * v d‖ ≤ 2 * M_I / k := by
    intro j; fin_cases j
    · exact hu0_bd
    · exact hu1_bd
    · exact hu2_bd
  have hAd : ∀ d : Fin 3, ‖v d‖ ≤ 6 * M_I / k := fun d =>
    (norm_comp_le_three_mul_of_orthonormalBasis e v (by positivity) he_bd d).trans_eq (by ring)
  have hA_bd : ∀ d : Fin 3, ‖v d‖ ≤ 6 * (L / Real.pi) * M_I := fun d => by
    calc ‖v d‖ ≤ 6 * M_I / k := hAd d
      _ = 6 * (1 / k) * M_I := by ring
      _ ≤ 6 * (L / Real.pi) * M_I :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_inv_le (by norm_num)) hMI_nn
  let av1 : Fin 3 → R3 := fun j =>
    if j = 0 then t • u0 + s • u1 else if j = 1 then t • u0 - s • u1 else k • u0
  have hnorm_a1 : ∀ j : Fin 3, ‖av1 j‖ = k := fun j => by
    have hu0_n : ‖u0‖ = 1 := e.orthonormal.1 0
    have hu1_n : ‖u1‖ = 1 := e.orthonormal.1 1
    have hu01 : ⟪u0, u1⟫_ℝ = 0 := e.orthonormal.2 (by decide)
    fin_cases j
    · change ‖t • u0 + s • u1‖ = k
      have hsq : ‖t • u0 + s • u1‖ ^ 2 = k ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hu0_n, hu1_n, mul_one, mul_one, inner_smul_left, inner_smul_right, hu01]
        simp only [conj_trivial, mul_zero, sq_abs]; linarith [hs_sq]
      nlinarith [norm_nonneg (t • u0 + s • u1)]
    · change ‖t • u0 - s • u1‖ = k
      have hsq : ‖t • u0 - s • u1‖ ^ 2 = k ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hu0_n, hu1_n, mul_one, mul_one, inner_smul_left, inner_smul_right, hu01]
        simp only [conj_trivial, mul_zero, sq_abs]; linarith [hs_sq]
      nlinarith [norm_nonneg (t • u0 - s • u1)]
    · change ‖k • u0‖ = k
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos, hu0_n, mul_one]
  have hsum_a1 : ∑ j : Fin 3, av1 j = ξ := by
    rw [Fin.sum_univ_three]
    change (t • u0 + s • u1) + (t • u0 - s • u1) + k • u0 = ξ
    rw [hξ_eq]
    have h1 : (t • u0 + s • u1) + (t • u0 - s • u1) + k • u0 = (2 * t + k) • u0 := by module
    rw [h1]; congr 1; dsimp only [t]; ring
  have hI2' : ‖(∑ d : Fin 3, ((-(((0 : R3) d : ℝ) : ℂ) +
        Complex.I * ((ξ d - av1 2 d : ℝ) : ℂ)) * v d)) +
      (((1 : ℕ) : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I := by
    simpa using hreal_probe av1 hsum_a1 hnorm_a1 2
  have hq_raw := norm_q_fourier_of_probe_and_A (by positivity : 0 ≤ 6 * M_I / k) hI2' hAd
  rw [norm_zero, zero_add, hnorm_a1 2] at hq_raw
  have hq_bd : ‖qhat‖ ≤ (37 + 3 * ((1 : ℕ) : ℝ)) * M_I := by
    have h1 : 3 * (‖ξ‖ + k) * (6 * M_I / k) ≤ 3 * (k + k) * (6 * M_I / k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
        (by positivity)
    have h2 : 3 * (k + k) * (6 * M_I / k) = 36 * M_I := by field_simp [hk_pos.ne']; ring
    push_cast; linarith
  exact ⟨hA_bd, hq_bd⟩

/-- **Regime A (Real Plane-Wave Hölder Fourier Stability on `‖ξ‖ ≤ m k`, ZERO `e^{c k}` blowup!):**
For every `m ∈ Finset.Icc 1 N`, spectral-gap `k ≥ π / L`, `0 < δ ≤ 1`, and `‖ξ‖ ≤ m k`:
BOTH every component `(A_m - B_m)_d` (`d : Fin 3`) AND the scalar reaction `(q_{m+1} - p_{m+1})`
satisfy unconditional polynomial-in-`k` Hölder Fourier stability
`≤ convHelmLowFreqConst L M_A M_q N m * (1 + k)^(3 m + 4) * δ^{1 / (m + 2)}`! -/
theorem convHelm_fourier_holder_low_freq
    {L M_A M_q k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hk_ge : Real.pi / L ≤ k) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {A B_f : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_f j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_f j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B_f j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {ξ : R3} (hξ : ‖ξ‖ ≤ (m : ℝ) * k) :
    (∀ d : Fin 3, ‖boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ)‖ ≤
      convHelmLowFreqConst L M_A M_q N m * (1 + k) ^ (3 * m + 4) *
        δ ^ (1 / ((m : ℝ) + 2))) ∧
    ‖boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ)‖ ≤
      convHelmLowFreqConst L M_A M_q N m * (1 + k) ^ (3 * m + 4) *
        δ ^ (1 / ((m : ℝ) + 2)) := by
  have hk_pos : 0 < k := hk.1
  have h1k_ge1 : (1 : ℝ) ≤ 1 + k := by linarith
  set cV : ℝ := max 1 (2 * Real.sqrt (L ^ 3))
  have hcV_ge1 : 1 ≤ cV := le_max_left _ _
  have hcV_pos : 0 < cV := lt_of_lt_of_le zero_lt_one hcV_ge1
  set cR : ℝ := convHelmRadiusPolyCoeff L M_A M_q N
  have hcR_pos : 0 < cR := convHelmRadiusPolyCoeff_pos hMA hMq N
  set Λ : ℝ := 2 * (1 + k)
  have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  set R_g : ℝ := max 1 (Real.sqrt (L ^ 3) * Λ) * 1
  have hRg_le : R_g ≤ cV * (1 + k) := by
    dsimp only [R_g, Λ, cV]; rw [mul_one]
    refine max_le ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) h1k_ge1
    · have h1 : Real.sqrt (L ^ 3) * (2 * (1 + k)) = (2 * Real.sqrt (L ^ 3)) * (1 + k) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  set H : ℝ := Real.sqrt (L ^ 3) * (1 + Λ) * 1
  have hH_le : H ≤ 3 * Real.sqrt (L ^ 3) * (1 + k) := by
    dsimp only [H, Λ]; rw [mul_one]
    have h1 : 1 + 2 * (1 + k) ≤ 3 * (1 + k) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (L ^ 3))
    linarith
  set α : ℝ := cR / (2 * ((m : ℝ) + 1) * cV)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  set ε : ℝ := (α / (1 + k) ^ 3) * δ ^ (1 / ((m : ℝ) + 2))
  have hε_pos : 0 < ε := by
    dsimp only [ε]; exact mul_pos (div_pos hα_pos (by positivity)) (Real.rpow_pos_of_pos hδ_pos _)
  have hδ_rpow_le1 : δ ^ (1 / ((m : ℝ) + 2)) ≤ 1 :=
    Real.rpow_le_one hδ_pos.le hδ_le (by positivity)
  have hsmall_eps : ε * ((m : ℝ) + 1) * (max 1 (Real.sqrt (L ^ 3) * Λ) * 1) ≤
      convHelmRadius L M_A M_q N k := by
    have h1 : ε ≤ α / (1 + k) ^ 3 := by
      dsimp only [ε]
      exact (mul_le_mul_of_nonneg_left hδ_rpow_le1 (by positivity)).trans_eq (mul_one _)
    have h2 : ε * ((m : ℝ) + 1) * R_g ≤ (α / (1 + k) ^ 3) * ((m : ℝ) + 1) * (cV * (1 + k)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hRg_le
        (by positivity) (by positivity)
    have h3 : (α / (1 + k) ^ 3) * ((m : ℝ) + 1) * (cV * (1 + k)) = cR / (2 * (1 + k) ^ 2) := by
      dsimp only [α]
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have h1k_ne : 1 + k ≠ 0 := by positivity
      field_simp [hm1_ne, hcV_pos.ne', h1k_ne]
    have h4 : cR / (2 * (1 + k) ^ 2) ≤ cR / (1 + k) ^ 2 := by
      refine div_le_div_of_nonneg_left hcR_pos.le (by positivity) ?_; nlinarith
    exact h2.trans (by
      rw [h3]; exact h4.trans (convHelmRadiusPolyCoeff_div_le hL hk_pos.le hMA hMq N))
  -- Bound the raw probe ceiling `M_raw` by `M0 * (1 + k)^(3 m + 4) * δ^{1 / (m + 2)}`:
  set M0 : ℝ :=
    (2 : ℝ) ^ (m + 2) *
      (((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          ((2 * ((m : ℝ) + 1) * cV / cR) ^ (m + 1) * (3 * Real.sqrt (L ^ 3))) +
        ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV) ^ (m + 2) *
            (3 * Real.sqrt (L ^ 3)) * α))
  set M_I : ℝ := M0 * (1 + k) ^ (3 * m + 4) * δ ^ (1 / ((m : ℝ) + 2))
  have hM0_nn : 0 ≤ M0 := by
    dsimp only [M0]; have := convHelmRemPolyCoeff_nonneg (L := L) hMA hMq N m; positivity
  have hMI_nn : 0 ≤ M_I := by dsimp only [M_I]; positivity
  have hraw_le : (2 : ℝ) ^ (m + 2) *
      (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H) +
        ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H) * ε) ≤ M_I := by
    have hδ_split : δ / (δ ^ (1 / ((m : ℝ) + 2))) ^ (m + 1) = δ ^ (1 / ((m : ℝ) + 2)) := by
      rw [← Real.rpow_natCast (δ ^ (1 / ((m : ℝ) + 2))) (m + 1),
        ← Real.rpow_mul hδ_pos.le, div_eq_iff (Real.rpow_pos_of_pos hδ_pos _).ne',
        ← Real.rpow_add hδ_pos]
      conv_lhs => rw [← Real.rpow_one δ]
      congr 1
      have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
      push_cast; field_simp [hm2_ne]; ring
    have ht1 : ((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H) ≤
        ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          ((2 * ((m : ℝ) + 1) * cV / cR) ^ (m + 1) * (3 * Real.sqrt (L ^ 3))) *
          (1 + k) ^ (3 * m + 4) * δ ^ (1 / ((m : ℝ) + 2)) := by
      have hε_pow : ε ^ (m + 1) =
          (α / (1 + k) ^ 3) ^ (m + 1) * (δ ^ (1 / ((m : ℝ) + 2))) ^ (m + 1) := by
        dsimp only [ε]; rw [mul_pow]
      have hinv_α : (α / (1 + k) ^ 3)⁻¹ = (2 * ((m : ℝ) + 1) * cV / cR) * (1 + k) ^ 3 := by
        dsimp only [α]
        have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hcR_pos.ne', hcV_pos.ne', hm1_ne]
      have hrew : ((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H) =
          ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
            ((α / (1 + k) ^ 3)⁻¹) ^ (m + 1) * (δ / (δ ^ (1 / ((m : ℝ) + 2))) ^ (m + 1)) * H := by
        rw [hε_pow, inv_pow]; ring
      rw [hrew, hinv_α, mul_pow, hδ_split, ← pow_mul]
      have hpow_eq : (1 + k) ^ (3 * (m + 1)) * (1 + k) = (1 + k) ^ (3 * m + 4) := by
        rw [← pow_succ]; rfl
      calc ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
            ((2 * ((m : ℝ) + 1) * cV / cR) ^ (m + 1) * (1 + k) ^ (3 * (m + 1))) *
            δ ^ (1 / ((m : ℝ) + 2)) * H
          ≤ ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
              ((2 * ((m : ℝ) + 1) * cV / cR) ^ (m + 1) * (1 + k) ^ (3 * (m + 1))) *
              δ ^ (1 / ((m : ℝ) + 2)) * (3 * Real.sqrt (L ^ 3) * (1 + k)) :=
            mul_le_mul_of_nonneg_left hH_le (by positivity)
        _ = ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
              ((2 * ((m : ℝ) + 1) * cV / cR) ^ (m + 1) * (3 * Real.sqrt (L ^ 3))) *
              ((1 + k) ^ (3 * (m + 1)) * (1 + k)) * δ ^ (1 / ((m : ℝ) + 2)) := by ring
        _ = _ := by rw [hpow_eq]
    have ht2 : ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H) * ε ≤
        ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV) ^ (m + 2) *
            (3 * Real.sqrt (L ^ 3)) * α) * (1 + k) ^ (3 * m + 4) * δ ^ (1 / ((m : ℝ) + 2)) := by
      have hrem_bd := convHelmRemConst_le_poly hL hk_pos.le hMA hMq N m
      have hRg_pow : (((m : ℝ) + 1) * R_g) ^ (m + 2) ≤
          (((m : ℝ) + 1) * cV) ^ (m + 2) * (1 + k) ^ (m + 2) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ (m + 2)
        have := mul_le_mul_of_nonneg_left hRg_le (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
        linarith
      have hrem_nn := convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m
      have h1 : convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H ≤
          (convHelmRemPolyCoeff L M_A M_q N m * (1 + k) ^ 2) *
            ((((m : ℝ) + 1) * cV) ^ (m + 2) * (1 + k) ^ (m + 2)) *
            (3 * Real.sqrt (L ^ 3) * (1 + k)) :=
        mul_le_mul (mul_le_mul hrem_bd hRg_pow (by positivity) (by
          have := convHelmRemPolyCoeff_nonneg (L := L) hMA hMq N m; positivity))
          hH_le (by dsimp only [H]; positivity) (by
          have := convHelmRemPolyCoeff_nonneg (L := L) hMA hMq N m; positivity)
      have h1k_pow : (1 + k) ^ (m + 2) ≤ (1 + k) ^ (3 * m + 4) :=
        pow_le_pow_right₀ h1k_ge1 (by omega)
      have h1k_ne : (1 + k) ^ 3 ≠ 0 := by positivity
      have hsimp : (convHelmRemPolyCoeff L M_A M_q N m * (1 + k) ^ 2) *
            ((((m : ℝ) + 1) * cV) ^ (m + 2) * (1 + k) ^ (m + 2)) *
            (3 * Real.sqrt (L ^ 3) * (1 + k)) * ((α / (1 + k) ^ 3) * δ ^ (1 / ((m : ℝ) + 2))) =
          (convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV) ^ (m + 2) *
            (3 * Real.sqrt (L ^ 3)) * α) * (1 + k) ^ (m + 2) * δ ^ (1 / ((m : ℝ) + 2)) := by
        have hcube : (1 + k) ^ 2 * (1 + k) = (1 + k) ^ 3 := by ring
        calc _ = (convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV) ^ (m + 2) *
              (3 * Real.sqrt (L ^ 3)) * α) * (1 + k) ^ (m + 2) * δ ^ (1 / ((m : ℝ) + 2)) *
              (((1 + k) ^ 2 * (1 + k)) / (1 + k) ^ 3) := by ring
          _ = _ := by rw [hcube, div_self h1k_ne, mul_one]
      have h2 := mul_le_mul_of_nonneg_right h1 hε_pos.le
      have h3 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ (2 : ℝ) ^ (m + 1) / (m.factorial : ℝ) by positivity)
      have h4 : (convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV) ^ (m + 2) *
            (3 * Real.sqrt (L ^ 3)) * α) * (1 + k) ^ (m + 2) * δ ^ (1 / ((m : ℝ) + 2)) ≤
          (convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV) ^ (m + 2) *
            (3 * Real.sqrt (L ^ 3)) * α) * (1 + k) ^ (3 * m + 4) * δ ^ (1 / ((m : ℝ) + 2)) := by
        have hcp := convHelmRemPolyCoeff_nonneg (L := L) hMA hMq N m
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1k_pow (by positivity))
          (Real.rpow_pos_of_pos hδ_pos _).le
      have h3' : ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
            (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H * ε) ≤
          ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
            ((convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV) ^ (m + 2) *
              (3 * Real.sqrt (L ^ 3)) * α) * (1 + k) ^ (m + 2) * δ ^ (1 / ((m : ℝ) + 2))) := by
        simpa only [ε, hsimp] using h3
      calc ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
            (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H) * ε
          = ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
              (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H * ε) := by
            ring
        _ ≤ ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
              ((convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV) ^ (m + 2) *
                (3 * Real.sqrt (L ^ 3)) * α) * (1 + k) ^ (m + 2) * δ ^ (1 / ((m : ℝ) + 2))) := h3'
        _ ≤ ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
              ((convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV) ^ (m + 2) *
                (3 * Real.sqrt (L ^ 3)) * α) * (1 + k) ^ (3 * m + 4) *
                δ ^ (1 / ((m : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    have hsum := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2)
      (show (0 : ℝ) ≤ (2 : ℝ) ^ (m + 2) by positivity)
    refine hsum.trans_eq ?_
    dsimp only [M_I, M0]; ring
  -- Reusable real plane-wave wrapper: any `av : Fin (m + 2) → R3` with `∑ av = ξ`, `‖av j‖ = k`:
  have hreal_probe : ∀ (av : Fin (m + 2) → R3),
      (∑ j : Fin (m + 2), av j = ξ) → (∀ j : Fin (m + 2), ‖av j‖ = k) →
      ∀ r : Fin (m + 2),
        ‖(∑ d : Fin 3, (Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
            boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ)) +
          ((m : ℝ) + 1 : ℂ) * boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ)‖ ≤ M_I := by
    intro av hsum_a hnorm_a r
    have hpb := convHelm_linearized_probe_bound_of_decomp (B := 1) (Λ := Λ) hL hk hMA hMq
      le_rfl hΛ_nn hε_pos hδ_pos.le hm hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN
      ξ av (fun _ => 0) hsum_a (by simp) (fun _ => by simp)
      (fun j => by rw [hnorm_a j]; simp) (fun _ _ _ => by simp)
      (fun j => by
        rw [hnorm_a j]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        dsimp only [Λ]; nlinarith) hsmall_eps r
    dsimp only at hpb
    have hrew : (∑ d : Fin 3, ((-(((0 : R3) d : ℝ) : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
          boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ))) =
        ∑ d : Fin 3, (Complex.I * ((ξ d - av r d : ℝ) : ℂ)) *
          boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ) :=
      Finset.sum_congr rfl fun d _ => by simp
    rw [hrew] at hpb
    exact hpb.trans hraw_le
  set v : Fin 3 → ℂ := fun d => boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ)
  set qhat : ℂ := boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ)
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hA_and_q : (∀ d : Fin 3, ‖v d‖ ≤ 6 * (L / Real.pi) * M_I) ∧
      ‖qhat‖ ≤ (37 + 3 * (m : ℝ)) * M_I := by
    by_cases hm2 : 2 ≤ m
    · exact convHelm_low_freq_ge2 hm2 hL hk_pos hk_ge hMI_nn hξ hreal_probe
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      exact convHelm_low_freq_one hL hk_pos hk_ge hMI_nn (by simpa using hξ) hreal_probe
  have hpref1 : 6 * (L / Real.pi) ≤ max (6 * (L / Real.pi)) (37 + 3 * (m : ℝ)) := le_max_left _ _
  have hpref2 : 37 + 3 * (m : ℝ) ≤ max (6 * (L / Real.pi)) (37 + 3 * (m : ℝ)) := le_max_right _ _
  constructor
  · intro d
    calc ‖v d‖ ≤ 6 * (L / Real.pi) * M_I := hA_and_q.1 d
      _ ≤ max (6 * (L / Real.pi)) (37 + 3 * (m : ℝ)) * M_I :=
          mul_le_mul_of_nonneg_right hpref1 hMI_nn
      _ = convHelmLowFreqConst L M_A M_q N m * (1 + k) ^ (3 * m + 4) *
            δ ^ (1 / ((m : ℝ) + 2)) := by unfold convHelmLowFreqConst; dsimp only [M_I, M0, α]; ring
  · calc ‖qhat‖ ≤ (37 + 3 * (m : ℝ)) * M_I := hA_and_q.2
      _ ≤ max (6 * (L / Real.pi)) (37 + 3 * (m : ℝ)) * M_I :=
          mul_le_mul_of_nonneg_right hpref2 hMI_nn
      _ = convHelmLowFreqConst L M_A M_q N m * (1 + k) ^ (3 * m + 4) *
            δ ^ (1 / ((m : ℝ) + 2)) := by unfold convHelmLowFreqConst; dsimp only [M_I, M0, α]; ring

private lemma convHelm_cgo_choice1_bounds {L k M_I : ℝ} {m : ℕ} (hm1 : 1 ≤ m)
    (hL : 0 < L) (hk_pos : 0 < k) (hMI_nn : 0 ≤ M_I)
    {ξ : R3} (hξ : (m : ℝ) * k < ‖ξ‖) {v : Fin 3 → ℂ} {qhat : ℂ}
    (hcgo_probe : ∀ (av bv : Fin (m + 2) → R3),
      (∑ j : Fin (m + 2), av j = ξ) → (∑ j : Fin (m + 2), bv j = 0) →
      (∀ j : Fin (m + 2), ⟪av j, bv j⟫_ℝ = 0) →
      (∀ j : Fin (m + 2), ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2) →
      (∀ j : Fin (m + 2), ∀ x ∈ closedBox3 L,
        Real.exp ⟪bv j, x⟫_ℝ ≤ Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1))) →
      (∀ j : Fin (m + 2), 2 * (‖av j‖ ^ 2 + ‖bv j‖ ^ 2) ≤ (6 * (1 + ‖ξ‖)) ^ 2) →
      ∀ r : Fin (m + 2),
        ‖(∑ d : Fin 3, ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) * v d)) +
          ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I) :
    ‖∑ d : Fin 3, ((cgoFrame ξ 1 d : ℝ) : ℂ) * v d‖ ≤ M_I ∧
    ‖∑ d : Fin 3, ((cgoFrame ξ 2 d : ℝ) : ℂ) * v d‖ ≤ M_I ∧
    ‖(∑ d : Fin 3, ((-(((0 : R3) d : ℝ) : ℂ) +
          Complex.I * ((ξ d - (k • cgoFrame ξ 0) d : ℝ) : ℂ)) * v d)) +
        ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hk_lt_ξ : k < ‖ξ‖ := lt_of_le_of_lt (by nlinarith) hξ
  set e := cgoFrame ξ
  set u0 : R3 := e 0
  set u1 : R3 := e 1
  set u2 : R3 := e 2
  have hu0_n : ‖u0‖ = 1 := e.orthonormal.1 0
  have hu1_n : ‖u1‖ = 1 := e.orthonormal.1 1
  have hu2_n : ‖u2‖ = 1 := e.orthonormal.1 2
  have hu01 : ⟪u0, u1⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  have hu02 : ⟪u0, u2⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  have hu12 : ⟪u1, u2⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  have hξ_eq : ξ = ‖ξ‖ • u0 := ch_eq_norm_smul_cgoFrame_zero ξ
  set s_c : ℝ := Real.sqrt (1 + k ^ 2)
  have hs_sq : s_c ^ 2 = 1 + k ^ 2 := Real.sq_sqrt (by positivity)
  have hs_ge1 : 1 ≤ s_c := by
    have hnn : 0 ≤ s_c := Real.sqrt_nonneg _; nlinarith [hs_sq, sq_nonneg k]
  set ρ : ℝ := (‖ξ‖ - (m : ℝ) * k) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_le : ρ ≤ ‖ξ‖ / 2 := by
    have : 0 ≤ (m : ℝ) * k := by positivity
    dsimp only [ρ]; linarith
  set η1 : ℝ := Real.sqrt (ρ ^ 2 + 1)
  have hη1_sq : η1 ^ 2 = ρ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hη1_ge1 : 1 ≤ η1 := by
    have hnn : 0 ≤ η1 := Real.sqrt_nonneg _; nlinarith [hη1_sq, sq_nonneg ρ]
  have hη1_le : η1 ≤ ρ + 1 := by
    have hnn : 0 ≤ η1 := Real.sqrt_nonneg _; nlinarith [hη1_sq, hρ_pos]
  let av1 : Fin (m + 2) → R3 := fun j =>
    if j.val = 0 then ρ • u0 + s_c • u1 else if j.val = 1 then ρ • u0 - s_c • u1 else k • u0
  have hav1_sum : ∑ j : Fin (m + 2), av1 j = ξ := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : av1 0 = ρ • u0 + s_c • u1 := by simp [av1]
    have h1 : av1 (Fin.succ 0) = ρ • u0 - s_c • u1 := by simp [av1]
    have hrest : ∑ j : Fin m, av1 (Fin.succ (Fin.succ j)) = (m : ℝ) • (k • u0) := by
      have hcongr : ∑ j : Fin m, av1 (Fin.succ (Fin.succ j)) = ∑ _j : Fin m, k • u0 :=
        Finset.sum_congr rfl fun j _ => by
          dsimp only [av1]
          simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_eq_right]
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    rw [h0, h1, hrest, hξ_eq]
    have hcomb : (ρ • u0 + s_c • u1) + ((ρ • u0 - s_c • u1) + (m : ℝ) • (k • u0)) =
        (2 * ρ + (m : ℝ) * k) • u0 := by rw [smul_smul]; module
    rw [hcomb]; congr 1; dsimp only [ρ]; ring
  have hchoice1 : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      let bv1 : Fin (m + 2) → R3 := fun j =>
        if j.val = 0 then (sgn * η1) • u2 else if j.val = 1 then (-(sgn * η1)) • u2 else 0
      ∀ r : Fin (m + 2),
        ‖(∑ d : Fin 3, ((-(bv1 r d : ℂ) + Complex.I * ((ξ d - av1 r d : ℝ) : ℂ)) * v d)) +
          ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I := by
    intro sgn hsgn bv1 r
    have hsum_b : ∑ j : Fin (m + 2), bv1 j = 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : bv1 0 = (sgn * η1) • u2 := by simp [bv1]
      have h1 : bv1 (Fin.succ 0) = (-(sgn * η1)) • u2 := by simp [bv1]
      have hrest : ∑ j : Fin m, bv1 (Fin.succ (Fin.succ j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          dsimp only [bv1]
          simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_eq_right]
      rw [h0, h1, hrest, add_zero, neg_smul, add_neg_cancel]
    have horth : ∀ j : Fin (m + 2), ⟪av1 j, bv1 j⟫_ℝ = 0 := fun j => by
      dsimp only [av1, bv1]
      split_ifs
      · rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          hu02, hu12]; simp
      · rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          hu02, hu12]; simp
      · simp
    have hnorm_a_sq : ∀ j : Fin (m + 2), ‖av1 j‖ ^ 2 =
        if j.val = 0 ∨ j.val = 1 then ρ ^ 2 + s_c ^ 2 else k ^ 2 := fun j => by
      dsimp only [av1]
      by_cases h0 : j.val = 0
      · simp only [h0, true_or, ↓reduceIte]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hu0_n, hu1_n, mul_one, mul_one, inner_smul_left, inner_smul_right, hu01]
        simp only [conj_trivial, mul_zero, sq_abs]; ring
      · by_cases h1 : j.val = 1
        · simp only [h1, Nat.one_ne_zero, or_true, ↓reduceIte]
          rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            hu0_n, hu1_n, mul_one, mul_one, inner_smul_left, inner_smul_right, hu01]
          simp only [conj_trivial, mul_zero, sq_abs]; ring
        · simp only [h0, h1, or_self, ↓reduceIte]
          rw [norm_smul, Real.norm_eq_abs, hu0_n, mul_one, sq_abs]
    have hnorm_b_sq : ∀ j : Fin (m + 2), ‖bv1 j‖ ^ 2 =
        if j.val = 0 ∨ j.val = 1 then η1 ^ 2 else 0 := fun j => by
      dsimp only [bv1]
      by_cases h0 : j.val = 0
      · simp only [h0, true_or, ↓reduceIte]
        rw [norm_smul, Real.norm_eq_abs, hu2_n, mul_one, sq_abs, mul_pow, hsgn, one_mul]
      · by_cases h1 : j.val = 1
        · simp only [h1, Nat.one_ne_zero, or_true, ↓reduceIte]
          rw [norm_smul, Real.norm_eq_abs, abs_neg, hu2_n, mul_one, sq_abs, mul_pow, hsgn, one_mul]
        · simp only [h0, h1, or_self, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
    have hhelm_norm : ∀ j : Fin (m + 2), ‖av1 j‖ ^ 2 - ‖bv1 j‖ ^ 2 = k ^ 2 := fun j => by
      rw [hnorm_a_sq j, hnorm_b_sq j]
      split_ifs
      · linarith [hs_sq, hη1_sq]
      · ring
    have hexp_b : ∀ j : Fin (m + 2), ∀ x ∈ closedBox3 L,
        Real.exp ⟪bv1 j, x⟫_ℝ ≤ Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1)) := fun j x hx => by
      apply Real.exp_le_exp.mpr
      have hbn : ‖bv1 j‖ ≤ η1 := by
        have hsq : ‖bv1 j‖ ^ 2 ≤ η1 ^ 2 := by
          rw [hnorm_b_sq j]; split_ifs
          · exact le_rfl
          · exact sq_nonneg _
        nlinarith [norm_nonneg (bv1 j), show 0 ≤ η1 by positivity]
      calc ⟪bv1 j, x⟫_ℝ ≤ |⟪bv1 j, x⟫_ℝ| := le_abs_self _
        _ ≤ ‖bv1 j‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ ≤ η1 * (Real.sqrt 3 * L / 2) :=
            mul_le_mul hbn (ch_norm_le_of_mem_closedBox3 hL hx) (norm_nonneg x) (by positivity)
        _ ≤ (2 * ‖ξ‖ + 1) * (Real.sqrt 3 * L) :=
            mul_le_mul (by linarith) (by linarith [show 0 ≤ Real.sqrt 3 * L by positivity])
              (by positivity) (by positivity)
        _ = Real.sqrt 3 * L * (2 * ‖ξ‖ + 1) := by ring
    have hgrad_all : ∀ j : Fin (m + 2), 2 * (‖av1 j‖ ^ 2 + ‖bv1 j‖ ^ 2) ≤ (6 * (1 + ‖ξ‖)) ^ 2 :=
      fun j => by
        rw [hnorm_a_sq j, hnorm_b_sq j]
        split_ifs
        · have hρ2 : ρ ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hρ_pos.le (by linarith) 2
          have hk2 : k ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hk_pos.le hk_lt_ξ.le 2
          nlinarith [hs_sq, hη1_sq, norm_nonneg ξ]
        · have hk2 : k ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hk_pos.le hk_lt_ξ.le 2
          nlinarith [norm_nonneg ξ]
    exact hcgo_probe av1 bv1 hav1_sum hsum_b horth hhelm_norm hexp_b hgrad_all r
  let bv1p : Fin (m + 2) → R3 := fun j =>
    if j.val = 0 then (1 * η1) • u2 else if j.val = 1 then (-(1 * η1)) • u2 else 0
  let bv1m : Fin (m + 2) → R3 := fun j =>
    if j.val = 0 then ((-1) * η1) • u2 else if j.val = 1 then (-((-1) * η1)) • u2 else 0
  have h1p0 : ‖(∑ d : Fin 3, ((-(bv1p 0 d : ℂ) + Complex.I * ((ξ d - av1 0 d : ℝ) : ℂ)) * v d)) +
      ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I := hchoice1 1 (by norm_num) 0
  have h1p1 : ‖(∑ d : Fin 3, ((-(bv1p (Fin.succ 0) d : ℂ) +
      Complex.I * ((ξ d - av1 (Fin.succ 0) d : ℝ) : ℂ)) * v d)) +
      ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I := hchoice1 1 (by norm_num) (Fin.succ 0)
  have h1m0 : ‖(∑ d : Fin 3, ((-(bv1m 0 d : ℂ) + Complex.I * ((ξ d - av1 0 d : ℝ) : ℂ)) * v d)) +
      ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I := hchoice1 (-1) (by norm_num) 0
  have h1m1 : ‖(∑ d : Fin 3, ((-(bv1m (Fin.succ 0) d : ℂ) +
      Complex.I * ((ξ d - av1 (Fin.succ 0) d : ℝ) : ℂ)) * v d)) +
      ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I := hchoice1 (-1) (by norm_num) (Fin.succ 0)
  set Dp : ℂ := ∑ d : Fin 3, (((2 * η1 : ℝ) : ℂ) * ((u2 d : ℝ) : ℂ) +
      Complex.I * (((2 * s_c : ℝ) : ℂ) * ((u1 d : ℝ) : ℂ))) * v d
  set Dm : ℂ := ∑ d : Fin 3, (((-(2 * η1) : ℝ) : ℂ) * ((u2 d : ℝ) : ℂ) +
      Complex.I * (((2 * s_c : ℝ) : ℂ) * ((u1 d : ℝ) : ℂ))) * v d
  have hDp_bd : ‖Dp‖ ≤ 2 * M_I := by
    have heq : Dp = ((∑ d : Fin 3, ((-(bv1p (Fin.succ 0) d : ℂ) +
            Complex.I * ((ξ d - av1 (Fin.succ 0) d : ℝ) : ℂ)) * v d)) + ((m : ℝ) + 1 : ℂ) * qhat) -
        ((∑ d : Fin 3, ((-(bv1p 0 d : ℂ) +
            Complex.I * ((ξ d - av1 0 d : ℝ) : ℂ)) * v d)) + ((m : ℝ) + 1 : ℂ) * qhat) := by
      have h1 : ∀ x y z : ℂ, (x + z) - (y + z) = x - y := fun x y z => by ring
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      have ha0 : av1 0 d = ρ * u0 d + s_c * u1 d := by simp [av1]
      have ha1 : av1 (Fin.succ 0) d = ρ * u0 d - s_c * u1 d := by simp [av1]
      have hb0 : bv1p 0 d = η1 * u2 d := by simp [bv1p]
      have hb1 : bv1p (Fin.succ 0) d = -(η1 * u2 d) := by simp [bv1p]
      rw [ha0, ha1, hb0, hb1]; push_cast; ring
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
  have hDm_bd : ‖Dm‖ ≤ 2 * M_I := by
    have heq : Dm = ((∑ d : Fin 3, ((-(bv1m (Fin.succ 0) d : ℂ) +
            Complex.I * ((ξ d - av1 (Fin.succ 0) d : ℝ) : ℂ)) * v d)) + ((m : ℝ) + 1 : ℂ) * qhat) -
        ((∑ d : Fin 3, ((-(bv1m 0 d : ℂ) +
            Complex.I * ((ξ d - av1 0 d : ℝ) : ℂ)) * v d)) + ((m : ℝ) + 1 : ℂ) * qhat) := by
      have h1 : ∀ x y z : ℂ, (x + z) - (y + z) = x - y := fun x y z => by ring
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      have ha0 : av1 0 d = ρ * u0 d + s_c * u1 d := by simp [av1]
      have ha1 : av1 (Fin.succ 0) d = ρ * u0 d - s_c * u1 d := by simp [av1]
      have hb0 : bv1m 0 d = -(η1 * u2 d) := by simp [bv1m]
      have hb1 : bv1m (Fin.succ 0) d = η1 * u2 d := by simp [bv1m]
      rw [ha0, ha1, hb0, hb1]; push_cast; ring
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
  have hu1_bd : ‖∑ d : Fin 3, ((u1 d : ℝ) : ℂ) * v d‖ ≤ M_I := by
    have hadd : Dp + Dm =
        Complex.I * ((4 * s_c : ℝ) : ℂ) * ∑ d : Fin 3, ((u1 d : ℝ) : ℂ) * v d := by
      dsimp only [Dp, Dm]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by push_cast; ring
    have h1 : ‖Complex.I * ((4 * s_c : ℝ) : ℂ) * ∑ d : Fin 3, ((u1 d : ℝ) : ℂ) * v d‖ ≤
        4 * M_I := by
      rw [← hadd]; exact (norm_add_le _ _).trans (by linarith)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at h1
    nlinarith [norm_nonneg (∑ d : Fin 3, ((u1 d : ℝ) : ℂ) * v d)]
  have hu2_bd : ‖∑ d : Fin 3, ((u2 d : ℝ) : ℂ) * v d‖ ≤ M_I := by
    have hsub : Dp - Dm = ((4 * η1 : ℝ) : ℂ) * ∑ d : Fin 3, ((u2 d : ℝ) : ℂ) * v d := by
      dsimp only [Dp, Dm]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by push_cast; ring
    have h1 : ‖((4 * η1 : ℝ) : ℂ) * ∑ d : Fin 3, ((u2 d : ℝ) : ℂ) * v d‖ ≤ 4 * M_I := by
      rw [← hsub]; exact (norm_sub_le _ _).trans (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
    nlinarith [norm_nonneg (∑ d : Fin 3, ((u2 d : ℝ) : ℂ) * v d)]
  let idx2 : Fin (m + 2) := ⟨2, by omega⟩
  have h1p2 := hchoice1 1 (by norm_num) idx2
  dsimp only at h1p2
  have hbv1_2 : (if idx2.val = 0 then (1 * η1) • u2
      else if idx2.val = 1 then (-(1 * η1)) • u2 else (0 : R3)) = 0 := by simp [idx2]
  have hav1_2 : av1 idx2 = k • u0 := by simp [av1, idx2]
  have h1p2' : ‖(∑ d : Fin 3, ((-(((0 : R3) d : ℝ) : ℂ) +
        Complex.I * ((ξ d - (k • u0) d : ℝ) : ℂ)) * v d)) + ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I := by
    simpa only [hbv1_2, hav1_2] using h1p2
  exact ⟨hu1_bd, hu2_bd, h1p2'⟩

private lemma convHelm_cgo_choice2_u0_bound {L k M_I : ℝ} {m : ℕ} (hm1 : 1 ≤ m)
    (hL : 0 < L) (hk_pos : 0 < k) (hk_ge : Real.pi / L ≤ k) (hMI_nn : 0 ≤ M_I)
    {ξ : R3} (hξ : (m : ℝ) * k < ‖ξ‖) {v : Fin 3 → ℂ} {qhat : ℂ}
    (hcgo_probe : ∀ (av bv : Fin (m + 2) → R3),
      (∑ j : Fin (m + 2), av j = ξ) → (∑ j : Fin (m + 2), bv j = 0) →
      (∀ j : Fin (m + 2), ⟪av j, bv j⟫_ℝ = 0) →
      (∀ j : Fin (m + 2), ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2) →
      (∀ j : Fin (m + 2), ∀ x ∈ closedBox3 L,
        Real.exp ⟪bv j, x⟫_ℝ ≤ Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1))) →
      (∀ j : Fin (m + 2), 2 * (‖av j‖ ^ 2 + ‖bv j‖ ^ 2) ≤ (6 * (1 + ‖ξ‖)) ^ 2) →
      ∀ r : Fin (m + 2),
        ‖(∑ d : Fin 3, ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) * v d)) +
          ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I) :
    ‖∑ d : Fin 3, ((cgoFrame ξ 0 d : ℝ) : ℂ) * v d‖ ≤ (L / Real.pi) * M_I := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hk_lt_ξ : k < ‖ξ‖ := lt_of_le_of_lt (by nlinarith) hξ
  set e := cgoFrame ξ
  set u0 : R3 := e 0
  set u1 : R3 := e 1
  set u2 : R3 := e 2
  have hu0_n : ‖u0‖ = 1 := e.orthonormal.1 0
  have hu1_n : ‖u1‖ = 1 := e.orthonormal.1 1
  have hu2_n : ‖u2‖ = 1 := e.orthonormal.1 2
  have hu01 : ⟪u0, u1⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  have hu02 : ⟪u0, u2⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  have hu12 : ⟪u1, u2⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  have hξ_eq : ξ = ‖ξ‖ • u0 := ch_eq_norm_smul_cgoFrame_zero ξ
  set s_c : ℝ := Real.sqrt (1 + k ^ 2)
  have hs_sq : s_c ^ 2 = 1 + k ^ 2 := Real.sq_sqrt (by positivity)
  set ρ : ℝ := (‖ξ‖ - (m : ℝ) * k) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_le : ρ ≤ ‖ξ‖ / 2 := by
    have : 0 ≤ (m : ℝ) * k := by positivity
    dsimp only [ρ]; linarith
  set ρ' : ℝ := ρ + k
  have hρ'_pos : 0 < ρ' := by dsimp only [ρ']; linarith
  have hρ'_le : ρ' ≤ (3 / 2 : ℝ) * ‖ξ‖ := by dsimp only [ρ']; linarith
  set η2 : ℝ := Real.sqrt (ρ' ^ 2 + 1)
  have hη2_sq : η2 ^ 2 = ρ' ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hη2_le : η2 ≤ ρ' + 1 := by
    have hnn : 0 ≤ η2 := Real.sqrt_nonneg _; nlinarith [hη2_sq, hρ'_pos]
  let av2 : Fin (m + 2) → R3 := fun j =>
    if j.val = 0 then ρ' • u0 + s_c • u1 else if j.val = 1 then ρ' • u0 - s_c • u1
    else if j.val = 2 then (-k) • u0 else k • u0
  let bv2 : Fin (m + 2) → R3 := fun j =>
    if j.val = 0 then η2 • u2 else if j.val = 1 then (-η2) • u2 else 0
  have hav2_sum : ∑ j : Fin (m + 2), av2 j = ξ := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : av2 0 = ρ' • u0 + s_c • u1 := by simp [av2]
    have h1 : av2 (Fin.succ 0) = ρ' • u0 - s_c • u1 := by simp [av2]
    let j0m : Fin m := ⟨0, by omega⟩
    have hrest : ∑ j : Fin m, av2 (Fin.succ (Fin.succ j)) =
        (-k) • u0 + ((m - 1 : ℕ) : ℝ) • (k • u0) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0m)]
      have hj0 : av2 (Fin.succ (Fin.succ j0m)) = (-k) • u0 := by simp [av2, j0m]
      have her : ∑ j ∈ Finset.univ.erase j0m, av2 (Fin.succ (Fin.succ j)) =
          ∑ _j ∈ Finset.univ.erase j0m, k • u0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ j0m := (Finset.mem_erase.mp hj).1
        have hval : j.val ≠ 0 := fun h => hne (Fin.ext h)
        dsimp only [av2]
        have h2 : ¬(j.val + 2 = 2) := by omega
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_eq_right, h2]
      rw [hj0, her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0m),
        Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    rw [h0, h1, hrest, hξ_eq]
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
    rw [hm1_cast]
    have hcomb : (ρ' • u0 + s_c • u1) +
        ((ρ' • u0 - s_c • u1) + ((-k) • u0 + ((m : ℝ) - 1) • (k • u0))) =
        (2 * ρ' - k + ((m : ℝ) - 1) * k) • u0 := by rw [smul_smul]; module
    rw [hcomb]; congr 1; dsimp only [ρ', ρ]; ring
  have hbv2_sum : ∑ j : Fin (m + 2), bv2 j = 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : bv2 0 = η2 • u2 := by simp [bv2]
    have h1 : bv2 (Fin.succ 0) = (-η2) • u2 := by simp [bv2]
    have hrest : ∑ j : Fin m, bv2 (Fin.succ (Fin.succ j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        dsimp only [bv2]
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_eq_right]
    rw [h0, h1, hrest, add_zero, neg_smul, add_neg_cancel]
  have horth2 : ∀ j : Fin (m + 2), ⟪av2 j, bv2 j⟫_ℝ = 0 := fun j => by
    dsimp only [av2, bv2]
    split_ifs
    · rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        hu02, hu12]; simp
    · rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        hu02, hu12]; simp
    · simp
    · simp
  have hnorm_a2_sq : ∀ j : Fin (m + 2), ‖av2 j‖ ^ 2 =
      if j.val = 0 ∨ j.val = 1 then ρ' ^ 2 + s_c ^ 2 else k ^ 2 := fun j => by
    dsimp only [av2]
    by_cases h0 : j.val = 0
    · simp only [h0, true_or, ↓reduceIte]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hu0_n, hu1_n, mul_one, mul_one, inner_smul_left, inner_smul_right, hu01]
      simp only [conj_trivial, mul_zero, sq_abs]; ring
    · by_cases h1 : j.val = 1
      · simp only [h1, Nat.one_ne_zero, or_true, ↓reduceIte]
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hu0_n, hu1_n, mul_one, mul_one, inner_smul_left, inner_smul_right, hu01]
        simp only [conj_trivial, mul_zero, sq_abs]; ring
      · by_cases h2 : j.val = 2
        · have h20 : (2 : ℕ) ≠ 0 := by decide
          have h21 : (2 : ℕ) ≠ 1 := by decide
          simp only [h2, h20, h21, or_self, ↓reduceIte]
          rw [norm_smul, Real.norm_eq_abs, abs_neg, hu0_n, mul_one, sq_abs]
        · simp only [h0, h1, h2, or_self, ↓reduceIte]
          rw [norm_smul, Real.norm_eq_abs, hu0_n, mul_one, sq_abs]
  have hnorm_b2_sq : ∀ j : Fin (m + 2), ‖bv2 j‖ ^ 2 =
      if j.val = 0 ∨ j.val = 1 then η2 ^ 2 else 0 := fun j => by
    dsimp only [bv2]
    by_cases h0 : j.val = 0
    · simp only [h0, true_or, ↓reduceIte]
      rw [norm_smul, Real.norm_eq_abs, hu2_n, mul_one, sq_abs]
    · by_cases h1 : j.val = 1
      · simp only [h1, Nat.one_ne_zero, or_true, ↓reduceIte]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, hu2_n, mul_one, sq_abs]
      · simp only [h0, h1, or_self, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
  have hhelm2 : ∀ j : Fin (m + 2), ‖av2 j‖ ^ 2 - ‖bv2 j‖ ^ 2 = k ^ 2 := fun j => by
    rw [hnorm_a2_sq j, hnorm_b2_sq j]
    split_ifs
    · linarith [hs_sq, hη2_sq]
    · ring
  have hexp2 : ∀ j : Fin (m + 2), ∀ x ∈ closedBox3 L,
      Real.exp ⟪bv2 j, x⟫_ℝ ≤ Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1)) := fun j x hx => by
    apply Real.exp_le_exp.mpr
    have hbn : ‖bv2 j‖ ≤ η2 := by
      have hsq : ‖bv2 j‖ ^ 2 ≤ η2 ^ 2 := by
        rw [hnorm_b2_sq j]; split_ifs
        · exact le_rfl
        · exact sq_nonneg _
      nlinarith [norm_nonneg (bv2 j), show 0 ≤ η2 by positivity]
    calc ⟪bv2 j, x⟫_ℝ ≤ |⟪bv2 j, x⟫_ℝ| := le_abs_self _
      _ ≤ ‖bv2 j‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ η2 * (Real.sqrt 3 * L / 2) :=
          mul_le_mul hbn (ch_norm_le_of_mem_closedBox3 hL hx) (norm_nonneg x) (by positivity)
      _ ≤ (2 * ‖ξ‖ + 1) * (Real.sqrt 3 * L) :=
          mul_le_mul (by linarith) (by linarith [show 0 ≤ Real.sqrt 3 * L by positivity])
            (by positivity) (by positivity)
      _ = Real.sqrt 3 * L * (2 * ‖ξ‖ + 1) := by ring
  have hgrad2 : ∀ j : Fin (m + 2), 2 * (‖av2 j‖ ^ 2 + ‖bv2 j‖ ^ 2) ≤ (6 * (1 + ‖ξ‖)) ^ 2 :=
    fun j => by
      rw [hnorm_a2_sq j, hnorm_b2_sq j]
      split_ifs
      · have hρ'2 : ρ' ^ 2 ≤ ((3 / 2 : ℝ) * ‖ξ‖) ^ 2 := pow_le_pow_left₀ hρ'_pos.le hρ'_le 2
        have hk2 : k ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hk_pos.le hk_lt_ξ.le 2
        nlinarith [hs_sq, hη2_sq, norm_nonneg ξ]
      · have hk2 : k ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hk_pos.le hk_lt_ξ.le 2
        nlinarith [norm_nonneg ξ]
  let idx2 : Fin (m + 2) := ⟨2, by omega⟩
  have h2_0 := hcgo_probe av2 bv2 hav2_sum hbv2_sum horth2 hhelm2 hexp2 hgrad2 0
  have h2_1 := hcgo_probe av2 bv2 hav2_sum hbv2_sum horth2 hhelm2 hexp2 hgrad2 (Fin.succ 0)
  have h2_2 := hcgo_probe av2 bv2 hav2_sum hbv2_sum horth2 hhelm2 hexp2 hgrad2 idx2
  have hcomb : Complex.I * ((2 * ρ' + 2 * k : ℝ) : ℂ) * ∑ d : Fin 3, ((u0 d : ℝ) : ℂ) * v d =
      (((∑ d : Fin 3, ((-(bv2 idx2 d : ℂ) + Complex.I * ((ξ d - av2 idx2 d : ℝ) : ℂ)) * v d)) +
        ((m : ℝ) + 1 : ℂ) * qhat) -
       ((∑ d : Fin 3, ((-(bv2 0 d : ℂ) + Complex.I * ((ξ d - av2 0 d : ℝ) : ℂ)) * v d)) +
        ((m : ℝ) + 1 : ℂ) * qhat)) +
      (((∑ d : Fin 3, ((-(bv2 idx2 d : ℂ) + Complex.I * ((ξ d - av2 idx2 d : ℝ) : ℂ)) * v d)) +
        ((m : ℝ) + 1 : ℂ) * qhat) -
       ((∑ d : Fin 3, ((-(bv2 (Fin.succ 0) d : ℂ) +
          Complex.I * ((ξ d - av2 (Fin.succ 0) d : ℝ) : ℂ)) * v d)) +
        ((m : ℝ) + 1 : ℂ) * qhat)) := by
    have h1 : ∀ x y z : ℂ, (x + z) - (y + z) = x - y := fun x y z => by ring
    rw [h1, h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have ha0 : av2 0 d = ρ' * u0 d + s_c * u1 d := by simp [av2]
    have ha1 : av2 (Fin.succ 0) d = ρ' * u0 d - s_c * u1 d := by simp [av2]
    have ha2 : av2 idx2 d = (-k) * u0 d := by simp [av2, idx2]
    have hb0 : bv2 0 d = η2 * u2 d := by simp [bv2]
    have hb1 : bv2 (Fin.succ 0) d = (-η2) * u2 d := by simp [bv2]
    have hb2 : bv2 idx2 d = 0 := by simp [bv2, idx2]
    rw [ha0, ha1, ha2, hb0, hb1, hb2]; push_cast; ring
  have hbd1 : (2 * ρ' + 2 * k) * ‖∑ d : Fin 3, ((u0 d : ℝ) : ℂ) * v d‖ ≤ 4 * M_I := by
    have h1 : ‖Complex.I * ((2 * ρ' + 2 * k : ℝ) : ℂ) *
        ∑ d : Fin 3, ((u0 d : ℝ) : ℂ) * v d‖ ≤ 4 * M_I := by
      rw [hcomb]
      have h20 := (norm_sub_le
        ((∑ d : Fin 3, ((-(bv2 idx2 d : ℂ) + Complex.I * ((ξ d - av2 idx2 d : ℝ) : ℂ)) * v d)) +
          ((m : ℝ) + 1 : ℂ) * qhat)
        ((∑ d : Fin 3, ((-(bv2 0 d : ℂ) + Complex.I * ((ξ d - av2 0 d : ℝ) : ℂ)) * v d)) +
          ((m : ℝ) + 1 : ℂ) * qhat)).trans (add_le_add h2_2 h2_0)
      have h21 := (norm_sub_le
        ((∑ d : Fin 3, ((-(bv2 idx2 d : ℂ) + Complex.I * ((ξ d - av2 idx2 d : ℝ) : ℂ)) * v d)) +
          ((m : ℝ) + 1 : ℂ) * qhat)
        ((∑ d : Fin 3, ((-(bv2 (Fin.succ 0) d : ℂ) +
          Complex.I * ((ξ d - av2 (Fin.succ 0) d : ℝ) : ℂ)) * v d)) +
          ((m : ℝ) + 1 : ℂ) * qhat)).trans (add_le_add h2_2 h2_1)
      exact (norm_add_le _ _).trans (by linarith)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at h1
    exact h1
  have h4k : 4 * k * ‖∑ d : Fin 3, ((u0 d : ℝ) : ℂ) * v d‖ ≤ 4 * M_I := by
    have hle : 4 * k ≤ 2 * ρ' + 2 * k := by dsimp only [ρ']; linarith
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans hbd1
  have hk_inv : 1 / k ≤ L / Real.pi := by
    have h1 := one_div_le_one_div_of_le (div_pos Real.pi_pos hL) hk_ge
    rwa [one_div_div] at h1
  have hdiv : ‖∑ d : Fin 3, ((u0 d : ℝ) : ℂ) * v d‖ ≤ M_I / k := by
    rw [le_div_iff₀ hk_pos]; linarith
  calc _ ≤ M_I / k := hdiv
    _ = (1 / k) * M_I := by ring
    _ ≤ (L / Real.pi) * M_I := mul_le_mul_of_nonneg_right hk_inv hMI_nn

/-- **Regime B (Evanescent Helmholtz CGO Simultaneous Fourier Recovery on `‖ξ‖ > m k`):**
Uses two conjugate evanescent CGOs + `m` real plane waves with `‖b_0‖ ≤ (3/2) ‖ξ‖ + 1` (ZERO `k`
in the exponent!) and test-swap separation across Choice 1± (`u_1, u_2`) and Choice 2 (`u_0`,
strictly non-degenerate with denominator `2 ρ + 4 k > 4 k`), recovering BOTH `(A_m - B_m)_d` AND
`(q_{m+1} - p_{m+1})` simultaneously! -/
theorem convHelm_fourier_cgo_high_freq
    {L M_A M_q k ε δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hk_ge : Real.pi / L ≤ k) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (hε : 0 < ε) (hδ : 0 ≤ δ)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {A B_f : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_f j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_f j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B_f j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {ξ : R3} (hξ : (m : ℝ) * k < ‖ξ‖)
    (hsmall_eps :
      ε * ((m : ℝ) + 1) * (max 1 (Real.sqrt (L ^ 3) * (6 * (1 + ‖ξ‖))) *
        Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1))) ≤ convHelmRadius L M_A M_q N k) :
    let B : ℝ := Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1))
    let Λ : ℝ := 6 * (1 + ‖ξ‖)
    let R_g : ℝ := max 1 (Real.sqrt (L ^ 3) * Λ) * B
    let H : ℝ := Real.sqrt (L ^ 3) * (1 + Λ) * B
    let M_I : ℝ := (2 : ℝ) ^ (m + 2) *
      (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H) +
        ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_g) ^ (m + 2) * H) * ε)
    (∀ d : Fin 3, ‖boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ)‖ ≤
      3 * max 1 (L / Real.pi) * M_I) ∧
    ‖boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ)‖ ≤
      19 * max 1 (L / Real.pi) * (1 + ‖ξ‖) * M_I := by
  intro B Λ R_g H M_I
  have hk_pos : 0 < k := hk.1
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hk_lt_ξ : k < ‖ξ‖ := lt_of_le_of_lt (by nlinarith) hξ
  have hB1 : 1 ≤ B := Real.one_le_exp (by positivity)
  have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hMI_nn : 0 ≤ M_I := by
    dsimp only [M_I, H, R_g, B, Λ]
    have := convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m
    positivity
  set v : Fin 3 → ℂ := fun d => boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ)
  set qhat : ℂ := boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ)
  have hcgo_probe : ∀ (av bv : Fin (m + 2) → R3),
      (∑ j : Fin (m + 2), av j = ξ) → (∑ j : Fin (m + 2), bv j = 0) →
      (∀ j : Fin (m + 2), ⟪av j, bv j⟫_ℝ = 0) →
      (∀ j : Fin (m + 2), ‖av j‖ ^ 2 - ‖bv j‖ ^ 2 = k ^ 2) →
      (∀ j : Fin (m + 2), ∀ x ∈ closedBox3 L,
        Real.exp ⟪bv j, x⟫_ℝ ≤ Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1))) →
      (∀ j : Fin (m + 2), 2 * (‖av j‖ ^ 2 + ‖bv j‖ ^ 2) ≤ (6 * (1 + ‖ξ‖)) ^ 2) →
      ∀ r : Fin (m + 2),
        ‖(∑ d : Fin 3, ((-(bv r d : ℂ) + Complex.I * ((ξ d - av r d : ℝ) : ℂ)) * v d)) +
          ((m : ℝ) + 1 : ℂ) * qhat‖ ≤ M_I :=
    fun av bv hsa hsb ho hh he hg r =>
      convHelm_linearized_probe_bound_of_decomp hL hk hMA hMq hB1 hΛ_nn hε hδ hm
        hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN
        ξ av bv hsa hsb ho hh he hg hsmall_eps r
  have ⟨hu1_bd, hu2_bd, h1p2'⟩ :=
    convHelm_cgo_choice1_bounds hm1 hL hk_pos hMI_nn hξ hcgo_probe
  have hu0_bd :=
    convHelm_cgo_choice2_u0_bound hm1 hL hk_pos hk_ge hMI_nn hξ hcgo_probe
  set e := cgoFrame ξ
  have hu0_n : ‖e 0‖ = 1 := e.orthonormal.1 0
  have he_bd : ∀ j : Fin 3,
      ‖∑ d : Fin 3, ((e j d : ℝ) : ℂ) * v d‖ ≤ max 1 (L / Real.pi) * M_I := by
    intro j; fin_cases j
    · exact hu0_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hMI_nn)
    · exact hu1_bd.trans (by
        have := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (L / Real.pi)) hMI_nn; linarith)
    · exact hu2_bd.trans (by
        have := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (L / Real.pi)) hMI_nn; linarith)
  have hA_bd : ∀ d : Fin 3, ‖v d‖ ≤ 3 * max 1 (L / Real.pi) * M_I := fun d => by
    have h := norm_comp_le_three_mul_of_orthonormalBasis e v
      (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hMI_nn) he_bd d
    linarith
  have hq_raw := norm_q_fourier_of_probe_and_A
    (mul_nonneg (by have : (1 : ℝ) ≤ max 1 (L / Real.pi) := le_max_left _ _; positivity) hMI_nn)
    h1p2' hA_bd
  rw [norm_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos, hu0_n, mul_one] at hq_raw
  have hq_bd : ‖qhat‖ ≤ 19 * max 1 (L / Real.pi) * (1 + ‖ξ‖) * M_I := by
    have hmax1 : (1 : ℝ) ≤ max 1 (L / Real.pi) := le_max_left _ _
    have h1 : M_I ≤ max 1 (L / Real.pi) * (1 + ‖ξ‖) * M_I := by
      have hge1 : 1 ≤ max 1 (L / Real.pi) * (1 + ‖ξ‖) :=
        one_le_mul_of_one_le_of_one_le hmax1 (by linarith [norm_nonneg ξ])
      exact le_mul_of_one_le_left hMI_nn hge1
    have h2 : 3 * (‖ξ‖ + k) * (3 * max 1 (L / Real.pi) * M_I) ≤
        18 * max 1 (L / Real.pi) * (1 + ‖ξ‖) * M_I := by
      have h3 : ‖ξ‖ + k ≤ 2 * (1 + ‖ξ‖) := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3
        (show 0 ≤ 9 * max 1 (L / Real.pi) * M_I by positivity)
      linarith
    linarith
  exact ⟨hA_bd, hq_bd⟩

end SimultaneousFourierRecovery3D

/-! ### Section 5: Headline Theorems — Uniform-in-`k` Increasing `H⁻¹` Stability, Simultaneous
Gauge-Free Uniqueness, and Concrete 3D Exact-Gradient Witness -/

section HeadlineTheoremsConvHelm3D

private lemma convHelm_cgo_annulus_algebra {L M_A M_q k δ t D : ℝ} {N m : ℕ}
    (hL : 0 < L) (hk_pos : 0 < k) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (hδ_pos : 0 < δ) (ht_ge1 : 1 ≤ t) (hδ_eq : δ = Real.exp (-t))
    (hD_eq : D = 32 * ((m : ℝ) + 1) * ((m : ℝ) + 3) * Real.sqrt 3 * L)
    (h1k_le : 1 + k ≤ (1 + 1 / D) * t) {ξ : R3} (hξ : ‖ξ‖ ≤ t / D) :
    let cV6 : ℝ := max 1 (6 * Real.sqrt (L ^ 3))
    let E0 : ℝ := Real.exp (Real.sqrt 3 * L)
    let P : ℕ := 3 * m + 6
    let ε : ℝ := Real.exp (-t / (2 * ((m : ℝ) + 1)))
    let B_ξ : ℝ := Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1))
    let R_gξ : ℝ := max 1 (Real.sqrt (L ^ 3) * (6 * (1 + ‖ξ‖))) * B_ξ
    let H_ξ : ℝ := Real.sqrt (L ^ 3) * (1 + 6 * (1 + ‖ξ‖)) * B_ξ
    let K_cgo : ℝ :=
      19 * max 1 (L / Real.pi) * (2 : ℝ) ^ (m + 2) * ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        (7 * Real.sqrt (L ^ 3) * E0 +
          convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV6) ^ (m + 2) *
            (7 * Real.sqrt (L ^ 3)) * E0 ^ (m + 3))
    19 * max 1 (L / Real.pi) * (1 + ‖ξ‖) *
      ((2 : ℝ) ^ (m + 2) *
        (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H_ξ) +
          ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
            (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_gξ) ^ (m + 2) * H_ξ) * ε)) ≤
      K_cgo * ((1 + 1 / D) ^ P * t ^ P) * Real.exp (-t / (4 * ((m : ℝ) + 1))) := by
  intro cV6 E0 P ε B_ξ R_gξ H_ξ K_cgo
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have ht_pos : 0 < t := by linarith
  have h1D_ge1 : (1 : ℝ) ≤ 1 + 1 / D := by linarith [div_pos zero_lt_one hD_pos]
  have hcV6_ge1 : 1 ≤ cV6 := le_max_left _ _
  have hE0_ge1 : 1 ≤ E0 := Real.one_le_exp (by positivity)
  have hε_pos : 0 < ε := Real.exp_pos _
  have h1R_le : 1 + t / D ≤ (1 + 1 / D) * t := by
    rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
  have h1ξ_le : 1 + ‖ξ‖ ≤ (1 + 1 / D) * t := (by linarith : 1 + ‖ξ‖ ≤ 1 + t / D).trans h1R_le
  have h1ξ_ge1 : 1 ≤ (1 + 1 / D) * t := one_le_mul_of_one_le_of_one_le h1D_ge1 ht_ge1
  have hB_ξ_le : B_ξ ≤ E0 * Real.exp (t / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 3))) := by
    dsimp only [B_ξ, E0]
    have hrew : Real.sqrt 3 * L * (2 * ‖ξ‖ + 1) =
        Real.sqrt 3 * L + 2 * Real.sqrt 3 * L * ‖ξ‖ := by ring
    rw [hrew, Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    calc 2 * Real.sqrt 3 * L * ‖ξ‖
        ≤ 2 * Real.sqrt 3 * L * (t / D) := mul_le_mul_of_nonneg_left hξ (by positivity)
      _ = t / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 3)) := by
          rw [hD_eq]
          have hrt3 : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
          field_simp [hm1_pos.ne', hm3, hrt3, hL.ne']; ring
  have hB_pow : B_ξ ^ (m + 3) ≤ E0 ^ (m + 3) * Real.exp (t / (16 * ((m : ℝ) + 1))) := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hB_ξ_le (m + 3)
    have h2 : (E0 * Real.exp (t / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 3)))) ^ (m + 3) =
        E0 ^ (m + 3) * Real.exp (t / (16 * ((m : ℝ) + 1))) := by
      rw [mul_pow]
      congr 1
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast; field_simp [hm1_pos.ne', (by positivity : (0 : ℝ) < (m : ℝ) + 3).ne']
    exact h1.trans_eq h2
  have hH_le : H_ξ ≤ 7 * Real.sqrt (L ^ 3) * ((1 + 1 / D) * t) * B_ξ := by
    dsimp only [H_ξ]
    have h1 : 1 + 6 * (1 + ‖ξ‖) ≤ 7 * (1 + ‖ξ‖) := by linarith [norm_nonneg ξ]
    have h2 : 7 * (1 + ‖ξ‖) ≤ 7 * ((1 + 1 / D) * t) := by linarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.sqrt_nonneg (L ^ 3))
    have h4 := mul_le_mul_of_nonneg_right h3
      (Real.exp_pos (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1))).le
    linarith
  have hRg_le : R_gξ ≤ cV6 * ((1 + 1 / D) * t) * B_ξ := by
    dsimp only [R_gξ]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine max_le ?_ ?_
    · calc (1 : ℝ) ≤ cV6 * 1 := by linarith
        _ ≤ cV6 * ((1 + 1 / D) * t) := mul_le_mul_of_nonneg_left h1ξ_ge1 (by linarith)
    · calc Real.sqrt (L ^ 3) * (6 * (1 + ‖ξ‖))
          = (6 * Real.sqrt (L ^ 3)) * (1 + ‖ξ‖) := by ring
        _ ≤ cV6 * ((1 + 1 / D) * t) :=
            mul_le_mul (le_max_right _ _) h1ξ_le (by positivity) (by linarith)
  have hεm1_eq : ε ^ (m + 1) = Real.exp (-t / 2) := by
    dsimp only [ε]; rw [← Real.exp_nat_mul]; congr 1
    push_cast; field_simp [hm1_pos.ne']
  have hpow_le_P : ∀ r : ℕ, r ≤ P → ((1 + 1 / D) * t) ^ r ≤ (1 + 1 / D) ^ P * t ^ P :=
    fun r hr => by rw [← mul_pow]; exact pow_le_pow_right₀ h1ξ_ge1 hr
  have ht1 : (1 + ‖ξ‖) * (δ / ε ^ (m + 1) * H_ξ) ≤
      7 * Real.sqrt (L ^ 3) * E0 * ((1 + 1 / D) ^ P * t ^ P) *
        Real.exp (-t / (4 * ((m : ℝ) + 1))) := by
    have hexp_t1 : δ / ε ^ (m + 1) * B_ξ ≤ E0 * Real.exp (-t / (4 * ((m : ℝ) + 1))) := by
      rw [hδ_eq, hεm1_eq]
      have hdiv : Real.exp (-t) / Real.exp (-t / 2) = Real.exp (-t / 2) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [hdiv]
      calc Real.exp (-t / 2) * B_ξ
          ≤ Real.exp (-t / 2) * (E0 * Real.exp (t / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 3)))) :=
            mul_le_mul_of_nonneg_left hB_ξ_le (Real.exp_pos _).le
        _ = E0 * Real.exp (-t / 2 + t / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 3))) := by
            rw [Real.exp_add]; ring
        _ ≤ E0 * Real.exp (-t / (4 * ((m : ℝ) + 1))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
            have ha : t / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 3)) ≤ t / (4 * ((m : ℝ) + 1)) := by
              apply div_le_div_of_nonneg_left ht_pos.le (by positivity)
              have : (1 : ℝ) ≤ (m : ℝ) + 3 := by linarith
              nlinarith
            have hb : t / (4 * ((m : ℝ) + 1)) ≤ t / 4 :=
              div_le_div_of_nonneg_left ht_pos.le (by positivity) (by linarith)
            have hneg : -t / (4 * ((m : ℝ) + 1)) = -(t / (4 * ((m : ℝ) + 1))) := by ring
            linarith
    have h2P : ((1 + 1 / D) * t) ^ 2 ≤ (1 + 1 / D) ^ P * t ^ P :=
      hpow_le_P 2 (by dsimp only [P]; omega)
    calc (1 + ‖ξ‖) * (δ / ε ^ (m + 1) * H_ξ)
        ≤ ((1 + 1 / D) * t) * (δ / ε ^ (m + 1) *
            (7 * Real.sqrt (L ^ 3) * ((1 + 1 / D) * t) * B_ξ)) :=
          mul_le_mul h1ξ_le (mul_le_mul_of_nonneg_left hH_le (by positivity))
            (by dsimp only [H_ξ]; positivity) (by positivity)
      _ = 7 * Real.sqrt (L ^ 3) * ((1 + 1 / D) * t) ^ 2 * (δ / ε ^ (m + 1) * B_ξ) := by ring
      _ ≤ 7 * Real.sqrt (L ^ 3) * ((1 + 1 / D) ^ P * t ^ P) *
            (E0 * Real.exp (-t / (4 * ((m : ℝ) + 1)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2P (by positivity)) hexp_t1
            (by positivity) (by positivity)
      _ = _ := by ring
  have ht2 : (1 + ‖ξ‖) * (convHelmRemConst L M_A M_q N m k *
        (((m : ℝ) + 1) * R_gξ) ^ (m + 2) * H_ξ * ε) ≤
      convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV6) ^ (m + 2) *
        (7 * Real.sqrt (L ^ 3)) * E0 ^ (m + 3) * ((1 + 1 / D) ^ P * t ^ P) *
        Real.exp (-t / (4 * ((m : ℝ) + 1))) := by
    have hrem_bd : convHelmRemConst L M_A M_q N m k ≤
        convHelmRemPolyCoeff L M_A M_q N m * ((1 + 1 / D) * t) ^ 2 :=
      (convHelmRemConst_le_poly hL hk_pos.le hMA hMq N m).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) h1k_le 2)
          (convHelmRemPolyCoeff_nonneg hMA hMq N m))
    have hRg_pow : (((m : ℝ) + 1) * R_gξ) ^ (m + 2) ≤
        (((m : ℝ) + 1) * cV6) ^ (m + 2) * ((1 + 1 / D) * t) ^ (m + 2) * B_ξ ^ (m + 2) := by
      have h1 : ((m : ℝ) + 1) * R_gξ ≤ (((m : ℝ) + 1) * cV6) * ((1 + 1 / D) * t) * B_ξ := by
        have := mul_le_mul_of_nonneg_left hRg_le hm1_pos.le; linarith
      calc (((m : ℝ) + 1) * R_gξ) ^ (m + 2)
          ≤ ((((m : ℝ) + 1) * cV6) * ((1 + 1 / D) * t) * B_ξ) ^ (m + 2) :=
            pow_le_pow_left₀ (by dsimp only [R_gξ]; positivity) h1 (m + 2)
        _ = _ := by rw [mul_pow, mul_pow]
    have hexp_t2 : B_ξ ^ (m + 3) * ε ≤
        E0 ^ (m + 3) * Real.exp (-t / (4 * ((m : ℝ) + 1))) := by
      calc B_ξ ^ (m + 3) * ε
          ≤ (E0 ^ (m + 3) * Real.exp (t / (16 * ((m : ℝ) + 1)))) * ε :=
            mul_le_mul_of_nonneg_right hB_pow hε_pos.le
        _ = E0 ^ (m + 3) * Real.exp (t / (16 * ((m : ℝ) + 1)) + (-t / (2 * ((m : ℝ) + 1)))) := by
            dsimp only [ε]; rw [Real.exp_add]; ring
        _ ≤ E0 ^ (m + 3) * Real.exp (-t / (4 * ((m : ℝ) + 1))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have h1 : t / (16 * ((m : ℝ) + 1)) + (-t / (2 * ((m : ℝ) + 1))) =
                -(7 * t) / (16 * ((m : ℝ) + 1)) := by field_simp [hm1_pos.ne']; ring
            have h2 : -t / (4 * ((m : ℝ) + 1)) = -(4 * t) / (16 * ((m : ℝ) + 1)) := by
              field_simp [hm1_pos.ne']; ring
            rw [h1, h2]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hm6_P : ((1 + 1 / D) * t) ^ (m + 6) ≤ (1 + 1 / D) ^ P * t ^ P :=
      hpow_le_P (m + 6) (by dsimp only [P]; omega)
    have hpow_comb : ((1 + 1 / D) * t) * ((1 + 1 / D) * t) ^ 2 *
        ((1 + 1 / D) * t) ^ (m + 2) * ((1 + 1 / D) * t) = ((1 + 1 / D) * t) ^ (m + 6) := by
      have : 1 + 2 + (m + 2) + 1 = m + 6 := by omega
      rw [← this]; ring
    have hB_comb : B_ξ ^ (m + 2) * B_ξ = B_ξ ^ (m + 3) := (pow_succ B_ξ (m + 2)).symm
    have hrem_nn := convHelmRemPolyCoeff_nonneg (L := L) hMA hMq N m
    calc (1 + ‖ξ‖) * (convHelmRemConst L M_A M_q N m k *
            (((m : ℝ) + 1) * R_gξ) ^ (m + 2) * H_ξ * ε)
        ≤ ((1 + 1 / D) * t) * ((convHelmRemPolyCoeff L M_A M_q N m *
            ((1 + 1 / D) * t) ^ 2) *
            ((((m : ℝ) + 1) * cV6) ^ (m + 2) * ((1 + 1 / D) * t) ^ (m + 2) *
              B_ξ ^ (m + 2)) *
            (7 * Real.sqrt (L ^ 3) * ((1 + 1 / D) * t) * B_ξ) * ε) := by
          refine mul_le_mul h1ξ_le ?_ (by
            have := convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m
            dsimp only [R_gξ, H_ξ]; positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ hε_pos.le
          exact mul_le_mul (mul_le_mul hrem_bd hRg_pow
            (by dsimp only [R_gξ]; positivity) (by positivity)) hH_le
            (by dsimp only [H_ξ]; positivity) (by positivity)
      _ = convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV6) ^ (m + 2) *
            (7 * Real.sqrt (L ^ 3)) *
            (((1 + 1 / D) * t) * ((1 + 1 / D) * t) ^ 2 * ((1 + 1 / D) * t) ^ (m + 2) *
              ((1 + 1 / D) * t)) * ((B_ξ ^ (m + 2) * B_ξ) * ε) := by ring
      _ = convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV6) ^ (m + 2) *
            (7 * Real.sqrt (L ^ 3)) * ((1 + 1 / D) * t) ^ (m + 6) *
            (B_ξ ^ (m + 3) * ε) := by rw [hpow_comb, hB_comb]
      _ ≤ convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV6) ^ (m + 2) *
            (7 * Real.sqrt (L ^ 3)) * ((1 + 1 / D) ^ P * t ^ P) *
            (E0 ^ (m + 3) * Real.exp (-t / (4 * ((m : ℝ) + 1)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm6_P (by positivity)) hexp_t2
            (by positivity) (by positivity)
      _ = _ := by ring
  have hrew : (1 + ‖ξ‖) *
      (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H_ξ) +
        ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
          (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_gξ) ^ (m + 2) * H_ξ) * ε) =
      ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        ((1 + ‖ξ‖) * (δ / ε ^ (m + 1) * H_ξ) +
          (1 + ‖ξ‖) * (convHelmRemConst L M_A M_q N m k *
            (((m : ℝ) + 1) * R_gξ) ^ (m + 2) * H_ξ * ε)) := by ring
  have hsum_12 : (1 + ‖ξ‖) * (δ / ε ^ (m + 1) * H_ξ) +
      (1 + ‖ξ‖) * (convHelmRemConst L M_A M_q N m k *
        (((m : ℝ) + 1) * R_gξ) ^ (m + 2) * H_ξ * ε) ≤
      (7 * Real.sqrt (L ^ 3) * E0 +
        convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV6) ^ (m + 2) *
          (7 * Real.sqrt (L ^ 3)) * E0 ^ (m + 3)) *
        ((1 + 1 / D) ^ P * t ^ P) * Real.exp (-t / (4 * ((m : ℝ) + 1))) := by
    linarith [ht1, ht2]
  have hmax1 : (1 : ℝ) ≤ max 1 (L / Real.pi) := le_max_left _ _
  calc 19 * max 1 (L / Real.pi) * (1 + ‖ξ‖) *
        ((2 : ℝ) ^ (m + 2) *
          (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H_ξ) +
            ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
              (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_gξ) ^ (m + 2) *
                H_ξ) * ε))
      = 19 * max 1 (L / Real.pi) * (2 : ℝ) ^ (m + 2) *
          ((1 + ‖ξ‖) *
            (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (δ * H_ξ) +
              ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
                (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_gξ) ^ (m + 2) *
                  H_ξ) * ε)) := by ring
    _ ≤ K_cgo * ((1 + 1 / D) ^ P * t ^ P) * Real.exp (-t / (4 * ((m : ℝ) + 1))) := by
        rw [hrew]
        have hmul := mul_le_mul_of_nonneg_left hsum_12
          (show 0 ≤ 19 * max 1 (L / Real.pi) * (2 : ℝ) ^ (m + 2) *
            ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) by positivity)
        dsimp only [K_cgo]; linarith

private lemma convHelm_subcase2b_small_at
    {L M_A M_q k t D : ℝ} {N m : ℕ}
    (hL : 0 < L) (hk : 0 < k) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (ht_ge1 : 1 ≤ t) (hD_eq : D = 32 * ((m : ℝ) + 1) * ((m : ℝ) + 3) * Real.sqrt 3 * L)
    (hk_lt_R : k < t / D)
    (ht_ge_A : 24 * (4 * ((m : ℝ) + 1)) ^ 4 *
        (((m : ℝ) + 1) * max 1 (6 * Real.sqrt (L ^ 3)) * Real.exp (Real.sqrt 3 * L) *
          (1 + 1 / D) ^ 3 / convHelmRadiusPolyCoeff L M_A M_q N) ≤ t)
    {ξ : R3} (hξ : ‖ξ‖ ≤ t / D) :
    Real.exp (-t / (2 * ((m : ℝ) + 1))) * ((m : ℝ) + 1) *
        (max 1 (Real.sqrt (L ^ 3) * (6 * (1 + ‖ξ‖))) *
          Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1))) ≤
      convHelmRadius L M_A M_q N k := by
  set cV6 : ℝ := max 1 (6 * Real.sqrt (L ^ 3))
  set E0 : ℝ := Real.exp (Real.sqrt 3 * L)
  set A₀ : ℝ :=
    ((m : ℝ) + 1) * cV6 * E0 * (1 + 1 / D) ^ 3 / convHelmRadiusPolyCoeff L M_A M_q N
  set ε : ℝ := Real.exp (-t / (2 * ((m : ℝ) + 1)))
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hcV6_ge1 : 1 ≤ cV6 := le_max_left _ _
  have hE0_ge1 : 1 ≤ E0 := Real.one_le_exp (by positivity)
  have hcR_pos : 0 < convHelmRadiusPolyCoeff L M_A M_q N := convHelmRadiusPolyCoeff_pos hMA hMq N
  have ht_pos : 0 < t := by linarith
  have h1D_ge1 : (1 : ℝ) ≤ 1 + 1 / D := by linarith [div_pos zero_lt_one hD_pos]
  have h1k_le : 1 + k ≤ (1 + 1 / D) * t := by
    rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
  have h1R_le : 1 + t / D ≤ (1 + 1 / D) * t := by
    rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
  have hexp_at : Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1)) ≤
      E0 * Real.exp (t / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 3))) := by
    have hrew : Real.sqrt 3 * L * (2 * ‖ξ‖ + 1) =
        Real.sqrt 3 * L + 2 * Real.sqrt 3 * L * ‖ξ‖ := by ring
    rw [hrew, Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    calc 2 * Real.sqrt 3 * L * ‖ξ‖
        ≤ 2 * Real.sqrt 3 * L * (t / D) := mul_le_mul_of_nonneg_left hξ (by positivity)
      _ = t / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 3)) := by
          rw [hD_eq]
          have hrt3 : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
          field_simp [hm1_pos.ne', hm3, hrt3, hL.ne']; ring
  have hRg_le : max 1 (Real.sqrt (L ^ 3) * (6 * (1 + ‖ξ‖))) ≤ cV6 * (1 + 1 / D) * t := by
    have h1ξ : 1 + ‖ξ‖ ≤ (1 + 1 / D) * t := (by linarith : 1 + ‖ξ‖ ≤ 1 + t / D).trans h1R_le
    have h1ξ_ge1 : 1 ≤ (1 + 1 / D) * t := one_le_mul_of_one_le_of_one_le h1D_ge1 ht_ge1
    refine max_le ?_ ?_
    · calc (1 : ℝ) ≤ cV6 * 1 := by linarith
        _ ≤ cV6 * ((1 + 1 / D) * t) := mul_le_mul_of_nonneg_left h1ξ_ge1 (by linarith)
        _ = cV6 * (1 + 1 / D) * t := by ring
    · calc Real.sqrt (L ^ 3) * (6 * (1 + ‖ξ‖))
          = (6 * Real.sqrt (L ^ 3)) * (1 + ‖ξ‖) := by ring
        _ ≤ cV6 * ((1 + 1 / D) * t) :=
            mul_le_mul (le_max_right _ _) h1ξ (by positivity) (by linarith)
        _ = cV6 * (1 + 1 / D) * t := by ring
  have hexp_prod : ε * Real.exp (t / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 3))) ≤
      Real.exp (-t / (4 * ((m : ℝ) + 1))) := by
    dsimp only [ε]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have h1 : t / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 3)) ≤ t / (4 * ((m : ℝ) + 1)) := by
      apply div_le_div_of_nonneg_left ht_pos.le (by positivity)
      have : (1 : ℝ) ≤ (m : ℝ) + 3 := by linarith
      nlinarith
    have h2 : -t / (2 * ((m : ℝ) + 1)) + t / (4 * ((m : ℝ) + 1)) =
        -t / (4 * ((m : ℝ) + 1)) := by field_simp [hm1_pos.ne']; ring
    linarith
  have hprod1 : ε * ((m : ℝ) + 1) * (max 1 (Real.sqrt (L ^ 3) * (6 * (1 + ‖ξ‖))) *
        Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1))) ≤
      ((m : ℝ) + 1) * cV6 * E0 * (1 + 1 / D) * t * Real.exp (-t / (4 * ((m : ℝ) + 1))) := by
    calc _ ≤ ε * ((m : ℝ) + 1) * ((cV6 * (1 + 1 / D) * t) *
            (E0 * Real.exp (t / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 3))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hRg_le hexp_at (Real.exp_pos _).le (by positivity))
            (by positivity)
      _ = ((m : ℝ) + 1) * cV6 * E0 * (1 + 1 / D) * t *
            (ε * Real.exp (t / (16 * ((m : ℝ) + 1) * ((m : ℝ) + 3)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp_prod (by positivity)
  have hexp4 : A₀ * t ^ 3 ≤ Real.exp (t / (4 * ((m : ℝ) + 1))) := by
    have hy_nn : 0 ≤ t / (4 * ((m : ℝ) + 1)) := by positivity
    have h4 := Real.pow_div_factorial_le_exp (t / (4 * ((m : ℝ) + 1))) hy_nn 4
    have hfac4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hfac4] at h4
    have hnum : A₀ * t ^ 3 ≤ (t / (4 * ((m : ℝ) + 1))) ^ 4 / 24 := by
      rw [div_pow, div_div, le_div_iff₀ (by positivity)]
      have hm4 := mul_le_mul_of_nonneg_right ht_ge_A (pow_nonneg ht_pos.le 3)
      have hpow4 : t * t ^ 3 = t ^ 4 := by ring
      linarith
    exact hnum.trans h4
  have hstep2 : ((m : ℝ) + 1) * cV6 * E0 * (1 + 1 / D) * t *
        Real.exp (-t / (4 * ((m : ℝ) + 1))) ≤
      convHelmRadiusPolyCoeff L M_A M_q N / ((1 + 1 / D) * t) ^ 2 := by
    have hneg : Real.exp (-t / (4 * ((m : ℝ) + 1))) =
        (Real.exp (t / (4 * ((m : ℝ) + 1))))⁻¹ := by
      rw [show (-t / (4 * ((m : ℝ) + 1)) : ℝ) = -(t / (4 * ((m : ℝ) + 1))) by ring, Real.exp_neg]
    rw [hneg, mul_inv_le_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hexp4
      (div_nonneg hcR_pos.le (sq_nonneg ((1 + 1 / D) * t)))
    refine le_trans ?_ hmul
    dsimp only [A₀]
    have h1D_ne : (1 + 1 / D : ℝ) ≠ 0 := by positivity
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hEq : ((m : ℝ) + 1) * cV6 * E0 * (1 + 1 / D) * t =
        convHelmRadiusPolyCoeff L M_A M_q N / ((1 + 1 / D) * t) ^ 2 *
          ((((m : ℝ) + 1) * cV6 * E0 * (1 + 1 / D) ^ 3 /
            convHelmRadiusPolyCoeff L M_A M_q N) * t ^ 3) := by
      field_simp [hcR_pos.ne', h1D_ne, ht_ne]
    rw [hEq]
  have hrad_ge : convHelmRadiusPolyCoeff L M_A M_q N / ((1 + 1 / D) * t) ^ 2 ≤
      convHelmRadius L M_A M_q N k := by
    have h1k_pos : (0 : ℝ) < 1 + k := by linarith
    have h1 : convHelmRadiusPolyCoeff L M_A M_q N / ((1 + 1 / D) * t) ^ 2 ≤
        convHelmRadiusPolyCoeff L M_A M_q N / (1 + k) ^ 2 :=
      div_le_div_of_nonneg_left hcR_pos.le (pow_pos h1k_pos 2)
        (pow_le_pow_left₀ h1k_pos.le h1k_le 2)
    exact h1.trans (convHelmRadiusPolyCoeff_div_le hL hk.le hMA hMq N)
  exact hprod1.trans (hstep2.trans hrad_ge)

private lemma convHelm_subcase2b_tail_le
    {L k t D M_max K_tot C_log : ℝ} {m P : ℕ}
    (hL : 0 < L) (hk : 0 < k) (ht_ge1 : 1 ≤ t) (hD_pos : 0 < D)
    (hMmax_nn : 0 ≤ M_max) (hKtot_nn : 0 ≤ K_tot)
    (hhigh_k : (m : ℝ) * k < t / D)
    (hC_ge : (2 / D) * (K_tot * (((P + 3).factorial : ℝ) * (4 * ((m : ℝ) + 1)) ^ (P + 3)) /
        (D * Real.pi) ^ (3 / 2 : ℝ)) + 4 * M_max * Real.sqrt (L ^ 3) ≤ C_log) :
    K_tot * t ^ P * Real.exp (-t / (4 * ((m : ℝ) + 1))) * ((t / D) / Real.pi) ^ (3 / 2 : ℝ) +
      2 * M_max * Real.sqrt (L ^ 3) / (t / D) ≤ C_log / ((m : ℝ) * k + t / D) := by
  have ht_pos : 0 < t := by linarith
  have hR_pos : 0 < t / D := div_pos ht_pos hD_pos
  have hden_pos : 0 < (m : ℝ) * k + t / D := by positivity
  have hden_le : (m : ℝ) * k + t / D ≤ 2 * (t / D) := by linarith
  have htail : 2 * M_max * Real.sqrt (L ^ 3) / (t / D) ≤
      (4 * M_max * Real.sqrt (L ^ 3)) / ((m : ℝ) * k + t / D) := by
    rw [div_le_div_iff₀ hR_pos hden_pos]
    have := mul_le_mul_of_nonneg_left hden_le
      (show 0 ≤ 2 * M_max * Real.sqrt (L ^ 3) by positivity)
    linarith
  have hlow_t : K_tot * t ^ P * Real.exp (-t / (4 * ((m : ℝ) + 1))) *
        ((t / D) / Real.pi) ^ (3 / 2 : ℝ) ≤
      ((2 / D) * (K_tot * (((P + 3).factorial : ℝ) * (4 * ((m : ℝ) + 1)) ^ (P + 3)) /
        (D * Real.pi) ^ (3 / 2 : ℝ))) / ((m : ℝ) * k + t / D) := by
    have hR_split : ((t / D) / Real.pi) ^ (3 / 2 : ℝ) =
        t ^ (3 / 2 : ℝ) / (D * Real.pi) ^ (3 / 2 : ℝ) := by
      rw [div_div, Real.div_rpow ht_pos.le (by positivity)]
    have ht32 : t ^ (3 / 2 : ℝ) ≤ t ^ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
      rwa [Real.rpow_two] at h
    have hexp_P3 : t ^ (P + 2) * Real.exp (-t / (4 * ((m : ℝ) + 1))) ≤
        ((P + 3).factorial : ℝ) * (4 * ((m : ℝ) + 1)) ^ (P + 3) / t := by
      have hy_nn : 0 ≤ t / (4 * ((m : ℝ) + 1)) := by positivity
      have hf := Real.pow_div_factorial_le_exp (t / (4 * ((m : ℝ) + 1))) hy_nn (P + 3)
      have hneg : Real.exp (-t / (4 * ((m : ℝ) + 1))) =
          (Real.exp (t / (4 * ((m : ℝ) + 1))))⁻¹ := by
        rw [show (-t / (4 * ((m : ℝ) + 1)) : ℝ) = -(t / (4 * ((m : ℝ) + 1))) by ring, Real.exp_neg]
      rw [hneg, mul_inv_le_iff₀ (Real.exp_pos _)]
      have hrew : t ^ (P + 2) ≤
          (((P + 3).factorial : ℝ) * (4 * ((m : ℝ) + 1)) ^ (P + 3) / t) *
            ((t / (4 * ((m : ℝ) + 1))) ^ (P + 3) / ((P + 3).factorial : ℝ)) := by
        rw [div_pow]
        have hfac_ne : ((P + 3).factorial : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        have h4m_ne : (4 * ((m : ℝ) + 1)) ^ (P + 3) ≠ 0 := by positivity
        have ht_ne : t ≠ 0 := ht_pos.ne'
        have hpow_s : t ^ (P + 3) = t ^ (P + 2) * t := pow_succ t (P + 2)
        rw [hpow_s]
        field_simp [hfac_ne, h4m_ne, ht_ne]
        exact le_rfl
      exact hrew.trans (mul_le_mul_of_nonneg_left hf (by positivity))
    have hstep1 : K_tot * t ^ P * Real.exp (-t / (4 * ((m : ℝ) + 1))) *
          ((t / D) / Real.pi) ^ (3 / 2 : ℝ) ≤
        (K_tot * (((P + 3).factorial : ℝ) * (4 * ((m : ℝ) + 1)) ^ (P + 3)) /
          (D * Real.pi) ^ (3 / 2 : ℝ)) / t := by
      rw [hR_split]
      have hpow_comb : t ^ P * t ^ 2 = t ^ (P + 2) := (pow_add t P 2).symm
      calc K_tot * t ^ P * Real.exp (-t / (4 * ((m : ℝ) + 1))) *
              (t ^ (3 / 2 : ℝ) / (D * Real.pi) ^ (3 / 2 : ℝ))
          ≤ K_tot * t ^ P * Real.exp (-t / (4 * ((m : ℝ) + 1))) *
              (t ^ 2 / (D * Real.pi) ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right ht32 (by positivity)) (by positivity)
        _ = (K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) *
              ((t ^ P * t ^ 2) * Real.exp (-t / (4 * ((m : ℝ) + 1)))) := by ring
        _ = (K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) *
              (t ^ (P + 2) * Real.exp (-t / (4 * ((m : ℝ) + 1)))) := by rw [hpow_comb]
        _ ≤ (K_tot / (D * Real.pi) ^ (3 / 2 : ℝ)) *
              (((P + 3).factorial : ℝ) * (4 * ((m : ℝ) + 1)) ^ (P + 3) / t) :=
            mul_le_mul_of_nonneg_left hexp_P3 (by positivity)
        _ = _ := by ring
    have hstep2 : 1 / t ≤ (2 / D) / ((m : ℝ) * k + t / D) := by
      rw [div_le_div_iff₀ ht_pos hden_pos]
      have h1 : 2 / D * t = 2 * (t / D) := by ring
      linarith
    have hK_fac_nn : 0 ≤ K_tot * (((P + 3).factorial : ℝ) * (4 * ((m : ℝ) + 1)) ^ (P + 3)) /
        (D * Real.pi) ^ (3 / 2 : ℝ) := by positivity
    calc K_tot * t ^ P * Real.exp (-t / (4 * ((m : ℝ) + 1))) *
            ((t / D) / Real.pi) ^ (3 / 2 : ℝ)
        ≤ (K_tot * (((P + 3).factorial : ℝ) * (4 * ((m : ℝ) + 1)) ^ (P + 3)) /
            (D * Real.pi) ^ (3 / 2 : ℝ)) * (1 / t) := by
          have := hstep1; rwa [mul_one_div]
      _ ≤ (K_tot * (((P + 3).factorial : ℝ) * (4 * ((m : ℝ) + 1)) ^ (P + 3)) /
            (D * Real.pi) ^ (3 / 2 : ℝ)) * ((2 / D) / ((m : ℝ) * k + t / D)) :=
          mul_le_mul_of_nonneg_left hstep2 hK_fac_nn
      _ = _ := by ring
  have hsum_div : ((2 / D) * (K_tot * (((P + 3).factorial : ℝ) *
        (4 * ((m : ℝ) + 1)) ^ (P + 3)) / (D * Real.pi) ^ (3 / 2 : ℝ)) +
        4 * M_max * Real.sqrt (L ^ 3)) / ((m : ℝ) * k + t / D) ≤
      C_log / ((m : ℝ) * k + t / D) :=
    div_le_div_of_nonneg_right hC_ge hden_pos.le
  rw [add_div] at hsum_div; linarith

/-- **HEADLINE THEOREM 1 (Simultaneous Gauge-Free Wavenumber-Increasing `H⁻¹(Q_L)` Stability for
3D Nonlinear Convection / Magnetic Helmholtz):**
For ANY spectral-gap wavenumber `k ≥ π / L`, ANY degree `N ≥ 1`, ANY step `m ∈ Finset.Icc 1 N`
where `(A_j, q_{j+1}) = (B_j, p_{j+1})` for `1 ≤ j < m`, ANY `0 < δ ≤ 1 / 4`, and ANY `C²` test
`φ` vanishing outside `boxSetND b3 L`:
BOTH every component `(A_m - B_m)_d` (`d : Fin 3`) AND the scalar reaction `(q_{m+1} - p_{m+1})`
satisfy uniform-in-`k` hybrid increasing `H⁻¹(Q_L)` stability
`≤ (C_holder * (1 + k)^(3 m + 6) * δ^{1 / (m + 2)} + C_log / (m k + log(1/δ) / D)) * ‖φ‖_{H¹}`,
with `C_holder, C_log, D` completely independent of BOTH `k` AND `δ` (zero gauge ambiguity and zero
`e^{c k}` blowup)! -/
theorem nonlinear_convection_helmholtz_increasing_stability_3D
    {L M_A M_q k δ : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hk_ge : Real.pi / L ≤ k) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {A B_f : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_f j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_f j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B_f j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_supp : ∀ x, x ∉ boxSetND b3 L → φ x = 0) :
    let D : ℝ := 32 * ((m : ℝ) + 1) * ((m : ℝ) + 3) * Real.sqrt 3 * L
    let M_max : ℝ := max M_A M_q
    let cV6 : ℝ := max 1 (6 * Real.sqrt (L ^ 3))
    let E0 : ℝ := Real.exp (Real.sqrt 3 * L)
    let A₀ : ℝ :=
      ((m : ℝ) + 1) * cV6 * E0 * (1 + 1 / D) ^ 3 / convHelmRadiusPolyCoeff L M_A M_q N
    let t₀ : ℝ := max 1 (24 * (4 * ((m : ℝ) + 1)) ^ 4 * A₀)
    let K_cgo : ℝ :=
      19 * max 1 (L / Real.pi) * (2 : ℝ) ^ (m + 2) * ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
        (7 * Real.sqrt (L ^ 3) * E0 +
          convHelmRemPolyCoeff L M_A M_q N m * (((m : ℝ) + 1) * cV6) ^ (m + 2) *
            (7 * Real.sqrt (L ^ 3)) * E0 ^ (m + 3))
    let P : ℕ := 3 * m + 6
    let K_tot : ℝ := max (convHelmLowFreqConst L M_A M_q N m) K_cgo * (1 + 1 / D) ^ P
    let C_holder : ℝ := convHelmLowFreqConst L M_A M_q N m * ((m : ℝ) / Real.pi) ^ (3 / 2 : ℝ)
    let C_log : ℝ := max
      ((2 / D) * (K_tot * (((P + 3).factorial : ℝ) * (4 * ((m : ℝ) + 1)) ^ (P + 3)) /
          (D * Real.pi) ^ (3 / 2 : ℝ)) + 4 * M_max * Real.sqrt (L ^ 3))
      (4 * M_max * Real.sqrt (L ^ 3) * t₀ / D)
    (∀ d : Fin 3, |∫ x in boxSetND b3 L, (A m x - B_f m x) d * φ x| ≤
      (C_holder * (1 + k) ^ (3 * m + 6) * δ ^ (1 / ((m : ℝ) + 2)) +
        C_log / ((m : ℝ) * k + Real.log (1 / δ) / D)) *
        ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ∧
    |∫ x in boxSetND b3 L, (q (m + 1) x - p (m + 1) x) * φ x| ≤
      (C_holder * (1 + k) ^ (3 * m + 6) * δ ^ (1 / ((m : ℝ) + 2)) +
        C_log / ((m : ℝ) * k + Real.log (1 / δ) / D)) *
        ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
  intro D M_max cV6 E0 A₀ t₀ K_cgo P K_tot C_holder C_log
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hcV6_ge1 : 1 ≤ cV6 := le_max_left _ _
  have hE0_ge1 : 1 ≤ E0 := Real.one_le_exp (by positivity)
  have hcR_pos : 0 < convHelmRadiusPolyCoeff L M_A M_q N := convHelmRadiusPolyCoeff_pos hMA hMq N
  have hLF_nn : 0 ≤ convHelmLowFreqConst L M_A M_q N m := convHelmLowFreqConst_nonneg hL hMA hMq N m
  have hKcgo_nn : 0 ≤ K_cgo := by
    dsimp only [K_cgo]
    have := convHelmRemPolyCoeff_nonneg (L := L) hMA hMq N m
    have : (1 : ℝ) ≤ max 1 (L / Real.pi) := le_max_left _ _
    positivity
  have hKtot_nn : 0 ≤ K_tot := by
    dsimp only [K_tot]
    exact mul_nonneg (le_trans hLF_nn (le_max_left _ _)) (by positivity)
  have hCh_nn : 0 ≤ C_holder := by dsimp only [C_holder]; positivity
  have hMmax_nn : 0 ≤ M_max := le_trans hMA (le_max_left _ _)
  have hφ_nn : 0 ≤ ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := norm_nonneg _
  have hδ_le1 : δ ≤ 1 := by linarith
  set t : ℝ := Real.log (1 / δ)
  have ht_ge1 : 1 ≤ t := by
    have h4 : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [t] using Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  have ht_pos : 0 < t := by linarith
  have hden_pos : 0 < (m : ℝ) * k + t / D := by have := hk.1; positivity
  have hHolder_nn : 0 ≤ C_holder * (1 + k) ^ (3 * m + 6) * δ ^ (1 / ((m : ℝ) + 2)) := by
    have := Real.rpow_pos_of_pos hδ_pos (1 / ((m : ℝ) + 2)); have := hk.1; positivity
  -- Unified continuity & `2 M_max` sup-bound for both `(A_m - B_m)_d` and `q_{m+1} - p_{m+1}`:
  have hAd_c : ∀ d : Fin 3, Continuous (fun x => (A m x - B_f m x) d) := fun d =>
    (EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp ((hA_c m hm).sub (hB_c m hm))
  have hAd_b : ∀ d : Fin 3, ∀ x ∈ closedBox3 L, |(A m x - B_f m x) d| ≤ 2 * M_max :=
    fun d x hx => by
    have h1 : |(A m x - B_f m x) d| ≤ ‖A m x - B_f m x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (A m x - B_f m x) d
    have h2 : ‖A m x - B_f m x‖ ≤ 2 * M_A :=
      (norm_sub_le _ _).trans (by linarith [hA_b m hm x hx, hB_b m hm x hx])
    exact h1.trans (h2.trans (by linarith [le_max_left M_A M_q]))
  have hq_c_diff : Continuous (fun x => q (m + 1) x - p (m + 1) x) := (hq_c m hm).sub (hp_c m hm)
  have hq_b_diff : ∀ x ∈ closedBox3 L, |q (m + 1) x - p (m + 1) x| ≤ 2 * M_max := fun x hx =>
    (abs_sub _ _).trans (by linarith [hq_b m hm x hx, hp_b m hm x hx, le_max_right M_A M_q])
  -- Helper: from ANY common Fourier-ball bound `(R_cut, ε_R)` on BOTH `A_m - B_m` and `q - p`,
  -- deduce the final `H⁻¹` bound on BOTH!
  have hfinish_of_ball : ∀ (R_cut ε_R : ℝ), 0 < R_cut → 0 ≤ ε_R →
      (∀ ξ : R3, ‖ξ‖ ≤ R_cut →
        (∀ d : Fin 3, ‖boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ)‖ ≤ ε_R) ∧
        ‖boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ)‖ ≤ ε_R) →
      ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) + 2 * M_max * Real.sqrt (L ^ 3) / R_cut ≤
        C_holder * (1 + k) ^ (3 * m + 6) * δ ^ (1 / ((m : ℝ) + 2)) +
          C_log / ((m : ℝ) * k + t / D) →
      (∀ d : Fin 3, |∫ x in boxSetND b3 L, (A m x - B_f m x) d * φ x| ≤
        (C_holder * (1 + k) ^ (3 * m + 6) * δ ^ (1 / ((m : ℝ) + 2)) +
          C_log / ((m : ℝ) * k + t / D)) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖) ∧
      |∫ x in boxSetND b3 L, (q (m + 1) x - p (m + 1) x) * φ x| ≤
        (C_holder * (1 + k) ^ (3 * m + 6) * δ ^ (1 / ((m : ℝ) + 2)) +
          C_log / ((m : ℝ) * k + t / D)) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
    intro R_cut ε_R hR_pos hε_nn hball hsum_le
    constructor
    · intro d
      have hst := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_max)
        hR_pos hε_nn (hAd_c d) (hAd_b d) (fun ξ hξ => (hball ξ hξ).1 d) hφ hφ_supp
      exact hst.trans (mul_le_mul_of_nonneg_right hsum_le hφ_nn)
    · have hst := h_minus_1_stability_of_boxFourier_ball_bound hL (by positivity : 0 ≤ 2 * M_max)
        hR_pos hε_nn hq_c_diff hq_b_diff (fun ξ hξ => (hball ξ hξ).2) hφ hφ_supp
      exact hst.trans (mul_le_mul_of_nonneg_right hsum_le hφ_nn)
  by_cases hhigh_k : t / D ≤ (m : ℝ) * k
  · -- **CASE 1 (`t / D ≤ m k`): PURE REGIME A (Real Plane Waves, ZERO CGOs)!**
    set R_cut : ℝ := (m : ℝ) * k
    have hR_pos : 0 < R_cut := mul_pos hm_pos hk.1
    set ε_R : ℝ := convHelmLowFreqConst L M_A M_q N m * (1 + k) ^ (3 * m + 4) *
      δ ^ (1 / ((m : ℝ) + 2))
    have hε_nn : 0 ≤ ε_R := by
      dsimp only [ε_R]; have := Real.rpow_pos_of_pos hδ_pos (1 / ((m : ℝ) + 2)); have := hk.1
      positivity
    refine hfinish_of_ball R_cut ε_R hR_pos hε_nn (fun ξ hξ =>
      convHelm_fourier_holder_low_freq hL hk hk_ge hMA hMq hδ_pos hδ_le1 hm
        hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN hξ) ?_
    have hlow_term : ε_R * (R_cut / Real.pi) ^ (3 / 2 : ℝ) ≤
        C_holder * (1 + k) ^ (3 * m + 6) * δ ^ (1 / ((m : ℝ) + 2)) := by
      have hR_eq : (R_cut / Real.pi) ^ (3 / 2 : ℝ) =
          ((m : ℝ) / Real.pi) ^ (3 / 2 : ℝ) * k ^ (3 / 2 : ℝ) := by
        dsimp only [R_cut]; rw [mul_div_right_comm, Real.mul_rpow (by positivity) hk.1.le]
      have hk32 : k ^ (3 / 2 : ℝ) ≤ (1 + k) ^ 2 := by
        have h1 : k ^ (3 / 2 : ℝ) ≤ (1 + k) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hk.1.le (by linarith) (by norm_num)
        have h2 : (1 + k) ^ (3 / 2 : ℝ) ≤ (1 + k) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hk.1]) (by norm_num)
        rw [Real.rpow_two] at h2; exact h1.trans h2
      rw [hR_eq]; dsimp only [ε_R, C_holder]
      have hpow : (1 + k) ^ (3 * m + 4) * (1 + k) ^ 2 = (1 + k) ^ (3 * m + 6) := by
        rw [← pow_add]
      calc convHelmLowFreqConst L M_A M_q N m * (1 + k) ^ (3 * m + 4) *
              δ ^ (1 / ((m : ℝ) + 2)) * (((m : ℝ) / Real.pi) ^ (3 / 2 : ℝ) * k ^ (3 / 2 : ℝ))
          = (convHelmLowFreqConst L M_A M_q N m * ((m : ℝ) / Real.pi) ^ (3 / 2 : ℝ) *
              (1 + k) ^ (3 * m + 4) * δ ^ (1 / ((m : ℝ) + 2))) * k ^ (3 / 2 : ℝ) := by ring
        _ ≤ (convHelmLowFreqConst L M_A M_q N m * ((m : ℝ) / Real.pi) ^ (3 / 2 : ℝ) *
              (1 + k) ^ (3 * m + 4) * δ ^ (1 / ((m : ℝ) + 2))) * (1 + k) ^ 2 :=
            mul_le_mul_of_nonneg_left hk32 (by
              have := Real.rpow_pos_of_pos hδ_pos (1 / ((m : ℝ) + 2)); have := hk.1; positivity)
        _ = (convHelmLowFreqConst L M_A M_q N m * ((m : ℝ) / Real.pi) ^ (3 / 2 : ℝ)) *
              ((1 + k) ^ (3 * m + 4) * (1 + k) ^ 2) * δ ^ (1 / ((m : ℝ) + 2)) := by ring
        _ = _ := by rw [hpow]
    have htail_term : 2 * M_max * Real.sqrt (L ^ 3) / R_cut ≤ C_log / ((m : ℝ) * k + t / D) := by
      have hden_le : (m : ℝ) * k + t / D ≤ 2 * R_cut := by dsimp only [R_cut]; linarith
      have h1 : 2 * M_max * Real.sqrt (L ^ 3) / R_cut ≤
          (4 * M_max * Real.sqrt (L ^ 3)) / ((m : ℝ) * k + t / D) := by
        rw [div_le_div_iff₀ hR_pos hden_pos]
        have := mul_le_mul_of_nonneg_left hden_le
          (show 0 ≤ 2 * M_max * Real.sqrt (L ^ 3) by positivity)
        linarith
      have h4_le : 4 * M_max * Real.sqrt (L ^ 3) ≤ C_log := by
        have hnn : 0 ≤ (2 / D) * (K_tot * (((P + 3).factorial : ℝ) *
            (4 * ((m : ℝ) + 1)) ^ (P + 3)) /
            (D * Real.pi) ^ (3 / 2 : ℝ)) := by positivity
        exact le_trans (by linarith) (le_max_left _ _)
      exact h1.trans (div_le_div_of_nonneg_right h4_le hden_pos.le)
    linarith
  · -- **CASE 2 (`m k < t / D`): `k < t / D`, combine Regime A + Regime B up to `R_cut = t / D`!**
    push Not at hhigh_k
    by_cases ht_small : t < t₀
    · -- Subcase 2a (`t < t₀`): trivial `L²` Cauchy-Schwarz bound absorbed by `C_log`:
      have htriv : ∀ (f : R3 → ℝ), Continuous f → (∀ x ∈ closedBox3 L, |f x| ≤ 2 * M_max) →
          |∫ x in boxSetND b3 L, f x * φ x| ≤
            (C_holder * (1 + k) ^ (3 * m + 6) * δ ^ (1 / ((m : ℝ) + 2)) +
              C_log / ((m : ℝ) * k + t / D)) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
        intro f hf hfb
        have h1 : |∫ x in boxSetND b3 L, f x * φ x| ≤
            2 * M_max * Real.sqrt (L ^ 3) * ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ := by
          have hLp : ∫ x in boxSetND b3 L, f x * φ x =
              ⟪(memLp_two_μBox3_of_continuous L hf).toLp f,
                h1ValLp L (embH1 L hL φ (hφ.of_le (by norm_num)))⟫_ℝ := by
            rw [MeasureTheory.L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [(memLp_two_μBox3_of_continuous L hf).coeFn_toLp,
              h1ValLp_embH1_coeFn L hL φ (hφ.of_le (by norm_num))] with x h1 h2
            rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
          rw [hLp]
          have hcs := abs_real_inner_le_norm ((memLp_two_μBox3_of_continuous L hf).toLp f)
            (h1ValLp L (embH1 L hL φ (hφ.of_le (by norm_num))))
          have hf_n := norm_chToLp_continuous_le hL (by positivity : 0 ≤ 2 * M_max) hf hfb
          have hφ_v : ‖h1ValLp L (embH1 L hL φ (hφ.of_le (by norm_num)))‖ ≤
              ‖embH1 L hL φ (hφ.of_le (by norm_num))‖ :=
            ch_h1_val_norm_le L (embH1 L hL φ (hφ.of_le (by norm_num)))
          exact hcs.trans (mul_le_mul hf_n hφ_v (norm_nonneg _) (by positivity))
        have hden_le : (m : ℝ) * k + t / D ≤ 2 * t₀ / D := by
          have h1 : t / D ≤ t₀ / D := div_le_div_of_nonneg_right ht_small.le hD_pos.le
          have h2 : t₀ / D + t₀ / D = 2 * t₀ / D := by ring
          linarith
        have h2M : 2 * M_max * Real.sqrt (L ^ 3) ≤ C_log / ((m : ℝ) * k + t / D) := by
          rw [le_div_iff₀ hden_pos]
          calc 2 * M_max * Real.sqrt (L ^ 3) * ((m : ℝ) * k + t / D)
              ≤ 2 * M_max * Real.sqrt (L ^ 3) * (2 * t₀ / D) :=
                mul_le_mul_of_nonneg_left hden_le (by positivity)
            _ = 4 * M_max * Real.sqrt (L ^ 3) * t₀ / D := by ring
            _ ≤ C_log := le_max_right _ _
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hφ_nn)
      exact ⟨fun d => htriv _ (hAd_c d) (hAd_b d), htriv _ hq_c_diff hq_b_diff⟩
    · -- Subcase 2b (`t ≥ t₀`): set `R_cut = t / D`, `ε = exp(-t / (2 (m + 1)))`!
      push Not at ht_small
      set R_cut : ℝ := t / D
      have hR_pos : 0 < R_cut := div_pos ht_pos hD_pos
      have hk_lt_R : k < R_cut := by
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have : k ≤ (m : ℝ) * k := le_mul_of_one_le_left hk.1.le hm_ge1
        linarith
      have h1k_le : 1 + k ≤ (1 + 1 / D) * t := by
        have h1 : k ≤ t / D := hk_lt_R.le
        rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
      have h1R_le : 1 + R_cut ≤ (1 + 1 / D) * t := by
        dsimp only [R_cut]; rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
      have h1D_ge1 : (1 : ℝ) ≤ 1 + 1 / D := by linarith [div_pos zero_lt_one hD_pos]
      set ε : ℝ := Real.exp (-t / (2 * ((m : ℝ) + 1)))
      have hε_pos : 0 < ε := Real.exp_pos _
      have hδ_eq : δ = Real.exp (-t) := by
        dsimp only [t]; rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ_pos), one_div, inv_inv]
      have hsmall_at : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
          ε * ((m : ℝ) + 1) * (max 1 (Real.sqrt (L ^ 3) * (6 * (1 + ‖ξ‖))) *
            Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1))) ≤ convHelmRadius L M_A M_q N k :=
        fun ξ hξ => convHelm_subcase2b_small_at hL hk.1 hMA hMq ht_ge1 rfl hk_lt_R
          ((le_max_right _ _).trans ht_small) hξ
      -- Now establish common Fourier-ball bound `ε_R = K_tot * t^P * exp(-t / (4 (m + 1)))`:
      set ε_R : ℝ := K_tot * t ^ P * Real.exp (-t / (4 * ((m : ℝ) + 1)))
      have hε_R_nn : 0 ≤ ε_R := by dsimp only [ε_R]; positivity
      have hball : ∀ ξ : R3, ‖ξ‖ ≤ R_cut →
          (∀ d : Fin 3, ‖boxFourier3D L (fun x => (A m x - B_f m x) d) (-ξ)‖ ≤ ε_R) ∧
          ‖boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ξ)‖ ≤ ε_R := by
        intro ξ hξ
        by_cases hlow_f : ‖ξ‖ ≤ (m : ℝ) * k
        · -- Inner ball `‖ξ‖ ≤ m k`: apply Regime A!
          have ⟨hA_lf, hq_lf⟩ := convHelm_fourier_holder_low_freq hL hk hk_ge hMA hMq hδ_pos hδ_le1
            hm hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN hlow_f
          have hδ_rp : δ ^ (1 / ((m : ℝ) + 2)) ≤ Real.exp (-t / (4 * ((m : ℝ) + 1))) := by
            rw [hδ_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
            apply Real.exp_le_exp.mpr
            have hle_m : (m : ℝ) + 2 ≤ 4 * ((m : ℝ) + 1) := by linarith
            have hdiv : t / (4 * ((m : ℝ) + 1)) ≤ t / ((m : ℝ) + 2) :=
              div_le_div_of_nonneg_left ht_pos.le (by positivity) hle_m
            have h1 : -t * (1 / ((m : ℝ) + 2)) = -(t / ((m : ℝ) + 2)) := by ring
            have h2 : -t / (4 * ((m : ℝ) + 1)) = -(t / (4 * ((m : ℝ) + 1))) := by ring
            linarith
          have h1k_P : (1 + k) ^ (3 * m + 4) ≤ (1 + 1 / D) ^ P * t ^ P := by
            have h1 := pow_le_pow_left₀ (by linarith [hk.1]) h1k_le (3 * m + 4)
            have h2 : ((1 + 1 / D) * t) ^ (3 * m + 4) ≤ ((1 + 1 / D) * t) ^ P :=
              pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h1D_ge1 ht_ge1)
                (by dsimp only [P]; omega)
            rw [← mul_pow]; exact h1.trans h2
          have hbd_all : convHelmLowFreqConst L M_A M_q N m * (1 + k) ^ (3 * m + 4) *
              δ ^ (1 / ((m : ℝ) + 2)) ≤ ε_R := by
            dsimp only [ε_R, K_tot]
            calc _ ≤ convHelmLowFreqConst L M_A M_q N m * ((1 + 1 / D) ^ P * t ^ P) *
                  Real.exp (-t / (4 * ((m : ℝ) + 1))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1k_P hLF_nn) hδ_rp
                  (Real.rpow_pos_of_pos hδ_pos _).le (by positivity)
              _ = (convHelmLowFreqConst L M_A M_q N m * (1 + 1 / D) ^ P) * t ^ P *
                  Real.exp (-t / (4 * ((m : ℝ) + 1))) := by ring
              _ ≤ (max (convHelmLowFreqConst L M_A M_q N m) K_cgo * (1 + 1 / D) ^ P) * t ^ P *
                  Real.exp (-t / (4 * ((m : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
                  (by positivity)) (Real.exp_pos _).le
          exact ⟨fun d => (hA_lf d).trans hbd_all, hq_lf.trans hbd_all⟩
        · -- Outer annulus `m k < ‖ξ‖ ≤ R_cut`: apply Regime B!
          push Not at hlow_f
          have ⟨hA_cgo, hq_cgo⟩ := convHelm_fourier_cgo_high_freq hL hk hk_ge hMA hMq hε_pos
            hδ_pos.le hm hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN hlow_f
            (hsmall_at ξ hξ)
          dsimp only at hA_cgo hq_cgo
          have halg := convHelm_cgo_annulus_algebra (N := N) (m := m) hL hk.1 hMA hMq hδ_pos
            ht_ge1 hδ_eq rfl h1k_le hξ
          dsimp only at halg
          have hbig : 19 * max 1 (L / Real.pi) * (1 + ‖ξ‖) *
              ((2 : ℝ) ^ (m + 2) *
                (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) *
                    (δ * (Real.sqrt (L ^ 3) * (1 + 6 * (1 + ‖ξ‖)) *
                      Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1)))) +
                  ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
                    (convHelmRemConst L M_A M_q N m k *
                      (((m : ℝ) + 1) * (max 1 (Real.sqrt (L ^ 3) * (6 * (1 + ‖ξ‖))) *
                        Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1)))) ^ (m + 2) *
                      (Real.sqrt (L ^ 3) * (1 + 6 * (1 + ‖ξ‖)) *
                        Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1)))) * ε)) ≤ ε_R := by
            refine halg.trans ?_
            dsimp only [ε_R, K_tot]
            have h1 : K_cgo * (1 + 1 / D) ^ P ≤
                max (convHelmLowFreqConst L M_A M_q N m) K_cgo * (1 + 1 / D) ^ P :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (pow_nonneg ht_pos.le P))
              (Real.exp_pos (-t / (4 * ((m : ℝ) + 1)))).le
            linarith
          have h3_le_19 : 3 * max 1 (L / Real.pi) ≤ 19 * max 1 (L / Real.pi) * (1 + ‖ξ‖) := by
            have h1 : (1 : ℝ) ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
            have hmax1 : 0 ≤ max 1 (L / Real.pi) := le_trans zero_le_one (le_max_left _ _)
            nlinarith
          have hMI_nn : 0 ≤ (2 : ℝ) ^ (m + 2) *
              (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) *
                  (δ * (Real.sqrt (L ^ 3) * (1 + 6 * (1 + ‖ξ‖)) *
                    Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1)))) +
                ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
                  (convHelmRemConst L M_A M_q N m k *
                    (((m : ℝ) + 1) * (max 1 (Real.sqrt (L ^ 3) * (6 * (1 + ‖ξ‖))) *
                      Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1)))) ^ (m + 2) *
                    (Real.sqrt (L ^ 3) * (1 + 6 * (1 + ‖ξ‖)) *
                      Real.exp (Real.sqrt 3 * L * (2 * ‖ξ‖ + 1)))) * ε) := by
            have := convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m
            positivity
          exact ⟨fun d =>
              (hA_cgo d).trans ((mul_le_mul_of_nonneg_right h3_le_19 hMI_nn).trans hbig),
            hq_cgo.trans hbig⟩
      refine hfinish_of_ball R_cut ε_R hR_pos hε_R_nn hball ?_
      have hcomb := convHelm_subcase2b_tail_le (P := P) (C_log := C_log) hL hk.1 ht_ge1 hD_pos
        hMmax_nn hKtot_nn hhigh_k (le_max_left _ _)
      dsimp only [ε_R, R_cut]; linarith

/-- Step uniqueness helper: if `(A_j, q_{j+1}) = (B_j, p_{j+1})` for `1 ≤ j < m` and the weak DtN
maps agree, then `A m = B m` and `q (m + 1) = p (m + 1)` on `closedBox3 L`. -/
private theorem convHelm_step_uniqueness_3D
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hk_ge : Real.pi / L ≤ k) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q)
    {N m : ℕ} (hm : m ∈ Finset.Icc 1 N)
    {A B_f : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_f j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_f j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B_f j x)
    (heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))) :
    (∀ x ∈ closedBox3 L, A m x = B_f m x) ∧
    (∀ x ∈ closedBox3 L, q (m + 1) x = p (m + 1) x) := by
  have hDtN_zero : ∀ δ : ℝ, 0 ≤ δ →
      ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
        (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
        |weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
            (embH1 L hL h (hh.of_le (by norm_num))) -
          weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
            (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        δ * ‖embH1 L hL h (hh.of_le (by norm_num))‖ := fun δ hδ g h hg hh hsm => by
    rw [hDtN g h hg hh hsm, sub_self, abs_zero]
    exact mul_nonneg hδ (norm_nonneg _)
  -- Prove `boxFourier3D = 0` for all `ξ : R3` on BOTH `(A m - B_f m) d` and `q (m+1) - p (m+1)`:
  have hF_zero : ∀ ξ : R3,
      (∀ d : Fin 3, boxFourier3D L (fun x => (A m x - B_f m x) d) ξ = 0) ∧
      boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) ξ = 0 := by
    intro ξ
    suffices h : (∀ d : Fin 3, boxFourier3D L (fun x => (A m x - B_f m x) d) (-(-ξ)) = 0) ∧
        boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-(-ξ)) = 0 by
      simpa only [neg_neg] using h
    set ζ : R3 := -ξ
    have hnorm0 : (∀ d : Fin 3, ‖boxFourier3D L (fun x => (A m x - B_f m x) d) (-ζ)‖ ≤ 0) ∧
        ‖boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ζ)‖ ≤ 0 := by
      have hall_η : ∀ η : ℝ, 0 < η →
          (∀ d : Fin 3, ‖boxFourier3D L (fun x => (A m x - B_f m x) d) (-ζ)‖ ≤ η) ∧
          ‖boxFourier3D L (fun x => q (m + 1) x - p (m + 1) x) (-ζ)‖ ≤ η := by
        intro η hη
        by_cases hlow : ‖ζ‖ ≤ (m : ℝ) * k
        · set K : ℝ := convHelmLowFreqConst L M_A M_q N m * (1 + k) ^ (3 * m + 4)
          have hK_nn : 0 ≤ K := by
            dsimp only [K]; have := convHelmLowFreqConst_nonneg hL hMA hMq N m
            have := hk.1; positivity
          set δ : ℝ := (min 1 (η / (K + 1))) ^ (m + 2)
          have hδ_pos : 0 < δ := pow_pos (lt_min zero_lt_one (div_pos hη (by linarith))) _
          have hδ_le1 : δ ≤ 1 := pow_le_one₀ (le_min zero_le_one (div_nonneg hη.le (by linarith)))
            (min_le_left _ _)
          have ⟨hA_lf, hq_lf⟩ := convHelm_fourier_holder_low_freq hL hk hk_ge hMA hMq hδ_pos hδ_le1
            hm hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq (hDtN_zero δ hδ_pos.le) hlow
          have hδ_rp : δ ^ (1 / ((m : ℝ) + 2)) = min 1 (η / (K + 1)) := by
            dsimp only [δ]
            rw [← Real.rpow_natCast,
              ← Real.rpow_mul (le_min zero_le_one (div_nonneg hη.le (by linarith)))]
            have hexp : ((m + 2 : ℕ) : ℝ) * (1 / ((m : ℝ) + 2)) = 1 := by
              push_cast; field_simp [(by positivity : (0 : ℝ) < (m : ℝ) + 2).ne']
            rw [hexp, Real.rpow_one]
          have hKη : K * δ ^ (1 / ((m : ℝ) + 2)) ≤ η := by
            rw [hδ_rp]
            calc K * min 1 (η / (K + 1)) ≤ (K + 1) * (η / (K + 1)) :=
                  mul_le_mul (by linarith) (min_le_right _ _)
                    (le_min zero_le_one (div_nonneg hη.le (by linarith))) (by linarith)
              _ = η := mul_div_cancel₀ _ (by linarith)
          exact ⟨fun d => (hA_lf d).trans hKη, hq_lf.trans hKη⟩
        · push Not at hlow
          set B_ζ : ℝ := Real.exp (Real.sqrt 3 * L * (2 * ‖ζ‖ + 1))
          set Λ_ζ : ℝ := 6 * (1 + ‖ζ‖)
          set R_gζ : ℝ := max 1 (Real.sqrt (L ^ 3) * Λ_ζ) * B_ζ
          set H_ζ : ℝ := Real.sqrt (L ^ 3) * (1 + Λ_ζ) * B_ζ
          have hRg_pos : 0 < R_gζ := by dsimp only [R_gζ, B_ζ]; positivity
          set C_err : ℝ := 19 * max 1 (L / Real.pi) * (1 + ‖ζ‖) *
            ((2 : ℝ) ^ (m + 2) * (((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
              (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_gζ) ^ (m + 2) * H_ζ)))
          have hCerr_nn : 0 ≤ C_err := by
            dsimp only [C_err, H_ζ, Λ_ζ, B_ζ]
            have := convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m
            have : (1 : ℝ) ≤ max 1 (L / Real.pi) := le_max_left _ _; positivity
          set ε : ℝ := min (convHelmRadius L M_A M_q N k / (((m : ℝ) + 1) * R_gζ))
            (η / (C_err + 1))
          have hε_pos : 0 < ε := lt_min
            (div_pos (convHelmRadius_pos hMA hMq N) (by positivity))
            (div_pos hη (by linarith))
          have hsmall : ε * ((m : ℝ) + 1) * R_gζ ≤ convHelmRadius L M_A M_q N k := by
            calc ε * ((m : ℝ) + 1) * R_gζ = ε * (((m : ℝ) + 1) * R_gζ) := by ring
              _ ≤ (convHelmRadius L M_A M_q N k / (((m : ℝ) + 1) * R_gζ)) *
                    (((m : ℝ) + 1) * R_gζ) :=
                  mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
              _ = convHelmRadius L M_A M_q N k := div_mul_cancel₀ _ (by positivity)
          have ⟨hA_c, hq_c_b⟩ := convHelm_fourier_cgo_high_freq hL hk hk_ge hMA hMq hε_pos le_rfl
            hm hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq (hDtN_zero 0 le_rfl) hlow hsmall
          dsimp only at hA_c hq_c_b
          have hCε : C_err * ε ≤ η := by
            calc C_err * ε ≤ (C_err + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
              _ ≤ (C_err + 1) * (η / (C_err + 1)) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
              _ = η := mul_div_cancel₀ _ (by linarith)
          have hq_rew : 19 * max 1 (L / Real.pi) * (1 + ‖ζ‖) *
              ((2 : ℝ) ^ (m + 2) *
                (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (0 * H_ζ) +
                  ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
                    (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_gζ) ^ (m + 2) * H_ζ) *
                    ε)) = C_err * ε := by dsimp only [C_err]; ring
          have hA_le_q : 3 * max 1 (L / Real.pi) *
              ((2 : ℝ) ^ (m + 2) *
                (((2 : ℝ) ^ (m + 1) / ((m.factorial : ℝ) * ε ^ (m + 1))) * (0 * H_ζ) +
                  ((2 : ℝ) ^ (m + 1) / (m.factorial : ℝ)) *
                    (convHelmRemConst L M_A M_q N m k * (((m : ℝ) + 1) * R_gζ) ^ (m + 2) * H_ζ) *
                    ε)) ≤ C_err * ε := by
            rw [← hq_rew]
            refine mul_le_mul_of_nonneg_right ?_ (by
              have := convHelmRemConst_nonneg (L := L) (k := k) hMA hMq N m
              dsimp only [H_ζ, Λ_ζ, B_ζ]; positivity)
            have : (1 : ℝ) ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
            have : 0 ≤ max 1 (L / Real.pi) := le_trans zero_le_one (le_max_left _ _)
            nlinarith
          exact ⟨fun d => (hA_c d).trans (hA_le_q.trans hCε),
            hq_c_b.trans (by rw [hq_rew]; exact hCε)⟩
      exact ⟨fun d => le_of_forall_pos_le_add fun η hη => by
          simpa only [zero_add] using (hall_η η hη).1 d,
        le_of_forall_pos_le_add fun η hη => by
          simpa only [zero_add] using (hall_η η hη).2⟩
    exact ⟨fun d => norm_le_zero_iff.mp (hnorm0.1 d), norm_le_zero_iff.mp hnorm0.2⟩
  constructor
  · intro x hx
    ext d
    have hz := eq_zero_on_closedBox3_of_boxFourier_eq_zero hL
      (f := fun y => (A m y - B_f m y) d)
      ((EuclideanSpace.proj (𝕜 := ℝ) d).continuous.comp ((hA_c m hm).sub (hB_c m hm)))
      (fun ξ => (hF_zero (-ξ)).1 d) x hx
    have hsub : A m x d - B_f m x d = 0 := hz
    linarith
  · intro x hx
    have hz := eq_zero_on_closedBox3_of_boxFourier_eq_zero hL
      (f := fun y => q (m + 1) y - p (m + 1) y)
      ((hq_c m hm).sub (hp_c m hm)) (fun ξ => (hF_zero (-ξ)).2) x hx
    linarith

/-- **HEADLINE THEOREM 2 (Simultaneous Gauge-Free Inductive Uniqueness for 3D Nonlinear Convection /
Magnetic Helmholtz at ANY Single Spectral-Gap Wavenumber `k ≥ π / L`):**
If the realizable weak `H¹` nonlinear DtN maps of `(A, q)` and `(B, p)` agree on all small `C²`
traces and `C²` tests, then **`A m x = B m x` AND `q (m + 1) x = p (m + 1) x` simultaneously for
EVERY `m ∈ Finset.Icc 1 N` and EVERY `x ∈ closedBox3 L`** — with ZERO gauge ambiguity! -/
theorem nonlinear_convection_helmholtz_uniqueness_3D
    {L M_A M_q k : ℝ} (hL : 0 < L) (hk : IsHelmholtzSpectralGap L k)
    (hk_ge : Real.pi / L ≤ k) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A B_f : ℕ → R3 → R3}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j))
    (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B_f j))
    (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B_f j x‖ ≤ M_A)
    {q p : ℕ → R3 → ℝ}
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1)))
    (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1)))
    (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    (hDtN : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
      (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius L M_A M_q N k),
      weakConvHelmDtN hL hk hMA hMq N hA_c hA_b hq_c hq_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakConvHelmDtN hL hk hMA hMq N hB_c hB_b hp_c hp_b hg hsm
          (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ m ∈ Finset.Icc 1 N,
      (∀ x ∈ closedBox3 L, A m x = B_f m x) ∧
      (∀ x ∈ closedBox3 L, q (m + 1) x = p (m + 1) x) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    have heqA : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, A j x = B_f j x := fun j hj1 hjm =>
      (ih j hjm (Finset.mem_Icc.mpr ⟨hj1, le_trans hjm.le hmN⟩)).1
    have heqq : ∀ j, 1 ≤ j → j < m → ∀ x ∈ closedBox3 L, q (j + 1) x = p (j + 1) x :=
      fun j hj1 hjm => (ih j hjm (Finset.mem_Icc.mpr ⟨hj1, le_trans hjm.le hmN⟩)).2
    exact convHelm_step_uniqueness_3D hL hk hk_ge hMA hMq hm
      hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heqA heqq hDtN

/-- Concrete compactly supported smooth gauge potential `Φ(x) = x_0 * slBump3D(x)` vanishing
identically near `∂Q_1` with `∇Φ(0) = e_0 ≠ 0`. -/
def gaugeWitnessPot (x : R3) : ℝ :=
  x 0 * slBump3D x

lemma contDiff_gaugeWitnessPot : ContDiff ℝ (⊤ : ℕ∞) gaugeWitnessPot :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.mul slBump3D_contDiff

/-- Exact gradient vector field `A_gauge = ∇Φ` (pure gauge in linear inverse scattering!). -/
def gaugeWitnessVec (x : R3) : R3 :=
  gradR3 gaugeWitnessPot x

lemma continuous_gaugeWitnessVec : Continuous gaugeWitnessVec :=
  ch_continuous_gradR3 (contDiff_gaugeWitnessPot.of_le (by simp))

lemma gaugeWitnessPot_vanishes_outside (x : R3) (hx : ∃ d : Fin 3, 1 / 4 ≤ |x d|) :
    gaugeWitnessPot x = 0 := by
  obtain ⟨d, hd⟩ := hx
  have hzero : slBump1D (x d) = 0 := by
    apply slBump1D.zero_of_le_dist
    change (1 / 4 : ℝ) ≤ dist (x d) 0
    rwa [Real.dist_eq, sub_zero]
  have h0 : slBump3D x = 0 := by
    unfold slBump3D
    fin_cases d
    · change slBump1D (x 0) = 0 at hzero; simp [hzero]
    · change slBump1D (x 1) = 0 at hzero; simp [hzero]
    · change slBump1D (x 2) = 0 at hzero; simp [hzero]
  unfold gaugeWitnessPot; rw [h0, mul_zero]

lemma gaugeWitnessVec_at_zero : gaugeWitnessVec 0 = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have heq_nhds : gaugeWitnessPot =ᶠ[nhds (0 : R3)] fun x : R3 => x 0 := by
    have hball : Metric.ball (0 : R3) (1 / 8) ∈ nhds (0 : R3) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [hball] with x hx
    have hcoord : ∀ d : Fin 3, slBump1D (x d) = 1 := fun d => by
      apply slBump1D.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have h1 : |x d| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x d
      have h2 : ‖x‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      change |x d| ≤ (1 / 8 : ℝ)
      linarith
    unfold gaugeWitnessPot slBump3D
    rw [hcoord 0, hcoord 1, hcoord 2]; ring
  have hfd : fderiv ℝ gaugeWitnessPot 0 = fderiv ℝ (fun x : R3 => x 0) 0 :=
    heq_nhds.fderiv_eq
  have hfd_proj : fderiv ℝ (fun x : R3 => x 0) 0 = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).fderiv
  ext d
  change (fderiv ℝ gaugeWitnessPot 0) (EuclideanSpace.single d (1 : ℝ)) =
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) d
  rw [hfd, hfd_proj]
  change (Pi.single d (1 : ℝ) : Fin 3 → ℝ) (0 : Fin 3) =
    (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) d
  by_cases hd : d = 0
  · subst hd; simp
  · simp [hd, Ne.symm hd]

private lemma helmLiftC1Norm_const_mul_le {L k c : ℝ} (hL : 0 < L)
    (hk : IsHelmholtzSpectralGap L k) (hc : 0 < c) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    helmLiftC1Norm hL hk (fun x => c * g x) (contDiff_const.mul hg) ≤
      c * helmLiftC1Norm hL hk g hg := by
  have hg_c : ContDiff ℝ 2 (fun x => c * g x) := contDiff_const.mul hg
  have hC_lin : ∀ x : R3, weakHelmLiftC L k (fun y => c * g y) x = c * weakHelmLiftC L k g x := by
    intro x
    unfold weakHelmLiftC helmGreenC helmOpR
    have hcoeff : ∀ n : Fin 3 → ℕ,
        dirSineCoeff L (fun y => laplacianR (fun z => c * g z) y + k ^ 2 * (c * g y)) n =
        c * dirSineCoeff L (fun y => laplacianR g y + k ^ 2 * g y) n := fun n => by
      unfold dirSineCoeff
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun y _ => ?_
      dsimp only
      rw [laplacianR_const_mul hg y]; ring
    have htsum : (∑' n : Fin 3 → ℕ,
        (dirSineCoeff L (fun y => laplacianR (fun z => c * g z) y + k ^ 2 * (c * g y)) n /
          (dirEig3D L n - k ^ 2)) * dirSine3D L n x) =
        ∑' n : Fin 3 → ℕ, c * ((dirSineCoeff L (fun y => laplacianR g y + k ^ 2 * g y) n /
          (dirEig3D L n - k ^ 2)) * dirSine3D L n x) := by
      congr 1; funext n; rw [hcoeff n]; ring
    rw [htsum, tsum_mul_left]; ring
  have hH1_lin : weakHelmLiftH1 hL k (fun y => c * g y) hg_c =
      c • weakHelmLiftH1 hL k g hg := by
    have hdiff_mem : weakHelmLiftH1 hL k (fun y => c * g y) hg_c -
        c • weakHelmLiftH1 hL k g hg ∈ H10Box3 L hL := by
      have hemb : embH1 L hL (fun y => c * g y) (hg_c.of_le (by norm_num)) =
          c • embH1 L hL g (hg.of_le (by norm_num)) := by
        apply ch_H1Box3_ext
        · rw [map_smul, Lp.ext_iff]
          filter_upwards [
            h1ValLp_embH1_coeFn L hL (fun y => c * g y) (hg_c.of_le (by norm_num)),
            Lp.coeFn_smul c (h1ValLp L (embH1 L hL g (hg.of_le (by norm_num)))),
            h1ValLp_embH1_coeFn L hL g (hg.of_le (by norm_num))] with x h1 h2 h3
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        · rw [map_smul, Lp.ext_iff]
          filter_upwards [
            h1GradLp_embH1_coeFn L hL (fun y => c * g y) (hg_c.of_le (by norm_num)),
            Lp.coeFn_smul c (h1GradLp L (embH1 L hL g (hg.of_le (by norm_num)))),
            h1GradLp_embH1_coeFn L hL g (hg.of_le (by norm_num))] with x h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3]
          ext d
          change gradVec (fun y => c * g y) x d = c * gradVec g x d
          unfold gradVec
          rw [fderiv_const_mul (hg.differentiable (by norm_num) x)]; simp
      have hrew : weakHelmLiftH1 hL k (fun y => c * g y) hg_c - c • weakHelmLiftH1 hL k g hg =
          (weakHelmLiftH1 hL k (fun y => c * g y) hg_c -
            embH1 L hL (fun y => c * g y) (hg_c.of_le (by norm_num))) -
          c • (weakHelmLiftH1 hL k g hg - embH1 L hL g (hg.of_le (by norm_num))) := by
        rw [hemb, smul_sub]; abel
      rw [hrew]
      exact (H10Box3 L hL).sub_mem (weakHelmLiftH1_sub_mem hL k hg_c)
        ((H10Box3 L hL).smul_mem c (weakHelmLiftH1_sub_mem hL k hg))
    have hz_val : h1ValLp L (weakHelmLiftH1 hL k (fun y => c * g y) hg_c -
        c • weakHelmLiftH1 hL k g hg) =
        (memLp_two_μBox3_of_continuous L continuous_const).toLp (fun _ => (0 : ℝ)) := by
      rw [map_sub, map_smul, h1ValLp_weakHelmLiftH1_eq hL hk hg_c,
        h1ValLp_weakHelmLiftH1_eq hL hk hg, Lp.ext_iff]
      filter_upwards [
        Lp.coeFn_sub
          ((memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg_c)).toLp
            (weakHelmLiftC L k (fun y => c * g y)))
          (c • (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).toLp
            (weakHelmLiftC L k g)),
        Lp.coeFn_smul c
          ((memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).toLp
            (weakHelmLiftC L k g)),
        (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg_c)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L (continuous_weakHelmLiftC hL hk hg)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L
          (continuous_const : Continuous (fun _ : R3 => (0 : ℝ)))).coeFn_toLp]
        with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, h5, hC_lin x, sub_self]
    have hz_pde : ∀ φ : H10Box3 L hL,
        ⟪h1GradLp L (weakHelmLiftH1 hL k (fun y => c * g y) hg_c -
            c • weakHelmLiftH1 hL k g hg), h1GradLp L φ.1⟫_ℝ -
        k ^ 2 * ⟪h1ValLp L (weakHelmLiftH1 hL k (fun y => c * g y) hg_c -
            c • weakHelmLiftH1 hL k g hg), h1ValLp L φ.1⟫_ℝ = 0 := by
      intro φ
      rw [map_sub, map_sub, map_smul, map_smul, inner_sub_left, inner_sub_left,
        inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      have h1 := weakHelmLiftH1_helmholtz hL hk hg_c φ
      have h2 := weakHelmLiftH1_helmholtz hL hk hg φ
      linear_combination h1 - c * h2
    have ⟨hz0, _⟩ := eq_zero_of_H10_weak_helmholtz_zero hL hk ⟨_, hdiff_mem⟩
      continuous_const hz_val hz_pde
    exact sub_eq_zero.mp hz0
  set N0 : ℝ := helmLiftC1Norm hL hk g hg
  have hN0_nn : 0 ≤ N0 := helmLiftC1Norm_nonneg hL hk g hg
  unfold helmLiftC1Norm
  refine max_le ?_ ?_
  · rw [ContinuousMap.norm_le _ (mul_nonneg hc.le hN0_nn)]
    intro x
    change |weakHelmLiftC L k (fun y => c * g y) x.1| ≤ c * N0
    rw [hC_lin x.1, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (abs_weakHelmLiftC_le_helmLiftC1Norm hL hk hg x.2) hc.le
  · rw [hH1_lin, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (norm_h1GradLp_weakHelmLiftH1_le hL hk hg) hc.le

/-- **HEADLINE THEOREM 3 (Concrete Gauge-Free 3D Witness Across the Unbounded Spectral-Gap Sequence
`k_M = halfIntWavenumber 1 M` for ALL `M ≥ 1`):**
Take the compactly supported exact gradient vector field `A_1 = ∇Φ` (`Φ(x) = x_0 * slBump3D(x)`,
vanishing identically on `∂Q_1` — hence 100% pure gauge and invisible in linear magnetic inverse
scattering!) vs `B_1 = 0` (`q_2 = p_2 = 0`, `N = 1`) on `Q_1`. For **EVERY** `M ≥ 1`:
1. `k_M = halfIntWavenumber 1 M` satisfies `IsHelmholtzSpectralGap 1 k_M` and `π ≤ k_M`, `Φ`
   vanishes on `∂Q_1`, and `A_1(0) = e_0 ≠ 0`;
2. There exists `M_A ≥ 0` bounding `‖A_1‖` on `closedBox3 1` and a nonzero rescaling
   `c * cornerSqTrace 1` (`c > 0`) of the corner-singularity trace admitting a realizable weak
   `H¹(Q_1) ∩ C(closedBox3 1)` solution solving the weak PDE with exact boundary trace AND full
   weak-`H¹` small-solution uniqueness;
3. The pure-gradient field `A_1 = ∇Φ` and the zero field `0` produce **STRICTLY DISTINCT**
   realizable weak `H¹` nonlinear Helmholtz DtN maps at every `k_M`! -/
theorem concrete_nonlinear_convection_helmholtz_witness_3D {M : ℕ} (hM : 1 ≤ M) :
    let hL : (0 : ℝ) < 1 := by norm_num
    let k : ℝ := halfIntWavenumber 1 M
    let hk : IsHelmholtzSpectralGap 1 k := isHelmholtzSpectralGap_halfIntWavenumber hL M
    let A : ℕ → R3 → R3 := fun j => if j = 1 then gaugeWitnessVec else 0
    let B_f : ℕ → R3 → R3 := fun _ _ => 0
    let q : ℕ → R3 → ℝ := fun _ _ => 0
    let hA_c : ∀ j ∈ Finset.Icc 1 1, Continuous (A j) := fun j hj => by
      have hj1 : j = 1 := by have := Finset.mem_Icc.mp hj; omega
      subst hj1; simpa [A] using continuous_gaugeWitnessVec
    let hB_c : ∀ j ∈ Finset.Icc 1 1, Continuous (B_f j) := fun _ _ => continuous_const
    let hq_c : ∀ j ∈ Finset.Icc 1 1, Continuous (q (j + 1)) := fun _ _ => continuous_const
    let hq_b : ∀ j ∈ Finset.Icc 1 1, ∀ x ∈ closedBox3 1, |q (j + 1) x| ≤ 0 := fun _ _ _ _ => by
      simp [q]
    let hcg : ContDiff ℝ 2 (cornerSqTrace 1) := (contDiff_cornerSqTrace 1).of_le (by simp)
    Real.pi / 1 ≤ k ∧
    (∀ x, (∃ d : Fin 3, 1 / 4 ≤ |x d|) → gaugeWitnessPot x = 0) ∧
    A 1 0 ≠ B_f 1 0 ∧
    ∃ (M_A : ℝ) (hMA : 0 ≤ M_A)
      (hA_b : ∀ j ∈ Finset.Icc 1 1, ∀ x ∈ closedBox3 1, ‖A j x‖ ≤ M_A)
      (hB_b : ∀ j ∈ Finset.Icc 1 1, ∀ x ∈ closedBox3 1, ‖B_f j x‖ ≤ M_A),
      (∃ (c : ℝ) (_hc : 0 < c)
          (hsm : helmLiftC1Norm hL hk (fun x => c * cornerSqTrace 1 x)
            (contDiff_const.mul hcg) ≤ convHelmRadius 1 M_A 0 1 k),
        let uH := weakConvHelmSolH1 hL hk hMA le_rfl 1 hA_c hA_b hq_c hq_b
          (contDiff_const.mul hcg) hsm
        let fS := weakConvHelmSolF hL hk hMA le_rfl 1 hA_c hA_b hq_c hq_b
          (contDiff_const.mul hcg) hsm
        (uH - embH1 1 hL (fun x => c * cornerSqTrace 1 x)
          ((contDiff_const.mul hcg).of_le (by norm_num)) ∈ H10Box3 1 hL) ∧
        (∀ φ : H10Box3 1 hL,
          ⟪h1GradLp 1 uH, h1GradLp 1 φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp 1 uH, h1ValLp 1 φ.1⟫_ℝ -
            ⟪fS, h1ValLp 1 φ.1⟫_ℝ = 0) ∧
        (∀ w : H1Box3 1, ∀ wC : R3 → ℝ, ∀ hwC : Continuous wC,
          h1ValLp 1 w = (memLp_two_μBox3_of_continuous 1 hwC).toLp wC →
          w - embH1 1 hL (fun x => c * cornerSqTrace 1 x)
            ((contDiff_const.mul hcg).of_le (by norm_num)) ∈ H10Box3 1 hL →
          (∀ x ∈ closedBox3 1,
            |wC x| ≤ 2 * helmLiftC1Norm hL hk (fun x => c * cornerSqTrace 1 x)
              (contDiff_const.mul hcg)) →
          ‖h1GradLp 1 w‖ ≤ 2 * helmLiftC1Norm hL hk (fun x => c * cornerSqTrace 1 x)
              (contDiff_const.mul hcg) →
          (∀ φ : H10Box3 1 hL,
            ⟪h1GradLp 1 w, h1GradLp 1 φ.1⟫_ℝ - k ^ 2 * ⟪h1ValLp 1 w, h1ValLp 1 φ.1⟫_ℝ +
              ⟪chDotLp 1 (chNonlinVec 1 A wC) (continuous_chNonlinVec hA_c hwC) (h1GradLp 1 w) +
                (memLp_two_μBox3_of_continuous 1 (continuous_chNonlinReact hq_c hwC)).toLp
                  (chNonlinReact 1 q wC), h1ValLp 1 φ.1⟫_ℝ = 0) →
          w = uH)) ∧
      (∃ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
          (hsm : helmLiftC1Norm hL hk g hg ≤ convHelmRadius 1 M_A 0 1 k),
        weakConvHelmDtN hL hk hMA le_rfl 1 hA_c hA_b hq_c hq_b hg hsm
            (embH1 1 hL h (hh.of_le (by norm_num))) ≠
          weakConvHelmDtN hL hk hMA le_rfl 1 hB_c hB_b hq_c hq_b hg hsm
            (embH1 1 hL h (hh.of_le (by norm_num)))) := by
  intro hL k hk A B_f q hA_c hB_c hq_c hq_b hcg
  have hk_ge : Real.pi / 1 ≤ k := by
    have h1 := halfIntWavenumber_ge_sqrt hL M
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hrt : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
    have hpi : 0 < Real.pi / 1 := by positivity
    calc Real.pi / 1 = (Real.pi / 1) * 1 := (mul_one _).symm
      _ ≤ (Real.pi / 1) * Real.sqrt (M : ℝ) := mul_le_mul_of_nonneg_left hrt hpi.le
      _ ≤ k := h1
  have hne0 : A 1 0 ≠ B_f 1 0 := by
    intro heq
    have h0 := congrArg (fun v : R3 => v 0) heq
    simp only [A, B_f, ↓reduceIte, gaugeWitnessVec_at_zero] at h0
    change (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) (0 : Fin 3) = 0 at h0
    simp at h0
  obtain ⟨C, hC⟩ := (isCompact_closedBox3 1).exists_bound_of_continuousOn
    continuous_gaugeWitnessVec.continuousOn
  set M_A : ℝ := max C 0
  have hMA : 0 ≤ M_A := le_max_right C 0
  have hA_b : ∀ j ∈ Finset.Icc 1 1, ∀ x ∈ closedBox3 1, ‖A j x‖ ≤ M_A := fun j hj x hx => by
    have hj1 : j = 1 := by have := Finset.mem_Icc.mp hj; omega
    subst hj1
    change ‖gaugeWitnessVec x‖ ≤ M_A
    exact (hC x hx).trans (le_max_left C 0)
  have hB_b : ∀ j ∈ Finset.Icc 1 1, ∀ x ∈ closedBox3 1, ‖B_f j x‖ ≤ M_A := fun _ _ _ _ => by
    simpa [B_f] using hMA
  refine ⟨hk_ge, gaugeWitnessPot_vanishes_outside, hne0, M_A, hMA, hA_b, hB_b, ?_, ?_⟩
  · -- Part 2: rescaled `cornerSqTrace 1` weak `H¹ ∩ C` realization + full weak `H¹` uniqueness!
    set N0 : ℝ := helmLiftC1Norm hL hk (cornerSqTrace 1) hcg
    have hN0_nn : 0 ≤ N0 := helmLiftC1Norm_nonneg hL hk (cornerSqTrace 1) hcg
    set c : ℝ := convHelmRadius 1 M_A 0 1 k / (N0 + 1)
    have hc_pos : 0 < c := div_pos (convHelmRadius_pos hMA le_rfl 1) (by linarith)
    have hcg_c : ContDiff ℝ 2 (fun x => c * cornerSqTrace 1 x) := contDiff_const.mul hcg
    have hsm : helmLiftC1Norm hL hk (fun x => c * cornerSqTrace 1 x) hcg_c ≤
        convHelmRadius 1 M_A 0 1 k := by
      calc helmLiftC1Norm hL hk (fun x => c * cornerSqTrace 1 x) hcg_c
          ≤ c * N0 := helmLiftC1Norm_const_mul_le hL hk hc_pos hcg
        _ ≤ c * (N0 + 1) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
        _ = convHelmRadius 1 M_A 0 1 k := by dsimp only [c]; exact div_mul_cancel₀ _ (by linarith)
    refine ⟨c, hc_pos, hsm,
      weakConvHelmSolH1_sub_mem hL hk hMA le_rfl 1 hA_c hA_b hq_c hq_b hcg_c hsm,
      weakConvHelmSolH1_weak_pde hL hk hMA le_rfl 1 hA_c hA_b hq_c hq_b hcg_c hsm,
      fun w wC hwC hw_val hw_tr hw_b hw_g hw_pde =>
        weakConvHelmSolH1_unique_of_weak_pde hL hk hMA le_rfl 1 hA_c hA_b hq_c hq_b hcg_c hsm
          hwC hw_val hw_tr hw_b hw_g hw_pde⟩
  · -- Part 3: DtN separation by contradiction from Headline Theorem 2!
    by_contra hno
    push Not at hno
    have huniq := nonlinear_convection_helmholtz_uniqueness_3D hL hk hk_ge hMA le_rfl 1
      hA_c hA_b hB_c hB_b hq_c hq_b hq_c hq_b hno 1 (by simp)
    have h0_mem : (0 : R3) ∈ closedBox3 1 :=
      ⟨0, fun _ _ => ⟨by norm_num, by norm_num⟩, by
        ext d; rw [← sl_inner_b3 d, boxCoordEquiv_inner]; simp⟩
    exact hne0 (huniq.1 0 h0_mem)

end HeadlineTheoremsConvHelm3D

end MathlibExt.Analysis.Scattering.NonlinearConvectionHelmholtzIncreasingStability3D
