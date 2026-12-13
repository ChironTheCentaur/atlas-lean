/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Lyapunov's indirect method: instability

Proves the instability half of Lyapunov's indirect method (Khalil, *Nonlinear Systems*, 3rd ed.,
2002, Theorem 4.7): if `f : (ι → ℝ) → (ι → ℝ)` is `C¹` with `f x⋆ = 0` and its Jacobian matrix
`A` at `x⋆` has an eigenvalue with positive real part, then `x⋆` is unstable — there exists
`ε > 0` such that arbitrarily close to `x⋆` there are initial points from which a solution segment
of `x' = f(x)` on some `[0, T]` (`T ≥ 0`) reaches `‖x T - x⋆‖ ≥ ε`.

## Proof outline
1. **Spectral shift and invariant splitting** (`exists_hyperbolic_splitting`): pick `γ > 0`
   strictly below the smallest positive real part among eigenvalues of `A_ℂ`, so `B_ℂ = A_ℂ - γ I`
   is hyperbolic and still has an eigenvalue with positive real part. Split `ℂ^ι = V₊ ⊕ V₋` via
   `Module.End.iSup_maxGenEigenspace_eq_top` and `Module.End.independent_maxGenEigenspace`, with
   `B_ℂ`-commuting projections `P₊`, `P₋`, exponential decay bounds on `V₊` (backward) and `V₋`
   (forward), and a nonzero real vector `y₀ ∈ ℝ^ι` whose complexification lies in `V₊`.
2. **Lyapunov–Chetaev quadratic form** (`exists_lyapunov_chetaev_form`): define the symmetric
   `ℝ`-bilinear forms `B_±(u, w) = ∫_{Ioi 0} Re ⟨exp(∓t B_ℂ) P_± u, exp(∓t B_ℂ) P_± w⟩ dt` and
   `V(y) = B₊(ι_ℂ y, ι_ℂ y) - B₋(ι_ℂ y, ι_ℂ y)`. Improper FTC yields
   `DV(y)[A y] = 2 γ V(y) + ‖P₊(ι_ℂ y)‖₂² + ‖P₋(ι_ℂ y)‖₂²`, `V(y₀) > 0`, and `V'(y) ≥ 2 γ V(y)`
   along any trajectory with sufficiently small relative nonlinear remainder.
3. **Global Picard–Lindelöf via coordinate clamping** (`exists_unstable_of_hasFDerivAt`): clamping
   `x - x⋆` coordinatewise to `[-2 ε, 2 ε]` gives a globally bounded, globally Lipschitz vector
   field `f̃` agreeing with `f` on `closedBall x⋆ (2 ε)`. One call to
   `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀` on `[-1, T_max + 1]` yields a
   solution starting near `x⋆` along `y₀`; exponential growth of `V` forces exit from `ball x⋆ ε`
   before `T_max`, and taking the first exit time `T` keeps `[0, T]` inside `closedBall x⋆ ε`.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.LinearizedInstabilityWanted

open Filter Real Set Metric MeasureTheory
open scoped Topology Matrix NNReal

/-! ### Part 1: Exponential decay on generalized eigenspaces -/

private lemma polynomial_exp_bound (α r t : ℝ) (k : ℕ) (hr : r + α < 0) (ht : 0 ≤ t) :
    t ^ k / (k.factorial : ℝ) * Real.exp (r * t) ≤
      ((-(r + α)) ^ k)⁻¹ * Real.exp (-(α * t)) := by
  let b := -(r + α)
  have hb : 0 < b := by dsimp [b]; linarith
  have hpow : t ^ k / (k.factorial : ℝ) ≤ Real.exp (b * t) / b ^ k := by
    apply (le_div_iff₀ (pow_pos hb k)).mpr
    calc
      t ^ k / (k.factorial : ℝ) * b ^ k = (b * t) ^ k / (k.factorial : ℝ) := by
        rw [mul_pow]; ring_nf
      _ ≤ Real.exp (b * t) :=
        Real.pow_div_factorial_le_exp (b * t) (mul_nonneg hb.le ht) k
  calc
    t ^ k / (k.factorial : ℝ) * Real.exp (r * t) ≤
        (Real.exp (b * t) / b ^ k) * Real.exp (r * t) := by gcongr
    _ = (b ^ k)⁻¹ * Real.exp (-(α * t)) := by
      rw [div_eq_mul_inv, mul_right_comm, ← Real.exp_add, mul_comm]
      congr 1; dsimp [b]; ring_nf

private lemma exp_apply_of_pow_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (N : E →L[ℂ] E) (v : E) (n : ℕ)
    (hn : (N ^ n) v = 0) (t : ℝ) :
    (NormedSpace.exp (t • N)) v =
      ∑ k ∈ Finset.range n, ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (N ^ k) v := by
  have hzero (k : ℕ) (hk : n ≤ k) : (N ^ k) v = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, pow_add, mul_apply_eq_comp, hn, map_zero]
  have hsum : (NormedSpace.exp (t • N)) v =
      ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • ((t • N) ^ k) v := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (ContinuousLinearMap.apply ℂ E v).map_tsum
      (NormedSpace.expSeries_summable' (t • N))
  rw [hsum, tsum_eq_sum (s := Finset.range n)]
  · apply Finset.sum_congr rfl
    intro k _
    simp only [smul_pow, smul_apply]
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    simp [div_eq_mul_inv, mul_comm]
  · intro k hk
    have hk' : n ≤ k := by simpa using hk
    simp [smul_pow, hzero k hk']

private lemma exp_apply_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : E →L[ℂ] E) (μ : ℂ) (v : E) (n : ℕ)
    (hn : ((f - μ • 1) ^ n) v = 0) (t : ℝ) :
    (NormedSpace.exp (t • f)) v = Complex.exp ((t : ℂ) * μ) •
      ∑ k ∈ Finset.range n, ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) •
        ((f - μ • 1) ^ k) v := by
  have hsplit : t • f =
      algebraMap ℂ (E →L[ℂ] E) ((t : ℂ) * μ) + t • (f - μ • 1) := by
    simp only [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, smul_sub, smul_smul]
    module
  have hscalar (z : ℂ) : NormedSpace.exp (algebraMap ℂ (E →L[ℂ] E) z) =
      Complex.exp z • (1 : E →L[ℂ] E) := by
    rw [← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
      Algebra.algebraMap_eq_smul_one]
  let := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  rw [hsplit, NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_left _ _),
    hscalar, mul_apply_eq_comp]
  change Complex.exp ((t : ℂ) * μ) • (NormedSpace.exp (t • (f - μ • 1))) v = _
  rw [exp_apply_of_pow_eq_zero (f - μ • 1) v n hn t]

private lemma gen_vector_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : E →L[ℂ] E) (μ : ℂ) (v : E) (n : ℕ)
    (hn : ((f - μ • 1) ^ n) v = 0) (α : ℝ) (hα : μ.re + α < 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t →
      ‖(NormedSpace.exp (t • f)) v‖ ≤ M * Real.exp (-(α * t)) := by
  let M := ∑ k ∈ Finset.range n, ((-(μ.re + α)) ^ k)⁻¹ * ‖((f - μ • 1) ^ k) v‖
  have hb : 0 < -(μ.re + α) := neg_pos.mpr hα
  refine ⟨M, Finset.sum_nonneg (fun k _ => by positivity), fun t ht => ?_⟩
  rw [exp_apply_gen f μ v n hn t, norm_smul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    Real.exp (t * μ.re) *
        ‖∑ k ∈ Finset.range n, ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) •
          ((f - μ • 1) ^ k) v‖ ≤
        Real.exp (t * μ.re) * ∑ k ∈ Finset.range n,
          ‖((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • ((f - μ • 1) ^ k) v‖ := by
      gcongr; exact norm_sum_le _ _
    _ = ∑ k ∈ Finset.range n,
        (t ^ k / (k.factorial : ℝ) * Real.exp (μ.re * t)) *
          ‖((f - μ • 1) ^ k) v‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        mul_comm t μ.re]
      ring_nf
    _ ≤ M * Real.exp (-(α * t)) := by
      dsimp [M]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_right_comm _ _ (Real.exp _)]
      exact mul_le_mul_of_nonneg_right (polynomial_exp_bound α μ.re t k hα ht) (norm_nonneg _)

/-- Every vector in `⨆_{μ.re + α < 0} maxGenEigenspace f μ` decays at rate `exp(-α t)`. -/
private lemma stable_subspace_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : E →L[ℂ] E) (α : ℝ) :
    ∀ v ∈ (⨆ (μ : {z : ℂ // z.re + α < 0}), Module.End.maxGenEigenspace f.toLinearMap μ.1),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t →
        ‖(NormedSpace.exp (t • f)) v‖ ≤ M * Real.exp (-(α * t)) := by
  let S : Submodule ℂ E :=
    { carrier := {v | ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t →
        ‖(NormedSpace.exp (t • f)) v‖ ≤ M * Real.exp (-(α * t))}
      zero_mem' := ⟨0, le_rfl, by simp⟩
      add_mem' := by
        rintro v w ⟨M, hM, hv⟩ ⟨N, hN, hw⟩
        refine ⟨M + N, add_nonneg hM hN, fun t ht => ?_⟩
        calc ‖(NormedSpace.exp (t • f)) (v + w)‖
            ≤ ‖(NormedSpace.exp (t • f)) v‖ + ‖(NormedSpace.exp (t • f)) w‖ := by
              rw [map_add]; exact norm_add_le _ _
          _ ≤ (M + N) * Real.exp (-(α * t)) := by linarith [hv t ht, hw t ht]
      smul_mem' := by
        rintro c v ⟨M, hM, hv⟩
        refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg _) hM, fun t ht => ?_⟩
        rw [map_smul, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hv t ht) (norm_nonneg _) }
  have hle : (⨆ (μ : {z : ℂ // z.re + α < 0}),
      Module.End.maxGenEigenspace f.toLinearMap μ.1) ≤ S := by
    refine iSup_le fun μ v hv => ?_
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace f.toLinearMap μ.1 v).mp hv
    have hn' : ((f - μ.1 • 1) ^ n) v = 0 := by
      change ((f - μ.1 • 1) ^ n).toLinearMap v = 0
      simp only [ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.toLinearMap_sub,
        ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_one]
      exact hn
    exact gen_vector_bound f μ.1 v n hn' α μ.2
  exact fun v hv => hle hv

/-! ### Part 2: Real inner product, matrix exponential derivative, and clamping -/

/-- Real part of the standard Hermitian inner product on `ι → ℂ`. -/
private def reInner {ι : Type*} [Fintype ι] (u w : ι → ℂ) : ℝ :=
  ∑ i : ι, (u i * star (w i)).re

private lemma reInner_symm {ι : Type*} [Fintype ι] (u w : ι → ℂ) :
    reInner u w = reInner w u := by
  simp only [reInner, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma reInner_add_left {ι : Type*} [Fintype ι] (u₁ u₂ w : ι → ℂ) :
    reInner (u₁ + u₂) w = reInner u₁ w + reInner u₂ w := by
  simp only [reInner, Pi.add_apply, add_mul, Complex.add_re, Finset.sum_add_distrib]

private lemma reInner_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (u w : ι → ℂ) :
    reInner (c • u) w = c * reInner u w := by
  simp only [reInner, Pi.smul_apply, Complex.real_smul, mul_assoc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum]

private lemma reInner_self {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    reInner u u = ∑ i : ι, ‖u i‖ ^ 2 := by
  simp only [reInner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma abs_reInner_le {ι : Type*} [Fintype ι] (u w : ι → ℂ) :
    |reInner u w| ≤ (Fintype.card ι : ℝ) * ‖u‖ * ‖w‖ := by
  calc |∑ i : ι, (u i * star (w i)).re|
      ≤ ∑ i : ι, |(u i * star (w i)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ‖u‖ * ‖w‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc |(u i * star (w i)).re|
            ≤ ‖u i * star (w i)‖ := Complex.abs_re_le_norm _
          _ = ‖u i‖ * ‖w i‖ := by rw [norm_mul, norm_star]
          _ ≤ ‖u‖ * ‖w‖ := mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm w i)
              (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card ι : ℝ) * ‖u‖ * ‖w‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private lemma hasDerivAt_reInner {ι : Type*} [Fintype ι] {a b : ℝ → ι → ℂ} {a' b' : ι → ℂ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => reInner (a s) (b s))
      (reInner a' (b t) + reInner (a t) b') t := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s => (a s i * star (b s i)).re)
        ((a' i * star (b t i)).re + (a t i * star (b' i)).re) t := by
    intro i _
    have hai : HasDerivAt (fun s => a s i) (a' i) t := hasDerivAt_pi.mp ha i
    have hbi : HasDerivAt (fun s => b s i) (b' i) t := hasDerivAt_pi.mp hb i
    have hbi_star : HasDerivAt (fun s => star (b s i)) (star (b' i)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hbi
    have hmul : HasDerivAt (fun s => a s i * star (b s i))
        (a' i * star (b t i) + a t i * star (b' i)) t := hai.mul hbi_star
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmul
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.add_re] using hre
  have hsum := HasDerivAt.fun_sum hterm
  simpa only [reInner, Finset.sum_add_distrib] using hsum

/-- Derivative of `t ↦ NormedSpace.exp (t • f) v` for a continuous linear operator `f`. -/
private lemma hasDerivAt_exp_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : E →L[ℂ] E) (v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • f)) v)
      ((NormedSpace.exp (t • f)) (f v)) t := by
  have he : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • f))
      (NormedSpace.exp (t • f) * f) t :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) f t
  let ev : (E →L[ℂ] E) →L[ℝ] E :=
    (ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ
  simpa only [ev, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.apply_apply, mul_apply_eq_comp] using
    ev.hasFDerivAt.comp_hasDerivAt t he

/-- Coordinate-wise clamping to `[-R, R]` is `1`-Lipschitz in the sup norm. -/
private def clampSup {ι : Type*} (R : ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun i => max (-R) (min R (v i))

private lemma clampSup_lipschitz {ι : Type*} [Fintype ι] (R : ℝ) :
    LipschitzWith 1 (clampSup (ι := ι) R) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  rw [Real.dist_eq]
  have hmin : |min R (v i) - min R (w i)| ≤ |v i - w i| := by
    rw [abs_le]
    rcases le_total R (v i) with hv | hv <;> rcases le_total R (w i) with hw | hw <;>
      simp only [min_eq_left, min_eq_right, hv, hw] <;>
      constructor <;> linarith [le_abs_self (v i - w i), neg_abs_le (v i - w i)]
  have hmax : |max (-R) (min R (v i)) - max (-R) (min R (w i))| ≤
      |min R (v i) - min R (w i)| := by
    rw [abs_le]
    rcases le_total (-R) (min R (v i)) with hv | hv <;>
      rcases le_total (-R) (min R (w i)) with hw | hw <;>
      simp only [max_eq_left, max_eq_right, hv, hw] <;>
      constructor <;> linarith [le_abs_self (min R (v i) - min R (w i)),
        neg_abs_le (min R (v i) - min R (w i))]
  exact (hmax.trans hmin).trans (by simpa [Real.dist_eq] using dist_le_pi_dist v w i)

private lemma clampSup_mem_closedBall {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 ≤ R)
    (v : ι → ℝ) : clampSup R v ∈ closedBall (0 : ι → ℝ) R := by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · exact le_max_left (-R) _
  · exact max_le (by linarith) (min_le_left R _)

private lemma clampSup_eq_self {ι : Type*} [Fintype ι] {R : ℝ} {v : ι → ℝ}
    (hv : v ∈ closedBall (0 : ι → ℝ) R) : clampSup R v = v := by
  rw [mem_closedBall, dist_zero_right] at hv
  funext i
  have h1 : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
  have hi : |v i| ≤ R := h1.trans hv
  rcases abs_le.1 hi with ⟨hlo, hhi⟩
  simp [clampSup, min_eq_right hhi, max_eq_right hlo]

/-- Embed a real vector into `ι → ℂ` coordinatewise. -/
private def toC {ι : Type*} (y : ι → ℝ) : ι → ℂ := fun i => (y i : ℂ)

private lemma toC_norm {ι : Type*} [Fintype ι] (y : ι → ℝ) : ‖toC y‖ = ‖y‖ := by
  simp only [Pi.norm_def, toC, Complex.nnNorm_real]

private lemma toC_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (y : ι → ℝ) :
    toC (A *ᵥ y) = (A.map (algebraMap ℝ ℂ)) *ᵥ toC y := by
  ext i
  simp only [toC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
    Complex.ofReal_mul]
  rfl

/-! ### Part 3: Hyperbolic spectral splitting of `A_ℂ - γ I` -/

private lemma exists_hyperbolic_splitting {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re) :
    ∃ (γ α Mp Mm : ℝ) (Pp Pm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (y₀ : ι → ℝ),
      0 < γ ∧ 0 < α ∧ 0 < Mp ∧ 0 < Mm ∧ y₀ ≠ 0 ∧
      let LB : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
        LinearMap.toContinuousLinearMap (A.map (algebraMap ℝ ℂ)).toLin' - (γ : ℂ) • 1
      (∀ z, Pp z + Pm z = z) ∧
      (∀ z, Pp (LB z) = LB (Pp z)) ∧
      (∀ z, Pm (LB z) = LB (Pm z)) ∧
      (∀ t ≥ 0, ∀ z, ‖(NormedSpace.exp (t • (-LB))) (Pp z)‖ ≤ Mp * Real.exp (-(α * t)) * ‖z‖) ∧
      (∀ t ≥ 0, ∀ z, ‖(NormedSpace.exp (t • LB)) (Pm z)‖ ≤ Mm * Real.exp (-(α * t)) * ‖z‖) ∧
      Pp (toC y₀) = toC y₀ ∧ Pm (toC y₀) = 0 := by
  classical
  let Ac : Matrix ι ι ℂ := A.map (algebraMap ℝ ℂ)
  let LA : (ι → ℂ) →L[ℂ] (ι → ℂ) := LinearMap.toContinuousLinearMap Ac.toLin'
  have hspec_eq : spectrum ℂ LA.toLinearMap = spectrum ℂ Ac := by
    change spectrum ℂ Ac.toLin' = spectrum ℂ Ac
    exact Matrix.spectrum_toLin' Ac
  obtain ⟨μ₀, hμ₀_spec, hμ₀_pos⟩ := hA
  let sA : Finset ℂ := (Module.End.finite_spectrum LA.toLinearMap).toFinset
  let sPos : Finset ℝ := (sA.filter (fun z => 0 < z.re)).image Complex.re
  have hsPos_ne : sPos.Nonempty :=
    ⟨μ₀.re, Finset.mem_image.2 ⟨μ₀, Finset.mem_filter.2
      ⟨(Module.End.finite_spectrum LA.toLinearMap).mem_toFinset.2 (hspec_eq.symm ▸ hμ₀_spec),
       hμ₀_pos⟩, rfl⟩⟩
  let γ : ℝ := sPos.min' hsPos_ne / 2
  have hγ_pos : 0 < γ := by
    have hmem := Finset.min'_mem sPos hsPos_ne
    obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 hmem
    have hz_pos : 0 < z.re := (Finset.mem_filter.1 hz).2
    dsimp only [γ]; linarith
  have hγ_lt : ∀ μ ∈ spectrum ℂ LA.toLinearMap, 0 < μ.re → γ < μ.re := by
    intro μ hμ hpos
    have hmem : μ.re ∈ sPos := Finset.mem_image.2 ⟨μ, Finset.mem_filter.2
      ⟨(Module.End.finite_spectrum LA.toLinearMap).mem_toFinset.2 hμ, hpos⟩, rfl⟩
    have hmin : sPos.min' hsPos_ne ≤ μ.re := Finset.min'_le sPos μ.re hmem
    dsimp only [γ]; linarith
  let LB : (ι → ℂ) →L[ℂ] (ι → ℂ) := LA - (γ : ℂ) • (1 : (ι → ℂ) →L[ℂ] (ι → ℂ))
  have hLB_spec : ∀ μ ∈ spectrum ℂ LB.toLinearMap, μ + (γ : ℂ) ∈ spectrum ℂ LA.toLinearMap := by
    intro μ hμ
    have heig : Module.End.HasEigenvalue LB.toLinearMap μ :=
      Module.End.hasEigenvalue_iff_mem_spectrum.2 hμ
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hv_eq : LA v = (μ + (γ : ℂ)) • v := by
      have h1 : LB v = μ • v := hv.apply_eq_smul
      simp only [LB, sub_apply, smul_apply, one_apply_eq_self] at h1
      rw [add_smul]; exact eq_add_of_sub_eq h1
    exact Module.End.hasEigenvalue_iff_mem_spectrum.1
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨by simpa [Module.End.mem_eigenspace_iff] using hv_eq, hv.2⟩)
  have hLB_hyp : ∀ μ ∈ spectrum ℂ LB.toLinearMap, γ ≤ |μ.re| := by
    intro μ hμ
    have hμ' := hLB_spec μ hμ
    by_cases hpos : 0 < (μ + (γ : ℂ)).re
    · have hmin : 2 * γ ≤ (μ + (γ : ℂ)).re := by
        have hmem : (μ + (γ : ℂ)).re ∈ sPos := Finset.mem_image.2 ⟨μ + (γ : ℂ),
          Finset.mem_filter.2 ⟨(Module.End.finite_spectrum LA.toLinearMap).mem_toFinset.2 hμ',
            hpos⟩, rfl⟩
        have hle := Finset.min'_le sPos _ hmem
        dsimp only [γ]; linarith
      simp only [Complex.add_re, Complex.ofReal_re] at hmin
      exact le_trans (by linarith) (le_abs_self μ.re)
    · simp only [Complex.add_re, Complex.ofReal_re, not_lt] at hpos
      exact le_trans (by linarith) (neg_le_abs μ.re)
  let α : ℝ := γ / 2
  have hα_pos : 0 < α := half_pos hγ_pos
  let Vp : Submodule ℂ (ι → ℂ) :=
    ⨆ (μ : {z : ℂ // 0 < z.re}), Module.End.maxGenEigenspace LB.toLinearMap μ.1
  let Vm : Submodule ℂ (ι → ℂ) :=
    ⨆ (μ : {z : ℂ // z.re < 0}), Module.End.maxGenEigenspace LB.toLinearMap μ.1
  have hsup : Vp ⊔ Vm = ⊤ := by
    apply top_unique
    rw [← Module.End.iSup_maxGenEigenspace_eq_top LB.toLinearMap]
    refine iSup_le fun μ v hv => ?_
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · have hgen : Module.End.HasUnifEigenvalue LB.toLinearMap μ ⊤ := fun hbot =>
        hv0 (by simpa [hbot] using hv)
      have hμ : μ ∈ spectrum ℂ LB.toLinearMap :=
        Module.End.hasEigenvalue_iff_mem_spectrum.1
          (Module.End.HasUnifEigenvalue.lt zero_lt_one hgen)
      have hgap := hLB_hyp μ hμ
      rcases lt_or_gt_of_ne (show μ.re ≠ 0 by intro h0; rw [h0, abs_zero] at hgap; linarith) with
        hneg | hpos
      · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨μ, hneg⟩ hv)
      · exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨μ, hpos⟩ hv)
  have hdisj : Disjoint Vp Vm := by
    have hind := Module.End.independent_maxGenEigenspace LB.toLinearMap
    have hVp_eq : Vp = ⨆ μ ∈ {z : ℂ | 0 < z.re}, Module.End.maxGenEigenspace LB.toLinearMap μ := by
      simp only [Vp, iSup_subtype, Set.mem_ofPred_eq]
    have hVm_eq : Vm = ⨆ μ ∈ {z : ℂ | z.re < 0}, Module.End.maxGenEigenspace LB.toLinearMap μ := by
      simp only [Vm, iSup_subtype, Set.mem_ofPred_eq]
    rw [hVp_eq, hVm_eq]
    exact hind.disjoint_biSup_biSup (Set.disjoint_left.2 fun z hz1 hz2 => by
      simp only [Set.mem_ofPred_eq] at hz1 hz2; linarith)
  have hcompl : IsCompl Vp Vm := ⟨hdisj, codisjoint_iff.2 hsup⟩
  let Pp : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := Vp.subtype.comp (Vp.projectionOnto Vm hcompl)
  let Pm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := LinearMap.id - Pp
  have hPp_mem : ∀ z, Pp z ∈ Vp := fun z => (Vp.projectionOnto Vm hcompl z).2
  have hPp_of_mem : ∀ z ∈ Vp, Pp z = z := by
    intro z hz
    have h1 := Submodule.projectionOnto_apply_left (p := Vp) (q := Vm) hcompl ⟨z, hz⟩
    change (Vp.projectionOnto Vm hcompl z : ι → ℂ) = z
    exact congrArg Subtype.val h1
  have hPp_of_mem_Vm : ∀ z ∈ Vm, Pp z = 0 := by
    intro z hz
    have h1 := Submodule.projectionOnto_apply_right (p := Vp) (q := Vm) hcompl ⟨z, hz⟩
    change (Vp.projectionOnto Vm hcompl z : ι → ℂ) = 0
    exact congrArg Subtype.val h1
  have hPm_mem : ∀ z, Pm z ∈ Vm := by
    intro z
    obtain ⟨vp, hvp, vm, hvm, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top (x := z))
    have hpp : Pp (vp + vm) = vp := by
      rw [map_add, hPp_of_mem vp hvp, hPp_of_mem_Vm vm hvm, add_zero]
    simp only [Pm, LinearMap.sub_apply, LinearMap.id_apply, hpp, add_sub_cancel_left]
    exact hvm
  have hPp_add_Pm : ∀ z, Pp z + Pm z = z := fun z => by simp [Pm]
  have hPm_of_mem_Vp : ∀ z ∈ Vp, Pm z = 0 := fun z hz => by simp [Pm, hPp_of_mem z hz]
  have hgen_inv : ∀ μ : ℂ, ∀ v ∈ Module.End.maxGenEigenspace LB.toLinearMap μ,
      LB v ∈ Module.End.maxGenEigenspace LB.toLinearMap μ := by
    intro μ v hv
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace LB.toLinearMap μ v).1 hv
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨n, ?_⟩
    have hcomm : Commute (LB.toLinearMap - μ • (1 : Module.End ℂ (ι → ℂ))) LB.toLinearMap := by
      simp [Commute, SemiconjBy, sub_mul, mul_sub]
    have hcomm_pow := hcomm.pow_left n
    change (((LB.toLinearMap - μ • (1 : Module.End ℂ (ι → ℂ))) ^ n) * LB.toLinearMap) v = 0
    rw [hcomm_pow.eq, mul_apply_eq_comp, hn, map_zero]
  have hVp_inv : ∀ v ∈ Vp, LB v ∈ Vp := fun v hv =>
    (iSup_le fun μ w hw => Submodule.mem_iSup_of_mem μ (hgen_inv μ.1 w hw) :
      Vp ≤ Vp.comap LB.toLinearMap) hv
  have hVm_inv : ∀ v ∈ Vm, LB v ∈ Vm := fun v hv =>
    (iSup_le fun μ w hw => Submodule.mem_iSup_of_mem μ (hgen_inv μ.1 w hw) :
      Vm ≤ Vm.comap LB.toLinearMap) hv
  have hPp_comm : ∀ z, Pp (LB z) = LB (Pp z) := by
    intro z
    have h1 : LB z = LB (Pp z) + LB (Pm z) := by rw [← map_add, hPp_add_Pm]
    rw [h1, map_add, hPp_of_mem _ (hVp_inv _ (hPp_mem z)),
      hPp_of_mem_Vm _ (hVm_inv _ (hPm_mem z)), add_zero]
  have hPm_comm : ∀ z, Pm (LB z) = LB (Pm z) := fun z => by
    simp only [Pm, LinearMap.sub_apply, LinearMap.id_apply, hPp_comm, map_sub]
  -- Decay bounds on `Vm` (for `LB`) and `Vp` (for `-LB`).
  have hVm_le_stable :
      Vm ≤ ⨆ (μ : {z : ℂ // z.re + α < 0}), Module.End.maxGenEigenspace LB.toLinearMap μ.1 := by
    refine iSup_le fun μ v hv => ?_
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · have hgen : Module.End.HasUnifEigenvalue LB.toLinearMap μ.1 ⊤ := fun hbot =>
        hv0 (by simpa [hbot] using hv)
      have hμ : μ.1 ∈ spectrum ℂ LB.toLinearMap :=
        Module.End.hasEigenvalue_iff_mem_spectrum.1
          (Module.End.HasUnifEigenvalue.lt zero_lt_one hgen)
      have hgap := hLB_hyp μ.1 hμ
      rw [abs_of_neg μ.2] at hgap
      exact Submodule.mem_iSup_of_mem ⟨μ.1, by dsimp only [α]; linarith⟩ hv
  have hVp_le_stable :
      Vp ≤ ⨆ (μ : {z : ℂ // z.re + α < 0}),
        Module.End.maxGenEigenspace (-LB).toLinearMap μ.1 := by
    refine iSup_le fun μ v hv => ?_
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · have hgen : Module.End.HasUnifEigenvalue LB.toLinearMap μ.1 ⊤ := fun hbot =>
        hv0 (by simpa [hbot] using hv)
      have hμ : μ.1 ∈ spectrum ℂ LB.toLinearMap :=
        Module.End.hasEigenvalue_iff_mem_spectrum.1
          (Module.End.HasUnifEigenvalue.lt zero_lt_one hgen)
      have hgap := hLB_hyp μ.1 hμ
      rw [abs_of_pos μ.2] at hgap
      obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace LB.toLinearMap μ.1 v).1 hv
      have hneg_mem : v ∈ Module.End.maxGenEigenspace (-LB).toLinearMap (-μ.1) := by
        rw [Module.End.mem_maxGenEigenspace]
        refine ⟨n, ?_⟩
        have heq : (-LB).toLinearMap - (-μ.1) • (1 : Module.End ℂ (ι → ℂ)) =
            -(LB.toLinearMap - μ.1 • (1 : Module.End ℂ (ι → ℂ))) := by
          ext w; simp [sub_eq_add_neg, add_comm]
        rw [heq]
        have hneg_pow : ∀ (T : Module.End ℂ (ι → ℂ)) (k : ℕ) (w : ι → ℂ),
            ((-T) ^ k) w = (-1 : ℂ) ^ k • (T ^ k) w := by
          intro T k
          induction k with
          | zero => intro w; simp
          | succ k ih =>
            intro w
            rw [pow_succ (-T), pow_succ T, mul_apply_eq_comp, mul_apply_eq_comp, ih,
              LinearMap.neg_apply, map_neg, pow_succ (-1 : ℂ), mul_smul, neg_one_smul, smul_neg]
        rw [hneg_pow, hn, smul_zero]
      exact Submodule.mem_iSup_of_mem
        ⟨-μ.1, by simp only [Complex.neg_re]; dsimp only [α]; linarith⟩ hneg_mem
  choose Cp hCp_nn hCp_bound using fun j : ι =>
    stable_subspace_decay (-LB) α (Pp (Pi.single j 1)) (hVp_le_stable (hPp_mem _))
  choose Cm hCm_nn hCm_bound using fun j : ι =>
    stable_subspace_decay LB α (Pm (Pi.single j 1)) (hVm_le_stable (hPm_mem _))
  let Mp : ℝ := (∑ j : ι, Cp j) + 1
  let Mm : ℝ := (∑ j : ι, Cm j) + 1
  have hMp_pos : 0 < Mp := by
    have : 0 ≤ ∑ j : ι, Cp j := Finset.sum_nonneg fun j _ => hCp_nn j
    dsimp only [Mp]; linarith
  have hMm_pos : 0 < Mm := by
    have : 0 ≤ ∑ j : ι, Cm j := Finset.sum_nonneg fun j _ => hCm_nn j
    dsimp only [Mm]; linarith
  have hexp_p_bound : ∀ t ≥ 0, ∀ z : ι → ℂ,
      ‖(NormedSpace.exp (t • (-LB))) (Pp z)‖ ≤ Mp * Real.exp (-(α * t)) * ‖z‖ := by
    intro t ht z
    have hz_exp : z = ∑ j : ι, z j • Pi.single j (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hmap : (NormedSpace.exp (t • (-LB))) (Pp z) =
        ∑ j : ι, z j • (NormedSpace.exp (t • (-LB))) (Pp (Pi.single j 1)) := by
      conv_lhs => rw [hz_exp]
      simp [map_sum, map_smul]
    rw [hmap]
    calc ‖∑ j : ι, z j • (NormedSpace.exp (t • (-LB))) (Pp (Pi.single j 1))‖
        ≤ ∑ j : ι, ‖z j • (NormedSpace.exp (t • (-LB))) (Pp (Pi.single j 1))‖ := norm_sum_le _ _
      _ ≤ ∑ j : ι, ‖z‖ * (Cp j * Real.exp (-(α * t))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul]
          exact mul_le_mul (norm_le_pi_norm z j) (hCp_bound j t ht) (norm_nonneg _) (norm_nonneg _)
      _ = (∑ j : ι, Cp j) * Real.exp (-(α * t)) * ‖z‖ := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ Mp * Real.exp (-(α * t)) * ‖z‖ := by
          have hnn : 0 ≤ Real.exp (-(α * t)) * ‖z‖ := by positivity
          dsimp only [Mp]; nlinarith
  have hexp_m_bound : ∀ t ≥ 0, ∀ z : ι → ℂ,
      ‖(NormedSpace.exp (t • LB)) (Pm z)‖ ≤ Mm * Real.exp (-(α * t)) * ‖z‖ := by
    intro t ht z
    have hz_exp : z = ∑ j : ι, z j • Pi.single j (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hmap : (NormedSpace.exp (t • LB)) (Pm z) =
        ∑ j : ι, z j • (NormedSpace.exp (t • LB)) (Pm (Pi.single j 1)) := by
      conv_lhs => rw [hz_exp]
      simp [map_sum, map_smul]
    rw [hmap]
    calc ‖∑ j : ι, z j • (NormedSpace.exp (t • LB)) (Pm (Pi.single j 1))‖
        ≤ ∑ j : ι, ‖z j • (NormedSpace.exp (t • LB)) (Pm (Pi.single j 1))‖ := norm_sum_le _ _
      _ ≤ ∑ j : ι, ‖z‖ * (Cm j * Real.exp (-(α * t))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul]
          exact mul_le_mul (norm_le_pi_norm z j) (hCm_bound j t ht) (norm_nonneg _) (norm_nonneg _)
      _ = (∑ j : ι, Cm j) * Real.exp (-(α * t)) * ‖z‖ := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ Mm * Real.exp (-(α * t)) * ‖z‖ := by
          have hnn : 0 ≤ Real.exp (-(α * t)) * ‖z‖ := by positivity
          dsimp only [Mm]; nlinarith
  -- Construct a nonzero real vector `y₀` with `toC y₀ ∈ Vp`.
  obtain ⟨w₀, hw₀⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.2
    (hspec_eq.symm ▸ hμ₀_spec)).exists_hasEigenvector
  have hw₀_eq : LA w₀ = μ₀ • w₀ := hw₀.apply_eq_smul
  have hw₀_Vp : w₀ ∈ Vp := by
    have hμ₀_shift : 0 < (μ₀ - (γ : ℂ)).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith [hγ_lt μ₀ (hspec_eq.symm ▸ hμ₀_spec) hμ₀_pos]
    refine Submodule.mem_iSup_of_mem ⟨μ₀ - (γ : ℂ), hμ₀_shift⟩ ?_
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    simp only [pow_one, LinearMap.sub_apply, ContinuousLinearMap.coe_coe, LB,
      sub_apply, smul_apply, one_apply_eq_self, LinearMap.smul_apply, hw₀_eq, sub_smul]
    abel
  let w₀_conj : ι → ℂ := fun i => star (w₀ i)
  have hw₀_conj_eq : LA w₀_conj = star μ₀ • w₀_conj := by
    ext i
    have hi := congrArg (fun v : ι → ℂ => star (v i)) hw₀_eq
    have hre : ∀ r : ℝ, starRingEnd ℂ (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ r :=
      fun r => Complex.conj_ofReal r
    simp only [LA, Ac, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, w₀_conj, map_sum, map_mul,
      Complex.star_def, hre] at hi ⊢
    exact hi
  have hw₀_conj_Vp : w₀_conj ∈ Vp := by
    have hμ₀_shift : 0 < (star μ₀ - (γ : ℂ)).re := by
      simp only [Complex.sub_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re]
      linarith [hγ_lt μ₀ (hspec_eq.symm ▸ hμ₀_spec) hμ₀_pos]
    refine Submodule.mem_iSup_of_mem ⟨star μ₀ - (γ : ℂ), hμ₀_shift⟩ ?_
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    simp only [pow_one, LinearMap.sub_apply, ContinuousLinearMap.coe_coe, LB,
      sub_apply, smul_apply, one_apply_eq_self, LinearMap.smul_apply, hw₀_conj_eq, sub_smul]
    abel
  obtain ⟨y₀, hy₀_ne, hy₀_Vp⟩ : ∃ y₀ : ι → ℝ, y₀ ≠ 0 ∧ toC y₀ ∈ Vp := by
    let yr : ι → ℝ := fun i => (w₀ i).re
    let yi : ι → ℝ := fun i => (w₀ i).im
    by_cases hr : yr ≠ 0
    · refine ⟨yr, hr, ?_⟩
      have heq : toC yr = (2 : ℂ)⁻¹ • (w₀ + w₀_conj) := by
        ext i
        simp only [toC, yr, w₀_conj, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.star_def]
        apply Complex.ext <;> simp; ring
      rw [heq]
      exact Vp.smul_mem _ (Vp.add_mem hw₀_Vp hw₀_conj_Vp)
    · push Not at hr
      have hi : yi ≠ 0 := by
        intro h
        apply hw₀.2
        funext i
        apply Complex.ext
        · exact congrFun hr i
        · exact congrFun h i
      refine ⟨yi, hi, ?_⟩
      have heq : toC yi = (2 * Complex.I)⁻¹ • (w₀ - w₀_conj) := by
        ext i
        have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
        have h2 : (2 * Complex.I) * (toC yi i) = w₀ i - w₀_conj i := by
          apply Complex.ext <;> simp [toC, yi, w₀_conj]; ring
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← h2, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]
      rw [heq]
      exact Vp.smul_mem _ (Vp.sub_mem hw₀_Vp hw₀_conj_Vp)
  exact ⟨γ, α, Mp, Mm, Pp, Pm, y₀, hγ_pos, hα_pos, hMp_pos, hMm_pos, hy₀_ne,
    hPp_add_Pm, hPp_comm, hPm_comm, hexp_p_bound, hexp_m_bound,
    hPp_of_mem _ hy₀_Vp, hPm_of_mem_Vp _ hy₀_Vp⟩

/-! ### Part 4: Lyapunov–Chetaev quadratic form -/

private lemma exists_lyapunov_chetaev_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re) :
    ∃ (γ CB : ℝ) (y₀ : ι → ℝ) (V : (ι → ℝ) → ℝ),
      0 < γ ∧ 0 < CB ∧ y₀ ≠ 0 ∧ 0 < V y₀ ∧
      (∀ s : ℝ, ∀ y : ι → ℝ, V (s • y) = s ^ 2 * V y) ∧
      (∀ y : ι → ℝ, V y ≤ 2 * CB * ‖y‖ ^ 2) ∧
      (∀ {y : ℝ → ι → ℝ} {y' : ι → ℝ} {t : ℝ},
        HasDerivAt y y' t → ‖y' - A *ᵥ y t‖ ≤ (1 / (16 * CB)) * ‖y t‖ →
        ∃ dV : ℝ, HasDerivAt (fun s => V (y s)) dV t ∧ 2 * γ * V (y t) ≤ dV) := by
  obtain ⟨γ, α, Mp, Mm, Pp, Pm, y₀, hγ_pos, hα_pos, hMp_pos, hMm_pos, hy₀_ne,
    hPp_add_Pm, hPp_comm, hPm_comm, hexp_p_bound, hexp_m_bound, hPp_y₀, hPm_y₀⟩ :=
    exists_hyperbolic_splitting A hA
  let LB : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
    LinearMap.toContinuousLinearMap (A.map (algebraMap ℝ ℂ)).toLin' - (γ : ℂ) • 1
  let fp : (ι → ℂ) → (ι → ℂ) → ℝ → ℝ := fun u w t =>
    reInner ((NormedSpace.exp (t • (-LB))) (Pp u)) ((NormedSpace.exp (t • (-LB))) (Pp w))
  let fm : (ι → ℂ) → (ι → ℂ) → ℝ → ℝ := fun u w t =>
    reInner ((NormedSpace.exp (t • LB)) (Pm u)) ((NormedSpace.exp (t • LB)) (Pm w))
  let Bp : (ι → ℂ) → (ι → ℂ) → ℝ := fun u w => ∫ t in Ioi (0 : ℝ), fp u w t
  let Bm : (ι → ℂ) → (ι → ℂ) → ℝ := fun u w => ∫ t in Ioi (0 : ℝ), fm u w t
  have hfp_cont : ∀ u w, Continuous (fp u w) := fun u w => by
    have h1 : Continuous (fun t : ℝ => (NormedSpace.exp (t • (-LB))) (Pp u)) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_apply (-LB) (Pp u) t).continuousAt
    have h2 : Continuous (fun t : ℝ => (NormedSpace.exp (t • (-LB))) (Pp w)) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_apply (-LB) (Pp w) t).continuousAt
    refine continuous_finsetSum _ fun i _ => ?_
    exact Complex.continuous_re.comp
      (((continuous_apply i).comp h1).mul (continuous_star.comp ((continuous_apply i).comp h2)))
  have hfm_cont : ∀ u w, Continuous (fm u w) := fun u w => by
    have h1 : Continuous (fun t : ℝ => (NormedSpace.exp (t • LB)) (Pm u)) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_apply LB (Pm u) t).continuousAt
    have h2 : Continuous (fun t : ℝ => (NormedSpace.exp (t • LB)) (Pm w)) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_apply LB (Pm w) t).continuousAt
    refine continuous_finsetSum _ fun i _ => ?_
    exact Complex.continuous_re.comp
      (((continuous_apply i).comp h1).mul (continuous_star.comp ((continuous_apply i).comp h2)))
  have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-(2 * α) * t)) (Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (by linarith : -(2 * α) < 0) 0
  have hfp_bound : ∀ u w, ∀ t ∈ Ioi (0 : ℝ),
      ‖fp u w t‖ ≤ ((Fintype.card ι : ℝ) * Mp ^ 2 * ‖u‖ * ‖w‖) * Real.exp (-(2 * α) * t) := by
    intro u w t ht
    rw [Real.norm_eq_abs]
    have ht0 : 0 ≤ t := le_of_lt ht
    calc |fp u w t|
        ≤ (Fintype.card ι : ℝ) * ‖(NormedSpace.exp (t • (-LB))) (Pp u)‖ *
            ‖(NormedSpace.exp (t • (-LB))) (Pp w)‖ := abs_reInner_le _ _
      _ ≤ (Fintype.card ι : ℝ) * (Mp * Real.exp (-(α * t)) * ‖u‖) *
            (Mp * Real.exp (-(α * t)) * ‖w‖) := by
          gcongr
          · exact hexp_p_bound t ht0 u
          · exact hexp_p_bound t ht0 w
      _ = ((Fintype.card ι : ℝ) * Mp ^ 2 * ‖u‖ * ‖w‖) *
            (Real.exp (-(α * t)) * Real.exp (-(α * t))) := by ring
      _ = ((Fintype.card ι : ℝ) * Mp ^ 2 * ‖u‖ * ‖w‖) * Real.exp (-(2 * α) * t) := by
          rw [← Real.exp_add]; congr 2; ring
  have hfm_bound : ∀ u w, ∀ t ∈ Ioi (0 : ℝ),
      ‖fm u w t‖ ≤ ((Fintype.card ι : ℝ) * Mm ^ 2 * ‖u‖ * ‖w‖) * Real.exp (-(2 * α) * t) := by
    intro u w t ht
    rw [Real.norm_eq_abs]
    have ht0 : 0 ≤ t := le_of_lt ht
    calc |fm u w t|
        ≤ (Fintype.card ι : ℝ) * ‖(NormedSpace.exp (t • LB)) (Pm u)‖ *
            ‖(NormedSpace.exp (t • LB)) (Pm w)‖ := abs_reInner_le _ _
      _ ≤ (Fintype.card ι : ℝ) * (Mm * Real.exp (-(α * t)) * ‖u‖) *
            (Mm * Real.exp (-(α * t)) * ‖w‖) := by
          gcongr
          · exact hexp_m_bound t ht0 u
          · exact hexp_m_bound t ht0 w
      _ = ((Fintype.card ι : ℝ) * Mm ^ 2 * ‖u‖ * ‖w‖) *
            (Real.exp (-(α * t)) * Real.exp (-(α * t))) := by ring
      _ = ((Fintype.card ι : ℝ) * Mm ^ 2 * ‖u‖ * ‖w‖) * Real.exp (-(2 * α) * t) := by
          rw [← Real.exp_add]; congr 2; ring
  have hfp_int : ∀ u w, IntegrableOn (fp u w) (Ioi (0 : ℝ)) volume := fun u w =>
    (hexp_int.const_mul _).mono' (hfp_cont u w).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi (hfp_bound u w))
  have hfm_int : ∀ u w, IntegrableOn (fm u w) (Ioi (0 : ℝ)) volume := fun u w =>
    (hexp_int.const_mul _).mono' (hfm_cont u w).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi (hfm_bound u w))
  have hBp_symm : ∀ u w, Bp u w = Bp w u := fun u w =>
    setIntegral_congr_fun measurableSet_Ioi fun t _ => reInner_symm _ _
  have hBm_symm : ∀ u w, Bm u w = Bm w u := fun u w =>
    setIntegral_congr_fun measurableSet_Ioi fun t _ => reInner_symm _ _
  have hBp_add_left : ∀ u₁ u₂ w, Bp (u₁ + u₂) w = Bp u₁ w + Bp u₂ w := fun u₁ u₂ w => by
    have heq : fp (u₁ + u₂) w = fun t => fp u₁ w t + fp u₂ w t := by
      funext t; simp [fp, map_add, reInner_add_left]
    simp only [Bp, heq]; exact integral_add (hfp_int u₁ w) (hfp_int u₂ w)
  have hBm_add_left : ∀ u₁ u₂ w, Bm (u₁ + u₂) w = Bm u₁ w + Bm u₂ w := fun u₁ u₂ w => by
    have heq : fm (u₁ + u₂) w = fun t => fm u₁ w t + fm u₂ w t := by
      funext t; simp [fm, map_add, reInner_add_left]
    simp only [Bm, heq]; exact integral_add (hfm_int u₁ w) (hfm_int u₂ w)
  have hBp_smul_left : ∀ (c : ℝ) (u w : ι → ℂ), Bp (c • u) w = c * Bp u w := fun c u w => by
    have heq : fp (c • u) w = fun t => c * fp u w t := by
      funext t
      have hcu : ∀ z : ι → ℂ, c • z = (c : ℂ) • z := fun z =>
        funext fun i => (Complex.coe_smul c (z i)).symm
      dsimp only [fp]
      rw [hcu u, map_smul, map_smul, ← hcu, reInner_smul_left]
    simp only [Bp, heq, integral_const_mul]
  have hBm_smul_left : ∀ (c : ℝ) (u w : ι → ℂ), Bm (c • u) w = c * Bm u w := fun c u w => by
    have heq : fm (c • u) w = fun t => c * fm u w t := by
      funext t
      have hcu : ∀ z : ι → ℂ, c • z = (c : ℂ) • z := fun z =>
        funext fun i => (Complex.coe_smul c (z i)).symm
      dsimp only [fm]
      rw [hcu u, map_smul, map_smul, ← hcu, reInner_smul_left]
    simp only [Bm, heq, integral_const_mul]
  let CB : ℝ := (Fintype.card ι : ℝ) * (Mp ^ 2 + Mm ^ 2) / (2 * α) + 1
  have hCB_pos : 0 < CB := by dsimp only [CB]; positivity
  have hint_exp_val : ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * α) * t) = (2 * α)⁻¹ := by
    have h := integral_exp_mul_Ioi (by linarith : -(2 * α) < 0) 0
    simp only [mul_zero, Real.exp_zero] at h
    rw [h]; field_simp
  have hBp_norm : ∀ u w, |Bp u w| ≤ CB * ‖u‖ * ‖w‖ := by
    intro u w
    calc |Bp u w|
        ≤ ∫ t in Ioi (0 : ℝ), ‖fp u w t‖ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fp u w)
      _ ≤ ∫ t in Ioi (0 : ℝ),
            ((Fintype.card ι : ℝ) * Mp ^ 2 * ‖u‖ * ‖w‖) * Real.exp (-(2 * α) * t) :=
          setIntegral_mono_on (hfp_int u w).norm (hexp_int.const_mul _) measurableSet_Ioi
            (hfp_bound u w)
      _ = ((Fintype.card ι : ℝ) * Mp ^ 2 * ‖u‖ * ‖w‖) * (2 * α)⁻¹ := by
          rw [integral_const_mul, hint_exp_val]
      _ ≤ CB * ‖u‖ * ‖w‖ := by
          have hnn : 0 ≤ ‖u‖ * ‖w‖ := by positivity
          have hcoef : (Fintype.card ι : ℝ) * Mp ^ 2 * (2 * α)⁻¹ ≤ CB := by
            dsimp only [CB]
            rw [div_eq_mul_inv]
            have hsplit : (Fintype.card ι : ℝ) * (Mp ^ 2 + Mm ^ 2) * (2 * α)⁻¹ =
                (Fintype.card ι : ℝ) * Mp ^ 2 * (2 * α)⁻¹ +
                (Fintype.card ι : ℝ) * Mm ^ 2 * (2 * α)⁻¹ := by ring
            have hnnm : 0 ≤ (Fintype.card ι : ℝ) * Mm ^ 2 * (2 * α)⁻¹ := by positivity
            linarith
          nlinarith
  have hBm_norm : ∀ u w, |Bm u w| ≤ CB * ‖u‖ * ‖w‖ := by
    intro u w
    calc |Bm u w|
        ≤ ∫ t in Ioi (0 : ℝ), ‖fm u w t‖ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fm u w)
      _ ≤ ∫ t in Ioi (0 : ℝ),
            ((Fintype.card ι : ℝ) * Mm ^ 2 * ‖u‖ * ‖w‖) * Real.exp (-(2 * α) * t) :=
          setIntegral_mono_on (hfm_int u w).norm (hexp_int.const_mul _) measurableSet_Ioi
            (hfm_bound u w)
      _ = ((Fintype.card ι : ℝ) * Mm ^ 2 * ‖u‖ * ‖w‖) * (2 * α)⁻¹ := by
          rw [integral_const_mul, hint_exp_val]
      _ ≤ CB * ‖u‖ * ‖w‖ := by
          have hnn : 0 ≤ ‖u‖ * ‖w‖ := by positivity
          have hcoef : (Fintype.card ι : ℝ) * Mm ^ 2 * (2 * α)⁻¹ ≤ CB := by
            dsimp only [CB]
            rw [div_eq_mul_inv]
            have hsplit : (Fintype.card ι : ℝ) * (Mp ^ 2 + Mm ^ 2) * (2 * α)⁻¹ =
                (Fintype.card ι : ℝ) * Mp ^ 2 * (2 * α)⁻¹ +
                (Fintype.card ι : ℝ) * Mm ^ 2 * (2 * α)⁻¹ := by ring
            have hnnp : 0 ≤ (Fintype.card ι : ℝ) * Mp ^ 2 * (2 * α)⁻¹ := by positivity
            linarith
          nlinarith
  have hBp_LB : ∀ u : ι → ℂ, 2 * Bp (LB u) u = ∑ i : ι, ‖Pp u i‖ ^ 2 := by
    intro u
    have hPp_LB : Pp (LB u) = LB (Pp u) := hPp_comm u
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fp u u) (-2 * fp (LB u) u t) t := by
      intro t _
      have hd1 := hasDerivAt_exp_smul_apply (-LB) (Pp u) t
      have hd2 := hasDerivAt_reInner hd1 hd1
      convert hd2 using 1
      simp only [fp, neg_apply, map_neg, hPp_LB]
      have hneg : ∀ a b : ι → ℂ, reInner (-a) b = -reInner a b := fun a b => by
        simpa using reInner_smul_left (-1) a b
      rw [hneg, reInner_symm _ (-_), hneg, reInner_symm]; ring
    have htend : Tendsto (fp u u) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t => ((Fintype.card ι : ℝ) * Mp ^ 2 * ‖u‖ * ‖u‖) *
          Real.exp (-(2 * α) * t)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact hfp_bound u u t ht
      · have h0 : Tendsto (fun t : ℝ => Real.exp (-(2 * α) * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
        simpa using h0.const_mul ((Fintype.card ι : ℝ) * Mp ^ 2 * ‖u‖ * ‖u‖)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv ((hfp_int (LB u) u).const_mul (-2))
      htend
    rw [integral_const_mul] at hftc
    have hfp0 : fp u u 0 = ∑ i : ι, ‖Pp u i‖ ^ 2 := by
      dsimp only [fp]
      rw [zero_smul ℝ (-LB), NormedSpace.exp_zero, one_apply_eq_self, reInner_self]
    rw [hfp0] at hftc
    change 2 * ∫ t in Ioi (0 : ℝ), fp (LB u) u t = _
    linarith
  have hBm_LB : ∀ u : ι → ℂ, 2 * Bm (LB u) u = -(∑ i : ι, ‖Pm u i‖ ^ 2) := by
    intro u
    have hPm_LB : Pm (LB u) = LB (Pm u) := hPm_comm u
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fm u u) (2 * fm (LB u) u t) t := by
      intro t _
      have hd1 := hasDerivAt_exp_smul_apply LB (Pm u) t
      have hd2 := hasDerivAt_reInner hd1 hd1
      convert hd2 using 1
      simp only [fm, hPm_LB]
      rw [reInner_symm ((NormedSpace.exp (t • LB)) (Pm u))]; ring
    have htend : Tendsto (fm u u) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t => ((Fintype.card ι : ℝ) * Mm ^ 2 * ‖u‖ * ‖u‖) *
          Real.exp (-(2 * α) * t)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        exact hfm_bound u u t ht
      · have h0 : Tendsto (fun t : ℝ => Real.exp (-(2 * α) * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
        simpa using h0.const_mul ((Fintype.card ι : ℝ) * Mm ^ 2 * ‖u‖ * ‖u‖)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv ((hfm_int (LB u) u).const_mul 2)
      htend
    rw [integral_const_mul] at hftc
    have hfm0 : fm u u 0 = ∑ i : ι, ‖Pm u i‖ ^ 2 := by
      dsimp only [fm]
      rw [zero_smul ℝ LB, NormedSpace.exp_zero, one_apply_eq_self, reInner_self]
    rw [hfm0] at hftc
    change 2 * ∫ t in Ioi (0 : ℝ), fm (LB u) u t = _
    linarith
  let V : (ι → ℝ) → ℝ := fun y => Bp (toC y) (toC y) - Bm (toC y) (toC y)
  let Lp : (ι → ℂ) →L[ℝ] ((ι → ℂ) →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u => LinearMap.toContinuousLinearMap
          { toFun := fun w => Bp u w
            map_add' := fun w₁ w₂ => by rw [hBp_symm, hBp_add_left, hBp_symm, hBp_symm w₂]
            map_smul' := fun c w => by
              change Bp u (c • w) = c * Bp u w
              rw [hBp_symm, hBp_smul_left, hBp_symm] }
        map_add' := fun u₁ u₂ => by ext w; exact hBp_add_left u₁ u₂ w
        map_smul' := fun c u => by ext w; simp [hBp_smul_left] }
  let Lm : (ι → ℂ) →L[ℝ] ((ι → ℂ) →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u => LinearMap.toContinuousLinearMap
          { toFun := fun w => Bm u w
            map_add' := fun w₁ w₂ => by rw [hBm_symm, hBm_add_left, hBm_symm, hBm_symm w₂]
            map_smul' := fun c w => by
              change Bm u (c • w) = c * Bm u w
              rw [hBm_symm, hBm_smul_left, hBm_symm] }
        map_add' := fun u₁ u₂ => by ext w; exact hBm_add_left u₁ u₂ w
        map_smul' := fun c u => by ext w; simp [hBm_smul_left] }
  let toCLM : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := toC
        map_add' := fun u v => by ext i; simp [toC]
        map_smul' := fun c u => by ext i; simp [toC] }
  have hV_y₀_pos : 0 < V y₀ := by
    have hBm0 : Bm (toC y₀) (toC y₀) = 0 := by simp [Bm, fm, hPm_y₀, reInner]
    have hfp_nn : ∀ t, 0 ≤ fp (toC y₀) (toC y₀) t := fun t => by
      dsimp only [fp]; rw [reInner_self]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hfp0_pos : 0 < fp (toC y₀) (toC y₀) 0 := by
      have hfp0_eq : fp (toC y₀) (toC y₀) 0 = ∑ i : ι, ‖toC y₀ i‖ ^ 2 := by
        dsimp only [fp]
        rw [zero_smul ℝ (-LB), NormedSpace.exp_zero, one_apply_eq_self, hPp_y₀, reInner_self]
      rw [hfp0_eq]
      have hne : ∃ i : ι, y₀ i ≠ 0 := by
        by_contra hall; push Not at hall; exact hy₀_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne
      have hpos_i : 0 < ‖toC y₀ i₀‖ ^ 2 := by
        simp only [toC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact sq_pos_of_ne_zero hi₀
      exact lt_of_lt_of_le hpos_i
        (Finset.single_le_sum (fun i _ => sq_nonneg ‖toC y₀ i‖) (Finset.mem_univ i₀))
    have hBp_pos : 0 < Bp (toC y₀) (toC y₀) := by
      obtain ⟨δ₁, hδ₁, hsmall⟩ := Metric.continuousAt_iff.1
        (hfp_cont (toC y₀) (toC y₀)).continuousAt (fp (toC y₀) (toC y₀) 0 / 2) (half_pos hfp0_pos)
      have hge : ∀ t ∈ Ioo (0 : ℝ) δ₁, fp (toC y₀) (toC y₀) 0 / 2 ≤ fp (toC y₀) (toC y₀) t := by
        intro t ht
        have h1 := hsmall (show dist t 0 < δ₁ by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2)
        rw [Real.dist_eq, abs_lt] at h1
        linarith
      have hsub : Ioo (0 : ℝ) δ₁ ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1
      have h1 : (fp (toC y₀) (toC y₀) 0 / 2) * δ₁ ≤
          ∫ t in Ioo (0 : ℝ) δ₁, fp (toC y₀) (toC y₀) t := by
        have hconst : ∫ _t in Ioo (0 : ℝ) δ₁, (fp (toC y₀) (toC y₀) 0 / 2) =
            (fp (toC y₀) (toC y₀) 0 / 2) * δ₁ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith), sub_zero, mul_comm]
        rw [← hconst]
        exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          ((hfp_int _ _).mono_set hsub) measurableSet_Ioo hge
      have h2 : ∫ t in Ioo (0 : ℝ) δ₁, fp (toC y₀) (toC y₀) t ≤ Bp (toC y₀) (toC y₀) :=
        setIntegral_mono_set (hfp_int _ _)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => hfp_nn t)
          (Filter.Eventually.of_forall hsub)
      linarith [mul_pos (half_pos hfp0_pos) hδ₁]
    simp only [V, hBm0, sub_zero]
    exact hBp_pos
  have hV_scale : ∀ (s : ℝ) (y : ι → ℝ), V (s • y) = s ^ 2 * V y := fun s y => by
    have hs : toC (s • y) = s • toC y := toCLM.map_smul s y
    simp only [V, hs, hBp_smul_left, hBm_smul_left]
    rw [hBp_symm _ (s • toC y), hBp_smul_left, hBp_symm,
      hBm_symm _ (s • toC y), hBm_smul_left, hBm_symm]
    ring
  have hV_upper : ∀ y : ι → ℝ, V y ≤ 2 * CB * ‖y‖ ^ 2 := fun y => by
    have h1 := (le_abs_self _).trans (hBp_norm (toC y) (toC y))
    have h2 := (neg_le_abs _).trans (hBm_norm (toC y) (toC y))
    rw [toC_norm] at h1 h2
    dsimp only [V]; nlinarith
  refine ⟨γ, CB, y₀, V, hγ_pos, hCB_pos, hy₀_ne, hV_y₀_pos, hV_scale, hV_upper, ?_⟩
  intro y y' t hy hrem
  have hz : HasDerivAt (fun s => toC (y s)) (toC y') t :=
    toCLM.hasFDerivAt.comp_hasDerivAt t hy
  have hdp : HasDerivAt (fun s => Bp (toC (y s)) (toC (y s)))
      (2 * Bp (toC y') (toC (y t))) t := by
    have h1 : HasDerivAt (fun s => Bp (toC (y s)) (toC (y s)))
        (Bp (toC y') (toC (y t)) + Bp (toC (y t)) (toC y')) t :=
      (Lp.hasFDerivAt.comp_hasDerivAt t hz).clm_apply hz
    rw [hBp_symm (toC (y t)), ← two_mul] at h1
    exact h1
  have hdm : HasDerivAt (fun s => Bm (toC (y s)) (toC (y s)))
      (2 * Bm (toC y') (toC (y t))) t := by
    have h1 : HasDerivAt (fun s => Bm (toC (y s)) (toC (y s)))
        (Bm (toC y') (toC (y t)) + Bm (toC (y t)) (toC y')) t :=
      (Lm.hasFDerivAt.comp_hasDerivAt t hz).clm_apply hz
    rw [hBm_symm (toC (y t)), ← two_mul] at h1
    exact h1
  refine ⟨2 * Bp (toC y') (toC (y t)) - 2 * Bm (toC y') (toC (y t)), hdp.sub hdm, ?_⟩
  let r_t : ι → ℝ := y' - A *ᵥ y t
  have hy'_split : y' = A *ᵥ y t + r_t := by simp [r_t]
  have hz_split : toC y' = LB (toC (y t)) + (γ : ℂ) • toC (y t) + toC r_t := by
    have hadd : toC (A *ᵥ y t + r_t) = toC (A *ᵥ y t) + toC r_t := toCLM.map_add _ _
    rw [hy'_split, hadd, toC_mulVec]
    simp only [LB, sub_apply, smul_apply, one_apply_eq_self, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, sub_add_cancel]
  have hBp_exp : 2 * Bp (toC y') (toC (y t)) =
      (∑ i : ι, ‖Pp (toC (y t)) i‖ ^ 2) + 2 * γ * Bp (toC (y t)) (toC (y t)) +
        2 * Bp (toC r_t) (toC (y t)) := by
    have hγc : (γ : ℂ) • toC (y t) = γ • toC (y t) :=
      funext fun i => Complex.coe_smul γ (toC (y t) i)
    rw [hz_split, hBp_add_left, hBp_add_left, hγc, hBp_smul_left]
    linarith [hBp_LB (toC (y t))]
  have hBm_exp : 2 * Bm (toC y') (toC (y t)) =
      -(∑ i : ι, ‖Pm (toC (y t)) i‖ ^ 2) + 2 * γ * Bm (toC (y t)) (toC (y t)) +
        2 * Bm (toC r_t) (toC (y t)) := by
    have hγc : (γ : ℂ) • toC (y t) = γ • toC (y t) :=
      funext fun i => Complex.coe_smul γ (toC (y t) i)
    rw [hz_split, hBm_add_left, hBm_add_left, hγc, hBm_smul_left]
    linarith [hBm_LB (toC (y t))]
  have hnorm_sq_le : ‖y t‖ ^ 2 ≤
      2 * ((∑ i : ι, ‖Pp (toC (y t)) i‖ ^ 2) + ∑ i : ι, ‖Pm (toC (y t)) i‖ ^ 2) := by
    have hcoord : ∀ i : ι, ‖y t i‖ ^ 2 ≤
        2 * (‖Pp (toC (y t)) i‖ ^ 2 + ‖Pm (toC (y t)) i‖ ^ 2) := by
      intro i
      have hsum_i : toC (y t) i = Pp (toC (y t)) i + Pm (toC (y t)) i :=
        congrFun (hPp_add_Pm (toC (y t))).symm i
      have htri : ‖y t i‖ ≤ ‖Pp (toC (y t)) i‖ + ‖Pm (toC (y t)) i‖ := by
        have h1 : ‖toC (y t) i‖ = ‖y t i‖ := by simp [toC]
        rw [← h1, hsum_i]; exact norm_add_le _ _
      nlinarith [sq_nonneg (‖Pp (toC (y t)) i‖ - ‖Pm (toC (y t)) i‖),
        norm_nonneg (y t i), norm_nonneg (Pp (toC (y t)) i), norm_nonneg (Pm (toC (y t)) i)]
    by_cases hy0 : y t = 0
    · rw [hy0, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (by norm_num) (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · have hne : (Finset.univ : Finset ι).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hy0 (funext fun i => absurd (Finset.mem_univ i) (by simp [hempty]))
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖y t i‖) hne
      have hnorm_eq : ‖y t‖ = ‖y t i₀‖ := by
        refine le_antisymm ?_ (norm_le_pi_norm (y t) i₀)
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        exact fun i => hi₀ i (Finset.mem_univ i)
      rw [hnorm_eq]
      have hs1 : ‖Pp (toC (y t)) i₀‖ ^ 2 ≤ ∑ i : ι, ‖Pp (toC (y t)) i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖Pp (toC (y t)) i‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
      have hs2 : ‖Pm (toC (y t)) i₀‖ ^ 2 ≤ ∑ i : ι, ‖Pm (toC (y t)) i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖Pm (toC (y t)) i‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
      linarith [hcoord i₀]
  have hrem1 : |Bp (toC r_t) (toC (y t))| ≤ CB * (1 / (16 * CB)) * ‖y t‖ ^ 2 := by
    calc |Bp (toC r_t) (toC (y t))|
        ≤ CB * ‖toC r_t‖ * ‖toC (y t)‖ := hBp_norm _ _
      _ = CB * ‖r_t‖ * ‖y t‖ := by rw [toC_norm, toC_norm]
      _ ≤ CB * ((1 / (16 * CB)) * ‖y t‖) * ‖y t‖ := by gcongr
      _ = CB * (1 / (16 * CB)) * ‖y t‖ ^ 2 := by ring
  have hrem2 : |Bm (toC r_t) (toC (y t))| ≤ CB * (1 / (16 * CB)) * ‖y t‖ ^ 2 := by
    calc |Bm (toC r_t) (toC (y t))|
        ≤ CB * ‖toC r_t‖ * ‖toC (y t)‖ := hBm_norm _ _
      _ = CB * ‖r_t‖ * ‖y t‖ := by rw [toC_norm, toC_norm]
      _ ≤ CB * ((1 / (16 * CB)) * ‖y t‖) * ‖y t‖ := by gcongr
      _ = CB * (1 / (16 * CB)) * ‖y t‖ ^ 2 := by ring
  have hCBη : 4 * (CB * (1 / (16 * CB))) = 1 / 4 := by
    field_simp [hCB_pos.ne']; ring
  have hrem_sum : 2 * |Bp (toC r_t) (toC (y t))| + 2 * |Bm (toC r_t) (toC (y t))| ≤
      (1 / 4) * ‖y t‖ ^ 2 := by
    have : 2 * |Bp (toC r_t) (toC (y t))| + 2 * |Bm (toC r_t) (toC (y t))| ≤
        4 * (CB * (1 / (16 * CB))) * ‖y t‖ ^ 2 := by linarith
    rwa [hCBη] at this
  have ha1 := neg_abs_le (Bp (toC r_t) (toC (y t)))
  have ha2 := le_abs_self (Bm (toC r_t) (toC (y t)))
  have hsq_nn : 0 ≤ ‖y t‖ ^ 2 := sq_nonneg _
  dsimp only [V]
  linarith

/-! ### Part 5: Main theorem (Lyapunov's indirect method, instability) -/

/-- **Lyapunov's indirect method, instability** (Khalil 2002, Theorem 4.7). If `f` is `C¹`,
`f x⋆ = 0`, and the Jacobian matrix `A` of `f` at `x⋆` has an eigenvalue with positive real
part, then `x⋆` is unstable: for some `ε > 0`, every neighbourhood of `x⋆` contains an initial
point `x₀` from which a solution segment of `x' = f(x)` on some finite interval `[0, T]`
reaches distance `≥ ε` from `x⋆`. Quantifying over finite segments (rather than only over
solutions on all of `[0, ∞)`) keeps the statement non-vacuous when solutions blow up in
finite time. -/
public theorem exists_unstable_of_hasFDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ} {A : Matrix ι ι ℝ} (hf : f xstar = 0)
    (hfC1 : ContDiff ℝ 1 f)
    (hfA : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) xstar)
    (hA : ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re) :
    ∃ ε > 0, ∀ δ > 0, ∃ x₀ : ι → ℝ, ‖x₀ - xstar‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t)) t) ∧
        ε ≤ ‖x T - xstar‖ := by
  obtain ⟨γ, CB, y₀, V, hγ_pos, hCB_pos, hy₀_ne, hV_y₀_pos, hV_scale, hV_upper, hV_grow_deriv⟩ :=
    exists_lyapunov_chetaev_form A hA
  let η : ℝ := 1 / (16 * CB)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hlittle := hfA.isLittleO
  rw [Asymptotics.isLittleO_iff] at hlittle
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.eventually_nhds_iff.1 (hlittle hη_pos)
  let ε : ℝ := ε₁ / 2
  have hε_pos : 0 < ε := half_pos hε₁_pos
  have hrem_bound : ∀ x : ι → ℝ, ‖x - xstar‖ ≤ ε → ‖f x - A *ᵥ (x - xstar)‖ ≤ η * ‖x - xstar‖ := by
    intro x hx
    have hdist : dist x xstar < ε₁ := by rw [dist_eq_norm]; dsimp only [ε] at hx; linarith
    simpa only [hf, sub_zero, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using
      hε₁ hdist
  let R : ℝ := 2 * ε
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  let ftilde : (ι → ℝ) → (ι → ℝ) := fun x => f (xstar + clampSup R (x - xstar))
  have hftilde_eq : ∀ x : ι → ℝ, ‖x - xstar‖ ≤ R → ftilde x = f x := fun x hx => by
    have hmem : x - xstar ∈ closedBall (0 : ι → ℝ) R := by rwa [mem_closedBall, dist_zero_right]
    simp [ftilde, clampSup_eq_self hmem]
  obtain ⟨Lf, hLf⟩ := hfC1.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall xstar R) (isCompact_closedBall xstar R)
  obtain ⟨x_max, _, hx_max⟩ := (isCompact_closedBall xstar R).exists_isMaxOn
    (nonempty_closedBall.2 hR_pos.le) hfC1.continuous.norm.continuousOn
  let Mf : ℝ≥0 := ⟨‖f x_max‖ + 1, by positivity⟩
  have hftilde_norm : ∀ x : ι → ℝ, ‖ftilde x‖ ≤ Mf := fun x => by
    have hmem : xstar + clampSup R (x - xstar) ∈ closedBall xstar R := by
      simpa [mem_closedBall, dist_eq_norm] using clampSup_mem_closedBall hR_pos.le (x - xstar)
    have hle : ‖f (xstar + clampSup R (x - xstar))‖ ≤ ‖f x_max‖ := hx_max hmem
    change ‖f (xstar + clampSup R (x - xstar))‖ ≤ ‖f x_max‖ + 1
    linarith
  have hftilde_lip : LipschitzWith Lf ftilde := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    have hm1 : xstar + clampSup R (x₁ - xstar) ∈ closedBall xstar R := by
      simpa [mem_closedBall, dist_eq_norm] using clampSup_mem_closedBall hR_pos.le (x₁ - xstar)
    have hm2 : xstar + clampSup R (x₂ - xstar) ∈ closedBall xstar R := by
      simpa [mem_closedBall, dist_eq_norm] using clampSup_mem_closedBall hR_pos.le (x₂ - xstar)
    have h1 := hLf.dist_le_mul _ hm1 _ hm2
    have h2 := (clampSup_lipschitz (ι := ι) R).dist_le_mul (x₁ - xstar) (x₂ - xstar)
    rw [NNReal.coe_one, one_mul, dist_sub_right] at h2
    have h3 : dist (xstar + clampSup R (x₁ - xstar)) (xstar + clampSup R (x₂ - xstar)) =
        dist (clampSup R (x₁ - xstar)) (clampSup R (x₂ - xstar)) := dist_add_left _ _ _
    rw [h3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg Lf))
  refine ⟨ε, hε_pos, fun δ hδ => ?_⟩
  have hy₀_norm_pos : 0 < ‖y₀‖ := norm_pos_iff.2 hy₀_ne
  let s : ℝ := min (δ / 2) (ε / 2) / ‖y₀‖
  have hs_pos : 0 < s := div_pos (lt_min (half_pos hδ) (half_pos hε_pos)) hy₀_norm_pos
  let x₀ : ι → ℝ := xstar + s • y₀
  have hx₀_dist : ‖x₀ - xstar‖ < δ := by
    rw [show x₀ - xstar = s • y₀ by simp [x₀], norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    dsimp only [s]; rw [div_mul_cancel₀ _ hy₀_norm_pos.ne']
    linarith [min_le_left (δ / 2) (ε / 2)]
  have hx₀_lt_ε : ‖x₀ - xstar‖ < ε := by
    rw [show x₀ - xstar = s • y₀ by simp [x₀], norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    dsimp only [s]; rw [div_mul_cancel₀ _ hy₀_norm_pos.ne']
    linarith [min_le_right (δ / 2) (ε / 2)]
  have hVx₀_pos : 0 < V (x₀ - xstar) := by
    rw [show x₀ - xstar = s • y₀ by simp [x₀], hV_scale]
    exact mul_pos (sq_pos_of_pos hs_pos) hV_y₀_pos
  let ratio : ℝ := (2 * CB * ε ^ 2 + 1) / V (x₀ - xstar)
  have hratio_pos : 0 < ratio := div_pos (by positivity) hVx₀_pos
  let Tmax : ℝ := max 1 (Real.log ratio / (2 * γ) + 1)
  have hTmax_pos : 0 < Tmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hTmax_big : 2 * CB * ε ^ 2 < Real.exp (2 * γ * Tmax) * V (x₀ - xstar) := by
    have hlog_lt : Real.log ratio < 2 * γ * Tmax := by
      have h1 : Real.log ratio / (2 * γ) + 1 ≤ Tmax := le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * γ by linarith)
      rw [mul_add, mul_div_cancel₀ _ (show 2 * γ ≠ 0 by linarith)] at h2
      linarith
    have hexp_gt : ratio < Real.exp (2 * γ * Tmax) := by
      rw [← Real.exp_log hratio_pos]; exact Real.exp_lt_exp.2 hlog_lt
    have hmul := mul_lt_mul_of_pos_right hexp_gt hVx₀_pos
    dsimp only [ratio] at hmul; rw [div_mul_cancel₀ _ hVx₀_pos.ne'] at hmul
    linarith
  let a_rad : ℝ≥0 := ⟨(Mf : ℝ) * (Tmax + 1) + 1, by positivity⟩
  have ht0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) (Tmax + 1) := ⟨by norm_num, by linarith⟩
  have hPL : IsPicardLindelof (fun (_ : ℝ) x => ftilde x)
      (⟨0, ht0_mem⟩ : Icc (-1 : ℝ) (Tmax + 1)) x₀ a_rad 0 Mf Lf :=
    { lipschitzOnWith := fun _ _ => hftilde_lip.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => hftilde_norm x
      mul_max_le := by
        change (Mf : ℝ) * max (Tmax + 1 - 0) (0 - (-1)) ≤ (Mf : ℝ) * (Tmax + 1) + 1 - 0
        rw [sub_zero, zero_sub, neg_neg, max_eq_left (by linarith : (1 : ℝ) ≤ Tmax + 1)]
        linarith }
  obtain ⟨x, hx0, hderiv_Icc⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hderiv_Ioo : ∀ t ∈ Icc (0 : ℝ) Tmax, HasDerivAt x (ftilde (x t)) t := fun t ht =>
    (hderiv_Icc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  have hx_cont : ContinuousOn x (Icc (0 : ℝ) Tmax) :=
    fun t ht => (hderiv_Ioo t ht).continuousAt.continuousWithinAt
  have hexit : ∃ t ∈ Icc (0 : ℝ) Tmax, ε ≤ ‖x t - xstar‖ := by
    by_contra hstay
    push Not at hstay
    let y : ℝ → ι → ℝ := fun t => x t - xstar
    let W : ℝ → ℝ := fun t => Real.exp (-(2 * γ * t)) * V (y t)
    have hW_step : ∀ t ∈ Icc (0 : ℝ) Tmax, ∃ dW : ℝ, HasDerivAt W dW t ∧ 0 ≤ dW := by
      intro t ht
      have hy_le : ‖x t - xstar‖ ≤ R := (hstay t ht).le.trans (by dsimp only [R]; linarith)
      have hxd : HasDerivAt x (f (x t)) t := by
        simpa [hftilde_eq (x t) hy_le] using hderiv_Ioo t ht
      have hyd : HasDerivAt y (f (x t)) t := hxd.sub_const xstar
      obtain ⟨dV, hdV, hdV_ge⟩ := hV_grow_deriv hyd (hrem_bound (x t) (hstay t ht).le)
      have hed : HasDerivAt (fun s => Real.exp (-(2 * γ * s)))
          (Real.exp (-(2 * γ * t)) * -(2 * γ)) t := by
        have h1 : HasDerivAt (fun s => -(2 * γ * s)) (-(2 * γ)) t := by
          have h1' : HasDerivAt (fun s => -(2 * γ) * s) (-(2 * γ)) t := by
            simpa using (hasDerivAt_id t).const_mul (-(2 * γ))
          convert h1' using 1
          funext s
          ring
        exact h1.exp
      refine ⟨Real.exp (-(2 * γ * t)) * (dV - 2 * γ * V (y t)), ?_,
        mul_nonneg (Real.exp_pos _).le (by linarith)⟩
      convert hed.mul hdV using 1
      ring
    have hW_mono : MonotoneOn W (Icc (0 : ℝ) Tmax) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Tmax)
        (fun t ht => by
          obtain ⟨_, hd, _⟩ := hW_step t ht; exact hd.continuousAt.continuousWithinAt)
        (fun t ht => by
          obtain ⟨_, hd, _⟩ := hW_step t (interior_subset ht)
          exact hd.differentiableAt.differentiableWithinAt)
        (fun t ht => by
          obtain ⟨_, hd, hnn⟩ := hW_step t (interior_subset ht)
          rwa [hd.deriv])
    have hW_le : W 0 ≤ W Tmax :=
      hW_mono ⟨le_rfl, hTmax_pos.le⟩ ⟨hTmax_pos.le, le_rfl⟩ hTmax_pos.le
    have hV_grow : Real.exp (2 * γ * Tmax) * V (x₀ - xstar) ≤ V (x Tmax - xstar) := by
      simp only [W, y, mul_zero, neg_zero, Real.exp_zero, one_mul, hx0] at hW_le
      have hmul := mul_le_mul_of_nonneg_left hW_le (Real.exp_pos (2 * γ * Tmax)).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
    have hV_Tmax_le : V (x Tmax - xstar) ≤ 2 * CB * ε ^ 2 := by
      have h1 := hV_upper (x Tmax - xstar)
      have h2 : ‖x Tmax - xstar‖ ≤ ε := (hstay Tmax ⟨hTmax_pos.le, le_rfl⟩).le
      have h3 : ‖x Tmax - xstar‖ ^ 2 ≤ ε ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x Tmax - xstar)]) h2
      nlinarith
    linarith
  let S_exit : Set ℝ := {t ∈ Icc (0 : ℝ) Tmax | ε ≤ ‖x t - xstar‖}
  have hS_closed : IsClosed S_exit := by
    have heq : S_exit = Icc (0 : ℝ) Tmax ∩ (fun t => ‖x t - xstar‖) ⁻¹' Ici ε := by
      ext t; simp [S_exit]
    rw [heq]
    exact (hx_cont.sub continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  have hS_bdd : BddBelow S_exit := ⟨0, fun _ ht => ht.1.1⟩
  let T : ℝ := sInf S_exit
  have hT_mem : T ∈ S_exit := hS_closed.csInf_mem hexit hS_bdd
  refine ⟨x₀, hx₀_dist, T, hT_mem.1.1, x, hx0, ?_, hT_mem.2⟩
  intro t ht
  have hxt_le : ‖x t - xstar‖ ≤ R := by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hnot : t ∉ S_exit := fun hmem => not_le_of_gt hlt (csInf_le hS_bdd hmem)
      have ht_Icc : t ∈ Icc (0 : ℝ) Tmax := ⟨ht.1, ht.2.trans hT_mem.1.2⟩
      have hlt_ε : ‖x t - xstar‖ < ε := by
        by_contra hge; push Not at hge; exact hnot ⟨ht_Icc, hge⟩
      dsimp only [R]; linarith
    · have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1.1 fun h0 => by
        have h1 := hT_mem.2; rw [← h0, hx0] at h1; linarith
      have hseq : ∀ n : ℕ, ‖x (T - T / ((n : ℝ) + 2)) - xstar‖ < ε := by
        intro n
        have hpos_d : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt_T : T - T / ((n : ℝ) + 2) < T := by
          have : 0 < T / ((n : ℝ) + 2) := div_pos hT_pos hpos_d; linarith
        have hge_0 : 0 ≤ T - T / ((n : ℝ) + 2) := by
          have : T / ((n : ℝ) + 2) ≤ T := div_le_self hT_pos.le (by linarith); linarith
        have hnot : T - T / ((n : ℝ) + 2) ∉ S_exit :=
          fun hmem => not_le_of_gt hlt_T (csInf_le hS_bdd hmem)
        by_contra hge; push Not at hge
        exact hnot ⟨⟨hge_0, hlt_T.le.trans hT_mem.1.2⟩, hge⟩
      have htend_arg : Tendsto (fun n : ℕ => T - T / ((n : ℝ) + 2)) atTop (𝓝[Icc 0 Tmax] T) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
        · have h0 : Tendsto (fun n : ℕ => T / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        · have hpos_d : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have h1 : 0 < T / ((n : ℝ) + 2) := div_pos hT_pos hpos_d
          have h2 : T / ((n : ℝ) + 2) ≤ T := div_le_self hT_pos.le (by linarith)
          exact ⟨by linarith, (by linarith : T - T / ((n : ℝ) + 2) ≤ T).trans hT_mem.1.2⟩
      have htend_norm : Tendsto (fun n : ℕ => ‖x (T - T / ((n : ℝ) + 2)) - xstar‖) atTop
          (𝓝 ‖x T - xstar‖) :=
        ((hx_cont.sub continuousOn_const).norm T hT_mem.1).tendsto.comp htend_arg
      have hle_ε : ‖x T - xstar‖ ≤ ε :=
        le_of_tendsto htend_norm (Filter.Eventually.of_forall fun n => (hseq n).le)
      dsimp only [R]; linarith
  have h1 := hderiv_Ioo t ⟨ht.1, ht.2.trans hT_mem.1.2⟩
  rwa [hftilde_eq (x t) hxt_le] at h1

end MathlibExt.Analysis.ODE.LinearizedInstabilityWanted
