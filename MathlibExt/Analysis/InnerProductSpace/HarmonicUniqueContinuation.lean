/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Unique continuation for harmonic functions

A smooth real function on a finite-dimensional real inner product space `E` that is harmonic
on a preconnected open set `V` and vanishes on a nonempty open subset of `V` vanishes on all of
`V` (`eq_zero_of_harmonic_of_eq_zero_on_open`). This is the interior unique continuation property
of the Laplacian, the step behind Runge approximation and localized potentials in inverse
problems.

Mathlib has no real-analyticity of harmonic functions in dimension `≥ 3`, so the proof avoids
analyticity and power series and uses only integration by parts and one-variable calculus:

1. **Caccioppoli inequality** (`caccioppoli`): for `w` smooth and harmonic near
   `closedBall c (s + δ)` and any direction `v`,
   `∫_{B(c,s)} (∂_v w)² ≤ (Λ ‖v‖ / δ)² ∫_{B(c,s+δ)} w²` with a fixed constant `Λ = 4 stBound`,
   where `stBound` bounds the derivative of `Real.smoothTransition`. The cutoff is the radial
   function `cutoff c s δ`.
2. **Analytic-type derivative bounds** (`iterDir_sq_integral_le`): directional derivatives of
   harmonic functions are harmonic (`lap_iterDir_eq_zero`), so applying (1) `k` times with
   `δ = r / k` gives `∫_{B(c,r)} (∂_v^k u)² ≤ (Λ ‖v‖ k / r)^{2k} ∫_{B(c,2r)} u²`.
3. **L² Taylor step** (`sq_integral_translate_le`): if `u` and its first `n` derivatives along
   `v` vanish on `closedBall y ρ`, Taylor's formula with integral remainder along `t ↦ z + t v`
   (`eq_integral_of_iterDir_eq_zero`), a weighted Cauchy–Schwarz inequality and Fubini give
   `∫_{B(y,ρ)} u(z + t v)² ≤ (t^{n+1} / (n+1)!)² ∫ (∂_v^{n+1} u)²`.
4. Since `k^k / k! ≤ e^k`, (2) and (3) force `u(· + t v) = 0` on `ball y ρ` for
   `t ≤ propRadius r` (`eq_zero_translate`), a radius that does not depend on `y`. So the
   interior of the zero set is relatively closed in `V`, and connectedness finishes.

The statement is for functions that are smooth on all of `E` and harmonic on `V`; this is the
form produced by mollifying a weakly harmonic function.

## References

The Caccioppoli-iteration proof of analyticity bounds is classical; see e.g. L. C. Evans,
*Partial Differential Equations*, §2.2.3, and D. Gilbarg and N. S. Trudinger, *Elliptic Partial
Differential Equations of Second Order*, §2.
-/

set_option autoImplicit false

@[expose] public section

open scoped ContDiff
open InnerProductSpace Real

namespace MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation


section P1


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional derivative `D_v f x = f'(x) v`. -/
noncomputable def dirDeriv (v : E) (f : E → ℝ) : E → ℝ := fun x => fderiv ℝ f x v

theorem contDiff_dirDeriv {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (dirDeriv v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dirDeriv_dirDeriv_apply {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v w x : E) :
    dirDeriv v (dirDeriv w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  unfold dirDeriv
  rw [fderiv_clm_apply h1 (differentiableAt_const w)]
  simp

theorem dirDeriv_comm {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v w : E) :
    dirDeriv v (dirDeriv w f) = dirDeriv w (dirDeriv v f) := by
  funext x
  rw [dirDeriv_dirDeriv_apply hf, dirDeriv_dirDeriv_apply hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) v w

variable [FiniteDimensional ℝ E]

/-- Laplacian in the standard orthonormal basis, written with directional derivatives. -/
noncomputable def lap (f : E → ℝ) : E → ℝ := fun x =>
  ∑ i, dirDeriv (stdOrthonormalBasis ℝ E i) (dirDeriv (stdOrthonormalBasis ℝ E i) f) x

theorem laplacian_eq_lap {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : Laplacian.laplacian f = lap f := by
  funext x
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  unfold lap
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, dirDeriv_dirDeriv_apply hf]
  simp

omit [FiniteDimensional ℝ E] in
theorem dirDeriv_sum {ι : Type*} (s : Finset ι) {g : ι → E → ℝ}
    (hg : ∀ i ∈ s, Differentiable ℝ (g i)) (v : E) :
    dirDeriv v (fun x => ∑ i ∈ s, g i x) = fun x => ∑ i ∈ s, dirDeriv v (g i) x := by
  funext x
  unfold dirDeriv
  rw [fderiv_fun_sum (fun i hi => (hg i hi) x)]
  simp

theorem lap_dirDeriv {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    lap (dirDeriv v f) = dirDeriv v (lap f) := by
  set b := stdOrthonormalBasis ℝ E
  have hd : ∀ i ∈ (Finset.univ : Finset _),
      Differentiable ℝ (dirDeriv (b i) (dirDeriv (b i) f)) := fun i _ =>
    (contDiff_dirDeriv (contDiff_dirDeriv hf _) _).differentiable (by simp)
  unfold lap
  rw [dirDeriv_sum _ hd]
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dirDeriv_comm hf (b i) v, dirDeriv_comm (contDiff_dirDeriv hf _) (b i) v]

theorem lap_dirDeriv_eq_zero {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {V : Set E} (hV : IsOpen V)
    (hharm : ∀ x ∈ V, lap f x = 0) (v : E) : ∀ x ∈ V, lap (dirDeriv v f) x = 0 := by
  intro x hx
  rw [lap_dirDeriv hf]
  have : lap f =ᶠ[nhds x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hV.mem_nhds hx) hharm
  unfold dirDeriv
  rw [this.fderiv_eq]
  simp

/-- Iterated directional derivative `D_v^k f`. -/
noncomputable def iterDir (v : E) (k : ℕ) (f : E → ℝ) : E → ℝ := (dirDeriv v)^[k] f

omit [FiniteDimensional ℝ E] in
theorem contDiff_iterDir {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) (k : ℕ) :
    ContDiff ℝ ∞ (iterDir v k f) := by
  induction k with
  | zero => simpa [iterDir] using hf
  | succ k ih =>
    simp only [iterDir, Function.iterate_succ_apply'] at ih ⊢
    exact contDiff_dirDeriv ih v

omit [FiniteDimensional ℝ E] in
theorem iterDir_succ (v : E) (k : ℕ) (f : E → ℝ) :
    iterDir v (k + 1) f = dirDeriv v (iterDir v k f) := by
  simp [iterDir, Function.iterate_succ_apply']

theorem lap_iterDir_eq_zero {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {V : Set E} (hV : IsOpen V)
    (hharm : ∀ x ∈ V, lap f x = 0) (v : E) (k : ℕ) : ∀ x ∈ V, lap (iterDir v k f) x = 0 := by
  induction k with
  | zero => simpa [iterDir] using hharm
  | succ k ih =>
    rw [iterDir_succ]
    exact lap_dirDeriv_eq_zero (contDiff_iterDir hf v k) hV ih v

end P1

section P2


theorem deriv_smoothTransition_eq_zero_of_lt {y : ℝ} (hy : y < 0) :
    deriv smoothTransition y = 0 := by
  have : smoothTransition =ᶠ[nhds y] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds hy) fun z hz =>
      smoothTransition.zero_of_nonpos (le_of_lt hz)
  rw [this.deriv_eq]; simp

theorem deriv_smoothTransition_eq_zero_of_gt {y : ℝ} (hy : 1 < y) :
    deriv smoothTransition y = 0 := by
  have : smoothTransition =ᶠ[nhds y] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz =>
      smoothTransition.one_of_one_le (le_of_lt hz)
  rw [this.deriv_eq]; simp

theorem exists_bound_deriv_smoothTransition :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ y, |deriv smoothTransition y| ≤ S := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
  by_cases h0 : y < 0
  · rw [deriv_smoothTransition_eq_zero_of_lt h0]; simp
  by_cases h1 : 1 < y
  · rw [deriv_smoothTransition_eq_zero_of_gt h1]; simp
  exact (hC y ⟨not_lt.mp h0, not_lt.mp h1⟩).trans (le_max_left _ _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial cutoff: `1` on `closedBall c s`, `0` off `ball c (s + δ)`. -/
noncomputable def cutoff (c : E) (s δ : ℝ) (x : E) : ℝ :=
  smoothTransition (((s + δ) ^ 2 - ‖x - c‖ ^ 2) / ((s + δ) ^ 2 - s ^ 2))

theorem contDiff_cutoff (c : E) (s δ : ℝ) : ContDiff ℝ ∞ (cutoff c s δ) := by
  unfold cutoff
  exact smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _)

omit [InnerProductSpace ℝ E] in
theorem cutoff_nonneg (c : E) (s δ : ℝ) (x : E) : 0 ≤ cutoff c s δ x :=
  smoothTransition.nonneg _

omit [InnerProductSpace ℝ E] in
theorem cutoff_le_one (c : E) (s δ : ℝ) (x : E) : cutoff c s δ x ≤ 1 :=
  smoothTransition.le_one _

omit [InnerProductSpace ℝ E] in
theorem cutoff_eq_one {c : E} {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) {x : E}
    (hx : x ∈ Metric.closedBall c s) : cutoff c s δ x = 1 := by
  unfold cutoff
  apply smoothTransition.one_of_one_le
  have hK : 0 < (s + δ) ^ 2 - s ^ 2 := by nlinarith
  rw [le_div_iff₀ hK]
  have : ‖x - c‖ ≤ s := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
  have : ‖x - c‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
  linarith

omit [InnerProductSpace ℝ E] in
theorem cutoff_eq_zero {c : E} {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) {x : E}
    (hx : s + δ ≤ ‖x - c‖) : cutoff c s δ x = 0 := by
  unfold cutoff
  apply smoothTransition.zero_of_nonpos
  have hK : 0 < (s + δ) ^ 2 - s ^ 2 := by nlinarith
  apply div_nonpos_of_nonpos_of_nonneg _ hK.le
  have : (s + δ) ^ 2 ≤ ‖x - c‖ ^ 2 := pow_le_pow_left₀ (by linarith) hx 2
  linarith

omit [InnerProductSpace ℝ E] in
theorem tsupport_cutoff_subset {c : E} {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) :
    tsupport (cutoff c s δ) ⊆ Metric.closedBall c (s + δ) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra h
  exact hx (cutoff_eq_zero hs hδ (le_of_lt (not_le.mp h)))

omit [InnerProductSpace ℝ E] in
theorem hasCompactSupport_cutoff [ProperSpace E] {c : E} {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) :
    HasCompactSupport (cutoff c s δ) :=
  (isCompact_closedBall c (s + δ)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_cutoff_subset hs hδ)

theorem fderiv_cutoff_apply (c : E) (s δ : ℝ) (x v : E) :
    fderiv ℝ (cutoff c s δ) x v =
      deriv smoothTransition (((s + δ) ^ 2 - ‖x - c‖ ^ 2) / ((s + δ) ^ 2 - s ^ 2)) *
        (-(2 * inner ℝ (x - c) v) / ((s + δ) ^ 2 - s ^ 2)) := by
  set K := (s + δ) ^ 2 - s ^ 2
  set g : E → ℝ := fun y => ((s + δ) ^ 2 - ‖y - c‖ ^ 2) * K⁻¹ with hgdef
  have h1 : HasFDerivAt (fun y : E => ‖y - c‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (x - c) : E →L[ℝ] ℝ)) x := by
    have := ((hasFDerivAt_id x).sub_const c).norm_sq
    simpa using this
  have hg : HasFDerivAt g
      (K⁻¹ • -((2 : ℕ) • (innerSL ℝ (x - c) : E →L[ℝ] ℝ))) x :=
    (h1.const_sub ((s + δ) ^ 2)).mul_const K⁻¹
  have hφ : HasDerivAt smoothTransition (deriv smoothTransition (g x)) (g x) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hcomp := hφ.comp_hasFDerivAt x hg
  have heq : cutoff c s δ = smoothTransition ∘ g := by
    funext y; simp [cutoff, g, K, div_eq_mul_inv]
  rw [heq, hcomp.fderiv]
  have hgx : g x = ((s + δ) ^ 2 - ‖x - c‖ ^ 2) / K := by simp [g, div_eq_mul_inv]
  rw [hgx]
  simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, two_smul, add_apply]
  ring

end P2


section P3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A fixed bound for `|smoothTransition'|`. -/
noncomputable def stBound : ℝ := Classical.choose exists_bound_deriv_smoothTransition

theorem stBound_nonneg : 0 ≤ stBound :=
  (Classical.choose_spec exists_bound_deriv_smoothTransition).1

theorem abs_deriv_smoothTransition_le (y : ℝ) : |deriv smoothTransition y| ≤ stBound :=
  (Classical.choose_spec exists_bound_deriv_smoothTransition).2 y

theorem sum_inner_basis_sq (u : E) :
    ∑ i, (inner ℝ u (stdOrthonormalBasis ℝ E i)) ^ 2 = ‖u‖ ^ 2 := by
  have := (stdOrthonormalBasis ℝ E).sum_inner_mul_inner u u
  rw [real_inner_self_eq_norm_sq] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq, real_inner_comm (stdOrthonormalBasis ℝ E i) u]

theorem sum_fderiv_cutoff_sq_le {c : E} {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) (x : E) :
    ∑ i, (fderiv ℝ (cutoff c s δ) x (stdOrthonormalBasis ℝ E i)) ^ 2 ≤ (2 * stBound / δ) ^ 2 := by
  set K := (s + δ) ^ 2 - s ^ 2 with hK
  have hKpos : 0 < K := by nlinarith
  set φ' := deriv smoothTransition (((s + δ) ^ 2 - ‖x - c‖ ^ 2) / K)
  have hsum : ∑ i, (fderiv ℝ (cutoff c s δ) x (stdOrthonormalBasis ℝ E i)) ^ 2 =
      φ' ^ 2 * (4 / K ^ 2) * ‖x - c‖ ^ 2 := by
    have : ∀ i, (φ' * (-(2 * inner ℝ (x - c) (stdOrthonormalBasis ℝ E i)) / K)) ^ 2 =
        φ' ^ 2 * (4 / K ^ 2) * (inner ℝ (x - c) (stdOrthonormalBasis ℝ E i)) ^ 2 := by
      intro i; field_simp; ring
    have h2 : ∑ i, (fderiv ℝ (cutoff c s δ) x (stdOrthonormalBasis ℝ E i)) ^ 2 =
        ∑ i, φ' ^ 2 * (4 / K ^ 2) * (inner ℝ (x - c) (stdOrthonormalBasis ℝ E i)) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [fderiv_cutoff_apply]; exact this i
    rw [h2, ← Finset.mul_sum, sum_inner_basis_sq]
  rw [hsum]
  by_cases hneg : ((s + δ) ^ 2 - ‖x - c‖ ^ 2) / K < 0
  · rw [show φ' = 0 from deriv_smoothTransition_eq_zero_of_lt hneg]
    have : (0 : ℝ) ≤ (2 * stBound / δ) ^ 2 := sq_nonneg _
    simpa using this
  · have hge : 0 ≤ (s + δ) ^ 2 - ‖x - c‖ ^ 2 := by
      by_contra h
      exact hneg (div_neg_of_neg_of_pos (lt_of_not_ge h) hKpos)
    have hn : ‖x - c‖ ^ 2 ≤ (s + δ) ^ 2 := by linarith
    have hφ : φ' ^ 2 ≤ stBound ^ 2 := by
      have h := abs_deriv_smoothTransition_le (((s + δ) ^ 2 - ‖x - c‖ ^ 2) / K)
      have : |φ'| ^ 2 ≤ stBound ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using this
    have hKd : δ * (s + δ) ≤ K := by rw [hK]; nlinarith
    have hsd : 0 < s + δ := by linarith
    -- 4 (s+δ)^2 / K^2 ≤ 4 / δ^2
    have h4 : (4 / K ^ 2) * ‖x - c‖ ^ 2 ≤ 4 / δ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (δ * (s + δ)) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hKd 2
      nlinarith [sq_nonneg δ, norm_nonneg (x - c)]
    calc φ' ^ 2 * (4 / K ^ 2) * ‖x - c‖ ^ 2 = φ' ^ 2 * ((4 / K ^ 2) * ‖x - c‖ ^ 2) := by ring
      _ ≤ stBound ^ 2 * (4 / δ ^ 2) :=
          mul_le_mul hφ h4 (by positivity) (sq_nonneg _)
      _ = (2 * stBound / δ) ^ 2 := by field_simp; ring

theorem fderiv_apply_sq_le (L : E →L[ℝ] ℝ) (v : E) :
    (L v) ^ 2 ≤ ‖v‖ ^ 2 * ∑ i, (L (stdOrthonormalBasis ℝ E i)) ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  have hv : L v = ∑ i, inner ℝ (b i) v * L (b i) := by
    conv_lhs => rw [← b.sum_repr' v]
    simp [map_sum]
  rw [hv]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => inner ℝ (b i) v) (fun i => L (b i))
  have hn : ∑ i, (inner ℝ (b i) v) ^ 2 = ‖v‖ ^ 2 := by
    rw [← sum_inner_basis_sq v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]
  rwa [hn] at this

end P3


section P4

open MeasureTheory Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fderiv_cutoff_eq_zero {c : E} {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) {x : E}
    (hx : s + δ < ‖x - c‖) : fderiv ℝ (cutoff c s δ) x = 0 := by
  have : cutoff c s δ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    have ho : IsOpen {y : E | s + δ < ‖y - c‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    exact Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy => cutoff_eq_zero hs hδ (le_of_lt hy)
  rw [this.fderiv_eq]; simp

theorem integrable_of_continuous_of_vanish {g : E → ℝ} (hg : Continuous g) (c : E) (R : ℝ)
    (h : ∀ x, R < ‖x - c‖ → g x = 0) : Integrable g := by
  apply hg.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall c R)
  intro x hx
  apply h
  rw [mem_closedBall, dist_eq_norm, not_le] at hx
  exact hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_dirDeriv {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    Continuous (dirDeriv v f) :=
  (contDiff_dirDeriv hf v).continuous

/-- **Caccioppoli inequality** for smooth harmonic functions, one direction at a time. -/
theorem caccioppoli {w : E → ℝ} (hw : ContDiff ℝ ∞ w) {V : Set E}
    (hharm : ∀ x ∈ V, lap w x = 0) {c : E} {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ)
    (hsub : closedBall c (s + δ) ⊆ V) (v : E) :
    ∫ x in closedBall c s, (dirDeriv v w x) ^ 2 ≤
      (4 * stBound * ‖v‖ / δ) ^ 2 * ∫ x in closedBall c (s + δ), (w x) ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  set η := cutoff c s δ with hηdef
  have hη : ContDiff ℝ ∞ η := contDiff_cutoff c s δ
  set f : E → ℝ := fun x => η x * (η x * w x) with hfdef
  have hf : ContDiff ℝ ∞ f := hη.mul (hη.mul hw)
  have hηz : ∀ x, s + δ < ‖x - c‖ → η x = 0 := fun x hx => cutoff_eq_zero hs hδ hx.le
  have hη'z : ∀ x, s + δ < ‖x - c‖ → fderiv ℝ η x = 0 := fun x hx =>
    fderiv_cutoff_eq_zero hs hδ hx
  have hfz : ∀ x, s + δ < ‖x - c‖ → f x = 0 := fun x hx => by simp [f, hηz x hx]
  have hf'z : ∀ x, s + δ < ‖x - c‖ → fderiv ℝ f x = 0 := by
    intro x hx
    have ho : IsOpen {y : E | s + δ < ‖y - c‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have : f =ᶠ[nhds x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy => hfz y hy
    rw [this.fderiv_eq]; simp
  have hfd : ∀ x u, fderiv ℝ f x u =
      2 * η x * fderiv ℝ η x u * w x + η x ^ 2 * fderiv ℝ w x u := by
    intro x u
    have hηd : DifferentiableAt ℝ η x := hη.differentiable (by simp) x
    have hwd : DifferentiableAt ℝ w x := hw.differentiable (by simp) x
    have : fderiv ℝ f x = η x • fderiv ℝ (fun y => η y * w y) x +
        (η x * w x) • fderiv ℝ η x := fderiv_fun_mul hηd (hηd.mul hwd)
    rw [this, fderiv_fun_mul hηd hwd]
    simp
    ring
  -- pointwise objects
  set G : E → ℝ := fun x => ∑ i, (dirDeriv (b i) w x) ^ 2 with hG
  set N : E → ℝ := fun x => ∑ i, (dirDeriv (b i) η x) ^ 2 with hN
  set Q : E → ℝ := fun x => ∑ i, fderiv ℝ f x (b i) * dirDeriv (b i) w x with hQ
  have hcG : Continuous G := continuous_finsetSum _ fun i _ =>
    (continuous_dirDeriv hw (b i)).pow 2
  have hcN : Continuous N := continuous_finsetSum _ fun i _ =>
    (continuous_dirDeriv hη (b i)).pow 2
  have hcf' : ∀ u, Continuous fun x => fderiv ℝ f x u := fun u => continuous_dirDeriv hf u
  have hcQ : Continuous Q := continuous_finsetSum _ fun i _ =>
    (hcf' (b i)).mul (continuous_dirDeriv hw (b i))
  -- ∫ Q = 0 by integration by parts
  have hIBP : ∀ i, ∫ x, f x * fderiv ℝ (dirDeriv (b i) w) x (b i) =
      -∫ x, fderiv ℝ f x (b i) * dirDeriv (b i) w x := by
    intro i
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · exact integrable_of_continuous_of_vanish ((hcf' (b i)).mul (continuous_dirDeriv hw (b i)))
        c (s + δ) fun x hx => by simp [hf'z x hx]
    · exact integrable_of_continuous_of_vanish
        (hf.continuous.mul (continuous_dirDeriv (contDiff_dirDeriv hw (b i)) (b i)))
        c (s + δ) fun x hx => by simp [hfz x hx]
    · exact integrable_of_continuous_of_vanish
        (hf.continuous.mul (continuous_dirDeriv hw (b i)))
        c (s + δ) fun x hx => by simp [hfz x hx]
    · exact fun x _ => hf.differentiable (by simp) x
    · exact fun x _ => (contDiff_dirDeriv hw (b i)).differentiable (by simp) x
  have hQ0 : ∫ x, Q x = 0 := by
    have hint : ∀ i ∈ (Finset.univ : Finset _), Integrable
        (fun x => fderiv ℝ f x (b i) * dirDeriv (b i) w x) := fun i _ =>
      integrable_of_continuous_of_vanish ((hcf' (b i)).mul (continuous_dirDeriv hw (b i)))
        c (s + δ) fun x hx => by simp [hf'z x hx]
    have hint2 : ∀ i ∈ (Finset.univ : Finset _), Integrable
        (fun x => f x * fderiv ℝ (dirDeriv (b i) w) x (b i)) := fun i _ =>
      integrable_of_continuous_of_vanish
        (hf.continuous.mul (continuous_dirDeriv (contDiff_dirDeriv hw (b i)) (b i)))
        c (s + δ) fun x hx => by simp [hfz x hx]
    rw [hQ, integral_finsetSum _ hint]
    simp_rw [← neg_eq_iff_eq_neg.mpr (hIBP _)]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ hint2, neg_eq_zero]
    have : ∀ x, ∑ i, f x * fderiv ℝ (dirDeriv (b i) w) x (b i) = 0 := by
      intro x
      rw [← Finset.mul_sum]
      by_cases hx : x ∈ closedBall c (s + δ)
      · have := hharm x (hsub hx)
        simp only [lap, dirDeriv] at this
        rw [this, mul_zero]
      · rw [mem_closedBall, dist_eq_norm, not_le] at hx
        simp [hfz x hx]
    simp [this]
  -- pointwise lower bound for Q
  have hQlow : ∀ x, (1 / 2) * (η x ^ 2 * G x) - 2 * ((w x) ^ 2 * N x) ≤ Q x := by
    intro x
    simp only [hQ, hG, hN, hfd, dirDeriv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (η x * fderiv ℝ w x (b i) + 2 * (w x * fderiv ℝ η x (b i)))]
  have hiηG : Integrable (fun x => η x ^ 2 * G x) :=
    integrable_of_continuous_of_vanish ((hη.continuous.pow 2).mul hcG) c (s + δ)
      fun x hx => by simp [hηz x hx]
  have hiwN : Integrable (fun x => (w x) ^ 2 * N x) :=
    integrable_of_continuous_of_vanish ((hw.continuous.pow 2).mul hcN) c (s + δ)
      fun x hx => by simp [hN, dirDeriv, hη'z x hx]
  have hkey : ∫ x, η x ^ 2 * G x ≤ 4 * ∫ x, (w x) ^ 2 * N x := by
    have hiQ : Integrable Q := integrable_of_continuous_of_vanish hcQ c (s + δ)
      fun x hx => by simp [hQ, hf'z x hx]
    have h := integral_mono (f := fun x => (1 / 2) * (η x ^ 2 * G x) - 2 * ((w x) ^ 2 * N x))
      ((hiηG.const_mul _).sub (hiwN.const_mul _)) hiQ hQlow
    rw [hQ0, integral_sub (hiηG.const_mul _) (hiwN.const_mul _), integral_const_mul,
      integral_const_mul] at h
    linarith
  -- conclude
  have hS := stBound_nonneg
  calc ∫ x in closedBall c s, (dirDeriv v w x) ^ 2
      = ∫ x in closedBall c s, η x ^ 2 * (dirDeriv v w x) ^ 2 := by
        refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
        simp [η, cutoff_eq_one hs hδ hx]
    _ ≤ ∫ x, η x ^ 2 * (dirDeriv v w x) ^ 2 := by
        apply setIntegral_le_integral
        · exact integrable_of_continuous_of_vanish
            ((hη.continuous.pow 2).mul ((continuous_dirDeriv hw v).pow 2)) c (s + δ)
            fun x hx => by simp [hηz x hx]
        · exact Filter.Eventually.of_forall fun x => by positivity
    _ ≤ ∫ x, ‖v‖ ^ 2 * (η x ^ 2 * G x) := by
        apply integral_mono
        · exact integrable_of_continuous_of_vanish
            ((hη.continuous.pow 2).mul ((continuous_dirDeriv hw v).pow 2)) c (s + δ)
            fun x hx => by simp [hηz x hx]
        · exact hiηG.const_mul _
        · intro x
          have h1 := fderiv_apply_sq_le (fderiv ℝ w x) v
          have h2 : 0 ≤ η x ^ 2 := sq_nonneg _
          simp only [dirDeriv, hG] at h1 ⊢
          nlinarith
    _ = ‖v‖ ^ 2 * ∫ x, η x ^ 2 * G x := integral_const_mul _ _
    _ ≤ ‖v‖ ^ 2 * (4 * ∫ x, (w x) ^ 2 * N x) :=
        mul_le_mul_of_nonneg_left hkey (sq_nonneg _)
    _ = ‖v‖ ^ 2 * (4 * ∫ x in closedBall c (s + δ), (w x) ^ 2 * N x) := by
        congr 2
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
        rw [mem_closedBall, dist_eq_norm, not_le] at hx
        simp [hN, dirDeriv, hη'z x hx]
    _ ≤ ‖v‖ ^ 2 * (4 * ∫ x in closedBall c (s + δ), (w x) ^ 2 * (2 * stBound / δ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (sq_nonneg _)
        refine setIntegral_mono_on hiwN.integrableOn
          (((hw.continuous.pow 2).mul continuous_const).continuousOn.integrableOn_compact
            (isCompact_closedBall c (s + δ))) measurableSet_closedBall fun x _ => ?_
        exact mul_le_mul_of_nonneg_left (sum_fderiv_cutoff_sq_le hs hδ x) (sq_nonneg _)
    _ = (4 * stBound * ‖v‖ / δ) ^ 2 * ∫ x in closedBall c (s + δ), (w x) ^ 2 := by
        rw [integral_mul_const]
        field_simp
        ring

end P4


section P5

open MeasureTheory Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem setIntegral_sq_mono_ball {f : E → ℝ} (hf : Continuous f) (c : E) {r R : ℝ}
    (h : r ≤ R) : ∫ x in closedBall c r, (f x) ^ 2 ≤ ∫ x in closedBall c R, (f x) ^ 2 :=
  setIntegral_mono_set ((hf.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c R))
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x))
    (Filter.Eventually.of_forall (closedBall_subset_closedBall h))

/-- Iterated Caccioppoli: `‖D_v^k u‖_{L²(B_r)} ≤ (Λ ‖v‖ k / r)^k ‖u‖_{L²(B_{2r})}` (squared). -/
theorem iterDir_sq_integral_le {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {V : Set E} (hV : IsOpen V)
    (hharm : ∀ x ∈ V, lap u x = 0) {c : E} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall c (2 * r) ⊆ V) (v : E) (k : ℕ) :
    ∫ x in closedBall c r, (iterDir v k u x) ^ 2 ≤
      ((4 * stBound * ‖v‖ * k / r) ^ 2) ^ k * ∫ x in closedBall c (2 * r), (u x) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa [iterDir] using setIntegral_sq_mono_ball hu.continuous c (by linarith : r ≤ 2 * r)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set δ : ℝ := r / k with hδdef
  have hδ : 0 < δ := div_pos hr hkR
  set A : ℝ := (4 * stBound * ‖v‖ * k / r) ^ 2 with hA
  have hAδ : (4 * stBound * ‖v‖ / δ) ^ 2 = A := by
    rw [hA, hδdef]; field_simp
  have hstep : ∀ j, j ≤ k →
      ∫ x in closedBall c (2 * r - j * δ), (iterDir v j u x) ^ 2 ≤
        A ^ j * ∫ x in closedBall c (2 * r), (u x) ^ 2 := by
    intro j
    induction j with
    | zero => intro _; simp [iterDir]
    | succ j ih =>
      intro hj
      have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      have hs : 0 ≤ 2 * r - (j + 1 : ℕ) * δ := by
        have : ((j + 1 : ℕ) : ℝ) * δ ≤ k * δ := by
          push_cast; exact mul_le_mul_of_nonneg_right hjk hδ.le
        have hkδ : (k : ℝ) * δ = r := by rw [hδdef]; field_simp
        linarith
      have hrad : 2 * r - (j + 1 : ℕ) * δ + δ = 2 * r - j * δ := by push_cast; ring
      have hsub' : closedBall c (2 * r - (j + 1 : ℕ) * δ + δ) ⊆ V := by
        refine (closedBall_subset_closedBall ?_).trans hsub
        rw [hrad]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hc := caccioppoli (contDiff_iterDir hu v j) (lap_iterDir_eq_zero hu hV hharm v j)
        hs hδ hsub' v
      rw [hrad, hAδ, ← iterDir_succ] at hc
      have hA0 : 0 ≤ A := by rw [hA]; positivity
      calc _ ≤ A * ∫ x in closedBall c (2 * r - j * δ), (iterDir v j u x) ^ 2 := hc
        _ ≤ A * (A ^ j * ∫ x in closedBall c (2 * r), (u x) ^ 2) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hA0
        _ = A ^ (j + 1) * ∫ x in closedBall c (2 * r), (u x) ^ 2 := by ring
  have := hstep k le_rfl
  have hkδ : 2 * r - (k : ℝ) * δ = r := by rw [hδdef]; field_simp; ring
  rwa [hkδ] at this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Derivative of `D_v^j u` along the line `s ↦ x + s v`. -/
theorem hasDerivAt_iterDir_line {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x v : E) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => iterDir v j u (x + s • v)) (iterDir v (j + 1) u (x + s • v)) s := by
  have hg : HasFDerivAt (iterDir v j u) (fderiv ℝ (iterDir v j u) (x + s • v)) (x + s • v) :=
    ((contDiff_iterDir hu v j).differentiable (by simp) _).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have := hg.comp_hasDerivAt s hl
  rw [iterDir_succ]
  exact this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_iterDir_line {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x v : E) (j : ℕ) :
    Continuous (fun s : ℝ => iterDir v j u (x + s • v)) :=
  (contDiff_iterDir hu v j).continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Taylor's formula with integral remainder along a line, when the first `n+1` directional
derivatives vanish at the base point. -/
theorem eq_integral_of_iterDir_eq_zero {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x v : E) (n : ℕ)
    (hz : ∀ j ≤ n, iterDir v j u x = 0) (t : ℝ) :
    u (x + t • v) = ∫ s in (0 : ℝ)..t,
      (t - s) ^ n / (n.factorial : ℝ) * iterDir v (n + 1) u (x + s • v) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_iterDir_line hu x v 0 s)
      ((continuous_iterDir_line hu x v 1).intervalIntegrable _ _)]
    have h0 := hz 0 le_rfl
    simp only [iterDir, Function.iterate_zero, id] at h0 ⊢
    simp [h0]
  | succ n ih =>
    rw [ih fun j hj => hz j (Nat.le_succ_of_le hj)]
    -- integrate by parts
    set U : ℝ → ℝ := fun s => -((t - s) ^ (n + 1) / ((n + 1).factorial : ℝ))
    have hU : ∀ s, HasDerivAt U ((t - s) ^ n / (n.factorial : ℝ)) s := by
      intro s
      have h1 := (hasDerivAt_pow (n + 1) (t - s)).comp s ((hasDerivAt_id s).const_sub t)
      have h2 := (h1.div_const ((n + 1).factorial : ℝ)).neg
      refine h2.congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := t)
      (u := U) (v := fun s => iterDir v (n + 1) u (x + s • v))
      (fun s _ => hU s) (fun s _ => hasDerivAt_iterDir_line hu x v (n + 1) s)
      ((continuous_const.sub continuous_id |>.pow n |>.div_const _).intervalIntegrable _ _)
      ((continuous_iterDir_line hu x v (n + 2)).intervalIntegrable _ _)
    have hz1 : iterDir v (n + 1) u x = 0 := hz (n + 1) le_rfl
    simp only [U, zero_smul, add_zero, sub_self, hz1] at hibp
    have : ∫ s in (0 : ℝ)..t, (t - s) ^ n / (n.factorial : ℝ) *
        iterDir v (n + 1) u (x + s • v) =
        -∫ s in (0 : ℝ)..t, -((t - s) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          iterDir v (n + 1 + 1) u (x + s • v) := by
      rw [hibp]; simp
    rw [this, ← intervalIntegral.integral_neg]
    congr 1
    funext s
    ring

end P5


section P6

open MeasureTheory Metric Set

/-- Weighted Cauchy–Schwarz on an interval. -/
theorem sq_intervalIntegral_mul_le {w g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hw : Continuous w)
    (hg : Continuous g) (hw0 : ∀ s ∈ Icc 0 t, 0 ≤ w s) (hW : 0 < ∫ s in (0 : ℝ)..t, w s) :
    (∫ s in (0 : ℝ)..t, w s * g s) ^ 2 ≤
      (∫ s in (0 : ℝ)..t, w s) * ∫ s in (0 : ℝ)..t, w s * g s ^ 2 := by
  set W := ∫ s in (0 : ℝ)..t, w s
  set I := ∫ s in (0 : ℝ)..t, w s * g s
  set J := ∫ s in (0 : ℝ)..t, w s * g s ^ 2
  set l := I / W
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..t, w s * (g s - l) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s hs => mul_nonneg (hw0 s hs) (sq_nonneg _)
  have hexp : ∫ s in (0 : ℝ)..t, w s * (g s - l) ^ 2 = J - 2 * l * I + l ^ 2 * W := by
    have e : ∀ s, w s * (g s - l) ^ 2 = w s * g s ^ 2 - 2 * l * (w s * g s) + l ^ 2 * w s := by
      intro s; ring
    simp_rw [e]
    have i1 : IntervalIntegrable (fun s => w s * g s ^ 2) volume 0 t :=
      (hw.mul (hg.pow 2)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => 2 * l * (w s * g s)) volume 0 t :=
      (continuous_const.mul (hw.mul hg)).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun s => l ^ 2 * w s) volume 0 t :=
      (continuous_const.mul hw).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hexp] at h0
  have : l * I = I ^ 2 / W := by simp only [l]; ring
  have h2 : l ^ 2 * W = I ^ 2 / W := by simp only [l]; field_simp
  have h3 : 0 ≤ J - I ^ 2 / W := by nlinarith
  have h4 : I ^ 2 / W ≤ J := by linarith
  rw [div_le_iff₀ hW] at h4
  linarith

theorem integral_taylor_weight (n : ℕ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ n / (n.factorial : ℝ) =
      t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun s => s ^ n) t, integral_pow]
  rw [Nat.factorial_succ]
  push_cast
  simp only [sub_self, sub_zero]
  rw [zero_pow (Nat.succ_ne_zero n)]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem setIntegral_translate_closedBall {h : E → ℝ} (y a : E) (ρ : ℝ) :
    ∫ z in closedBall y ρ, h (z + a) = ∫ z in closedBall (y + a) ρ, h z := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  rw [← integral_add_right_eq_self (μ := volume) (fun z => (closedBall (y + a) ρ).indicator h z) a]
  congr 1
  funext z
  by_cases hz : z ∈ closedBall y ρ
  · have : z + a ∈ closedBall (y + a) ρ := by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      simpa using hz
    simp [indicator_of_mem hz, indicator_of_mem this]
  · have : z + a ∉ closedBall (y + a) ρ := by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      simpa using hz
    simp [indicator_of_notMem hz, indicator_of_notMem this]

/-- **L² propagation along a direction.** If `u` and its first `n` derivatives along `v` vanish
on `closedBall y ρ`, then the translate `u(· + t v)` is small in `L²(closedBall y ρ)`. -/
theorem sq_integral_translate_le {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (v : E) (n : ℕ) {y : E}
    {ρ t : ℝ} (ht : 0 < t) (hz : ∀ z ∈ closedBall y ρ, ∀ j ≤ n, iterDir v j u z = 0)
    {c : E} {r : ℝ} (hsub : ∀ s ∈ Icc 0 t, closedBall (y + s • v) ρ ⊆ closedBall c r) :
    ∫ z in closedBall y ρ, (u (z + t • v)) ^ 2 ≤
      (t ^ (n + 1) / ((n + 1).factorial : ℝ)) ^ 2 *
        ∫ x in closedBall c r, (iterDir v (n + 1) u x) ^ 2 := by
  set D := iterDir v (n + 1) u with hD
  have hDc : Continuous D := (contDiff_iterDir hu v (n + 1)).continuous
  set w : ℝ → ℝ := fun s => (t - s) ^ n / (n.factorial : ℝ) with hw
  have hwc : Continuous w := (continuous_const.sub continuous_id).pow n |>.div_const _
  set W := t ^ (n + 1) / ((n + 1).factorial : ℝ) with hWdef
  have hWpos : 0 < W := by positivity
  have hWeq : ∫ s in (0 : ℝ)..t, w s = W := integral_taylor_weight n t
  set J := ∫ x in closedBall c r, (D x) ^ 2
  set F : E → ℝ → ℝ := fun z s => w s * (D (z + s • v)) ^ 2 with hF
  have hFc : Continuous (Function.uncurry F) := by
    apply Continuous.mul (hwc.comp continuous_snd)
    exact (hDc.comp (continuous_fst.add (continuous_snd.smul continuous_const))).pow 2
  -- pointwise Cauchy–Schwarz
  have hpt : ∀ z ∈ closedBall y ρ, (u (z + t • v)) ^ 2 ≤ W * ∫ s in (0 : ℝ)..t, F z s := by
    intro z hzm
    rw [eq_integral_of_iterDir_eq_zero hu z v n (hz z hzm) t, ← hWeq]
    exact sq_intervalIntegral_mul_le ht.le hwc
      (hDc.comp (continuous_const.add (continuous_id.smul continuous_const)))
      (fun s hs => by have : 0 ≤ t - s := by linarith [hs.2]
                      positivity)
      (by rw [hWeq]; exact hWpos)
  have hcomp : IsCompact (closedBall y ρ) := isCompact_closedBall y ρ
  have hG : Continuous fun z => ∫ s in (0 : ℝ)..t, F z s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc 0 t
  calc ∫ z in closedBall y ρ, (u (z + t • v)) ^ 2
      ≤ ∫ z in closedBall y ρ, W * ∫ s in (0 : ℝ)..t, F z s := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_closedBall hpt
        · exact ((hu.continuous.comp (continuous_id.add continuous_const)).pow 2).continuousOn
            |>.integrableOn_compact hcomp
        · exact (continuous_const.mul hG).continuousOn.integrableOn_compact hcomp
    _ = W * ∫ s in (0 : ℝ)..t, ∫ z in closedBall y ρ, F z s := by
        rw [integral_const_mul]
        congr 1
        simp_rw [intervalIntegral.integral_of_le ht.le]
        apply integral_integral_swap
        rw [Measure.prod_restrict]
        exact (hFc.continuousOn.integrableOn_compact (hcomp.prod isCompact_Icc)).mono_set
          (prod_mono le_rfl Ioc_subset_Icc_self)
    _ ≤ W * ∫ s in (0 : ℝ)..t, w s * J := by
        refine mul_le_mul_of_nonneg_left ?_ hWpos.le
        refine intervalIntegral.integral_mono_on ht.le ?_ ?_ ?_
        · exact (continuous_parametric_integral_of_continuous
            (f := fun s z => F z s) (hFc.comp continuous_swap) hcomp).intervalIntegrable _ _
        · exact (hwc.mul continuous_const).intervalIntegrable _ _
        · intro s hs
          have hw0 : 0 ≤ w s := by
            have : 0 ≤ t - s := by linarith [hs.2]
            simp only [hw]; positivity
          simp only [hF]
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ hw0
          rw [setIntegral_translate_closedBall (h := fun x => (D x) ^ 2) y (s • v) ρ]
          exact setIntegral_mono_set
            ((hDc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c r))
            (Filter.Eventually.of_forall fun x => sq_nonneg (D x))
            (Filter.Eventually.of_forall (hsub s hs))
    _ = W ^ 2 * J := by
        rw [intervalIntegral.integral_mul_const, hWeq]; ring

end P6


section P7

open MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem iterDir_eq_zero_of_eqOn {u : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hz : ∀ z ∈ U, u z = 0) (v : E) (j : ℕ) : ∀ z ∈ U, iterDir v j u z = 0 := by
  induction j with
  | zero => simpa [iterDir] using hz
  | succ j ih =>
    intro z hzU
    rw [iterDir_succ]
    have : iterDir v j u =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hzU) ih
    unfold dirDeriv
    rw [this.fderiv_eq]; simp

theorem pow_div_factorial_mul_le (k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    ((k : ℝ) ^ k / (k.factorial : ℝ)) * q ^ k ≤ (q * exp 1) ^ k := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  rw [mul_pow, exp_one_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hq k)

/-- The propagation radius used in the unique continuation argument. -/
noncomputable def propRadius (r : ℝ) : ℝ := r / (2 * (4 * stBound * exp 1 + 1))

theorem propRadius_pos {r : ℝ} (hr : 0 < r) : 0 < propRadius r := by
  unfold propRadius
  have := stBound_nonneg
  positivity

/-- **One propagation step.** If `u` vanishes on `ball y ρ'` with `ρ < ρ'`, and the tube swept by
`closedBall y ρ` in direction `v` (unit) up to time `t ≤ propRadius r` stays in `closedBall x₀ r`,
where `closedBall x₀ (2 r) ⊆ V`, then `u (z + t v) = 0` for `z ∈ ball y ρ`. -/
theorem eq_zero_translate {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {V : Set E} (hV : IsOpen V)
    (hharm : ∀ x ∈ V, lap u x = 0) {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall x₀ (2 * r) ⊆ V) {y : E} {ρ ρ' : ℝ} (hρρ' : ρ < ρ')
    (hzero : ∀ z ∈ ball y ρ', u z = 0) {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t)
    (htT : t ≤ propRadius r) (hgeo : ∀ s ∈ Icc 0 t, closedBall (y + s • v) ρ ⊆ closedBall x₀ r) :
    ∀ z ∈ ball y ρ, u (z + t • v) = 0 := by
  set Λ := 4 * stBound with hΛ
  have hΛ0 : 0 ≤ Λ := by have := stBound_nonneg; positivity
  set M := ∫ x in closedBall x₀ (2 * r), (u x) ^ 2
  set I := ∫ z in closedBall y ρ, (u (z + t • v)) ^ 2 with hI
  have hz : ∀ z ∈ closedBall y ρ, ∀ j, iterDir v j u z = 0 := fun z hz' j =>
    iterDir_eq_zero_of_eqOn isOpen_ball hzero v j z (closedBall_subset_ball hρρ' hz')
  set q : ℝ := t * Λ / r with hq
  have hq0 : 0 ≤ q := by positivity
  have hqe : q * exp 1 ≤ 1 / 2 := by
    have h1 : t * Λ * exp 1 ≤ propRadius r * Λ * exp 1 := by
      have := exp_pos 1
      gcongr
    have h2 : propRadius r * Λ * exp 1 ≤ r / 2 := by
      unfold propRadius
      rw [← hΛ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [exp_pos 1]
    rw [hq, div_mul_eq_mul_div, div_le_iff₀ hr]
    linarith
  -- the integral is bounded by (1/4)^k M for every k ≥ 1
  have hbound : ∀ n : ℕ, I ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 * M := by
    intro n
    have h1 := sq_integral_translate_le hu v n ht (fun z hz' j _ => hz z hz' j) hgeo
    have h2 := iterDir_sq_integral_le hu hV hharm hr hsub v (n + 1)
    rw [hv, mul_one] at h2
    have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_closedBall fun x _ => sq_nonneg _
    have hk : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hW : t ^ (n + 1) / ((n + 1).factorial : ℝ) * (Λ * (n + 1 : ℕ) / r) ^ (n + 1) ≤
        (1 / 2) ^ (n + 1) := by
      have e : t ^ (n + 1) / ((n + 1).factorial : ℝ) * (Λ * (n + 1 : ℕ) / r) ^ (n + 1) =
          (((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) * q ^ (n + 1) := by
        rw [hq]; field_simp; ring
      rw [e]
      refine (pow_div_factorial_mul_le (n + 1) hq0).trans ?_
      exact pow_le_pow_left₀ (by positivity) hqe _
    have hW0 : 0 ≤ t ^ (n + 1) / ((n + 1).factorial : ℝ) * (Λ * (n + 1 : ℕ) / r) ^ (n + 1) := by
      positivity
    calc I ≤ (t ^ (n + 1) / ((n + 1).factorial : ℝ)) ^ 2 *
          ∫ x in closedBall x₀ r, (iterDir v (n + 1) u x) ^ 2 := h1
      _ ≤ (t ^ (n + 1) / ((n + 1).factorial : ℝ)) ^ 2 *
          (((Λ * (n + 1 : ℕ) / r) ^ 2) ^ (n + 1) * M) := by
          gcongr
      _ = (t ^ (n + 1) / ((n + 1).factorial : ℝ) * (Λ * (n + 1 : ℕ) / r) ^ (n + 1)) ^ 2 * M := by
          ring_nf
      _ ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 * M := by gcongr
  have hI0 : I ≤ 0 := by
    have hlim : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 * M) atTop (𝓝 (0 * M)) := by
      apply Tendsto.mul_const
      have : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      simpa using this.pow 2
    rw [zero_mul] at hlim
    exact ge_of_tendsto' hlim hbound
  have hcont : Continuous fun z => (u (z + t • v)) ^ 2 :=
    (hu.continuous.comp (continuous_id.add continuous_const)).pow 2
  have hae : (fun z => (u (z + t • v)) ^ 2) =ᵐ[volume.restrict (closedBall y ρ)] 0 := by
    have hnn : 0 ≤ᵐ[volume.restrict (closedBall y ρ)] fun z => (u (z + t • v)) ^ 2 :=
      Eventually.of_forall fun z => sq_nonneg _
    have hint : IntegrableOn (fun z => (u (z + t • v)) ^ 2) (closedBall y ρ) :=
      hcont.continuousOn.integrableOn_compact (isCompact_closedBall y ρ)
    exact (setIntegral_eq_zero_iff_of_nonneg_ae hnn hint).mp
      (le_antisymm hI0 (setIntegral_nonneg measurableSet_closedBall fun _ _ => sq_nonneg _))
  have hae' : (fun z => (u (z + t • v)) ^ 2) =ᵐ[volume.restrict (ball y ρ)] 0 :=
    ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hae
  intro z hzb
  have := Measure.eqOn_open_of_ae_eq hae' isOpen_ball hcont.continuousOn
    continuous_const.continuousOn hzb
  simpa using this

/-- **Unique continuation for harmonic functions** (smooth version). A smooth function on a
finite-dimensional real inner product space that is harmonic on a preconnected open set `V` and
vanishes on a nonempty open subset of `V` vanishes on all of `V`. -/
theorem eq_zero_of_harmonic_of_eq_zero_on_open {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {V : Set E}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hharm : ∀ x ∈ V, Laplacian.laplacian u x = 0)
    {W : Set E} (hW : IsOpen W) (hWV : W ⊆ V) (hWne : W.Nonempty)
    (hzero : ∀ x ∈ W, u x = 0) : ∀ x ∈ V, u x = 0 := by
  have hlap : ∀ x ∈ V, lap u x = 0 := fun x hx => by rw [← laplacian_eq_lap hu]; exact hharm x hx
  set Z : Set E := {x | ∀ᶠ y in 𝓝 x, u y = 0} with hZ
  have hZo : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hWZ : W ⊆ Z := fun x hx => Filter.eventually_of_mem (hW.mem_nhds hx) hzero
  have hVZ : V ⊆ Z := by
    refine hVc.subset_of_closure_inter_subset hZo ?_ ?_
    · obtain ⟨x, hx⟩ := hWne
      exact ⟨x, hWV hx, hWZ hx⟩
    rintro x₀ ⟨hx₀c, hx₀V⟩
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV x₀ hx₀V
    set r := ε / 4 with hr
    have hr0 : 0 < r := by positivity
    have hsub : closedBall x₀ (2 * r) ⊆ V :=
      (closedBall_subset_ball (by rw [hr]; linarith)).trans hεV
    set T := min (propRadius r) (r / 2) with hT
    have hT0 : 0 < T := lt_min (propRadius_pos hr0) (by positivity)
    set m := min (propRadius r) r / 4 with hm
    have hm0 : 0 < m := by have := propRadius_pos hr0; positivity
    have hmT : m < T := by
      rw [hm, hT]
      rcases le_total (propRadius r) r with h | h
      · rw [min_eq_left h]
        rcases le_total (propRadius r) (r / 2) with h' | h'
        · rw [min_eq_left h']; linarith [propRadius_pos hr0]
        · rw [min_eq_right h']; linarith
      · rw [min_eq_right h]
        have : r / 2 ≤ propRadius r := by linarith
        rw [min_eq_right this]; linarith
    have hmr : m ≤ r / 4 := by
      rw [hm]; have := min_le_right (propRadius r) r; linarith
    obtain ⟨y, hyZ, hyd⟩ := Metric.mem_closure_iff.mp hx₀c m hm0
    obtain ⟨ρ', hρ'0, hρ'⟩ := Metric.eventually_nhds_iff_ball.mp hyZ
    set ρ := min (ρ' / 2) (r / 4) with hρ
    have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
    have hρρ' : ρ < ρ' := (min_le_left _ _).trans_lt (by linarith)
    have hρr : ρ ≤ r / 4 := min_le_right _ _
    have hball : ∀ z ∈ ball y T, u z = 0 := by
      intro z hz
      by_cases hzy : z = y
      · subst hzy; exact hρ' z (mem_ball_self hρ'0)
      set t := ‖z - y‖ with ht
      have ht0 : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
      have htT : t < T := by rwa [mem_ball, dist_eq_norm] at hz
      set v := t⁻¹ • (z - y) with hvdef
      have hv : ‖v‖ = 1 := by
        rw [hvdef, norm_smul, norm_inv, norm_norm, ← ht, inv_mul_cancel₀ ht0.ne']
      have htv : t • v = z - y := by
        rw [hvdef, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      have hgeo : ∀ s ∈ Icc 0 t, closedBall (y + s • v) ρ ⊆ closedBall x₀ r := by
        intro s hs
        apply closedBall_subset_closedBall'
        have h1 : dist (y + s • v) x₀ ≤ dist y x₀ + s := by
          calc dist (y + s • v) x₀ ≤ dist (y + s • v) y + dist y x₀ := dist_triangle _ _ _
            _ = s + dist y x₀ := by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
                  Real.norm_of_nonneg hs.1]
            _ = dist y x₀ + s := by ring
        have h2 : dist y x₀ < m := by rw [dist_comm]; exact hyd
        have h3 : s ≤ r / 2 := hs.2.trans (htT.le.trans (min_le_right _ _))
        linarith
      have := eq_zero_translate hu hV hlap hr0 hsub hρρ' hρ' hv ht0
        (htT.le.trans (min_le_left _ _)) hgeo y (mem_ball_self hρ0)
      rwa [htv, add_sub_cancel] at this
    have hx₀b : x₀ ∈ ball y T := by
      rw [mem_ball]
      exact hyd.trans hmT
    exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₀b) hball
  intro x hx
  exact (hVZ hx).self_of_nhds

/-- **Identity theorem for harmonic functions.** Two smooth functions harmonic on a preconnected
open set `V` that agree on a nonempty open subset of `V` agree on `V`. -/
theorem eqOn_of_harmonic_of_eqOn_open {u₁ u₂ : E → ℝ} (hu₁ : ContDiff ℝ ∞ u₁)
    (hu₂ : ContDiff ℝ ∞ u₂) {V : Set E} (hV : IsOpen V) (hVc : IsPreconnected V)
    (hh₁ : ∀ x ∈ V, Laplacian.laplacian u₁ x = 0) (hh₂ : ∀ x ∈ V, Laplacian.laplacian u₂ x = 0)
    {W : Set E} (hW : IsOpen W) (hWV : W ⊆ V) (hWne : W.Nonempty)
    (heq : ∀ x ∈ W, u₁ x = u₂ x) : ∀ x ∈ V, u₁ x = u₂ x := by
  have hsub : ContDiff ℝ ∞ (u₁ - u₂) := hu₁.sub hu₂
  have hh : ∀ x ∈ V, Laplacian.laplacian (u₁ - u₂) x = 0 := by
    intro x hx
    rw [(hu₁.contDiffAt.of_le (by simp)).laplacian_sub (hu₂.contDiffAt.of_le (by simp)),
      hh₁ x hx, hh₂ x hx, sub_zero]
  have := eq_zero_of_harmonic_of_eq_zero_on_open hsub hV hVc hh hW hWV hWne
    (fun x hx => by simp [heq x hx])
  intro x hx
  exact sub_eq_zero.mp (this x hx)

end P7

end MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation
