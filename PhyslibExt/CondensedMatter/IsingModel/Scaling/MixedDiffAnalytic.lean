/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.MixedDiffDeriv
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.MixedDiffMollify
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.MixedDiffTaylor

/-!
# Factorial mixed-difference bounds imply real analyticity

`analyticOnNhd_of_mixedDiff`: a function on an open set `U` of a finite-dimensional real space
that is continuous on `U` and has local factorial mixed-difference bounds (`MixedDiffFact`) is
real analytic on `U`. This is the D-chain target pinned for the 3D Ising `SepAnalytic` line; it is
pure real analysis (nothing about the Ising model is used).

Proof at `x₀ ∈ U`: cut `f` off to a closed ball `closedBall x₀ R₀ ⊆ U` and mollify with normed
bumps of radius `s / (i + 2)`, `s = R₀ / 3` (rung D2, `mdiff_convolution_bound`); the mollified
functions are `C^∞` with the same mixed-difference bounds on `ball x₀ s`, hence (rung D1,
`norm_iteratedFDeriv_le_of_mdiff`) `‖D^k g_i‖ ≤ |A| (C (k+1))^k ≤ |A| e (e C)^k k!` with
`C = |B| + 1` (`pow_div_factorial_le_exp`); they converge to `f` pointwise on `ball x₀ s`, and
rung D3 (`analyticAt_of_tendsto_smooth`) gives `AnalyticAt ℝ f x₀`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepAnalytic

open Finset Metric MeasureTheory Filter Topology Nat
open scoped ContDiff

/-- `(C (m+1))^m ≤ e (e C)^m m!`. -/
theorem pow_succ_pow_le_factorial (C : ℝ) (hC : 0 ≤ C) (m : ℕ) :
    (C * (m + 1)) ^ m ≤ Real.exp 1 * (Real.exp 1 * C) ^ m * m ! := by
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  have h := Real.pow_div_factorial_le_exp (x := ((m : ℝ) + 1)) (by positivity) (m + 1)
  have e1 : ((m : ℝ) + 1) ^ (m + 1) / ((m + 1) ! : ℕ) = ((m : ℝ) + 1) ^ m / m ! := by
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  rw [e1, div_le_iff₀ hf] at h
  have e2 : Real.exp ((m : ℝ) + 1) = Real.exp 1 * Real.exp 1 ^ m := by
    rw [Real.exp_one_pow, ← Real.exp_add]; ring_nf
  rw [e2] at h
  calc (C * (m + 1)) ^ m = C ^ m * ((m : ℝ) + 1) ^ m := mul_pow _ _ _
    _ ≤ C ^ m * (Real.exp 1 * Real.exp 1 ^ m * m !) := by gcongr
    _ = Real.exp 1 * (Real.exp 1 * C) ^ m * m ! := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Factorial mixed-difference bounds imply real analyticity** (D-chain target). -/
theorem analyticOnNhd_of_mixedDiff {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContinuousOn f U) (h : MixedDiffFact f U) : AnalyticOnNhd ℝ f U := by
  intro x₀ hx₀
  obtain ⟨r, hr, A, B, ρ, hρ, hbd⟩ := h x₀ hx₀
  obtain ⟨rU, hrU, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set R₀ : ℝ := min r rU / 2 with hR₀
  have hR₀pos : 0 < R₀ := by positivity
  have hR₀r : R₀ < r := by
    have := min_le_left r rU; rw [hR₀]; linarith
  have hR₀U : closedBall x₀ R₀ ⊆ U := fun z hz =>
    hball (mem_ball.2 ((mem_closedBall.1 hz).trans_lt (by
      have := min_le_right r rU; rw [hR₀]; linarith)))
  set s : ℝ := R₀ / 3 with hs
  have hspos : 0 < s := by positivity
  set ρ' : ℝ := min ρ (R₀ / 3) with hρ'
  have hρ'pos : 0 < ρ' := lt_min hρ (by positivity)
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let G : E → ℝ := (closedBall x₀ R₀).indicator f
  have hGf : ∀ z ∈ closedBall x₀ R₀, G z = f z := fun z hz => Set.indicator_of_mem hz f
  have hGi : Integrable G μ :=
    (integrable_indicator_iff measurableSet_closedBall).2
      ((hf.mono hR₀U).integrableOn_compact (isCompact_closedBall x₀ R₀))
  -- normed bumps of radius `s / (i + 2)`
  let bmp : ℕ → ContDiffBump (0 : E) := fun i =>
    ⟨s / ((i + 2 : ℕ) : ℝ) / 2, s / ((i + 2 : ℕ) : ℝ), by positivity, half_lt_self (by positivity)⟩
  have hbmps : ∀ i, (bmp i).rOut ≤ s := fun i =>
    div_le_self hspos.le (by exact_mod_cast (by omega : 1 ≤ i + 2))
  let g : ℕ → E → ℝ := fun i y => ∫ t, (bmp i).normed μ t * G (y - t) ∂μ
  have hgconv : ∀ i, g i = convolution ((bmp i).normed μ) G (ContinuousLinearMap.lsmul ℝ ℝ) μ := by
    intro i; funext y; simp [g, convolution_def]
  have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i => by
    rw [hgconv]
    exact HasCompactSupport.contDiff_convolution_left _ (bmp i).hasCompactSupport_normed
      (bmp i).contDiff_normed hGi.locallyIntegrable
  -- mixed-difference bounds of the mollified functions on `ball x₀ s`
  set C : ℝ := |B| + 1 with hC
  have hC0 : 0 ≤ C := by positivity
  have hmd : ∀ i (m : ℕ) (h : Fin m → E), (∀ l, ‖h l‖ ≤ ρ' / (m + 1)) → ∀ x ∈ ball x₀ s,
      |mdiff (g i) h x| ≤ |A| * (C * (m + 1)) ^ m * ∏ l, ‖h l‖ := by
    intro i m h hh x hx
    refine mdiff_convolution_bound hGi (bmp i) (hbmps i) h x fun y hy => ?_
    have hyx₀ : dist y x₀ < 2 * s := by
      have := dist_triangle y x x₀
      rw [mem_ball] at hx hy; linarith
    have hsum : ∑ l, ‖h l‖ ≤ ρ' := by
      calc ∑ l, ‖h l‖ ≤ ∑ _l : Fin m, ρ' / (m + 1) := sum_le_sum fun l _ => hh l
        _ = m * (ρ' / (m + 1)) := by simp
        _ ≤ ρ' := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
    rw [mdiff_congr_ball hGf h y (by
      have := min_le_right ρ (R₀ / 3); rw [← hρ'] at this; linarith)]
    have hh' : ∀ l, ‖h l‖ ≤ ρ / (m + 1) := fun l =>
      (hh l).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
    refine (hbd m h hh' y (mem_ball.2 (by linarith))).trans
      (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => norm_nonneg _))
    calc A * (B * (m + 1)) ^ m ≤ |A * (B * (m + 1)) ^ m| := le_abs_self _
      _ = |A| * |B * (m + 1)| ^ m := by rw [abs_mul, abs_pow]
      _ ≤ |A| * (C * (m + 1)) ^ m := by
        gcongr
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
        gcongr
        linarith
  -- factorial derivative bounds (rung D1)
  have hder : ∀ i (k : ℕ), ∀ z ∈ ball x₀ s, ‖iteratedFDeriv ℝ k (g i) z‖ ≤
      (|A| * Real.exp 1) * (Real.exp 1 * C) ^ k * k ! := by
    intro i k z hz
    refine (norm_iteratedFDeriv_le_of_mdiff k (hgs i) (by positivity)
      (div_pos hρ'pos (by positivity)) fun h hh => hmd i k h hh z hz).trans ?_
    calc |A| * (C * (k + 1)) ^ k ≤ |A| * (Real.exp 1 * (Real.exp 1 * C) ^ k * k !) :=
          mul_le_mul_of_nonneg_left (pow_succ_pow_le_factorial C hC0 k) (abs_nonneg A)
      _ = _ := by ring
  -- pointwise convergence on `ball x₀ s`
  have hlim : ∀ y : E, ‖y‖ < s → Tendsto (fun i => g i (x₀ + y)) atTop (𝓝 (f (x₀ + y))) := by
    intro y hy
    have hmem : x₀ + y ∈ ball x₀ R₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
    have hfc : ContinuousAt f (x₀ + y) :=
      hf.continuousAt (hU.mem_nhds (hR₀U (ball_subset_closedBall hmem)))
    have hGc : ContinuousAt G (x₀ + y) := hfc.congr
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hmem) fun z hz =>
        (hGf z (ball_subset_closedBall hz)).symm)
    have hrOut : Tendsto (fun i => (bmp i).rOut) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat s).comp (tendsto_add_atTop_nat 2)
    have := ContDiffBump.convolution_tendsto_right (μ := μ) (g := fun _ => G)
      (k := fun _ => x₀ + y) hrOut (Eventually.of_forall fun _ => hGi.aestronglyMeasurable)
      (hGc.tendsto.comp tendsto_snd) tendsto_const_nhds
    rw [hGf _ (ball_subset_closedBall hmem)] at this
    simpa [← hgconv] using this
  exact analyticAt_of_tendsto_smooth hgs hspos (by positivity) hder hlim

end StatMech.Ising.Scaling.SepAnalytic
