/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.LaunchKernelAmp3D

/-!
# Tests for `LaunchKernelAmp3D`
-/

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.BoxCommutatorTranslationKernel3D
open MathlibExt.Analysis.Scattering.LaunchKernelAmp3D

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ## A concrete instance: `A = 1`, constant bending, a bump slope cut-off -/

/-- The horizontal projection `v ↦ (v₀, v₁)`. -/
noncomputable def horiz : E3 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

theorem horiz_apply (v : E3) : horiz v = !₂[v 0, v 1] := rfl

theorem norm_le_horiz (v : E3) : ‖v‖ ≤ 1 * (‖horiz v‖ + |v 2|) := by
  rw [one_mul, horiz_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  simp
  set a := v 0 ^ 2 + v 1 ^ 2
  have ha : 0 ≤ a := by positivity
  have h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ (Real.sqrt a + |v 2|) ^ 2 := by
    have := Real.sq_sqrt ha
    nlinarith [Real.sqrt_nonneg a, abs_nonneg (v 2), sq_abs (v 2)]
  calc Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ Real.sqrt ((Real.sqrt a + |v 2|) ^ 2) :=
        Real.sqrt_le_sqrt h
    _ = Real.sqrt a + |v 2| := Real.sqrt_sq (by positivity)

/-- A bump on `ℝ`: `1` on `[-1, 1]`, `0` outside `(-2, 2)`. -/
noncomputable def bumpR : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

theorem bumpR_deriv : ∃ M, ∀ l, |deriv bumpR l| ≤ M := by
  have hb : ContDiff ℝ 1 bumpR := bumpR.contDiff
  have hcs : HasCompactSupport (deriv bumpR) := bumpR.hasCompactSupport.deriv
  have hcont : Continuous (deriv bumpR) := hb.continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcs
  exact ⟨M, fun l => by simpa using hM l⟩

theorem bumpR_zero (l : ℝ) (hl : 2 ≤ |l|) : bumpR l = 0 := by
  refine bumpR.zero_of_le_dist ?_
  simpa [bumpR, Real.dist_eq] using hl

/-- **K2 applies**: the launch amplitude for `A = 1`, `β = 1` and the bump cut-off has the
bounds `TransAmp` needs. -/
example : ∃ A₀ A₁ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧
    (∀ v, |launchAmp horiz (fun _ => 1) bumpR v| ≤ A₀) ∧
    ∀ v, v ≠ 0 → ∃ D : E3 →L[ℝ] ℝ,
      HasFDerivAt (launchAmp horiz (fun _ => 1) bumpR) D v ∧ ‖v‖ * ‖D‖ ≤ A₁ := by
  obtain ⟨M, hM⟩ := bumpR_deriv
  exact launchAmp_bounds horiz (β₀ := 1) (β₁ := 1) (B₁ := 0) (β' := fun _ => 0) zero_le_one
    norm_le_horiz one_pos (fun u _ => hasFDerivAt_const _ _) (fun _ _ => by simp)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun l => ((bumpR.contDiff (n := 1)).differentiable (by norm_num) l).hasDerivAt) hM
    (fun l => by rw [abs_of_nonneg bumpR.nonneg]; exact bumpR.le_one)
    (S' := 2) bumpR_zero

/-- **Not vacuous**: at `v = (1, 0, 0)` (`t = 1`, `u = e₀`, `s = 0`) the amplitude is
`e^{-1/2} ≠ 0`. -/
example : launchAmp horiz (fun _ => 1) bumpR !₂[1, 0, 0] = Real.exp (-(1 / 2)) := by
  have hP : horiz !₂[(1 : ℝ), 0, 0] = (1 : ℝ) • (!₂[1, 0] : E2) := by
    rw [horiz_apply, one_smul]; rfl
  rw [launchAmp_eq_bpWeight horiz (t := 1) (s := 0) (u := !₂[1, 0]) one_pos
    (by simp [EuclideanSpace.norm_eq]) hP (by simp)]
  have h1 : bumpR (0 - 1 * 1) = 1 := bumpR.one_of_mem_closedBall (by simp [bumpR])
  rw [h1]
  have hn : ‖(!₂[1, 0, 0] : E3)‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rw [hn]
  norm_num

/-- **Into `TransAmp`**: cut off by a bump on `E3`, the amplitude is a `TransAmp`. -/
example : ∃ (A' : E3 → (E3 →L[ℝ] ℝ)) (A₀ A₁ : ℝ),
    TransAmp (fun z => (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E3)) z *
      launchAmp horiz (fun _ => 1) bumpR z) A' A₀ A₁ 3 := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ 1 b := b.contDiff
  have hcs : HasCompactSupport (fderiv ℝ b) := b.hasCompactSupport.fderiv (𝕜 := ℝ)
  have hcont : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by norm_num)
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨M, hM⟩ := bumpR_deriv
  obtain ⟨A₀, A₁, -, -, h0, h1⟩ := launchAmp_bounds horiz (β₀ := 1) (β₁ := 1) (B₁ := 0)
    (β' := fun _ => 0) zero_le_one norm_le_horiz one_pos (fun u _ => hasFDerivAt_const _ _)
    (fun _ _ => by simp) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun l => ((bumpR.contDiff (n := 1)).differentiable (by norm_num) l).hasDerivAt) hM
    (fun l => by rw [abs_of_nonneg bumpR.nonneg]; exact bumpR.le_one) (S' := 2) bumpR_zero
  have hm := measurable_launchAmp horiz (β := fun _ => 1) (ψ := bumpR) measurable_const
    bumpR.continuous.measurable
  have hsupp : ∀ z : E3, 2 ≤ ‖z‖ → b z = 0 := fun z hz =>
    b.zero_of_le_dist (by simpa [b, dist_zero_right] using hz)
  have key := transAmp_cutoff_mul (η' := fderiv ℝ b) (E₁ := 2 * B) two_pos hm h0 h1
    (fun z => (hb.differentiable (by norm_num) z).hasFDerivAt)
    (fun z => by rw [abs_of_nonneg b.nonneg]; exact b.le_one) (fun z => ?_) hsupp
  · exact ⟨_, _, _, by norm_num at key ⊢; exact key⟩
  · by_cases h : ‖z‖ ≤ 2
    · exact mul_le_mul h (hB _) (norm_nonneg _) zero_le_two
    · have : fderiv ℝ b z = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm => h ?_
        have := b.tsupport_eq ▸ (tsupport_fderiv_subset ℝ hm)
        simpa [b] using this
      rw [this, norm_zero, mul_zero]; positivity

/-! ## Axiom guards -/

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelAmp3D.launchAmp_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launchAmp_bounds

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelAmp3D.hfb_amp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hfb_amp

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelAmp3D.launchAmp_eq_bpWeight' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launchAmp_eq_bpWeight

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelAmp3D.transAmp_cutoff_mul' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transAmp_cutoff_mul
