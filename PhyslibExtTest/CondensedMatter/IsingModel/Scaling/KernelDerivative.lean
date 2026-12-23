/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.KernelDerivative
public import Mathlib

/-!
# Tests for `Scaling.KernelDerivative`

* `hasDerivAt_gaussLog_one`: `b'(1) = e^{-aλ²}(2aλ - 1)` for `b(ζ) = e^{-a(log ζ - λ)²}/ζ`.
* Control for the factor `(1+‖w‖)^c` in `norm_iteratedDeriv_gaussLog_le`: without it the `c = 1`,
  `a = 1`, `λ = 100`, `u = 1` instance reads `199 ≤ 4e³`.
* Control for the factor `(1+‖w‖²)^l` in `norm_iteratedFDeriv_kernelFn_le`: without it the
  instance `X = ℝ`, `ζ = 1`, `u = 1 + x`, `Φ = 1`, `s = 1`, `β = 1`, `l = 1`, `a = 1`,
  `λ = 10⁴`, `x = 0` reads `19999 ≤ 144 e³`.
* Control for `1/sin(Re z)` in `norm_cot_le`: `‖cot(π/6)‖ = √3 > 1`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.KernelDerivative

open StatMech.Ising.Scaling.KernelDerivative Complex

theorem hasDerivAt_gaussLog_one (a : ℝ) (lam : ℂ) :
    HasDerivAt (gaussLog a lam) (cexp (-(a : ℂ) * lam ^ 2) * (2 * a * lam - 1)) 1 := by
  have hs : (1 : ℂ) ∈ slitPlane := one_mem_slitPlane
  have hlog := hasDerivAt_log hs
  have h1 := ((hlog.sub_const lam).pow 2).const_mul (-(a : ℂ))
  have h2 := h1.cexp
  have h3 := h2.div (hasDerivAt_id (1 : ℂ)) one_ne_zero
  unfold gaussLog
  convert h3 using 1
  · funext ζ; simp
  · simp only [Pi.pow_apply, log_one, id, inv_one, one_pow, div_one, mul_one]
    ring_nf

theorem norm_cexp_neg_sq (a : ℝ) (lam : ℝ) :
    ‖cexp (-(a : ℂ) * ((Real.log 1 : ℂ) - lam) ^ 2)‖ = Real.exp (-(a * lam ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Real.log_one, ofReal_zero, zero_sub]
  rw [show (-(a : ℂ) * (-(lam : ℂ)) ^ 2) = ((-(a * lam ^ 2) : ℝ) : ℂ) by push_cast; ring]
  exact ofReal_re _

theorem norm_deriv_gaussLog_one (a lam : ℝ) :
    ‖iteratedDeriv 1 (gaussLog a lam) ((1 : ℝ) : ℂ)‖ =
      Real.exp (-(a * lam ^ 2)) * |2 * a * lam - 1| := by
  rw [iteratedDeriv_one, ofReal_one, (hasDerivAt_gaussLog_one a lam).deriv, norm_mul,
    Complex.norm_exp]
  have : (-(a : ℂ) * (lam : ℂ) ^ 2).re = -(a * lam ^ 2) := by
    rw [show (-(a : ℂ) * (lam : ℂ) ^ 2) = ((-(a * lam ^ 2) : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_re _
  rw [this, show (2 * (a : ℂ) * lam - 1) = ((2 * a * lam - 1 : ℝ) : ℂ) by push_cast; ring,
    norm_real, Real.norm_eq_abs]

theorem exp_three_lt : Real.exp 3 < 21 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
    _ < 21 := by norm_num

/-- Control: without `(1+‖w‖)^c` the Cauchy estimate fails (`199 ≤ 4e³` is false). -/
example : ¬ ‖iteratedDeriv 1 (gaussLog 1 (100 : ℝ)) ((1 : ℝ) : ℂ)‖ ≤
    (Nat.factorial 1 : ℝ) * (2 / 1) ^ 1 *
      ((2 / 1) * Real.exp (3 * 1) *
        ‖cexp (-((1 : ℝ) : ℂ) * ((Real.log 1 : ℂ) - ((100 : ℝ) : ℂ)) ^ 2)‖) := by
  rw [norm_deriv_gaussLog_one, norm_cexp_neg_sq]
  intro h
  have hE : 0 < Real.exp (-10000) := Real.exp_pos _
  have h3 := exp_three_lt
  norm_num at h
  nlinarith [mul_lt_mul_of_pos_right h3 hE]

/-- The headline's hypotheses hold for `X = ℝ`, `ζ = 1`, `u = 1 + x`, `Φ = 1`, `s = 1`. -/
theorem control_kernelFn_eq (lam : ℂ) :
    kernelFn (X := ℝ) (E := ℂ) (fun _ => 1) 1 lam 1 (ContinuousLinearMap.id ℝ ℝ) (fun _ => 1) 1 0 =
      fun x => gaussLog 1 lam ((1 + x : ℝ) : ℂ) := by
  funext x
  simp [kernelFn]

theorem control_deriv (lam : ℝ) :
    Real.exp (-(lam ^ 2)) * |2 * lam - 1| ≤
      ‖iteratedFDeriv ℝ 1 (kernelFn (X := ℝ) (E := ℂ) (fun _ => 1) 1 lam 1
        (ContinuousLinearMap.id ℝ ℝ) (fun _ => 1) 1 0) 0‖ := by
  rw [control_kernelFn_eq]
  have hb := hasDerivAt_gaussLog_one 1 lam
  have hc : HasDerivAt (fun x : ℝ => gaussLog 1 lam ((1 + x : ℝ) : ℂ))
      (cexp (-((1 : ℝ) : ℂ) * (lam : ℂ) ^ 2) * (2 * ((1 : ℝ) : ℂ) * lam - 1)) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => (1 + x : ℝ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have hb' : HasDerivAt (gaussLog 1 lam)
        (cexp (-((1 : ℝ) : ℂ) * (lam : ℂ) ^ 2) * (2 * ((1 : ℝ) : ℂ) * lam - 1))
        (((1 + 0 : ℝ)) : ℂ) := by simpa using hb
    have := hb'.comp_ofReal.comp_const_add 1 0
    simpa using this
  rw [norm_iteratedFDeriv_one, hc.hasFDerivAt.fderiv]
  calc Real.exp (-(lam ^ 2)) * |2 * lam - 1|
      = ‖(cexp (-((1 : ℝ) : ℂ) * (lam : ℂ) ^ 2) * (2 * ((1 : ℝ) : ℂ) * lam - 1))‖ := by
        rw [norm_mul, Complex.norm_exp,
          show (-((1 : ℝ) : ℂ) * (lam : ℂ) ^ 2) = ((-(lam ^ 2)) : ℝ) by push_cast; ring,
          ofReal_re, show (2 * ((1 : ℝ) : ℂ) * lam - 1) = ((2 * lam - 1 : ℝ) : ℂ) by push_cast; ring,
          norm_real, Real.norm_eq_abs]
    _ = ‖(ContinuousLinearMap.toSpanSingleton ℝ
          (cexp (-((1 : ℝ) : ℂ) * (lam : ℂ) ^ 2) * (2 * ((1 : ℝ) : ℂ) * lam - 1))) 1‖ := by
        simp
    _ ≤ ‖ContinuousLinearMap.toSpanSingleton ℝ
          (cexp (-((1 : ℝ) : ℂ) * (lam : ℂ) ^ 2) * (2 * ((1 : ℝ) : ℂ) * lam - 1))‖ * ‖(1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [norm_one, mul_one]

/-- Control: without `(1+‖w‖²)^l` the headline fails (`19999 ≤ 144 e³` is false). -/
example : ¬ ‖iteratedFDeriv ℝ 1 (kernelFn (X := ℝ) (E := ℂ) (fun _ => 1) 1 ((10000 : ℝ) : ℂ) 1
        (ContinuousLinearMap.id ℝ ℝ) (fun _ => 1) 1 0) 0‖ ≤
      derivConst 1 1 1 1 1 *
        ‖cexp (-((1 : ℝ) : ℂ) * ((Real.log (1 + 0) : ℂ) - ((10000 : ℝ) : ℂ)) ^ 2)‖ / (1 + 0) := by
  intro h
  have h0 := (control_deriv 10000).trans h
  rw [show (1 : ℝ) + 0 = 1 by norm_num, norm_cexp_neg_sq] at h0
  have hE : 0 < Real.exp (-100000000) := Real.exp_pos _
  have h3 := exp_three_lt
  simp only [derivConst] at h0
  norm_num at h0
  nlinarith [mul_lt_mul_of_pos_right h3 hE]

/-- The control instance does satisfy the headline's hypotheses (`β = 1`, `C = 1`, `Mζ = 1`). -/
example : ‖iteratedFDeriv ℝ 1 (kernelFn (X := ℝ) (E := ℂ) (fun _ => 1) 1 ((10000 : ℝ) : ℂ) 1
        (ContinuousLinearMap.id ℝ ℝ) (fun _ => 1) 1 0) 0‖ ≤
      derivConst 1 1 1 1 1 * (1 + ‖(Real.log (1 + 0) : ℂ) - ((10000 : ℝ) : ℂ)‖ ^ 2) ^ 1 *
        ‖cexp (-((1 : ℝ) : ℂ) * ((Real.log (1 + 0) : ℂ) - ((10000 : ℝ) : ℂ)) ^ 2)‖ / (1 + 0) := by
  refine norm_iteratedFDeriv_kernelFn_le contDiff_const (fun i _ => ?_) zero_le_one zero_le_one
    (differentiableOn_const 1) (fun _ _ => by simp) (by norm_num) (by simp) (by simp) (by simp)
    le_rfl
  rcases i with _ | i
  · simp
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

/-- Wiring check: rung 3 feeds rung 4 (`KernelGaussian.kbound`), giving eq. `(kbound)`. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {ζ : (Fin 4 → ℝ) → ℂ} {l : ℕ} (hζ : ContDiff ℝ l ζ) {Mζ : ℝ}
    (hMζ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i ζ x‖ ≤ Mζ)
    (hbox : tsupport ζ ⊆ StatMech.Ising.Scaling.TorusFourierDecay.torusBox 4)
    {σ m κ R β C : ℝ} {z : ℂ} {u0 : ℝ} {Lu : (Fin 4 → ℝ) →L[ℝ] ℝ} {Φ : ℂ → E} {s0 : ℂ}
    {Ls : (Fin 4 → ℝ) →L[ℝ] ℂ} (hκ : 1 ≤ κ) (hR : 0 < R) (hβ : 0 ≤ β) (hσ : σ ≠ 0)
    (hY : 1 ≤ |z.im|)
    (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) (hC : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ C)
    (hsupp : ∀ x ∈ tsupport ζ, u0 + Lu x ∈ Set.Icc (R / κ) (κ * R) ∧ 0 < (s0 + Ls x).re ∧
      ‖Lu‖ ≤ β * (u0 + Lu x) ∧ ‖Ls‖ ≤ β * (s0 + Ls x).re) (n : Fin 4 → ℤ) :
    ‖StatMech.Ising.Scaling.TorusFourierDecay.torusCoeff
        (kernelFn ζ ((2 * σ ^ 2)⁻¹) (Complex.log (Complex.sin z) + m) u0 Lu Φ s0 Ls) n‖ ≤
      max 1 (2 * ((4 : ℕ) + 1) / Real.pi) ^ l *
          (derivConst l Mζ β ((2 * σ ^ 2)⁻¹) C *
            StatMech.Ising.Scaling.KernelGaussian.weightConst σ m κ l) /
          (1 + ∑ i, |(n i : ℝ)|) ^ l *
        (R⁻¹ * Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2))) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (by simp))
  have hM0 : 0 ≤ Mζ := (norm_nonneg _).trans (hMζ 0 (Nat.zero_le _) 0)
  exact StatMech.Ising.Scaling.KernelGaussian.kbound
    (kernelDerivBound_of hζ hMζ hbox hκ hR hβ hΦ hC hsupp) hσ hκ hR
    (derivConst_nonneg hM0 hβ hC0) hY n

/--
info: 'StatMech.Ising.Scaling.KernelDerivative.norm_iteratedFDeriv_comp_affine_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_iteratedFDeriv_comp_affine_le

/--
info: 'StatMech.Ising.Scaling.KernelDerivative.norm_iteratedDeriv_gaussLog_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_iteratedDeriv_gaussLog_le

/--
info: 'StatMech.Ising.Scaling.KernelDerivative.norm_iteratedFDeriv_kernelFn_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_iteratedFDeriv_kernelFn_le

/--
info: 'StatMech.Ising.Scaling.KernelDerivative.contDiff_kernelFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiff_kernelFn

/--
info: 'StatMech.Ising.Scaling.KernelDerivative.kernelDerivBound_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kernelDerivBound_of

/--
info: 'StatMech.Ising.Scaling.KernelDerivative.qcU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms qcU

/--
info: 'StatMech.Ising.Scaling.KernelDerivative.norm_corrS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_corrS_le

/-- Control: `‖cot z‖ ≤ 1` (instead of `1/sin(Re z)`) is false at `z = π/6`. -/
example : ¬ ‖Complex.cos ((Real.pi / 6 : ℝ) : ℂ) / Complex.sin ((Real.pi / 6 : ℝ) : ℂ)‖ ≤ 1 := by
  rw [← ofReal_cos, ← ofReal_sin, ← ofReal_div, norm_real, Real.cos_pi_div_six,
    Real.sin_pi_div_six, Real.norm_eq_abs]
  have h3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [show Real.sqrt 3 / 2 / (1 / 2) = Real.sqrt 3 by ring, abs_of_pos (by linarith)]
  linarith

/--
info: 'StatMech.Ising.Scaling.KernelDerivative.norm_cot_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_cot_le

/--
info: 'StatMech.Ising.Scaling.KernelDerivative.re_cot_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms re_cot_ge

/--
info: 'StatMech.Ising.Scaling.KernelDerivative.corr_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms corr_support

/--
info: 'StatMech.Ising.Scaling.KernelDerivative.norm_iteratedFDeriv_cutoff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_iteratedFDeriv_cutoff_le

/--
info: 'StatMech.Ising.Scaling.KernelDerivative.kbound_qiu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kbound_qiu

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.KernelDerivative
