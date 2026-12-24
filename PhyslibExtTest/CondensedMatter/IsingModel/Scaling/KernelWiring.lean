/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.KernelWiring
public import Mathlib

/-!
# Tests for `Scaling.KernelWiring`

* Qiu's own `Φ(s) = P(s) U(v)` (`KernelDerivative.qcU`) meets the hypotheses on `Φ`, and with it
  `qiuKernel` is literally the expression bounded by `KernelChart.kbound_qiu_chart`.
* `KernelResumOn (Ioo (-a₀) a₀)` is `KernelResum`.
* Falsity control for the gate's false plant: `‖cot z‖ ≤ 1/(2 sin b)` fails at `z = b = π/4`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.KernelWiring

open Complex Set
open StatMech.Ising.Scaling.KernelWiring StatMech.Ising.Scaling.KernelDerivative
open StatMech.Ising.Scaling.ReflectionSemigroup UniformSpace
open scoped Real

section Qiu

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] (G : RPSemigroup H)
  (U : Completion H →L[ℂ] Completion H)

example : DifferentiableOn ℂ (fun w => (G.Qc w).comp U) {w | 0 < w.re} ∧
    ∀ w : ℂ, 0 < w.re → ‖(G.Qc w).comp U‖ ≤ ‖U‖ := qcU G U

example (χ : (Fin 4 → ℝ) → ℂ) (η : ℝ → ℂ) (σ m h R : ℝ) (n : Fin 4 → ℤ) (z : ℂ) (v : ℝ) :
    qiuKernel (fun w => (G.Qc w).comp U) χ η σ m h R n z v =
      StatMech.Ising.Scaling.TorusFourierDecay.torusCoeff
        (kernelFn (cutoff χ η v h R) ((2 * σ ^ 2)⁻¹) (Complex.log (Complex.sin z) + m) v
          (corrU h) (fun w => (G.Qc w).comp U)
          ((v : ℂ) * (Complex.cos z / Complex.sin z) - 4 * h)
          (corrS h (Complex.cos z / Complex.sin z))) n := rfl

end Qiu

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ρ : ℝ × ℝ → ℝ)
    (K : (Fin 4 → ℤ) → ℂ → ℝ → H →L[ℂ] H) (Kf : ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) → H →L[ℂ] H)
    (R a₀ : ℝ) :
    StatMech.Ising.Scaling.EvenRealAxis.KernelResum ρ K Kf R a₀ ↔
      KernelResumOn (Ioo (-a₀) a₀) ρ K Kf R := kernelResum_iff_on

/-- Falsity control: `‖cot z‖ ≤ 1/(2 sin b)` is false at `z = b = π/4` (`cot = 1 > 1/√2`). -/
example : ¬ (‖Complex.cos ((π / 4 : ℝ) : ℂ) / Complex.sin ((π / 4 : ℝ) : ℂ)‖ ≤
    1 / (2 * Real.sin (π / 4))) := by
  rw [← ofReal_cos, ← ofReal_sin, ← ofReal_div, norm_real, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h2 : (0 : ℝ) < √2 := by positivity
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [div_self (by positivity), norm_one, show 2 * (√2 / 2) = √2 by ring, le_div_iff₀ h2,
    one_mul]
  linarith

/--
info: 'StatMech.Ising.Scaling.KernelWiring.differentiableOn_integral_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableOn_integral_of_bound

/--
info: 'StatMech.Ising.Scaling.KernelWiring.kbound_qiuKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kbound_qiuKernel

/--
info: 'StatMech.Ising.Scaling.KernelWiring.differentiableOn_qiuKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableOn_qiuKernel

/--
info: 'StatMech.Ising.Scaling.KernelWiring.continuous_qiuKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms continuous_qiuKernel

/--
info: 'StatMech.Ising.Scaling.KernelWiring.kernelResumOn_qiu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kernelResumOn_qiu

/--
info: 'StatMech.Ising.Scaling.KernelWiring.eq_two_of_cost_offCentre_qiu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_two_of_cost_offCentre_qiu

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.KernelWiring
