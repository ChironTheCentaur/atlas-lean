/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
import MathlibExt.Analysis.ODE.FlowContDiffDependence

/-!
# Tests for `FlowContDiffDependence` (`BR-11a-1`)

A smoke test (the joint theorem fires on the scalar field `x' = x`), negative controls (the
initial condition is load-bearing, shown by a false instance; the `C²` theorem does not apply to a
`C¹` field), and axiom guards.
-/

open Set Metric
open MathlibExt.Analysis.ODE.FlowContDiffDependence

/-! ## Smoke test -/

/-- The joint `C²` theorem fires on `x' = x` with flow `(q, t) ↦ eᵗ q`, launch data in
`ball 0 1`, times in `(-1, 1)`. -/
example : ContDiffOn ℝ 2 (fun z : ℝ × ℝ => Real.exp z.2 * z.1) (ball 0 1 ×ˢ Ioo (-1) 1) := by
  have hF : ContDiffOn ℝ 2 (fun x : ℝ => x) univ := contDiff_id.contDiffOn
  refine contDiffOn_two_flow_joint (φ := fun q t => Real.exp t * q) (S := closedBall 0 (Real.exp 1 + 1))
    (C := closedBall 0 (Real.exp 1 + 2)) isOpen_univ hF (isCompact_closedBall 0 _) (subset_univ _) one_pos ?_ isOpen_ball ?_ ?_ ?_
  · intro x hx
    refine closedBall_subset_closedBall' ?_
    rw [mem_closedBall, dist_zero_right] at hx
    rw [dist_zero_right]; linarith
  · intro q _; simp
  · intro q _ s _
    simpa [mul_comm] using (Real.hasDerivAt_exp s).mul_const q
  · intro q hq s hs
    rw [mem_closedBall, dist_zero_right, norm_mul, Real.norm_eq_abs, Real.abs_exp]
    have hq' : ‖q‖ < 1 := by simpa using hq
    have he : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.2 hs.2.le
    nlinarith [Real.exp_pos s, norm_nonneg q]

/-! ## Negative controls -/

/-- **The initial condition is load-bearing.** For the zero field, the constant-in-time family
`φ q t = |q|` solves `x' = 0` and stays bounded, but misses `φ q 0 = q`, and `(q, t) ↦ φ q t` is
not `C²` (not even differentiable at `(0, 0)`). -/
example : ¬ ContDiffOn ℝ 2 (fun z : ℝ × ℝ => |z.1|) (univ ×ˢ Ioo (-1) 1) := by
  intro h
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := ⟨trivial, by norm_num, by norm_num⟩
  have hd : DifferentiableAt ℝ (fun z : ℝ × ℝ => |z.1|) (0, 0) :=
    (h.differentiableOn (by norm_num) _ hmem).differentiableAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)
  have h2 : DifferentiableAt ℝ (fun q : ℝ => |q|) 0 := by
    have hpair : DifferentiableAt ℝ (fun q : ℝ => (q, (0 : ℝ))) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have := DifferentiableAt.comp (g := fun z : ℝ × ℝ => |z.1|) (f := fun q : ℝ => (q, (0 : ℝ)))
      (0 : ℝ) hd hpair
    simpa [Function.comp_def] using this
  have hd' := h2.hasDerivAt
  have h1 : HasDerivWithinAt (fun q : ℝ => |q|) 1 (Ioi 0) 0 :=
    (hasDerivWithinAt_id 0 (Ioi 0)).congr (fun x hx => abs_of_pos hx) (by simp)
  have hm1 : HasDerivWithinAt (fun q : ℝ => |q|) (-1) (Iio 0) 0 :=
    (hasDerivWithinAt_id 0 (Iio 0)).neg.congr (fun x hx => abs_of_neg hx) (by simp)
  have e1 := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hd'.hasDerivWithinAt h1
  have e2 := (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _ hd'.hasDerivWithinAt hm1
  linarith

set_option linter.unusedVariables false in
/-- `contDiffOn_two_flow` needs a `C²` field: a `C¹` field does not make it apply. -/
example {F : ℝ → ℝ} {DF : ℝ → ℝ →L[ℝ] ℝ} {S P : Set ℝ} {Lf : NNReal} {M : ℝ}
    (hF : IsC1FieldOn F DF S Lf M) {φ : ℝ → ℝ → ℝ} (hP : IsOpen P)
    (hφ : IsFlowOn F φ P S 0 1) : True := by
  fail_if_success
    have := contDiffOn_two_flow hF hP hφ (t := 1) ⟨zero_le_one, le_rfl⟩
  trivial

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.ODE.FlowContDiffDependence.hasFDerivAt_flow_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_flow_forward

/--
info: 'MathlibExt.Analysis.ODE.FlowContDiffDependence.flow_hasFDerivAt_varSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flow_hasFDerivAt_varSol

/--
info: 'MathlibExt.Analysis.ODE.FlowContDiffDependence.contDiffOn_one_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffOn_one_flow

/--
info: 'MathlibExt.Analysis.ODE.FlowContDiffDependence.isC1FieldOn_aug' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isC1FieldOn_aug

/--
info: 'MathlibExt.Analysis.ODE.FlowContDiffDependence.contDiffOn_two_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffOn_two_flow

/--
info: 'MathlibExt.Analysis.ODE.FlowContDiffDependence.exists_isC2FieldOn_of_contDiffOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isC2FieldOn_of_contDiffOn

/--
info: 'MathlibExt.Analysis.ODE.FlowContDiffDependence.contDiffOn_two_flow_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffOn_two_flow_joint
