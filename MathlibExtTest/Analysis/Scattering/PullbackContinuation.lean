/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PullbackContinuation

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.PullbackContinuation
open scoped RealInnerProductSpace

/--
info: 'MathlibExt.Analysis.Scattering.PullbackContinuation.pullQuad_id' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pullQuad_id

/--
info: 'MathlibExt.Analysis.Scattering.PullbackContinuation.analyticAt_pullQuad' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_pullQuad

/--
info: 'MathlibExt.Analysis.Scattering.PullbackContinuation.pullQuad_eqOn_of_eventuallyEq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pullQuad_eqOn_of_eventuallyEq

/--
info: 'MathlibExt.Analysis.Scattering.PullbackContinuation.metric_eq_pullQuad_on_of_eventuallyEq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metric_eq_pullQuad_on_of_eventuallyEq

/-- Non-vacuity: the scaling map `Φ = 2 • id` with the constant metrics `g = I`, `ĝ = 4 I` on `ℝ`
satisfies every hypothesis, and the conclusion holds on all of `ℝ`. -/
example : ∀ x ∈ (Set.univ : Set ℝ), ∀ u : ℝ,
    ⟪(fun _ : ℝ => (4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x u, u⟫ =
      pullQuad ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ)
        x u := by
  refine metric_eq_pullQuad_on_of_eventuallyEq isPreconnected_univ
    (fun _ _ => ContinuousLinearMap.analyticAt _ _) (fun _ _ => analyticAt_const)
    (fun _ _ => analyticAt_const) (Set.mem_univ (0 : ℝ)) (Filter.Eventually.of_forall fun x u => ?_)
  simp only [pullQuad, ContinuousLinearMap.fderiv]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  ring
