/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SchwartzDensity
public import Mathlib

/-!
# Tests for `Scaling.SchwartzDensity`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SchwartzDensity

/--
info: 'StatMech.SchwartzKernel.integral_smul_translate_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.integral_smul_translate_comm

/--
info: 'StatMech.SchwartzKernel.mem_closure_span_tensorS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.mem_closure_span_tensorS

/--
info: 'StatMech.SchwartzKernel.dense_span_tensorS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.SchwartzKernel.dense_span_tensorS

open StatMech.SchwartzKernel SchwartzMap

/-- A tempered distribution on the plane that vanishes on all `f(x) g(y)` is zero. -/
example (L : 𝓢(Fin 2 → Fin 1 → ℝ, ℝ) →L[ℝ] ℝ)
    (h : ∀ f g : 𝓢(Fin 1 → ℝ, ℝ), L (tensorS ![f, g]) = 0) : L = 0 :=
  clm_ext_tensorS fun f => by
    have := h (f 0) (f 1)
    rwa [show ![f 0, f 1] = f by ext i; fin_cases i <;> rfl] at this

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SchwartzDensity
