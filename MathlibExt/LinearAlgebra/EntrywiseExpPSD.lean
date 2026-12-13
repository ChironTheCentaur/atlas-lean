/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Entrywise exponential of a PSD matrix is PSD

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
statement adapted from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.LinearAlgebra.EntrywiseExpPSD`
(Schoenberg 1942).
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.Positivity

@[expose] public section

namespace MathlibExt.LinearAlgebra.EntrywiseExpPSDWanted
namespace LinearAlgebra

open scoped MatrixOrder Matrix

set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
set_option linter.dupNamespace false in
/-- **Schoenberg's theorem for the entrywise exponential:** the entrywise exponential of a real
positive semidefinite matrix is positive semidefinite. Proved via the Schur product theorem
(`Matrix.PosSemidef.hadamard`), termwise positivity of Taylor partial sums, and closedness of the
PSD cone (`isClosed_setOfPred_posSemidef`).

Source: I. J. Schoenberg, *Positive definite functions on spheres*, Duke Math. J. 9 (1942)
96–108. -/
public theorem posSemidef_map_exp
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (A.map Real.exp).PosSemidef := by
  have hpow : ∀ k : ℕ, (A.map (· ^ k)).PosSemidef := by
    intro k
    induction k with
    | zero =>
      have h1 : A.map (· ^ 0) = Matrix.vecMulVec (1 : n → ℝ) (star (1 : n → ℝ)) := by
        ext i j
        simp [Matrix.vecMulVec_apply]
      rw [h1]
      exact Matrix.posSemidef_vecMulVec_self_star (1 : n → ℝ)
    | succ k ih =>
      have hmul : A.map (· ^ (k + 1)) = (A.map (· ^ k)).hadamard A := by
        ext i j
        simp [Matrix.hadamard_apply, pow_succ]
      rw [hmul]
      exact ih.hadamard hA
  let S : ℕ → Matrix n n ℝ :=
    fun N => ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹) • A.map (· ^ k)
  have hS_psd : ∀ N : ℕ, (S N).PosSemidef := by
    intro N
    induction N with
    | zero =>
      simp only [S, Finset.range_zero, Finset.sum_empty]
      exact Matrix.PosSemidef.zero
    | succ N ih =>
      have hstep : S (N + 1) = S N + ((N.factorial : ℝ)⁻¹) • A.map (· ^ N) :=
        Finset.sum_range_succ _ N
      rw [hstep]
      exact ih.add ((hpow N).smul (by positivity))
  have h_tendsto : Filter.Tendsto S Filter.atTop (nhds (A.map Real.exp)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hsum := (NormedSpace.expSeries_div_hasSum_exp (A i j)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at hsum
    refine hsum.congr fun N => ?_
    simp only [S, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      div_eq_inv_mul]
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto h_tendsto
    (Filter.Eventually.of_forall hS_psd)

end LinearAlgebra

end MathlibExt.LinearAlgebra.EntrywiseExpPSDWanted
