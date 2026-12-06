/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Geometry/KoszulFormula.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), problem `koszul_formula` (manifest
`manifests/problems/koszul_formula.toml`, rev 1, submitted by Kim Morrison, status archived).
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (the "License"). You may obtain a copy at
https://www.apache.org/licenses/LICENSE-2.0. The adapted portions are distributed on an "AS IS"
basis, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License
for the specific language governing permissions and limitations. lean-eval ships no NOTICE file.

The adapted portion is the statement of `koszul_formula`, as recorded in
`WantedExt/Geometry/KoszulFormulaWanted.lean`. ATLAS moved the declaration to this module and
supplied the proof. Mathematical statements are unchanged.
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import MathlibExt.Geometry.MetricCompatibilityShared
import Mathlib.Tactic.LinearCombination

@[expose] public section

open MathlibExt.Geometry.MetricCompatibilityShared

namespace MathlibExt.Geometry.KoszulFormulaWanted
namespace Geometry
namespace KoszulFormula

/-!
# Koszul formula

Proves `koszul_formula` for any smooth torsion-free covariant derivative satisfying
`MathlibExt.Geometry.MetricCompatibilityShared.IsMetricCompatible`, mirroring Mathlib's
`CovariantDerivative.IsLeviCivitaConnection.apply_eq` directly from the three cyclic metric
compatibility equations and three cyclic torsion-freeness equations.
-/

open scoped Manifold ContDiff Bundle Topology
open Bundle ContDiff Set VectorField CovariantDerivative

set_option linter.dupNamespace false in
/-- **Koszul formula.** Let $M$ be a smooth manifold, modelled with corners on a finite-dimensional
real normed space, whose tangent bundle carries a smooth Riemannian metric $\langle \cdot, \cdot
\rangle$, and let $\nabla$ be a smooth covariant derivative on the tangent bundle of $M$ that is
torsion-free and compatible with the metric. Then for all smooth vector fields $X$, $Y$, $Z$ on
$M$ and every point $x \in M$, evaluating every term at $x$,
$$2 \langle \nabla_X Y, Z \rangle = X \langle Y, Z \rangle + Y \langle X, Z \rangle -
Z \langle X, Y \rangle - \langle X, [Y, Z] \rangle - \langle Y, [X, Z] \rangle +
\langle Z, [X, Y] \rangle,$$
where $\nabla_X Y$ at $x$ is the covariant derivative of $Y$ in the direction $X(x)$,
$X \langle Y, Z \rangle$ at $x$ is the derivative of the function $y \mapsto \langle Y(y), Z(y)
\rangle$ in the direction $X(x)$, and $[\cdot, \cdot]$ is the Lie bracket of vector fields.

Source: J.-L. Koszul (course notes, 1950s); cf. do Carmo, Riemannian Geometry. Listed as §38
additional statement in O. Knill, Some Fundamental Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `koszul_formula`. -/
public theorem koszul_formula
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)]
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (_htor : cov.torsion = 0) (_hmet : IsMetricCompatible cov)
    (X Y Z : Π x : M, TangentSpace I x)
    (_hX : CMDiff ∞ (T% X)) (_hY : CMDiff ∞ (T% Y)) (_hZ : CMDiff ∞ (T% Z))
    (x : M) :
    2 * inner ℝ (cov Y x (X x)) (Z x) =
      mvfderiv I (fun y : M => inner ℝ (Y y) (Z y)) x (X x)
      + mvfderiv I (fun y : M => inner ℝ (X y) (Z y)) x (Y x)
      - mvfderiv I (fun y : M => inner ℝ (X y) (Y y)) x (Z x)
      - inner ℝ (X x) (mlieBracket I Y Z x)
      - inner ℝ (Y x) (mlieBracket I X Z x)
      + inner ℝ (Z x) (mlieBracket I X Y x) := by
  have hX' : MDiffAt (T% X) x := (_hX x).mdifferentiableAt (by simp)
  have hY' : MDiffAt (T% Y) x := (_hY x).mdifferentiableAt (by simp)
  have hZ' : MDiffAt (T% Z) x := (_hZ x).mdifferentiableAt (by simp)
  have eq1a := _hmet Y Z _hY _hZ x (X x)
  have eq2a := _hmet X Z _hX _hZ x (Y x)
  have eq3a := _hmet X Y _hX _hY x (Z x)
  have eq1b := congr(inner ℝ (X x) ($(_htor) x (Y x) (Z x)))
  have eq2b := congr(inner ℝ (Y x) ($(_htor) x (X x) (Z x)))
  have eq3b := congr(inner ℝ (Z x) ($(_htor) x (X x) (Y x)))
  have ht1 := torsion_apply (cov := cov) (X := Y) (Y := Z) hY' hZ'
  have ht2 := torsion_apply (cov := cov) (X := X) (Y := Z) hX' hZ'
  have ht3 := torsion_apply (cov := cov) (X := X) (Y := Y) hX' hY'
  simp [real_inner_comm, inner_sub_right, ht1, ht2, ht3] at eq1a eq2a eq3a eq1b eq2b eq3b ⊢
  linear_combination -eq1a - eq2a + eq3a - eq1b - eq2b + eq3b

end KoszulFormula
end Geometry

end MathlibExt.Geometry.KoszulFormulaWanted
