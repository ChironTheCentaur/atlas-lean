/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Euler–Lagrange equation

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
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Analysis.EulerLagrange` —
euler_lagrange_equation (manifest `manifests/problems/euler_lagrange_equation.toml`, rev 1,
submitter Kim Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Analysis.EulerLagrangeWanted` namespace. Mathematical
statements are unchanged. Source: L. Euler (1744) and J.-L. Lagrange (1755). Listed as §44 in
O. Knill, Some Fundamental Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
-/
module

public import MathlibExt.Analysis.Calculus.EulerLagrange
public import Mathlib

@[expose] public section

namespace MathlibExt.Analysis.EulerLagrangeWanted
namespace Analysis

/-!
# Euler–Lagrange equation

§44 of Oliver Knill's *Some Fundamental Theorems in Mathematics*. All definitions
(`lagrangianPartialX`, `lagrangianPartialV`, `IsVariationalExtremum`) and the proved theorem
`euler_lagrange_equation` live in `MathlibExt.Analysis.Calculus.EulerLagrange` and are publicly
re-exported here under the same namespace `MathlibExt.Analysis.EulerLagrangeWanted.Analysis`.
-/

end Analysis

end MathlibExt.Analysis.EulerLagrangeWanted
