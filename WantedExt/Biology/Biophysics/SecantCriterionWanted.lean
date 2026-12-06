/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The secant criterion for diagonal stability of cyclic matrices

For `n ≥ 3` and positive `α_1, …, α_n`, `β_1, …, β_n`, let `A` be the `n × n` matrix of a
negative feedback cycle: diagonal entries `-α_i`, subdiagonal entries `A_{i+1,i} = β_i` for
`i = 1, …, n - 1`, the corner entry `A_{1n} = -β_n`, and zeros elsewhere. A matrix is diagonally
stable if `D A + Aᵀ D` is negative definite for some diagonal matrix `D` with positive diagonal.

**Theorem 1** (Arcak–Sontag 2006). The matrix `A` is diagonally stable if and only if the secant
condition `(β_1 ⋯ β_n)/(α_1 ⋯ α_n) < sec(π/n)^n` holds.

The source states no range for `n`; for `n = 2`, `sec(π/2)` is undefined (and such matrices are
diagonally stable for all positive parameters), and for `n = 1` the form degenerates, so the
theorem is stated for `n ≥ 3`. The source's further results (global stability of cyclic
interconnections of output strictly passive systems, and the application to cyclic biochemical
feedback systems) are not stated here. With `sec(π/n) = 1/cos(π/n)`, the condition reads
`∏ β_i < (∏ α_i)/cos(π/n)^n`.

Sources: M. Arcak, E. D. Sontag, "Diagonal stability of a class of cyclic systems and its
connection with the secant criterion", Automatica 42 (2006) 1531–1537, matrix (2), condition (3),
Theorem 1.
-/
module

public import Domains.Biology.Biophysics.SecantCriterion
