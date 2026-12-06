/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Debye–Smoluchowski diffusion-limited rate constant

Debye (1942, Appendix and equation (5)): molecules `B` diffuse with relative diffusion coefficient
`D` in an interaction potential `U(r)` around a molecule `A`, and react on contact at distance `R`
(absorbing boundary `n(R) = 0`), with bulk number density `n(r) → n₀` as `r → ∞`. In the steady
state the radial current through every sphere of radius `r ≥ R`,

  `J = 4π r² D (n'(r) + n(r) U'(r) / k_B T)`,

is constant and equals `J = 4π D β n₀`, where `1/β = ∫_R^∞ e^{U(r)/k_B T} r^{-2} dr`. For
arbitrary real `n₀` (without imposing `n ≥ 0`), this is a linear steady-profile current identity
(with `J = 0` when `n₀ = 0`). In the physical regime of a nonnegative density with positive bulk
density `n₀ > 0`, dividing by `n₀` gives the diffusion-limited rate constant `k_D = J / n₀`:

  `k_D = 4π D β`,  `1/β = ∫_R^∞ e^{U(r)/k_B T} r^{-2} dr`;

for `U = 0` this is Smoluchowski's `k_D = 4π D R` (1917). Debye writes the result as a collision
frequency with the Stokes–Einstein diffusion coefficient; the diffusion-coefficient form stated here
is the specific current of his Appendix before the friction constants are substituted.

The potential is assumed differentiable on `[R, ∞)` with `U(r) → 0` as `r → ∞` and
`e^{U/k_B T} r^{-2}` integrable on `[R, ∞)`. A steady profile is a function `n` with a derivative
within `[R, ∞)` at every `r ≥ R` for which the current above is a constant `J`. Not recorded here:
the finite-intrinsic-rate formula `k = 4π D β k_r / (k_r + 4π D β e^{U(R)/k_B T})` (the
Collins–Kimball radiation boundary condition), whose source is not held.

Sources: P. Debye, "Reaction rates in ionic solutions", Transactions of the Electrochemical
Society 82 (1942) 265–272, equations (4′), (5) and Appendix; M. v. Smoluchowski, "Versuch einer
mathematischen Theorie der Koagulationskinetik kolloider Lösungen", Zeitschrift für physikalische
Chemie 92 (1917) 129–168.
-/
module

public import Domains.Biology.Biophysics.DiffusionLimitedRate
