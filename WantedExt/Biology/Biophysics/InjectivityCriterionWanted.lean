/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The injectivity criterion for reaction networks in a stirred-tank reactor

Consider a chemical reaction network on a finite set `S` of species, operated in a continuous-flow
stirred-tank reactor: besides its true reactions `y → y'` (indexed by `ρ`) there is an outflow
reaction `s → 0` for every species `s` and a feed reaction `0 → s` for some species. With
positive rate constants `k` on the true and outflow reactions, mass action gives the
species-formation function
`p_N(c, k) = ∑_{y → y' true} k_{y→y'} c^y (y - y') + ∑_s k_{s→0} c_s e_s`
on positive concentrations `c`, and the steady states are the positive `c` with `p_N(c, k)`
equal to the (constant) feed vector. The network is **injective** if `c ↦ p_N(c, k)` is
injective on the positive orthant for every positive `k`. An injective network does not have the
capacity for multiple positive equilibria: two positive steady states for the same rate
constants would have the same value of `p_N`.

`p_N` is a polynomial in the concentrations and rate constants, and so is the determinant of its
Jacobian matrix `∂p_N/∂c (c, k)`.

**Theorem 3.1** (Craciun–Feinberg 2005). A reaction network is injective if and only if
`det (∂p_N/∂c (c, k)) ≠ 0` for all positive `c` and all positive `k`.

**Theorem 3.3** (Craciun–Feinberg 2005). A reaction network is injective if and only if all the
coefficients in the expansion of `det (∂p_N/∂c (c, k))` (as a polynomial in `c` and `k`) are
nonnegative.

The source's networks (Definition 2.1) have no reaction from a complex to itself and at most one
reaction between two complexes; these are hypotheses here. The source allows complexes with
nonnegative real coefficients, where `p_N` is a generalized polynomial; this record states both
theorems for complexes with natural-number coefficients, where the polynomial expansion is
literal. The network structure is that of `MathlibExt.Dynamics.PolynomialNetworks.Deficiency`.

Sources: G. Craciun, M. Feinberg, "Multiple equilibria in complex chemical reaction networks:
I. The injectivity property", SIAM J. Appl. Math. 65 (2005) 1526–1546, Definitions 2.1–2.8,
Theorems 3.1 and 3.3.
-/
module

public import Domains.Biology.Biophysics.InjectivityCriterion
