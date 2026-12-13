/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Stochastic absolute concentration robustness: non-terminal complexes are turned off

**Theorem 2** (Anderson–Enciso–Johnston 2014). Consider a reaction network which is
conservative, has deficiency one, and for which the deterministic mass-action system admits a
positive equilibrium for some choice of rate constants. Suppose there are two non-terminal
complexes `y_1 ≪ y_2`. Then, for any choice of stoichiometrically admissible kinetics, all
non-terminal complexes are turned off at each positive recurrent state of the stochastically
modelled system.

Sources: D. F. Anderson, G. A. Enciso, M. D. Johnston, "Stochastic analysis of biochemical
reaction networks with absolute concentration robustness", J. R. Soc. Interface 11 (2014)
20130943, Section 2 and Theorem 2 (arXiv:1310.3761).
-/
module

public import Domains.Biology.Biophysics.StochasticAbsoluteConcentrationRobustness
