/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Keyfitz's life-table entropy: `d e₀ / dδ = -H e₀` for a proportional change in mortality

Re-exports the proved Keyfitz entropy formula from `Domains.Biology.Ecology.KeyfitzEntropy`.

Sources: N. Keyfitz, "What difference would it make if cancer were eradicated? An examination
of the Taeuber paradox", Demography 14 (1977) 411–418, pp. 412–413; O. E. Fernandez and
H. Beltrán-Sánchez, "The entropy of the life table: A reappraisal", Theor. Popul. Biol. 104
(2015) 26–45, §2.1, eqs. (2.1)–(2.4), and §2.5, eq. (2.13).
-/
module

public import Domains.Biology.Ecology.KeyfitzEntropy
