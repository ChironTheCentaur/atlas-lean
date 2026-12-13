/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Janson's inequalities

Let `R` be a random subset of a finite ground set containing each element independently, let
`S₁, …, S_k` be subsets of the ground set and `Aᵢ` the event `Sᵢ ⊆ R`. With
`μ = ∑ᵢ P(Aᵢ)` and `Δ = ∑ P(Aᵢ ∩ Aⱼ)` over ordered pairs `i ≠ j` with `Sᵢ ∩ Sⱼ ≠ ∅`, Janson's
inequalities bound the probability that no `Aᵢ` occurs:

* `P(no Aᵢ) ≤ exp(-μ + Δ/2)` (first Janson inequality);
* `P(no Aᵢ) ≤ exp(-μ² / (2Δ))` when `Δ ≥ μ` (second Janson inequality).

Reference: Y. Zhao, *The Probabilistic Method in Combinatorics*, MIT 18.218 lecture notes,
Spring 2019, Setup 7.10, Theorems 7.11 and 7.14 (https://yufeizhao.com/pm/sp19/pmnotes.pdf);
originally S. Janson, T. Łuczak and A. Ruciński (1990).
-/
module

public import MathlibExt.Probability.Combinatorics.JansonInequality
