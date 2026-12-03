/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingBoxAGThirdTerm

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingBoxAGThirdTerm`

* The key bound `Q ≤ ⟨σ_u σ_k⟩ · R` on a finite graph.
* `III_Λ ≤ 2β · 2d · B · R_Λ` in `d = 4`.
* The box hypothesis from C2a's derivative identity and first-order bound, and unconditionally.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingBoxAGThirdTerm

open _root_.StatMech.Ising _root_.StatMech.Ising.Triviality Set

/-- `Q(o; u, k, l, x) ≤ ⟨σ_u σ_k⟩ · R(o; k, l, x)` on `Fin 3` with the complete graph. -/
example {β : ℝ} (hβ : 0 ≤ β) (o u k l x : Fin 3) :
    agtQ (⊤ : SimpleGraph (Fin 3)) β (fun _ => 1) o u k l x ≤
      twoPt (⊤ : SimpleGraph (Fin 3)) β
        (fun _ => 1) u k * agtR (⊤ : SimpleGraph (Fin 3)) β (fun _ => 1) o k l x :=
  agtQ_le_twoPt_mul_agtR hβ (fun _ _ => zero_le_one) o u k l x

/-- `III_Λ ≤ 2β · 2d · B · R_Λ` in `d = 4`. -/
example {β : ℝ} (hβ : 0 ≤ β) (hlt : β < _root_.StatMech.Ising.betaC 4) (n : ℕ) :
    agfBoxIII 4 n β ≤ 2 * β * ((2 * (4 : ℕ) : ℝ) * isingBubble 4 β) * agfBoxR 4 n β :=
  agt_boxIII_le_two_beta (by norm_num) hβ hlt n

/-- The box hypothesis with `C = 2d β_c` from the first-order term. -/
example {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hD : ∀ n : ℕ, ∀ β ∈ Ico β₀ (_root_.StatMech.Ising.betaC 4),
      HasDerivAt (isrBoxSusc 4 n) (agfBoxR 4 n β) β)
    (hF : ∀ n : ℕ, ∀ β ∈ Ico β₀ (_root_.StatMech.Ising.betaC 4),
      agcBoxGauss 4 n β - bagBoxT 4 n β - agfBoxIII 4 n β ≤ agfBoxR 4 n β) :
    BoxAizenmanGrahamT 4 β₀ (2 * (4 : ℕ) * _root_.StatMech.Ising.betaC 4) :=
  boxAizenmanGrahamT_of_firstOrder (by norm_num) hβ₀ hD hF

/-- The box hypothesis, unconditionally, in `d = 4`. -/
example {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) :
    BoxAizenmanGrahamT 4 β₀ (2 * (4 : ℕ) * _root_.StatMech.Ising.betaC 4) :=
  boxAizenmanGrahamT_proved (by norm_num) hβ₀

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.IsingBoxAGThirdTerm
