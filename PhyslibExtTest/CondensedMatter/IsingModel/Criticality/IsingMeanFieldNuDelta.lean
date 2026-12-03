/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.IsingMeanFieldNuDelta

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.IsingMeanFieldNuDelta`

* `γ ≥ 1` in `d = 3` with no hypotheses.
* `ν ≥ 1/2` in `d = 3` at `δ = 1/10`: `min(m, 1)^{2.2} ≤ C (β_c - β)`.
* The ODE lemma on `m(h) = h^{1/3}`-type data is exercised through `δ ≥ 3` from the named Prop.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.IsingMeanFieldNuDelta

open _root_.StatMech.Ising _root_.StatMech.Ising.Criticality _root_.StatMech.Ising.Triviality
open _root_.StatMech.Sharpness
open Set

/-- `β_c(3)`. -/
local notation "βc3" => _root_.StatMech.Ising.betaC 3

/-- `γ ≥ 1` in `d = 3`, unconditional. -/
example {β : ℝ} (h0 : 0 ≤ β) (h : β < βc3) : 1 / (6 * (βc3 - β)) ≤ isingFreeSusc 3 β :=
  ising_gamma_ge_one_three_uncond h0 h

/-- `ν ≥ 1/2` in `d = 3` with `δ = 1/10`. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 0 ≤ β → β < βc3 →
    min (isingAxisMass β) 1 ^ (2 + 2 * (1 / 10 : ℝ)) ≤ C * (βc3 - β) :=
  ising3d_mass_pow_le (by norm_num)

/-- `δ ≥ 3` in `d = 3` with the literature constant `K = 2d = 6`, from the named Prop. -/
example (hF : IsingCriticalFieldInequality 3 6 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ h ∈ Ioo (0 : ℝ) 1, c * h ≤ sctInfiniteFieldMag 3 βc3 h ^ 3 :=
  ising_delta_ge_three_of_fieldInequality (by norm_num) (by norm_num) (by norm_num) hF

/-- The ODE lemma with constant data `m ≡ 1` (where `1 - m² = 0`): `c h ≤ 1`. -/
example : ∀ h ∈ Ioo (0 : ℝ) 1,
    min (min (9 / (8 * 1)) (1 / (8 * 1))) (9 / (64 * 1 ^ 2 * 1)) * h ≤ (fun _ : ℝ => (1 : ℝ)) h ^ 3 :=
  imnd_cube_lower_of_ode (K := 1) (h₀ := 1) one_pos one_pos _ (fun _ _ => zero_le_one)
    (fun _ _ _ _ _ => le_rfl) (fun _ _ => differentiableAt_const _)
    (fun h _ => by simp)

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.IsingMeanFieldNuDelta
