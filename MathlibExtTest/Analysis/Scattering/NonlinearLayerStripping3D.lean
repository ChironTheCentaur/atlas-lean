/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D

open Set
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D

/-! Axiom audits for `NonlinearLayerStripping3D` and the skeleton are run by the gate script
(`herglotz-d1/br-nl/nl3/gate/gate_nl3.sh`), which greps the printed axiom lists. -/

namespace MathlibExtTest.NonlinearLayerStripping3D

/-! ## Control: a depth that is positive on `(r₀, R]` but not uniform does not suffice

On `ℝ` with `r₀ = 1`, `R = 2`: `g₂` equals `g₁` except on the inner sphere `‖z‖ = 1`, and the
class `𝒢` consists of the metrics that equal `g₁` on `1 < ‖z‖` but not on all of the shell. The
step holds with `ψ = id` at every `r ∈ (1, 2]` with depth `(r - 1) / 2 > 0`, and it is closed in
`𝒢`, yet the conclusion of the loop is FALSE. So the uniform `δ` of `layer_stripping_loop` cannot
be weakened to a depth positive on `(r₀, R]`; `layer_stripping_loop_of_continuous_depth` needs
positivity at `r₀` too. -/

/-- The known metric on `ℝ`: `(u, w) ↦ u w`. -/
noncomputable def g₁ : MetricField ℝ := fun _ => ContinuousLinearMap.mul ℝ ℝ

/-- Equal to `g₁` except on the inner sphere. -/
noncomputable def g₂ : MetricField ℝ := fun z => if ‖z‖ = 1 then 0 else g₁ z

/-- Metrics equal to `g₁` on `1 < ‖z‖` but not on all of the shell `[1, 2]`. -/
def 𝒢 : Set (MetricField ℝ) :=
  {G | (∀ z : ℝ, 1 < ‖z‖ → G z = g₁ z) ∧ ∃ z ∈ shell (1 : ℝ) 2, G z ≠ g₁ z}

lemma g₁_ne_zero (z : ℝ) : g₁ z ≠ 0 := by
  intro h
  have := congrArg (fun T : ℝ →L[ℝ] ℝ →L[ℝ] ℝ => T 1 1) h
  simp [g₁] at this

theorem nonuniform_depth_fails :
    g₂ ∈ 𝒢 ∧ (∀ z : ℝ, ‖z‖ = 2 → g₂ z = g₁ z) ∧
    (∀ r ∈ Ioc (1 : ℝ) 2, ∀ G ∈ 𝒢, (∀ z ∈ shell r 2, G z = g₁ z) →
      ∃ ψ : LayerDiffeo ℝ ⊤ r, pull ψ.toHomeomorph G ∈ 𝒢 ∧
        ∀ z ∈ shell (max 1 (r - (r - 1) / 2)) r, pull ψ.toHomeomorph G z = g₁ z) ∧
    (∀ r ∈ Ioc (1 : ℝ) 2, 0 < (r - 1) / 2) ∧
    ¬ ∃ Ψ : LayerDiffeo ℝ ⊤ 2, pull Ψ.toHomeomorph g₂ ∈ 𝒢 ∧
      ∀ z ∈ shell (1 : ℝ) 2, pull Ψ.toHomeomorph g₂ z = g₁ z := by
  refine ⟨⟨fun z hz => ?_, 1, ⟨by simp, by norm_num⟩, ?_⟩, fun z hz => ?_, ?_, ?_, ?_⟩
  · have h1 : |z| ≠ 1 := by simpa using hz.ne'
    simp [g₂, h1]
  · simpa [g₂] using (g₁_ne_zero 1).symm
  · simp [g₂, hz]
  · intro r hr G hG _
    have hrefl : pull (LayerDiffeo.refl ℝ ⊤ r).toHomeomorph G = G := pull_id G
    refine ⟨LayerDiffeo.refl ℝ ⊤ r, by rw [hrefl]; exact hG, fun z hz => ?_⟩
    rw [hrefl]
    apply hG.1
    have h1 : 1 < r - (r - 1) / 2 := by linarith [hr.1]
    exact lt_of_lt_of_le h1 ((le_max_right _ _).trans hz.1)
  · intro r hr; linarith [hr.1]
  · rintro ⟨Ψ, ⟨-, z, hz, hne⟩, hall⟩
    exact hne (hall z hz)

end MathlibExtTest.NonlinearLayerStripping3D
