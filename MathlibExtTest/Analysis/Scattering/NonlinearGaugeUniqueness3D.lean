/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonlinearGaugeUniqueness3D
import Mathlib

open Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonlinearGaugeUniqueness3D

/-! Witness for `NonlinearGaugeUniqueness3D`: the hypotheses on the metrics are met by the
Euclidean metric, so `shell_isometry_unique` gives a rigidity statement for Euclidean isometries of
the shell, including the solid ball (`τ = 0`). Axiom audits are run by the gate script
(`herglotz-d1/br-nl/lb2/gate/gate_lb2.sh`). -/

namespace MathlibExtTest.NonlinearGaugeUniqueness3D

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean metric field. -/
noncomputable def euclid : Form3D := fun _ => innerSL ℝ

theorem isMetricOnBall_euclid (R : ℝ) : IsMetricOnBall euclid R := by
  refine ⟨fun x a b => real_inner_comm b a, fun z _ v hv => ?_⟩
  have : (innerSL ℝ v) v = ‖v‖ ^ 2 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  simpa [euclid, this] using pow_pos (norm_pos_iff.2 hv) 2

/-- **A Euclidean isometry of the shell that is the identity to first order on `S_R` is the
identity on the shell.** -/
theorem euclid_shell_isometry_eq_id {τ R : ℝ} (hτ : 0 ≤ τ) (hτR : τ < R) {Ψ : 𝔼 → 𝔼}
    {U : Set 𝔼} (hU : IsOpen U) (hsU : outerShell3D τ R ⊆ U) (hΨ : ContDiffOn ℝ 2 Ψ U)
    (hball : ∀ z ∈ outerShell3D τ R, ‖Ψ z‖ ≤ R)
    (hiso : ∀ z ∈ outerShell3D τ R, ∀ u w : 𝔼,
      inner ℝ (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w) = inner ℝ u w)
    (hval : ∀ z : 𝔼, ‖z‖ = R → Ψ z = z)
    (hjet : ∀ z : 𝔼, ‖z‖ = R → fderiv ℝ Ψ z = ContinuousLinearMap.id ℝ 𝔼) :
    ∀ z ∈ outerShell3D τ R, Ψ z = z ∧ fderiv ℝ Ψ z = ContinuousLinearMap.id ℝ 𝔼 := by
  have h := shell_isometry_unique (Ψ' := id) hτ hτR contDiff_const (isMetricOnBall_euclid R)
    contDiff_const (isMetricOnBall_euclid R) hU hsU hΨ contDiffOn_id hball
    (fun z hz => hz.2) (fun z hz u w => by simpa [euclid] using hiso z hz u w)
    (fun z hz u w => by simp) hval (fun z hz => by rw [hjet z hz, fderiv_id])
  intro z hz
  obtain ⟨h1, h2⟩ := h z hz
  exact ⟨h1, h2.trans fderiv_id⟩

end MathlibExtTest.NonlinearGaugeUniqueness3D
