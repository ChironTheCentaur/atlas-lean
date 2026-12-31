/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.LimitLevelJetData3D
import Mathlib

open Set
open scoped ContDiff
open MathlibExt.Analysis.Scattering.LimitLevelJetData3D
open MathlibExt.Analysis.Scattering.LimitLevelClosed3D
open MathlibExt.Analysis.Scattering.LimitLevelInjectivity3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D (SphereGauge pull pull_apply)
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)

/-! Axiom audits are run by the gate script
(`herglotz-d1/br-nl/lb3/lb3c/jetdata/gate/gate_jetdata.sh`), which greps the printed axiom lists. -/

namespace MathlibExtTest.LimitLevelJetData3D

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

local instance : CompleteSpace (𝔼 →L[ℝ] 𝔼) := FiniteDimensional.completeSpace ℝ _

/-! ## Non-vacuity: identity level maps of the Euclidean shell `1 ≤ ‖z‖ ≤ 2` -/

/-- The identity first gauge. -/
def idGauge : SphereGauge 𝔼 ∞ 2 where
  toFun := id
  source := univ
  isOpen_source := isOpen_univ
  closedBall_subset := subset_univ _
  contDiffOn := contDiffOn_id
  injOn := injOn_id _
  fix_sphere _ _ := rfl
  image_closedBall := image_id _

/-- The family: the identity at every level. -/
def idFam : (σ : ℝ) → ShellEmbedding σ 2 := fun σ => ShellEmbedding.id σ 2

theorem limMap_id : limMap 1 idFam = id := rfl

theorem fderiv_id_eq : fderiv ℝ (id : 𝔼 → 𝔼) = fun _ => ContinuousLinearMap.id ℝ 𝔼 :=
  funext fun _ => fderiv_id

theorem fderiv2_id_eq : fderiv ℝ (fderiv ℝ (id : 𝔼 → 𝔼)) = fun _ => 0 := by
  rw [fderiv_id_eq]; funext _; exact fderiv_const_apply _

theorem euclid_metric : IsMetricOnBall euclid3D 2 :=
  ⟨fun _ a b => real_inner_comm b a, fun _ _ _ hv => real_inner_self_pos.2 hv⟩

theorem euclid_deriv : IsDerivField euclid3D (fun _ _ _ => 0) := fun _ _ _ =>
  hasFDerivAt_const _ _

theorem euclid_convex (R : ℝ) : BoundaryStrictlyConvex euclid3D (fun _ _ _ => 0) R := by
  intro z v a _ _ hv ha
  have ha0 : a = 0 := by
    have h := ha a
    simp only [euclid3D, koszulForm, zero_apply, mul_zero, sub_zero,
      add_zero] at h
    exact inner_self_eq_zero.mp h
  have hv' : inner ℝ v v = (1 : ℝ) := hv
  rw [ha0, inner_zero_right, add_zero, ← real_inner_self_eq_norm_sq, hv']
  exact one_pos

theorem pull_id_euclid : pull (fun z : 𝔼 => z) euclid3D = euclid3D := by
  funext z; ext u w; simp [pull_apply, euclid3D, show (fun z : 𝔼 => z) = id from rfl]

theorem id_level (σ : ℝ) : IsLevelMap euclid3D euclid3D idGauge σ (idFam σ) := by
  refine ⟨fun z _ => ⟨rfl, rfl⟩, fun z _ => by rw [show (idFam σ).toFun = fun z => z from rfl,
    pull_id_euclid], ⟨univ, isOpen_univ, subset_univ _, ?_⟩⟩
  refine (contDiffOn_const (c := euclid3D 0)).congr fun z _ => ?_
  by_cases h : z ∈ (idFam σ).source ∧ ‖z‖ ≤ 2
  · rw [carried_eq_pull _ h.1 h.2, show (idFam σ).toFun = fun z => z from rfl, pull_id_euclid]
    rfl
  · rw [carried_eq_of_lt _ (lt_of_not_ge fun h' => h ⟨trivial, h'⟩)]; rfl

/-- **Control (non-vacuity).** Every hypothesis of `limitJetData_of_metrics` holds for the
identity family of the Euclidean shell `1 ≤ ‖z‖ ≤ 2`. -/
theorem euclid_jetData :
    LimitJetData euclid3D euclid3D (fun _ _ _ => 0) (fun _ _ _ => 0) 1 2 idFam :=
  limitJetData_of_metrics one_pos one_lt_two contDiff_const contDiff_const euclid_metric
    euclid_metric euclid_deriv euclid_deriv idGauge idFam (fun σ _ => id_level σ)
    (fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)

/-- The jet data feeds `exists_closed_level_map` (the consumer), with the Christoffel fields and
constants it produced. -/
theorem euclid_closed_of_jetData :
    ∃ Ψ : ShellEmbedding 1 2, IsLevelMap euclid3D euclid3D idGauge 1 Ψ := by
  obtain ⟨A, B, J, I, Γ₁, Γ₂, U₁, U₂, s₀, hjet, hU₁, hU₂, hΓ₁, hΓ₂, hs₀, hs₀R, h₁, h₂⟩ :=
    euclid_jetData
  exact exists_closed_level_map idGauge one_pos one_lt_two contDiff_const contDiff_const
    euclid_metric euclid_metric euclid_deriv euclid_deriv (euclid_convex 1) (euclid_convex 2) idFam
    (fun σ _ => id_level σ) (fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩) J I hjet hU₁ hU₂ hΓ₁ hΓ₂ hs₀ hs₀R
    h₁ h₂

end MathlibExtTest.LimitLevelJetData3D
