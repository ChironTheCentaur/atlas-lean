/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.LimitLevelClosed3D
import Mathlib

open Set
open scoped ContDiff
open MathlibExt.Analysis.Scattering.LimitLevelClosed3D
open MathlibExt.Analysis.Scattering.LimitLevelInjectivity3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D (SphereGauge pull pull_apply)
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)

/-! Axiom audits are run by the gate script (`herglotz-d1/br-nl/lb3/lb3c/gate/gate_lb3c.sh`),
which greps the printed axiom lists. -/

namespace MathlibExtTest.LimitLevelClosed3D

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

local instance : CompleteSpace (𝔼 →L[ℝ] 𝔼) := FiniteDimensional.completeSpace ℝ _

/-! ## Non-vacuity: identity level maps of the Euclidean shell `1 ≤ ‖z‖ ≤ 2`, `Γ₁ = Γ₂ = 0` -/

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

theorem id_jets : ShellJets (limMap 1 idFam) (fderiv ℝ (limMap 1 idFam))
    (fderiv ℝ (fderiv ℝ (limMap 1 idFam))) 1 2 1 0 where
  hτ := one_pos
  hτρ := one_lt_two
  d1 z _ := by rw [limMap_id, fderiv_id_eq]; exact hasFDerivAt_id z
  d2 z _ := by rw [limMap_id, fderiv2_id_eq, fderiv_id_eq]; exact hasFDerivAt_const _ _
  b1 _ _ := by rw [limMap_id, fderiv_id_eq]; exact ContinuousLinearMap.norm_id_le
  b2 _ _ := by rw [limMap_id, fderiv2_id_eq]; exact le_of_eq ContinuousLinearMap.opNorm_zero

theorem id_isometry : ShellIsometry euclid3D euclid3D (fun _ _ _ => 0) (fun _ _ _ => 0)
    (limMap 1 idFam) (fderiv ℝ (limMap 1 idFam)) (fderiv ℝ (fderiv ℝ (limMap 1 idFam))) 1 2 where
  iso _ _ _ _ := by rw [limMap_id, fderiv_id_eq]; rfl
  geod _ _ _ _ h w := by
    rw [limMap_id, fderiv2_id_eq, fderiv_id_eq]; simpa using h w

theorem id_jet_eq : ∀ z ∈ (openShell 1 2 : Set 𝔼), ∀ u w : 𝔼,
    fderiv ℝ (fderiv ℝ (limMap 1 idFam)) z u w =
      (0 : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] 𝔼) (limMap 1 idFam z) (fderiv ℝ (limMap 1 idFam) z u)
          (fderiv ℝ (limMap 1 idFam) z w) -
        fderiv ℝ (limMap 1 idFam) z ((0 : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] 𝔼) z u w) := by
  intro z _ u w
  rw [limMap_id, fderiv2_id_eq]; simp

/-- **Control (non-vacuity).** Every hypothesis of `exists_closed_level_map` holds for the
identity family of the Euclidean shell `1 ≤ ‖z‖ ≤ 2`. -/
theorem euclid_closed : ∃ Ψ : ShellEmbedding 1 2, IsLevelMap euclid3D euclid3D idGauge 1 Ψ :=
  exists_closed_level_map (U₁ := univ) (U₂ := univ) (s₀ := 1 / 2) idGauge one_pos one_lt_two
    contDiff_const contDiff_const euclid_metric euclid_metric euclid_deriv euclid_deriv
    (euclid_convex 1) (euclid_convex 2) idFam (fun σ _ => id_level σ)
    (fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩) id_jets id_isometry id_jet_eq isOpen_univ isOpen_univ
    contDiffOn_const contDiffOn_const (by norm_num) (by norm_num) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial)

end MathlibExtTest.LimitLevelClosed3D
