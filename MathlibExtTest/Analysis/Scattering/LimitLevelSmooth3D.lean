/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.LimitLevelSmooth3D
import Mathlib

open Set
open scoped ContDiff
open MathlibExt.Analysis.Scattering.LimitLevelSmooth3D
open MathlibExt.Analysis.Scattering.LimitLevelInjectivity3D

/-! Axiom audits are run by the gate script (`herglotz-d1/br-nl/lb3/lb3c/gate/gate_lb3c.sh`),
which greps the printed axiom lists. -/

namespace MathlibExtTest.LimitLevelSmooth3D

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

local instance : CompleteSpace (𝔼 →L[ℝ] 𝔼) := FiniteDimensional.completeSpace ℝ _

/-! ## Non-vacuity: the identity of the Euclidean shell `1 < ‖z‖ < 2`, `Γ₁ = Γ₂ = 0` -/

theorem fderiv_id_eq : fderiv ℝ (id : 𝔼 → 𝔼) = fun _ => ContinuousLinearMap.id ℝ 𝔼 :=
  funext fun _ => fderiv_id

theorem fderiv2_id_eq : fderiv ℝ (fderiv ℝ (id : 𝔼 → 𝔼)) = fun _ => 0 := by
  rw [fderiv_id_eq]; exact funext fun _ => fderiv_const_apply _

theorem id_jets : ShellJets (id : 𝔼 → 𝔼) (fderiv ℝ id) (fderiv ℝ (fderiv ℝ id)) 1 2 1 0 where
  hτ := one_pos
  hτρ := one_lt_two
  d1 z _ := by rw [fderiv_id_eq]; exact hasFDerivAt_id z
  d2 z _ := by rw [fderiv2_id_eq, fderiv_id_eq]; exact hasFDerivAt_const _ _
  b1 _ _ := by rw [fderiv_id_eq]; exact ContinuousLinearMap.norm_id_le
  b2 _ _ := by rw [fderiv2_id_eq]; exact le_of_eq ContinuousLinearMap.opNorm_zero

theorem id_jet_eq : ∀ z ∈ (openShell 1 2 : Set 𝔼), ∀ u w : 𝔼,
    fderiv ℝ (fderiv ℝ (id : 𝔼 → 𝔼)) z u w =
      (0 : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] 𝔼) (id z) (fderiv ℝ id z u) (fderiv ℝ id z w) -
        fderiv ℝ id z ((0 : 𝔼 → 𝔼 →L[ℝ] 𝔼 →L[ℝ] 𝔼) z u w) := by
  intro z _ u w
  rw [fderiv2_id_eq]; simp

/-- **Control (non-vacuity).** Every hypothesis of `exists_contDiffOn_extension` holds for the
identity of the Euclidean shell. -/
theorem euclid_extension : ∃ F : 𝔼 → 𝔼, ContDiffOn ℝ ∞ F (openShell (1 / 2) 2) ∧
    ∀ z ∈ band 1 2, F z = shellExt 1 2 (id : 𝔼 → 𝔼) z :=
  exists_contDiffOn_extension (Γ₁ := 0) (Γ₂ := 0) (U₁ := univ) (U₂ := univ) (s₀ := 1 / 2)
    id_jets contDiffOn_id id_jet_eq isOpen_univ isOpen_univ contDiffOn_const contDiffOn_const
    (by norm_num) (by norm_num) (fun _ _ _ => trivial) (fun _ _ _ => trivial)

/-- The extension of the identity is the identity on the band. -/
theorem shellExt_id {z : 𝔼} (hz : z ∈ band 1 2) : shellExt 1 2 (id : 𝔼 → 𝔼) z = z := by
  have h := tendsto_shellExt (F' := fun _ => ContinuousLinearMap.id ℝ 𝔼) (A := 1) one_pos
    one_lt_two (fun _ _ => hasFDerivAt_id _) (fun _ _ => ContinuousLinearMap.norm_id_le) hz
  have := mem_closure_iff_nhdsWithin_neBot.1 (band_subset_closure (V := 𝔼) one_pos one_lt_two hz)
  exact tendsto_nhds_unique h (Filter.tendsto_id.mono_left nhdsWithin_le_nhds)

theorem shellExt_d_id {z : 𝔼} (hz : z ∈ band 1 2) :
    shellExt 1 2 (fderiv ℝ (id : 𝔼 → 𝔼)) z = ContinuousLinearMap.id ℝ 𝔼 := by
  rw [fderiv_id_eq]
  have h := tendsto_shellExt (F := fun _ : 𝔼 => ContinuousLinearMap.id ℝ 𝔼) (F' := fun _ => 0)
    (A := 0) one_pos one_lt_two (fun _ _ => hasFDerivAt_const _ _)
    (fun _ _ => le_of_eq ContinuousLinearMap.opNorm_zero) hz
  have := mem_closure_iff_nhdsWithin_neBot.1 (band_subset_closure (V := 𝔼) one_pos one_lt_two hz)
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- **Control (non-vacuity), embedding form**: injectivity hypotheses hold for the identity. -/
theorem euclid_embedding : ∃ F : 𝔼 → 𝔼, ∃ W : Set 𝔼, IsOpen W ∧
    {z : 𝔼 | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2} ⊆ W ∧ W ⊆ openShell (1 / 2) 2 ∧ ContDiffOn ℝ ∞ F W ∧
    InjOn F W ∧ (∀ z ∈ W, Function.Injective (fderiv ℝ F z)) ∧
    ∀ z ∈ band 1 2, F z = shellExt 1 2 (id : 𝔼 → 𝔼) z ∧
      fderiv ℝ F z = shellExt 1 2 (fderiv ℝ id) z :=
  exists_embedding_extension (Γ₁ := 0) (Γ₂ := 0) (U₁ := univ) (U₂ := univ) (s₀ := 1 / 2)
    id_jets contDiffOn_id id_jet_eq isOpen_univ isOpen_univ contDiffOn_const contDiffOn_const
    (by norm_num) (by norm_num) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun x hx y hy hxy => by rwa [shellExt_id hx, shellExt_id hy] at hxy)
    (fun z hz => by rw [shellExt_d_id hz]; exact Function.injective_id)
    (by norm_num : (3 / 2 : ℝ) < 2)

end MathlibExtTest.LimitLevelSmooth3D
