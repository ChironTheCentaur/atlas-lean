/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.NonlinearLensInvariance3D
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.NonlinearLensInvariance3D

/-! Witness for `NonlinearLensInvariance3D`: the hypotheses of `lens_invariance` hold for a
NON-TRIVIAL `LayerDiffeo` (a rotation about the `z₂`-axis by an angle that is `0` for
`‖z‖ ≥ r` and positive inside) and the Euclidean metric, so the field is not vacuous. Axiom audits
are run by the gate script (`herglotz-d1/br-nl/nl4/gate/gate_nl4.sh`). -/

namespace MathlibExtTest.NonlinearLensInvariance3D

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Rotation by the angle `t` about the `z₂`-axis. -/
noncomputable def rotZ (t : ℝ) (z : 𝔼) : 𝔼 :=
  !₂[Real.cos t * z 0 - Real.sin t * z 1, Real.sin t * z 0 + Real.cos t * z 1, z 2]

theorem norm_rotZ (t : ℝ) (z : 𝔼) : ‖rotZ t z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [rotZ, Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem rotZ_neg (t : ℝ) (z : 𝔼) : rotZ (-t) (rotZ t z) = z := by
  have h := Real.sin_sq_add_cos_sq t
  ext i; fin_cases i <;> simp [rotZ]
  · linear_combination z 0 * h
  · linear_combination z 1 * h

theorem rotZ_zero (z : 𝔼) : rotZ 0 z = z := by
  ext i; fin_cases i <;> simp [rotZ]

theorem contDiff_rotZ {f : 𝔼 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => rotZ (f z) z) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun z : 𝔼 => z i) := fun i =>
    (EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).contDiff
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp only [rotZ]
  · exact ((Real.contDiff_cos.comp hf).mul (hc 0)).sub ((Real.contDiff_sin.comp hf).mul (hc 1))
  · exact ((Real.contDiff_sin.comp hf).mul (hc 0)).add ((Real.contDiff_cos.comp hf).mul (hc 1))
  · exact hc 2

/-- The angle: `smoothTransition (r² - ‖z‖²)`, `0` for `‖z‖ ≥ r`. -/
noncomputable def angle (r : ℝ) (z : 𝔼) : ℝ := Real.smoothTransition (r ^ 2 - ‖z‖ ^ 2)

theorem contDiff_angle (r : ℝ) : ContDiff ℝ ∞ (angle r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem angle_rotZ (r t : ℝ) (z : 𝔼) : angle r (rotZ t z) = angle r z := by
  simp [angle, norm_rotZ]

/-- **A non-trivial `LayerDiffeo`**: `z ↦ rotZ (angle r z) z`, inverse `z ↦ rotZ (-angle r z) z`. -/
noncomputable def twist (r : ℝ) (hr : 0 < r) : LayerDiffeo 𝔼 ∞ r where
  toHomeomorph :=
    { toFun := fun z => rotZ (angle r z) z
      invFun := fun z => rotZ (-angle r z) z
      left_inv := fun z => by simp only [angle_rotZ]; exact rotZ_neg _ z
      right_inv := fun z => by
        simp only [angle_rotZ]
        simpa using rotZ_neg (-angle r z) z
      continuous_toFun := (contDiff_rotZ (contDiff_angle r)).continuous
      continuous_invFun := (contDiff_rotZ (contDiff_angle r).neg).continuous }
  contDiff := contDiff_rotZ (contDiff_angle r)
  contDiff_symm := contDiff_rotZ (contDiff_angle r).neg
  fix z hz := by
    have h0 : angle r z = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [hr.le])
    change rotZ (angle r z) z = z
    rw [h0, rotZ_zero]

/-- `twist` moves the point `(r/2, 0, 0)`. -/
theorem twist_nontrivial (r : ℝ) (hr : 0 < r) :
    (twist r hr).toHomeomorph !₂[r / 2, 0, 0] ≠ !₂[r / 2, 0, 0] := by
  intro h
  have h1 := congrArg (fun z : 𝔼 => z 1) h
  change (rotZ (angle r !₂[r / 2, 0, 0]) !₂[r / 2, 0, 0]) 1 = 0 at h1
  have hpos : 0 < angle r !₂[r / 2, 0, 0] := by
    apply Real.smoothTransition.pos_of_pos
    rw [EuclideanSpace.norm_eq]
    rw [Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_three]
    nlinarith
  have hle : angle r !₂[r / 2, 0, 0] ≤ 1 := Real.smoothTransition.le_one _
  have hsin : 0 < Real.sin (angle r !₂[r / 2, 0, 0]) :=
    Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_gt_three])
  simp [rotZ] at h1
  rcases h1 with h1 | h1
  · linarith
  · linarith

/-- The Euclidean metric field and its (zero) derivative field. -/
noncomputable def euclid : Form3D := fun _ => innerSL ℝ

/-- **Non-vacuity of the field**: the Euclidean metric has its own ball lens data, and
`lens_invariance` applies to the non-trivial `twist`. -/
theorem lens_invariance_twist (r₀ R r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    ContDiff ℝ ∞ (pull (twist r hr).toHomeomorph euclid) ∧
      ∃ DG' : 𝔼 → 𝔼 → 𝔼 → 𝔼 →L[ℝ] ℝ, HasDerivField (pull (twist r hr).toHomeomorph euclid) DG' ∧
        SameLensDataIn euclid (pull (twist r hr).toHomeomorph euclid) 0 DG' r₀ 0 R := by
  have hL : SameLensDataIn euclid euclid 0 0 r₀ 0 R := by
    intro γ γ' γ'' T hγ hm hp
    exact ⟨γ, γ', γ'', ⟨hγ.hτ, fun t ht => ⟨norm_nonneg _, (hγ.in_shell t ht).2⟩,
      hγ.hasDeriv_γ, hγ.hasDeriv_γ', hγ.ode, hγ.unit⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨hs, -, DG', hD, hl⟩ := lens_invariance hr hrR (twist r hr) contDiff_const
    (fun x a b => hasFDerivAt_const _ x) (fun x u w => real_inner_comm w u) hL
  exact ⟨hs, DG', hD, hl⟩

end MathlibExtTest.NonlinearLensInvariance3D
