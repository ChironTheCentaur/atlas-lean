/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchDirectionDev3D
import MathlibExt.Analysis.Scattering.ExitTimeCocycle3D

/-!
# Tests for `LaunchDirectionDev3D`

* Non-vacuity: the flat launch map `ψ(z, y) = y − z` (so `D²ψ = D³ψ = 0`, `M₂ = M₃ = 0`) meets
  every hypothesis of `launch_dir_dev` at `Δ = e₁`, `t = 1/2`.
* `nrm` is homogeneous of degree `0` and reads the launch slope: `N(e₁ + e₀) ≠ N(e₁)`.
* Axiom audits.
-/

open Set
open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA e0 e0_apply)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D
open MathlibExt.Analysis.Scattering.LaunchDirectionDev3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

noncomputable section

namespace MathlibExtTest.Analysis.Scattering.LaunchDirectionDev3D

/-- The flat launch map `ψ(z, y) = y − z`. -/
def flatL : E3 × E3 →L[ℝ] E3 :=
  ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3

theorem flatL_apply (p : E3 × E3) : flatL p = p.2 - p.1 := rfl

theorem iteratedFDeriv_flatL {n : ℕ} (hn : 2 ≤ n) (p : E3 × E3) :
    iteratedFDeriv ℝ n flatL p = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc : (fun y => fderiv ℝ flatL y) = fun _ => flatL := funext fun y => flatL.fderiv
  rw [iteratedFDeriv_succ_eq_comp_right, hc, iteratedFDeriv_const_of_ne (by omega)]
  exact (continuousMultilinearCurryRightEquiv' ℝ m (E3 × E3) E3).symm.map_zero

theorem tan_ei_one : tan (ei 1) = ei 1 := by
  ext i; fin_cases i <;> simp [tan, ei]

/-- **Non-vacuity of `launch_dir_dev`.** -/
example : ∃ C : ℝ, 0 ≤ C ∧
    ‖nrm (boxW flatL 0 1 (1 / 2) (ei 1)) -
      nrm (frzW (ownA₁ 1 flatL 0) (ownA₂ 1 flatL 0) (ownB 1 flatL 0) (ei 1))‖ ≤
      C * (1 / 2) * ‖ei 1‖ := by
  obtain ⟨C, hC, h⟩ := launch_dir_dev (a := 1) (M₂ := 0) (M₃ := 0) (cT := 1 / 2) (R := 1)
    one_pos le_rfl le_rfl (by norm_num) zero_le_one
  refine ⟨C, hC, (h flatL 0 (ei 1) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by simp [flatL_apply]) (fun v => by rw [flatL.fderiv]; simp [flatL_apply])
    (by rw [iteratedFDeriv_flatL le_rfl, norm_zero])
    (fun _ _ => flatL.contDiff.contDiffAt)
    (fun _ _ => by rw [iteratedFDeriv_flatL (by norm_num), norm_zero])
    (by intro h0; have := congrArg (fun v : E3 => v 1) h0; simp [ei] at this)
    (by rw [tan_ei_one, norm_ei]; norm_num) (by rw [norm_ei])).1⟩

/-- `nrm` is homogeneous of degree `0`. -/
example (V : E3) : nrm ((3 : ℝ) • V) = nrm V := nrm_smul (by norm_num) V

/-- `nrm` reads the launch slope: `N(e₁ + e₀)` and `N(e₁)` differ in the `e₀` entry. -/
example : nrm (ei 1 + e0) ≠ nrm (ei 1) := by
  intro h
  have h0 := congrArg (fun v : E3 => v 0) h
  have ht : tan (ei 1 + e0) = ei 1 := by
    ext i; fin_cases i <;> simp [tan, ei, e0_apply]
  simp only [nrm, ht, tan_ei_one, norm_ei, inv_one, one_smul] at h0
  simp [ei, e0_apply] at h0

/-- **Non-vacuity of `launch_dir_dev_slope`** (flat map, slope cap `L = 0`, no `SteepCut`). -/
example : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ‖nrm (boxW flatL 0 1 (1 / 8) (ei 1)) -
      nrm (frzW (ownA₁ 1 flatL 0) (ownA₂ 1 flatL 0) (ownB 1 flatL 0) (ei 1))‖ ≤
      C₀ * (1 + 0) ^ 3 * (1 / 8) * ‖ei 1‖ := by
  obtain ⟨C₀, hC, h⟩ := launch_dir_dev_slope (a := 1) (M₂ := 0) (M₃ := 0) (R := 1)
    one_pos le_rfl le_rfl zero_le_one
  have hb : boxW flatL 0 1 (1 / 8) (ei 1) 0 = 0 := by
    simp [boxW, flatL_apply, diagLin_apply, boxScaleA, ei]
  refine ⟨C₀, hC, (h 0 flatL 0 (ei 1) (1 / 8) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by simp [flatL_apply]) (fun v => by rw [flatL.fderiv]; simp [flatL_apply])
    (by rw [iteratedFDeriv_flatL le_rfl, norm_zero])
    (fun _ _ => flatL.contDiff.contDiffAt)
    (fun _ _ => by rw [iteratedFDeriv_flatL (by norm_num), norm_zero])
    (by intro h0; have := congrArg (fun v : E3 => v 1) h0; simp [ei] at this)
    (by rw [norm_ei]) (by rw [hb]; simp)).1⟩

/-- The `B`-independence in `nrm_fderiv_bounds_lin` is real: the cone constant `B` enters only
linearly, here at `B = 10`. -/
example : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ‖fderiv ℝ nrm (ei 1 + (9 : ℝ) • e0)‖ ≤ M₁ * 10 / 1 := by
  obtain ⟨M₁, _, hM₁, _, h⟩ := nrm_fderiv_bounds_lin
  have ht : tan (ei 1 + (9 : ℝ) • e0) = ei 1 := by
    ext i; fin_cases i <;> simp [tan, ei, e0_apply]
  have hn : ‖ei 1 + (9 : ℝ) • e0‖ ≤ 10 := by
    calc _ ≤ ‖ei 1‖ + ‖(9 : ℝ) • e0‖ := norm_add_le _ _
      _ = 10 := by rw [norm_ei, norm_smul, norm_e0]; norm_num
  have := (h 10 (by norm_num) _
    (by rw [ht]; intro h0; have := congrArg (fun v : E3 => v 1) h0; simp [ei] at this)
    (by rw [ht, norm_ei]; linarith)).1
  rw [ht, norm_ei] at this
  exact ⟨M₁, hM₁, this⟩

/-- info: 'MathlibExt.Analysis.Scattering.LaunchDirectionDev3D.launch_dir_dev_slope' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launch_dir_dev_slope

/-- info: 'MathlibExt.Analysis.Scattering.LaunchDirectionDev3D.nrm_fderiv_bounds_lin' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nrm_fderiv_bounds_lin

/-- info: 'MathlibExt.Analysis.Scattering.LaunchDirectionDev3D.dir_core_of' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dir_core_of

/-- info: 'MathlibExt.Analysis.Scattering.LaunchDirectionDev3D.launch_dir_dev_of' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launch_dir_dev_of

/-- info: 'MathlibExt.Analysis.Scattering.LaunchDirectionDev3D.one_add_pow_three_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_add_pow_three_le

/-- info: 'MathlibExt.Analysis.Scattering.LaunchDirectionDev3D.launch_dir_dev' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms launch_dir_dev

/-- info: 'MathlibExt.Analysis.Scattering.LaunchDirectionDev3D.sheet_weight_bridge' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sheet_weight_bridge

/-- info: 'MathlibExt.Analysis.Scattering.LaunchDirectionDev3D.nrm_fderiv_bounds' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nrm_fderiv_bounds

/-- info: 'MathlibExt.Analysis.Scattering.LaunchDirectionDev3D.steepCut_of_slope' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms steepCut_of_slope

/-- info: 'MathlibExt.Analysis.Scattering.ExitTimeCocycle3D.weight_flow_local' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ExitTimeCocycle3D.weight_flow_local

end MathlibExtTest.Analysis.Scattering.LaunchDirectionDev3D
