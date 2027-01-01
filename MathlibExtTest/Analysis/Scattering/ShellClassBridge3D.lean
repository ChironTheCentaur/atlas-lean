/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellClassBridge3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellClassBridge3D`

* Non-vacuity: the Euclidean metric on the shell `1 ≤ ‖z‖ ≤ 3` with `d = 1/2` meets every
  hypothesis of `shell_classBridge` (strict convexity by `euclid_sphere_convex`), and the level
  `r = 2` is in the margin class `m = 1/10`, so one class holds that cap for every rotation `O`;
  `Mem.hess_le_kappaMax` then applies at the collar point `2 e₀`.
* Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.ShellClassBridge3D

open Set
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.ShellClassBridge3D

/-- Scalings with the lateral room `1/2 + 1/2 + 2 < 4 = λ₂`. -/
noncomputable def σ₀ : ShellScalings where
  l₂ := 4
  lt := 1 / 2
  lw := 1 / 2
  lℓ := 1
  m₂ := 1
  m₃ := 1
  lt_pos := by norm_num
  lw_pos := by norm_num
  lℓ_pos := by norm_num
  m₂_pos := by norm_num
  m₃_pos := by norm_num
  lateral_room := by norm_num

/-- The level `r = 2` of the shell `1 ≤ ‖z‖ ≤ 3`, `d = 1/2`, has all margins `≥ 1/10`. -/
theorem two_mem :
    (2 : ℝ) ∈ MathlibExt.Analysis.Scattering.UniformLayerStep3D.ChartClass
      (MathlibExt.Analysis.Scattering.TauChartFamily3D.sphereMarg (1 / 2) 1 3)
      (fun _ => 1 / 10) := by
  intro i
  fin_cases i <;>
    norm_num [MathlibExt.Analysis.Scattering.TauChartFamily3D.sphereMarg]

/-- The Euclidean shell `1 ≤ ‖z‖ ≤ 3` at depth `d = 1/2`, through the explicit-constant form
`shell_classBridge_of` (`κ = 1/3`, `c_G = 1`): the d-ceiling reads `(1/2)/((3/2)(11/10)) < 1/3`. -/
theorem shell_euclid : ∃ K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass,
    K.rlo = 1 + 1 / 10 ∧ K.rhi = 3 - 1 / 10 ∧ K.dlo = 1 / 2 ∧ K.dhi = 1 / 2 ∧ K.l₂ = σ₀.l₂ ∧
      K.m₁ = 1 / 10 ∧ K.m₄ = 1 / 10 ∧ K.ηbar = min (1 / 10 / 2) (1 / 10 / (2 * σ₀.l₂)) ∧
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ), r ∈ MathlibExt.Analysis.Scattering.UniformLayerStep3D.ChartClass
        (MathlibExt.Analysis.Scattering.TauChartFamily3D.sphereMarg (1 / 2) 1 3) (fun _ => 1 / 10) →
        K.Mem O r (1 / 2) (fun _ => innerSL ℝ) (shellCollar 1 3 fun _ => 1 / 10)
          (MathlibExt.Analysis.Scattering.UCOnTau3D.shellXt 3) := by
  have h0 : ∀ z ∈ shellAnn 1 3 (fun _ => (1 : ℝ) / 10), z ≠ 0 := fun z hz h => by
    have := hz.1; rw [h, norm_zero] at this; norm_num at this
  have hR : ∀ z ∈ shellAnn 1 3 (fun _ => (1 : ℝ) / 10), ‖z‖ ≤ 3 := fun z hz => by
    have := hz.2; norm_num at this; linarith
  refine shell_classBridge_of σ₀ (d := 1 / 2) (r₀ := 1) (R := 3) (m := fun _ => 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) contDiff_const
    MathlibExt.Analysis.Scattering.PolarCapScatChart3D.smoothMetric_euclid (fun _ => by norm_num)
    (by norm_num) (κ := 3⁻¹) (cG := 1) (by norm_num) one_pos (fun z _ u => ?_)
    (euclid_conv_const h0 hR) (by norm_num)
  change 1 * ‖u‖ ^ 2 ≤ inner ℝ u u
  rw [one_mul, real_inner_self_eq_norm_sq]

/-- **Non-vacuity.** One class holds the cap at level `2` for every rotation. -/
example : ∃ K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass,
    ∀ O : E3 ≃ₗᵢ[ℝ] E3, K.Mem O 2 (1 / 2) (fun _ => innerSL ℝ)
      (shellCollar 1 3 fun _ => 1 / 10) (MathlibExt.Analysis.Scattering.UCOnTau3D.shellXt 3) := by
  obtain ⟨K, -, -, -, -, -, -, -, -, hK⟩ := shell_euclid
  exact ⟨K, fun O => hK O 2 two_mem⟩

/-- **κ_max applies to the witness class** at the collar point `2 e₀`. -/
example : ∃ K : MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass,
    ∀ u : E3, MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.hessG
      (fun _ => innerSL ℝ) (MathlibExt.Analysis.Scattering.UCOnTau3D.shellXt 3)
      ((2 : ℝ) • MathlibExt.Analysis.Scattering.PolarCapScatChart3D.e 0) u u ≤
      kappaMax K * ‖fderiv ℝ (MathlibExt.Analysis.Scattering.UCOnTau3D.shellXt 3)
        ((2 : ℝ) • MathlibExt.Analysis.Scattering.PolarCapScatChart3D.e 0)‖ *
        innerSL ℝ u u := by
  obtain ⟨K, -, -, -, -, -, -, -, -, hK⟩ := shell_euclid
  have hz : (2 : ℝ) • MathlibExt.Analysis.Scattering.PolarCapScatChart3D.e 0 ∈
      shellCollar 1 3 fun _ => 1 / 10 := by
    have : ‖(2 : ℝ) • MathlibExt.Analysis.Scattering.PolarCapScatChart3D.e 0‖ = 2 := by
      simp [norm_smul, MathlibExt.Analysis.Scattering.PolarCapScatChart3D.e]
    simp only [shellCollar, Set.mem_ofPred_eq, this]
    norm_num
  exact ⟨K, fun u => Mem.hess_le_kappaMax (hK (LinearIsometryEquiv.refl ℝ E3) 2 two_mem)
    (isOpen_shellCollar _ _ _) hz u⟩

/--
info: 'MathlibExt.Analysis.Scattering.ShellClassBridge3D.shell_classBridge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellClassBridge3D.shell_classBridge

/--
info: 'MathlibExt.Analysis.Scattering.ShellClassBridge3D.shell_classBridge_of' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellClassBridge3D.shell_classBridge_of

/--
info: 'MathlibExt.Analysis.Scattering.ShellClassBridge3D.euclid_sphere_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellClassBridge3D.euclid_sphere_convex

/--
info: 'MathlibExt.Analysis.Scattering.ShellClassBridge3D.norm_mem_of_closure' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellClassBridge3D.norm_mem_of_closure

/--
info: 'MathlibExt.Analysis.Scattering.ShellClassBridge3D.Mem.hess_le_kappaMax' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellClassBridge3D.Mem.hess_le_kappaMax

/--
info: 'MathlibExt.Analysis.Scattering.ShellClassBridge3D.sqrt_two_mul_lt_lateral' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellClassBridge3D.sqrt_two_mul_lt_lateral

end MathlibExtTest.Analysis.Scattering.ShellClassBridge3D
