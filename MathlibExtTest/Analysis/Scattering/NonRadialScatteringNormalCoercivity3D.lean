/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
import MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D` (`NC-9`)
-/

open MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D.schur_test_measure_bilinear_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schur_test_measure_bilinear_bound

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D.nonradial_curved_grazing_xray_stationary_phase_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_curved_grazing_xray_stationary_phase_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D.uv_curved_normal_op_scalar_coercivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uv_curved_normal_op_scalar_coercivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D.uv_curved_normal_op_sym2_schur_kernel_coercivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uv_curved_normal_op_sym2_schur_kernel_coercivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D.suv_curved_coercive_global_outer_shell_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms suv_curved_coercive_global_outer_shell_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D.nonRadialAnisoCurvedMetric3D_stationary_phase_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonRadialAnisoCurvedMetric3D_stationary_phase_witness_3D

/-- Concrete non-vacuity smoke test: instantiate the non-radial curved stationary-phase witness at
`ε = 1 / 10`. -/
example := nonRadialAnisoCurvedMetric3D_stationary_phase_witness_3D
  (ε := (1 / 10 : ℝ)) (by norm_num)

open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D Real in
/-- The board's point about `suv_curved_coercive_global_outer_shell_rigidity_3D`, checked: its
hypothesis `hcoer_cap` follows from the bare local cap hypothesis of the closure lemma, with
`E = Q₀ = R_rem = 0`, `c₀ = lam = 1`, `C_rem = C_ε = 0`. So the coercivity numbers carry no
information beyond that lemma's hypothesis (the converse direction is the theorem itself). -/
example {r₀ R : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hlocal : ∀ R₁ : ℝ, r₀ < R₁ → R₁ ≤ R →
      (∀ x ∈ outerShell3D R₁ R, g₁ x = g₀ x) →
      ∃ ε > 0, ∀ x ∈ outerShell3D (max r₀ (R₁ - ε)) R₁, g₁ x = g₀ x) :
    ∀ R₁ : ℝ, r₀ < R₁ → R₁ ≤ R →
      (∀ x ∈ outerShell3D R₁ R, g₁ x = g₀ x) →
      ∃ (ε c₀ C_rem C_ε lam E Q₀ R_rem : ℝ),
        0 < ε ∧ 0 < c₀ ∧ 0 ≤ C_rem ∧ 0 ≤ E ∧ 0 < lam ∧
        c₀ * E ≤ Q₀ ∧
        |R_rem| ≤ (C_rem / √lam + C_ε * ε) * E ∧
        C_ε * ε ≤ c₀ / 4 ∧
        (4 * C_rem / c₀) ^ 2 ≤ lam ∧
        Q₀ + R_rem ≤ 0 ∧
        (E = 0 → ∀ x ∈ outerShell3D (max r₀ (R₁ - ε)) R₁, g₁ x = g₀ x) := by
  intro R₁ h₁ h₂ h₃
  obtain ⟨ε, hε, h⟩ := hlocal R₁ h₁ h₂ h₃
  exact ⟨ε, 1, 0, 0, 1, 0, 0, 0, hε, one_pos, le_rfl, le_rfl, one_pos, by norm_num, by simp,
    by norm_num, by norm_num, by norm_num, fun _ => h⟩
