/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
import MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D

/-!
# Tests for `TwoSidedGrazingFlowRegularity3D` (`NC-16b`, `BR-8a` and `BR-8c`)

Smoke tests (the non-radial witness fires with a positive exit-time floor), negative controls
(each shows a hypothesis is load-bearing, by a false instance or by the theorem no longer
applying), and axiom guards.
-/

open Set Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D
open MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Smoke tests -/

/-- The non-radial metric `nonRadialAnisoCurvedMetric3D (1 / 10)` launches a two-sided grazing
geodesic whose exit times are both positive, bounded below by an explicit floor. -/
example : ∃ tm tp : ℝ, 0 < (1 / 4 : ℝ) * √(1 / 2) ∧ (1 / 4) * √(1 / 2) ≤ min tm tp ∧
    0 < tm ∧ 0 < tp := by
  obtain ⟨_, _, _, tm, tp, h, -, -, hfl⟩ :=
    exists_twoSided_grazing_geodesic_nonRadialAniso_3D_example
  exact ⟨tm, tp, by positivity, hfl, h.htm, h.htp⟩

/-- The witness metric really is non-radial: it differs at two points of the same radius. -/
example : ∃ z₁ ∈ outerShell3D (1 / 2 : ℝ) 1, ∃ z₂ ∈ outerShell3D (1 / 2 : ℝ) 1,
    ‖z₁‖ = ‖z₂‖ ∧
      nonRadialAnisoCurvedMetric3D (1 / 10) z₁ ≠ nonRadialAnisoCurvedMetric3D (1 / 10) z₂ := by
  have W := quadIndex_nonradial_aniso_convex_foliation_witness_3D (ε := 1 / 10)
    (by norm_num [abs_of_pos])
  dsimp only at W
  exact (W.2.2.2.2.2.2.2.2 (by norm_num)).1

/-- The Lipschitz constant of the witness metric at `ε = 1/10` is `1/4`. -/
example {x y : E3} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖nonRadialAnisoCurvedMetric3D (1 / 10) x - nonRadialAnisoCurvedMetric3D (1 / 10) y‖ ≤
      (1 / 4) * ‖x - y‖ := by
  have h := nonRadialAnisoCurvedMetric3D_lipschitz (ε := 1 / 10) hx hy
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] at h
  linarith

/-- Equal exit times are a special case: the floor applies to the symmetric case too. -/
example {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → E3} {r₀ R τ : ℝ}
    (h : IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ τ) : 0 < τ := h.htp

/-- Gronwall with equal launch data: a geodesic is at phase distance `0` from itself. -/
example {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → P} {S : Set P}
    {K : NNReal} (hF : LipschitzOnWith K F S) {y : ℝ → P}
    (hy : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt y (F (y t)) (Icc (-1) 1) t)
    (hyS : ∀ t ∈ Icc (-1 : ℝ) 1, y t ∈ S) : dist (y (1 / 2)) (y (1 / 2)) = 0 := by
  have := gronwall_twoSided hF (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) hy hy hyS hyS
    (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [dist_self, zero_mul] at this ⊢

/-- Time reversal applied twice gives back the exit times in the original order. -/
example {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → E3} {r₀ R tm tp : ℝ} (hR : 0 < R)
    (hg_d : ∀ x ∈ Metric.closedBall (0 : E3) R, ∀ a b : E3,
      HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (h : IsTwoSidedGrazingGeodesic3D g Dg γ γ' γ'' r₀ R tm tp) : 0 < tp ∧ 0 < tm := by
  have h2 := twoSided_reverse hR hg_d (twoSided_reverse hR hg_d h)
  exact ⟨h2.htp, h2.htm⟩

/-- The flow Lipschitz constant is at least `1`. -/
example (c₀ M Lg L V : ℝ) : 1 ≤ flowLip c₀ M Lg L V := le_max_left _ _

/-! ## Negative controls -/

/-- `abs_quadIndex_sub_le` needs `a ≤ 1`: at `a = 3`, `b = 0` the bound is false. -/
example : ¬ (|quadIndex 1 (1 / 100) 3 - quadIndex 1 (1 / 100) 0| ≤ (1 / 50) * |(3 : ℝ) - 0|) := by
  simp only [quadIndex]; norm_num [abs_of_pos]

/-- `quadIndex_mem_Icc` needs `a ≤ 1`: `n(2) = 104/100 > 101/100`. -/
example : ¬ (quadIndex 1 (1 / 100) 2 ≤ 101 / 100) := by
  simp only [quadIndex]; norm_num

/-- The floor needs `r_max < R`: at `r_max = R` it is `0`, not positive. -/
example {R c₀ : ℝ} : ¬ (0 < (R - R) * √c₀) := by simp

set_option linter.unusedVariables false in
/-- `twoSided_duration_bounds_1D` needs the backward boundary condition `φ (-a) = (1/2) R²`:
dropping it, the theorem no longer applies. -/
example {a b r R κ K_hi : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hκ_pos : 0 < κ) (hKhi_pos : 0 < K_hi)
    (hφ_d : ∀ t ∈ Icc (-a) b, HasDerivWithinAt φ (φ' t) (Icc (-a) b) t)
    (hφ'_d : ∀ t ∈ Icc (-a) b, HasDerivWithinAt φ' (φ'' t) (Icc (-a) b) t)
    (hφ0 : φ 0 = (1 / 2) * r ^ 2) (hφ'0 : φ' 0 = 0)
    (hφb : φ b = (1 / 2) * R ^ 2)
    (hκ : ∀ t ∈ Icc (-a) b, κ ≤ φ'' t)
    (hKhi : ∀ t ∈ Icc (-a) b, φ'' t ≤ K_hi) : True := by
  fail_if_success
    have := twoSided_duration_bounds_1D ha hb hκ_pos hKhi_pos hφ_d hφ'_d hφ0 hφ'0 hφb hφb hκ hKhi
  trivial

set_option linter.unusedVariables false in
/-- `nonRadialAnisoCurvedMetric3D_lipschitz` needs `‖y‖ ≤ 1`: with only `‖x‖ ≤ 1` it does not
apply. -/
example {x y : E3} (hx : ‖x‖ ≤ 1) : True := by
  fail_if_success
    have := nonRadialAnisoCurvedMetric3D_lipschitz (ε := 1 / 10) (x := x) (y := y) hx hx
  trivial

set_option linter.unusedVariables false in
/-- `gronwall_fwd` needs the derivative of `z`: passing `y`'s in its place does not apply. -/
example {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → P} {S : Set P}
    {K : NNReal} (hF : LipschitzOnWith K F S) {y z : ℝ → P}
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (F (y t)) (Icc 0 1) t)
    (hyS : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ S) (hzS : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ S) : True := by
  fail_if_success
    have := gronwall_fwd hF hy hy hyS hzS
  trivial


/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_speed_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_speed_const

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_grazing_geodesic_bounds_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_grazing_geodesic_bounds_3D

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_parabola_enclosure_1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_parabola_enclosure_1D

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_duration_bounds_1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_duration_bounds_1D

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_exit_times_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_exit_times_ge

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_exit_times_uniform_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_exit_times_uniform_floor

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_exit_times_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_exit_times_bounds

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.abs_quadIndex_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_quadIndex_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.quadIndex_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadIndex_mem_Icc

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.nonRadialAnisoCurvedMetric3D_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonRadialAnisoCurvedMetric3D_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.nonRadialAnisoCurvedMetric3DDeriv_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonRadialAnisoCurvedMetric3DDeriv_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.exists_twoSided_grazing_geodesic_nonRadialAniso_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_twoSided_grazing_geodesic_nonRadialAniso_3D

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.exists_twoSided_grazing_geodesic_nonRadialAniso_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_twoSided_grazing_geodesic_nonRadialAniso_3D_example

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.gronwall_fwd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gronwall_fwd

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.gronwall_twoSided' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gronwall_twoSided

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.lipschitzOnWith_geodesicField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lipschitzOnWith_geodesicField

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_hasDeriv_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_hasDeriv_phase

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_flow_gronwall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_flow_gronwall

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_reverse

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.exit_gap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exit_gap_le

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_exit_times_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_exit_times_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_exit_times_lipschitz_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_exit_times_lipschitz_uniform

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_unique

/--
info: 'MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D.twoSided_intervalIntegrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSided_intervalIntegrable
