/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttW3D
public import MathlibExt.Analysis.Scattering.FlatCapLineForm3D
public import MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapAttW3D`

* Axiom guards for every theorem of the module.
* `AttWStatement` written out (its body copied from `ThinCapAttDefs3D`) and proved by `attW`.
* `curved_weight`: the hypotheses hold for the curved metric `G = (1 + x₀² / 50) |dx|²` of
  `ThinCapShellInjectivity3D`'s tests on the shell `1/2 ≤ ‖x‖ ≤ 2`, so `attW` gives a weight.
* `lineγ_geodesic`: the straight chord `3 e₀ + t e₁`, `t ∈ [-4, 4]`, of the Euclidean shell
  `1 ≤ ‖x‖ ≤ 5`, with both ends on `S_5`. So the chord clause of `attW` is not vacuous:
  `euclid_weight_ratio` gives `W(γ(-4)) = e^{-8} W(γ 4)` for the attenuation `1`.
* Negative control `id_fails_chord`: the identity weight does NOT satisfy the chord clause on that
  chord for the attenuation `1`, so the clause has content.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttW3D

namespace MathlibExtTest.Analysis.Scattering.ThinCapAttW3D

/-- The statement, written out. -/
example :
  ∀ (G : Form3D) (r₀ R c₀ C M : ℝ) (att : E3 → ℝ), SmoothMetric G → 0 < r₀ → r₀ < R → 0 < c₀ →
    0 < C → 0 ≤ M → CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M →
    3 / (2 * c₀) * M * R < 1 → ContDiff ℝ 3 att →
    ∃ W : MWeight 1, IsShellWeight W r₀ R ∧
      ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < b →
        ShellGeodesicOn G (metricDeriv G) γ γ' γ'' r₀ R a b →
        ‖γ a‖ = R → ‖γ b‖ = R → ∃ κ : ℝ, κ ≠ 0 ∧ ∀ t ∈ Icc a b, ∀ u : Vec 1,
          W (γ t) (γ' t) u = (κ * rexp (-∫ s in t..b, att (γ s))) • u :=
  attW

/-- **The hypotheses hold for a curved metric.** -/
theorem curved_weight : ∃ W : MWeight 1, IsShellWeight W (1 / 2) 2 :=
  (attW ThinCapShellInjectivity3D.G (1 / 2) 2 1 2 (2 / 25) (fun _ => 1)
    ThinCapShellInjectivity3D.smoothMetric_G (by norm_num) (by norm_num) one_pos two_pos
    (by norm_num) (ThinCapShellInjectivity3D.bounds_G _) (by norm_num) contDiff_const).imp
    fun _ h => h.1

theorem metricDeriv_euclid : metricDeriv euclidG = euclidDg := by
  funext x a b
  ext u
  simp [metricDeriv]

theorem smoothMetric_euclid : SmoothMetric euclidG where
  smooth := contDiff_const
  symm _ u w := real_inner_comm w u
  coercive _ := ⟨1, one_pos, fun u => by
    change 1 * ‖u‖ * ‖u‖ ≤ inner ℝ u u
    rw [real_inner_self_eq_norm_sq]; ring_nf; rfl⟩

/-- The basis vectors `e₀`, `e₁`. -/
def e₀ : E3 := EuclideanSpace.single 0 1
def e₁ : E3 := EuclideanSpace.single 1 1

/-- The straight chord `3 e₀ + t e₁`. -/
def lineγ (t : ℝ) : E3 := (3 : ℝ) • e₀ + t • e₁

theorem norm_lineγ_sq (t : ℝ) : ‖lineγ t‖ ^ 2 = 9 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [lineγ, e₀, e₁, Fin.sum_univ_three]
  norm_num

theorem norm_lineγ_end {t : ℝ} (ht : t ^ 2 = 16) : ‖lineγ t‖ = 5 := by
  have h := norm_lineγ_sq t
  rw [ht] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 (by rw [h]; norm_num)

/-- **A chord of the Euclidean shell `1 ≤ ‖x‖ ≤ 5`.** -/
theorem lineγ_geodesic :
    ShellGeodesicOn euclidG (metricDeriv euclidG) lineγ (fun _ => e₁) (fun _ => 0) 1 5 (-4) 4 where
  in_shell t ht := by
    have h := norm_lineγ_sq t
    have : t ^ 2 ≤ 16 := by nlinarith [ht.1, ht.2]
    refine ⟨?_, ?_⟩ <;> nlinarith [norm_nonneg (lineγ t)]
  hasDeriv_γ t _ := by
    have h := ((hasDerivAt_id t).smul_const e₁).const_add ((3 : ℝ) • e₀)
    simp only [id, one_smul] at h
    exact h.hasDerivWithinAt
  hasDeriv_γ' t _ := hasDerivWithinAt_const _ _ _
  ode x _ w := by rw [metricDeriv_euclid]; simp [koszulForm]
  unit t _ := by
    change inner ℝ e₁ e₁ = 1
    simp [e₁]

/-- **The chord clause is not vacuous**: on the Euclidean chord, with attenuation `1`, the weight of
`attW` drops by `e^{-8}` from the end to the start. -/
theorem euclid_weight_ratio : ∃ W : MWeight 1, IsShellWeight W 1 5 ∧
    ∀ u, W (lineγ (-4)) e₁ u = rexp (-8) • W (lineγ 4) e₁ u := by
  obtain ⟨W, hW, hch⟩ := attW euclidG 1 5 1 1 0 (fun _ => 1) smoothMetric_euclid one_pos
    (by norm_num) one_pos one_pos le_rfl
    (by rw [metricDeriv_euclid]; exact collarMetricBounds_euclid 1 5) (by norm_num)
    contDiff_const
  obtain ⟨κ, -, h⟩ := hch lineγ (fun _ => e₁) (fun _ => 0) (-4) 4 (by norm_num) lineγ_geodesic
    (norm_lineγ_end (by norm_num)) (norm_lineγ_end (by norm_num))
  refine ⟨W, hW, fun u => ?_⟩
  rw [h (-4) ⟨le_rfl, by norm_num⟩ u, h 4 ⟨by norm_num, le_rfl⟩ u]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_self, neg_zero,
    exp_zero, smul_smul]
  norm_num
  ring_nf

/-- **Negative control.** The identity weight fails the chord clause on the Euclidean chord with
attenuation `1`: the clause has content. -/
theorem id_fails_chord : ¬ ∃ κ : ℝ, κ ≠ 0 ∧ ∀ t ∈ Icc (-4 : ℝ) 4, ∀ u : Vec 1,
    ContinuousLinearMap.id ℝ (Vec 1) u = (κ * rexp (-∫ _ in t..4, (1 : ℝ))) • u := by
  rintro ⟨κ, -, h⟩
  set u : Vec 1 := EuclideanSpace.single 0 1
  have h1 := congrArg (fun w : Vec 1 => w 0) (h 4 ⟨by norm_num, le_rfl⟩ u)
  have h2 := congrArg (fun w : Vec 1 => w 0) (h (-4) ⟨le_rfl, by norm_num⟩ u)
  simp [u] at h1 h2
  norm_num at h2
  rw [← h1, one_mul] at h2
  have : rexp (-8) < 1 := exp_lt_one_iff.2 (by norm_num)
  linarith

end MathlibExtTest.Analysis.Scattering.ThinCapAttW3D

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.twoFlow_eq_of_rest' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoFlow_eq_of_rest

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.twoFlow_fst_of_fst' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoFlow_fst_of_fst

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.wChi_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wChi_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.wChi_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wChi_le_one

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.kz_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kz_zero

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.gamma_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gamma_zero

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.geoField_wAccel_rest' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms geoField_wAccel_rest

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.contDiff_convF' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_convF

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.contDiff_wChi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_wChi

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.contDiff_wAccel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_wAccel

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.hasCompactSupport_wAccel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasCompactSupport_wAccel

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.contDiff_geoField_wAccel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_geoField_wAccel

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.exists_lipschitz_geoField_wAccel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_lipschitz_geoField_wAccel

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.radMom_deriv_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radMom_deriv_pos

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.hasDerivAt_radMom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_radMom

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.twoFlow_snd_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoFlow_snd_ne

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.strictMono_radMom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strictMono_radMom

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.crossT_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossT_eq

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.crossT_local' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossT_local

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.isOpen_crossDom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isOpen_crossDom

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.contDiffOn_crossT' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_crossT

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.gamma_ode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gamma_ode

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.convF_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms convF_ge

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.one_div_le_normSq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms one_div_le_normSq

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.wChi_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wChi_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.wAccel_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wAccel_eq

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.twoFlow_chord' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoFlow_chord

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.exists_chord_cross' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_chord_cross

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.attCut_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms attCut_eq

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.contDiff_attCut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_attCut

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.hasCompactSupport_attCut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasCompactSupport_attCut

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.exists_lipschitz_augField' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_lipschitz_augField

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.contDiff_augField' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_augField

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.twoFlow_augField_snd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoFlow_augField_snd

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapAttW3D.attW' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms attW
