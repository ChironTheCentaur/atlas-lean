/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapConnW3D
public import MathlibExtTest.Analysis.Scattering.ThinCapAttW3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapConnW3D`

* Axiom guards for every theorem of the module.
* `ConnWStatement` written out (its body copied from the module) and proved by `connW`.
* `curved_weight`: the hypotheses hold for the curved metric `G = (1 + x₀² / 50) |dx|²` of
  `ThinCapShellInjectivity3D`'s tests on the shell `1/2 ≤ ‖x‖ ≤ 2`, with the connection `lineA`.
* `connW_line_ratio`: on the straight Euclidean chord `3 e₀ + t e₁`, `t ∈ [-4, 4]` (from the
  `attW` tests), with `A(x, v) = ⟪e₁, v⟫ · 1`, the chord clause forces `W(γ 4) = e⁸ W(γ(-4))`, so
  it is not vacuous.
* Negative control `id_fails_chord`: the identity weight does NOT satisfy the chord clause on that
  chord for that `A`, so the clause has content.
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
open MathlibExt.Analysis.Scattering.ThinCapConnW3D
open MathlibExtTest.Analysis.Scattering.ThinCapAttW3D

namespace MathlibExtTest.Analysis.Scattering.ThinCapConnW3D

/-- The statement, written out. -/
example :
  ∀ (N : ℕ) (G : Form3D) (r₀ R c₀ C M : ℝ) (A : E3 → E3 →L[ℝ] (Vec N →L[ℝ] Vec N)),
    SmoothMetric G → 0 < r₀ → r₀ < R → 0 < c₀ → 0 < C → 0 ≤ M →
    CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M → 3 / (2 * c₀) * M * R < 1 →
    ContDiff ℝ 3 A →
    ∃ W : MWeight N, IsShellWeight W r₀ R ∧
      ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < b →
        ShellGeodesicOn G (metricDeriv G) γ γ' γ'' r₀ R a b →
        ‖γ a‖ = R → ‖γ b‖ = R → ∀ t ∈ Icc a b,
          IsUnit (W (γ t) (γ' t)) ∧
          HasDerivWithinAt (fun s => W (γ s) (γ' s))
            (W (γ t) (γ' t) ∘L A (γ t) (γ' t)) (Icc a b) t :=
  connW

/-- The connection `A(x, v) = ⟪e₁, v⟫ · 1`. -/
def lineA : E3 →L[ℝ] Mat 1 := (innerSL ℝ e₁).smulRight (1 : Mat 1)

lemma lineA_e₁ : lineA e₁ = 1 := by
  simp [lineA, e₁]

lemma comp_one' (f : Mat 1) : f ∘L (1 : Mat 1) = f := ContinuousLinearMap.comp_id f

/-- **The hypotheses hold for a curved metric.** -/
theorem curved_weight : ∃ W : MWeight 1, IsShellWeight W (1 / 2) 2 :=
  (connW 1 ThinCapShellInjectivity3D.G (1 / 2) 2 1 2 (2 / 25) (fun _ => lineA)
    ThinCapShellInjectivity3D.smoothMetric_G (by norm_num) (by norm_num) one_pos two_pos
    (by norm_num) (ThinCapShellInjectivity3D.bounds_G _) (by norm_num) contDiff_const).imp
    fun _ h => h.1

/-- **The chord clause is not vacuous**: on the Euclidean chord with `A = ⟪e₁, v⟫ · 1`, the
weight of `connW` grows by `e⁸` from the start to the end. -/
theorem connW_line_ratio : ∃ W : MWeight 1, IsShellWeight W 1 5 ∧
    W (lineγ 4) e₁ = rexp 8 • W (lineγ (-4)) e₁ := by
  obtain ⟨W, hW, hch⟩ := connW 1 euclidG 1 5 1 1 0 (fun _ => lineA) smoothMetric_euclid one_pos
    (by norm_num) one_pos one_pos le_rfl
    (by rw [metricDeriv_euclid]; exact collarMetricBounds_euclid 1 5) (by norm_num)
    contDiff_const
  have hd := fun t ht => (hch lineγ (fun _ => e₁) (fun _ => 0) (-4) 4 (by norm_num)
    lineγ_geodesic (norm_lineγ_end (by norm_num)) (norm_lineγ_end (by norm_num)) t ht).2
  refine ⟨W, hW, ?_⟩
  set g : ℝ → Mat 1 := fun s => rexp (-s) • W (lineγ s) e₁ with hg
  have hg' : ∀ s ∈ Icc (-4 : ℝ) 4, HasDerivWithinAt g 0 (Icc (-4) 4) s := by
    intro s hs
    have h1 := ((hasDerivAt_neg s).exp).hasDerivWithinAt (s := Icc (-4 : ℝ) 4)
    have h2 := h1.smul (hd s hs)
    convert h2 using 1
    simp only [lineA_e₁, comp_one', mul_neg, mul_one, neg_smul]
    rw [add_neg_cancel]
  have hc : ContinuousOn g (Icc (-4) 4) := fun s hs => (hg' s hs).continuousWithinAt
  have hk := constant_of_has_deriv_right_zero hc (fun s hs =>
    (hg' s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))) 4 ⟨by norm_num, le_rfl⟩
  simp only [hg, neg_neg] at hk
  have e := congrArg (fun m : Mat 1 => rexp 4 • m) hk
  simp only [smul_smul, ← exp_add] at e
  norm_num at e
  exact e

/-- **Negative control.** The identity weight fails the chord clause on the Euclidean chord with
`A = ⟪e₁, v⟫ · 1`: the clause has content. -/
theorem id_fails_chord : ¬ HasDerivWithinAt (fun _ : ℝ => ContinuousLinearMap.id ℝ (Vec 1))
    (ContinuousLinearMap.id ℝ (Vec 1) ∘L lineA e₁) (Icc (-4) 4) 0 := by
  intro h
  have h0 := (uniqueDiffOn_Icc (by norm_num : (-4 : ℝ) < 4) 0 ⟨by norm_num, by norm_num⟩).eq_deriv
    _ h (hasDerivWithinAt_const _ _ _)
  rw [lineA_e₁, comp_one'] at h0
  have h1 := congrArg (fun m : Mat 1 => (m (EuclideanSpace.single 0 1)) 0) h0
  simp at h1

end MathlibExtTest.Analysis.Scattering.ThinCapConnW3D

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.norm_le_of_linear_fwd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_of_linear_fwd

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.norm_le_of_linear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_of_linear

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.exists_left_inv_fwd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_left_inv_fwd

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.exists_left_inv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_left_inv

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.ring_inverse_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ring_inverse_eq

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.isUnit_of_mul_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isUnit_of_mul_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.exists_lipschitz_connField' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_lipschitz_connField

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.contDiff_connField' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_connField

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.hasDerivAt_connU' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_connU

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.norm_coeff_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_coeff_le

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.isUnit_connU' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isUnit_connU

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.norm_connU_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_connU_le

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnW3D.connW' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms connW
