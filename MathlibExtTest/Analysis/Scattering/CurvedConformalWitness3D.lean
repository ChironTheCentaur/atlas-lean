/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedConformalWitness3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurvedConformalWitness3D` (`BR-13c-WITNESS`)

* Axiom guards for every theorem of the module. The `_of_v2` guards also check that every piece
  #1654 plugs in, other than `V2`, is proved with the standard axioms only.
* The `C⁴` form of curved conformal rigidity, written out, from `V2` alone.
* `f = 0` on the non-flat `G`: every hypothesis holds together, so the form is not vacuous.
* The bump `f ≠ 0` on `G` and on the anisotropic `H`: it meets every hypothesis but the data and
  changes the metric, so (given `V2`) the lens data differ.
* With `V2` proved (#1654): `rigidity_C4`, and the lens data of the bump differ, unconditionally.
* Negative controls: dropping the data hypothesis makes the statement false at the bump; the proof
  term needs the data, the vanishing of `f` outside the ball, and the convexity condition.
-/

namespace MathlibExtTest.Analysis.Scattering.CurvedConformalWitness3D

open Set Filter Topology
open scoped InnerProductSpace
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (SameShellLensData)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D (conformalChange)
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D (metricDeriv)
open MathlibExt.Analysis.Scattering.ThinCapDefs3D (SmoothMetric)
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D (V2Statement)
open MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D
  (bumpF contDiff_bumpF bumpF_ne_zero_on_shell bumpC)
open MathlibExt.Analysis.Scattering.FlatConformalOuterShellRigidity3D (bumpF_eq_zero_of_le)
open MathlibExt.Analysis.Scattering.CurvedConformalWitness3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.abs_apply_le_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_apply_le_of_bounds

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.differentiableAt_conformalChange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableAt_conformalChange

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.metricDeriv_conformalChange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricDeriv_conformalChange

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.collarMetricBounds_conformalChange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collarMetricBounds_conformalChange

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.rigidity_C4_of_statement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rigidity_C4_of_statement

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.conformalChange_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalChange_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.sameShellLensData_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sameShellLensData_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.abs_coord_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_coord_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.quadMetric_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadMetric_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.contDiff_quadMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_quadMetric

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.hasFDerivAt_quadMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_quadMetric

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.metricDeriv_quadMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricDeriv_quadMetric

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.quadMetric_eq_iff_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadMetric_eq_iff_deriv

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.not_flat_quadMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_flat_quadMetric

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.G_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms G_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.G_eq_quadMetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms G_eq_quadMetric

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.contDiff_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_G

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.lower_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lower_G

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.smoothMetric_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoothMetric_G

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.metricDeriv_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricDeriv_G

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.bounds_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bounds_G

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.convex_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convex_G

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.not_flat_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_flat_G

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.Q₁_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Q₁_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.H_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms H_apply

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.contDiff_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_H

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.lower_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lower_H

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.smoothMetric_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoothMetric_H

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.bounds_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bounds_H

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.not_multiple_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_multiple_H

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.not_flat_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_flat_H

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.conformalChange_bumpF_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalChange_bumpF_ne

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.zero_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_G

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.bump_not_sameShellLensData_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bump_not_sameShellLensData_G

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.bump_not_sameShellLensData_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bump_not_sameShellLensData_H

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.rigidity_C4_of_v2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rigidity_C4_of_v2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.bump_not_sameShellLensData_G_of_v2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bump_not_sameShellLensData_G_of_v2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.bump_not_sameShellLensData_H_of_v2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bump_not_sameShellLensData_H_of_v2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.rigidity_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rigidity_C4

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.bump_lens_ne_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bump_lens_ne_G

/--
info: 'MathlibExt.Analysis.Scattering.CurvedConformalWitness3D.bump_lens_ne_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bump_lens_ne_H

/-! ## The `C⁴` form, written out -/

/-- Curved conformal rigidity for a `C⁴` factor, resting on `V2` alone. -/
example : V2Statement → ∀ {f : E3 → ℝ} {g₁ : Form3D} {r₀ R R' c₀ C M : ℝ}, SmoothMetric g₁ →
    ContDiff ℝ 4 g₁ → (∀ x w, c₀ * ‖w‖ ^ 2 ≤ g₁ x w w) → 0 < r₀ → r₀ < R → R < R' → 0 < c₀ →
    0 < C → 0 ≤ M → CollarMetricBounds g₁ (metricDeriv g₁) r₀ R' c₀ C M →
    3 / (2 * c₀) * M * R' < 1 → ContDiff ℝ 4 f → (∀ z, R ≤ ‖z‖ → f z = 0) →
    SameShellLensData g₁ (conformalChange f g₁) (metricDeriv g₁)
      (metricDeriv (conformalChange f g₁)) r₀ R →
    ∀ z ∈ outerShell3D r₀ R, f z = 0 :=
  fun h2 _ _ _ _ _ _ _ _ hsm h4g hlow hr₀ hrR hRR' hc₀ hC hM hb1 hconv hf hf0 hdata =>
    rigidity_C4_of_v2 h2 hsm h4g hlow hr₀ hrR hRR' hc₀ hC hM hb1 hconv hf hf0 hdata

/-! ## The backgrounds are curved -/

example : ¬ ∃ ψ : E3 → E3, ContDiffAt ℝ 3 ψ (ee 2) ∧
    ∀ᶠ y in 𝓝 (ee 2), ∀ a b, G y a b = ⟪fderiv ℝ ψ y a, fderiv ℝ ψ y b⟫_ℝ := not_flat_G

example : ¬ ∃ ψ : E3 → E3, ContDiffAt ℝ 3 ψ (ee 2) ∧
    ∀ᶠ y in 𝓝 (ee 2), ∀ a b, H y a b = ⟪fderiv ℝ ψ y a, fderiv ℝ ψ y b⟫_ℝ := not_flat_H

/-- `H` is not a multiple of the Euclidean metric at `e₀`. -/
example : ¬ ∃ c : ℝ, ∀ a b, H (ee 0) a b = c * ⟪a, b⟫_ℝ := not_multiple_H (by simp)

/-! ## `f = 0` on `G`: the hypotheses hold together -/

example : SameShellLensData G (conformalChange (fun _ : E3 => (0 : ℝ)) G) (metricDeriv G)
    (metricDeriv (conformalChange (fun _ : E3 => (0 : ℝ)) G)) (1 / 2) 1 :=
  sameShellLensData_zero G _ _

/-- Every hypothesis of the `C⁴` form at `G`, `f = 0`, `r₀ = 1/2`, `R = 1`, `R' = 2`. -/
example (h2 : V2Statement) : ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : E3 => (0 : ℝ)) z = 0 :=
  rigidity_C4_of_v2 h2 smoothMetric_G contDiff_G lower_G (by norm_num) (by norm_num)
    (by norm_num : (1 : ℝ) < 2) one_pos two_pos (by norm_num) (bounds_G _) convex_G contDiff_const
    (fun _ _ => rfl) (sameShellLensData_zero G _ _)

/-! ## The bump `f ≠ 0` on `G` and on `H` -/

/-- The bump is not zero on the shell `1/2 ≤ ‖z‖ ≤ 1`. -/
example : ∃ x ∈ outerShell3D (1 / 2 : ℝ) 1, bumpF x ≠ 0 := bumpF_ne_zero_on_shell

/-- It meets every hypothesis on `f` other than the data. -/
example : ContDiff ℝ 4 bumpF ∧ ∀ z : E3, 1 ≤ ‖z‖ → bumpF z = 0 :=
  ⟨contDiff_bumpF, fun _ hz => bumpF_eq_zero_of_le hz⟩

/-- It changes both metrics. -/
example : conformalChange bumpF G ≠ G ∧ conformalChange bumpF H ≠ H :=
  ⟨conformalChange_bumpF_ne ((by simp : (0 : ℝ) < 1 * ‖ee 0‖ ^ 2).trans_le (lower_G _ _)),
    conformalChange_bumpF_ne ((by simp : (0 : ℝ) < 1 * ‖ee 0‖ ^ 2).trans_le (lower_H _ _))⟩

/-- Given `V2`, the lens data of `e^{2f} G` on the unit sphere are not those of `G`. -/
example (h2 : V2Statement) : ¬ SameShellLensData G (conformalChange bumpF G) (metricDeriv G)
    (metricDeriv (conformalChange bumpF G)) (1 / 2) 1 :=
  bump_not_sameShellLensData_G_of_v2 h2

/-- The same for the anisotropic `H`. -/
example (h2 : V2Statement) : ¬ SameShellLensData H (conformalChange bumpF H) (metricDeriv H)
    (metricDeriv (conformalChange bumpF H)) (1 / 2) 1 :=
  bump_not_sameShellLensData_H_of_v2 h2

/-! ## Unconditional -/

/-- Curved conformal rigidity for a `C⁴` factor, with no open piece. -/
example : ∀ {f : E3 → ℝ} {g₁ : Form3D} {r₀ R R' c₀ C M : ℝ}, SmoothMetric g₁ →
    ContDiff ℝ 4 g₁ → (∀ x w, c₀ * ‖w‖ ^ 2 ≤ g₁ x w w) → 0 < r₀ → r₀ < R → R < R' → 0 < c₀ →
    0 < C → 0 ≤ M → CollarMetricBounds g₁ (metricDeriv g₁) r₀ R' c₀ C M →
    3 / (2 * c₀) * M * R' < 1 → ContDiff ℝ 4 f → (∀ z, R ≤ ‖z‖ → f z = 0) →
    SameShellLensData g₁ (conformalChange f g₁) (metricDeriv g₁)
      (metricDeriv (conformalChange f g₁)) r₀ R →
    ∀ z ∈ outerShell3D r₀ R, f z = 0 :=
  fun hsm h4g hlow hr₀ hrR hRR' hc₀ hC hM hb1 hconv hf hf0 hdata =>
    rigidity_C4 hsm h4g hlow hr₀ hrR hRR' hc₀ hC hM hb1 hconv hf hf0 hdata

/-- The lens data of `e^{2f} G` and `e^{2f} H` differ from those of `G` and `H`. -/
example : ¬ SameShellLensData G (conformalChange bumpF G) (metricDeriv G)
      (metricDeriv (conformalChange bumpF G)) (1 / 2) 1 ∧
    ¬ SameShellLensData H (conformalChange bumpF H) (metricDeriv H)
      (metricDeriv (conformalChange bumpF H)) (1 / 2) 1 :=
  ⟨bump_lens_ne_G, bump_lens_ne_H⟩

/-! ## Negative controls -/

/-- Without the data hypothesis the statement is false: at `G`, every other hypothesis holds for
the bump, and the bump is not zero on the shell. -/
example : ¬ ∀ f : E3 → ℝ, ContDiff ℝ 4 f → (∀ z, 1 ≤ ‖z‖ → f z = 0) →
    ∀ z ∈ outerShell3D (1 / 2) 1, f z = 0 := fun h => by
  obtain ⟨x, hx, hne⟩ := bumpF_ne_zero_on_shell
  exact hne (h bumpF contDiff_bumpF (fun z hz => bumpF_eq_zero_of_le hz) x hx)

/-- The proof term needs the data, the vanishing of `f` outside the ball and the convexity. -/
example (h2 : V2Statement) {f : E3 → ℝ} {g₁ : Form3D} {r₀ R R' c₀ C M : ℝ}
    (hsm : SmoothMetric g₁) (h4g : ContDiff ℝ 4 g₁) (hlow : ∀ x w, c₀ * ‖w‖ ^ 2 ≤ g₁ x w w)
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hRR' : R < R') (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hb1 : CollarMetricBounds g₁ (metricDeriv g₁) r₀ R' c₀ C M)
    (hconv : 3 / (2 * c₀) * M * R' < 1) (hf : ContDiff ℝ 4 f) (hf0 : ∀ z, R ≤ ‖z‖ → f z = 0)
    (hdata : SameShellLensData g₁ (conformalChange f g₁) (metricDeriv g₁)
      (metricDeriv (conformalChange f g₁)) r₀ R) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  fail_if_success
    clear hdata
    exact rigidity_C4_of_v2 h2 hsm h4g hlow hr₀ hrR hRR' hc₀ hC hM hb1 hconv hf hf0
      (by assumption)
  fail_if_success
    clear hf0
    exact rigidity_C4_of_v2 h2 hsm h4g hlow hr₀ hrR hRR' hc₀ hC hM hb1 hconv hf (by assumption)
      hdata
  fail_if_success
    clear hconv
    exact rigidity_C4_of_v2 h2 hsm h4g hlow hr₀ hrR hRR' hc₀ hC hM hb1 (by assumption) hf hf0
      hdata
  exact rigidity_C4_of_v2 h2 hsm h4g hlow hr₀ hrR hRR' hc₀ hC hM hb1 hconv hf hf0 hdata

end MathlibExtTest.Analysis.Scattering.CurvedConformalWitness3D
