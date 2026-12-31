/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D`

* Axiom guards for every theorem of the module, and for `chord_transfer_cases` (with the converse
  matching, from #1654).
* `local_injective_G`: the local theorem for the metric `(1 + x₀² / 50) |dx|²`, which is not flat,
  at the point `2 e₂` of the outer sphere `|x| = 2`, with no hypothesis but those on `f`.
-/

namespace MathlibExtTest.Analysis.Scattering.ThinCapLocalInjectivity3D

open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapTransferCover3D
open MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D.local_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_injective

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D.local_injective_of_pieces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_injective_of_pieces

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D.local_chord_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_chord_transfer

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D.norm_lt_of_mem_Ioo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lt_of_mem_Ioo

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapLocalInjectivity3D.LocalShellXRayVanishes.of_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LocalShellXRayVanishes.of_shell

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapTransferCover3D.chord_transfer_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_transfer_cases

/-! ## The local theorem for a metric that is not flat -/

set_option maxSynthPendingDepth 3


/-- The coordinate vectors. -/
noncomputable abbrev ee (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The first coordinate. -/
noncomputable abbrev px : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- The Euclidean form. -/
noncomputable abbrev B₀ : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

/-- The metric `(1 + x₀² / 50) |dx|²`. -/
noncomputable def G (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ := (1 + x 0 ^ 2 / 50) • B₀

theorem G_apply (x a b : E3) : G x a b = (1 + x 0 ^ 2 / 50) * inner ℝ a b := rfl

theorem hasFDerivAt_G (x : E3) :
    HasFDerivAt G (((x 0 / 25) • px).smulRight B₀) x := by
  have h1 : HasFDerivAt (fun x : E3 => 1 + x 0 ^ 2 / 50) ((x 0 / 25) • px) x := by
    have h := (((px.hasFDerivAt (x := x)).pow 2).mul_const (1 / 50 : ℝ)).const_add 1
    convert h using 1
    · ext y; simp [div_eq_mul_inv]
    · ext y; simp; ring
  exact h1.smul_const B₀

theorem metricDeriv_G (x a b u : E3) :
    metricDeriv G x a b u = x 0 / 25 * (u 0 * inner ℝ a b) := by
  rw [metricDeriv_apply, (hasFDerivAt_G x).fderiv]
  exact mul_assoc (x 0 / 25) (u 0) (inner ℝ a b)

theorem smoothMetric_G : SmoothMetric G where
  smooth := by
    have h : ContDiff ℝ 3 fun x : E3 => 1 + x 0 ^ 2 / 50 :=
      contDiff_const.add ((px.contDiff.pow 2).div_const _)
    exact h.smul contDiff_const
  symm x u w := by rw [G_apply, G_apply, real_inner_comm]
  coercive x := ⟨1, one_pos, fun u => by
    rw [G_apply, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg (x 0), mul_nonneg (sq_nonneg (x 0)) (sq_nonneg ‖u‖)]⟩

theorem abs_px_le (x : E3) : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0

theorem bounds_G (r₀ : ℝ) : CollarMetricBounds G (metricDeriv G) r₀ 2 1 2 (2 / 25) where
  symm x _ u w := smoothMetric_G.symm x u w
  cont := smoothMetric_G.smooth.continuous.continuousOn
  deriv x _ a b := (hasFDerivAt_metric_apply
    (hasFDerivAt_G x).differentiableAt a b).hasFDerivWithinAt
  lower x _ w := by
    rw [G_apply, real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg ‖w‖)]
  upper x hx w := by
    rw [G_apply, real_inner_self_eq_norm_sq]
    have h1 : x 0 ^ 2 ≤ 2 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_px_le x).trans hx.2) 2
    nlinarith [sq_nonneg ‖w‖]
  deriv_bd x hx u v w := by
    rw [metricDeriv_G, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
    have h1 := (abs_px_le x).trans hx.2
    have h2 := abs_px_le w
    have h3 := abs_real_inner_le_norm u v
    calc _ ≤ 2 / 25 * (‖w‖ * (‖u‖ * ‖v‖)) := by gcongr
      _ = _ := by ring

/-- `2 e₂` lies on the outer sphere `|x| = 2`. -/
theorem norm_two_ee : ‖(2 : ℝ) • ee 2‖ = 2 := by
  simp [norm_smul]

/-- **The local theorem for `G`.** A function continuous on the shell `1/2 ≤ |x| ≤ 2` whose
integrals vanish over the shell chords in `B̄(2 e₂, ε)` vanishes on the shell near `2 e₂`. -/
theorem local_injective_G {ε : ℝ} (hε : 0 < ε) {f : E3 → ℝ}
    (hf : ContinuousOn f (outerShell3D (1 / 2) 2))
    (h0 : LocalShellXRayVanishes G (1 / 2) 2 ((2 : ℝ) • ee 2) ε f) :
    ∃ δ > 0, ∀ z ∈ ball ((2 : ℝ) • ee 2) δ ∩ outerShell3D (1 / 2) 2, f z = 0 :=
  local_injective smoothMetric_G (by norm_num) (by norm_num) one_pos two_pos (by norm_num)
    (bounds_G _) (by norm_num) norm_two_ee hε hf h0

/-- The local data hold for `f = 0`, so the hypothesis of `local_injective_G` can be met. -/
example (ε : ℝ) : LocalShellXRayVanishes G (1 / 2) 2 ((2 : ℝ) • ee 2) ε (fun _ => 0) :=
  fun _ _ _ _ _ _ _ _ _ _ => by simp

end MathlibExtTest.Analysis.Scattering.ThinCapLocalInjectivity3D
