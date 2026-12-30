/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D

/-!
# Tests for `CurvedShellBoxChartPeelingBridge3D` (`NC-14b`, `BR-7`)

Smoke tests, structural negative controls (each drops a load-bearing hypothesis and the result no
longer applies), semantic controls (the dropped hypothesis makes the statement false), and axiom
guards.
-/

open Set Metric Filter Topology Real
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D
open MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Smoke tests -/

example : ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : E3 => (0 : Fin 6 → ℝ)) z = 0 :=
  outer_shell_half_one_box_kernel_example_3D

/-- The canonical parameters at `r = 3/4` over `r₀ = 1/2` are a chart straddling `S_{3/4}`. -/
example : IsShellBoxAt (1 / 2) ((3 / 4) ^ 2 - (1 / 2) ^ 2) (1 / 2) (3 / 4) :=
  isShellBoxAt_canonical (by norm_num) (by norm_num)

/-- The canonical bump never looks into the core: on it `‖Φ y‖² ≥ r₀² + (3/4)(r² - r₀²) > r₀²`. -/
example (b : OrthonormalBasis (Fin 3) ℝ E3) {y : Fin 3 → ℝ}
    (hy : y ∈ closedBall canonicalCentre (π / 4)) :
    (1 / 2 : ℝ) ^ 2 < ‖shellBoxPoint3D b (1 / 2) ((3 / 4) ^ 2 - (1 / 2) ^ 2) (1 / 2) y‖ ^ 2 := by
  have := (canonical_bump_image_norm_sq (r₀ := 1 / 2) (r := 3 / 4) (by norm_num) (by norm_num) b
    hy).1
  nlinarith

/-- The chart and its inverse at the canonical parameters. -/
example (b : OrthonormalBasis (Fin 3) ℝ E3) :
    BijOn (shellBoxPoint3D b (1 / 2) 1 (1 / 2)) openBox3D (shellBox3D b (1 / 2) 1 (1 / 2)) :=
  bijOn_shellBoxPoint3D b ⟨by norm_num, by norm_num, by norm_num, le_rfl⟩

/-- Route-independent bridge on the zero field. -/
example : ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : E3 => (0 : Fin 6 → ℝ)) z = 0 :=
  outer_shell_vanishing_of_box_vanishing (by norm_num) (by norm_num) continuousOn_const
    fun r hr _ x₀ hx₀ => by
      have hr0 : 0 < r := lt_trans (by norm_num) hr.1
      exact ⟨canonicalShellFrame3D hr0 hx₀, 1 / 2, r ^ 2 - (1 / 2) ^ 2, 1 / 2, shellBoxBump _,
        canonicalShellFrame3D_pole hr0 hx₀, isShellBoxAt_canonical (by norm_num) hr.1,
        by funext y; simp [shellBoxPullback3D]⟩

/-! ## Semantic controls -/

/-- Control S1: `Φ ∘ Ψ = id` fails off the upper half space (`shellBoxPoint3D_coord` needs
`0 ≤ ⟪b₂, z⟫`): at `z = -b₂` the chart returns a point with `⟪b₂, ·⟫ ≥ 0`. -/
example (b : OrthonormalBasis (Fin 3) ℝ E3) :
    ¬ ∀ z : E3, shellBoxPoint3D b 1 1 1 (shellBoxCoord3D b 1 1 1 z) = z := by
  intro H
  have h1 := congrArg (fun x => ⟪b 2, x⟫) (H (-b 2))
  simp only [inner_b2_shellBoxPoint3D, inner_neg_right, b.inner_eq_one] at h1
  linarith [Real.sqrt_nonneg (shellBoxRadicand 1 1 1 (shellBoxCoord3D b 1 1 1 (-b 2)))]

/-- Control S2: box kernel data are not automatic: for a nonzero constant field they fail. -/
example {x₀ : E3} (hx₀ : x₀ ∈ sphere (0 : E3) 1) :
    ¬ IsBoxKernelData (canonicalPullback3D (r₀ := 1 / 2) (by norm_num) (by norm_num) hx₀
      fun _ => (1 : Fin 6 → ℝ)) :=
  not_isBoxKernelData_const (by norm_num) (by norm_num) hx₀ one_ne_zero

/-! ## Structural negative controls -/

/-- Control 1: ball vanishing needs the box to straddle `S_r` (`IsShellBoxAt`), not only chart
parameters. -/
example (b : OrthonormalBasis (Fin 3) ℝ E3) {h : E3 → ℝ} {rc Lr L r : ℝ}
    (_hp : IsShellBoxParams rc Lr L) {V : Set (Fin 3 → ℝ)}
    (_hV : V ∈ 𝓝 (shellBoxCoord3D b rc Lr L (r • b 2)))
    (_hvan : ∀ y ∈ V, h (shellBoxPoint3D b rc Lr L y) = 0) : True := by
  fail_if_success
    have := ball_vanishing_of_box_vanishing b _hp _hV _hvan
  trivial

/-- Control 2: box kernel data give `F = 0` only for `F` supported in the open box. -/
example {F : (Fin 3 → ℝ) → Fin 6 → ℝ} (_hO : IsBoxKernelData F) (_hC4 : ContDiff ℝ 4 F) :
    True := by
  fail_if_success
    have : F = 0 := eq_zero_of_isBoxKernelData _hO _hC4 (by assumption)
  trivial

/-- Control 3: the cutoff pullback is `C⁴` only for a bump supported inside the open box. -/
example (b : OrthonormalBasis (Fin 3) ℝ E3) {rc Lr L : ℝ} (_hp : IsShellBoxParams rc Lr L)
    {c : Fin 3 → ℝ} (_χ : ContDiffBump c) {h : E3 → Fin 6 → ℝ}
    (_hh : ∀ y ∈ closedBall c _χ.rOut, ContDiffAt ℝ 4 h (shellBoxPoint3D b rc Lr L y)) :
    True := by
  fail_if_success
    have : ContDiff ℝ 4 (shellBoxPullback3D b rc Lr L _χ h) :=
      contDiff_shellBoxPullback3D b _hp _χ (by assumption) _hh
  trivial

/-- Control 4: the global theorem needs continuity of `h` on the shell. -/
example {h : E3 → Fin 6 → ℝ} {r₀ R : ℝ} (_h0 : 0 < r₀) (_hrR : r₀ < R)
    (_hdata : ∀ r ∈ Ioc r₀ R, (∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → h z = 0) →
      ∀ x₀ ∈ sphere (0 : E3) r,
      ∃ (b : OrthonormalBasis (Fin 3) ℝ E3) (rc Lr L : ℝ)
        (χ : ContDiffBump (shellBoxCoord3D b rc Lr L x₀)),
        b 2 = r⁻¹ • x₀ ∧ IsShellBoxAt rc Lr L r ∧ shellBoxPullback3D b rc Lr L χ h = 0) :
    True := by
  fail_if_success
    have := outer_shell_vanishing_of_box_vanishing (h := h) _h0 _hrR (by assumption) _hdata
  trivial

/-- Control 5: the bridge needs the frame's pole to be `x₀ / r`; any frame will not do. -/
example {h : E3 → Fin 6 → ℝ} {r₀ R r : ℝ} (_hr : 0 < r)
    (_hdata : (∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → h z = 0) → ∀ x₀ ∈ sphere (0 : E3) r,
      ∃ (b : OrthonormalBasis (Fin 3) ℝ E3) (rc Lr L : ℝ)
        (χ : ContDiffBump (shellBoxCoord3D b rc Lr L x₀)),
        IsShellBoxAt rc Lr L r ∧ shellBoxPullback3D b rc Lr L χ h = 0) : True := by
  fail_if_success
    have : IsLocalVanishingStep h r₀ R r := isLocalVanishingStep_of_box_vanishing _hr _hdata
  trivial

/-- Control 6: the Gaussian corollary needs `λ_N ≥ 1` (the rate step uses it). -/
example {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] (_T : ℝ → ((Fin 3 → ℝ) → Fin 6 → ℝ) → Ω → ℝ)
    {c₀ κ : ℝ} (_hc₀ : 0 < c₀) (_hκ : 0 ≤ κ) (_lam : ℕ → ℝ) : True := by
  fail_if_success
    have := isBoxKernelData_of_gaussian μ _T _hc₀ _hκ _lam (by assumption)
  trivial

/-- Control 7: the shell box lies above `rc` only on the open box (at `y₀ = 0` it touches `S_rc`). -/
example (_b : OrthonormalBasis (Fin 3) ℝ E3) {rc Lr L : ℝ} (_hp : IsShellBoxParams rc Lr L)
    {y : Fin 3 → ℝ} (_hy : y ∈ box3D) : True := by
  fail_if_success
    have := rc_lt_norm_shellBoxPoint3D _b _hp _hy
  trivial

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.norm_sq_shellBoxPoint3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_shellBoxPoint3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.shellBoxCoord3D_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellBoxCoord3D_point

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.shellBoxPoint3D_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellBoxPoint3D_coord

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.shellBoxPoint3D_eq_sphericalCapPoint3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellBoxPoint3D_eq_sphericalCapPoint3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.contDiffOn_shellBoxPoint3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffOn_shellBoxPoint3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.contDiff_shellBoxCoord3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_shellBoxCoord3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.bijOn_shellBoxPoint3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bijOn_shellBoxPoint3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.shellBoxChart3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellBoxChart3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.mem_shellBox3D_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_shellBox3D_pole

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.ball_vanishing_of_box_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_vanishing_of_box_vanishing

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.exists_frame_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_frame_pole

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.contDiff_shellBoxPullback3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_shellBoxPullback3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.eq_zero_of_isBoxKernelData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_isBoxKernelData

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.isBoxKernelData_of_gaussian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBoxKernelData_of_gaussian

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.isLocalVanishingStep_of_box_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isLocalVanishingStep_of_box_vanishing

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.outer_shell_vanishing_of_box_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_vanishing_of_box_vanishing

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.isLocalVanishingStep_of_box_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isLocalVanishingStep_of_box_kernel

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.outer_shell_vanishing_of_box_kernels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_vanishing_of_box_kernels

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.outer_shell_vanishing_of_canonical_box_kernels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_vanishing_of_canonical_box_kernels

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.isBoxKernelData_of_evalOracle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBoxKernelData_of_evalOracle

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.not_isBoxKernelData_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_isBoxKernelData_const

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.outer_shell_half_one_box_kernel_example_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_half_one_box_kernel_example_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.rc_lt_norm_shellBoxPoint3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rc_lt_norm_shellBoxPoint3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D.canonical_bump_image_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_bump_image_norm_sq
