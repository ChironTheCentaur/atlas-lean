/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
public import MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D
public import MathlibExt.Analysis.Scattering.NonRadialMultiModeNormalOperator3D

/-!
# Curved shell box charts and the layer-peeling step (`NC-14b`, board job `BR-7`)

The box injectivity theorems of `SmoothBoxFourierDensityCoercivity3D` live on the coordinate box
`(0, 2π)³`. The layer-peeling globalization of `OuterShellLocalToGlobalLayerPeeling3D` asks for a
local vanishing step near each point `x₀` of a sphere `S_r`. This file joins the two by an explicit
chart.

## The chart

Fix an orthonormal frame `b 0, b 1, b 2` of `ℝ³` and parameters `rc, Lr, L`. For
`y = (y₀, y₁, y₂)` put `u_i = (L / (2π)) (y_i - π)` and
`q(y) = rc² + (Lr / π) y₀ - u₁² - u₂²`, and

  `Φ(y) = u₁ b₀ + u₂ b₁ + √q(y) b₂`  (`shellBoxPoint3D`).

So `‖Φ(y)‖² = rc² + (Lr / π) y₀` exactly: the radial box coordinate `y₀` is an affine function of
`‖x‖²`, and `(y₁, y₂)` are centred tangential coordinates on the spherical cap around the pole
`b₂`. The inverse is polynomial:

  `Ψ(z) = ((π / Lr)(‖z‖² - rc²), (2π / L)⟪b₀, z⟫ + π, (2π / L)⟪b₁, z⟫ + π)`  (`shellBoxCoord3D`).

## Main results

* `shellBoxChart3D`: for `0 < rc`, `0 < Lr`, `0 < L ≤ rc`, an open partial homeomorphism from the
  open box `(0, 2π)³` onto the curved shell box `shellBox3D` (radii in `(rc, √(rc² + 2 Lr))`,
  tangential coordinates in `(-L/2, L/2)`, upper half `⟪b₂, z⟫ > 0`), with
  `contDiffOn_shellBoxPoint3D` (`C^∞`, so `C⁴`, on the closed box) and `contDiff_shellBoxCoord3D`
  (`C^∞` on `ℝ³`): a `C⁴` diffeomorphism `(0, 2π)³ ≃ B_3D`.
* `shellBoxPoint3D_eq_sphericalCapPoint3D`: at each radial level it is `NC-11`'s
  `sphericalCapPoint3D` with radius `√(rc² + (Lr / π) y₀)` and recentred coordinates.
* `mem_shellBox3D_pole`, `exists_ball_subset_shellBox3D`: if `rc < r < √(rc² + 2 Lr)` the box is a
  neighbourhood of the pole `x₀ = r b₂ ∈ S_r`; it straddles `S_r`.
* `ball_vanishing_of_box_vanishing`: vanishing of `h ∘ Φ` near the centre `Ψ(x₀)` of the box gives
  vanishing of `h` on a ball around `x₀`.
* `shellBoxPullback3D`, `contDiff_shellBoxPullback3D`, `tsupport_shellBoxPullback3D_subset`: a
  bump cutoff `χ` at the box centre times `h ∘ Φ` is a `C⁴` box tensor supported in `(0, 2π)³` as
  soon as `h` is `C⁴` on `Φ` of the bump's closed ball (componentwise: the pullback of a tensor
  differs from this by the invertible matrix `DΦ`, which does not change where it vanishes; it
  does change gauge conditions, see below). `rc_lt_norm_shellBoxPoint3D`: the whole shell box
  lies at radii `> rc`.
* `IsBoxKernelData`: the hypotheses of `#1526`'s `injectivity_of_multimode_coercivity`, for one
  box tensor, bundled; `eq_zero_of_isBoxKernelData`; `isBoxKernelData_of_gaussian` (Gaussian
  weights `c₀ / (√(λ² + ξ_r²)(1 + κ ξ_t / λ)^{5/2})` and a bound `M₀ / √λ`, of the form `BR-1`
  targets; `BR-1` is not proved).
* **`isLocalVanishingStep_of_box_vanishing`**, **`outer_shell_vanishing_of_box_vanishing`**: the
  route-independent bridge: if the cutoff pullback of `h` vanishes at each `x₀ ∈ S_r` (by any box
  injectivity theorem), the step holds; at every `r ∈ (r₀, R]` with `h` continuous, `h = 0` on
  the whole shell.
* `isLocalVanishingStep_of_box_kernel`: if, whenever `h = 0` on the shell outside `S_r`, each
  `x₀ ∈ S_r` has a shell box chart and a cutoff pullback of `h` with box kernel data,
  then `IsLocalVanishingStep h r₀ R r` (`#1525`).
* `outer_shell_vanishing_of_box_kernels`: the same at every `r ∈ (r₀, R]`, with `h` continuous
  on the shell, gives `h = 0` on the whole closed shell `outerShell3D r₀ R`.
* `canonicalShellFrame3D`, `outer_shell_vanishing_of_canonical_box_kernels`: one fixed choice of
  the chart at each `x₀ ∈ S_r` (`rc = r₀`, `Lr = r² - r₀²`, `L = r₀`, frame from
  `exists_frame_pole`, bump of radii `π/8, π/4` at `(π, π, π)`), so the box kernel data are asked
  for one tensor per point. The chart lies at radii `> r₀`, so NOTHING is assumed of `h` in the
  core `‖z‖ ≤ r₀`, as in `#1525`; the bump sees `‖z‖² ≤ r₀² + (5/4)(r² - r₀²)`, which for `r`
  near `R` reaches outside the ball (`canonical_bump_image_norm_sq`).
* Non-vacuity: `isBoxKernelData_of_evalOracle` (#1526's evaluation operator), the zero field on
  `outerShell3D (1/2) 1` (`outer_shell_half_one_box_kernel_example_3D`), and
  `not_isBoxKernelData_const`: for a nonzero constant field the data FAIL, so the hypothesis
  carries the content.

## What it does not claim

The box kernel data are a hypothesis: this file proves no coercivity or kernel statement for any
geodesic X-ray transform (those are `BR-1`, `BR-4` and `BR-6`). It supplies the coordinate change
and the bookkeeping between the box statement and the peeling step.

The `#1526` data ask for one fixed box tensor in the kernel of a whole family `T N`. The
travel-time data of the `NC` stack gives `I_λ(e^{λΦ} h) = 0` instead, a different tensor for each
`λ`, so the box-kernel corollaries are an interface, not a route from the data to vanishing; the
route-independent theorems need only that the cutoff pullback vanishes.

Gauge (as in `#1526`): for full symmetric 2-tensors (`ι = Fin 6`) and a ray transform `T`, the
box kernel data are unsatisfiable for potential tensors, which lie in the kernel; `ι` and `T` must
be scalar or gauge-reduced. The pullback here is componentwise, and a gauge condition (for example
solenoidal) on `h` is NOT preserved by it, so a gauge-reduced `T` must be stated for the
componentwise box representation `χ · (h ∘ Φ)`, not for `h` in `ℝ³`.
-/

set_option autoImplicit false

open Set Metric Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D

open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.SmoothBoxFourierDensityCoercivity3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The chart and its inverse -/

/-- The centred tangential coordinate `u = (L / (2π)) (t - π)`. -/
def capCoord (L t : ℝ) : ℝ := L / (2 * π) * (t - π)

/-- The radicand `q(y) = rc² + (Lr / π) y₀ - u₁² - u₂²`: the squared `b₂`-coordinate. -/
def shellBoxRadicand (rc Lr L : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  rc ^ 2 + Lr / π * y 0 - capCoord L (y 1) ^ 2 - capCoord L (y 2) ^ 2

/-- The radius `√(rc² + (Lr / π) t)` of the radial level `y₀ = t`. -/
def shellBoxRadius3D (rc Lr t : ℝ) : ℝ := √(rc ^ 2 + Lr / π * t)

/-- **The shell box chart** `Φ(y) = u₁ b₀ + u₂ b₁ + √q(y) b₂`. -/
def shellBoxPoint3D (b : OrthonormalBasis (Fin 3) ℝ E3) (rc Lr L : ℝ) (y : Fin 3 → ℝ) : E3 :=
  capCoord L (y 1) • b 0 + capCoord L (y 2) • b 1 + √(shellBoxRadicand rc Lr L y) • b 2

/-- **The inverse chart**
`Ψ(z) = ((π / Lr)(‖z‖² - rc²), (2π / L)⟪b₀, z⟫ + π, (2π / L)⟪b₁, z⟫ + π)`. -/
def shellBoxCoord3D (b : OrthonormalBasis (Fin 3) ℝ E3) (rc Lr L : ℝ) (z : E3) : Fin 3 → ℝ :=
  ![π / Lr * (‖z‖ ^ 2 - rc ^ 2), 2 * π / L * ⟪b 0, z⟫ + π, 2 * π / L * ⟪b 1, z⟫ + π]

/-- **The curved shell box** `B_3D = Ψ⁻¹((0, 2π)³) ∩ {⟪b₂, z⟫ > 0}`. -/
def shellBox3D (b : OrthonormalBasis (Fin 3) ℝ E3) (rc Lr L : ℝ) : Set E3 :=
  {z | shellBoxCoord3D b rc Lr L z ∈ openBox3D ∧ 0 < ⟪b 2, z⟫}

variable (b : OrthonormalBasis (Fin 3) ℝ E3) {rc Lr L : ℝ}

lemma b_inner_01 : ⟪b 0, b 1⟫ = 0 := b.inner_eq_zero (by decide)
lemma b_inner_02 : ⟪b 0, b 2⟫ = 0 := b.inner_eq_zero (by decide)
lemma b_inner_10 : ⟪b 1, b 0⟫ = 0 := b.inner_eq_zero (by decide)
lemma b_inner_12 : ⟪b 1, b 2⟫ = 0 := b.inner_eq_zero (by decide)
lemma b_inner_20 : ⟪b 2, b 0⟫ = 0 := b.inner_eq_zero (by decide)
lemma b_inner_21 : ⟪b 2, b 1⟫ = 0 := b.inner_eq_zero (by decide)

lemma inner_b0_shellBoxPoint3D (y : Fin 3 → ℝ) :
    ⟪b 0, shellBoxPoint3D b rc Lr L y⟫ = capCoord L (y 1) := by
  simp [shellBoxPoint3D, inner_add_right, inner_smul_right]

lemma inner_b1_shellBoxPoint3D (y : Fin 3 → ℝ) :
    ⟪b 1, shellBoxPoint3D b rc Lr L y⟫ = capCoord L (y 2) := by
  simp [shellBoxPoint3D, inner_add_right, inner_smul_right]

lemma inner_b2_shellBoxPoint3D (y : Fin 3 → ℝ) :
    ⟪b 2, shellBoxPoint3D b rc Lr L y⟫ = √(shellBoxRadicand rc Lr L y) := by
  simp [shellBoxPoint3D, inner_add_right, inner_smul_right]

/-- `‖Φ(y)‖² = rc² + (Lr / π) y₀`: the radial coordinate is affine in `‖x‖²`. -/
theorem norm_sq_shellBoxPoint3D {y : Fin 3 → ℝ} (hq : 0 ≤ shellBoxRadicand rc Lr L y) :
    ‖shellBoxPoint3D b rc Lr L y‖ ^ 2 = rc ^ 2 + Lr / π * y 0 := by
  rw [← b.sum_sq_inner_right, Fin.sum_univ_three, inner_b0_shellBoxPoint3D,
    inner_b1_shellBoxPoint3D, inner_b2_shellBoxPoint3D, Real.sq_sqrt hq]
  unfold shellBoxRadicand; ring

/-- `Ψ ∘ Φ = id` wherever the radicand is nonnegative. -/
theorem shellBoxCoord3D_point {y : Fin 3 → ℝ} (hLr : Lr ≠ 0) (hL : L ≠ 0)
    (hq : 0 ≤ shellBoxRadicand rc Lr L y) :
    shellBoxCoord3D b rc Lr L (shellBoxPoint3D b rc Lr L y) = y := by
  have hπ : (π : ℝ) ≠ 0 := pi_pos.ne'
  funext i
  fin_cases i
  · simp only [shellBoxCoord3D, norm_sq_shellBoxPoint3D b hq]
    simp; field_simp
  · simp only [shellBoxCoord3D, inner_b0_shellBoxPoint3D, capCoord]
    simp; field_simp; ring
  · simp only [shellBoxCoord3D, inner_b1_shellBoxPoint3D, capCoord]
    simp; field_simp; ring

lemma capCoord_coord0 (hL : L ≠ 0) (z : E3) :
    capCoord L (shellBoxCoord3D b rc Lr L z 1) = ⟪b 0, z⟫ := by
  have hπ : (π : ℝ) ≠ 0 := pi_pos.ne'
  simp [shellBoxCoord3D, capCoord]; field_simp

lemma capCoord_coord1 (hL : L ≠ 0) (z : E3) :
    capCoord L (shellBoxCoord3D b rc Lr L z 2) = ⟪b 1, z⟫ := by
  have hπ : (π : ℝ) ≠ 0 := pi_pos.ne'
  simp [shellBoxCoord3D, capCoord]; field_simp

lemma shellBoxRadicand_coord (hLr : Lr ≠ 0) (hL : L ≠ 0) (z : E3) :
    shellBoxRadicand rc Lr L (shellBoxCoord3D b rc Lr L z) = ⟪b 2, z⟫ ^ 2 := by
  have hπ : (π : ℝ) ≠ 0 := pi_pos.ne'
  have hs := b.sum_sq_inner_right z
  rw [Fin.sum_univ_three] at hs
  unfold shellBoxRadicand
  rw [capCoord_coord0 b hL, capCoord_coord1 b hL]
  have h0 : shellBoxCoord3D b rc Lr L z 0 = π / Lr * (‖z‖ ^ 2 - rc ^ 2) := by
    simp [shellBoxCoord3D]
  rw [h0]
  field_simp
  linarith

/-- `Φ ∘ Ψ = id` on the upper half space `⟪b₂, z⟫ ≥ 0`. -/
theorem shellBoxPoint3D_coord {z : E3} (hLr : Lr ≠ 0) (hL : L ≠ 0) (hz : 0 ≤ ⟪b 2, z⟫) :
    shellBoxPoint3D b rc Lr L (shellBoxCoord3D b rc Lr L z) = z := by
  rw [shellBoxPoint3D, capCoord_coord0 b hL, capCoord_coord1 b hL,
    shellBoxRadicand_coord b hLr hL, Real.sqrt_sq hz]
  conv_rhs => rw [← b.sum_repr' z]
  rw [Fin.sum_univ_three]

/-- `NC-11`'s spherical cap at the radius `√(rc² + (Lr / π) y₀)`, recentred: the chart is the cap
chart of `#1524` stacked over the radial levels. -/
theorem shellBoxPoint3D_eq_sphericalCapPoint3D {y : Fin 3 → ℝ}
    (h0 : 0 ≤ rc ^ 2 + Lr / π * y 0) :
    shellBoxPoint3D b rc Lr L y =
      NonRadialMultiModeNormalOperator3D.sphericalCapPoint3D (b 0) (b 1) (b 2)
        (shellBoxRadius3D rc Lr (y 0)) L (y 1 - π) (y 2 - π) := by
  simp only [shellBoxPoint3D, NonRadialMultiModeNormalOperator3D.sphericalCapPoint3D,
    shellBoxRadius3D, Real.sq_sqrt h0, shellBoxRadicand, capCoord]
  abel

/-! ## The radicand on the box, smoothness, the box is open -/

lemma capCoord_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 2 * π) :
    capCoord L t ^ 2 ≤ L ^ 2 / 4 := by
  have hπ := pi_pos
  have h1 : (t - π) ^ 2 ≤ π ^ 2 := by nlinarith
  have h2 : capCoord L t ^ 2 = (L / (2 * π)) ^ 2 * (t - π) ^ 2 := by unfold capCoord; ring
  rw [h2]
  calc _ ≤ (L / (2 * π)) ^ 2 * π ^ 2 := by gcongr
    _ = L ^ 2 / 4 := by field_simp; ring

/-- On the closed box the radicand is at least `rc² / 2 > 0` when `0 ≤ L ≤ rc` and `0 ≤ Lr`. -/
theorem shellBoxRadicand_pos {y : Fin 3 → ℝ} (hrc : 0 < rc) (hLr : 0 ≤ Lr) (hL0 : 0 ≤ L)
    (hL : L ≤ rc) (hy : y ∈ box3D) : 0 < shellBoxRadicand rc Lr L y := by
  have hπ := pi_pos
  have hy0 : 0 ≤ y 0 := hy.1 0
  have h1 := capCoord_sq_le (L := L) (hy.1 1) (hy.2 1)
  have h2 := capCoord_sq_le (L := L) (hy.1 2) (hy.2 2)
  have h3 : 0 ≤ Lr / π * y 0 := by positivity
  have h4 : L ^ 2 ≤ rc ^ 2 := pow_le_pow_left₀ hL0 hL 2
  unfold shellBoxRadicand
  nlinarith

lemma openBox3D_subset_box3D : openBox3D ⊆ box3D := fun _ hy =>
  ⟨fun j => (hy j (mem_univ j)).1.le, fun j => (hy j (mem_univ j)).2.le⟩

lemma isOpen_openBox3D : IsOpen openBox3D :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

lemma contDiff_shellBoxRadicand {n : WithTop ℕ∞} : ContDiff ℝ n (shellBoxRadicand rc Lr L) := by
  unfold shellBoxRadicand capCoord; fun_prop

theorem contDiffAt_shellBoxPoint3D {n : WithTop ℕ∞} {y : Fin 3 → ℝ}
    (hq : 0 < shellBoxRadicand rc Lr L y) : ContDiffAt ℝ n (shellBoxPoint3D b rc Lr L) y := by
  have hs : ContDiffAt ℝ n (fun y => √(shellBoxRadicand rc Lr L y)) y :=
    contDiff_shellBoxRadicand.contDiffAt.sqrt hq.ne'
  have h1 : ContDiff ℝ n fun y : Fin 3 → ℝ => capCoord L (y 1) := by unfold capCoord; fun_prop
  have h2 : ContDiff ℝ n fun y : Fin 3 → ℝ => capCoord L (y 2) := by unfold capCoord; fun_prop
  exact ((h1.contDiffAt.smul contDiffAt_const).add (h2.contDiffAt.smul contDiffAt_const)).add
    (hs.smul contDiffAt_const)

/-- `Φ` is `C^∞` (in particular `C⁴`) on the closed box. -/
theorem contDiffOn_shellBoxPoint3D {n : WithTop ℕ∞} (hrc : 0 < rc) (hLr : 0 ≤ Lr) (hL0 : 0 ≤ L)
    (hL : L ≤ rc) : ContDiffOn ℝ n (shellBoxPoint3D b rc Lr L) box3D := fun _ hy =>
  (contDiffAt_shellBoxPoint3D b (shellBoxRadicand_pos hrc hLr hL0 hL hy)).contDiffWithinAt

/-- `Ψ` is `C^∞` on all of `ℝ³`. -/
theorem contDiff_shellBoxCoord3D {n : WithTop ℕ∞} : ContDiff ℝ n (shellBoxCoord3D b rc Lr L) := by
  have hn : ContDiff ℝ n fun z : E3 => ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  have hi : ∀ i, ContDiff ℝ n fun z : E3 => ⟪b i, z⟫ := fun i =>
    contDiff_const.inner ℝ contDiff_id
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · simpa [shellBoxCoord3D] using (hn.sub contDiff_const).const_smul (π / Lr)
  · simpa [shellBoxCoord3D] using ((hi 0).const_smul (2 * π / L)).add contDiff_const
  · simpa [shellBoxCoord3D] using ((hi 1).const_smul (2 * π / L)).add contDiff_const

lemma continuous_shellBoxCoord3D : Continuous (shellBoxCoord3D b rc Lr L) :=
  (contDiff_shellBoxCoord3D (n := 0) b).continuous

theorem isOpen_shellBox3D : IsOpen (shellBox3D b rc Lr L) :=
  show IsOpen (shellBoxCoord3D b rc Lr L ⁻¹' openBox3D ∩ {z | 0 < ⟪b 2, z⟫}) from
  (isOpen_openBox3D.preimage (continuous_shellBoxCoord3D b)).inter
    (isOpen_lt continuous_const (continuous_const.inner continuous_id))

/-! ## The chart is a diffeomorphism `(0, 2π)³ ≃ B_3D` -/

/-- The parameters of a shell box chart: `0 < rc`, `0 < Lr`, `0 < L ≤ rc`. -/
structure IsShellBoxParams (rc Lr L : ℝ) : Prop where
  rc_pos : 0 < rc
  Lr_pos : 0 < Lr
  L_pos : 0 < L
  L_le : L ≤ rc

theorem mapsTo_shellBoxPoint3D (hp : IsShellBoxParams rc Lr L) :
    MapsTo (shellBoxPoint3D b rc Lr L) openBox3D (shellBox3D b rc Lr L) := fun y hy => by
  have hq := shellBoxRadicand_pos hp.rc_pos hp.Lr_pos.le hp.L_pos.le hp.L_le
    (openBox3D_subset_box3D hy)
  refine ⟨?_, ?_⟩
  · rw [shellBoxCoord3D_point b hp.Lr_pos.ne' hp.L_pos.ne' hq.le]; exact hy
  · rw [inner_b2_shellBoxPoint3D]; exact Real.sqrt_pos.2 hq

theorem invOn_shellBoxChart3D (hp : IsShellBoxParams rc Lr L) :
    InvOn (shellBoxCoord3D b rc Lr L) (shellBoxPoint3D b rc Lr L) openBox3D
      (shellBox3D b rc Lr L) :=
  ⟨fun _ hy => shellBoxCoord3D_point b hp.Lr_pos.ne' hp.L_pos.ne'
      (shellBoxRadicand_pos hp.rc_pos hp.Lr_pos.le hp.L_pos.le hp.L_le
        (openBox3D_subset_box3D hy)).le,
    fun _ hz => shellBoxPoint3D_coord b hp.Lr_pos.ne' hp.L_pos.ne' hz.2.le⟩

/-- `Φ` is a bijection of the open box onto the curved shell box. -/
theorem bijOn_shellBoxPoint3D (hp : IsShellBoxParams rc Lr L) :
    BijOn (shellBoxPoint3D b rc Lr L) openBox3D (shellBox3D b rc Lr L) :=
  (invOn_shellBoxChart3D b hp).bijOn (mapsTo_shellBoxPoint3D b hp) fun _ hz => hz.1

/-- **The shell box chart as an open partial homeomorphism** `(0, 2π)³ → B_3D`; both directions are
`C^∞` (`contDiffOn_shellBoxPoint3D`, `contDiff_shellBoxCoord3D`). -/
def shellBoxChart3D (hp : IsShellBoxParams rc Lr L) : OpenPartialHomeomorph (Fin 3 → ℝ) E3 where
  toFun := shellBoxPoint3D b rc Lr L
  invFun := shellBoxCoord3D b rc Lr L
  source := openBox3D
  target := shellBox3D b rc Lr L
  map_source' := mapsTo_shellBoxPoint3D b hp
  map_target' := fun _ hz => hz.1
  left_inv' := (invOn_shellBoxChart3D b hp).1
  right_inv' := (invOn_shellBoxChart3D b hp).2
  open_source := isOpen_openBox3D
  open_target := isOpen_shellBox3D b
  continuousOn_toFun := ((contDiffOn_shellBoxPoint3D (n := 0) b hp.rc_pos hp.Lr_pos.le
    hp.L_pos.le hp.L_le).continuousOn).mono openBox3D_subset_box3D
  continuousOn_invFun := (continuous_shellBoxCoord3D b).continuousOn

/-! ## The box straddles `S_r` around the pole `r b₂` -/

/-- A chart at radius `r`: chart parameters with `rc < r < √(rc² + 2 Lr)`. -/
structure IsShellBoxAt (rc Lr L r : ℝ) : Prop extends IsShellBoxParams rc Lr L where
  rc_lt : rc < r
  lt_outer : r ^ 2 < rc ^ 2 + 2 * Lr

lemma shellBoxCoord3D_pole (r : ℝ) :
    shellBoxCoord3D b rc Lr L (r • b 2) = ![π / Lr * (r ^ 2 - rc ^ 2), π, π] := by
  have hn : ‖r • b 2‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, b.orthonormal.1 2, mul_one, Real.norm_eq_abs, sq_abs]
  simp [shellBoxCoord3D, hn, inner_smul_right]

/-- The pole `r b₂ ∈ S_r` lies in the shell box. -/
theorem mem_shellBox3D_pole {r : ℝ} (hb : IsShellBoxAt rc Lr L r) :
    r • b 2 ∈ shellBox3D b rc Lr L := by
  have hπ := pi_pos
  have hLr := hb.Lr_pos
  have hr : 0 < r := hb.rc_pos.trans hb.rc_lt
  refine ⟨?_, ?_⟩
  · rw [shellBoxCoord3D_pole]
    intro j _
    fin_cases j
    · have h1 : 0 < r ^ 2 - rc ^ 2 := by nlinarith [hb.rc_pos, hb.rc_lt]
      refine ⟨by simp only [Fin.zero_eta, Matrix.cons_val_zero]; positivity, ?_⟩
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hLr]
      nlinarith [hb.lt_outer]
    · simp; constructor <;> linarith
    · simp; constructor <;> linarith
  · rw [inner_smul_right, b.inner_eq_one, mul_one]; exact hr

theorem exists_ball_subset_shellBox3D {r : ℝ} (hb : IsShellBoxAt rc Lr L r) :
    ∃ δ > 0, ball (r • b 2) δ ⊆ shellBox3D b rc Lr L :=
  Metric.isOpen_iff.1 (isOpen_shellBox3D b) _ (mem_shellBox3D_pole b hb)

/-- **Box vanishing gives ball vanishing.** If `h ∘ Φ` vanishes on a neighbourhood `V` of the box
centre `Ψ(r b₂)`, then `h` vanishes on a ball around the pole `r b₂ ∈ S_r`. -/
theorem ball_vanishing_of_box_vanishing {β : Type*} [Zero β] {h : E3 → β} {r : ℝ}
    (hb : IsShellBoxAt rc Lr L r) {V : Set (Fin 3 → ℝ)}
    (hV : V ∈ 𝓝 (shellBoxCoord3D b rc Lr L (r • b 2)))
    (hvan : ∀ y ∈ V, h (shellBoxPoint3D b rc Lr L y) = 0) :
    ∃ δ > 0, ∀ z ∈ ball (r • b 2) δ, h z = 0 := by
  have h1 : shellBoxCoord3D b rc Lr L ⁻¹' V ∈ 𝓝 (r • b 2) :=
    (continuous_shellBoxCoord3D b).continuousAt.preimage_mem_nhds hV
  have h2 : shellBox3D b rc Lr L ∈ 𝓝 (r • b 2) :=
    (isOpen_shellBox3D b).mem_nhds (mem_shellBox3D_pole b hb)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 h2)
  refine ⟨δ, hδ, fun z hz => ?_⟩
  obtain ⟨hzV, hzB⟩ := hball hz
  rw [← shellBoxPoint3D_coord b hb.Lr_pos.ne' hb.L_pos.ne' hzB.2.le]
  exact hvan _ hzV

/-- A frame with pole `x₀ / r` exists at every point of `S_r`. -/
theorem exists_frame_pole {r : ℝ} (hr : 0 < r) {x₀ : E3} (hx₀ : x₀ ∈ sphere (0 : E3) r) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 2 = r⁻¹ • x₀ := by
  have hn : ‖r⁻¹ • x₀‖ = 1 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hx₀, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
      inv_mul_cancel₀ hr.ne']
  have hv : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict fun _ : Fin 3 => r⁻¹ • x₀) := by
    refine ⟨fun _ => hn, fun i j hij => absurd (Subtype.ext ?_) hij⟩
    rw [i.2, j.2]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 2 rfl⟩

lemma pole_eq {r : ℝ} (hr : 0 < r) {x₀ : E3} {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 2 = r⁻¹ • x₀) : x₀ = r • b 2 := by
  rw [hb, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-! ## The cutoff pullback is a `C⁴` box tensor -/

variable {ι : Type*}

/-- **The whole shell box lies above `rc`**: `rc < ‖Φ(y)‖` on the open box. -/
theorem rc_lt_norm_shellBoxPoint3D (hp : IsShellBoxParams rc Lr L) {y : Fin 3 → ℝ}
    (hy : y ∈ openBox3D) : rc < ‖shellBoxPoint3D b rc Lr L y‖ := by
  have hq := shellBoxRadicand_pos hp.rc_pos hp.Lr_pos.le hp.L_pos.le hp.L_le
    (openBox3D_subset_box3D hy)
  have hn := norm_sq_shellBoxPoint3D (b := b) hq.le
  have hy0 : 0 < y 0 := (hy 0 (mem_univ _)).1
  have hpos : 0 < Lr / π * y 0 := mul_pos (div_pos hp.Lr_pos pi_pos) hy0
  nlinarith [norm_nonneg (shellBoxPoint3D b rc Lr L y), hp.rc_pos]

/-- **The cutoff pullback** `y ↦ χ(y) · h(Φ(y))` of a field `h` (componentwise), for a bump `χ` at
the box centre `c`. -/
def shellBoxPullback3D (rc Lr L : ℝ) {c : Fin 3 → ℝ} (χ : ContDiffBump c) (h : E3 → ι → ℝ) :
    (Fin 3 → ℝ) → ι → ℝ :=
  fun y => χ y • h (shellBoxPoint3D b rc Lr L y)

theorem tsupport_shellBoxPullback3D_subset {c : Fin 3 → ℝ} (χ : ContDiffBump c) (h : E3 → ι → ℝ) :
    tsupport (shellBoxPullback3D b rc Lr L χ h) ⊆ closedBall c χ.rOut := by
  rw [← χ.tsupport_eq]
  refine closure_mono fun y hy => ?_
  intro h0
  apply hy
  simp [shellBoxPullback3D, h0]

theorem contDiff_shellBoxPullback3D [Fintype ι] (hp : IsShellBoxParams rc Lr L)
    {c : Fin 3 → ℝ} (χ : ContDiffBump c) (hχ : closedBall c χ.rOut ⊆ openBox3D)
    {h : E3 → ι → ℝ}
    (hh : ∀ y ∈ closedBall c χ.rOut, ContDiffAt ℝ 4 h (shellBoxPoint3D b rc Lr L y)) :
    ContDiff ℝ 4 (shellBoxPullback3D b rc Lr L χ h) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ tsupport χ
  · rw [χ.tsupport_eq] at hy
    have hyB := hχ hy
    have hq := shellBoxRadicand_pos hp.rc_pos hp.Lr_pos.le hp.L_pos.le hp.L_le
      (openBox3D_subset_box3D hyB)
    have hΦ : ContDiffAt ℝ 4 (shellBoxPoint3D b rc Lr L) y := contDiffAt_shellBoxPoint3D b hq
    have hhΦ := (hh y hy).comp y hΦ
    exact χ.contDiff.contDiffAt.smul hhΦ
  · have h0 : shellBoxPullback3D b rc Lr L χ h =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [shellBoxPullback3D, hz]
    exact contDiffAt_const.congr_of_eventuallyEq h0

theorem tsupport_shellBoxPullback3D_subset_openBox {c : Fin 3 → ℝ} (χ : ContDiffBump c)
    (hχ : closedBall c χ.rOut ⊆ openBox3D) (h : E3 → ι → ℝ) :
    tsupport (shellBoxPullback3D b rc Lr L χ h) ⊆ openBox3D :=
  (tsupport_shellBoxPullback3D_subset b χ h).trans hχ

/-- Where `χ = 1` the pullback is `h ∘ Φ`. -/
theorem shellBoxPullback3D_eq {c : Fin 3 → ℝ} (χ : ContDiffBump c) (h : E3 → ι → ℝ)
    {y : Fin 3 → ℝ} (hy : y ∈ ball c χ.rIn) :
    shellBoxPullback3D b rc Lr L χ h y = h (shellBoxPoint3D b rc Lr L y) := by
  simp [shellBoxPullback3D, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]

/-! ## The box kernel data (`#1526`) -/

/-- **The box kernel data for one box tensor `F`**: a family of transforms `T N` on box tensors
with the hypotheses of `injectivity_of_multimode_coercivity` (additivity, an `L^∞` bound, finite
mode coercivity on `halfModes N`, the rate condition), and `F` in the kernel of every `T N`. -/
def IsBoxKernelData [Fintype ι] (F : (Fin 3 → ℝ) → ι → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : ℕ → Measure Ω) (_ : ∀ N, IsFiniteMeasure (μ N))
    (T : ℕ → ((Fin 3 → ℝ) → ι → ℝ) → Ω → ℝ) (M : ℕ → ℝ) (w : ℕ → Mode → ℝ),
    (∀ N m, 0 < w N m) ∧
    (∀ N f g, Continuous f → Continuous g → ∀ ω, T N (f - g) ω = T N f ω - T N g ω) ∧
    (∀ N (f : (Fin 3 → ℝ) → ι → ℝ) (B : ℝ), Continuous f →
      (∀ y ∈ box3D, ∀ i, |f y i| ≤ B) → ∀ ω, |T N f ω| ≤ M N * B) ∧
    (∀ N (A B : Mode → ι → ℝ), B 0 = 0 →
      ∑ m ∈ halfModes N, w N m * ampSq (A m) (B m)
        ≤ ∫ ω, (T N (tensorTrigPoly (halfModes N) A B) ω) ^ 2 ∂μ N) ∧
    (∀ m, Tendsto (fun N : ℕ => (μ N).real univ * M N ^ 2 / (w N m * (N : ℝ) ^ 2)) atTop
      (𝓝 0)) ∧
    ∀ N ω, T N F ω = 0

/-- The box kernel data forces a `C_c⁴((0, 2π)³)` tensor to vanish (`#1526`). -/
theorem eq_zero_of_isBoxKernelData [Fintype ι] {F : (Fin 3 → ℝ) → ι → ℝ}
    (hF : IsBoxKernelData F) (hC4 : ContDiff ℝ 4 F) (hsupp : tsupport F ⊆ openBox3D) :
    F = 0 := by
  obtain ⟨Ω, _, μ, _, T, M, w, hw, hsub, hbd, hcoer, hrate, hker⟩ := hF
  exact (smooth_tensor_box_injectivity_from_multimode_coercivity_3D μ T M w hw hsub hbd hcoer
    hrate hC4 hsupp hker).2

/-- **Gaussian-family data give the box kernel data.** The weights
`c₀ / (√(λ² + ξ_r²)(1 + κ ξ_t / λ)^{5/2})`, the bound `M₀ / √λ` and any choice `λ_N ≥ 1`, as in
`#1526`'s `smooth_tensor_box_injectivity_gaussian_family_3D` (of the form `BR-1` targets; `BR-1`
is not proved). Only `T (lam N) F = 0` is asked. -/
theorem isBoxKernelData_of_gaussian [Fintype ι] {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : ℝ → ((Fin 3 → ℝ) → ι → ℝ) → Ω → ℝ)
    {c₀ κ M₀ : ℝ} (hc₀ : 0 < c₀) (hκ : 0 ≤ κ) (lam : ℕ → ℝ) (hlam : ∀ N, 1 ≤ lam N)
    (ξr ξt : Mode → ℝ) (hξt : ∀ m, 0 ≤ ξt m)
    (hsub : ∀ l f g, Continuous f → Continuous g → ∀ ω, T l (f - g) ω = T l f ω - T l g ω)
    (hbd : ∀ l, 1 ≤ l → ∀ (f : (Fin 3 → ℝ) → ι → ℝ) (B : ℝ), Continuous f →
      (∀ y ∈ box3D, ∀ i, |f y i| ≤ B) → ∀ ω, |T l f ω| ≤ M₀ / √l * B)
    (hcoer : ∀ N (A B : Mode → ι → ℝ), B 0 = 0 →
      ∑ m ∈ halfModes N, c₀ / (√(lam N ^ 2 + ξr m ^ 2) * (1 + κ * ξt m / lam N) ^ (5 / 2 : ℝ))
          * ampSq (A m) (B m)
        ≤ ∫ ω, (T (lam N) (tensorTrigPoly (halfModes N) A B) ω) ^ 2 ∂μ)
    {F : (Fin 3 → ℝ) → ι → ℝ} (hker : ∀ N ω, T (lam N) F ω = 0) :
    IsBoxKernelData F := by
  refine ⟨Ω, inferInstance, fun _ => μ, fun _ => inferInstance, fun N => T (lam N),
    fun N => M₀ / √(lam N),
    fun N m => c₀ / (√(lam N ^ 2 + ξr m ^ 2) * (1 + κ * ξt m / lam N) ^ (5 / 2 : ℝ)),
    fun N m => ?_, fun N => hsub (lam N), fun N => hbd _ (hlam N), hcoer,
    tendsto_rate_of_gaussian_weights hc₀ hκ measureReal_nonneg hlam ξr ξt hξt,
    hker⟩
  have h1 := hlam N
  have h2 := hξt m
  have h3 : 0 < √(lam N ^ 2 + ξr m ^ 2) := Real.sqrt_pos.2 (by positivity)
  positivity

/-! ## The peeling step from box vanishing (any route) -/

/-- **The bridge, route-independent form.** Suppose that whenever `h = 0` on the shell outside
`S_r`, every `x₀ ∈ S_r` has a frame `b` with pole `x₀ / r`, a shell box chart at radius `r` and a
bump `χ` at the box centre such that the cutoff pullback `χ · (h ∘ Φ)` vanishes (by whatever box
injectivity theorem). Then `IsLocalVanishingStep h r₀ R r`. -/
theorem isLocalVanishingStep_of_box_vanishing {h : E3 → ι → ℝ} {r₀ R r : ℝ} (hr : 0 < r)
    (hdata : (∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → h z = 0) → ∀ x₀ ∈ sphere (0 : E3) r,
      ∃ (b : OrthonormalBasis (Fin 3) ℝ E3) (rc Lr L : ℝ)
        (χ : ContDiffBump (shellBoxCoord3D b rc Lr L x₀)),
        b 2 = r⁻¹ • x₀ ∧ IsShellBoxAt rc Lr L r ∧ shellBoxPullback3D b rc Lr L χ h = 0) :
    IsLocalVanishingStep h r₀ R r := by
  intro hout x₀ hx₀
  obtain ⟨b, rc, Lr, L, χ, hb, hat, hF0⟩ := hdata hout x₀ hx₀
  have hx : x₀ = r • b 2 := pole_eq hr hb
  subst hx
  obtain ⟨δ, hδ, hδh⟩ := ball_vanishing_of_box_vanishing (h := h) b hat
    (ball_mem_nhds _ χ.rIn_pos)
    fun y hy => by
      rw [← shellBoxPullback3D_eq b χ h hy, hF0]; rfl
  exact ⟨δ, hδ, fun z hz => hδh z hz.1⟩

/-- **Global vanishing from box vanishing (any route).** For `h` continuous on the closed shell, the
data of `isLocalVanishingStep_of_box_vanishing` at every `r ∈ (r₀, R]` give `h = 0` on
`outerShell3D r₀ R`. -/
theorem outer_shell_vanishing_of_box_vanishing {h : E3 → ι → ℝ} {r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc : ContinuousOn h (outerShell3D r₀ R))
    (hdata : ∀ r ∈ Ioc r₀ R, (∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → h z = 0) →
      ∀ x₀ ∈ sphere (0 : E3) r,
      ∃ (b : OrthonormalBasis (Fin 3) ℝ E3) (rc Lr L : ℝ)
        (χ : ContDiffBump (shellBoxCoord3D b rc Lr L x₀)),
        b 2 = r⁻¹ • x₀ ∧ IsShellBoxAt rc Lr L r ∧ shellBoxPullback3D b rc Lr L χ h = 0) :
    ∀ z ∈ outerShell3D r₀ R, h z = 0 :=
  outer_shell_vanishing_of_continuousOn_3D hr₀ hrR hc fun r hr =>
    isLocalVanishingStep_of_box_vanishing (hr₀.trans hr.1) (hdata r hr)

/-! ## The peeling step from `#1526`'s box kernel data

The data ask for ONE box tensor `χ · (h ∘ Φ)` in the kernel of every `T N`. The travel-time
data of the `NC` stack gives `I_λ(e^{λΦ} h) = 0`, a different tensor for each `λ` (see the `BR-1`
open check), so these corollaries record the interface with `#1526`; they are not a route from
the data. -/

/-- **The bridge: box kernels give the local vanishing step of `#1525`.** Suppose that whenever
`h = 0` on the shell outside `S_r`, every `x₀ ∈ S_r` has a frame `b` with pole `x₀ / r`, a shell
box chart at radius `r`, a bump `χ` at the box centre supported in `(0, 2π)³`, `h` is `C⁴` on the
image `Φ(closedBall)` of the bump's support, and the cutoff pullback `χ · (h ∘ Φ)` has box kernel
data. Then
`IsLocalVanishingStep h r₀ R r`. -/
theorem isLocalVanishingStep_of_box_kernel [Fintype ι] {h : E3 → ι → ℝ} {r₀ R r : ℝ}
    (hr : 0 < r)
    (hdata : (∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → h z = 0) → ∀ x₀ ∈ sphere (0 : E3) r,
      ∃ (b : OrthonormalBasis (Fin 3) ℝ E3) (rc Lr L : ℝ)
        (χ : ContDiffBump (shellBoxCoord3D b rc Lr L x₀)),
        b 2 = r⁻¹ • x₀ ∧ IsShellBoxAt rc Lr L r ∧
        closedBall (shellBoxCoord3D b rc Lr L x₀) χ.rOut ⊆ openBox3D ∧
        (∀ y ∈ closedBall (shellBoxCoord3D b rc Lr L x₀) χ.rOut,
          ContDiffAt ℝ 4 h (shellBoxPoint3D b rc Lr L y)) ∧
        IsBoxKernelData (shellBoxPullback3D b rc Lr L χ h)) :
    IsLocalVanishingStep h r₀ R r := by
  refine isLocalVanishingStep_of_box_vanishing hr fun hout x₀ hx₀ => ?_
  obtain ⟨b, rc, Lr, L, χ, hb, hat, hχ, hh, hker⟩ := hdata hout x₀ hx₀
  exact ⟨b, rc, Lr, L, χ, hb, hat, eq_zero_of_isBoxKernelData hker
    (contDiff_shellBoxPullback3D b hat.toIsShellBoxParams χ hχ hh)
    (tsupport_shellBoxPullback3D_subset_openBox b χ hχ h)⟩

/-- **Global vanishing on the outer shell from box kernels.** If `h` is continuous on the closed
shell and the box kernel data of `isLocalVanishingStep_of_box_kernel` exist at every radius
`r ∈ (r₀, R]`, then `h = 0` on the whole shell `outerShell3D r₀ R`. -/
theorem outer_shell_vanishing_of_box_kernels [Fintype ι] {h : E3 → ι → ℝ} {r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc : ContinuousOn h (outerShell3D r₀ R))
    (hdata : ∀ r ∈ Ioc r₀ R, (∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → h z = 0) →
      ∀ x₀ ∈ sphere (0 : E3) r,
      ∃ (b : OrthonormalBasis (Fin 3) ℝ E3) (rc Lr L : ℝ)
        (χ : ContDiffBump (shellBoxCoord3D b rc Lr L x₀)),
        b 2 = r⁻¹ • x₀ ∧ IsShellBoxAt rc Lr L r ∧
        closedBall (shellBoxCoord3D b rc Lr L x₀) χ.rOut ⊆ openBox3D ∧
        (∀ y ∈ closedBall (shellBoxCoord3D b rc Lr L x₀) χ.rOut,
          ContDiffAt ℝ 4 h (shellBoxPoint3D b rc Lr L y)) ∧
        IsBoxKernelData (shellBoxPullback3D b rc Lr L χ h)) :
    ∀ z ∈ outerShell3D r₀ R, h z = 0 :=
  outer_shell_vanishing_of_continuousOn_3D hr₀ hrR hc fun r hr =>
    isLocalVanishingStep_of_box_kernel (hr₀.trans hr.1) (hdata r hr)

/-! ## One canonical chart at each point

The canonical chart at radius `r ∈ (r₀, R]` has `rc = r₀`, `Lr = r² - r₀²`, `L = r₀`. So the whole
shell box lies at radii `> r₀` (`rc_lt_norm_shellBoxPoint3D`): nothing is asked of `h` in the core
`‖z‖ ≤ r₀`. The bump (radii `π/8, π/4` at `Ψ(x₀) = (π, π, π)`) sees `h` only at radii with
`‖z‖² ∈ [r₀² + (3/4)(r² - r₀²), r₀² + (5/4)(r² - r₀²)]` (`canonical_bump_image_norm_sq`); for `r`
near `R` that reaches outside the ball up to `‖z‖² ≤ (5R² - r₀²)/4`, where for a metric
difference `h` is its zero extension (any neighbourhood of a point of `S_R` does this). -/

/-- The canonical parameters at radius `r > r₀ > 0`: `rc = r₀`, `Lr = r² - r₀²`, `L = r₀`. -/
theorem isShellBoxAt_canonical {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r) :
    IsShellBoxAt r₀ (r ^ 2 - r₀ ^ 2) r₀ r :=
  { rc_pos := hr₀
    Lr_pos := by nlinarith
    L_pos := hr₀
    L_le := le_rfl
    rc_lt := hr
    lt_outer := by nlinarith }

/-- The canonical box centre `(π, π, π)`. -/
def canonicalCentre : Fin 3 → ℝ := ![π, π, π]

lemma shellBoxCoord3D_canonical {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r)
    (b : OrthonormalBasis (Fin 3) ℝ E3) {x₀ : E3} (hb : b 2 = r⁻¹ • x₀) :
    shellBoxCoord3D b r₀ (r ^ 2 - r₀ ^ 2) r₀ x₀ = canonicalCentre := by
  rw [pole_eq (hr₀.trans hr) hb, shellBoxCoord3D_pole, canonicalCentre]
  have hr2 : r ^ 2 - r₀ ^ 2 ≠ 0 := by nlinarith
  congr 1
  field_simp

/-- The bump of radii `π/8 < π/4` at a box point `c`. -/
def shellBoxBump (c : Fin 3 → ℝ) : ContDiffBump c :=
  ⟨π / 8, π / 4, by positivity, by linarith [pi_pos]⟩

lemma abs_sub_canonicalCentre_le {y : Fin 3 → ℝ} (hy : y ∈ closedBall canonicalCentre (π / 4))
    (j : Fin 3) : |y j - π| ≤ π / 4 := by
  have := (dist_le_pi_dist y canonicalCentre j).trans (mem_closedBall.1 hy)
  rw [Real.dist_eq] at this
  fin_cases j <;> simpa [canonicalCentre] using this

theorem closedBall_canonicalCentre_subset :
    closedBall canonicalCentre (π / 4) ⊆ openBox3D := by
  intro y hy j _
  have hπ := pi_pos
  have hj := abs_le.1 (abs_sub_canonicalCentre_le hy j)
  constructor <;> linarith [hj.1, hj.2]

/-- **Where the canonical bump looks.** On the closed bump ball,
`r₀² + (3/4)(r² - r₀²) ≤ ‖Φ(y)‖² ≤ r₀² + (5/4)(r² - r₀²)`. -/
theorem canonical_bump_image_norm_sq {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r)
    (b : OrthonormalBasis (Fin 3) ℝ E3) {y : Fin 3 → ℝ}
    (hy : y ∈ closedBall canonicalCentre (π / 4)) :
    r₀ ^ 2 + 3 / 4 * (r ^ 2 - r₀ ^ 2) ≤ ‖shellBoxPoint3D b r₀ (r ^ 2 - r₀ ^ 2) r₀ y‖ ^ 2 ∧
      ‖shellBoxPoint3D b r₀ (r ^ 2 - r₀ ^ 2) r₀ y‖ ^ 2 ≤ r₀ ^ 2 + 5 / 4 * (r ^ 2 - r₀ ^ 2) := by
  have hp := (isShellBoxAt_canonical hr₀ hr).toIsShellBoxParams
  have hq := shellBoxRadicand_pos hp.rc_pos hp.Lr_pos.le hp.L_pos.le hp.L_le
    (openBox3D_subset_box3D (closedBall_canonicalCentre_subset hy))
  rw [norm_sq_shellBoxPoint3D (b := b) hq.le]
  have hj := abs_le.1 (abs_sub_canonicalCentre_le hy 0)
  have hπ := pi_pos
  have hL : 0 < r ^ 2 - r₀ ^ 2 := hp.Lr_pos
  have he : (r ^ 2 - r₀ ^ 2) / π * y 0 = (r ^ 2 - r₀ ^ 2) * (y 0 / π) := by ring
  have h1 : 3 / 4 ≤ y 0 / π := by rw [le_div_iff₀ hπ]; linarith [hj.1]
  have h2 : y 0 / π ≤ 5 / 4 := by rw [div_le_iff₀ hπ]; linarith [hj.2]
  rw [he]
  constructor <;> nlinarith

/-- **The canonical frame at a point `x₀ ∈ S_r`**: a frame with pole `x₀ / r` (chosen). -/
def canonicalShellFrame3D {r : ℝ} (hr : 0 < r) {x₀ : E3} (hx₀ : x₀ ∈ sphere (0 : E3) r) :
    OrthonormalBasis (Fin 3) ℝ E3 :=
  (exists_frame_pole hr hx₀).choose

lemma canonicalShellFrame3D_pole {r : ℝ} (hr : 0 < r) {x₀ : E3}
    (hx₀ : x₀ ∈ sphere (0 : E3) r) : canonicalShellFrame3D hr hx₀ 2 = r⁻¹ • x₀ :=
  (exists_frame_pole hr hx₀).choose_spec

/-- **The canonical cutoff pullback** at `x₀ ∈ S_r`, `r₀ < r`: the canonical frame, the parameters
`(r₀, r² - r₀², r₀)` and the bump `shellBoxBump` at the box centre `Ψ(x₀) = (π, π, π)`. -/
def canonicalPullback3D {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r) {x₀ : E3}
    (hx₀ : x₀ ∈ sphere (0 : E3) r) (h : E3 → ι → ℝ) : (Fin 3 → ℝ) → ι → ℝ :=
  shellBoxPullback3D (canonicalShellFrame3D (hr₀.trans hr) hx₀) r₀ (r ^ 2 - r₀ ^ 2) r₀
    (shellBoxBump (shellBoxCoord3D (canonicalShellFrame3D (hr₀.trans hr) hx₀) r₀
      (r ^ 2 - r₀ ^ 2) r₀ x₀)) h

lemma shellBoxCoord3D_canonicalFrame {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r) {x₀ : E3}
    (hx₀ : x₀ ∈ sphere (0 : E3) r) :
    shellBoxCoord3D (canonicalShellFrame3D (hr₀.trans hr) hx₀) r₀ (r ^ 2 - r₀ ^ 2) r₀ x₀ =
      canonicalCentre :=
  shellBoxCoord3D_canonical hr₀ hr _ (canonicalShellFrame3D_pole _ hx₀)

lemma closedBall_canonical_subset {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r) {x₀ : E3}
    (hx₀ : x₀ ∈ sphere (0 : E3) r) :
    closedBall (shellBoxCoord3D (canonicalShellFrame3D (hr₀.trans hr) hx₀) r₀ (r ^ 2 - r₀ ^ 2)
      r₀ x₀) (shellBoxBump (shellBoxCoord3D (canonicalShellFrame3D (hr₀.trans hr) hx₀) r₀
        (r ^ 2 - r₀ ^ 2) r₀ x₀)).rOut ⊆ openBox3D := by
  rw [shellBoxCoord3D_canonicalFrame hr₀ hr hx₀]
  exact closedBall_canonicalCentre_subset

/-- **Canonical form of the global theorem.** For `h` continuous on the shell and `C⁴` at the
radii `r₀ < ‖z‖`, `4‖z‖² ≤ 5R² - r₀²` (nothing in the core), if at each `r ∈ (r₀, R]` vanishing
outside `S_r` makes the ONE canonical cutoff pullback at each `x₀ ∈ S_r` satisfy the box kernel
data, then `h = 0` on the shell. -/
theorem outer_shell_vanishing_of_canonical_box_kernels [Fintype ι] {h : E3 → ι → ℝ} {r₀ R : ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc : ContinuousOn h (outerShell3D r₀ R))
    (hC4 : ∀ z : E3, r₀ < ‖z‖ → 4 * ‖z‖ ^ 2 ≤ 5 * R ^ 2 - r₀ ^ 2 → ContDiffAt ℝ 4 h z)
    (hker : ∀ r (hr : r ∈ Ioc r₀ R), (∀ z ∈ outerShell3D r₀ R, r < ‖z‖ → h z = 0) →
      ∀ x₀ (hx₀ : x₀ ∈ sphere (0 : E3) r),
        IsBoxKernelData (canonicalPullback3D hr₀ hr.1 hx₀ h)) :
    ∀ z ∈ outerShell3D r₀ R, h z = 0 := by
  refine outer_shell_vanishing_of_box_kernels hr₀ hrR hc fun r hr hout x₀ hx₀ => ?_
  have hr0 : 0 < r := hr₀.trans hr.1
  have hp := (isShellBoxAt_canonical hr₀ hr.1).toIsShellBoxParams
  refine ⟨canonicalShellFrame3D hr0 hx₀, r₀, r ^ 2 - r₀ ^ 2, r₀, _,
    canonicalShellFrame3D_pole hr0 hx₀, isShellBoxAt_canonical hr₀ hr.1,
    closedBall_canonical_subset hr₀ hr.1 hx₀, fun y hy => ?_, hker r hr hout x₀ hx₀⟩
  rw [shellBoxCoord3D_canonicalFrame hr₀ hr.1 hx₀] at hy
  have hb := (canonical_bump_image_norm_sq hr₀ hr.1 (canonicalShellFrame3D hr0 hx₀) hy).2
  have hrR' : r ^ 2 ≤ R ^ 2 := by nlinarith [hr.2]
  exact hC4 _ (rc_lt_norm_shellBoxPoint3D _ hp (closedBall_canonicalCentre_subset hy))
    (by nlinarith)

/-! ## Non-vacuity -/

/-- `#1526`'s evaluation operator gives the box kernel data for any `F` it annihilates. -/
theorem isBoxKernelData_of_evalOracle {F : (Fin 3 → ℝ) → Fin 6 → ℝ}
    (hker : ∀ ω, evalOracle F ω = 0) : IsBoxKernelData F := by
  have hV : (0 : ℝ) < (2 * π) ^ 3 / 2 := by positivity
  refine ⟨_, inferInstance, fun _ => evalMeasure, fun _ => inferInstance, fun _ => evalOracle,
    fun _ => 1, fun _ _ => (2 * π) ^ 3 / 2, fun _ _ => hV, ?_, ?_, ?_, ?_, fun _ => hker⟩
  · intro _ f g _ _ ω
    by_cases hω : ω.1 ∈ box3D <;> simp [evalOracle, hω]
  · intro _ f B _ hB ω
    by_cases hω : ω.1 ∈ box3D
    · simpa [evalOracle, hω] using hB ω.1 hω ω.2
    · have h1 : 0 ≤ B := (abs_nonneg _).trans
        (hB 0 ⟨le_rfl, fun _ => by simp [pi_pos.le]⟩ 0)
      simpa [evalOracle, hω] using h1
  · intro N A B hB
    rw [integral_evalOracle_sq (continuous_tensorTrigPoly _ _ _)]
    simp only [ampSq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      parseval_trigPoly_le (fun m => A m i) (fun m => B m i) (by simp [hB])
  · intro _
    have h1 : Tendsto (fun N : ℕ => 1 / (N : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ) |>.pow 2 |>.congr fun N => by simp
    have h2 := h1.const_mul (evalMeasure.real univ * 1 ^ 2 / ((2 * π) ^ 3 / 2))
    rw [mul_zero] at h2
    refine h2.congr fun N => ?_
    rw [div_mul_div_comm, mul_one]

/-- **The box kernel data carry the content.** For a nonzero constant field the canonical pullback
is a nonzero `C_c⁴` box tensor, so it can satisfy NO box kernel data. -/
theorem not_isBoxKernelData_const {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r) {x₀ : E3}
    (hx₀ : x₀ ∈ sphere (0 : E3) r) {v : Fin 6 → ℝ} (hv : v ≠ 0) :
    ¬ IsBoxKernelData (canonicalPullback3D hr₀ hr hx₀ fun _ => v) := by
  intro hO
  have hp := (isShellBoxAt_canonical hr₀ hr).toIsShellBoxParams
  have hF := eq_zero_of_isBoxKernelData hO
    (contDiff_shellBoxPullback3D _ hp _ (closedBall_canonical_subset hr₀ hr hx₀)
      (fun _ _ => contDiffAt_const))
    (tsupport_shellBoxPullback3D_subset_openBox _ _ (closedBall_canonical_subset hr₀ hr hx₀) _)
  apply hv
  have := congrFun hF (shellBoxCoord3D (canonicalShellFrame3D (hr₀.trans hr) hx₀) r₀
    (r ^ 2 - r₀ ^ 2) r₀ x₀)
  rw [canonicalPullback3D, shellBoxPullback3D_eq _ _ _ (mem_ball_self (ContDiffBump.rIn_pos _))]
    at this
  simpa using this

/-- **Smoke test on `outerShell3D (1/2) 1`:** the zero tensor field meets every hypothesis of the
canonical theorem, with the box kernel data given by `#1526`'s evaluation operator. -/
theorem outer_shell_half_one_box_kernel_example_3D :
    ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : E3 => (0 : Fin 6 → ℝ)) z = 0 :=
  outer_shell_vanishing_of_canonical_box_kernels (by norm_num) (by norm_num)
    continuousOn_const (fun _ _ _ => contDiffAt_const)
    fun _ _ _ _ _ => isBoxKernelData_of_evalOracle fun ω => by
      simp [evalOracle, canonicalPullback3D, shellBoxPullback3D]

end MathlibExt.Analysis.Scattering.CurvedShellBoxChartPeelingBridge3D
