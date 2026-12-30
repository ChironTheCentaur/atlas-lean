/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D

/-!
# Moving frame and `h`-rescaled curved geodesic (BR-11h-2)

Near a box centre `z₀` of a lens cap, with `p = z + c` (`c = d • x₀`) the outward normal direction,
this file builds the moving frame and shows that the `h`-rescaled geodesic is the frozen bent
curve of `BasePointCutoffFrozenEllipticity3D` plus `√h` times a bounded error.

## Main results

* `exists_frame_ball`: from an orthonormal pair `e₁, e₂ ⟂ z₀ + c`, Gram–Schmidt against
  `nrm c z = p / ‖p‖` gives a frame `(frame₁, frame₂, nrm)` on a ball about `z₀`: orthonormal
  (`frame_orthonormal`), `C^∞` (`contDiffAt_frame₁`, `contDiffAt_frame₂`), equal to `(e₁, e₂)` at
  `z₀` (`frame_base`) and Lipschitz, so it moves by at most `L M √h` on a box of radius `M √h`.
* `launchVec h c e₁ e₂ z θ l`: the Euclidean-unit launch with horizontal angle `θ` and slope `l`,
  `⟪z + c, v⟫ = l √h` (`inner_launchVec`, so `launchSlope = l`), `‖v‖ = 1` (`norm_launchVec`), and
  `‖v - (cos θ e₁ + sin θ e₂)‖ = O(√h (1 + M))` (`norm_launchVec_sub_le`, `launch_err_le`).
* `IsGeodesicFamily.exists_scaled_curve_bound` (**headline**): in the coordinates `scaledCoord`
  at `z₀` (tangential along `e₁, e₂` over `√h`, change of depth over `h`), for `0 < h ≤ r`,
  `‖z - z₀‖ ≤ M √h ≤ r`, `|l| ≤ S` and `√h |τ| ≤ t₁`, each coordinate of the geodesic `γ_h(τ)` is
  within `√h K (1 + M)(|τ| + τ² + |τ|³)` of `frozenCurve α₀ θ l τ`, which is
  `(τ cos θ, τ sin θ, l τ + α₀ τ²)`, with `α₀ = frozenBend` the bend of #1555 at
  `(z₀, cos θ e₁ + sin θ e₂)`. The constant `K` depends on `S`, and the
  bend's variation in both the base point and the slope is inside it (review F1 (1) of #1555).

## The spec's bound

The spec asks for `|E| ≤ K (M + |τ|² + |τ|³)`. That is not true as written. Three terms are not of
that form: the frame moves by `M √h` and multiplies `τ` (an `M |τ|` term); the unit normalisation of
the launch costs `O(h l²)` times `τ` (an `M`-free `|τ|` term, which breaks the spec's form even at
`M = 0` when `|τ| < √h`); and the bend varies by `O(M √h)` in the base point (an `M τ²` term). The
bound here is `K (1 + M)(|τ| + τ² + |τ|³)`; the sharp shape is `K ((1 + M)(|τ| + τ²) + |τ|³)`. The
spec's constant `M` term is not needed: the coordinates are relative to `z`, so the error is `0` at
`τ = 0`. The constant `K` depends on the slope bound `S` (the open check's `(1 + M + S)`).

## Not in this file

* `frozenCurve (frozenBend g φ c e₁ e₂ z₀ θ) θ l τ` equals
  `bentCurve (frozenBend g φ c e₁ e₂ z₀) 1 (θ, l, τ)` (one `simp`, in the `θ`-dependent form
  that matches `BendBounds`): not stated, so that this file does not import #1545 and the diff
  stays its own; add it once #1545 and #1555 share a branch.
  The frame matrix is the identity because launches are Euclidean-unit; the `g`-unit normalisation
  is BR-11a-5's Jacobian.
* Existence of the orthonormal pair `e₁, e₂ ⟂ z₀ + c` (taken as input).
* A non-Euclidean witness: the test file fires the headline only on straight lines.
* For `g`-unit launches, the time rescale `t ↦ t |v|_g` as well as the sphere Jacobian (BR-11a-5).
* `α₀ ≥ α_min > 0` (cap convexity, #1538), the `τ`-tail beyond `t₁`, and the operator statement.

## References

No mathematical novelty is claimed: Uhlmann–Vasy, Invent. Math. 205 (2016), §3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D

open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The frame -/

/-- `u / ‖u‖`. -/
def unit (u : E3) : E3 := ‖u‖⁻¹ • u

/-- The part of `a` orthogonal to the unit vector `n`. -/
def perpTo (n a : E3) : E3 := a - ⟪a, n⟫ • n

/-- The unit normal `(z + c)/‖z + c‖`. -/
def nrm (c z : E3) : E3 := unit (z + c)

/-- First frame vector: `e₁` projected on `(z + c)^⊥`, normalised. -/
def frame₁ (c e₁ z : E3) : E3 := unit (perpTo (nrm c z) e₁)

/-- Second frame vector: Gram–Schmidt of `e₂` against the normal and `frame₁`. -/
def frame₂ (c e₁ e₂ z : E3) : E3 := unit (perpTo (frame₁ c e₁ z) (perpTo (nrm c z) e₂))

theorem norm_unit {u : E3} (hu : u ≠ 0) : ‖unit u‖ = 1 := by
  rw [unit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]

theorem inner_unit_self {u : E3} (hu : u ≠ 0) : ⟪u, unit u⟫ = ‖u‖ := by
  have h0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  rw [unit, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp

theorem inner_perpTo {n a : E3} (hn : ‖n‖ = 1) : ⟪perpTo n a, n⟫ = 0 := by
  rw [perpTo, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn]; simp

theorem inner_unit_left {u w : E3} (h : ⟪u, w⟫ = 0) : ⟪unit u, w⟫ = 0 := by
  rw [unit, inner_smul_left, h, mul_zero]

theorem perpTo_of_inner_eq_zero {n a : E3} (h : ⟪a, n⟫ = 0) : perpTo n a = a := by
  rw [perpTo, h, zero_smul, sub_zero]

theorem unit_of_norm_eq_one {u : E3} (h : ‖u‖ = 1) : unit u = u := by
  rw [unit, h, inv_one, one_smul]

/-- The three vectors at `z` are orthonormal once the two projections do not vanish. -/
theorem frame_orthonormal {c e₁ e₂ z : E3} (hp : z + c ≠ 0) (h₁ : perpTo (nrm c z) e₁ ≠ 0)
    (h₂ : perpTo (frame₁ c e₁ z) (perpTo (nrm c z) e₂) ≠ 0) :
    ‖nrm c z‖ = 1 ∧ ‖frame₁ c e₁ z‖ = 1 ∧ ‖frame₂ c e₁ e₂ z‖ = 1 ∧
      ⟪frame₁ c e₁ z, nrm c z⟫ = 0 ∧ ⟪frame₂ c e₁ e₂ z, nrm c z⟫ = 0 ∧
        ⟪frame₂ c e₁ e₂ z, frame₁ c e₁ z⟫ = 0 := by
  have hn : ‖nrm c z‖ = 1 := norm_unit hp
  have hf₁ : ‖frame₁ c e₁ z‖ = 1 := norm_unit h₁
  have hf₁n : ⟪frame₁ c e₁ z, nrm c z⟫ = 0 := inner_unit_left (inner_perpTo hn)
  refine ⟨hn, hf₁, norm_unit h₂, hf₁n, ?_, inner_unit_left (inner_perpTo hf₁)⟩
  apply inner_unit_left
  rw [perpTo, inner_sub_left, inner_smul_left, inner_perpTo hn, hf₁n]; simp

/-- At the base point the frame is the given pair. -/
theorem frame_base {c e₁ e₂ z₀ : E3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1p : ⟪e₁, z₀ + c⟫ = 0) (h2p : ⟪e₂, z₀ + c⟫ = 0) :
    frame₁ c e₁ z₀ = e₁ ∧ frame₂ c e₁ e₂ z₀ = e₂ := by
  have hn1 : ⟪e₁, nrm c z₀⟫ = 0 := by rw [nrm, unit, inner_smul_right, h1p, mul_zero]
  have hn2 : ⟪e₂, nrm c z₀⟫ = 0 := by rw [nrm, unit, inner_smul_right, h2p, mul_zero]
  have hf : frame₁ c e₁ z₀ = e₁ := by
    rw [frame₁, perpTo_of_inner_eq_zero hn1, unit_of_norm_eq_one he₁]
  refine ⟨hf, ?_⟩
  rw [frame₂, hf, perpTo_of_inner_eq_zero hn2, perpTo_of_inner_eq_zero (by rw [real_inner_comm,
    h12]), unit_of_norm_eq_one he₂]

theorem contDiffAt_unit {n : WithTop ℕ∞} {f : E3 → E3} {z : E3} (hf : ContDiffAt ℝ n f z)
    (h : f z ≠ 0) : ContDiffAt ℝ n (fun x => unit (f x)) z := by
  have hn : ContDiffAt ℝ n (fun x => ‖f x‖) z := (contDiffAt_norm ℝ h).comp z hf
  exact (hn.inv (norm_ne_zero_iff.2 h)).smul hf

theorem contDiffAt_perpTo {n : WithTop ℕ∞} {u a : E3 → E3} {z : E3} (hu : ContDiffAt ℝ n u z)
    (ha : ContDiffAt ℝ n a z) : ContDiffAt ℝ n (fun x => perpTo (u x) (a x)) z :=
  ha.sub ((ha.inner ℝ hu).smul hu)

theorem contDiffAt_nrm {n : WithTop ℕ∞} {c z : E3} (hp : z + c ≠ 0) :
    ContDiffAt ℝ n (nrm c) z :=
  contDiffAt_unit (contDiffAt_id.add contDiffAt_const) hp

theorem contDiffAt_frame₁ {n : WithTop ℕ∞} {c e₁ z : E3} (hp : z + c ≠ 0)
    (h₁ : perpTo (nrm c z) e₁ ≠ 0) : ContDiffAt ℝ n (frame₁ c e₁) z :=
  contDiffAt_unit (contDiffAt_perpTo (contDiffAt_nrm hp) contDiffAt_const) h₁

theorem contDiffAt_frame₂ {n : WithTop ℕ∞} {c e₁ e₂ z : E3} (hp : z + c ≠ 0)
    (h₁ : perpTo (nrm c z) e₁ ≠ 0) (h₂ : perpTo (frame₁ c e₁ z) (perpTo (nrm c z) e₂) ≠ 0) :
    ContDiffAt ℝ n (frame₂ c e₁ e₂) z :=
  contDiffAt_unit (contDiffAt_perpTo (contDiffAt_frame₁ hp h₁)
    (contDiffAt_perpTo (contDiffAt_nrm hp) contDiffAt_const)) h₂

/-- **The moving frame near `z₀`.** Given an orthonormal pair `e₁, e₂ ⟂ z₀ + c`, on a closed ball
about `z₀` the frame `(frame₁, frame₂, nrm)` is defined (orthonormal by `frame_orthonormal`),
`C^∞` (`contDiffAt_frame₁`, `contDiffAt_frame₂`), and Lipschitz: it moves by at most `L ‖z - z₀‖`.
Also `‖z + c‖ ≥ ‖z₀ + c‖ / 2` there. -/
theorem exists_frame_ball {c e₁ e₂ z₀ : E3} (hp : z₀ + c ≠ 0) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h1p : ⟪e₁, z₀ + c⟫ = 0) (h2p : ⟪e₂, z₀ + c⟫ = 0) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ z ∈ closedBall z₀ r,
      (z + c ≠ 0 ∧ perpTo (nrm c z) e₁ ≠ 0 ∧
        perpTo (frame₁ c e₁ z) (perpTo (nrm c z) e₂) ≠ 0) ∧
      ‖z₀ + c‖ / 2 ≤ ‖z + c‖ ∧ ‖frame₁ c e₁ z - e₁‖ ≤ L * ‖z - z₀‖ ∧
        ‖frame₂ c e₁ e₂ z - e₂‖ ≤ L * ‖z - z₀‖ ∧ ‖nrm c z - nrm c z₀‖ ≤ L * ‖z - z₀‖ := by
  obtain ⟨hf1, hf2⟩ := frame_base (c := c) he₁ he₂ h12 h1p h2p
  have hn1 : ⟪e₁, nrm c z₀⟫ = 0 := by rw [nrm, unit, inner_smul_right, h1p, mul_zero]
  have hn2 : ⟪e₂, nrm c z₀⟫ = 0 := by rw [nrm, unit, inner_smul_right, h2p, mul_zero]
  have hq1 : perpTo (nrm c z₀) e₁ = e₁ := perpTo_of_inner_eq_zero hn1
  have hq2 : perpTo (frame₁ c e₁ z₀) (perpTo (nrm c z₀) e₂) = e₂ := by
    rw [hf1, perpTo_of_inner_eq_zero hn2, perpTo_of_inner_eq_zero (by rw [real_inner_comm, h12])]
  have he₁0 : e₁ ≠ 0 := norm_ne_zero_iff.1 (by rw [he₁]; norm_num)
  have he₂0 : e₂ ≠ 0 := norm_ne_zero_iff.1 (by rw [he₂]; norm_num)
  have h₁ : perpTo (nrm c z₀) e₁ ≠ 0 := by rw [hq1]; exact he₁0
  have h₂ : perpTo (frame₁ c e₁ z₀) (perpTo (nrm c z₀) e₂) ≠ 0 := by rw [hq2]; exact he₂0
  -- the three non-vanishing conditions and the lower bound on `‖z + c‖` hold near `z₀`
  have c1 : ContinuousAt (fun z : E3 => perpTo (nrm c z) e₁) z₀ :=
    (contDiffAt_perpTo (n := 0) (contDiffAt_nrm hp) contDiffAt_const).continuousAt
  have c2 : ContinuousAt (fun z : E3 => perpTo (frame₁ c e₁ z) (perpTo (nrm c z) e₂)) z₀ :=
    (contDiffAt_perpTo (n := 0) (contDiffAt_frame₁ hp h₁)
      (contDiffAt_perpTo (contDiffAt_nrm hp) contDiffAt_const)).continuousAt
  have c0 : ContinuousAt (fun z : E3 => ‖z + c‖) z₀ := by fun_prop
  have hp0 : 0 < ‖z₀ + c‖ := norm_pos_iff.2 hp
  have E0 : ∀ᶠ z in 𝓝 z₀, ‖z₀ + c‖ / 2 < ‖z + c‖ := c0.eventually (lt_mem_nhds (by linarith))
  have E1 : ∀ᶠ z in 𝓝 z₀, perpTo (nrm c z) e₁ ≠ 0 := c1.eventually_ne h₁
  have E2 : ∀ᶠ z in 𝓝 z₀, perpTo (frame₁ c e₁ z) (perpTo (nrm c z) e₂) ≠ 0 := c2.eventually_ne h₂
  obtain ⟨K₁, t₁, ht₁, hK₁⟩ := (contDiffAt_frame₁ (n := 1) hp h₁).exists_lipschitzOnWith
  obtain ⟨K₂, t₂, ht₂, hK₂⟩ := (contDiffAt_frame₂ (n := 1) hp h₁ h₂).exists_lipschitzOnWith
  obtain ⟨K₃, t₃, ht₃, hK₃⟩ := (contDiffAt_nrm (n := 1) (c := c) hp).exists_lipschitzOnWith
  have hall : ∀ᶠ z in 𝓝 z₀, (‖z₀ + c‖ / 2 < ‖z + c‖ ∧ perpTo (nrm c z) e₁ ≠ 0 ∧
      perpTo (frame₁ c e₁ z) (perpTo (nrm c z) e₂) ≠ 0) ∧ z ∈ t₁ ∧ z ∈ t₂ ∧ z ∈ t₃ :=
    (E0.and (E1.and E2)).and ((show ∀ᶠ z in 𝓝 z₀, z ∈ t₁ from ht₁).and
      ((show ∀ᶠ z in 𝓝 z₀, z ∈ t₂ from ht₂).and (show ∀ᶠ z in 𝓝 z₀, z ∈ t₃ from ht₃)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hall
  set L : ℝ := max (K₁ : ℝ) (max (K₂ : ℝ) (K₃ : ℝ))
  have hL : 0 ≤ L := le_max_of_le_left K₁.2
  refine ⟨ε / 2, L, by linarith, hL, fun z hz => ?_⟩
  have hzb : z ∈ ball z₀ ε := by
    rw [mem_closedBall] at hz; rw [mem_ball]; linarith
  have hz0 : z₀ ∈ ball z₀ ε := mem_ball_self hε
  obtain ⟨⟨hlow, hz1, hz2⟩, hzt₁, hzt₂, hzt₃⟩ := hball hzb
  obtain ⟨-, h01, h02, h03⟩ := hball hz0
  have hpz : z + c ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by positivity) hlow)
  refine ⟨⟨hpz, hz1, hz2⟩, hlow.le, ?_, ?_, ?_⟩
  · have := hK₁.dist_le_mul z hzt₁ z₀ h01
    rw [dist_eq_norm, dist_eq_norm, hf1] at this
    exact this.trans (by gcongr; exact le_max_left _ _)
  · have := hK₂.dist_le_mul z hzt₂ z₀ h02
    rw [dist_eq_norm, dist_eq_norm, hf2] at this
    exact this.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · have := hK₃.dist_le_mul z hzt₃ z₀ h03
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

/-! ## Launches by angle and slope -/

/-- The Euclidean-unit launch at `z` with horizontal angle `θ` and slope `l`:
`√(1 - h l² / ‖z + c‖²) (cos θ frame₁ + sin θ frame₂) + (l √h / ‖z + c‖) nrm`. -/
def launchVec (h : ℝ) (c e₁ e₂ z : E3) (θ l : ℝ) : E3 :=
  √(1 - h * l ^ 2 / ‖z + c‖ ^ 2) • (Real.cos θ • frame₁ c e₁ z + Real.sin θ • frame₂ c e₁ e₂ z) +
    (l * √h / ‖z + c‖) • nrm c z

/-- The launch at `z₀` with zero slope: `cos θ e₁ + sin θ e₂`, independent of `h`. -/
def baseLaunch (e₁ e₂ : E3) (θ : ℝ) : E3 := Real.cos θ • e₁ + Real.sin θ • e₂

theorem eq_one_of_sq_eq_one {x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 = 1) : x = 1 := by nlinarith

theorem eq_norm_smul_nrm {c z : E3} (hp : z + c ≠ 0) : z + c = ‖z + c‖ • nrm c z := by
  rw [nrm, unit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hp), one_smul]

section Launch

variable {c e₁ e₂ z : E3} (hp : z + c ≠ 0) (h₁ : perpTo (nrm c z) e₁ ≠ 0)
  (h₂ : perpTo (frame₁ c e₁ z) (perpTo (nrm c z) e₂) ≠ 0)
include hp h₁ h₂

/-- The horizontal part is orthogonal to the normal and has norm one. -/
theorem horiz_props (θ : ℝ) :
    ⟪Real.cos θ • frame₁ c e₁ z + Real.sin θ • frame₂ c e₁ e₂ z, nrm c z⟫ = 0 ∧
      ‖Real.cos θ • frame₁ c e₁ z + Real.sin θ • frame₂ c e₁ e₂ z‖ = 1 := by
  obtain ⟨hn, hf₁, hf₂, h1n, h2n, h21⟩ := frame_orthonormal hp h₁ h₂
  refine ⟨by rw [inner_add_left, inner_smul_left, inner_smul_left, h1n, h2n]; simp, ?_⟩
  refine eq_one_of_sq_eq_one (norm_nonneg _) ?_
  rw [norm_add_sq_real, norm_smul, norm_smul,
    inner_smul_left, inner_smul_right, real_inner_comm, h21, hf₁, hf₂, Real.norm_eq_abs,
    Real.norm_eq_abs]
  simp only [conj_trivial, mul_zero, mul_one, sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- **The slope of the launch is `l`:** `⟪z + c, v⟫ = l √h`. -/
theorem inner_launchVec (h θ l : ℝ) : ⟪z + c, launchVec h c e₁ e₂ z θ l⟫ = l * √h := by
  obtain ⟨hn, -⟩ := frame_orthonormal hp h₁ h₂
  have hw := (horiz_props hp h₁ h₂ θ).1
  have hp0 : ‖z + c‖ ≠ 0 := norm_ne_zero_iff.2 hp
  rw [launchVec, inner_add_right, inner_smul_right, inner_smul_right, eq_norm_smul_nrm hp,
    inner_smul_left, inner_smul_left, real_inner_comm, hw, real_inner_self_eq_norm_sq, hn]
  simp only [conj_trivial]
  rw [norm_smul, norm_norm, hn]; field_simp; ring

theorem launchSlope_launchVec {h : ℝ} (hh : 0 < h) (θ l : ℝ) :
    launchSlope h c z (launchVec h c e₁ e₂ z θ l) = l := by
  rw [launchSlope, inner_launchVec hp h₁ h₂, mul_div_assoc, div_self (Real.sqrt_pos.2 hh).ne',
    mul_one]

/-- **The launch is a unit vector** when `h l² ≤ ‖z + c‖²`. -/
theorem norm_launchVec {h : ℝ} (hh : 0 ≤ h) (θ l : ℝ) (hl : h * l ^ 2 ≤ ‖z + c‖ ^ 2) :
    ‖launchVec h c e₁ e₂ z θ l‖ = 1 := by
  obtain ⟨hn, -⟩ := frame_orthonormal hp h₁ h₂
  obtain ⟨hw, hw1⟩ := horiz_props hp h₁ h₂ θ
  have hp0 : 0 < ‖z + c‖ := norm_pos_iff.2 hp
  have hx : 0 ≤ 1 - h * l ^ 2 / ‖z + c‖ ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hl
  refine eq_one_of_sq_eq_one (norm_nonneg _) ?_
  rw [launchVec, norm_add_sq_real, norm_smul, norm_smul,
    inner_smul_left, inner_smul_right, hw, hw1, hn, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [conj_trivial, mul_zero, mul_one, add_zero, mul_pow, sq_abs, Real.sq_sqrt hx,
    Real.sq_sqrt hh, div_pow]
  field_simp
  ring

/-- **The launch is close to the base launch.** If the frame vectors are within `a` of `e₁, e₂`
and `h l² ≤ ‖z + c‖²`, then
`‖v - (cos θ e₁ + sin θ e₂)‖ ≤ h l² / ‖z + c‖² + 2 a + |l| √h / ‖z + c‖`. -/
theorem norm_launchVec_sub_le {h a : ℝ} (hh : 0 ≤ h) (θ l : ℝ) (hl : h * l ^ 2 ≤ ‖z + c‖ ^ 2)
    (ha₁ : ‖frame₁ c e₁ z - e₁‖ ≤ a) (ha₂ : ‖frame₂ c e₁ e₂ z - e₂‖ ≤ a) :
    ‖launchVec h c e₁ e₂ z θ l - baseLaunch e₁ e₂ θ‖ ≤
      h * l ^ 2 / ‖z + c‖ ^ 2 + 2 * a + |l| * √h / ‖z + c‖ := by
  obtain ⟨hn, -⟩ := frame_orthonormal hp h₁ h₂
  obtain ⟨-, hw1⟩ := horiz_props hp h₁ h₂ θ
  have hp0 : 0 < ‖z + c‖ := norm_pos_iff.2 hp
  set x := h * l ^ 2 / ‖z + c‖ ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [div_le_one (by positivity)]; exact hl
  set w := Real.cos θ • frame₁ c e₁ z + Real.sin θ • frame₂ c e₁ e₂ z
  have hs : |√(1 - x) - 1| ≤ x := by
    have h1 : √(1 - x) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have h2 : 1 - x ≤ √(1 - x) :=
      (Real.le_sqrt (by linarith) (by linarith)).2 (by nlinarith)
    rw [abs_le]; constructor <;> linarith
  have e : launchVec h c e₁ e₂ z θ l - baseLaunch e₁ e₂ θ =
      (√(1 - x) - 1) • w + (Real.cos θ • (frame₁ c e₁ z - e₁) +
        Real.sin θ • (frame₂ c e₁ e₂ z - e₂)) + (l * √h / ‖z + c‖) • nrm c z := by
    simp only [launchVec, baseLaunch, w, x, sub_smul, one_smul, smul_sub]; abel
  rw [e]
  have hc : ‖Real.cos θ • (frame₁ c e₁ z - e₁) + Real.sin θ • (frame₂ c e₁ e₂ z - e₂)‖ ≤ 2 * a := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have := Real.abs_cos_le_one θ; have := Real.abs_sin_le_one θ
    have ha : 0 ≤ a := (norm_nonneg _).trans ha₁
    nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hc)) ?_)
  · rw [norm_smul, Real.norm_eq_abs, hw1, mul_one]; exact hs
  · rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg
      (Real.sqrt_nonneg h), abs_of_pos hp0]

end Launch

/-! ## The scaled curve -/

/-- The `h`-rescaled coordinates: axes frozen at the box centre `z₀` (`e₁, e₂` and the depth),
origin at the base point `z`. Tangential components along `e₁, e₂` over `√h`, the change of depth
over `h`. -/
def scaledCoord (h : ℝ) (c : E3) (ρ : ℝ) (e₁ e₂ z y : E3) : E3 :=
  !₂[⟪e₁, y - z⟫ / √h, ⟪e₂, y - z⟫ / √h, (depth c ρ y - depth c ρ z) / h]

/-- The frozen curve with bend `α`, horizontal angle `θ` and slope `l`:
`(τ cos θ, τ sin θ, l τ + α τ²)`. This is `bentCurve (fun _ => α) 1 (θ, l, τ)` of
`BasePointCutoffFrozenEllipticity3D` (identity frame matrix, Euclidean-unit launches). -/
def frozenCurve (α θ l τ : ℝ) : E3 := !₂[τ * Real.cos θ, τ * Real.sin θ, l * τ + α * τ ^ 2]

/-! ## Real-number estimates used for the curve -/

theorem sqrt_ge_self {h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) : h ≤ √h := by
  have h2 : √h ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
  calc h = √h * √h := (Real.mul_self_sqrt hh).symm
    _ ≤ √h * 1 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg h)
    _ = √h := mul_one _

/-- The three terms of `norm_launchVec_sub_le` are `O(√h (1 + M))`. -/
theorem launch_err_le {h l S M LF p₀ pz : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hM : 0 ≤ M)
    (hLF : 0 ≤ LF) (hp₀ : 0 < p₀) (hlow : p₀ / 2 ≤ pz) (hlS : |l| ≤ S) :
    h * l ^ 2 / pz ^ 2 + 2 * (LF * (M * √h)) + |l| * √h / pz ≤
      √h * ((4 * S ^ 2 / p₀ ^ 2 + 2 * LF + 2 * S / p₀) * (1 + M)) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hpz : 0 < pz := by linarith
  have hS0 : 0 ≤ S := (abs_nonneg l).trans hlS
  have hl2 : l ^ 2 ≤ S ^ 2 := by rw [← sq_abs l]; exact pow_le_pow_left₀ (abs_nonneg l) hlS 2
  have hsh := sqrt_ge_self hh.le h1
  have q1 : 1 / pz ^ 2 ≤ 4 / p₀ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have q2 : 1 / pz ≤ 2 / p₀ := by rw [div_le_div_iff₀ hpz hp₀]; linarith
  have e1 : h * l ^ 2 / pz ^ 2 ≤ √h * (4 * S ^ 2 / p₀ ^ 2) := by
    calc h * l ^ 2 / pz ^ 2 = h * l ^ 2 * (1 / pz ^ 2) := by ring
      _ ≤ √h * S ^ 2 * (4 / p₀ ^ 2) := by gcongr
      _ = _ := by ring
  have e3 : |l| * √h / pz ≤ √h * (2 * S / p₀) := by
    calc |l| * √h / pz = |l| * √h * (1 / pz) := by ring
      _ ≤ S * √h * (2 / p₀) := by gcongr
      _ = _ := by ring
  have h4 : 0 ≤ 4 * S ^ 2 / p₀ ^ 2 := by positivity
  have h5 : 0 ≤ 2 * S / p₀ := by positivity
  have e4 : √h * (4 * S ^ 2 / p₀ ^ 2) + 2 * (LF * (M * √h)) + √h * (2 * S / p₀) ≤
      √h * ((4 * S ^ 2 / p₀ ^ 2 + 2 * LF + 2 * S / p₀) * (1 + M)) := by
    have : 4 * S ^ 2 / p₀ ^ 2 + 2 * LF * M + 2 * S / p₀ ≤
        (4 * S ^ 2 / p₀ ^ 2 + 2 * LF + 2 * S / p₀) * (1 + M) := by
      nlinarith [mul_nonneg h4 hM, mul_nonneg h5 hM, mul_nonneg hLF hM]
    nlinarith [mul_le_mul_of_nonneg_left this hs.le]
  linarith

/-- The tangential coordinate along a unit vector `e`, for a curve in Taylor form. -/
theorem tangential_le {e z v v₀ G : E3} {h τ a Kv B N : ℝ} (hh : 0 < h) (he : ‖e‖ = 1)
    (hea : ⟪e, v₀⟫ = a) (hvv : ‖v - v₀‖ ≤ √h * Kv) (hG : ‖G‖ ≤ B) (hKv : Kv ≤ N) (hB : B ≤ N)
    (hN : 0 ≤ N) :
    |⟪e, (z + (√h * τ) • v + (√h * τ) ^ 2 • G) - z⟫ / √h - τ * a| ≤
      √h * (N * (|τ| + τ ^ 2 + |τ| ^ 3)) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have e0 : ⟪e, (z + (√h * τ) • v + (√h * τ) ^ 2 • G) - z⟫ / √h - τ * a =
      τ * ⟪e, v - v₀⟫ + √h * (τ ^ 2 * ⟪e, G⟫) := by
    rw [add_assoc, add_sub_cancel_left, inner_add_right, inner_smul_right, inner_smul_right,
      inner_sub_right, hea]
    field_simp; ring
  rw [e0]
  have i1 : |⟪e, v - v₀⟫| ≤ ‖v - v₀‖ := by
    have := abs_real_inner_le_norm e (v - v₀); rwa [he, one_mul] at this
  have i2 : |⟪e, G⟫| ≤ B := by
    have := abs_real_inner_le_norm e G; rw [he, one_mul] at this; exact this.trans hG
  have hτ0 : 0 ≤ |τ| := abs_nonneg τ
  have t1 : |τ * ⟪e, v - v₀⟫| ≤ √h * (N * |τ|) := by
    rw [abs_mul]
    calc |τ| * |⟪e, v - v₀⟫| ≤ |τ| * (√h * Kv) := by gcongr; exact i1.trans hvv
      _ ≤ |τ| * (√h * N) := by gcongr
      _ = _ := by ring
  have t2 : |√h * (τ ^ 2 * ⟪e, G⟫)| ≤ √h * (N * τ ^ 2) := by
    rw [abs_mul, abs_of_pos hs, abs_mul, abs_of_nonneg (sq_nonneg τ)]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    calc τ ^ 2 * |⟪e, G⟫| ≤ τ ^ 2 * B := by gcongr
      _ ≤ N * τ ^ 2 := by nlinarith [sq_nonneg τ]
  have t3 : 0 ≤ √h * (N * |τ| ^ 3) := by positivity
  calc _ ≤ |τ * ⟪e, v - v₀⟫| + |√h * (τ ^ 2 * ⟪e, G⟫)| := abs_add_le _ _
    _ ≤ √h * (N * |τ|) + √h * (N * τ ^ 2) + √h * (N * |τ| ^ 3) := by linarith
    _ = _ := by ring

/-- The constant bookkeeping of `exists_scaled_curve_bound`. -/
theorem const_le {Kv B Kph La M : ℝ} (hKv : 0 ≤ Kv) (hB : 0 ≤ B) (hKph : 0 ≤ Kph) (hLa : 0 ≤ La)
    (hM : 0 ≤ M) :
    Kv * (1 + M) ≤ (Kv + B + Kph + La * (1 + Kv)) * (1 + M) ∧
      B ≤ (Kv + B + Kph + La * (1 + Kv)) * (1 + M) ∧
      Kph ≤ (Kv + B + Kph + La * (1 + Kv)) * (1 + M) ∧
      La * (M + Kv * (1 + M)) ≤ (Kv + B + Kph + La * (1 + Kv)) * (1 + M) := by
  have hK : 0 ≤ Kv + B + Kph + La * (1 + Kv) := by positivity
  have h1 : Kv + B + Kph + La * (1 + Kv) ≤ (Kv + B + Kph + La * (1 + Kv)) * (1 + M) :=
    le_mul_of_one_le_right hK (by linarith)
  refine ⟨?_, by nlinarith [mul_nonneg hLa hKv], by nlinarith [mul_nonneg hLa hKv], ?_⟩
  · have : Kv ≤ Kv + B + Kph + La * (1 + Kv) := by nlinarith [mul_nonneg hLa hKv]
    exact mul_le_mul_of_nonneg_right this (by linarith)
  · have : La * (M + Kv * (1 + M)) ≤ La * (1 + Kv) * (1 + M) := by
      nlinarith [mul_nonneg hLa hKv]
    have h2 : La * (1 + Kv) ≤ Kv + B + Kph + La * (1 + Kv) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ 1 + M)]

theorem scaledCoord_two (h : ℝ) (c : E3) (ρ : ℝ) (e₁ e₂ z y : E3) :
    scaledCoord h c ρ e₁ e₂ z y 2 = (depth c ρ y - depth c ρ z) / h := by simp [scaledCoord]

theorem frozenCurve_two (α θ l τ : ℝ) : frozenCurve α θ l τ 2 = l * τ + α * τ ^ 2 := by
  simp [frozenCurve]

section Geodesic

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

namespace IsGeodesicFamily

variable (hF : IsGeodesicFamily g W C S δ T φ P)
include hF

/-- The bend is Lipschitz on any convex compact set of launches inside `P`. -/
theorem exists_bend_lipschitzOn (c : E3) {K : Set (E3 × E3)} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKP : K ⊆ P) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ K, ∀ q' ∈ K,
      |bend c q.1 q.2 (geodesicG g φ q 0) - bend c q'.1 q'.2 (geodesicG g φ q' 0)| ≤
        L * ‖q - q'‖ := by
  set α : E3 × E3 → ℝ := fun q => bend c q.1 q.2 (geodesicG g φ q 0)
  have hα := (CurvedHScalePhasePerturbation3D.IsGeodesicFamily.contDiffOn_bend hF) c
  have hdc : ContinuousOn (fun q => fderiv ℝ α q) P :=
    hα.continuousOn_fderiv_of_isOpen hF.isOpen_P le_rfl
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn (hdc.mono hKP)
  refine ⟨max L₀ 0, le_max_right _ _, fun q hq q' hq' => ?_⟩
  have hd : ∀ x ∈ K, HasFDerivWithinAt α (fderiv ℝ α x) K x :=
    fun x hx => ((hα.differentiableOn (by norm_num)).differentiableAt
      (hF.isOpen_P.mem_nhds (hKP hx))).hasFDerivAt.hasFDerivWithinAt
  have hb : ∀ x ∈ K, ‖fderiv ℝ α x‖ ≤ max L₀ 0 :=
    fun x hx => (hL₀ x hx).trans (le_max_left _ _)
  have := hKc.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb hq' hq
  simpa [α, Real.norm_eq_abs] using this

/-- The frozen bend at the box centre in direction `θ`: `α(z₀, cos θ e₁ + sin θ e₂)`. -/
def frozenBend (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (φ : E3 × E3 → ℝ → E3 × E3) (c e₁ e₂ z₀ : E3)
    (θ : ℝ) : ℝ :=
  bend c z₀ (baseLaunch e₁ e₂ θ) (geodesicG g φ (z₀, baseLaunch e₁ e₂ θ) 0)

/-- **The `h`-rescaled curved geodesic is the frozen curve plus `√h E`.** Fix a box centre `z₀`
with `z₀ + c ≠ 0`, an orthonormal pair `e₁, e₂ ⟂ z₀ + c`, and launches with base point within
`r₀` of `z₀` and speed at most `2` inside `P`. Then there are `r > 0` and `K ≥ 0` such that for all
`0 < h ≤ r`, base points `‖z - z₀‖ ≤ M √h ≤ r`, slopes `|l| ≤ S` and times `√h |τ| ≤ t₁`, every
coordinate of `γ_h(τ)` (the geodesic from `z` with launch `launchVec h c e₁ e₂ z θ l`, in
`scaledCoord`) is within `√h K (1 + M)(|τ| + τ² + |τ|³)` of `frozenCurve (frozenBend ..) θ l τ`. -/
theorem exists_scaled_curve_bound (c : E3) (ρ : ℝ) {z₀ e₁ e₂ : E3} (hp : z₀ + c ≠ 0)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (h1p : ⟪e₁, z₀ + c⟫ = 0)
    (h2p : ⟪e₂, z₀ + c⟫ = 0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hQP : closedBall z₀ r₀ ×ˢ closedBall (0 : E3) 2 ⊆ P) (S : ℝ) {t₁ : ℝ} (ht₁ : t₁ < T) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ (M h : ℝ) (z : E3) (θ l τ : ℝ), 0 < h → h ≤ r →
      ‖z - z₀‖ ≤ M * √h → M * √h ≤ r → |l| ≤ S → √h * |τ| ≤ t₁ → ∀ i : Fin 3,
        |scaledCoord h c ρ e₁ e₂ z (φ (z, launchVec h c e₁ e₂ z θ l) (√h * τ)).1 i -
            frozenCurve (frozenBend g φ c e₁ e₂ z₀ θ) θ l τ i| ≤
          √h * (K * (1 + M) * (|τ| + τ ^ 2 + |τ| ^ 3)) := by
  have hQ : IsCompact (closedBall z₀ r₀ ×ˢ closedBall (0 : E3) 2) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hQc : Convex ℝ (closedBall z₀ r₀ ×ˢ closedBall (0 : E3) 2) :=
    (convex_closedBall _ _).prod (convex_closedBall _ _)
  obtain ⟨r₁, LF, hr₁, hLF, hfr⟩ := exists_frame_ball (c := c) hp he₁ he₂ h12 h1p h2p
  obtain ⟨LG, B, hLG, hB, hG⟩ :=
    (CurvedHScalePhasePerturbation3D.IsGeodesicFamily.exists_G_bounds hF) hQ hQP ht₁
  obtain ⟨Kph, hKph, hph⟩ :=
    (CurvedHScalePhasePerturbation3D.IsGeodesicFamily.exists_scaled_phase_bound hF) c ρ hQ hQP ht₁
  obtain ⟨La, hLa, hlip⟩ := (IsGeodesicFamily.exists_bend_lipschitzOn hF) c hQ hQc hQP
  have hp₀ : 0 < ‖z₀ + c‖ := norm_pos_iff.2 hp
  obtain ⟨Kv, hKvdef⟩ : ∃ Kv, Kv = 4 * S ^ 2 / ‖z₀ + c‖ ^ 2 + 2 * LF + 2 * S / ‖z₀ + c‖ := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = min r₀ (min r₁ (min 1 (‖z₀ + c‖ ^ 2 / (4 * (S ^ 2 + 1))))) :=
    ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; positivity
  have hrr₀ : r ≤ r₀ := hrdef ▸ min_le_left _ _
  have hrr₁ : r ≤ r₁ := hrdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := hrdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrS : r ≤ ‖z₀ + c‖ ^ 2 / (4 * (S ^ 2 + 1)) :=
    hrdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- `S ≥ 0` is only needed when some slope exists; we use `max S 0` in the constant
  refine ⟨r, max Kv 0 + B + Kph + La * (1 + max Kv 0), hr, by positivity, ?_⟩
  intro M h z θ l τ hh hhr hzM hMr hlS hτ i
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hM : 0 ≤ M := by
    by_contra hM
    have := mul_neg_of_neg_of_pos (lt_of_not_ge hM) hs; linarith [norm_nonneg (z - z₀)]
  have hS0 : 0 ≤ S := (abs_nonneg l).trans hlS
  have hKv : 0 ≤ Kv := by rw [hKvdef]; positivity
  rw [max_eq_left hKv]
  have hzr : ‖z - z₀‖ ≤ r := hzM.trans hMr
  have hz₁ : z ∈ closedBall z₀ r₁ := by rw [mem_closedBall, dist_eq_norm]; linarith
  obtain ⟨⟨hpz, hz1, hz2⟩, hlow, hf1, hf2, -⟩ := hfr z hz₁
  have hl2 : l ^ 2 ≤ S ^ 2 := by rw [← sq_abs l]; exact pow_le_pow_left₀ (abs_nonneg l) hlS 2
  have hlz : h * l ^ 2 ≤ ‖z + c‖ ^ 2 := by
    have h4 : 0 < 4 * (S ^ 2 + 1) := by positivity
    have ha : h * (4 * (S ^ 2 + 1)) ≤ ‖z₀ + c‖ ^ 2 := (le_div_iff₀ h4).1 (hhr.trans hrS)
    have hb : (‖z₀ + c‖ / 2) ^ 2 ≤ ‖z + c‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
    have hc : h * l ^ 2 ≤ h * (S ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hh.le
    calc h * l ^ 2 ≤ h * (S ^ 2 + 1) := hc
      _ = h * (4 * (S ^ 2 + 1)) / 4 := by ring
      _ ≤ ‖z₀ + c‖ ^ 2 / 4 := by gcongr
      _ = (‖z₀ + c‖ / 2) ^ 2 := by ring
      _ ≤ _ := hb
  have hv1 : ‖launchVec h c e₁ e₂ z θ l‖ = 1 := norm_launchVec hpz hz1 hz2 hh.le θ l hlz
  have hv01 : ‖baseLaunch e₁ e₂ θ‖ = 1 := by
    obtain ⟨hb1, hb2⟩ := frame_base (c := c) he₁ he₂ h12 h1p h2p
    obtain ⟨⟨hp0', h01, h02⟩, -⟩ := hfr z₀ (mem_closedBall_self hr₁.le)
    have := (horiz_props hp0' h01 h02 θ).2
    rwa [hb1, hb2] at this
  have hq : (z, launchVec h c e₁ e₂ z θ l) ∈ closedBall z₀ r₀ ×ˢ closedBall (0 : E3) 2 :=
    ⟨by rw [mem_closedBall, dist_eq_norm]; linarith,
      by rw [mem_closedBall, dist_zero_right, hv1]; norm_num⟩
  have hq₀ : (z₀, baseLaunch e₁ e₂ θ) ∈ closedBall z₀ r₀ ×ˢ closedBall (0 : E3) 2 :=
    ⟨mem_closedBall_self hr₀.le, by rw [mem_closedBall, dist_zero_right, hv01]; norm_num⟩
  have hvv : ‖launchVec h c e₁ e₂ z θ l - baseLaunch e₁ e₂ θ‖ ≤ √h * (Kv * (1 + M)) := by
    have hb := norm_launchVec_sub_le hpz hz1 hz2 hh.le θ l hlz
      (hf1.trans (mul_le_mul_of_nonneg_left hzM hLF))
      (hf2.trans (mul_le_mul_of_nonneg_left hzM hLF))
    rw [hKvdef]
    exact hb.trans (launch_err_le hh (hhr.trans hr1) hM hLF hp₀ hlow hlS)
  have htI : √h * τ ∈ Icc (-t₁) t₁ := by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos hs]; exact hτ
  have htT : √h * τ ∈ Ioo (-T) T := ⟨by linarith [htI.1], by linarith [htI.2]⟩
  have htay := geodesic_taylor hF.isOpen_W hF.contDiffOn_g hF.coercive hF.isCompact_C hF.C_subset
    hF.δ_pos hF.ball_subset hF.isOpen_P hF.init hF.deriv hF.mem (hQP hq) htT
  obtain ⟨-, hGB⟩ := hG _ hq _ htI
  obtain ⟨hN, hNB, hK1, hK2⟩ := const_le hKv hB hKph hLa hM
  have hN0 : 0 ≤ (Kv + B + Kph + La * (1 + Kv)) * (1 + M) := by positivity
  have hv0e1 : ⟪e₁, baseLaunch e₁ e₂ θ⟫ = Real.cos θ := by
    simp only [baseLaunch, inner_add_right, inner_smul_right, h12, real_inner_self_eq_norm_sq,
      he₁]; ring
  have hv0e2 : ⟪e₂, baseLaunch e₁ e₂ θ⟫ = Real.sin θ := by
    simp only [baseLaunch, inner_add_right, inner_smul_right, real_inner_comm e₁ e₂, h12,
      real_inner_self_eq_norm_sq, he₂]; ring
  have tg := fun (e : E3) (a : ℝ) (he : ‖e‖ = 1) (hea : ⟪e, baseLaunch e₁ e₂ θ⟫ = a) =>
    tangential_le (z := z) (τ := τ) hh he hea hvv hGB hN hNB hN0
  fin_cases i
  · have := tg e₁ _ he₁ hv0e1
    rw [htay]
    simp only [scaledCoord, frozenCurve, Fin.zero_eta]
    simpa [mul_comm, mul_assoc] using this
  · have := tg e₂ _ he₂ hv0e2
    rw [htay]
    simp only [scaledCoord, frozenCurve, Fin.mk_one]
    simpa [mul_comm, mul_assoc] using this
  · have h3 := hph _ hq h hh τ hτ
    rw [launchSlope_launchVec hpz hz1 hz2 hh θ l] at h3
    have hb : |bend c z (launchVec h c e₁ e₂ z θ l)
        (geodesicG g φ (z, launchVec h c e₁ e₂ z θ l) 0) - frozenBend g φ c e₁ e₂ z₀ θ| ≤
        La * ‖(z, launchVec h c e₁ e₂ z θ l) - (z₀, baseLaunch e₁ e₂ θ)‖ := hlip _ hq _ hq₀
    have hqq : ‖(z, launchVec h c e₁ e₂ z θ l) - (z₀, baseLaunch e₁ e₂ θ)‖ ≤
        ‖z - z₀‖ + ‖launchVec h c e₁ e₂ z θ l - baseLaunch e₁ e₂ θ‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hα : |bend c z (launchVec h c e₁ e₂ z θ l)
        (geodesicG g φ (z, launchVec h c e₁ e₂ z θ l) 0) - frozenBend g φ c e₁ e₂ z₀ θ| ≤
        √h * (La * (M + Kv * (1 + M))) := by
      refine hb.trans ((mul_le_mul_of_nonneg_left hqq hLa).trans ?_)
      have h5 := mul_le_mul_of_nonneg_left (add_le_add hzM hvv) hLa
      calc La * (‖z - z₀‖ + ‖launchVec h c e₁ e₂ z θ l - baseLaunch e₁ e₂ θ‖)
          ≤ La * (M * √h + √h * (Kv * (1 + M))) := h5
        _ = _ := by ring
    rw [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, scaledCoord_two, frozenCurve_two]
    set X := (depth c ρ (φ (z, launchVec h c e₁ e₂ z θ l) (√h * τ)).1 - depth c ρ z) / h
    set α := bend c z (launchVec h c e₁ e₂ z θ l) (geodesicG g φ (z, launchVec h c e₁ e₂ z θ l) 0)
    have e : X - (l * τ + frozenBend g φ c e₁ e₂ z₀ θ * τ ^ 2) =
        (X - (l * τ + α * τ ^ 2)) + (α - frozenBend g φ c e₁ e₂ z₀ θ) * τ ^ 2 := by ring
    rw [e]
    have hτ0 : 0 ≤ |τ| := abs_nonneg τ
    have t1 : |(α - frozenBend g φ c e₁ e₂ z₀ θ) * τ ^ 2| ≤
        √h * ((Kv + B + Kph + La * (1 + Kv)) * (1 + M) * τ ^ 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg τ)]
      calc _ ≤ √h * (La * (M + Kv * (1 + M))) * τ ^ 2 := by gcongr
        _ ≤ √h * ((Kv + B + Kph + La * (1 + Kv)) * (1 + M)) * τ ^ 2 := by gcongr
        _ = _ := by ring
    have t2 : Kph * √h * |τ| ^ 3 ≤ √h * ((Kv + B + Kph + La * (1 + Kv)) * (1 + M) * |τ| ^ 3) := by
      calc Kph * √h * |τ| ^ 3 = √h * (Kph * |τ| ^ 3) := by ring
        _ ≤ _ := by gcongr
    have t3 : 0 ≤ √h * ((Kv + B + Kph + La * (1 + Kv)) * (1 + M) * |τ|) := by positivity
    calc _ ≤ |X - (l * τ + α * τ ^ 2)| + |(α - frozenBend g φ c e₁ e₂ z₀ θ) * τ ^ 2| :=
          abs_add_le _ _
      _ ≤ √h * ((Kv + B + Kph + La * (1 + Kv)) * (1 + M) * |τ| ^ 3) +
          √h * ((Kv + B + Kph + La * (1 + Kv)) * (1 + M) * τ ^ 2) +
          √h * ((Kv + B + Kph + La * (1 + Kv)) * (1 + M) * |τ|) := by linarith
      _ = _ := by ring

end IsGeodesicFamily

end Geodesic

end MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D
