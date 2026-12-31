/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Pulling a kernel operator back to a scattering box (tensor rigidity, KernelToBox step 1)

The scattering box of `ScatBoxPartition3D` (rung 4a) at base `c = (x_j, y_j)` uses the coordinates
`X = (x - x_j) / x_j²`, `Y = (y - y_j) / x_j`. Here `boxMap t c Z = c + D_t Z` with
`D_t = diag(t², t, t)` (`t = x_j`) is the inverse chart, and

* `boxMap_eq`, `boxMap_injective`: the explicit map and its injectivity;
* `diagLin`, `det_diagLin`, `integral_comp_diagLin`: any diagonal `diag(d₀, d₁, d₂)` (the launch
  rescale `D(z)` in whichever chart `B1` uses), Jacobian `|d₀ d₁ d₂|`;
* `det_boxLin`: `det D_t = t⁴`;
* `integral_boxMap`: `∫ f (boxMap t c Z) dZ = (t⁴)⁻¹ ∫ f`;
* `integral_kernel_boxMap` (headline): for a kernel operator `N u (z) = ∫ K z y · u y dy`,
  `N u (boxMap t c Z) = ∫ t⁴ K (boxMap t c Z) (boxMap t c Y) · u (boxMap t c Y) dY`.
  So the box kernel is `k_j(Z, Y) = t⁴ K(boxMap Z, boxMap Y)`, the Jacobian `x_j⁴` of the ruling.
* `boxMap_sub`: `boxMap Z - boxMap Y = D_t (Z - Y)`, the box distance of a pair.

## Scope

Only the change of variables. The tensor frame `V ⊗ V`, the `L2F` weight `x^{2r-4}`, the
comparison with the frozen kernel at the base point's own bend (NormalFreezeOwn) and the ray
bounds are later steps (`herglotz-d1/t3-scat-4f/kernel2box/PAPER_CHECK_K2B.md`).

No mathematical novelty is claimed. The route follows P. Stefanov, G. Uhlmann, A. Vasy,
*Inverting the local geodesic X-ray transform on tensors*, J. Anal. Math. 136 (2018).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.KernelToBox3D

open MeasureTheory

/-- The model space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The diagonal scale `(t², t, t)` of a box at height `t`. -/
def boxScale (t : ℝ) : Fin 3 → ℝ := ![t ^ 2, t, t]

/-- A diagonal linear map `diag(d₀, d₁, d₂)` (the launch rescale `D(z)` in any chart). -/
def diagLin (d : Fin 3 → ℝ) : E3 →ₗ[ℝ] E3 :=
  Matrix.toEuclideanLin (Matrix.diagonal d)

theorem diagLin_apply (d : Fin 3 → ℝ) (Z : E3) (i : Fin 3) : diagLin d Z i = d i * Z i := by
  simp [diagLin, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

theorem det_diagLin (d : Fin 3 → ℝ) : LinearMap.det (diagLin d) = d 0 * d 1 * d 2 := by
  rw [diagLin, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
    Matrix.det_diagonal, Fin.prod_univ_three]

/-- Change of variables for `diag(d)` with `d₀ d₁ d₂ ≠ 0`, for every `g`. -/
theorem integral_comp_diagLin {d : Fin 3 → ℝ} (hd : d 0 * d 1 * d 2 ≠ 0) (g : E3 → ℝ) :
    ∫ Z, g (diagLin d Z) = |d 0 * d 1 * d 2|⁻¹ * ∫ y, g y := by
  have hL : LinearMap.det (diagLin d) ≠ 0 := by rwa [det_diagLin]
  set e : E3 ≃L[ℝ] E3 :=
    (LinearMap.equivOfDetNeZero (diagLin d) hL).toContinuousLinearEquiv with he
  have hcoe : (e : E3 → E3) = diagLin d := rfl
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmap : Measure.map e volume = ENNReal.ofReal |(LinearMap.det (diagLin d))⁻¹| • volume := by
    rw [hcoe]; exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL
  calc ∫ Z, g (diagLin d Z) = ∫ Z, g (e Z) := rfl
    _ = ∫ y, g y ∂(Measure.map e volume) := (hme.integral_map g).symm
    _ = |d 0 * d 1 * d 2|⁻¹ * ∫ y, g y := by
      rw [hmap, integral_smul_measure, det_diagLin, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_inv, smul_eq_mul]

/-- The linear part `D_t = diag(t², t, t)` of the box chart's inverse. -/
def boxLin (t : ℝ) : E3 →ₗ[ℝ] E3 := diagLin (boxScale t)

/-- The inverse box chart `Z ↦ c + D_t Z`. -/
def boxMap (t : ℝ) (c : E3) (Z : E3) : E3 := c + boxLin t Z

theorem boxLin_apply (t : ℝ) (Z : E3) (i : Fin 3) : boxLin t Z i = boxScale t i * Z i :=
  diagLin_apply _ _ _

theorem boxMap_eq (t : ℝ) (c Z : E3) (i : Fin 3) :
    boxMap t c Z i = c i + boxScale t i * Z i := by
  simp [boxMap, boxLin_apply]

theorem det_boxLin (t : ℝ) : LinearMap.det (boxLin t) = t ^ 4 := by
  rw [boxLin, det_diagLin]
  simp [boxScale]
  ring

theorem det_boxLin_ne_zero {t : ℝ} (ht : t ≠ 0) : LinearMap.det (boxLin t) ≠ 0 := by
  rw [det_boxLin]; positivity

/-- Change of variables for a linear map with nonzero determinant, for every `g`. -/
theorem integral_comp_boxLin {t : ℝ} (ht : t ≠ 0) (g : E3 → ℝ) :
    ∫ Z, g (boxLin t Z) = (t ^ 4)⁻¹ * ∫ y, g y := by
  have hd : boxScale t 0 * boxScale t 1 * boxScale t 2 = t ^ 4 := by simp [boxScale]; ring
  rw [boxLin, integral_comp_diagLin (by rw [hd]; positivity), hd, abs_of_pos (by positivity)]

/-- `∫ f (boxMap t c Z) dZ = (t⁴)⁻¹ ∫ f`. -/
theorem integral_boxMap {t : ℝ} (ht : t ≠ 0) (c : E3) (f : E3 → ℝ) :
    ∫ Z, f (boxMap t c Z) = (t ^ 4)⁻¹ * ∫ y, f y := by
  have h := integral_comp_boxLin ht (fun w => f (c + w))
  rw [integral_add_left_eq_self (fun y => f y) c] at h
  exact h

/-- **Kernel pull-back (headline).** For `N u z = ∫ K z y · u y dy`, the box kernel is
`t⁴ K (boxMap Z) (boxMap Y)`, with no hypothesis on `K` or `u`. -/
theorem integral_kernel_boxMap {t : ℝ} (ht : t ≠ 0) (c : E3) (K : E3 → E3 → ℝ) (u : E3 → ℝ)
    (Z : E3) :
    ∫ y, K (boxMap t c Z) y * u y =
      ∫ Y, t ^ 4 * K (boxMap t c Z) (boxMap t c Y) * u (boxMap t c Y) := by
  have h := integral_boxMap ht c (fun y => K (boxMap t c Z) y * u y)
  have h4 : (t ^ 4 : ℝ) ≠ 0 := by positivity
  simp_rw [mul_assoc, integral_const_mul, h]
  field_simp

/-- The difference of two box points is the box scale of the difference. -/
theorem boxMap_sub (t : ℝ) (c Y Z : E3) : boxMap t c Z - boxMap t c Y = boxLin t (Z - Y) := by
  simp [boxMap, map_sub]

/-! ## The `χ²` launch-point operator (23:05Z definition, SUPERSEDED)

`normalFnChiSq` is the 23:05Z candidate for `N`. Its frozen limit is NOT `frozenNormalKernel`
(stop note `herglotz-d1/t3-scat-4f/kernel2box/stop_k2b3/STOP_K2B3.md`); the ruled `N` is
`normalFn` at the end of this file (END_THEOREM_PLAN 00:15Z/00:25Z). Kept as an instance of
`normalFnW`. -/

/-- The launch-point operator with launch weight `χ(λ)²` (superseded; see `normalFn`).
`p` is the launch tensor `symPair (fam.vel z λ θ 0)`, `b` the curve transform `fam.BF F u z λ θ`. -/
def normalFnChiSq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (χ : ℝ → ℝ)
    (p : E3 → ℝ → ℝ → V) (b : E3 → ℝ → ℝ → ℂ) (z : E3) : V :=
  ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ l : ℝ, ((χ l ^ 2 : ℝ) * b z l θ : ℂ) • p z l θ

/-! ## The launch weight that freezes to `frozenNormalKernel` (K2B stop note, 12-31 19:40Z)

`frozenNormalKernel` (`ScatteringTensorFrozenKernel3D`) is the kernel of `I^* χ² I` with `I`
integrated over every base point. Read at the output point `y`, with `μ` the velocity there, it is
a launch-point operator whose launch weight is
`W(μ, θ) = chiMoment F S χ κ / (2κ) · exp(-F μ² / (2κ))`, `κ = κ(θ)` the bend, not `χ(μ)²`
(`herglotz-d1/t3-scat-4f/kernel2box/stop_k2b3/STOP_K2B3.md`). `normalFnW` takes the weight as a
function, so both candidates are instances. -/

/-- The launch-point normal operator with a general launch weight `W z λ θ`. -/
def normalFnW {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (W : E3 → ℝ → ℝ → ℝ)
    (p : E3 → ℝ → ℝ → V) (b : E3 → ℝ → ℝ → ℂ) (z : E3) : V :=
  ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ l : ℝ, ((W z l θ : ℝ) * b z l θ : ℂ) • p z l θ

/-- `normalFnChiSq` is `normalFnW` with the weight `χ(λ)²`. -/
theorem normalFnChiSq_eq_normalFnW {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (χ : ℝ → ℝ) (p : E3 → ℝ → ℝ → V) (b : E3 → ℝ → ℝ → ℂ) (z : E3) :
    normalFnChiSq χ p b z = normalFnW (fun _ l _ => χ l ^ 2) p b z := rfl

/-- `normalFnW` is linear in the transform: it vanishes when `B_F u` does (route (b), fact 1). -/
theorem normalFnW_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (W : E3 → ℝ → ℝ → ℝ) (p : E3 → ℝ → ℝ → V) (z : E3) :
    normalFnW W p (fun _ _ _ => 0) z = 0 := by
  simp [normalFnW]

/-- The `λ`-moment `∫_{-S}^{S} χ(λ)² e^{F λ² / (2κ)} dλ`; the same expression as
`ScatteringTensorFrozenKernel3D.chiMoment` (bridged by `rfl` where both are imported). -/
def launchMoment (F S : ℝ) (χ : ℝ → ℝ) (κ : ℝ) : ℝ :=
  ∫ lam in (-S)..S, χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ))

/-- **The own-bend launch weight** `W(μ) = launchMoment κ / (2κ) · e^{-F μ² / (2κ)}` at bend `κ`. -/
def ownBendWeight (F S : ℝ) (χ : ℝ → ℝ) (κ μ : ℝ) : ℝ :=
  launchMoment F S χ κ / (2 * κ) * Real.exp (-F * μ ^ 2 / (2 * κ))

theorem ownBendWeight_nonneg {F S κ : ℝ} (hS : 0 ≤ S) (hκ : 0 < κ) (χ : ℝ → ℝ) (μ : ℝ) :
    0 ≤ ownBendWeight F S χ κ μ := by
  have hm : 0 ≤ launchMoment F S χ κ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
  unfold ownBendWeight
  positivity

/-- The weight identity behind the stop note: after the base-point shift `s = (μ - λ)/(2κ)`, the
two exponentials of `I^* χ² I` give `e^{-F(μσ + κσ²)} · e^{F λ²/(2κ)} · e^{-F μ²/(2κ)}`. -/
theorem frozen_exponent_split {κ : ℝ} (hκ : κ ≠ 0) (F lam μ σ s : ℝ)
    (hs : s = (μ - lam) / (2 * κ)) :
    -F * ((lam * s + κ * s ^ 2) + (lam * (s + σ) + κ * (s + σ) ^ 2)) =
      -F * (μ * σ + κ * σ ^ 2) + F * lam ^ 2 / (2 * κ) + (-F * μ ^ 2 / (2 * κ)) := by
  subst hs
  field_simp
  ring

/-- On the sheet `σ = r > 0`, `μ = u - κ r`: the exponent of `frozenNormalKernel`. -/
theorem frozen_exponent_sheet {κ : ℝ} (hκ : κ ≠ 0) (F u r : ℝ) :
    -F * ((u - κ * r) * r + κ * r ^ 2) + (-F * (u - κ * r) ^ 2 / (2 * κ)) =
      -F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2) := by
  field_simp
  ring

/-! ## Locality cutoff (B′, REVIEW_RULING_GAUSS_W)

The Gaussian `ownBendWeight` is positive for every launch, and a launch with `μ² > 4κ/x(z)` dips
below `x = 0`, where the region-cut transform no longer equals the full one. `ownBendWeightCut`
multiplies by `ζ(x μ² / (4κ))`, with `ζ = 1` on `[0, 1/2]` and `ζ = 0` on `[3/4, ∞)` (the margin
below the model parabola's `1` covers the bend varying along true curves, REVIEW_1730 W2): steep
launches get weight `0` (`ownBendWeightCut_eq_zero`), and shallow ones keep the Gaussian
(`ownBendWeightCut_eq_of_shallow`), so the frozen limit `x → 0` is unchanged. -/

/-- The own-bend Gaussian weight times the locality cutoff `ζ(x μ² / (4κ))`, at height `x`. -/
def ownBendWeightCut (F S : ℝ) (χ ζ : ℝ → ℝ) (x κ μ : ℝ) : ℝ :=
  ownBendWeight F S χ κ μ * ζ (x * μ ^ 2 / (4 * κ))

/-- Steep launches (`x μ² ≥ 3κ`) carry no weight. -/
theorem ownBendWeightCut_eq_zero {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0)
    {x κ μ : ℝ} (hκ : 0 < κ) (hsteep : 3 * κ ≤ x * μ ^ 2) :
    ownBendWeightCut F S χ ζ x κ μ = 0 := by
  have h1 : 3 / 4 ≤ x * μ ^ 2 / (4 * κ) := by rw [le_div_iff₀ (by positivity)]; linarith
  simp [ownBendWeightCut, hζ _ h1]

/-- Shallow launches (`x μ² ≤ 2κ`, `x ≥ 0`) keep the Gaussian weight exactly. -/
theorem ownBendWeightCut_eq_of_shallow {F S : ℝ} {χ ζ : ℝ → ℝ}
    (hζ : ∀ t, 0 ≤ t → t ≤ 1 / 2 → ζ t = 1) {x κ μ : ℝ} (hx : 0 ≤ x) (hκ : 0 < κ)
    (hshallow : x * μ ^ 2 ≤ 2 * κ) :
    ownBendWeightCut F S χ ζ x κ μ = ownBendWeight F S χ κ μ := by
  have h0 : 0 ≤ x * μ ^ 2 / (4 * κ) := by positivity
  have h1 : x * μ ^ 2 / (4 * κ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  simp [ownBendWeightCut, hζ _ h0 h1]

/-- At height `0` (the frozen model) the cut weight is the Gaussian weight, if `ζ 0 = 1`. -/
theorem ownBendWeightCut_zero_height {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ0 : ζ 0 = 1) (κ μ : ℝ) :
    ownBendWeightCut F S χ ζ 0 κ μ = ownBendWeight F S χ κ μ := by
  simp [ownBendWeightCut, hζ0]

theorem ownBendWeightCut_nonneg {F S κ : ℝ} (hS : 0 ≤ S) (hκ : 0 < κ) (χ : ℝ → ℝ) {ζ : ℝ → ℝ}
    (hζ : ∀ t, 0 ≤ ζ t) (x μ : ℝ) : 0 ≤ ownBendWeightCut F S χ ζ x κ μ :=
  mul_nonneg (ownBendWeight_nonneg hS hκ χ μ) (hζ _)

/-- **Planted control for the cut (weight level).** At a steep launch (`x μ² ≥ 3κ`) the plain
Gaussian weight is strictly positive, so it leaks below `x = 0`, while the cut weight is `0`. -/
theorem steep_launch_leak_control {F S : ℝ} {χ ζ : ℝ → ℝ} (hζ : ∀ t, 3 / 4 ≤ t → ζ t = 0)
    {x κ μ : ℝ} (hκ : 0 < κ) (hm : 0 < launchMoment F S χ κ) (hsteep : 3 * κ ≤ x * μ ^ 2) :
    0 < ownBendWeight F S χ κ μ ∧ ownBendWeightCut F S χ ζ x κ μ = 0 := by
  refine ⟨?_, ownBendWeightCut_eq_zero hζ hκ hsteep⟩
  unfold ownBendWeight
  positivity

/-! ## The ruled true normal operator `N` (END_THEOREM_PLAN 00:15Z/00:25Z) -/

/-- The sphere-form factor `(1 + λ²)^{3/2}`. `N` below is stated for the MODEL launch velocity
`(λ, cos θ, sin θ)` in the scattering frame frozen at `z` (END_THEOREM_PLAN 00:50Z, REVIEW_1730 W1):
then its frozen limit is `frozenNormalKernel` exactly. If `p, b` come instead from a family with
UNIT launch velocity `(λ, cos θ, sin θ)/√(1 + λ²)` (5d's `Launch` as of #1716 @ 8e5dc74509d), then
`p · b` carries `(1 + λ²)^{-3/2}` and the weight must be multiplied by this factor. -/
def sphereFormFactor (l : ℝ) : ℝ := Real.sqrt (1 + l ^ 2) ^ 3

/-- **The true normal operator `N`, read at the launch base point `z`**, for the family launched
with the MODEL frame velocity `(λ, cos θ, sin θ)` (`p = symPair (fam.vel z λ θ 0)`,
`b = fam.BF F u z λ θ` the two-sided transform in that parametrisation):
`N u (z) = ∫_{-π}^{π} ∫_ℝ W′(z, λ, θ) · b(z, λ, θ) · p(z, λ, θ) dλ dθ`, with the own-bend cut weight
`W′ = launchMoment F S χ κ_z(θ) / (2κ_z(θ)) · e^{-F λ²/(2κ_z(θ))} · ζ(x(z) λ² / (4κ_z(θ)))`.
Here `xf z` is the height `x(z)` and `κ z θ` the bend at `z` in direction `θ`. -/
def normalFn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (F S : ℝ) (χ ζ : ℝ → ℝ)
    (xf : E3 → ℝ) (κ : E3 → ℝ → ℝ) (p : E3 → ℝ → ℝ → V) (b : E3 → ℝ → ℝ → ℂ) (z : E3) : V :=
  normalFnW (fun z l θ => ownBendWeightCut F S χ ζ (xf z) (κ z θ) l) p b z

/-- The sphere-form factor exactly undoes the unit-speed normalisation: with `v = (λ, ω)`,
`|v| = √(1+λ²)`, `p_unit = p_model / |v|²` and `b_unit = b_model / |v|`. -/
theorem sphereFormFactor_mul (l : ℝ) :
    sphereFormFactor l * ((Real.sqrt (1 + l ^ 2))⁻¹ ^ 2 * (Real.sqrt (1 + l ^ 2))⁻¹) = 1 := by
  have h : 0 < Real.sqrt (1 + l ^ 2) := Real.sqrt_pos.2 (by positivity)
  unfold sphereFormFactor
  field_simp

/-- `N` is linear in the transform: it vanishes when `B_F u` does (route (b), fact 1). -/
theorem normalFn_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (F S : ℝ)
    (χ ζ : ℝ → ℝ) (xf : E3 → ℝ) (κ : E3 → ℝ → ℝ) (p : E3 → ℝ → ℝ → V) (z : E3) :
    normalFn F S χ ζ xf κ p (fun _ _ _ => 0) z = 0 :=
  normalFnW_zero _ p z

end MathlibExt.Analysis.Scattering.KernelToBox3D
