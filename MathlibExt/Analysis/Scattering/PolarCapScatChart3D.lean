/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D
public import MathlibExt.Analysis.Scattering.ThinCapDefs3D
public import MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D

/-!
# The scattering chart of a lens cap (tensor rigidity, rung 3a′)

A `ScatChart` (`ScatTensorDefs3D`) for the lens cap of `UVLensCapArtificialBoundary3D`, so that
the gauge and collar rungs of the curved tensor-rigidity plan can run on that cap's geometry.

The chart lives in BOX coordinates `w = (w₀, y₁, y₂)`, like `ScatTensorDefs3D.modelChart`. For a
rotation `O`, the cap point `x₀ = r O e₀` (`norm_x₀`), `s₀ = (1 + d) r - η` and the polar radius
`ρ = s₀ e^{w₀}` about `-d x₀`,

  `Ψ w = -d x₀ + ρ · O(û(y))`,  `û(y) = (1, y₁, y₂) / √(1 + y₁² + y₂²)`,

with left inverse `Φ` (`Φ_Ψ`). The boundary defining function is `x = s₀ (e^{w₀} - 1) = ρ - s₀`.

## Main results

* `xc_eq`: `x w = ‖Ψ w + d x₀‖ - (1 + d) r + η`, the cap files' defining function;
  `Ψ_mem_lensCap_iff` (`Ψ w` in the lens cap iff `x > 0` and `‖Ψ w‖ ≤ r`) and `capDepth_Ψ`
  (`capDepth = x (x + 2 s₀) / 2`).
* `frame`: the scattering frame `V₀ = (x² / ρ) ∂_{w₀} = x² ∂_x`, `V_i = x ∂_{y_i}`. It is smooth on
  all of `ℝ³` and depends on `w₀` only; `exists_basis_frame`: it is a basis wherever `x ≠ 0`
  (`frame_eq_zero_of_xc_eq_zero`: it collapses at `x = 0`).
* `bracket_frame`: `[V_i, V_j] = Σ_k c k i j V_k` with the structure functions `structFun`:
  `[V₀, V_j] = x V_j` (`j = 1, 2`), `[V₁, V₂] = 0`. The frame is not holonomic.
* `pullMetric`: `g = Ψ^* G`. `fderiv_Ψ_injective` (from `Φ ∘ Ψ = id`) and `pullMetric_pos`: it is
  positive definite on ALL of `ℝ³` (`e^{w₀}` keeps `ρ > 0`), as `ScatChart.g_pos` requires.
* `chr`, `cov`: the coordinate Christoffel symbols and covariant derivative of a metric;
  `cov_sub_cov` (torsion-free) and `dg_eq_sum_chr` (metric-compatible): `chr` is the Levi-Civita
  connection.
* `Γp`, `cov_frame`: `∇_{V_i} V_j = Σ_k Γp k i j V_k`, with
  `Γp k i j = [k = j] a_i ∂_i a_j / a_j + (a_i a_j / a_k) Γ^k_{ij}` written without division by `x`
  (`coef`, `diagCoef`), so it is smooth up to and across `x = 0` (`contDiff_Γp`).
* `Γp_sub_Γp`: **torsion-free in frame form**, `Γ k i j - Γ k j i = c k i j`.
* `polarCapChart`: the `ScatChart` (any `SmoothMetric G`; `polarCapChartGood` for a `GoodMetric`),
  region `{x > 0, ‖Ψ w‖ < r + η₂}`, with `polarCapChart_basis`, `polarCapChart_cov`,
  `polarCapChart_torsion`, `polarCapChart_bracket`, `polarCapChart_metric_compat`.
* `witness_mem_region`: for `r = d = 1`, `η = η₂ = 1/10`, `O = id` and the Euclidean metric
  (`smoothMetric_euclid`), `(log (20/19), 0, 0)` is in the region (`x = 1/10`, `Ψ w = e₀`).

## Conventions and scope

* Everything is in box coordinates: the chart's `volume` is `dw`, and `g = Ψ^* G` is the metric
  of the cap files written in `w`. Tensors are pulled back by `Ψ`; nothing here pushes a statement
  back to `z`.
* `frameC2` is the bound that compactness in `w₀` gives (`exists_frame_bound`); it is not
  explicit. The region is not assumed bounded in `y`: the frame does not depend on `y`.
* `y` is the gnomonic chart of the half-sphere `⟪û, O e₀⟫ > 0`, not the spherical polar angles of
  the dispatch: polar angles about `x₀` are singular at the cap's centre, and `ScatChart` asks for
  a frame that is smooth everywhere. The scattering frame is the same up to the bounded change of
  variables in `y`.
* No geometric hypothesis of lemma 5b0′ (`s₀ ≥ 1`, `H_az`, `φ_Σ,max < π/2`) is used here; they
  enter in rung 5b part 3 (`CollarGeom`).

## References

No mathematical novelty is claimed. The chart is the polar chart of G. Uhlmann, A. Vasy,
*The inverse problem for the local geodesic ray transform*, Invent. Math. 205 (2016), 83–120
(arXiv:1210.2084), Section 3, and of P. Stefanov, G. Uhlmann, A. Vasy, *Inverting the local
geodesic X-ray transform on tensors*, J. Anal. Math. 136 (2018), 151–208.
-/

@[expose] public section

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace MathlibExt.Analysis.Scattering.PolarCapScatChart3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 ScatChart)

/-- The metrics of the lens-cap files. -/
abbrev Form3D := MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.Form3D

/-- The standard basis vector `e_i` of `ℝ³`. -/
def e (i : Fin 3) : E3 := EuclideanSpace.single i 1

lemma e_apply (i j : Fin 3) : e i j = if j = i then 1 else 0 := by
  simp [e, PiLp.single_apply]

/-! ## The polar map -/

section Polar

variable (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ)

/-- The radius `s₀ = (1 + d) r - η` of the artificial boundary (the level `x = 0`). -/
def s₀ : ℝ := (1 + d) * r - η

/-- The centre of the cap point `x₀ = r · O e₀` on the sphere `S_r`. -/
def x₀ : E3 := r • O (e 0)

/-- `(1, y₁, y₂)` for `w = (w₀, y₁, y₂)`. -/
def lift (w : E3) : E3 := e 0 + w 1 • e 1 + w 2 • e 2

/-- The gnomonic unit vector `(1, y₁, y₂) / √(1 + y₁² + y₂²)`; smooth on all of `ℝ²`. -/
def uhat (w : E3) : E3 := (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹ • lift w

/-- The polar radius `ρ = s₀ e^{w₀}` about the centre `-d x₀`. -/
def ρc (w : E3) : ℝ := s₀ r d η * rexp (w 0)

/-- The boundary defining function in box coordinates, `x = s₀ (e^{w₀} - 1) = ρ - s₀`. -/
def xc (w : E3) : ℝ := s₀ r d η * (rexp (w 0) - 1)

/-- The polar map `Ψ w = -d x₀ + ρ(w₀) O(û(y))`, from box coordinates to the coordinates of the
cap files. -/
def Ψ (w : E3) : E3 := -(d • x₀ O r) + ρc r d η w • O (uhat w)

/-- Its inverse on the half-space `⟪z + d x₀, O e₀⟫ > 0`. -/
def Φ (z : E3) : E3 :=
  let p := O.symm (z + d • x₀ O r)
  !₂[Real.log (‖p‖ / s₀ r d η), p 1 / p 0, p 2 / p 0]

variable {O r d η}

@[simp] lemma lift_apply_zero (w : E3) : lift w 0 = 1 := by simp [lift, e_apply]
@[simp] lemma lift_apply_one (w : E3) : lift w 1 = w 1 := by simp [lift, e_apply]
@[simp] lemma lift_apply_two (w : E3) : lift w 2 = w 2 := by simp [lift, e_apply]

lemma one_add_sq_pos (w : E3) : 0 < 1 + w 1 ^ 2 + w 2 ^ 2 := by positivity

lemma norm_lift_sq (w : E3) : ‖lift w‖ ^ 2 = 1 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp

lemma norm_lift (w : E3) : ‖lift w‖ = √(1 + w 1 ^ 2 + w 2 ^ 2) := by
  rw [← norm_lift_sq, Real.sqrt_sq (norm_nonneg _)]

lemma sqrt_one_add_pos (w : E3) : 0 < √(1 + w 1 ^ 2 + w 2 ^ 2) :=
  Real.sqrt_pos.2 (one_add_sq_pos w)

lemma norm_uhat (w : E3) : ‖uhat w‖ = 1 := by
  rw [uhat, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_lift]
  exact inv_mul_cancel₀ (sqrt_one_add_pos w).ne'

lemma uhat_apply (w : E3) (i : Fin 3) :
    uhat w i = (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹ * lift w i := by
  simp [uhat]

lemma ρc_pos (hs : 0 < s₀ r d η) (w : E3) : 0 < ρc r d η w := mul_pos hs (exp_pos _)

lemma ρc_eq (w : E3) : ρc r d η w = s₀ r d η + xc r d η w := by
  simp only [ρc, xc]; ring

lemma Ψ_add (w : E3) : Ψ O r d η w + d • x₀ O r = ρc r d η w • O (uhat w) := by
  simp [Ψ]

lemma norm_Ψ_add (hs : 0 < s₀ r d η) (w : E3) : ‖Ψ O r d η w + d • x₀ O r‖ = ρc r d η w := by
  rw [Ψ_add, norm_smul, O.norm_map, norm_uhat, mul_one, Real.norm_of_nonneg (ρc_pos hs w).le]

/-- `x` is the defining function of the cap files: `x = ‖z + d x₀‖ - (1 + d) r + η` at `z = Ψ w`. -/
theorem xc_eq (hs : 0 < s₀ r d η) (w : E3) :
    xc r d η w = ‖Ψ O r d η w + d • x₀ O r‖ - (1 + d) * r + η := by
  rw [norm_Ψ_add hs, ρc_eq]; simp only [s₀]; ring

lemma norm_x₀ (hr : 0 ≤ r) : ‖x₀ O r‖ = r := by
  simp [x₀, norm_smul, e, abs_of_nonneg hr]

theorem Φ_Ψ (hs : 0 < s₀ r d η) (w : E3) : Φ O r d η (Ψ O r d η w) = w := by
  have hp : O.symm (Ψ O r d η w + d • x₀ O r) = ρc r d η w • uhat w := by
    rw [Ψ_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
  have hn : ‖ρc r d η w • uhat w‖ = ρc r d η w := by
    rw [norm_smul, norm_uhat, mul_one, Real.norm_of_nonneg (ρc_pos hs w).le]
  have h0 : (ρc r d η w • uhat w) 0 ≠ 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul, uhat_apply, lift_apply_zero, mul_one]
    exact mul_ne_zero (ρc_pos hs w).ne' (inv_ne_zero (sqrt_one_add_pos w).ne')
  ext i
  fin_cases i
  · simp only [Φ, hp, hn]
    simp [ρc, mul_div_cancel_left₀ _ hs.ne']
  · simp only [Φ, hp]
    simp only [PiLp.smul_apply, smul_eq_mul, uhat_apply] at h0 ⊢
    simp only [lift_apply_one, lift_apply_zero, mul_one] at h0 ⊢
    change ρc r d η w * ((√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹ * w 1) /
      (ρc r d η w * (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹) = w 1
    rw [← mul_assoc, mul_div_cancel_left₀ _ h0]
  · simp only [Φ, hp]
    simp only [PiLp.smul_apply, smul_eq_mul, uhat_apply] at h0 ⊢
    simp only [lift_apply_two, lift_apply_zero, mul_one] at h0 ⊢
    change ρc r d η w * ((√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹ * w 2) /
      (ρc r d η w * (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹) = w 2
    rw [← mul_assoc, mul_div_cancel_left₀ _ h0]

/-- The image of the chart in the lens cap of `UVLensCapArtificialBoundary3D`: `Ψ w` is in the cap
iff `x > 0` and `‖Ψ w‖ ≤ r`. -/
theorem Ψ_mem_lensCap_iff (hs : 0 < s₀ r d η) (w : E3) :
    Ψ O r d η w ∈ UVLensCapArtificialBoundary3D.lensCap (x₀ O r) d r η ↔
      ‖Ψ O r d η w‖ ≤ r ∧ 0 < xc r d η w := by
  simp only [UVLensCapArtificialBoundary3D.lensCap, mem_ofPred_eq, xc_eq (O := O) hs]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The depth of the cap files is `x (x + 2 s₀) / 2` at `z = Ψ w`. -/
theorem capDepth_Ψ (hs : 0 < s₀ r d η) (w : E3) :
    UVLensCapArtificialBoundary3D.capDepth (x₀ O r) d r η (Ψ O r d η w) =
      xc r d η w * (xc r d η w + 2 * s₀ r d η) / 2 := by
  simp only [UVLensCapArtificialBoundary3D.capDepth, norm_Ψ_add hs, ρc_eq]
  simp only [s₀]; ring

end Polar

/-! ## Smoothness of the polar map -/

section Smooth

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η : ℝ}

lemma contDiff_coord {n : WithTop ℕ∞} (i : Fin 3) : ContDiff ℝ n fun w : E3 => w i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_exp0 {n : WithTop ℕ∞} : ContDiff ℝ n fun w : E3 => rexp (w 0) :=
  Real.contDiff_exp.comp (contDiff_coord 0)

lemma contDiff_xc {n : WithTop ℕ∞} : ContDiff ℝ n (xc r d η) :=
  contDiff_const.mul (contDiff_exp0.sub contDiff_const)

lemma contDiff_ρc {n : WithTop ℕ∞} : ContDiff ℝ n (ρc r d η) :=
  contDiff_const.mul contDiff_exp0

lemma contDiff_lift {n : WithTop ℕ∞} : ContDiff ℝ n lift :=
  (contDiff_const.add ((contDiff_coord 1).smul contDiff_const)).add
    ((contDiff_coord 2).smul contDiff_const)

lemma contDiff_uhat {n : WithTop ℕ∞} : ContDiff ℝ n uhat := by
  have hq : ContDiff ℝ n fun w : E3 => 1 + w 1 ^ 2 + w 2 ^ 2 :=
    (contDiff_const.add ((contDiff_coord 1).pow 2)).add ((contDiff_coord 2).pow 2)
  exact ((hq.sqrt fun w => (one_add_sq_pos w).ne').inv
    fun w => (sqrt_one_add_pos w).ne').smul contDiff_lift

lemma contDiff_Ψ {n : WithTop ℕ∞} : ContDiff ℝ n (Ψ O r d η) :=
  contDiff_const.add (contDiff_ρc.smul
    ((O.toContinuousLinearEquiv : E3 →L[ℝ] E3).contDiff.comp contDiff_uhat))

end Smooth

/-! ## The scattering frame -/

section Frame

variable (r d η : ℝ)

/-- The frame scales: `a₀ = x² / ρ` and `a₁ = a₂ = x`, so that the frame is
`(a₀ ∂_{w₀}, a₁ ∂_{y₁}, a₂ ∂_{y₂}) = (x² ∂_x, x ∂_{y₁}, x ∂_{y₂})` (`∂_x = ρ⁻¹ ∂_{w₀}`). -/
def scale (w : E3) (i : Fin 3) : ℝ :=
  if i = 0 then xc r d η w ^ 2 / ρc r d η w else xc r d η w

/-- The scattering frame `V_i = a_i e_i` in box coordinates. -/
def frame (w : E3) (i : Fin 3) : E3 := scale r d η w i • e i

/-- The structure functions of the frame: `[V₀, V_j] = x V_j` for `j = 1, 2`, `[V₁, V₂] = 0`. -/
def structFun (w : E3) (k i j : Fin 3) : ℝ :=
  if i = 0 ∧ j ≠ 0 ∧ k = j then xc r d η w
  else if j = 0 ∧ i ≠ 0 ∧ k = i then -xc r d η w else 0

/-- The derivative part of `∇_{V_i} V_j`: `a_i ∂_i a_j / a_j`. -/
def diagCoef (w : E3) (i j : Fin 3) : ℝ :=
  if i = 0 then (if j = 0 then 2 * xc r d η w - xc r d η w ^ 2 / ρc r d η w else xc r d η w)
  else 0

/-- The ratio `a_i a_j / a_k`, written without division by `x`. -/
def coef (w : E3) (k i j : Fin 3) : ℝ :=
  if k = 0 then
    (if i = 0 then (if j = 0 then xc r d η w ^ 2 / ρc r d η w else xc r d η w)
      else (if j = 0 then xc r d η w else ρc r d η w))
  else
    (if i = 0 then (if j = 0 then xc r d η w ^ 3 / ρc r d η w ^ 2 else xc r d η w ^ 2 / ρc r d η w)
      else (if j = 0 then xc r d η w ^ 2 / ρc r d η w else xc r d η w))

variable {r d η}

lemma coef_mul_scale (hs : 0 < s₀ r d η) (w : E3) (k i j : Fin 3) :
    coef r d η w k i j * scale r d η w k = scale r d η w i * scale r d η w j := by
  have hρ := (ρc_pos hs w).ne'
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [coef, scale] <;> field_simp

lemma coef_symm (w : E3) (k i j : Fin 3) : coef r d η w k i j = coef r d η w k j i := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [coef]

lemma contDiff_scale {n : WithTop ℕ∞} (hs : 0 < s₀ r d η) (i : Fin 3) :
    ContDiff ℝ n fun w => scale r d η w i := by
  by_cases hi : i = 0
  · simp only [scale, hi, ite_true]
    exact (contDiff_xc.pow 2).div contDiff_ρc fun w => (ρc_pos hs w).ne'
  · simp only [scale, hi, ite_false]; exact contDiff_xc

lemma contDiff_frame {n : WithTop ℕ∞} (hs : 0 < s₀ r d η) (i : Fin 3) :
    ContDiff ℝ n fun w => frame r d η w i :=
  (contDiff_scale hs i).smul contDiff_const

/-- A function of `w₀` alone differentiates along `v` by `v₀`. -/
lemma fderiv_comp_zero {f : ℝ → ℝ} {f' : ℝ} {w : E3} (hf : HasDerivAt f f' (w 0)) (v : E3) :
    fderiv ℝ (fun w : E3 => f (w 0)) w v = f' * v 0 := by
  have h := hf.hasFDerivAt.comp w (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  rw [show (fun w : E3 => f (w 0)) = f ∘ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) from rfl,
    h.fderiv]
  simp [mul_comm]

lemma hasDerivAt_xf (t : ℝ) :
    HasDerivAt (fun t => s₀ r d η * (rexp t - 1)) (s₀ r d η * rexp t) t := by
  simpa using ((Real.hasDerivAt_exp t).sub_const 1).const_mul (s₀ r d η)

lemma hasDerivAt_ρf (t : ℝ) : HasDerivAt (fun t => s₀ r d η * rexp t) (s₀ r d η * rexp t) t :=
  (Real.hasDerivAt_exp t).const_mul (s₀ r d η)

/-- `∂_{w₀} x = ρ`. -/
lemma fderiv_xc (w v : E3) : fderiv ℝ (xc r d η) w v = ρc r d η w * v 0 :=
  fderiv_comp_zero (f := fun t => s₀ r d η * (rexp t - 1)) (hasDerivAt_xf _) v

/-- The derivative of a frame scale: only `∂_{w₀}` acts, in the form
`(∂_v a_j) a₀ = diagCoef 0 j · a_j · v₀`. -/
lemma fderiv_scale (hs : 0 < s₀ r d η) (w v : E3) (j : Fin 3) :
    fderiv ℝ (fun w => scale r d η w j) w v * scale r d η w 0 =
      diagCoef r d η w 0 j * scale r d η w j * v 0 := by
  have hρ := (ρc_pos hs w).ne'
  by_cases hj : j = 0
  · subst hj
    have h := ((hasDerivAt_xf (r := r) (d := d) (η := η) (w 0)).pow 2).div
      (hasDerivAt_ρf (w 0)) (by simpa [ρc] using hρ)
    have h2 := fderiv_comp_zero h v
    simp only [Pi.div_apply, Pi.pow_apply] at h2
    simp only [scale, ite_true]
    rw [show (fun w : E3 => xc r d η w ^ 2 / ρc r d η w) =
      fun w : E3 => (s₀ r d η * (rexp (w 0) - 1)) ^ 2 / (s₀ r d η * rexp (w 0)) from rfl, h2]
    simp only [diagCoef, ite_true]
    simp only [xc, ρc] at hρ ⊢
    field_simp
    ring
  · simp only [scale, hj, ite_false, ite_true, diagCoef, fderiv_xc]
    field_simp

lemma fderiv_frame (hs : 0 < s₀ r d η) (w v : E3) (j : Fin 3) :
    fderiv ℝ (fun w => frame r d η w j) w v = fderiv ℝ (fun w => scale r d η w j) w v • e j := by
  have h := ((contDiff_scale (n := 1) hs j).differentiable one_ne_zero w).hasFDerivAt.smul_const
    (e j)
  rw [show (fun w => frame r d η w j) = fun w => scale r d η w j • e j from rfl, h.fderiv]
  simp

/-- `V_i(a_j) = a_i ∂_i a_j = diagCoef i j · a_j`. -/
lemma fderiv_scale_frame (hs : 0 < s₀ r d η) (w : E3) (i j : Fin 3) :
    fderiv ℝ (fun w => scale r d η w j) w (frame r d η w i) =
      diagCoef r d η w i j * scale r d η w j := by
  have hρ := (ρc_pos hs w).ne'
  by_cases hi : i = 0
  · subst hi
    have h := fderiv_scale hs w (e 0) j
    rw [show frame r d η w 0 = scale r d η w 0 • e 0 from rfl, map_smul, smul_eq_mul]
    simp only [e_apply, ite_true, mul_one] at h
    linarith [h, mul_comm (scale r d η w 0) (fderiv ℝ (fun w => scale r d η w j) w (e 0))]
  · -- `V_i` with `i ≠ 0` has no `w₀` component, and every scale depends on `w₀` only
    have hv : (frame r d η w i) 0 = 0 := by simp [frame, e_apply, Ne.symm hi]
    by_cases hz : scale r d η w 0 = 0
    · -- `x = 0`: every frame vector vanishes
      have hx0 : xc r d η w = 0 := by
        simp only [scale, ite_true] at hz
        rcases div_eq_zero_iff.1 hz with h | h
        · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
        · exact absurd h hρ
      simp [frame, scale, hi, hx0, diagCoef]
    · have h := fderiv_scale hs w (frame r d η w i) j
      rw [hv, mul_zero] at h
      simp only [diagCoef, hi, ite_false, zero_mul]
      exact (mul_eq_zero.1 h).resolve_right hz

end Frame

/-! ## Frame nondegeneracy -/

section Basis

variable {r d η : ℝ}

lemma scale_ne_zero (hs : 0 < s₀ r d η) {w : E3} (hx : xc r d η w ≠ 0) (i : Fin 3) :
    scale r d η w i ≠ 0 := by
  by_cases hi : i = 0
  · simp only [scale, hi, ite_true]
    exact div_ne_zero (pow_ne_zero 2 hx) (ρc_pos hs w).ne'
  · simpa [scale, hi] using hx

/-- **The frame is a basis wherever `x ≠ 0`** (in particular on the region `x > 0`). -/
theorem exists_basis_frame (hs : 0 < s₀ r d η) {w : E3} (hx : xc r d η w ≠ 0) :
    ∃ b : Module.Basis (Fin 3) ℝ E3, ⇑b = frame r d η w := by
  let u : Fin 3 → ℝˣ := fun i => Units.mk0 (scale r d η w i) (scale_ne_zero hs hx i)
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hB : ⇑B = e := by funext i; simp [B, e]
  have hfr : u • ⇑B = frame r d η w := by
    funext i; simp [u, hB, frame, Units.smul_def]
  refine ⟨Module.Basis.mk (v := frame r d η w) ?_ ?_, Module.Basis.coe_mk _ _⟩
  · rw [← hfr]; exact B.linearIndependent.units_smul u
  · rw [← hfr, Module.Basis.units_smul_span_eq_top B.span_eq]

/-- At `x = 0` the frame collapses: every `V_i` vanishes. -/
theorem frame_eq_zero_of_xc_eq_zero {w : E3} (hx : xc r d η w = 0) (i : Fin 3) :
    frame r d η w i = 0 := by
  by_cases hi : i = 0 <;> simp [frame, scale, hi, hx]

end Basis

/-! ## Coordinate Christoffel symbols and the covariant derivative -/

section Christoffel

variable (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ)

/-- The Gram matrix `g_{ij} = g(e_i, e_j)`. -/
def gmat (w : E3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => g w (e i) (e j)

/-- `∂_k g_{ij}`. -/
def dg (w : E3) (k i j : Fin 3) : ℝ := fderiv ℝ g w (e k) (e i) (e j)

/-- The Christoffel symbols of the first kind,
`Γ_{l,ij} = (∂_i g_{lj} + ∂_j g_{li} - ∂_l g_{ij}) / 2`. -/
def chrL (w : E3) (l i j : Fin 3) : ℝ := (dg g w i l j + dg g w j l i - dg g w l i j) / 2

/-- The Christoffel symbols `Γ^m_{ij} = Σ_l g^{ml} Γ_{l,ij}` (`g^{ml}` the inverse Gram matrix). -/
def chr (w : E3) (m i j : Fin 3) : ℝ := ∑ l, (gmat g w)⁻¹ m l * chrL g w l i j

/-- The Levi-Civita covariant derivative in coordinates,
`(∇_V W)^m = V(W^m) + Σ_{a,b} Γ^m_{ab} V^a W^b`. -/
def cov (V W : E3 → E3) (w : E3) : E3 :=
  fderiv ℝ W w (V w) + ∑ m, (∑ a, ∑ b, chr g w m a b * V w a * W w b) • e m

/-- The Lie bracket `[V, W] = DW(V) - DV(W)`. -/
def bracket (V W : E3 → E3) (w : E3) : E3 := fderiv ℝ W w (V w) - fderiv ℝ V w (W w)

variable {g}

lemma fderiv_apply_apply {w : E3} (hg : DifferentiableAt ℝ g w) (a b v : E3) :
    fderiv ℝ (fun z => g z a b) w v = fderiv ℝ g w v a b := by
  have h := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const a w)).clm_apply (hasFDerivAt_const b w)
  rw [h.fderiv]
  simp

lemma dg_symm (hg : Differentiable ℝ g) (hsym : ∀ z a b, g z a b = g z b a) (w : E3)
    (k i j : Fin 3) : dg g w k i j = dg g w k j i := by
  simp only [dg, ← fderiv_apply_apply (hg w)]
  congr 2
  funext z
  exact hsym z _ _

lemma chr_symm (hg : Differentiable ℝ g) (hsym : ∀ z a b, g z a b = g z b a) (w : E3)
    (m i j : Fin 3) : chr g w m i j = chr g w m j i := by
  simp only [chr, chrL, dg_symm hg hsym w _ i j]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **Torsion-freeness in coordinates**: `∇_V W - ∇_W V = [V, W]`. -/
theorem cov_sub_cov (hg : Differentiable ℝ g) (hsym : ∀ z a b, g z a b = g z b a)
    (V W : E3 → E3) (w : E3) : cov g V W w - cov g W V w = bracket V W w := by
  have h : ∀ m, ∑ a, ∑ b, chr g w m a b * V w a * W w b =
      ∑ a, ∑ b, chr g w m a b * W w a * V w b := by
    intro m
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [chr_symm hg hsym w m b a]
    ring
  simp only [cov, bracket, h]
  abel

lemma gmat_symm (hsym : ∀ z a b, g z a b = g z b a) (w : E3) (i j : Fin 3) :
    gmat g w i j = gmat g w j i := by
  simp [gmat, hsym w (e i)]

lemma sum_gmat_chr (hsym : ∀ z a b, g z a b = g z b a) {w : E3} (hdet : IsUnit (gmat g w).det)
    (j k i : Fin 3) : ∑ m, gmat g w m j * chr g w m k i = chrL g w j k i := by
  have h1 := Matrix.mul_nonsing_inv (gmat g w) hdet
  calc ∑ m, gmat g w m j * chr g w m k i
      = ∑ l, (∑ m, gmat g w j m * (gmat g w)⁻¹ m l) * chrL g w l k i := by
        simp only [chr, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
        rw [gmat_symm hsym w m j]; ring
    _ = ∑ l, (1 : Matrix (Fin 3) (Fin 3) ℝ) j l * chrL g w l k i := by
        rw [← h1]; simp [Matrix.mul_apply]
    _ = chrL g w j k i := by simp [Matrix.one_apply]

/-- **Metric compatibility in coordinates**: `∂_k g_{ij} = g(∇_k e_i, e_j) + g(e_i, ∇_k e_j)`, i.e.
`∂_k g_{ij} = Σ_m g_{mj} Γ^m_{ki} + Σ_m g_{im} Γ^m_{kj}`. With `cov_sub_cov`, `chr` is the
Levi-Civita connection of `g`. -/
theorem dg_eq_sum_chr (hg : Differentiable ℝ g) (hsym : ∀ z a b, g z a b = g z b a) {w : E3}
    (hdet : IsUnit (gmat g w).det) (k i j : Fin 3) :
    dg g w k i j = ∑ m, gmat g w m j * chr g w m k i + ∑ m, gmat g w i m * chr g w m k j := by
  have h2 : ∑ m, gmat g w i m * chr g w m k j = ∑ m, gmat g w m i * chr g w m k j := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [gmat_symm hsym w i m]
  rw [h2, sum_gmat_chr hsym hdet, sum_gmat_chr hsym hdet]
  simp only [chrL, dg_symm hg hsym w k j i, dg_symm hg hsym w i j k, dg_symm hg hsym w j i k]
  ring

/-- A positive definite form has an invertible Gram matrix. -/
lemma isUnit_det_gmat (hpos : ∀ w a, a ≠ 0 → 0 < g w a a) (w : E3) : IsUnit (gmat g w).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  change Matrix.mulVec (gmat g w) v = 0 at hMv
  let a : E3 := ∑ i, v i • e i
  have ha : a ≠ 0 := by
    intro ha; apply hv; funext i
    have := congrArg (fun a : E3 => a i) ha
    simpa [a, e_apply] using this
  have hga : g w a a = 0 := by
    have : g w a a = ∑ i, v i * Matrix.mulVec (gmat g w) v i := by
      simp only [a, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, gmat,
        Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, hMv]; simp
  exact (hpos w a ha).ne' hga

end Christoffel

/-! ## The connection coefficients in the scattering frame -/

section FrameConnection

variable (r d η : ℝ) (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ)

/-- The connection coefficients of `g`'s Levi-Civita connection in the scattering frame,
`∇_{V_i} V_j = Σ_k Γ k i j V_k` (`cov_frame`):
`Γ k i j = [k = j] a_i ∂_i a_j / a_j + (a_i a_j / a_k) Γ^k_{ij}`. No division by `x` occurs. -/
def Γp (w : E3) (k i j : Fin 3) : ℝ :=
  (if k = j then diagCoef r d η w i j else 0) + coef r d η w k i j * chr g w k i j

variable {r d η g}

lemma sum_frame_apply (c : Fin 3 → ℝ) (w : E3) (l : Fin 3) :
    (∑ k, c k • frame r d η w k) l = c l * scale r d η w l := by
  simp [frame, e_apply]

lemma frame_apply (w : E3) (i a : Fin 3) :
    frame r d η w i a = if a = i then scale r d η w i else 0 := by
  simp [frame, e_apply]

/-- **The frame expansion of the covariant derivative**: `∇_{V_i} V_j = Σ_k Γ k i j V_k`. -/
theorem cov_frame (hs : 0 < s₀ r d η) (w : E3) (i j : Fin 3) :
    cov g (fun w => frame r d η w i) (fun w => frame r d η w j) w =
      ∑ k, Γp r d η g w k i j • frame r d η w k := by
  have hin : ∀ m, ∑ a, ∑ b, chr g w m a b * frame r d η w i a * frame r d η w j b =
      chr g w m i j * scale r d η w i * scale r d η w j := by
    intro m
    simp [frame_apply, mul_ite]
  ext l
  rw [sum_frame_apply]
  simp only [cov, hin, fderiv_frame hs, fderiv_scale_frame hs, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, e_apply]
  have hsum : (∑ m, (chr g w m i j * scale r d η w i * scale r d η w j) • e m) l =
      chr g w l i j * scale r d η w i * scale r d η w j := by
    simp [e_apply]
  have hc := coef_mul_scale hs w l i j
  rw [hsum, Γp, add_mul]
  have : coef r d η w l i j * chr g w l i j * scale r d η w l =
      scale r d η w i * chr g w l i j * scale r d η w j := by
    rw [mul_right_comm, hc]; ring
  rw [this]
  by_cases hl : l = j
  · subst hl; simp only [ite_true, mul_one]; ring
  · simp only [hl, ite_false, mul_zero, zero_mul, zero_add]; ring

/-- The frame derivative identity behind the structure functions: `[V_i, V_j] = Σ_k c k i j V_k`.
It is metric-free; the proof runs `cov_frame` and `cov_sub_cov` for the Euclidean metric. -/
theorem bracket_frame (hs : 0 < s₀ r d η) (w : E3) (i j : Fin 3) :
    bracket (fun w => frame r d η w i) (fun w => frame r d η w j) w =
      ∑ k, structFun r d η w k i j • frame r d η w k := by
  let g₀ : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun _ => innerSL ℝ
  have hg₀ : Differentiable ℝ g₀ := differentiable_const _
  have hsym₀ : ∀ z a b, g₀ z a b = g₀ z b a := fun _ a b => real_inner_comm b a
  rw [← cov_sub_cov hg₀ hsym₀, cov_frame hs, cov_frame hs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_smul]
  congr 1
  simp only [Γp, coef_symm w k i j, chr_symm hg₀ hsym₀ w k i j]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [diagCoef, structFun]

/-- **Torsion-freeness in frame form**: `Γ k i j - Γ k j i = c k i j`, the structure functions of
the (non-holonomic) scattering frame. -/
theorem Γp_sub_Γp (hg : Differentiable ℝ g) (hsym : ∀ z a b, g z a b = g z b a) (w : E3)
    (k i j : Fin 3) : Γp r d η g w k i j - Γp r d η g w k j i = structFun r d η w k i j := by
  simp only [Γp, coef_symm w k i j, chr_symm hg hsym w k i j]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [diagCoef, structFun]

end FrameConnection

/-! ## Smoothness of the connection coefficients -/

section SmoothΓ

lemma contDiff_matrix_inv_apply {n : WithTop ℕ∞} {A : E3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContDiff ℝ n fun w => A w i j) (hdet : ∀ w, (A w).det ≠ 0) (m l : Fin 3) :
    ContDiff ℝ n fun w => (A w)⁻¹ m l := by
  have h00 := hA 0 0; have h01 := hA 0 1; have h02 := hA 0 2
  have h10 := hA 1 0; have h11 := hA 1 1; have h12 := hA 1 2
  have h20 := hA 2 0; have h21 := hA 2 1; have h22 := hA 2 2
  have hd : ContDiff ℝ n fun w => (A w).det := by
    simp only [Matrix.det_fin_three]
    fun_prop
  have hinv : ContDiff ℝ n fun w => ((A w).det)⁻¹ := hd.inv hdet
  have hadj : ContDiff ℝ n fun w => (A w).adjugate m l := by
    simp only [Matrix.adjugate_fin_three]
    fin_cases m <;> fin_cases l <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      fun_prop
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact hinv.mul hadj

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ}

lemma contDiff_gmat_apply {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) (i j : Fin 3) :
    ContDiff ℝ n fun w => gmat g w i j :=
  (hg.clm_apply contDiff_const).clm_apply contDiff_const

lemma contDiff_dg {n : WithTop ℕ∞} (hg : ContDiff ℝ (n + 1) g) (k i j : Fin 3) :
    ContDiff ℝ n fun w => dg g w k i j :=
  (((hg.fderiv_right le_rfl).clm_apply contDiff_const).clm_apply contDiff_const).clm_apply
    contDiff_const

lemma contDiff_chr {n : WithTop ℕ∞} (hg : ContDiff ℝ (n + 1) g)
    (hpos : ∀ w a, a ≠ 0 → 0 < g w a a) (m i j : Fin 3) :
    ContDiff ℝ n fun w => chr g w m i j := by
  have hg' : ContDiff ℝ n g := hg.of_le le_self_add
  refine ContDiff.sum fun l _ => ?_
  refine (contDiff_matrix_inv_apply (contDiff_gmat_apply hg')
    (fun w => (isUnit_det_gmat hpos w).ne_zero) m l).mul ?_
  exact (((contDiff_dg hg i l j).add (contDiff_dg hg j l i)).sub (contDiff_dg hg l i j)).div_const _

variable {r d η : ℝ}

lemma contDiff_diagCoef {n : WithTop ℕ∞} (hs : 0 < s₀ r d η) (i j : Fin 3) :
    ContDiff ℝ n fun w => diagCoef r d η w i j := by
  have hq : ContDiff ℝ n fun w => xc r d η w ^ 2 / ρc r d η w :=
    (contDiff_xc.pow 2).div contDiff_ρc fun w => (ρc_pos hs w).ne'
  unfold diagCoef
  split_ifs
  · exact (contDiff_const.mul contDiff_xc).sub hq
  · exact contDiff_xc
  · exact contDiff_const

lemma contDiff_coef {n : WithTop ℕ∞} (hs : 0 < s₀ r d η) (k i j : Fin 3) :
    ContDiff ℝ n fun w => coef r d η w k i j := by
  have hne : ∀ w, ρc r d η w ≠ 0 := fun w => (ρc_pos hs w).ne'
  have hq : ContDiff ℝ n fun w => xc r d η w ^ 2 / ρc r d η w :=
    (contDiff_xc.pow 2).div contDiff_ρc hne
  have hc : ContDiff ℝ n fun w => xc r d η w ^ 3 / ρc r d η w ^ 2 :=
    (contDiff_xc.pow 3).div (contDiff_ρc.pow 2) fun w => pow_ne_zero 2 (hne w)
  unfold coef
  split_ifs
  all_goals first | exact hq | exact hc | exact contDiff_xc | exact contDiff_ρc

lemma contDiff_Γp {n : WithTop ℕ∞} (hs : 0 < s₀ r d η) (hg : ContDiff ℝ (n + 1) g)
    (hpos : ∀ w a, a ≠ 0 → 0 < g w a a) (k i j : Fin 3) :
    ContDiff ℝ n fun w => Γp r d η g w k i j := by
  refine ContDiff.add ?_ ((contDiff_coef hs k i j).mul (contDiff_chr hg hpos k i j))
  split_ifs
  · exact contDiff_diagCoef hs i j
  · exact contDiff_const

end SmoothΓ

/-! ## The pulled-back metric -/

section Pullback

variable (O : E3 ≃ₗᵢ[ℝ] E3) (r d η : ℝ) (G : Form3D)

/-- The metric `G` of the cap files in box coordinates, `(Ψ^* G)_w(a, b) = G_{Ψ w}(DΨ a, DΨ b)`. -/
def pullMetric (w : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip (fderiv ℝ (Ψ O r d η) w)).comp
    ((G (Ψ O r d η w)).comp (fderiv ℝ (Ψ O r d η) w))

variable {O r d η G}

@[simp] lemma pullMetric_apply (w a b : E3) :
    pullMetric O r d η G w a b =
      G (Ψ O r d η w) (fderiv ℝ (Ψ O r d η) w a) (fderiv ℝ (Ψ O r d η) w b) := rfl

lemma contDiff_pullMetric {n : WithTop ℕ∞} (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (pullMetric O r d η G) := by
  have hD : ContDiff ℝ n (fderiv ℝ (Ψ O r d η)) :=
    ((contDiff_Ψ (n := ⊤)).fderiv_right le_top).of_le le_top
  exact ((ContinuousLinearMap.compL ℝ E3 E3 ℝ).flip.contDiff.comp hD).clm_comp
    ((hG.comp contDiff_Ψ).clm_comp hD)

lemma differentiableAt_Φ_apply (hs : 0 < s₀ r d η) (w : E3) (i : Fin 3) :
    DifferentiableAt ℝ (fun z => Φ O r d η z i) (Ψ O r d η w) := by
  have hp : DifferentiableAt ℝ (fun z => O.symm (z + d • x₀ O r)) (Ψ O r d η w) :=
    (O.symm.toContinuousLinearEquiv : E3 →L[ℝ] E3).differentiableAt.comp _
      (differentiableAt_id.add_const _)
  have hpw : O.symm (Ψ O r d η w + d • x₀ O r) = ρc r d η w • uhat w := by
    rw [Ψ_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
  have hcoord : ∀ k : Fin 3, DifferentiableAt ℝ (fun z => O.symm (z + d • x₀ O r) k)
      (Ψ O r d η w) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp _ hp
  have h0 : O.symm (Ψ O r d η w + d • x₀ O r) 0 ≠ 0 := by
    rw [hpw]
    simp only [PiLp.smul_apply, smul_eq_mul, uhat_apply, lift_apply_zero, mul_one]
    exact mul_ne_zero (ρc_pos hs w).ne' (inv_ne_zero (sqrt_one_add_pos w).ne')
  fin_cases i
  · change DifferentiableAt ℝ (fun z => Real.log (‖O.symm (z + d • x₀ O r)‖ / s₀ r d η))
      (Ψ O r d η w)
    have hn : O.symm (Ψ O r d η w + d • x₀ O r) ≠ 0 := by
      intro h; rw [h] at h0; exact h0 rfl
    simp only [div_eq_mul_inv]
    refine ((hp.norm ℝ hn).mul_const _).log ?_
    rw [← div_eq_mul_inv]
    rw [hpw, norm_smul, norm_uhat, mul_one, Real.norm_of_nonneg (ρc_pos hs w).le]
    exact (div_pos (ρc_pos hs w) hs).ne'
  · change DifferentiableAt ℝ
      (fun z => O.symm (z + d • x₀ O r) 1 / O.symm (z + d • x₀ O r) 0) (Ψ O r d η w)
    simp only [div_eq_mul_inv]
    exact (hcoord 1).mul ((hcoord 0).inv h0)
  · change DifferentiableAt ℝ
      (fun z => O.symm (z + d • x₀ O r) 2 / O.symm (z + d • x₀ O r) 0) (Ψ O r d η w)
    simp only [div_eq_mul_inv]
    exact (hcoord 2).mul ((hcoord 0).inv h0)

/-- **`DΨ` is injective** (`Φ ∘ Ψ = id`), so `Ψ^* G` is positive definite on all of `ℝ³`. -/
theorem fderiv_Ψ_injective (hs : 0 < s₀ r d η) (w : E3) {a : E3}
    (ha : fderiv ℝ (Ψ O r d η) w a = 0) : a = 0 := by
  ext i
  have hΨ : HasFDerivAt (Ψ O r d η) (fderiv ℝ (Ψ O r d η) w) w :=
    ((contDiff_Ψ (n := 1)).differentiable one_ne_zero w).hasFDerivAt
  have hc := (differentiableAt_Φ_apply hs w i).hasFDerivAt.comp w hΨ
  have heq : (fun z => Φ O r d η z i) ∘ Ψ O r d η = fun w' : E3 => w' i := by
    funext w'; simp [Φ_Ψ hs]
  rw [heq] at hc
  have hu := hc.unique (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have := congrArg (fun L : E3 →L[ℝ] ℝ => L a) hu
  simp only [ContinuousLinearMap.comp_apply, ha, map_zero] at this
  simpa using this.symm

theorem pullMetric_pos (hs : 0 < s₀ r d η) (hG : ∀ z, IsCoercive (G z)) (w a : E3)
    (ha : a ≠ 0) : 0 < pullMetric O r d η G w a a := by
  obtain ⟨C, hC, hCG⟩ := hG (Ψ O r d η w)
  have hD : fderiv ℝ (Ψ O r d η) w a ≠ 0 := fun h => ha (fderiv_Ψ_injective hs w h)
  rw [pullMetric_apply]
  refine lt_of_lt_of_le ?_ (hCG _)
  have := norm_pos_iff.2 hD
  positivity

end Pullback

/-! ## The chart -/

section Chart

variable (O : E3 ≃ₗᵢ[ℝ] E3) (r d η η₂ : ℝ)

/-- The region of the chart in box coordinates: `x > 0` and `‖Ψ w‖ < r + η₂` (the lens cap and the
collar `r ≤ ‖z‖ < r + η₂` outside it). -/
def region : Set E3 := {w | 0 < xc r d η w ∧ ‖Ψ O r d η w‖ < r + η₂}

variable {O r d η η₂}

lemma isOpen_region : IsOpen (region O r d η η₂) :=
  (isOpen_lt continuous_const (contDiff_xc (n := 0)).continuous).inter
    (isOpen_lt ((contDiff_Ψ (n := 0)).continuous.norm) continuous_const)

/-- The log-radius `w₀` is bounded on the region: `0 < w₀ < log ((r + η₂ + ‖d x₀‖) / s₀)`. -/
lemma mem_Icc_of_mem_region (hs : 0 < s₀ r d η) {w : E3} (hw : w ∈ region O r d η η₂) :
    w 0 ∈ Icc 0 (Real.log ((r + η₂ + ‖d • x₀ O r‖) / s₀ r d η)) := by
  obtain ⟨hx, hn⟩ := hw
  have hρ : ρc r d η w < r + η₂ + ‖d • x₀ O r‖ := by
    rw [← norm_Ψ_add (O := O) hs]
    exact (norm_add_le _ _).trans_lt (by linarith)
  constructor
  · have : 1 < rexp (w 0) := by
      have := hx; simp only [xc] at this
      nlinarith [(mul_pos_iff_of_pos_left hs).1 this]
    exact (Real.one_lt_exp_iff.1 this).le
  · rw [Real.le_log_iff_exp_le (div_pos (ρc_pos hs w |>.trans hρ) hs), le_div_iff₀ hs]
    simp only [ρc] at hρ
    linarith

/-- A function of `w₀` alone, smooth, has its first two derivatives bounded where `w₀` ranges in a
compact interval. -/
lemma exists_iteratedFDeriv_bound {f : ℝ → E3} (hf : ContDiff ℝ ⊤ f) (T : ℝ) :
    ∃ C, ∀ w : E3, w 0 ∈ Icc 0 T → ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (fun w : E3 => f (w 0)) w‖ ≤ C := by
  have hb : ∀ m : ℕ, ∃ C, ∀ t ∈ Icc 0 T, ‖iteratedFDeriv ℝ m f t‖ ≤ C := fun m =>
    isCompact_Icc.exists_bound_of_continuousOn
      ((hf.continuous_iteratedFDeriv (by simp)).continuousOn)
  choose C hC using hb
  refine ⟨max (C 0) (max (C 1) (C 2)), fun w hw m hm => ?_⟩
  let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simpa [L] using PiLp.norm_apply_le v 0
  have heq : (fun w : E3 => f (w 0)) = f ∘ L := rfl
  rw [heq, L.iteratedFDeriv_comp_right hf w (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin m, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  have hn := norm_nonneg (iteratedFDeriv ℝ m f (L w))
  have hCm : ‖iteratedFDeriv ℝ m f (L w)‖ ≤ max (C 0) (max (C 1) (C 2)) := by
    interval_cases m
    · exact (hC 0 _ hw).trans (le_max_left _ _)
    · exact (hC 1 _ hw).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hC 2 _ hw).trans ((le_max_right _ _).trans (le_max_right _ _))
  calc ‖iteratedFDeriv ℝ m f (L w)‖ * ∏ _i : Fin m, ‖L‖
      ≤ ‖iteratedFDeriv ℝ m f (L w)‖ * 1 := mul_le_mul_of_nonneg_left hprod hn
    _ ≤ _ := by rw [mul_one]; exact hCm

lemma exists_frame_bound (hs : 0 < s₀ r d η) :
    ∃ C, ∀ w ∈ region O r d η η₂, ∀ i, ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (fun w => frame r d η w i) w‖ ≤ C := by
  have hf : ∀ i : Fin 3, ContDiff ℝ ⊤ fun t : ℝ =>
      (if i = 0 then (s₀ r d η * (rexp t - 1)) ^ 2 / (s₀ r d η * rexp t)
        else s₀ r d η * (rexp t - 1)) • e i := by
    intro i
    have hx : ContDiff ℝ ⊤ fun t : ℝ => s₀ r d η * (rexp t - 1) :=
      contDiff_const.mul (Real.contDiff_exp.sub contDiff_const)
    have hc : ContDiff ℝ ⊤ fun t : ℝ => (if i = 0 then (s₀ r d η * (rexp t - 1)) ^ 2 /
        (s₀ r d η * rexp t) else s₀ r d η * (rexp t - 1)) := by
      split_ifs
      · exact (hx.pow 2).div (contDiff_const.mul Real.contDiff_exp)
          fun t => (mul_pos hs (exp_pos t)).ne'
      · exact hx
    exact hc.smul contDiff_const
  have hb := fun i => exists_iteratedFDeriv_bound (hf i)
    (Real.log ((r + η₂ + ‖d • x₀ O r‖) / s₀ r d η))
  choose C hC using hb
  refine ⟨max (C 0) (max (C 1) (C 2)), fun w hw i m hm => ?_⟩
  have h := hC i w (mem_Icc_of_mem_region hs hw) m hm
  have heq : (fun w => frame r d η w i) = fun w : E3 =>
      (if i = 0 then (s₀ r d η * (rexp (w 0) - 1)) ^ 2 / (s₀ r d η * rexp (w 0))
        else s₀ r d η * (rexp (w 0) - 1)) • e i := by
    funext w; simp only [frame, scale, xc, ρc]
  rw [heq]
  refine h.trans ?_
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

variable (O r d η η₂)

/-- **The scattering chart of the lens cap** (rung 3a′), in box coordinates `w = (w₀, y₁, y₂)`:
`x = s₀ (e^{w₀} - 1)` (the cap files' `‖z + d x₀‖ - (1 + d) r + η` at `z = Ψ w`, `xc_eq`), the
scattering frame `(x² ∂_x, x ∂_{y₁}, x ∂_{y₂})`, the metric `Ψ^* G`, and its Levi-Civita connection
coefficients `Γp` in the frame. `frameC2` is a bound that exists by compactness in `w₀`; it is not
explicit. -/
def polarCapChart (G : Form3D) (hs : 0 < s₀ r d η)
    (hG : ThinCapDefs3D.SmoothMetric G) : ScatChart where
  x := xc r d η
  region := region O r d η η₂
  frame := frame r d η
  Γ := Γp r d η (pullMetric O r d η G)
  g := pullMetric O r d η G
  frameC2 := Classical.choose (exists_frame_bound (O := O) (η₂ := η₂) hs)
  isOpen_region := isOpen_region
  contDiffOn_x := contDiff_xc.contDiffOn
  x_pos _ hw := hw.1
  contDiff_frame := contDiff_frame hs
  frame_bound := Classical.choose_spec (exists_frame_bound (O := O) (η₂ := η₂) hs)
  contDiff_Γ k i j := contDiff_Γp hs ((contDiff_pullMetric hG.smooth).of_le (by norm_num))
    (fun w a ha => pullMetric_pos hs hG.coercive w a ha) k i j
  contDiff_g := contDiff_pullMetric hG.smooth
  g_symm w a b := by simp only [pullMetric_apply]; exact hG.symm _ _ _
  g_pos w a ha := pullMetric_pos hs hG.coercive w a ha

variable {O r d η η₂}

section ChartFacts

variable {G : Form3D} {hs : 0 < s₀ r d η} {hG : ThinCapDefs3D.SmoothMetric G}

/-- The chart's `x` is the defining function of the cap files. -/
theorem polarCapChart_x (w : E3) :
    (polarCapChart O r d η η₂ G hs hG).x w = ‖Ψ O r d η w + d • x₀ O r‖ - (1 + d) * r + η :=
  xc_eq hs w

/-- The frame of the chart is a basis at every point of its region. -/
theorem polarCapChart_basis {w : E3} (hw : w ∈ (polarCapChart O r d η η₂ G hs hG).region) :
    ∃ b : Module.Basis (Fin 3) ℝ E3, ⇑b = (polarCapChart O r d η η₂ G hs hG).frame w :=
  exists_basis_frame hs hw.1.ne'

/-- `Γ` of the chart is the frame expansion of `Ψ^* G`'s Levi-Civita connection. -/
theorem polarCapChart_cov (w : E3) (i j : Fin 3) :
    cov (polarCapChart O r d η η₂ G hs hG).g (fun w => (polarCapChart O r d η η₂ G hs hG).frame w i)
        (fun w => (polarCapChart O r d η η₂ G hs hG).frame w j) w =
      ∑ k, (polarCapChart O r d η η₂ G hs hG).Γ w k i j •
        (polarCapChart O r d η η₂ G hs hG).frame w k :=
  cov_frame hs w i j

/-- **Torsion-free in frame form** for the chart: `Γ k i j - Γ k j i = c k i j`, where
`[V_i, V_j] = Σ_k c k i j V_k` (`polarCapChart_bracket`). -/
theorem polarCapChart_torsion (w : E3) (k i j : Fin 3) :
    (polarCapChart O r d η η₂ G hs hG).Γ w k i j - (polarCapChart O r d η η₂ G hs hG).Γ w k j i =
      structFun r d η w k i j :=
  Γp_sub_Γp ((contDiff_pullMetric (n := 1) (hG.smooth.of_le (by norm_num))).differentiable
    one_ne_zero) (fun w a b => by simp only [pullMetric_apply]; exact hG.symm _ _ _) w k i j

/-- The structure functions of the chart's frame. -/
theorem polarCapChart_bracket (w : E3) (i j : Fin 3) :
    bracket (fun w => (polarCapChart O r d η η₂ G hs hG).frame w i)
        (fun w => (polarCapChart O r d η η₂ G hs hG).frame w j) w =
      ∑ k, structFun r d η w k i j • (polarCapChart O r d η η₂ G hs hG).frame w k :=
  bracket_frame hs w i j

/-- `Γ` of the chart is metric-compatible (coordinate form). -/
theorem polarCapChart_metric_compat (w : E3) (k i j : Fin 3) :
    dg (polarCapChart O r d η η₂ G hs hG).g w k i j =
      ∑ m, gmat (polarCapChart O r d η η₂ G hs hG).g w m j *
          chr (polarCapChart O r d η η₂ G hs hG).g w m k i +
        ∑ m, gmat (polarCapChart O r d η η₂ G hs hG).g w i m *
          chr (polarCapChart O r d η η₂ G hs hG).g w m k j :=
  dg_eq_sum_chr ((contDiff_pullMetric (n := 1) (hG.smooth.of_le (by norm_num))).differentiable
    one_ne_zero) (fun w a b => by simp only [pullMetric_apply]; exact hG.symm _ _ _)
    (isUnit_det_gmat (fun w a ha => pullMetric_pos hs hG.coercive w a ha) w) k i j

end ChartFacts

/-- The chart for a `GoodMetric` of the thin-cap files. -/
abbrev polarCapChartGood (G : Form3D) (hs : 0 < s₀ r d η) {ρ : ℝ} {x₁ : E3} {c₀ C M K : ℝ}
    (hG : ThinCapDefs3D.GoodMetric G ρ x₁ c₀ C M K) : ScatChart :=
  polarCapChart O r d η η₂ G hs hG.toSmoothMetric

end Chart

/-! ## Nonvacuity: the Euclidean metric and a point of the region -/

section Witness

/-- The Euclidean metric is a `SmoothMetric`. -/
theorem smoothMetric_euclid : ThinCapDefs3D.SmoothMetric (fun _ : E3 => innerSL ℝ) where
  smooth := contDiff_const
  symm _ u w := real_inner_comm w u
  coercive _ := ⟨1, one_pos, fun u => by
    simp only [one_mul]; exact (real_inner_self_eq_norm_mul_norm u).ge⟩

lemma s₀_witness : 0 < s₀ 1 1 (1 / 10) := by norm_num [s₀]

/-- The chart for `r = d = 1`, `η = η₂ = 1/10`, `O = id` and the Euclidean metric. -/
abbrev witnessChart : ScatChart :=
  polarCapChart (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) (1 / 10) (fun _ => innerSL ℝ)
    s₀_witness smoothMetric_euclid

/-- `w = (log (20/19), 0, 0)` lies in the region of `witnessChart`: there `x = 1/10` and
`Ψ w = e₀`. -/
theorem witness_mem_region : (!₂[Real.log (20 / 19), 0, 0] : E3) ∈ witnessChart.region := by
  have hexp : rexp ((!₂[Real.log (20 / 19), 0, 0] : E3) 0) = 20 / 19 := by
    simp [Real.exp_log (by norm_num : (0 : ℝ) < 20 / 19)]
  have hx : xc 1 1 (1 / 10) (!₂[Real.log (20 / 19), 0, 0] : E3) = 1 / 10 := by
    simp only [xc, hexp, s₀]; norm_num
  have hΨ : Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) (!₂[Real.log (20 / 19), 0, 0] : E3) =
      e 0 := by
    have hu : uhat (!₂[Real.log (20 / 19), 0, 0] : E3) = e 0 := by
      simp [uhat, lift]
    simp only [Ψ, ρc, hexp, hu, x₀, s₀]
    norm_num [← sub_eq_neg_add]
    module
  refine ⟨?_, ?_⟩
  · change 0 < xc 1 1 (1 / 10) _
    rw [hx]; norm_num
  · change ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) _‖ < 1 + 1 / 10
    rw [hΨ]; simp [e]

end Witness

end MathlibExt.Analysis.Scattering.PolarCapScatChart3D
