/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarCapScatChart3D
public import MathlibExt.Analysis.Scattering.ScatCollarPoincare3D

/-!
# Collar geometry on the lens-cap chart (tensor rigidity, rung 5b, part 3)

This file discharges every field of `CollarGeom` (from `ScatCollarPoincare3D`) on the cap chart
`polarCapChart` of `PolarCapScatChart3D`, for a **box collar**: any measurable `A` inside
`box = {ξ₁ < x ≤ ξ₂, |y| ≤ Y}` (a round disk in `y`) (box coordinates `w = (w₀, y)`, `x = s₀(e^{w₀} - 1)`),
with `0 ≤ ξ₁ < ξ₂`. The box is open at its lower end, so `ξ₁ = 0` is allowed: the box
`0 < x ≤ ξ₂` reaches the boundary `x = 0`.
No field is left as a hypothesis. The one geometric input is `hbig`: the big box
`{ξ₁ < x ≤ ξ₂/(1 - ℓ), |y| ≤ Y + ℓ/(2(1 - ℓ))}` (flow time `L = ℓ/ξ₂`, `0 < ℓ ≤ 1/2`) lies in the chart's region `‖Ψ w‖ < r + η₂`; `hbig_of_sq`
reduces it to a one-variable inequality via the exact radius `norm_Ψ_sq`, and `witness_hbig`
checks it on `witnessChart`, where the witness collar has positive volume
(`witnessCollarGeom_volume_pos`).

## Contents

* `flowMap`: the flow of `∑ c_i • frame_i` with `c₀ = 1`, in closed form
  (`x ↦ x/(1 - s x)`, `y_i ↦ y_i - c_i log(1 - s x)`); `hasDerivAt_flowMap` is the flow equation.
* `det_flowD`: the Jacobian is triangular, determinant `jac = ρ/(u²(s₀ + x/u))`, `u = 1 - s x`.
* `flow_bounds`, `injOn_flowMap`: for `s ≤ ℓ/ξ₂` and `c₁² + c₂² ≤ 1/4` the flow stays in the big
  box and is injective on the box.
* `push_flowMap`: the push-forward bound with `J = 2^{|2ν - 3|}` (change of variables).
* `gammaX_polarCap`: `γ_x = c₀ = 1` exactly on this chart, so `cone = 1`.
* `exists_Γs_bound`: a bound on the symmetrized Christoffel symbols over the big box (compactness;
  not explicit).
* `polarCollarGeom`, `polarCollarGeomFamily`: the assembled `CollarGeom` and `CollarGeomFamily`,
  with directions `flatDir`, `C_lin = 17`, `L = ℓ/ξ₂`, `S₂` = the big box, `A_k = A`. A small `ℓ` makes the
  margin small.
* `norm_Ψ_sq`, `hbig_of_sq`, `witness_hbig`, `witnessCollarGeom`, `witnessCollarGeom_A_nonempty`:
  the region condition and a witness of positive volume (`ξ₁ = 1/80`, `ξ₂ = 1/40`, `Y = 1/10`, `ℓ = 1/8`
  on `witnessChart`; `witnessCollarGeom_volume_pos`).

## What is not here

The relation between the real collar of part 3 (a level-set collar of `Φ`, with `v = 0` on
`S₂ \ A`, from the convexity hypotheses of `T3_SCAT_HANDOFF.md` §11–13) and a box is **not**
proved here; it stays a named input where `collar_poincare` is applied. In gnomonic coordinates
`tan θ = |y|`, so the hypotheses read: `s₀ ≥ 1`; `-x_M' ≥ s₀² x_M |y|`; and `φ_Σ,max < π/2`
becomes a finite bound `Y` on `|y|` over the collar, which is what a box needs.

No mathematical novelty is claimed: the flows, Jacobian and change of variables are elementary
computations, formalized here for this chart.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3 ScatChart)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D

/-! ## The flows of the frame, in closed form -/

section Flow

variable (r d η : ℝ)

/-- `x` as a function of `w₀`. -/
def xf (t : ℝ) : ℝ := s₀ r d η * (rexp t - 1)

/-- `u = 1 - s x`. -/
def uf (s t : ℝ) : ℝ := 1 - s * xf r d η t

/-- The new `w₀`: `log ((s₀ + x / u) / s₀)`, so that the new `x` is `x / (1 - s x)`. -/
def φf (s t : ℝ) : ℝ := Real.log ((s₀ r d η + xf r d η t / uf r d η s t) / s₀ r d η)

/-- **The flow of `X_c = Σ c_i V_i`** for `c₀ = 1`, in closed form: `x ↦ x / (1 - s x)`,
`y_i ↦ y_i - c_i log (1 - s x)`. -/
def flowMap (c : Fin 3 → ℝ) (s : ℝ) (p : E3) : E3 :=
  φf r d η s (p 0) • e 0 + (p 1 - c 1 * Real.log (uf r d η s (p 0))) • e 1 +
    (p 2 - c 2 * Real.log (uf r d η s (p 0))) • e 2

variable {r d η}

lemma xc_eq_xf (w : E3) : xc r d η w = xf r d η (w 0) := rfl

lemma ρc_eq_xf (w : E3) : ρc r d η w = s₀ r d η + xf r d η (w 0) := ρc_eq w

lemma flowMap_apply (c : Fin 3 → ℝ) (s : ℝ) (p : E3) :
    flowMap r d η c s p 0 = φf r d η s (p 0) ∧
      flowMap r d η c s p 1 = p 1 - c 1 * Real.log (uf r d η s (p 0)) ∧
      flowMap r d η c s p 2 = p 2 - c 2 * Real.log (uf r d η s (p 0)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [flowMap, e_apply]

lemma arg_pos (hs : 0 < s₀ r d η) {s t : ℝ} (hx : 0 ≤ xf r d η t) (hu : 0 < uf r d η s t) :
    0 < (s₀ r d η + xf r d η t / uf r d η s t) / s₀ r d η :=
  div_pos (add_pos_of_pos_of_nonneg hs (div_nonneg hx hu.le)) hs

/-- The new `x` along the flow is `x / u`. -/
lemma xc_flowMap (hs : 0 < s₀ r d η) (c : Fin 3 → ℝ) {s : ℝ} {p : E3}
    (hx : 0 ≤ xf r d η (p 0)) (hu : 0 < uf r d η s (p 0)) :
    xc r d η (flowMap r d η c s p) = xf r d η (p 0) / uf r d η s (p 0) := by
  rw [xc_eq_xf, (flowMap_apply c s p).1, xf, φf, Real.exp_log (arg_pos hs hx hu)]
  field_simp
  ring

lemma hasDerivAt_xf (t : ℝ) : HasDerivAt (xf r d η) (s₀ r d η * rexp t) t :=
  ((Real.hasDerivAt_exp t).sub_const 1).const_mul (s₀ r d η)

/-- `∂_s u = -x`. -/
lemma hasDerivAt_uf_s (s t : ℝ) : HasDerivAt (fun s => uf r d η s t) (-xf r d η t) s := by
  simpa [uf] using ((hasDerivAt_id s).mul_const (xf r d η t)).const_sub 1

/-- `∂_s φ = (x/u)² / (s₀ + x/u)`. -/
lemma hasDerivAt_φf_s (hs : 0 < s₀ r d η) {s t : ℝ} (hx : 0 ≤ xf r d η t)
    (hu : 0 < uf r d η s t) :
    HasDerivAt (fun s => φf r d η s t)
      ((xf r d η t / uf r d η s t) ^ 2 / (s₀ r d η + xf r d η t / uf r d η s t)) s := by
  have h1 : HasDerivAt (fun s => xf r d η t / uf r d η s t)
      ((xf r d η t / uf r d η s t) ^ 2) s := by
    have := (hasDerivAt_const s (xf r d η t)).div (hasDerivAt_uf_s (r := r) (d := d) (η := η) s t)
      hu.ne'
    convert this using 1
    field_simp
    ring
  have h2 := ((h1.const_add (s₀ r d η)).div_const (s₀ r d η)).log (arg_pos hs hx hu).ne'
  have hq : 0 < s₀ r d η + xf r d η t / uf r d η s t :=
    add_pos_of_pos_of_nonneg hs (div_nonneg hx hu.le)
  refine (show HasDerivAt (fun s => φf r d η s t) _ s from h2).congr_deriv ?_
  field_simp

/-- `∂_s log u = -x / u`. -/
lemma hasDerivAt_log_uf_s {s t : ℝ} (hu : 0 < uf r d η s t) :
    HasDerivAt (fun s => Real.log (uf r d η s t)) (-(xf r d η t / uf r d η s t)) s := by
  have := (hasDerivAt_uf_s (r := r) (d := d) (η := η) s t).log hu.ne'
  convert this using 1
  ring

/-- **The flow equation**: `s ↦ flowMap c s p` is an integral curve of `X_c = Σ c_i V_i` while
`u = 1 - s x > 0` (`c₀ = 1`). -/
theorem hasDerivAt_flowMap (hs : 0 < s₀ r d η) {c : Fin 3 → ℝ} (hc : c 0 = 1) {s : ℝ} {p : E3}
    (hx : 0 ≤ xf r d η (p 0)) (hu : 0 < uf r d η s (p 0)) :
    HasDerivAt (fun s => flowMap r d η c s p)
      (∑ i, c i • frame r d η (flowMap r d η c s p) i) s := by
  have hφ := hasDerivAt_φf_s hs hx hu
  have hℓ := hasDerivAt_log_uf_s (r := r) (d := d) (η := η) hu
  have h := ((hφ.smul_const (e 0)).add
    (((hℓ.const_mul (c 1)).const_sub (p 1)).smul_const (e 1))).add
    (((hℓ.const_mul (c 2)).const_sub (p 2)).smul_const (e 2))
  refine h.congr_deriv ?_
  have hX := xc_flowMap (c := c) hs hx hu
  have hρ : ρc r d η (flowMap r d η c s p) = s₀ r d η + xf r d η (p 0) / uf r d η s (p 0) := by
    rw [ρc_eq, hX]
  ext l
  rw [sum_frame_apply]
  fin_cases l <;> simp [e_apply, scale, hX, hρ, hc]

end Flow

/-! ## The flow map at fixed time: derivative, Jacobian, injectivity -/

section Jacobian

variable {r d η : ℝ}

/-- `det (1 + v ⊗ e₀*) = 1 + v₀`. -/
theorem det_id_add_smulRight (v : E3) :
    (ContinuousLinearMap.id ℝ E3 +
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight v).det = 1 + v 0 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]

/-- `∂_t u = -s ρ` (`ρ = s₀ e^t`). -/
lemma hasDerivAt_uf_t (s t : ℝ) :
    HasDerivAt (uf r d η s) (-(s * (s₀ r d η * rexp t))) t :=
  ((hasDerivAt_xf (r := r) (d := d) (η := η) t).const_mul s).const_sub 1

/-- `∂_t (x / u) = ρ / u²`. -/
lemma hasDerivAt_X_t {s t : ℝ} (hu : uf r d η s t ≠ 0) :
    HasDerivAt (fun t => xf r d η t / uf r d η s t)
      (s₀ r d η * rexp t / uf r d η s t ^ 2) t := by
  have := (hasDerivAt_xf (r := r) (d := d) (η := η) t).div (hasDerivAt_uf_t s t) hu
  refine this.congr_deriv ?_
  have h1 : uf r d η s t + s * xf r d η t = 1 := by simp [uf]
  field_simp
  linear_combination (s₀ r d η) * h1

/-- `∂_t φ = ρ / (u² (s₀ + x/u))`, the Jacobian of the flow map. -/
def jac (r d η s t : ℝ) : ℝ :=
  s₀ r d η * rexp t / (uf r d η s t ^ 2 * (s₀ r d η + xf r d η t / uf r d η s t))

lemma hasDerivAt_φf_t (hs : 0 < s₀ r d η) {s t : ℝ} (hx : 0 ≤ xf r d η t)
    (hu : 0 < uf r d η s t) : HasDerivAt (φf r d η s) (jac r d η s t) t := by
  have h2 := (((hasDerivAt_X_t (r := r) (d := d) (η := η) hu.ne').const_add (s₀ r d η)).div_const
    (s₀ r d η)).log (arg_pos hs hx hu).ne'
  have hq : 0 < s₀ r d η + xf r d η t / uf r d η s t :=
    add_pos_of_pos_of_nonneg hs (div_nonneg hx hu.le)
  refine (show HasDerivAt (φf r d η s) _ t from h2).congr_deriv ?_
  simp only [jac]
  field_simp

lemma hasDerivAt_log_uf_t {s t : ℝ} (hu : uf r d η s t ≠ 0) :
    HasDerivAt (fun t => Real.log (uf r d η s t)) (-(s * (s₀ r d η * rexp t)) / uf r d η s t) t :=
  (hasDerivAt_uf_t s t).log hu

/-- The displacement of the flow map, as a function of `w₀`. -/
def disp (r d η : ℝ) (c : Fin 3 → ℝ) (s t : ℝ) : E3 :=
  (φf r d η s t - t) • e 0 + (-(c 1 * Real.log (uf r d η s t))) • e 1 +
    (-(c 2 * Real.log (uf r d η s t))) • e 2

lemma flowMap_eq_add (c : Fin 3 → ℝ) (s : ℝ) (p : E3) :
    flowMap r d η c s p = p + disp r d η c s (p 0) := by
  ext i
  fin_cases i <;> simp [flowMap, disp, e_apply] <;> ring

/-- The derivative of the displacement. -/
def disp' (r d η : ℝ) (c : Fin 3 → ℝ) (s t : ℝ) : E3 :=
  (jac r d η s t - 1) • e 0 +
    (-(c 1 * (-(s * (s₀ r d η * rexp t)) / uf r d η s t))) • e 1 +
    (-(c 2 * (-(s * (s₀ r d η * rexp t)) / uf r d η s t))) • e 2

/-- The derivative of the flow map at fixed time. -/
def flowD (r d η : ℝ) (c : Fin 3 → ℝ) (s : ℝ) (p : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (disp' r d η c s (p 0))

theorem hasFDerivAt_flowMap (hs : 0 < s₀ r d η) (c : Fin 3 → ℝ) {s : ℝ} {p : E3}
    (hx : 0 ≤ xf r d η (p 0)) (hu : 0 < uf r d η s (p 0)) :
    HasFDerivAt (flowMap r d η c s) (flowD r d η c s p) p := by
  have hφ := hasDerivAt_φf_t hs hx hu
  have hℓ := hasDerivAt_log_uf_t (r := r) (d := d) (η := η) hu.ne'
  have hD : HasDerivAt (disp r d η c s) (disp' r d η c s (p 0)) (p 0) :=
    (((hφ.sub (hasDerivAt_id _)).smul_const (e 0)).add
      ((hℓ.const_mul (c 1)).neg.smul_const (e 1))).add ((hℓ.const_mul (c 2)).neg.smul_const (e 2))
  have hcomp := hD.hasFDerivAt.comp p (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have h := (hasFDerivAt_id p).add hcomp
  rw [show flowMap r d η c s = fun p => p + disp r d η c s (p 0) from funext (flowMap_eq_add c s)]
  refine h.congr_fderiv ?_
  ext v i
  simp [flowD]

/-- The Jacobian determinant of the flow map is `∂_t φ`. -/
theorem det_flowD (c : Fin 3 → ℝ) (s : ℝ) (p : E3) :
    (flowD r d η c s p).det = jac r d η s (p 0) := by
  rw [flowD, det_id_add_smulRight]
  simp [disp', e_apply]

end Jacobian

/-! ## The box collar and where its flows go -/

section Box

variable (r d η : ℝ) (ℓ ξ₁ ξ₂ Y : ℝ)

/-- The Euclidean norm `|y| = √(y₁² + y₂²)` of the gnomonic coordinates. -/
def ynorm (w : E3) : ℝ := √(w 1 ^ 2 + w 2 ^ 2)

/-- The box collar `ξ₁ < x ≤ ξ₂`, `|y| ≤ Y` (a round disk in `y`). -/
def box : Set E3 := {w | ξ₁ < xc r d η w ∧ xc r d η w ≤ ξ₂ ∧ ynorm w ≤ Y}

/-- The `y`-margin of the flows for flow time `≤ ℓ/ξ₂`: `ℓ / (2(1 - ℓ))`. -/
def marg : ℝ := ℓ / (2 * (1 - ℓ))

/-- Where the flows from the box go for `s ≤ ℓ/ξ₂`: `ξ₁ < x ≤ ξ₂/(1 - ℓ)`, `|y| ≤ Y + marg ℓ`. -/
def bigBox : Set E3 :=
  {w | ξ₁ < xc r d η w ∧ (1 - ℓ) * xc r d η w ≤ ξ₂ ∧ ynorm w ≤ Y + marg ℓ}

variable {r d η ℓ ξ₁ ξ₂ Y}

lemma ynorm_nonneg (w : E3) : 0 ≤ ynorm w := Real.sqrt_nonneg _

lemma sq_le_of_ynorm_le {w : E3} {b : ℝ} (h : ynorm w ≤ b) : w 1 ^ 2 + w 2 ^ 2 ≤ b ^ 2 := by
  have h0 : 0 ≤ w 1 ^ 2 + w 2 ^ 2 := by positivity
  have := pow_le_pow_left₀ (ynorm_nonneg w) h 2
  rwa [ynorm, Real.sq_sqrt h0] at this

lemma marg_nonneg (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1 / 2) : 0 ≤ marg ℓ := by
  unfold marg; apply div_nonneg hℓ0; linarith

lemma continuous_ynorm : Continuous ynorm :=
  ((((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (1 : Fin 3)).pow 2).add
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (2 : Fin 3)).pow 2))).sqrt

lemma box_subset_bigBox (hξ₁ : 0 ≤ ξ₁) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1 / 2) :
    box r d η ξ₁ ξ₂ Y ⊆ bigBox r d η ℓ ξ₁ ξ₂ Y :=
  fun w ⟨h1, h2, h3⟩ => ⟨h1, by nlinarith, by linarith [marg_nonneg hℓ0 hℓ]⟩

lemma measurableSet_box : MeasurableSet (box r d η ξ₁ ξ₂ Y) := by
  have hx := (contDiff_xc (r := r) (d := d) (η := η) (n := 0)).continuous
  exact (isOpen_lt continuous_const hx).measurableSet.inter
    ((isClosed_le hx continuous_const).inter
      (isClosed_le continuous_ynorm continuous_const)).measurableSet

lemma measurableSet_bigBox : MeasurableSet (bigBox r d η ℓ ξ₁ ξ₂ Y) := by
  have hx := (contDiff_xc (r := r) (d := d) (η := η) (n := 0)).continuous
  exact (isOpen_lt continuous_const hx).measurableSet.inter
    ((isClosed_le (continuous_const.mul hx) continuous_const).inter
      (isClosed_le continuous_ynorm continuous_const)).measurableSet

lemma norm_sq_eq_three (w : E3) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq_abs]

/-- The big box is bounded: `w₀` ranges in `[0, log (1 + ξ₂ / ((1 - ℓ) s₀))]` there. -/
lemma isBounded_bigBox (hs : 0 < s₀ r d η) (hξ₁ : 0 ≤ ξ₁) (hℓ : ℓ ≤ 1 / 2) :
    Bornology.IsBounded (bigBox r d η ℓ ξ₁ ξ₂ Y) := by
  set W := Real.log (1 + ξ₂ / ((1 - ℓ) * s₀ r d η))
  refine (Metric.isBounded_closedBall (x := (0 : E3))
    (r := √(W ^ 2 + (Y + marg ℓ) ^ 2))).subset fun w ⟨h1, h2, h3⟩ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx : xc r d η w = s₀ r d η * (rexp (w 0) - 1) := rfl
  have he1 : 1 < rexp (w 0) := by
    have : 0 < s₀ r d η * (rexp (w 0) - 1) := hx ▸ hξ₁.trans_lt h1
    nlinarith [(mul_pos_iff_of_pos_left hs).1 this]
  have hw0 : 0 ≤ w 0 := (Real.one_lt_exp_iff.1 he1).le
  have hℓ1 : 0 < 1 - ℓ := by linarith
  have hξ₂ : 0 ≤ ξ₂ := by nlinarith [hξ₁.trans_lt h1]
  have hw0' : w 0 ≤ W := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    rw [hx] at h2
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]; nlinarith
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sq_eq_three]
  have : w 0 ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hw0 hw0' 2
  have h3' := sq_le_of_ynorm_le h3
  linarith

/-- The triangle inequality for `|y - t c|` in the `y`-plane. -/
lemma sqrt_sub_smul_le (a b c₁ c₂ t : ℝ) :
    √((a - t * c₁) ^ 2 + (b - t * c₂) ^ 2) ≤ √(a ^ 2 + b ^ 2) + |t| * √(c₁ ^ 2 + c₂ ^ 2) := by
  set A := √(a ^ 2 + b ^ 2)
  set B := √(c₁ ^ 2 + c₂ ^ 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA : A ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hB : B ^ 2 = c₁ ^ 2 + c₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : |a * c₁ + b * c₂| ≤ A * B := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg hA0 hB0)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, hA, hB]; nlinarith [sq_nonneg (a * c₂ - b * c₁)]
  have hcs' : -(t * (a * c₁ + b * c₂)) ≤ |t| * (A * B) := by
    calc -(t * (a * c₁ + b * c₂)) ≤ |t * (a * c₁ + b * c₂)| := neg_le_abs _
      _ = |t| * |a * c₁ + b * c₂| := abs_mul _ _
      _ ≤ |t| * (A * B) := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
  rw [← Real.sqrt_sq (add_nonneg hA0 (mul_nonneg (abs_nonneg t) hB0))]
  refine Real.sqrt_le_sqrt ?_
  have ht : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith

/-- **Where the flow goes.** From a point of the box, for `0 ≤ s ≤ ℓ/ξ₂` (`0 < ℓ ≤ 1/2`) and a
direction with `c₁² + c₂² ≤ 1/4`: `1 - ℓ ≤ u ≤ 1`, and the flow stays in the big box. -/
theorem flow_bounds (hs : 0 < s₀ r d η) (hξ₁ : 0 ≤ ξ₁) (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1 / 2)
    {c : Fin 3 → ℝ} (hc : c 1 ^ 2 + c 2 ^ 2 ≤ 1 / 4) {p : E3} (hp : p ∈ box r d η ξ₁ ξ₂ Y)
    {s : ℝ} (hsL : s ∈ Icc (0 : ℝ) (ℓ / ξ₂)) :
    0 < xf r d η (p 0) ∧ 1 - ℓ ≤ uf r d η s (p 0) ∧ uf r d η s (p 0) ≤ 1 ∧
      flowMap r d η c s p ∈ bigBox r d η ℓ ξ₁ ξ₂ Y := by
  obtain ⟨h1, h2, h3⟩ := hp
  rw [xc_eq_xf] at h1 h2
  have hxp : 0 < xf r d η (p 0) := hξ₁.trans_lt h1
  have hξ₂ : 0 < ξ₂ := hxp.trans_le h2
  have hsx : s * xf r d η (p 0) ≤ ℓ := by
    calc s * xf r d η (p 0) ≤ ℓ / ξ₂ * ξ₂ :=
          mul_le_mul hsL.2 h2 hxp.le (by positivity)
      _ = ℓ := by field_simp
  have hsx0 : 0 ≤ s * xf r d η (p 0) := mul_nonneg hsL.1 hxp.le
  have hu1 : 1 - ℓ ≤ uf r d η s (p 0) := by simp only [uf]; linarith
  have hu2 : uf r d η s (p 0) ≤ 1 := by simp only [uf]; linarith
  have hℓ1 : 0 < 1 - ℓ := by linarith
  have hu0 : 0 < uf r d η s (p 0) := by linarith
  have hX := xc_flowMap (c := c) hs hxp.le hu0
  have hlog : |Real.log (uf r d η s (p 0))| ≤ ℓ / (1 - ℓ) := by
    have hle : Real.log (uf r d η s (p 0)) ≤ 0 := Real.log_nonpos hu0.le hu2
    have hge := Real.one_sub_inv_le_log_of_pos hu0
    have : (uf r d η s (p 0))⁻¹ ≤ (1 - ℓ)⁻¹ := inv_anti₀ hℓ1 hu1
    have he : 1 - (1 - ℓ)⁻¹ = -(ℓ / (1 - ℓ)) := by field_simp; ring
    rw [abs_le]; constructor
    · linarith
    · have : 0 ≤ ℓ / (1 - ℓ) := by positivity
      linarith
  have hcn : √(c 1 ^ 2 + c 2 ^ 2) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  obtain ⟨e0, e1, e2⟩ := flowMap_apply (r := r) (d := d) (η := η) c s p
  refine ⟨hxp, hu1, hu2, ?_, ?_, ?_⟩
  · rw [hX, lt_div_iff₀ hu0]; nlinarith [mul_le_mul_of_nonneg_left hu2 hξ₁]
  · rw [hX]
    calc (1 - ℓ) * (xf r d η (p 0) / uf r d η s (p 0))
        ≤ uf r d η s (p 0) * (xf r d η (p 0) / uf r d η s (p 0)) :=
          mul_le_mul_of_nonneg_right hu1 (by positivity)
      _ = xf r d η (p 0) := by field_simp
      _ ≤ ξ₂ := h2
  · have key := sqrt_sub_smul_le (p 1) (p 2) (c 1) (c 2) (Real.log (uf r d η s (p 0)))
    simp only [ynorm, e1, e2]
    rw [show p 1 - c 1 * Real.log (uf r d η s (p 0)) =
        p 1 - Real.log (uf r d η s (p 0)) * c 1 by ring,
      show p 2 - c 2 * Real.log (uf r d η s (p 0)) =
        p 2 - Real.log (uf r d η s (p 0)) * c 2 by ring]
    refine key.trans ?_
    have h3' : √(p 1 ^ 2 + p 2 ^ 2) ≤ Y := h3
    have hm : |Real.log (uf r d η s (p 0))| * √(c 1 ^ 2 + c 2 ^ 2) ≤ marg ℓ := by
      calc |Real.log (uf r d η s (p 0))| * √(c 1 ^ 2 + c 2 ^ 2) ≤ ℓ / (1 - ℓ) * (1 / 2) :=
            mul_le_mul hlog hcn (Real.sqrt_nonneg _) (by positivity)
        _ = marg ℓ := by unfold marg; field_simp
    linarith

/-- The flow map at a fixed time is injective on the box. -/
theorem injOn_flowMap (hs : 0 < s₀ r d η) (hξ₁ : 0 ≤ ξ₁) (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1 / 2)
    {c : Fin 3 → ℝ} (hc : c 1 ^ 2 + c 2 ^ 2 ≤ 1 / 4) {s : ℝ} (hsL : s ∈ Icc (0 : ℝ) (ℓ / ξ₂)) :
    InjOn (flowMap r d η c s) (box r d η ξ₁ ξ₂ Y) := by
  intro p hp q hq hpq
  obtain ⟨hxp, hup, -, -⟩ := flow_bounds hs hξ₁ hℓ0 hℓ hc hp hsL
  obtain ⟨hxq, huq, -, -⟩ := flow_bounds hs hξ₁ hℓ0 hℓ hc hq hsL
  have hup0 : 0 < uf r d η s (p 0) := by linarith
  have huq0 : 0 < uf r d η s (q 0) := by linarith
  have hX : xf r d η (p 0) / uf r d η s (p 0) = xf r d η (q 0) / uf r d η s (q 0) := by
    rw [← xc_flowMap (c := c) hs hxp.le hup0, ← xc_flowMap (c := c) hs hxq.le huq0, hpq]
  have hx : xf r d η (p 0) = xf r d η (q 0) := by
    rw [div_eq_div_iff hup0.ne' huq0.ne'] at hX
    simp only [uf] at hX
    nlinarith
  have h0 : p 0 = q 0 := by
    have : rexp (p 0) = rexp (q 0) := by
      simp only [xf] at hx
      have := mul_left_cancel₀ hs.ne' hx
      linarith
    exact Real.exp_injective this
  obtain ⟨-, p1, p2⟩ := flowMap_apply (r := r) (d := d) (η := η) c s p
  obtain ⟨-, q1, q2⟩ := flowMap_apply (r := r) (d := d) (η := η) c s q
  ext i
  fin_cases i
  · exact h0
  · have := congrArg (· 1) hpq; simp only [p1, q1, h0] at this; simpa using this
  · have := congrArg (· 2) hpq; simp only [p2, q2, h0] at this; simpa using this

end Box

/-! ## The weight along the flow -/

section Weight

/-- `1 ≤ 2^{|b|} u^{-b}` for `1/2 ≤ u ≤ 1`. -/
lemma one_le_two_rpow_mul {u b : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 1) :
    1 ≤ (2 : ℝ) ^ |b| * u ^ (-b) := by
  have hu0 : 0 < u := by linarith
  rw [Real.rpow_neg hu0.le, ← Real.inv_rpow hu0.le]
  have hi1 : 1 ≤ u⁻¹ := by rw [le_inv_comm₀ one_pos hu0]; simpa using hu2
  have hi2 : u⁻¹ ≤ 2 := by rw [inv_le_comm₀ hu0 two_pos]; linarith
  rcases le_or_gt 0 b with hb | hb
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (abs_nonneg b))
      (Real.one_le_rpow hi1 hb)
  · calc (1 : ℝ) = (2 : ℝ) ^ |b| * 2 ^ b := by
          rw [abs_of_neg hb, ← Real.rpow_add two_pos]; simp
      _ ≤ (2 : ℝ) ^ |b| * u⁻¹ ^ b := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (inv_pos.2 hu0) hi2 hb.le) (by positivity)

/-- **The weight `x^{2ν-4}` against the Jacobian.** With `x' = x / u` and `J = ρ/(u²(S + x/u))`:
`x^a ≤ 2^{|a+1|} J x'^a` for `1/2 ≤ u ≤ 1`. -/
lemma weight_le_jac {S x u a : ℝ} (hS : 0 < S) (hx : 0 < x) (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 1) :
    x ^ a ≤ (2 : ℝ) ^ |a + 1| * ((S + x) / (u ^ 2 * (S + x / u))) * (x / u) ^ a := by
  have hu0 : 0 < u := by linarith
  have hq : 0 < S + x / u := by positivity
  have hJ : u⁻¹ ≤ (S + x) / (u ^ 2 * (S + x / u)) := by
    rw [le_div_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx a
  have hdiv : (x / u) ^ a = x ^ a * u ^ (-a) := by
    rw [Real.div_rpow hx.le hu0.le, Real.rpow_neg hu0.le, div_eq_mul_inv]
  have hcomb : u⁻¹ * u ^ (-a) = u ^ (-(a + 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]; ring_nf
  have h1 := one_le_two_rpow_mul (b := a + 1) hu1 hu2
  calc x ^ a ≤ x ^ a * ((2 : ℝ) ^ |a + 1| * u ^ (-(a + 1))) := le_mul_of_one_le_right hxa.le h1
    _ = (2 : ℝ) ^ |a + 1| * u⁻¹ * (x / u) ^ a := by rw [hdiv, ← hcomb]; ring
    _ ≤ (2 : ℝ) ^ |a + 1| * ((S + x) / (u ^ 2 * (S + x / u))) * (x / u) ^ a := by
        gcongr

end Weight

/-! ## The collar geometry on the cap chart -/

section Collar

open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η η₂ : ℝ} {G : Form3D} {hs : 0 < s₀ r d η}
  {hG : ThinCapDefs3D.SmoothMetric G} {ℓ ξ₁ ξ₂ Y : ℝ}

lemma measurable_flowMap2 (c : Fin 3 → ℝ) :
    Measurable fun q : ℝ × E3 => flowMap r d η c q.1 q.2 := by
  unfold flowMap φf uf xf
  fun_prop

lemma bigBox_subset_region (hξ₁ : 0 ≤ ξ₁)
    (hbig : ∀ w ∈ bigBox r d η ℓ ξ₁ ξ₂ Y, ‖Ψ O r d η w‖ < r + η₂) :
    bigBox r d η ℓ ξ₁ ξ₂ Y ⊆ (polarCapChart O r d η η₂ G hs hG).region :=
  fun w hw => ⟨hξ₁.trans_lt hw.1, hbig w hw⟩

/-- **`γ_x = c₀`** on the cap chart: `V_c x / x² = c₀ (x²/ρ) ρ / x²`. -/
theorem gammaX_polarCap {c : Fin 3 → ℝ} (hc : c 0 = 1) {z : E3} (hz : xc r d η z ≠ 0) :
    gammaX (polarCapChart O r d η η₂ G hs hG) c z = 1 := by
  unfold gammaX frameVec
  change fderiv ℝ (xc r d η) z (∑ i, c i • frame r d η z i) / xc r d η z ^ 2 = 1
  have hρ := (ρc_pos hs z).ne'
  rw [fderiv_xc, sum_frame_apply, hc]
  simp only [scale, ite_true, one_mul]
  field_simp

/-- A bound on the symmetrized connection coefficients over the big box (compactness; not
explicit, like `frameC2`). -/
theorem exists_Γs_bound (hξ₁ : 0 ≤ ξ₁) (hℓ : ℓ ≤ 1 / 2) :
    ∃ B, ∀ z ∈ bigBox r d η ℓ ξ₁ ξ₂ Y, ∀ k i j,
      |(polarCapChart O r d η η₂ G hs hG).Γs z k i j| ≤ B := by
  set ch := polarCapChart O r d η η₂ G hs hG
  set f : E3 → ℝ := fun z => ∑ q : Fin 3 × Fin 3 × Fin 3, |ch.Γs z q.1 q.2.1 q.2.2|
  have hf : Continuous f := continuous_finsetSum _ fun q _ =>
    ((((ch.contDiff_Γ q.1 q.2.1 q.2.2).continuous).add
      (ch.contDiff_Γ q.1 q.2.2 q.2.1).continuous).div_const 2).abs
  obtain ⟨B, hB⟩ :=
    (isBounded_bigBox (Y := Y) hs hξ₁ hℓ).isCompact_closure.exists_bound_of_continuousOn
      hf.continuousOn
  refine ⟨B, fun z hz k i j => ?_⟩
  replace hz := subset_closure hz
  have h1 : |ch.Γs z k i j| ≤ f z :=
    Finset.single_le_sum (f := fun q : Fin 3 × Fin 3 × Fin 3 => |ch.Γs z q.1 q.2.1 q.2.2|)
      (fun q _ => abs_nonneg _) (Finset.mem_univ (k, i, j))
  exact h1.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB z hz))

/-- The weight `ENNReal`-density of a chart with `x = xc` at a point of its region. -/
lemma dens_eq {ch : ScatChart} (hchx : ∀ z, ch.x z = xc r d η z) (ν : ℝ) {z : E3}
    (hz : z ∈ ch.region) :
    (ch.dens ν z : ℝ≥0∞) = ENNReal.ofReal (xc r d η z ^ (2 * ν - 4)) := by
  simp only [ScatChart.dens, indicator_of_mem hz, ScatChart.weight, hchx]
  rfl

/-- **The push-forward bound** for the flow from a box collar, with `J = 2^{|2ν - 3|}`, for any
chart with `x = xc` whose region contains the big box. -/
theorem push_flowMap (hs₀ : 0 < s₀ r d η) {ch : ScatChart} (hchx : ∀ z, ch.x z = xc r d η z)
    (ν : ℝ) (hξ₁ : 0 ≤ ξ₁) (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1 / 2)
    (hreg : bigBox r d η ℓ ξ₁ ξ₂ Y ⊆ ch.region) {c : Fin 3 → ℝ}
    (hc : c 1 ^ 2 + c 2 ^ 2 ≤ 1 / 4) {A : Set E3} (hA : MeasurableSet A)
    (hAb : A ⊆ box r d η ξ₁ ξ₂ Y) {s : ℝ} (hsL : s ∈ Icc (0 : ℝ) (ℓ / ξ₂))
    (g : E3 → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ p in A, g (flowMap r d η c s p) ∂ch.measureF ν ≤
      ENNReal.ofReal (2 ^ |2 * ν - 3|) * ∫⁻ p in bigBox r d η ℓ ξ₁ ξ₂ Y, g p ∂ch.measureF ν := by
  have hD : Measurable fun z => (ch.dens ν z : ℝ≥0∞) := (ch.measurable_dens ν).coe_nnreal_ennreal
  have hT : Measurable (flowMap r d η c s) := by
    unfold flowMap φf uf xf
    fun_prop
  rw [ScatChart.measureF, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul _ hD
      (show Measurable fun p => g (flowMap r d η c s p) from hg.comp hT),
    restrict_withDensity measurableSet_bigBox,
    lintegral_withDensity_eq_lintegral_mul _ hD hg]
  simp only [Pi.mul_apply]
  calc ∫⁻ p in A, (ch.dens ν p : ℝ≥0∞) * g (flowMap r d η c s p)
      ≤ ∫⁻ p in A, ENNReal.ofReal (2 ^ |2 * ν - 3|) *
          (ENNReal.ofReal |(flowD r d η c s p).det| *
            ((ch.dens ν (flowMap r d η c s p) : ℝ≥0∞) * g (flowMap r d η c s p))) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hA).2 (Filter.Eventually.of_forall
          fun p hp => ?_))
        have hpb := hAb hp
        obtain ⟨hx, hu1, hu2, hTb⟩ := flow_bounds hs₀ hξ₁ hℓ0 hℓ hc hpb hsL
        have hu0 : 0 < uf r d η s (p 0) := by linarith
        have hX := xc_flowMap (c := c) hs₀ hx.le hu0
        rw [det_flowD, dens_eq hchx ν (hreg (box_subset_bigBox hξ₁ hℓ0.le hℓ hpb)),
          dens_eq hchx ν (hreg hTb), hX, xc_eq_xf]
        have hjac : 0 < jac r d η s (p 0) := by
          unfold jac; have := div_nonneg hx.le hu0.le; positivity
        rw [abs_of_pos hjac, ← mul_assoc, ← mul_assoc]
        gcongr ?_ * _
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hjac.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hρ : s₀ r d η * rexp (p 0) = s₀ r d η + xf r d η (p 0) := by simp only [xf]; ring
        have := weight_le_jac (a := 2 * ν - 4) hs₀ hx (by linarith : (1 : ℝ) / 2 ≤ _) hu2
        rw [show 2 * ν - 4 + 1 = 2 * ν - 3 by ring] at this
        simpa only [jac, hρ] using this
    _ = ENNReal.ofReal (2 ^ |2 * ν - 3|) * ∫⁻ p in A,
          ENNReal.ofReal |(flowD r d η c s p).det| *
            (fun q => (ch.dens ν q : ℝ≥0∞) * g q) (flowMap r d η c s p) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 ^ |2 * ν - 3|) *
          ∫⁻ q in flowMap r d η c s '' A, (ch.dens ν q : ℝ≥0∞) * g q := by
        rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
          (fun p hp => (hasFDerivAt_flowMap hs₀ c
            (flow_bounds hs₀ hξ₁ hℓ0 hℓ hc (hAb hp) hsL).1.le
            (by linarith [(flow_bounds hs₀ hξ₁ hℓ0 hℓ hc (hAb hp) hsL).2.1])).hasFDerivWithinAt)
          ((injOn_flowMap hs₀ hξ₁ hℓ0 hℓ hc hsL).mono hAb)]
    _ ≤ ENNReal.ofReal (2 ^ |2 * ν - 3|) *
          ∫⁻ q in bigBox r d η ℓ ξ₁ ξ₂ Y, (ch.dens ν q : ℝ≥0∞) * g q := by
        gcongr
        rintro _ ⟨p, hp, rfl⟩
        exact (flow_bounds hs₀ hξ₁ hℓ0 hℓ hc (hAb hp) hsL).2.2.2

lemma flatDir_zero (k : Fin 3) : flatDir k 0 = 1 := by fin_cases k <;> simp [flatDir]

lemma flatDir_sq (k : Fin 3) : flatDir k 1 ^ 2 + flatDir k 2 ^ 2 ≤ 1 / 4 := by
  fin_cases k <;> norm_num [flatDir]

lemma flowMap_zero (hs : 0 < s₀ r d η) (c : Fin 3 → ℝ) (p : E3) : flowMap r d η c 0 p = p := by
  have hφ : φf r d η 0 (p 0) = p 0 := by
    simp only [φf, uf, xf, zero_mul, sub_zero, div_one]
    rw [show s₀ r d η + s₀ r d η * (rexp (p 0) - 1) = s₀ r d η * rexp (p 0) by ring,
      mul_div_cancel_left₀ _ hs.ne', Real.log_exp]
  rw [flowMap_eq_add]
  ext i
  fin_cases i <;> simp [disp, hφ, uf]

variable (O r d η η₂ G hs hG) in
/-- **The collar geometry of a box collar on the cap chart** (rung 5b, part 3). For a measurable
`A` inside the box `ξ₁ < x ≤ ξ₂, |y| ≤ Y`, with the big box `ξ₁ < x ≤ ξ₂/(1-ℓ), |y| ≤ Y + marg ℓ`
inside the chart's region (`hbig`): the three directions `flatDir` (`c₀ = 1`), the exact flows
`flowMap`, `L = ℓ/ξ₂`, `S₂` = the big box, `C_lin = 17`, `J = 2^{|2ν - 3|}`, `cone = 1`, and a
compactness bound `Γ_B`. -/
def polarCollarGeom (ν ℓ : ℝ) (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1 / 2) (hξ₁ : 0 ≤ ξ₁) (hξ : ξ₁ < ξ₂)
    (hbig : ∀ w ∈ bigBox r d η ℓ ξ₁ ξ₂ Y, ‖Ψ O r d η w‖ < r + η₂) (A : Set E3)
    (hA : MeasurableSet A) (hAb : A ⊆ box r d η ξ₁ ξ₂ Y) :
    CollarGeom (polarCapChart O r d η η₂ G hs hG) ν where
  ι := Fin 3
  dir := flatDir
  dir_le k i := by fin_cases k <;> fin_cases i <;> norm_num [flatDir]
  A := A
  S₂ := bigBox r d η ℓ ξ₁ ξ₂ Y
  measurableSet_A := hA
  measurableSet_S₂ := measurableSet_bigBox
  A_subset := hAb.trans (box_subset_bigBox hξ₁ hℓ0.le hℓ)
  Ak _ := A
  measurableSet_Ak _ := hA
  Clin := 17
  select p hp w := by
    simp only [indicator_of_mem hp]
    exact flat_select w
  L := ℓ / ξ₂
  L_pos := by have : 0 < ξ₂ := by linarith
              positivity
  T k := flowMap r d η (flatDir k)
  measurable_T k := measurable_flowMap2 _
  T_zero k p := flowMap_zero hs _ p
  flow k p hp s hsL := by
    obtain ⟨hx, hu1, -, -⟩ := flow_bounds hs hξ₁ hℓ0 hℓ (flatDir_sq k) (hAb hp) hsL
    exact hasDerivAt_flowMap hs (flatDir_zero k) hx.le (by linarith)
  inRegion k p hp s hsL := bigBox_subset_region hξ₁ hbig
    (flow_bounds hs hξ₁ hℓ0 hℓ (flatDir_sq k) (hAb hp) hsL).2.2.2
  J := ENNReal.ofReal (2 ^ |2 * ν - 3|)
  push k s hsL g hg := push_flowMap hs (fun _ => rfl) ν hξ₁ hℓ0 hℓ
    (bigBox_subset_region hξ₁ hbig)
    (flatDir_sq k) hA hAb hsL g hg
  cone := 1
  cone_pos := one_pos
  cone_le k p hp s hsL := by
    have hm := bigBox_subset_region (G := G) (hs := hs) (hG := hG) hξ₁ hbig
      (flow_bounds hs hξ₁ hℓ0 hℓ (flatDir_sq k) (hAb hp) hsL).2.2.2
    rw [gammaX_polarCap (flatDir_zero k) hm.1.ne']
  ΓB := Classical.choose (exists_Γs_bound (O := O) (η₂ := η₂) (G := G) (hs := hs) (hG := hG)
    (ξ₂ := ξ₂) (Y := Y) hξ₁ hℓ)
  Γs_le := Classical.choose_spec (exists_Γs_bound hξ₁ hℓ)
  measurable_x := (contDiff_xc (n := 0)).continuous.measurable

variable (O r d η η₂ G hs hG) in
/-- **A family of box collars** (one set `A t` per level `t`), with all the numeric constants of
`polarCollarGeom` shared: the input of `collar_poincare_uniform`. -/
def polarCollarGeomFamily (ν t₀ ℓ : ℝ) (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1 / 2) (hξ₁ : 0 ≤ ξ₁)
    (hξ : ξ₁ < ξ₂)
    (hbig : ∀ w ∈ bigBox r d η ℓ ξ₁ ξ₂ Y, ‖Ψ O r d η w‖ < r + η₂) (A : ℝ → Set E3)
    (hA : ∀ t, MeasurableSet (A t)) (hAb : ∀ t, A t ⊆ box r d η ξ₁ ξ₂ Y) :
    CollarGeomFamily (polarCapChart O r d η η₂ G hs hG) ν t₀ where
  geom t := polarCollarGeom O r d η η₂ G hs hG ν ℓ hℓ0 hℓ hξ₁ hξ hbig (A t) (hA t) (hAb t)
  N := 3
  Clin := 17
  J := ENNReal.ofReal (2 ^ |2 * ν - 3|)
  L := ℓ / ξ₂
  cone := 1
  ΓB := Classical.choose (exists_Γs_bound (O := O) (η₂ := η₂) (G := G) (hs := hs) (hG := hG)
    (ξ₂ := ξ₂) (Y := Y) hξ₁ hℓ)
  card_eq _ _ := Fintype.card_fin 3
  Clin_eq _ _ := rfl
  J_eq _ _ := rfl
  L_eq _ _ := rfl
  cone_eq _ _ := rfl
  ΓB_eq _ _ := rfl

end Collar

/-! ## When the big box lies in the region -/

section Region

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η η₂ ℓ ξ₁ ξ₂ Y : ℝ}

/-- **The exact radius**: `‖Ψ w‖² = d² r² + ρ² - 2 d r ρ / √(1 + |y|²)`. In the gnomonic chart
`1/√(1 + |y|²) = cos θ`, the angle from the cap's centre `x₀` (so `tan θ = |y|`). -/
theorem norm_Ψ_sq (hs : 0 < s₀ r d η) (w : E3) :
    ‖Ψ O r d η w‖ ^ 2 = d ^ 2 * r ^ 2 + ρc r d η w ^ 2 -
      2 * d * r * ρc r d η w / √(1 + w 1 ^ 2 + w 2 ^ 2) := by
  have hρ := ρc_pos hs w
  have hq := sqrt_one_add_pos w
  have hin : inner ℝ (O (e 0)) (O (uhat w)) = (√(1 + w 1 ^ 2 + w 2 ^ 2))⁻¹ := by
    rw [LinearIsometryEquiv.inner_map_map, e, EuclideanSpace.inner_single_left, uhat_apply]
    simp [lift, e_apply]
  have hn1 : ‖O (uhat w)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_uhat]
  have hne : ‖O (e 0)‖ = 1 := by rw [LinearIsometryEquiv.norm_map]; simp [e]
  simp only [Ψ, x₀]
  rw [norm_add_sq_real, norm_neg, norm_smul, norm_smul, norm_smul, hne, hn1, inner_neg_left,
    inner_smul_left, inner_smul_left, inner_smul_right, hin]
  simp only [Real.norm_eq_abs, conj_trivial, abs_of_pos hρ, mul_one]
  rw [mul_pow, sq_abs, sq_abs, div_eq_mul_inv]
  ring

/-- **A sufficient condition for `hbig`** (`d, r ≥ 0`): the radius bound at the largest angle
`tan θ = Y + marg ℓ` of the big box, for every `ρ` in its range. -/
theorem hbig_of_sq (hs : 0 < s₀ r d η) (hd : 0 ≤ d) (hr : 0 ≤ r) (hη : 0 < r + η₂)
    (hℓ : ℓ < 1)
    (h : ∀ ρ ∈ Icc (s₀ r d η + ξ₁) (s₀ r d η + ξ₂ / (1 - ℓ)),
      d ^ 2 * r ^ 2 + ρ ^ 2 - 2 * d * r * ρ / √(1 + (Y + marg ℓ) ^ 2) < (r + η₂) ^ 2) :
    ∀ w ∈ bigBox r d η ℓ ξ₁ ξ₂ Y, ‖Ψ O r d η w‖ < r + η₂ := by
  intro w ⟨h1, h2, h3⟩
  have hρ := ρc_pos hs w
  have hℓ1 : 0 < 1 - ℓ := by linarith
  have hmem : ρc r d η w ∈ Icc (s₀ r d η + ξ₁) (s₀ r d η + ξ₂ / (1 - ℓ)) := by
    rw [ρc_eq]; refine ⟨by linarith, ?_⟩
    have : xc r d η w ≤ ξ₂ / (1 - ℓ) := by rw [le_div_iff₀ hℓ1]; linarith
    linarith
  have h3' := sq_le_of_ynorm_le h3
  have hsq : √(1 + w 1 ^ 2 + w 2 ^ 2) ≤ √(1 + (Y + marg ℓ) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hq := sqrt_one_add_pos w
  have hdiv : 2 * d * r * ρc r d η w / √(1 + (Y + marg ℓ) ^ 2) ≤
      2 * d * r * ρc r d η w / √(1 + w 1 ^ 2 + w 2 ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hq hsq
  have hlt : ‖Ψ O r d η w‖ ^ 2 < (r + η₂) ^ 2 := by
    rw [norm_Ψ_sq hs]; linarith [h _ hmem]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hη.le (by norm_num)).1 hlt

end Region

/-! ## Non-vacuity: a nonempty collar on the witness chart -/

section Witness

open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D

/-- The big box of `ℓ = 1/8`, `ξ₁ = 1/80`, `ξ₂ = 1/40`, `Y = 1/10` lies in the region of
`witnessChart` (`r = d = 1`, `η = η₂ = 1/10`, so `s₀ = 19/10`). -/
theorem witness_hbig :
    ∀ w ∈ bigBox 1 1 (1 / 10) (1 / 8) (1 / 80) (1 / 40) (1 / 10),
      ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) w‖ < 1 + 1 / 10 := by
  refine hbig_of_sq s₀_witness zero_le_one zero_le_one (by norm_num) (by norm_num)
    fun ρ hρ => ?_
  have hs : s₀ 1 1 (1 / 10) = 19 / 10 := by norm_num [s₀]
  have hm : marg (1 / 8 : ℝ) = 1 / 14 := by norm_num [marg]
  rw [hs] at hρ
  rw [hm]
  obtain ⟨h1, h2⟩ := hρ
  have hsq : √(1 + ((1 : ℝ) / 10 + 1 / 14) ^ 2) ≤ 203 / 200 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hq : 0 < √(1 + ((1 : ℝ) / 10 + 1 / 14) ^ 2) := Real.sqrt_pos.2 (by norm_num)
  have hρ0 : 0 < ρ := by linarith
  have : 2 * 1 * 1 * ρ / (203 / 200) ≤ 2 * 1 * 1 * ρ / √(1 + ((1 : ℝ) / 10 + 1 / 14) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hq hsq
  norm_num at h2
  nlinarith

/-- The witness collar: the whole box `1/80 < x ≤ 1/40`, `|y| ≤ 1/10` of `witnessChart`, flow
parameter `ℓ = 1/8`, weight `ν`. -/
def witnessCollarGeom (ν : ℝ) : CollarGeom witnessChart ν :=
  polarCollarGeom (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) (1 / 10) (fun _ => innerSL ℝ)
    s₀_witness smoothMetric_euclid ν (1 / 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) witness_hbig _ measurableSet_box subset_rfl

/-- The witness collar is nonempty: `(log (77/76), 0, 0)` has `x = 1/40`. -/
theorem witnessCollarGeom_A_nonempty (ν : ℝ) : (witnessCollarGeom ν).A.Nonempty := by
  refine ⟨!₂[Real.log (77 / 76), 0, 0], ?_⟩
  have hexp : rexp ((!₂[Real.log (77 / 76), 0, 0] : E3) 0) = 77 / 76 := by
    simp [Real.exp_log (by norm_num : (0 : ℝ) < 77 / 76)]
  have hx : xc 1 1 (1 / 10) (!₂[Real.log (77 / 76), 0, 0] : E3) = 1 / 40 := by
    simp only [xc, hexp, s₀]; norm_num
  change _ ∈ box 1 1 (1 / 10) (1 / 80) (1 / 40) (1 / 10)
  refine ⟨by rw [hx]; norm_num, hx.le, ?_⟩
  simp [ynorm]

/-- **The witness collar has positive volume** (so `collar_poincare` on it is not vacuous): it
contains the nonempty open set `1/80 < x < 1/40`, `|y| < 1/10`. -/
theorem witnessCollarGeom_volume_pos (ν : ℝ) : 0 < volume (witnessCollarGeom ν).A := by
  set U : Set E3 := {w | 1 / 80 < xc 1 1 (1 / 10) w ∧ xc 1 1 (1 / 10) w < 1 / 40 ∧
    ynorm w < 1 / 10}
  have hxc : Continuous (xc 1 1 (1 / 10)) := (contDiff_xc (n := 0)).continuous
  have hU : IsOpen U :=
    (isOpen_lt continuous_const hxc).inter ((isOpen_lt hxc continuous_const).inter
      (isOpen_lt continuous_ynorm continuous_const))
  have hne : U.Nonempty := by
    refine ⟨!₂[Real.log (307 / 304), 0, 0], ?_⟩
    have hexp : rexp ((!₂[Real.log (307 / 304), 0, 0] : E3) 0) = 307 / 304 := by
      simp [Real.exp_log (by norm_num : (0 : ℝ) < 307 / 304)]
    have hx : xc 1 1 (1 / 10) (!₂[Real.log (307 / 304), 0, 0] : E3) = 3 / 160 := by
      simp only [xc, hexp, s₀]; norm_num
    refine ⟨by rw [hx]; norm_num, by rw [hx]; norm_num, ?_⟩
    simp [ynorm]
  have hsub : U ⊆ (witnessCollarGeom ν).A := fun w ⟨h1, h2, h3⟩ => ⟨h1, h2.le, h3.le⟩
  exact (hU.measure_pos volume hne).trans_le (measure_mono hsub)

end Witness

end MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D

end
