/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarBoxLocErr3D
public import MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D
public import MathlibExt.Analysis.Scattering.TensorChartClass3D

/-!
# Closing the polar box data: Christoffel bounds from the class, centre bend (tensor rigidity 4f)

C2 (`PolarBoxDeviation3D.PolarBoxData`) carried the Christoffel bounds `chr0`/`chr1` on the box
image as hypotheses, and C2-OPENS (i) (`PolarBoxData.h1LocErr`) carried the two-sided centre bend
bound `hbend`. This file discharges what it can.

## Main results

* `xc_polarBox_bounds`, `ynorm_polarBox_le`: on `boxSet L`, `0 ≤ x(Φ Z) ≤ (3/2) x_j` and
  `|y(Φ Z)| ≤ |y_j| + √2 x_j L`. These are the two **box-placement conditions**
  (`(3/2) x_j ≤ X`, `|y_j| + √2 x_j L ≤ Y_max`) under which the box image lies in CC1's domain.
* `chr_box_of_pointwise`: any pointwise `X0`/`X1` bound on `0 ≤ x ≤ X, |y| ≤ Y_max` gives
  `PolarBoxData.chr0`/`chr1` under the placement conditions.
* `chr_box_class`: the same with CC1's `chr_bounds_class` plugged in, so the constants are
  `CollarChristoffelBounds3D.X0 B c_G D₁ D₂ σ`, `X1 B c_G D₁ D₂ D₃ σ`, uniform over the class.
* `PolarBoxData.ofPointwise`: the `PolarBoxData` constructor with the placement conditions in
  place of `chr0`/`chr1`.
* `bendForm_centre_eq_hess` (**the normalisation tie**): the centre bend form is half the
  `g`-Hessian of the chart's own boundary function `x` on the tangential vector:
  `bendForm(a1C, a2C, bC)(w₁, w₂) = ½ Hess_g x (c) (u, u)`, `u = w₁ e₁ + w₂ e₂`,
  with `Hess_g` the class's `TensorChartClass3D.ChartClass.hessG` and `g = pullMetric`.
* `bendForm_centre_le`: the upper bend bound `≤ ρ_j X0` from `chr0` alone (no class field).
* `PolarBoxData.h1LocErr_of_lower`: C2-OPENS (i) with `κ_max := ρ_j X0`, so only the LOWER
  centre bend bound remains a hypothesis.

## What stays assumed

The lower bound `κ_min ≤ bendForm(centre)`: by `bendForm_centre_eq_hess` it is strict
`g`-convexity, in chart coordinates, of the level sets of the chart's OWN `x` (spheres about
`−d x₀`). The class field 4 (`ChartClass.Mem.convex`) is convexity of the level sets of the
family's foliation `x̃` in Euclidean coordinates. Converting needs (a) the pull-back invariance
of `hessG` and (b) `x̃ ∘ Ψ = x` up to a positive factor; (b) fails for the shell family
(`x̃ = ‖z‖`, centre `0`), so the lower bound is not implied by field 4 alone.

No mathematical novelty is claimed. The chart family is that of Stefanov–Uhlmann–Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

noncomputable section

/-- Instance search does not reach the norm on `E3 →L E3 →L E3 →L ℝ` on its own; these local
instances (the standard ones) let it. -/
noncomputable local instance instNACGBilPBC :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

noncomputable local instance instNSBilPBC :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
  inferInstance

namespace MathlibExt.Analysis.Scattering.PolarBoxDeviation3D

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc chr pullMetric polarCapChart Form3D
  s₀ e e_apply fderiv_xc)
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (ynorm ynorm_nonneg)
open MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D (refSet)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA_apply)
open MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass (hessG)
open Set Real

variable {r d η : ℝ}

/-! ## Box placement -/

/-- On the box, `x(Φ Z) ∈ [x_j / 2, (3/2) x_j]`. -/
theorem xc_polarBox_bounds {c Z : E3} {L : ℝ} (hb : BoxScalar (ρc r d η c) (xc r d η c) L)
    (hZ : Z ∈ boxSet L) :
    0 ≤ xc r d η (polarBox r d η c Z) ∧ xc r d η (polarBox r d η c Z) ≤ 3 / 2 * xc r d η c := by
  have h := hb.X_bounds (hZ 0)
  rw [← Xh, ← xc_polarBox (r := r) (d := d) (η := η) c Z] at h
  exact ⟨by linarith [hb.t_pos, h.1], h.2⟩

/-- `√((a+u)² + (b+v)²) ≤ √(a² + b²) + √(u² + v²)` (the triangle inequality in the plane). -/
lemma sqrt_add_sq_le (a b u v : ℝ) :
    √((a + u) ^ 2 + (b + v) ^ 2) ≤ √(a ^ 2 + b ^ 2) + √(u ^ 2 + v ^ 2) := by
  have hA := Real.sqrt_nonneg (a ^ 2 + b ^ 2)
  have hB := Real.sqrt_nonneg (u ^ 2 + v ^ 2)
  have hA2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)
  have hB2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ u ^ 2 + v ^ 2)
  -- Cauchy–Schwarz: `a u + b v ≤ √(a²+b²) √(u²+v²)`
  have hCS : a * u + b * v ≤ √(a ^ 2 + b ^ 2) * √(u ^ 2 + v ^ 2) := by
    have hsq : (a * u + b * v) ^ 2 ≤ (√(a ^ 2 + b ^ 2) * √(u ^ 2 + v ^ 2)) ^ 2 := by
      rw [mul_pow, hA2, hB2]; nlinarith [sq_nonneg (a * v - b * u)]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hA hB)).2
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

/-- On the box, `|y(Φ Z)| ≤ |y_j| + √2 x_j L` (tangential scale `t = x_j`). -/
theorem ynorm_polarBox_le {c Z : E3} {L : ℝ} (ht : 0 ≤ xc r d η c) (hZ : Z ∈ boxSet L) :
    ynorm (polarBox r d η c Z) ≤ ynorm c + √2 * xc r d η c * L := by
  set t := xc r d η c
  have h1 : polarBox r d η c Z 1 = c 1 + t * Z 1 := by rw [boxMapA_apply]; simp [boxScaleA, t]
  have h2 : polarBox r d η c Z 2 = c 2 + t * Z 2 := by rw [boxMapA_apply]; simp [boxScaleA, t]
  have hL : 0 ≤ L := (abs_nonneg _).trans (hZ 0)
  have hz1 : (t * Z 1) ^ 2 ≤ (t * L) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hZ 1)).1 (abs_le.1 (hZ 1)).2)
      (sq_nonneg t)
  have hz2 : (t * Z 2) ^ 2 ≤ (t * L) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hZ 2)).1 (abs_le.1 (hZ 2)).2)
      (sq_nonneg t)
  have hbox : √((t * Z 1) ^ 2 + (t * Z 2) ^ 2) ≤ √2 * t * L := by
    rw [Real.sqrt_le_left (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) ht) hL)]
    have h2 : (√2 * t * L) ^ 2 = 2 * (t * L) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
    rw [h2]; linarith
  calc ynorm (polarBox r d η c Z) = √((c 1 + t * Z 1) ^ 2 + (c 2 + t * Z 2) ^ 2) := by
        rw [ynorm, h1, h2]
    _ ≤ √(c 1 ^ 2 + c 2 ^ 2) + √((t * Z 1) ^ 2 + (t * Z 2) ^ 2) := sqrt_add_sq_le _ _ _ _
    _ ≤ ynorm c + √2 * t * L := by rw [ynorm]; linarith

/-! ## `chr0` / `chr1` from a pointwise bound on CC1's domain -/

variable {O : E3 ≃ₗᵢ[ℝ] E3} {G : Form3D}

/-- **`chr0`/`chr1` of `PolarBoxData` from a pointwise bound** on `0 ≤ x ≤ X`, `|y| ≤ Y_max`,
under the box-placement conditions `(3/2) x_j ≤ X` and `|y_j| + √2 x_j L ≤ Y_max`. -/
theorem chr_box_of_pointwise {c : E3} {L X Ymax X0 X1 : ℝ}
    (hb : BoxScalar (ρc r d η c) (xc r d η c) L)
    (hXp : 3 / 2 * xc r d η c ≤ X) (hYp : ynorm c + √2 * xc r d η c * L ≤ Ymax)
    (hpt : ∀ w : E3, 0 ≤ xc r d η w → xc r d η w ≤ X → ynorm w ≤ Ymax → ∀ m i j,
      |chr (pullMetric O r d η G) w m i j| ≤ X0 ∧
        ‖fderiv ℝ (fun z => chr (pullMetric O r d η G) z m i j) w‖ ≤ X1) :
    (∀ Z ∈ boxSet L, ∀ k i j, |chr (pullMetric O r d η G) (polarBox r d η c Z) k i j| ≤ X0) ∧
    (∀ Z ∈ boxSet L, ∀ k i j,
      ‖fderiv ℝ (fun w => chr (pullMetric O r d η G) w k i j) (polarBox r d η c Z)‖ ≤ X1) := by
  have key : ∀ Z ∈ boxSet L, ∀ k i j,
      |chr (pullMetric O r d η G) (polarBox r d η c Z) k i j| ≤ X0 ∧
      ‖fderiv ℝ (fun w => chr (pullMetric O r d η G) w k i j) (polarBox r d η c Z)‖ ≤ X1 :=
    fun Z hZ k i j => by
      obtain ⟨hx0, hx1⟩ := xc_polarBox_bounds hb hZ
      exact hpt _ hx0 (hx1.trans hXp) ((ynorm_polarBox_le hb.t_pos.le hZ).trans hYp) k i j
  exact ⟨fun Z hZ k i j => (key Z hZ k i j).1, fun Z hZ k i j => (key Z hZ k i j).2⟩

open MathlibExt.Analysis.Scattering.CollarChristoffelBounds3D (chr_bounds_class) in
/-- **`chr0`/`chr1` over the class (CC1 plugged in).** There are chart constants
`D₁, D₂, D₃ ≥ 0`, `σ > 0` (depending only on `r₋, r₊, d₋, d₊, η₀, X, Y_max`) such that every polar
box of every cap in the class, at every height `η ∈ [0, η₀]`, placed with `(3/2) x_j ≤ X` and
`|y_j| + √2 x_j L ≤ Y_max`, has `|Γ| ≤ X0 B c_G D₁ D₂ σ` and `‖DΓ‖ ≤ X1 B c_G D₁ D₂ D₃ σ` on its
image. -/
theorem chr_box_class {rlo rhi dlo dhi η₀ X Ymax : ℝ} (hrlo : 0 < rlo) (hdlo : 0 ≤ dlo)
    (hη0 : 0 ≤ η₀) (hη : η₀ < (1 + dlo) * rlo) (hX : 0 ≤ X) :
    ∃ D1 D2 D3 σ : ℝ, 0 ≤ D1 ∧ 0 ≤ D2 ∧ 0 ≤ D3 ∧ 0 < σ ∧
      ∀ {B cG : ℝ}, 0 ≤ B → 0 < cG →
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (r d : ℝ), r ∈ Icc rlo rhi → d ∈ Icc dlo dhi →
      ∀ G : Form3D, ContDiff ℝ 3 G →
        (∀ z, IsCoercive (G z)) →
        (∀ w ∈ refSet r d η₀ X Ymax, ∀ x y,
          |G (MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Ψ O r d 0 w) x y| ≤
            B * ‖x‖ * ‖y‖) →
        (∀ w ∈ refSet r d η₀ X Ymax, ∀ v x y,
          |fderiv ℝ G (MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Ψ O r d 0 w) v x y| ≤
            B * ‖v‖ * ‖x‖ * ‖y‖) →
        (∀ w ∈ refSet r d η₀ X Ymax, ∀ v' v x y,
          |fderiv ℝ (fderiv ℝ G) (MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Ψ O r d 0 w)
            v' v x y| ≤ B * ‖v'‖ * ‖v‖ * ‖x‖ * ‖y‖) →
        (∀ w ∈ refSet r d η₀ X Ymax, ∀ x,
          cG * ‖x‖ ^ 2 ≤ G (MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Ψ O r d 0 w) x x) →
        ∀ η, 0 ≤ η → η ≤ η₀ → ∀ (c : E3) (L : ℝ), BoxScalar (ρc r d η c) (xc r d η c) L →
          3 / 2 * xc r d η c ≤ X → ynorm c + √2 * xc r d η c * L ≤ Ymax →
          (∀ Z ∈ boxSet L, ∀ k i j, |chr (pullMetric O r d η G) (polarBox r d η c Z) k i j| ≤
            CollarChristoffelBounds3D.X0 B cG D1 D2 σ) ∧
          (∀ Z ∈ boxSet L, ∀ k i j,
            ‖fderiv ℝ (fun w => chr (pullMetric O r d η G) w k i j) (polarBox r d η c Z)‖ ≤
              CollarChristoffelBounds3D.X1 B cG D1 D2 D3 σ) := by
  obtain ⟨D1, D2, D3, σ, hD1, hD2, hD3, hσ, h⟩ :=
    chr_bounds_class (rhi := rhi) (dhi := dhi) (Ymax := Ymax) hrlo hdlo hη0 hη hX
  exact ⟨D1, D2, D3, σ, hD1, hD2, hD3, hσ, fun {B cG} hB hcG O r d hr hd G hG hGc hG0 hG1 hG2 hGc'
    η hηn hηη c L hb hXp hYp => chr_box_of_pointwise hb hXp hYp
      (h hB hcG O r d hr hd G hG hGc hG0 hG1 hG2 hGc' η hηn hηη)⟩

/-- **`PolarBoxData` with the placement conditions in place of `chr0`/`chr1`.** -/
theorem PolarBoxData.ofPointwise {c : E3} {L q σ X0 X1 Gφ Gψ X Ymax : ℝ} {s φ ψ : E3 → ℝ}
    (box : BoxScalar (ρc r d η c) (xc r d η c) L) (σ_ne : σ ≠ 0)
    (s_eq : ∀ Z ∈ boxSet L, s =ᶠ[nhds Z] fun Z => σ * xc r d η (polarBox r d η c Z) ^ q)
    (hXp : 3 / 2 * xc r d η c ≤ X) (hYp : ynorm c + √2 * xc r d η c * L ≤ Ymax)
    (hpt : ∀ w : E3, 0 ≤ xc r d η w → xc r d η w ≤ X → ynorm w ≤ Ymax → ∀ m i j,
      |chr (pullMetric O r d η G) w m i j| ≤ X0 ∧
        ‖fderiv ℝ (fun z => chr (pullMetric O r d η G) z m i j) w‖ ≤ X1)
    (φ_C1 : ContDiff ℝ 1 φ) (φ_le : ∀ Z, |φ Z| ≤ 1) (φ_grad : ∀ Z, ‖fderiv ℝ φ Z‖ ≤ Gφ)
    (ψ_C1 : ContDiff ℝ 1 ψ) (ψ_le : ∀ Z, |ψ Z| ≤ 1) (ψ_grad : ∀ Z, ‖fderiv ℝ ψ Z‖ ≤ Gψ)
    (ψ_supp : ∀ Z, ψ Z ≠ 0 → Z ∈ boxSet L) (φψ : ∀ Z, φ Z * ψ Z = φ Z) :
    PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ s φ ψ :=
  have h := chr_box_of_pointwise box hXp hYp hpt
  { box, σ_ne, s_eq, chr0 := h.1, chr1 := h.2, φ_C1, φ_le, φ_grad, ψ_C1, ψ_le, ψ_grad,
    ψ_supp, φψ }

/-! ## The centre bend: normalisation tie and upper bound -/

/-- The tangential vector `w₁ e₁ + w₂ e₂`. -/
def tanVec (w₁ w₂ : ℝ) : E3 := w₁ • e 1 + w₂ • e 2

lemma tanVec_apply (w₁ w₂ : ℝ) (i : Fin 3) :
    tanVec w₁ w₂ i = if i = 1 then w₁ else if i = 2 then w₂ else 0 := by
  fin_cases i <;> simp [tanVec, e_apply]

/-- **The normalisation tie.** The centre bend form of C2 is half the `g`-Hessian (the class's
`hessG`) of the chart's own boundary function `x` on the tangential vector, `g = pullMetric`:
`bendForm(a1C, a2C, bC)(w₁, w₂) = ½ Hess_g x (c)(u, u)`, `u = w₁ e₁ + w₂ e₂`. -/
theorem bendForm_centre_eq_hess (hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G)
    (c : E3) (w₁ w₂ : ℝ) :
    bendForm (a1C r d η (pullMetric O r d η G) c) (a2C r d η (pullMetric O r d η G) c)
        (bC r d η (pullMetric O r d η G) c) w₁ w₂ =
      hessG (pullMetric O r d η G) (xc r d η) c (tanVec w₁ w₂) (tanVec w₁ w₂) / 2 := by
  have hconst : (fun y => fderiv ℝ (xc r d η) y (tanVec w₁ w₂)) = fun _ => (0 : ℝ) := by
    funext y; rw [fderiv_xc, tanVec_apply]; simp
  have hsym := chr_symm_pull (r := r) (d := d) (η := η) (O := O) (G := G) hG c 0 2 1
  simp only [hessG, hconst, fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply,
    fderiv_xc, e_apply, Fin.sum_univ_three, tanVec_apply]
  simp only [bendForm, a1C, a2C, bC]
  norm_num
  rw [hsym]
  ring

/-- The bend form is at most `|a₁| + |b| ... ≤ ρ_j X0` on the unit circle, from `chr0` at the
centre. -/
theorem bendForm_centre_le {c : E3} {X0 : ℝ}
    (h0 : ∀ i j, |chr (pullMetric O r d η G) c 0 i j| ≤ X0) (hρ : 0 < ρc r d η c) (θ : ℝ) :
    bendForm (a1C r d η (pullMetric O r d η G) c) (a2C r d η (pullMetric O r d η G) c)
        (bC r d η (pullMetric O r d η G) c) (Real.cos θ) (Real.sin θ) ≤ ρc r d η c * X0 := by
  set g := pullMetric O r d η G
  set C := Real.cos θ; set S := Real.sin θ
  have hCS : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h11 := abs_le.1 (h0 1 1); have h22 := abs_le.1 (h0 2 2); have h12 := abs_le.1 (h0 1 2)
  have hX0 : 0 ≤ X0 := (abs_nonneg _).trans (h0 1 1)
  have hCS2 : 2 * |C * S| ≤ 1 := by
    have := sq_nonneg (|C| - |S|); rw [abs_mul]; nlinarith [sq_abs C, sq_abs S]
  -- each term is `−ρ/2 · chr · (monomial)`
  have e1 : -(ρc r d η c * chr g c 0 1 1) / 2 * C ^ 2 ≤ ρc r d η c * X0 / 2 * C ^ 2 := by
    have : -(ρc r d η c * chr g c 0 1 1) / 2 ≤ ρc r d η c * X0 / 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg C)
  have e2 : -(ρc r d η c * chr g c 0 2 2) / 2 * S ^ 2 ≤ ρc r d η c * X0 / 2 * S ^ 2 := by
    have : -(ρc r d η c * chr g c 0 2 2) / 2 ≤ ρc r d η c * X0 / 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg S)
  have e3 : 2 * (-(ρc r d η c * chr g c 0 1 2) / 2) * C * S ≤ ρc r d η c * X0 / 2 := by
    have hb : |(-(ρc r d η c * chr g c 0 1 2) / 2)| ≤ ρc r d η c * X0 / 2 := by
      rw [abs_div, abs_neg, abs_mul, abs_of_pos hρ, abs_two]
      have := mul_le_mul_of_nonneg_left (h0 1 2) hρ.le
      linarith
    calc 2 * (-(ρc r d η c * chr g c 0 1 2) / 2) * C * S
        = (-(ρc r d η c * chr g c 0 1 2) / 2) * (2 * (C * S)) := by ring
      _ ≤ |(-(ρc r d η c * chr g c 0 1 2) / 2)| * |2 * (C * S)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ ρc r d η c * X0 / 2 * 1 := by
          rw [abs_mul, abs_two]
          exact mul_le_mul hb hCS2 (by positivity) (by positivity)
      _ = ρc r d η c * X0 / 2 := mul_one _
  have hsum : ρc r d η c * X0 / 2 * C ^ 2 + ρc r d η c * X0 / 2 * S ^ 2 = ρc r d η c * X0 / 2 := by
    rw [← mul_add, hCS, mul_one]
  simp only [bendForm, a1C, a2C, bC]
  linarith

namespace PolarBoxData

variable {η₂ : ℝ} {hs : 0 < s₀ r d η}
  {hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G}
  {c : E3} {L q σ X0 X1 Gφ Gψ : ℝ} {s φ ψ : E3 → ℝ}

/-- The upper centre bend bound `≤ ρ_j X0` of a polar box (no class field needed). -/
theorem bend_le (D : PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ s φ ψ) (θ : ℝ) :
    bendForm (a1C r d η (pullMetric O r d η G) c) (a2C r d η (pullMetric O r d η G) c)
        (bC r d η (pullMetric O r d η G) c) (Real.cos θ) (Real.sin θ) ≤ ρc r d η c * X0 := by
  refine bendForm_centre_le (fun i j => ?_) D.box.p_pos θ
  have h := D.chr0 0 (zero_mem_boxSet D.box.L_nonneg) 0 i j
  rwa [polarBox_at_zero] at h

open MeasureTheory in
open MathlibExt.Analysis.Scattering.GaugeCoeffToBox3D (dsCoef betaOf) in
open MathlibExt.Analysis.Scattering.GaugeOpTrue3D (dFr locErr) in
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (h1Const) in
open MathlibExt.Analysis.Scattering.GaugeOpLocal3D (gaugeA) in
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (wSq WInt halfWeight) in
/-- **`h1LocErr` from the lower bend bound alone**: the upper bound is `bend_le` (`κ_max = ρ_j X0`,
from `chr0`), so C2-OPENS (i) needs only `κ_min ≤ bend` on the unit circle (the positivity lemma
under the d-ceiling, CHART_CLASS 21:58Z (b)). -/
theorem h1LocErr_of_lower (D : PolarBoxData O r d η G c L q σ X0 X1 Gφ Gψ s φ ψ) (F : ℝ)
    (hF : 1 ≤ F) {κ_min : ℝ} (hκ : 0 < κ_min)
    (hlow : ∀ θ : ℝ,
      κ_min ≤ bendForm (a1C r d η (pullMetric O r d η G) c) (a2C r d η (pullMetric O r d η G) c)
        (bC r d η (pullMetric O r d η G) c) (Real.cos θ) (Real.sin θ))
    (u : Fin 6 → Lp (α := E3) ℂ 2 (volume : Measure E3)) :
    let g := pullMetric O r d η G
    let a₁ := a1C r d η g c
    let a₂ := a2C r d η g c
    let b := bC r d η g c
    let dE := cutE r d η O η₂ G hs hG ψ c
    let dc := cutC r d η O η₂ G hs hG F s ψ c
    let dΓ := cutΓ r d η O η₂ G hs hG ψ c
    let t := xc r d η c
    let eδ := 10 * t * L
    let cδ := 3 / 2 * |q| * t
    let γδ := gammaδ (ρc r d η c) t L X0 X1
    let δ := √2 * (eδ + cδ + γδ)
    let K₁ := √2 * ((6 * t + Gφ * eδ) + (3 / 2 * |q| * t ^ 2 + Gφ * cδ) +
        (gamma1 (ρc r d η c) t X0 X1 + Gφ * γδ))
    let κ_max := ρc r d η c * X0
    (∀ i, WInt (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ
      (locErr (one_pos.trans_le hF) a₁ a₂ b D.cutOff (dsCoef dE dc dΓ) (betaOf (dsCoef dE dc dΓ))
        u i))) ∧
    ∑ i, wSq (halfWeight 1) (Lp.fourierTransformₗᵢ E3 ℂ
      (locErr (one_pos.trans_le hF) a₁ a₂ b D.cutOff (dsCoef dE dc dΓ) (betaOf (dsCoef dE dc dΓ))
        u i)) ≤
      3 * (36 * h1Const (F / 4) (2 * Gφ * gaugeA F κ_max) * ∑ j, ‖u j‖ ^ 2 +
        6 * ((48 * (dFr F κ_max + δ) * ∑ j, ‖u j‖) ^ 2 *
          (δ ^ 2 + 3 * (δ + K₁ * (1 / F)) ^ 2 / 4)) +
        6 * ((48 * δ * ∑ j, ‖u j‖) ^ 2 * ((1 * dFr F κ_max) ^ 2 +
          3 * (1 * dFr F κ_max + Gφ * dFr F κ_max * (1 / F)) ^ 2 / 4))) :=
  D.h1LocErr (η₂ := η₂) (hs := hs) (hG := hG) F hF hκ (fun θ => ⟨hlow θ, D.bend_le θ⟩) u

end PolarBoxData

end MathlibExt.Analysis.Scattering.PolarBoxDeviation3D
