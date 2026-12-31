/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SUVWeightEdgeBounds3D

/-!
# Tests for `SUVEdgeExitTime3D` and `SUVWeightEdgeBounds3D`

* Non-vacuity: the flat curve `x + λ t + t²` satisfies `ExitTimeHyp`, so the edge bounds apply.
* The control SUV state after Lemma `lemma:A` ("not true in general in the conventional `C^k`
  norms"): for the flat curve the PLAIN derivative `∂ₓ τ_δ` at `0` (a point of SUV's region) is
  `-1/(2√δ)`, so no bound uniform in `δ` holds; the same for the weight `A = -½ + τ`.
* The vanishing hypothesis `W(p, 0) = w₀` is load-bearing: for `W ≡ 1`, `w₀ = 0` the `√δ` bound
  is false.
* Negative controls (each hypothesis cleared, the closing term fails) and audits of the axioms used.
-/

open Set Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
open MathlibExt.Analysis.Scattering.SUVWeightEdgeBounds3D
open MathlibExt.Analysis.Scattering.SUVCurveWeights3D

noncomputable section

namespace MathlibExtTest.Analysis.Scattering.SUVEdgeExitTime3D

/-! ## The flat curve -/

/-- `α ≡ 1`: the level function along the curve is `x + λ t + t²`. -/
def αflat : Coord ℝ → ℝ → ℝ := fun _ _ => 1

lemma exitTimeHyp_flat : ExitTimeHyp αflat univ 1 1 1 where
  smooth := contDiff_const
  isOpen := isOpen_univ
  r₀_pos := one_pos
  t₁_pos := one_pos
  κ_pos := one_pos
  lower _ _ _ _ := le_rfl
  convex p _ := by
    refine ⟨convex_Icc _ _, fun x _ y _ hxy a b ha hb hab => ?_⟩
    simp only [geodX, αflat, smul_eq_mul, mul_one]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have : 0 < a * (1 - a) * (x - y) ^ 2 := by
      have : 0 < 1 - a := hb
      have : 0 < (x - y) ^ 2 := by positivity [sub_ne_zero.2 hxy]
      positivity
    nlinarith

/-- Non-vacuity: the edge bound on the exit time applies to the flat curve. -/
example (w : List (EdgeOp ℝ)) :
    ∃ δ₁ > 0, ∃ C, ∀ δ ∈ Ioc 0 δ₁, ∀ p, SUVRegion (Icc (-1) 1) 1 δ p →
      ‖edgeWord w (exitTime αflat δ) p‖ ≤ C * Real.sqrt δ :=
  exitTime_edge_bound exitTimeHyp_flat zero_le_one isCompact_Icc (subset_univ _) w

/-- On the line `λ = 0` the flat exit time is `√(δ - x)`. -/
lemma exitTime_flat (δ x q : ℝ) (hx : x < δ) :
    exitTime αflat δ (x, q, 0) = Real.sqrt (δ - x) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨Real.sqrt_pos.2 (by linarith), ?_⟩, fun t ⟨ht, e⟩ => ?_⟩
  · simp only [geodX, αflat, zero_mul, add_zero, mul_one]
    rw [Real.sq_sqrt (by linarith)]
    ring
  · simp only [geodX, αflat, zero_mul, add_zero, mul_one] at e
    have : t = Real.sqrt (δ - x) := by
      rw [← Real.sqrt_sq ht.le]
      congr 1
      linarith
    exact this.ge

lemma hasDerivAt_exitTime_flat {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun x => exitTime αflat δ (x, (0 : ℝ), 0)) (-1 / (2 * Real.sqrt δ)) 0 := by
  have hd : HasDerivAt (fun x : ℝ => Real.sqrt (δ - x)) (-1 / (2 * Real.sqrt (δ - 0))) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_sub δ).sqrt (by simp; exact hδ.ne')
  rw [sub_zero] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hδ] with x hx
  exact exitTime_flat δ x 0 hx

/-- `1/(2√δ)` is unbounded as `δ → 0⁺`. -/
lemma not_bounded_inv_sqrt : ¬ ∃ C, ∀ δ ∈ Ioo (0 : ℝ) 1, 1 / (2 * Real.sqrt δ) ≤ C := by
  rintro ⟨C, hC⟩
  set c := |C| + 1
  have hc : 1 ≤ c := by simp [c]
  set δ := 1 / (4 * c ^ 2)
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    nlinarith
  have hs : Real.sqrt δ = 1 / (2 * c) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    simp only [δ]; field_simp; ring
  have := hC δ hδ
  rw [hs] at this
  have e : 1 / (2 * (1 / (2 * c))) = c := by field_simp
  rw [e] at this
  have : |C| + 1 ≤ C := this
  linarith [le_abs_self C]

/-- **The plain-`C¹` control (SUV after Lemma `lemma:A`).** The plain derivative `∂ₓ τ_δ` at the
point `0` of SUV's region is not bounded uniformly in `δ`, although every EDGE word is
`≤ C √δ` (`exitTime_edge_bound`). -/
theorem plain_deriv_exitTime_unbounded :
    ¬ ∃ C, ∀ δ ∈ Ioo (0 : ℝ) 1,
      |deriv (fun x => exitTime αflat δ (x, (0 : ℝ), 0)) 0| ≤ C := by
  rintro ⟨C, hC⟩
  refine not_bounded_inv_sqrt ⟨C, fun δ hδ => ?_⟩
  have := hC δ hδ
  rw [(hasDerivAt_exitTime_flat hδ.1).deriv, abs_div, abs_neg, abs_one,
    abs_of_pos (by have := Real.sqrt_pos.2 hδ.1; positivity)] at this
  exact this

/-- The same for the `A`-type weight `W(p, t) = -½ + t` (so `W(p, 0) = -½`): the plain
`x`-derivative of `A(τ_δ) + ½` is unbounded. -/
theorem plain_deriv_weight_unbounded :
    ¬ ∃ C, ∀ δ ∈ Ioo (0 : ℝ) 1,
      |deriv (fun x => (-(1 / 2 : ℝ) + exitTime αflat δ (x, (0 : ℝ), 0)) - (-(1 / 2))) 0| ≤ C := by
  simp only [add_sub_cancel_left]
  exact plain_deriv_exitTime_unbounded

/-- The `√δ` rate needs `W(p, 0) = w₀`: for `W ≡ 1`, `w₀ = 0` the bound fails at the empty word. -/
theorem sqrt_bound_needs_vanishing :
    ¬ ∃ δ₁ > 0, ∃ C, ∀ δ ∈ Ioc 0 δ₁, ∀ p, SUVRegion (Icc (-1) 1) 1 δ p →
      ‖edgeWord [] (fun p => (fun (_ : Coord ℝ) (_ : ℝ) => (1 : ℝ)) p (exitTime αflat δ p) - 0) p‖
        ≤ C * Real.sqrt δ := by
  rintro ⟨δ₁, hδ₁, C, hC⟩
  have hreg : ∀ δ, 0 < δ → SUVRegion (Icc (-1) 1) 1 δ ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := fun δ hδ =>
    ⟨by simp; positivity, ⟨by norm_num, by norm_num⟩, by simp; positivity⟩
  have key : ∀ δ ∈ Ioc 0 δ₁, 1 ≤ C * Real.sqrt δ := fun δ hδ => by
    have := hC δ hδ _ (hreg δ hδ.1)
    simpa [edgeWord] using this
  have hC0 : 0 < C := by
    have := key δ₁ ⟨hδ₁, le_rfl⟩
    by_contra hn
    have : C * Real.sqrt δ₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (Real.sqrt_nonneg _)
    linarith
  set δ := min δ₁ (1 / (4 * C ^ 2))
  have hδ : δ ∈ Ioc 0 δ₁ := ⟨lt_min hδ₁ (by positivity), min_le_left _ _⟩
  have hsq : Real.sqrt δ ≤ 1 / (2 * C) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc δ ≤ 1 / (4 * C ^ 2) := min_le_right _ _
      _ = (1 / (2 * C)) ^ 2 := by field_simp; ring
  have := key δ hδ
  have : C * Real.sqrt δ ≤ 1 / 2 := by
    calc C * Real.sqrt δ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hsq hC0.le
      _ = 1 / 2 := by field_simp
  linarith

/-! ## Negative controls: each hypothesis is load-bearing for the closing term -/

example (w : List (EdgeOp ℝ)) {α : Coord ℝ → ℝ → ℝ} {Uq Kq : Set ℝ} {r₀ t₁ κ Λ₀ : ℝ}
    (h : ExitTimeHyp α Uq r₀ t₁ κ) (hΛ : 0 ≤ Λ₀) (hKq : IsCompact Kq) (hKU : Kq ⊆ Uq)
    {W : Coord ℝ → ℝ → ℝ} (hW : ContDiff ℝ ∞ (fun z : Coord ℝ × ℝ => W z.1 z.2)) (w₀ : ℝ)
    (hW0 : ∀ p, W p 0 = w₀) :
    ∃ δ₁ > 0, ∃ C, ∀ δ ∈ Ioc 0 δ₁, ∀ p, SUVRegion Kq Λ₀ δ p →
      ‖edgeWord w (fun p => W p (exitTime α δ p) - w₀) p‖ ≤ C * Real.sqrt δ := by
  fail_if_success
    (clear hW0
     exact weight_edge_bound_sqrt h hΛ hKq hKU hW w₀ (by assumption) w)
  fail_if_success
    (clear hKU
     exact weight_edge_bound_sqrt h hΛ hKq (by assumption) hW w₀ hW0 w)
  fail_if_success
    (clear h
     exact weight_edge_bound_sqrt (by assumption) hΛ hKq hKU hW w₀ hW0 w)
  exact weight_edge_bound_sqrt h hΛ hKq hKU hW w₀ hW0 w

/-! ## The flow property on the flat curve -/

/-- The flat geodesic flow in SUV coordinates: `x + λ s + s²`, `q`, `λ + 2 s`. -/
def flatFlow (p : Coord ℝ) (s : ℝ) : Coord ℝ := (p.1 + p.2.2 * s + s ^ 2, p.2.1, p.2.2 + 2 * s)

lemma flatFlow_cocycle (p : Coord ℝ) (s t : ℝ) :
    geodX αflat (flatFlow p s) t = geodX αflat (flatFlow p 0) (s + t) := by
  simp only [geodX, αflat, flatFlow]
  ring

/-- Non-vacuity of the flow property: it applies to the flat flow started at the origin. -/
example {δ : ℝ} (hδ : δ ∈ Ioc 0 ((sMax 1 1 1 1 / 2) ^ 2)) :
    ∀ s ∈ Ico 0 (exitTime αflat δ (flatFlow (0, 0, 0) 0)),
      exitTime αflat δ (flatFlow (0, 0, 0) s) = exitTime αflat δ (flatFlow (0, 0, 0) 0) - s :=
  exitTime_flow_of_suvRegion (Kq := Icc (-1) 1) exitTimeHyp_flat zero_le_one (subset_univ _) hδ
    (by refine ⟨?_, ?_, ?_⟩ <;> norm_num [flatFlow] <;> linarith [hδ.1])
    (fun s _ t _ => flatFlow_cocycle _ s t)

/-- Control: the cocycle hypothesis is load-bearing. The family that does not move (`P s = 0`)
has constant exit time `√δ`, not `√δ - s`. -/
theorem flow_needs_cocycle {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∀ s ∈ Ico 0 (exitTime αflat δ (0, 0, 0)),
      exitTime αflat δ ((fun _ : ℝ => ((0, 0, 0) : Coord ℝ)) s) =
        exitTime αflat δ (0, 0, 0) - s := by
  intro hflow
  have he : exitTime αflat δ ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = Real.sqrt δ := by
    simpa using exitTime_flat δ 0 0 hδ
  have hs : Real.sqrt δ / 2 ∈ Ico 0 (exitTime αflat δ (0, 0, 0)) := by
    rw [he]
    have := Real.sqrt_pos.2 hδ
    exact ⟨by positivity, by linarith⟩
  have := hflow _ hs
  simp only [he] at this
  have := Real.sqrt_pos.2 hδ
  linarith

/-! ## The curve region (W5b-2) -/

/-- Non-vacuity: the curve-region bound applies to the flat curve. -/
example (w : List (EdgeOp ℝ)) :
    ∃ δ₁ > 0, ∃ C, ∀ δ ∈ Ioc 0 δ₁, ∀ p, CurveRegion (Icc (-1) 1) 1 (1 / 4) δ p →
      ‖edgeWord w (fun p => (fun (_ : Coord ℝ) (t : ℝ) => t) p (exitTime αflat δ p) - 0) p‖ ≤
        C * Real.sqrt δ :=
  curve_weight_edge_bound_sqrt exitTimeHyp_flat zero_le_one isCompact_Icc (subset_univ _)
    (by norm_num) (W := fun _ t => t) (by fun_prop) 0 (fun _ => rfl) w

lemma hasDerivAt_exitTime_flat_at {x₀ : ℝ} (hx : x₀ < 1) :
    HasDerivAt (fun x => exitTime αflat 1 (x, (0 : ℝ), 0)) (-1 / (2 * Real.sqrt (1 - x₀))) x₀ := by
  have hd : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x)) (-1 / (2 * Real.sqrt (1 - x₀))) x₀ :=
    ((hasDerivAt_id x₀).const_sub 1).sqrt (by simp; linarith)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with x hx'
  exact exitTime_flat 1 x 0 hx'

/-- **Control: the exit layer must be excluded (`η > 0`).** At `δ = 1`, the edge derivative
`x ∂ₓ τ` along `λ = 0` is unbounded as `x → δ`: `τ = √(δ - x)` there. -/
theorem exit_layer_unbounded :
    ¬ ∃ C, ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      |x * deriv (fun x => exitTime αflat 1 (x, (0 : ℝ), 0)) x| ≤ C := by
  rintro ⟨C, hC⟩
  refine not_bounded_inv_sqrt ⟨2 * C, fun d hd => ?_⟩
  by_cases hd2 : d < 1 / 2
  · have hx : 1 - d ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith [hd.1]⟩
    have := hC _ hx
    rw [(hasDerivAt_exitTime_flat_at hx.2).deriv, sub_sub_cancel] at this
    have hs := Real.sqrt_pos.2 hd.1
    rw [abs_mul, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < 2 * Real.sqrt d),
      abs_of_pos (by linarith [hx.1] : (0 : ℝ) < 1 - d)] at this
    have h1 : 1 / 2 * (1 / (2 * Real.sqrt d)) ≤ (1 - d) * (1 / (2 * Real.sqrt d)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · have h34 := hC (3 / 4) ⟨by norm_num, by norm_num⟩
    have hq : Real.sqrt (1 - 3 / 4 : ℝ) = 1 / 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
    rw [(hasDerivAt_exitTime_flat_at (by norm_num : (3 / 4 : ℝ) < 1)).deriv, hq] at h34
    norm_num at h34
    have hs : 1 / 2 ≤ d := not_lt.1 hd2
    have : Real.sqrt (1 / 2) ≤ Real.sqrt d := Real.sqrt_le_sqrt hs
    have h12 : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hpos : 0 < 2 * Real.sqrt d := by positivity
    have : 1 / (2 * Real.sqrt d) ≤ 1 := by
      rw [div_le_one hpos]; linarith
    linarith

/-! ## Axiom audits -/

/-- info: 'MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D.weight_edge_bound_sqrt' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weight_edge_bound_sqrt

/-- info: 'MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D.weight_edge_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weight_edge_bound

/-- info: 'MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D.exitTime_edge_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exitTime_edge_bound

/-- info: 'MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D.exitTime_scale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exitTime_scale

/-- info: 'MathlibExt.Analysis.Scattering.SUVWeightEdgeBounds3D.suvA_edge_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms suvA_edge_bound

/-- info: 'MathlibExt.Analysis.Scattering.SUVWeightEdgeBounds3D.suvB_edge_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms suvB_edge_bound

/-- info: 'MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D.exitTime_flow_of_suvRegion' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exitTime_flow_of_suvRegion

/-- info: 'MathlibExt.Analysis.Scattering.SUVWeightEdgeBounds3D.suv_weights_flow' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms suv_weights_flow

/-- info: 'MathlibExt.Analysis.Scattering.SUVCurveWeights3D.curve_weight_edge_bound_sqrt' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms curve_weight_edge_bound_sqrt

/-- info: 'MathlibExt.Analysis.Scattering.SUVWeightEdgeBounds3D.suvA_curve_edge_bound' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms suvA_curve_edge_bound

/-- info: 'MathlibExt.Analysis.Scattering.SUVWeightEdgeBounds3D.suvB_curve_edge_bound' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms suvB_curve_edge_bound

end MathlibExtTest.Analysis.Scattering.SUVEdgeExitTime3D
