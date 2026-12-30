/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ChordCapFormKernel3D

/-!
# Curved chords do not come back (`BR-12c-2` step 2, rung R4)

`ChordCapFormKernel3D` (`#1576`) and `CapFormStraightLineSplit3D` (`#1586`) assume
`NoReturnChords g r₀ R W_h F z ρ`: every weighted launch at `z` lies on a chord of the shell that
runs at least `√(g z ω ω) ρ` each way and meets the support of `F` only for `|t| < √(g z ω ω) ρ`.
Only the Euclidean case was proved (`noReturn_euclid`, in the tests). This file proves it for a
curved metric, and adds the one-sided version near the outer sphere `S_R` that the box patching
(`BR-11d-3`) needs.

## Main results

* `noReturnChords_of_bounds`, two-sided, for chords whose launch point is away from `S_R`. The
  hypotheses, all explicit:
  - `CollarMetricBounds g (metricDeriv g) r₀ R c₀ C M` (as in `#1576`);
  - `3 / (2 c₀) · M · (2R) < 1`, convexity of the Euclidean spheres for `g` at radius `2R`, a
    separate hypothesis and STRONGER than the `hconv` at radius `R` of `#1576` (it makes
    `‖γ t − z‖²` strictly convex along the whole chord, which is what rules out a chord passing
    near its launch point a second time);
  - `F = 0` off `ball z₀ ρs`, `z ∈ ball z₀ ρs`, `3 ρs ≤ ρ` (`#1576` calls it with `ρs = ρ'`,
    `ρ = 3ρ'`);
  - smallness of the support: `9 M ρs √C ≤ 2 c₀² √κ`, with `κ = convexConst c₀ C M (2R)`. With
    `C_Γ = 3M / (2c₀²)` the bound on the Euclidean acceleration of a unit-speed geodesic
    (`norm_accel_le_const`), this reads `ρs ≤ √κ / (3 √C · C_Γ)`, i.e. `ρs ≲ 1 / C_Γ`; it is
    empty when `M = 0`;
  - margin from the outer sphere: `ρ √C ≤ √c₀ (R − ‖z₀‖ − ρs)` (the two-sided lemma is for
    `r < R`; the strip near `S_R` is the one-sided lemma's);
  - chord EXISTENCE for each weighted launch (`IsChordIntegral`), which `#1541`'s
    `exists_chord_of_small_slope` gives for the small-slope weights of a cap.
* `outerNoReturn_of_extension`: once a chord leaves the ball through `S_R`, the continued geodesic
  stays strictly outside the closed ball for a time `τ = √c₀ (R' − R)`, for any `R' ≥ R` with
  `3 / (2c₀) · M · R' < 1`, given the global lower bound `c₀ ‖w‖² ≤ g x w w` (the extension
  hypothesis of the ray-flow thread, §6b of `br12c2/PAPER_CHECK.md`) and
  `CollarMetricBounds g Dg r₁ R' c₀ C M` on the shell `r₁ ≤ ‖x‖ ≤ R'`, any `r₁ ≤ min r₀ (2R − R')`
  (no bound on the core). One `τ` for every chord; grazing exits are covered (only convexity is
  used, no transversality).

## Class assumptions these add (they must reach the final theorem)

* `hconv2`: `M R < c₀ / 3`, half of the `M R < 2 c₀ / 3` of `#1576` / `#1579`'s class. Satisfiable
  (e.g. `(1 + ε φ) δ` for small `ε`), but a new class assumption, to be named along R5/R6.
* `outerNoReturn_of_extension` needs `g` EXTENDED past `S_R`: the global lower bound and the collar
  bounds up to `R' > R`. A `C¹`-close smooth extension on a thin shell gives `hconv'` for `R'`
  near `R`.

## The argument

Two-sided: along the chord, `t ↦ ⟪γ t − z, γ' 0⟫` has second derivative `≥ −C_Γ ‖γ' 0‖`, which
gives `‖γ t − z‖ ≥ s₀ |t| − C_Γ t² / 2` with `s₀ = ‖γ' 0‖ = 1 / √(g z ω ω)` (near-straight
regime), and `‖γ t − z‖² / 2` has second derivative `≥ κ` (`second_deriv_ge_offset` at radius
`2R`), which gives `‖γ t − z‖ ≥ √κ |t|` (convex regime). If `√κ |t| ≥ 2 ρs` the second gives
`‖γ t − z‖ ≥ 2 ρs`; otherwise `|t|` is small and the first gives `‖γ t − z‖ ≥ (2/3) s₀ |t|
≥ (2/3) ρ ≥ 2 ρs`. Either way `γ t ∉ ball z₀ ρs`.

One-sided: on the window, the continued geodesic has Euclidean speed `≤ 1 / √c₀`, so it stays in
the ball of radius `R'`, where `‖γe‖²` is strictly convex; equal values at `a` and `b` force the
outward derivative at `b` to be `≥ κ (b − a) / 2 > 0`.

## Not here

No curved instance with `M > 0` (the tests discharge both results for the Euclidean metric).
Whether the convexity at `2R` can be weakened to `R` is not checked.

## References

No mathematical novelty is claimed: these are elementary comparison arguments for curves of
bounded curvature and strictly convex functions along geodesics.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D

section Bounds

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3}
  {r₀ R c₀ C M a b : ℝ}

/-- A curve with derivative bounded by `B` moves at most `B (t − s)`. -/
lemma norm_sub_le_of_deriv {f f' : ℝ → E3} {B : ℝ}
    (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u)
    (hB : ∀ u ∈ Icc a b, ‖f' u‖ ≤ B) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) : ‖f t - f s‖ ≤ B * (t - s) := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u hu => (hf u (hsub hu)).mono hsub)
    (fun u hu => hB u (hsub (Ico_subset_Icc_self hu))) t ⟨hst, le_rfl⟩

/-- Unit `g`-speed and `c₀ ‖w‖² ≤ g` give Euclidean speed `≤ 1 / √c₀`. -/
lemma sqrt_mul_norm_le_one (hc₀ : 0 < c₀) {x v : E3} (hlow : c₀ * ‖v‖ ^ 2 ≤ g x v v)
    (hunit : g x v v = 1) : √c₀ * ‖v‖ ≤ 1 := by
  have h1 : (√c₀ * ‖v‖) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc₀.le, one_pow]; linarith
  exact (pow_le_pow_iff_left₀ (by positivity) zero_le_one two_ne_zero).1 h1

lemma norm_le_inv_sqrt (hc₀ : 0 < c₀) {v : E3} (h : √c₀ * ‖v‖ ≤ 1) : ‖v‖ ≤ (√c₀)⁻¹ := by
  have h0 := Real.sqrt_pos.2 hc₀
  calc ‖v‖ = (√c₀)⁻¹ * (√c₀ * ‖v‖) := by field_simp
    _ ≤ (√c₀)⁻¹ * 1 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (√c₀)⁻¹ := mul_one _

/-- `√c₀ ‖γ t − γ s‖ ≤ t − s` along a curve of Euclidean speed `≤ 1 / √c₀`. -/
lemma sqrt_mul_dist_le (hc₀ : 0 < c₀)
    (hf : ∀ u ∈ Icc a b, HasDerivWithinAt γ (γ' u) (Icc a b) u)
    (hsp : ∀ u ∈ Icc a b, √c₀ * ‖γ' u‖ ≤ 1) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) : √c₀ * ‖γ t - γ s‖ ≤ t - s := by
  have h := norm_sub_le_of_deriv hf (fun u hu => norm_le_inv_sqrt hc₀ (hsp u hu)) hs ht hst
  have h0 := Real.sqrt_pos.2 hc₀
  calc √c₀ * ‖γ t - γ s‖ ≤ √c₀ * ((√c₀)⁻¹ * (t - s)) := mul_le_mul_of_nonneg_left h h0.le
    _ = t - s := by field_simp

/-- The Euclidean acceleration of a unit-speed shell geodesic:
`‖γ''‖ ≤ 3 / (2 c₀) · M · ‖γ'‖²`. -/
lemma norm_accel_le (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖γ'' t‖ ≤ 3 / (2 * c₀) * M * ‖γ' t‖ ^ 2 := by
  have h1 := hg.lower _ (h.in_shell t ht) (γ'' t)
  have h2 := h.ode t ht (γ'' t)
  have h3 := koszul_bound (hg.deriv_bd _ (h.in_shell t ht)) (γ' t) (γ'' t)
  have h5 : c₀ * ‖γ'' t‖ ^ 2 ≤ 3 / 2 * M * ‖γ' t‖ ^ 2 * ‖γ'' t‖ := by
    linarith [(abs_le.1 h3).1]
  have h6 : 3 / (2 * c₀) * M * ‖γ' t‖ ^ 2 = 3 / 2 * M * ‖γ' t‖ ^ 2 / c₀ := by field_simp
  rw [h6, le_div_iff₀ hc₀]
  rcases (norm_nonneg (γ'' t)).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  · nlinarith

/-- **The Christoffel bound** `C_Γ = 3M / (2c₀²)` on the Euclidean acceleration. -/
lemma norm_accel_le_const (hc₀ : 0 < c₀) (hM : 0 ≤ M) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖γ'' t‖ ≤ 3 * M / (2 * c₀ ^ 2) := by
  have h1 := hg.lower _ (h.in_shell t ht) (γ' t)
  rw [h.unit t ht] at h1
  have hv : ‖γ' t‖ ^ 2 ≤ 1 / c₀ := by rw [le_div_iff₀ hc₀]; linarith
  calc ‖γ'' t‖ ≤ 3 / (2 * c₀) * M * ‖γ' t‖ ^ 2 := norm_accel_le hc₀ hM hg h ht
    _ ≤ 3 / (2 * c₀) * M * (1 / c₀) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = 3 * M / (2 * c₀ ^ 2) := by field_simp

/-- **Near-straight lower bound.** A curve with acceleration `≤ A` on `[a, b] ∋ 0` satisfies
`‖γ' 0‖ |t| − A t² / 2 ≤ ‖γ t − γ 0‖`. -/
lemma near_straight {A : ℝ}
    (h1 : ∀ u ∈ Icc a b, HasDerivWithinAt γ (γ' u) (Icc a b) u)
    (h2 : ∀ u ∈ Icc a b, HasDerivWithinAt γ' (γ'' u) (Icc a b) u)
    (hA : ∀ u ∈ Icc a b, ‖γ'' u‖ ≤ A) (h0 : (0 : ℝ) ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖γ' 0‖ * |t| - A / 2 * t ^ 2 ≤ ‖γ t - γ 0‖ := by
  -- `φ_e(u) = ⟪γ u − γ 0, e⟫` for `e = ±γ' 0`
  have key : ∀ e : E3, ‖e‖ = ‖γ' 0‖ →
      inner ℝ (γ' 0) e * t - A * ‖e‖ / 2 * t ^ 2 ≤ inner ℝ (γ t - γ 0) e := by
    intro e he
    have := taylor_ge (a := a) (b := b) (φ := fun u => inner ℝ (γ u - γ 0) e)
      (φ' := fun u => inner ℝ (γ' u) e) (φ'' := fun u => inner ℝ (γ'' u) e)
      (κ := -(A * ‖e‖))
      (fun u hu => (((h1 u hu).sub_const (γ 0)).inner ℝ
        (hasDerivWithinAt_const u (Icc a b) e)).congr_deriv (by simp))
      (fun u hu => ((h2 u hu).inner ℝ (hasDerivWithinAt_const u (Icc a b) e)).congr_deriv
        (by simp))
      (fun u hu => by
        have := (abs_le.1 ((abs_real_inner_le_norm (γ'' u) e).trans
          (mul_le_mul_of_nonneg_right (hA u hu) (norm_nonneg e)))).1
        linarith) h0 ht
    simp only [sub_self, inner_zero_left, zero_add, sub_zero] at this
    linarith
  set s₀ := ‖γ' 0‖
  have hD : ∀ e : E3, ‖e‖ = s₀ → inner ℝ (γ t - γ 0) e ≤ ‖γ t - γ 0‖ * s₀ := fun e he => by
    rw [← he]; exact real_inner_le_norm _ _
  have k1 := key (γ' 0) rfl
  have k2 := key (-γ' 0) (by simp [s₀])
  have d1 := hD (γ' 0) rfl
  have d2 := hD (-γ' 0) (by simp [s₀])
  rw [real_inner_self_eq_norm_sq] at k1
  rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg] at k2
  rcases (norm_nonneg (γ' 0)).eq_or_lt with hs0 | hs0
  · have hz0 : s₀ = 0 := hs0.symm
    rw [hz0]
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 h0)
    nlinarith [norm_nonneg (γ t - γ 0), sq_nonneg t]
  · have hmain : s₀ * (s₀ * |t| - A / 2 * t ^ 2) ≤ s₀ * ‖γ t - γ 0‖ := by
      rcases le_total 0 t with htt | htt
      · rw [abs_of_nonneg htt]; nlinarith
      · rw [abs_of_nonpos htt]; nlinarith
    exact le_of_mul_le_mul_left hmain hs0

/-- **Convex regime.** With convexity at radius `2R`, `κ t² ≤ ‖γ t − γ 0‖²` along a shell
geodesic, `κ = convexConst c₀ C M (2R)`. -/
lemma sq_norm_sub_ge (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hconv2 : 3 / (2 * c₀) * M * (2 * R) < 1) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b) (h0 : (0 : ℝ) ∈ Icc a b) {t : ℝ}
    (ht : t ∈ Icc a b) : convexConst c₀ C M (2 * R) * t ^ 2 ≤ ‖γ t - γ 0‖ ^ 2 := by
  set p := -γ 0
  have := taylor_ge (a := a) (b := b) (φ := fun u => ‖γ u + p‖ ^ 2 / 2)
    (φ' := fun u => inner ℝ (γ u + p) (γ' u))
    (φ'' := fun u => ‖γ' u‖ ^ 2 + inner ℝ (γ u + p) (γ'' u))
    (κ := convexConst c₀ C M (2 * R))
    (fun u hu => (((h.hasDeriv_γ u hu).add_const p).norm_sq.div_const 2).congr_deriv (by ring))
    (fun u hu => (((h.hasDeriv_γ u hu).add_const p).inner ℝ (h.hasDeriv_γ' u hu)).congr_deriv
      (by rw [real_inner_self_eq_norm_sq]; ring))
    (fun u hu => second_deriv_ge_offset hc₀ hC hM hconv2 hg h hu (by
      have h1 := (h.in_shell u hu).2
      have h2 := (h.in_shell 0 h0).2
      calc ‖γ u + p‖ ≤ ‖γ u‖ + ‖p‖ := norm_add_le _ _
        _ ≤ 2 * R := by simp only [p, norm_neg]; linarith)) h0 ht
  simp only [p, add_neg_cancel, norm_zero, inner_zero_left, zero_mul, add_zero, sub_zero,
    ← sub_eq_add_neg] at this
  norm_num at this
  linarith

end Bounds

/-! ## Two-sided no return -/

/-- **Curved chords do not come back** (`NoReturnChords` for a curved metric). See the module
docstring for the hypotheses; the smallness `hsmall` is `ρs ≤ √κ / (3 √C · C_Γ)` with
`C_Γ = 3M / (2c₀²)`, `κ = convexConst c₀ C M (2R)`. -/
theorem noReturnChords_of_bounds {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {r₀ R c₀ C M : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds g (metricDeriv g) r₀ R c₀ C M)
    (hconv2 : 3 / (2 * c₀) * M * (2 * R) < 1)
    {Wh : E3 → sphere (0 : E3) 1 → ℝ} {F : E3 → ℝ} {z₀ z : E3} {ρs ρ : ℝ}
    (hFs : ∀ y ∉ ball z₀ ρs, F y = 0) (hz : z ∈ ball z₀ ρs) (hρ : 3 * ρs ≤ ρ)
    (hsmall : 9 * M * ρs * √C ≤ 2 * c₀ ^ 2 * √(convexConst c₀ C M (2 * R)))
    (hmargin : ρ * √C ≤ √c₀ * (R - ‖z₀‖ - ρs))
    (hchord : ∀ ω : sphere (0 : E3) 1, Wh z ω ≠ 0 →
      ∃ I, IsChordIntegral g (metricDeriv g) r₀ R F z (launch g z ω) I) :
    NoReturnChords g r₀ R Wh F z ρ := by
  intro ω hω
  obtain ⟨I, γ, γ', γ'', a, b, ha, hb, hγ, h0, h0', hγa, hγb, -⟩ := hchord ω hω
  have h0m : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
  have hzs : z ∈ outerShell3D r₀ R := h0 ▸ hγ.in_shell 0 h0m
  have hωn : ‖(ω : E3)‖ = 1 := by simp
  have hgC : g z ω ω ≤ C := by have := hg.upper z hzs ω; rwa [hωn, one_pow, mul_one] at this
  have hgc : c₀ ≤ g z ω ω := by have := hg.lower z hzs ω; rwa [hωn, one_pow, mul_one] at this
  have hgpos : 0 < g z ω ω := hc₀.trans_le hgc
  set sq := √(g z ω ω) with hsq_def
  have hsq : 0 < sq := Real.sqrt_pos.2 hgpos
  have hsqC : sq ≤ √C := Real.sqrt_le_sqrt hgC
  have hc0 : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  have hs0 : ‖γ' 0‖ = sq⁻¹ := by
    rw [h0', launch, norm_smul, hωn, mul_one, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hρs : 0 < ρs := by have := mem_ball.1 hz; linarith [dist_nonneg (x := z) (y := z₀)]
  have hρ0 : 0 ≤ ρ := by linarith
  have hzn : ‖z‖ < ‖z₀‖ + ρs := by
    have h1 := norm_le_norm_add_norm_sub' z z₀
    have h2 : ‖z - z₀‖ < ρs := by rw [← dist_eq_norm]; exact mem_ball.1 hz
    linarith
  -- Euclidean speed `≤ 1 / √c₀` along the chord
  have hsp : ∀ u ∈ Icc a b, √c₀ * ‖γ' u‖ ≤ 1 := fun u hu =>
    sqrt_mul_norm_le_one hc₀ (hg.lower _ (hγ.in_shell u hu) (γ' u)) (hγ.unit u hu)
  have hmar : sq * ρ ≤ √c₀ * (R - ‖z‖) := by
    calc sq * ρ ≤ √C * ρ := mul_le_mul_of_nonneg_right hsqC hρ0
      _ = ρ * √C := mul_comm _ _
      _ ≤ √c₀ * (R - ‖z₀‖ - ρs) := hmargin
      _ ≤ √c₀ * (R - ‖z‖) := mul_le_mul_of_nonneg_left (by linarith) hc0.le
  refine ⟨γ, γ', γ'', a, b, ha, hb, hγ, h0, h0', hγa, hγb, ?_, ?_, ?_⟩
  · -- the chord runs at least `√(g z ω ω) ρ` backwards
    have h1 := sqrt_mul_dist_le hc₀ hγ.hasDeriv_γ hsp ⟨le_rfl, ha.le.trans hb.le⟩ h0m ha.le
    have h2 : R - ‖z‖ ≤ ‖γ 0 - γ a‖ := by
      have := norm_sub_norm_le (γ a) (γ 0); rw [norm_sub_rev] at this; rw [h0] at this ⊢
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0.le]
  · have h1 := sqrt_mul_dist_le hc₀ hγ.hasDeriv_γ hsp h0m ⟨ha.le.trans hb.le, le_rfl⟩ hb.le
    have h2 : R - ‖z‖ ≤ ‖γ b - γ 0‖ := by
      have := norm_sub_norm_le (γ b) (γ 0); rw [h0] at this ⊢
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0.le]
  · intro t ht hτ
    refine hFs _ fun hmem => ?_
    have hD : ‖γ t - z‖ < 2 * ρs := by
      have h1 : ‖γ t - z₀‖ < ρs := by rw [← dist_eq_norm]; exact mem_ball.1 hmem
      have h2 : ‖z - z₀‖ < ρs := by rw [← dist_eq_norm]; exact mem_ball.1 hz
      calc ‖γ t - z‖ = ‖(γ t - z₀) - (z - z₀)‖ := by congr 1; abel
        _ ≤ ‖γ t - z₀‖ + ‖z - z₀‖ := norm_sub_le _ _
        _ < 2 * ρs := by linarith
    set κ := convexConst c₀ C M (2 * R)
    have hκ : 0 < κ := div_pos (by linarith) hC
    have hsk : 0 < √κ := Real.sqrt_pos.2 hκ
    have hcv := sq_norm_sub_ge hc₀ hC hM hconv2 hg hγ h0m ht
    rw [h0] at hcv
    by_cases hT : 2 * ρs ≤ √κ * |t|
    · -- convex regime
      have h1 : (√κ * |t|) ^ 2 ≤ ‖γ t - z‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hκ.le, sq_abs]; exact hcv
      have h2 := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h1
      linarith
    · -- near-straight regime
      rw [not_le] at hT
      set A := 3 * M / (2 * c₀ ^ 2)
      have hA0 : 0 ≤ A := by positivity
      have hns := near_straight hγ.hasDeriv_γ hγ.hasDeriv_γ'
        (fun u hu => norm_accel_le_const hc₀ hM hg hγ hu) h0m ht
      rw [hs0, h0] at hns
      -- `A / 2 · |t| · 3 √C ≤ 1`
      have hs1 : A * ρs * (3 * √C) ≤ √κ := by
        have e : A * ρs * (3 * √C) = 9 * M * ρs * √C / (2 * c₀ ^ 2) := by
          simp only [A]; field_simp; ring
        rw [e, div_le_iff₀ (by positivity)]; linarith
      have hs2 : A / 2 * |t| * √κ ≤ A * ρs := by
        have := mul_le_mul_of_nonneg_left hT.le (by positivity : 0 ≤ A / 2)
        calc A / 2 * |t| * √κ = A / 2 * (√κ * |t|) := by ring
          _ ≤ A / 2 * (2 * ρs) := this
          _ = A * ρs := by ring
      have hs3 : A / 2 * |t| * (3 * √C) ≤ 1 := by
        have h4 : A / 2 * |t| * (3 * √C) * √κ ≤ 1 * √κ := by
          have := mul_le_mul_of_nonneg_right hs2 (by positivity : (0 : ℝ) ≤ 3 * √C)
          calc A / 2 * |t| * (3 * √C) * √κ = A / 2 * |t| * √κ * (3 * √C) := by ring
            _ ≤ A * ρs * (3 * √C) := this
            _ ≤ √κ := hs1
            _ = 1 * √κ := (one_mul _).symm
        exact le_of_mul_le_mul_right h4 hsk
      have hs4 : sq * (A / 2 * |t|) ≤ 1 / 3 := by
        have := mul_le_mul_of_nonneg_left hsqC (by positivity : (0 : ℝ) ≤ A / 2 * |t|)
        have e : sq * (A / 2 * |t|) = A / 2 * |t| * sq := by ring
        have e2 : A / 2 * |t| * √C = A / 2 * |t| * (3 * √C) / 3 := by ring
        linarith
      -- multiply the near-straight bound by `sq`
      have hm : |t| - sq * (A / 2 * |t|) * |t| ≤ sq * ‖γ t - z‖ := by
        have := mul_le_mul_of_nonneg_left hns hsq.le
        have e : sq * (sq⁻¹ * |t| - A / 2 * t ^ 2) = |t| - sq * (A / 2 * |t|) * |t| := by
          rw [← sq_abs t]; field_simp
        linarith
      have hta : 0 ≤ |t| := abs_nonneg t
      have hfin : 2 * sq * ρs ≤ sq * ‖γ t - z‖ := by
        have h5 := mul_le_mul_of_nonneg_right hs4 hta
        have h6 := mul_le_mul_of_nonneg_left hρ hsq.le
        have h7 : sq * ρ ≤ |t| := hτ
        have e : sq * (3 * ρs) = 3 * (sq * ρs) := by ring
        linarith
      have := le_of_mul_le_mul_left (by linarith : sq * (2 * ρs) ≤ sq * ‖γ t - z‖) hsq
      linarith

/-! ## One-sided no return at the outer sphere -/

/-- A unit-speed `g`-geodesic on `[a, b]`, with no condition on where it is
(`ShellGeodesicOn` without `in_shell`). -/
structure GeodesicOn (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (γ γ' γ'' : ℝ → E3) (a b : ℝ) : Prop where
  hasDeriv_γ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Icc a b) t
  hasDeriv_γ' : ∀ t ∈ Icc a b, HasDerivWithinAt γ' (γ'' t) (Icc a b) t
  ode : ∀ t ∈ Icc a b, ∀ w : E3, g (γ t) (γ'' t) w + koszulForm Dg (γ t) (γ' t) w = 0
  unit : ∀ t ∈ Icc a b, g (γ t) (γ' t) (γ' t) = 1

/-- **One-sided no return** (for `BR-11d-3`'s strip near `S_R`): a chord of the shell with both
endpoints on `S_R`, continued as a geodesic for a time `τ` past each end, is strictly outside the
closed ball on the two continuations. -/
def OuterNoReturn (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (r₀ R τ : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → E3) (a b : ℝ), a < 0 → 0 < b →
    ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b → ‖γ a‖ = R → ‖γ b‖ = R →
    ∀ (γe γe' γe'' : ℝ → E3), GeodesicOn g Dg γe γe' γe'' (a - τ) (b + τ) →
      EqOn γe γ (Icc a b) →
      (∀ t ∈ Ioc b (b + τ), R < ‖γe t‖) ∧ (∀ t ∈ Ico (a - τ) a, R < ‖γe t‖)

/-- **One-sided no return with `τ = √c₀ (R' − R)`**, from the global lower bound of the metric
(its extension past `S_R`) and the collar bounds on the shell `r₁ ≤ ‖x‖ ≤ R'`, with convexity
at `R'`. The inner radius only has to stay below the chord (`r₁ ≤ r₀`) and below what the
continuation can reach in time `τ` (`r₁ ≤ 2R − R'`, since the Euclidean speed is `≤ 1 / √c₀`);
no bound on the core is asked. -/
theorem outerNoReturn_of_extension {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R R' c₀ C M : ℝ} (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hlow : ∀ x w : E3, c₀ * ‖w‖ ^ 2 ≤ g x w w) (hRR' : R ≤ R')
    {r₁ : ℝ} (hr₁₀ : r₁ ≤ r₀) (hr₁R : r₁ ≤ 2 * R - R')
    (hg' : CollarMetricBounds g Dg r₁ R' c₀ C M) (hconv' : 3 / (2 * c₀) * M * R' < 1) :
    OuterNoReturn g Dg r₀ R (√c₀ * (R' - R)) := by
  intro γ γ' γ'' a b ha hb hγ hγa hγb γe γe' γe'' hE heq
  set τ := √c₀ * (R' - R)
  have hc0 : 0 < √c₀ := Real.sqrt_pos.2 hc₀
  have hτ : 0 ≤ τ := mul_nonneg hc0.le (by linarith)
  have haI : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have hbI : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  have hea : γe a = γ a := heq haI
  have heb : γe b = γ b := heq hbI
  have haW : a ∈ Icc (a - τ) (b + τ) := ⟨by linarith, by linarith⟩
  have hbW : b ∈ Icc (a - τ) (b + τ) := ⟨by linarith, by linarith⟩
  have hsp : ∀ u ∈ Icc (a - τ) (b + τ), √c₀ * ‖γe' u‖ ≤ 1 := fun u hu =>
    sqrt_mul_norm_le_one hc₀ (hlow _ _) (hE.unit u hu)
  -- the continuation stays in the ball of radius `R'`
  have hin : ∀ t ∈ Icc (a - τ) (b + τ), r₁ ≤ ‖γe t‖ ∧ ‖γe t‖ ≤ R' := by
    intro t ht
    rcases le_or_gt t a with hta | hta
    · have h1 := sqrt_mul_dist_le hc₀ hE.hasDeriv_γ hsp ht haW hta
      have h2 : √c₀ * ‖γe a - γe t‖ ≤ √c₀ * (R' - R) := by linarith [ht.1]
      have h3 := le_of_mul_le_mul_left h2 hc0
      have h4 := norm_le_norm_add_norm_sub' (γe t) (γe a)
      have h5 := norm_sub_norm_le (γe a) (γe t)
      rw [norm_sub_rev, hea] at h3
      rw [hea, hγa] at h4 h5
      rw [norm_sub_rev, ← hea] at h5
      rw [hea] at h5
      constructor <;> linarith
    rcases le_or_gt t b with htb | htb
    · rw [heq ⟨hta.le, htb⟩]
      exact ⟨hr₁₀.trans (hγ.in_shell t ⟨hta.le, htb⟩).1, (hγ.in_shell t ⟨hta.le, htb⟩).2.trans hRR'⟩
    · have h1 := sqrt_mul_dist_le hc₀ hE.hasDeriv_γ hsp hbW ht htb.le
      have h2 : √c₀ * ‖γe t - γe b‖ ≤ √c₀ * (R' - R) := by linarith [ht.2]
      have h3 := le_of_mul_le_mul_left h2 hc0
      have h4 := norm_le_norm_add_norm_sub' (γe t) (γe b)
      have h5 := norm_sub_norm_le (γe b) (γe t)
      rw [heb] at h3
      rw [heb, hγb] at h4 h5
      rw [norm_sub_rev, ← heb] at h5
      rw [heb] at h5
      constructor <;> linarith
  have hS : ShellGeodesicOn g Dg γe γe' γe'' r₁ R' (a - τ) (b + τ) :=
    ⟨fun t ht => hin t ht, hE.hasDeriv_γ, hE.hasDeriv_γ', hE.ode, hE.unit⟩
  set κ := convexConst c₀ C M R'
  have hκ : 0 < κ := div_pos (by linarith) hC
  have hT : ∀ s ∈ Icc (a - τ) (b + τ), ∀ t ∈ Icc (a - τ) (b + τ),
      ‖γe s‖ ^ 2 / 2 + inner ℝ (γe s) (γe' s) * (t - s) + κ / 2 * (t - s) ^ 2 ≤
        ‖γe t‖ ^ 2 / 2 := fun s hs t ht =>
    taylor_ge (φ := fun u => ‖γe u‖ ^ 2 / 2) (φ' := fun u => inner ℝ (γe u) (γe' u))
      (φ'' := fun u => ‖γe' u‖ ^ 2 + inner ℝ (γe u) (γe'' u))
      (fun u hu => ((hE.hasDeriv_γ u hu).norm_sq.div_const 2).congr_deriv (by ring))
      (fun u hu => hS.hasDeriv_inner hu)
      (fun u hu => by
        have := second_deriv_ge_offset (p := 0) hc₀ hC hM hconv' hg' hS hu
          (by rw [add_zero]; exact (hin u hu).2)
        simpa using this) hs ht
  have hab : 0 < b - a := by linarith
  have hRa : ‖γe a‖ = R := by rw [hea, hγa]
  have hRb : ‖γe b‖ = R := by rw [heb, hγb]
  -- outward derivatives at the two ends
  have hdb : 0 < inner ℝ (γe b) (γe' b) := by
    have := hT b hbW a haW
    rw [hRa, hRb] at this
    have hq : 0 < κ / 2 * (a - b) ^ 2 := by
      have : a - b ≠ 0 := by linarith
      positivity
    by_contra hn
    have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hn) (by linarith : a - b ≤ 0)
    linarith
  have hda : inner ℝ (γe a) (γe' a) < 0 := by
    have := hT a haW b hbW
    rw [hRa, hRb] at this
    have hq : 0 < κ / 2 * (b - a) ^ 2 := by
      have : b - a ≠ 0 := by linarith
      positivity
    by_contra hn
    have := mul_nonneg (not_lt.1 hn) hab.le
    linarith
  have hR0 : 0 ≤ R := hγa ▸ norm_nonneg _
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have htW : t ∈ Icc (a - τ) (b + τ) := ⟨by linarith [ht.1], ht.2⟩
    have := hT b hbW t htW
    rw [hRb] at this
    have h2 := mul_pos hdb (sub_pos.2 ht.1)
    have h3 := mul_nonneg hκ.le (sq_nonneg (t - b))
    have h1 : R ^ 2 < ‖γe t‖ ^ 2 := by linarith
    exact (pow_lt_pow_iff_left₀ hR0 (norm_nonneg _) two_ne_zero).1 h1
  · have htW : t ∈ Icc (a - τ) (b + τ) := ⟨ht.1, by linarith [ht.2]⟩
    have := hT a haW t htW
    rw [hRa] at this
    have h2 := mul_pos_of_neg_of_neg hda (sub_neg.2 ht.2)
    have h3 := mul_nonneg hκ.le (sq_nonneg (t - a))
    have h1 : R ^ 2 < ‖γe t‖ ^ 2 := by linarith
    exact (pow_lt_pow_iff_left₀ hR0 (norm_nonneg _) two_ne_zero).1 h1

end MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
