/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvature-Separated Sampling Bounds and Zero Sheet-Skip Certificates (`PR-V2B`)

Formalizes explicit curvature-and-separation constraint spacing bounds guaranteeing zero sheet
skips (`‖φ_h - φ‖_∞ < d_min / 2`) in 3D foliated scroll unwrapping:

1. **1D fiber & linear chord curvature error** (`chord_error_bound_Icc`,
   `chord_interpolation_error_le`, `chordInterp_error_le`): any `C²` error curve `e` on `[a, b]`
   with endpoint tolerance `δ` and `‖e''‖ ≤ K` satisfies
   `‖e t‖ ≤ δ + (1 / 2) * K * (t - a) * (b - t) ≤ δ + (1 / 8) * K * (b - a)²`.
   For noisy linear chord interpolation of `φ` with `‖φ''‖ ≤ κ`, `K = κ`.
2. **2D/3D simplex circumradius, quad-grid, and value+normal `h`-net bounds**
   (`norm_sub_taylor1_le`, `simplex_barycentric_quadratic_error_le`, `quad_cell_mem_closedBall`,
   `value_normal_hnet_error_le`): barycentric combinations of nodes in `closedBall c R` satisfy
   `‖e x‖ ≤ δ + (1 / 2) * K * (R² - ‖x - c‖²) ≤ δ + (1 / 2) * K * R²`, and anchor `h`-nets with
   gradient tolerance `δ₁` satisfy `‖e x‖ ≤ δ₀ + δ₁ * h + (1 / 2) * K * h²`.
3. **Zero sheet-skip theorem and explicit sampling spacing thresholds**
   (`zero_sheet_skip_of_half_separation`, `nearest_sheet_unique_of_half_separation`,
   `zero_sheet_skip_of_chord_spacing`, `zero_sheet_skip_of_linear_chord_spacing`,
   `zero_sheet_skip_of_simplex_spacing`, `zero_sheet_skip_of_quad_spacing`,
   `zero_sheet_skip_of_hnet_spacing`).
4. **Matching sharpness lower bounds** (`chord_error_tight`, `sheet_skip_boundary_tie`,
   `sheet_skip_concentric_shells`): a parabolic arc in `ℝ³` attains `(1 / 8) * K * h²` at the
   midpoint, and concentric spherical shells separated by `d_min` exhibit a tie at `d_min / 2` and
   a strict chord-midpoint sheet skip for every error `E ∈ (d_min / 2, 2 * d_min)`.

No mathematical novelty is claimed; the underlying Peano/Taylor quadratic error estimates and
half-reach tubular separation criterion are classical.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Geometry.Euclidean.SpiralSamplingZeroSkip3D

open Set Finset
open scoped Topology

/-- Ambient Euclidean 3-space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: 1D Linear Chord Interpolation and Sharp Curvature Error Bounds -/

/-- Linear (chord) interpolation between `y₀` at `a` and `y₁` at `b`, evaluated at `t`. -/
def chordInterp {F : Type*} [AddCommGroup F] [Module ℝ F]
    (a b : ℝ) (y₀ y₁ : F) (t : ℝ) : F :=
  ((b - t) / (b - a)) • y₀ + ((t - a) / (b - a)) • y₁

/-- Linear chord interpolation reproduces `y₀` at the left endpoint `a` when `a ≠ b`. -/
theorem chordInterp_left {F : Type*} [AddCommGroup F] [Module ℝ F]
    {a b : ℝ} (hab : a ≠ b) (y₀ y₁ : F) :
    chordInterp a b y₀ y₁ a = y₀ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [chordInterp, sub_self, zero_div, zero_smul, add_zero, div_self hba, one_smul]

/-- Linear chord interpolation reproduces `y₁` at the right endpoint `b` when `a ≠ b`. -/
theorem chordInterp_right {F : Type*} [AddCommGroup F] [Module ℝ F]
    {a b : ℝ} (hab : a ≠ b) (y₀ y₁ : F) :
    chordInterp a b y₀ y₁ b = y₁ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [chordInterp, sub_self, zero_div, zero_smul, zero_add, div_self hba, one_smul]

/-- Linear chord interpolation has constant slope `(b - a)⁻¹ • (y₁ - y₀)`. -/
theorem hasDerivAt_chordInterp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (y₀ y₁ : F) (t : ℝ) :
    HasDerivAt (chordInterp a b y₀ y₁) ((b - a)⁻¹ • (y₁ - y₀)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (b - s) / (b - a)) ((-1) / (b - a)) t :=
    ((hasDerivAt_id' t).const_sub b).div_const (b - a)
  have h2 : HasDerivAt (fun s : ℝ => (s - a) / (b - a)) (1 / (b - a)) t :=
    ((hasDerivAt_id' t).sub_const a).div_const (b - a)
  have hsum := (h1.smul_const y₀).fun_add (h2.smul_const y₁)
  unfold chordInterp
  convert hsum using 1
  rw [smul_sub, div_eq_mul_inv, div_eq_mul_inv, neg_one_mul, one_mul, neg_smul]
  abel

private lemma scalar_chord_error_bound_Icc
    {g g' g'' : ℝ → ℝ} {a b δ K : ℝ} (hlt : a < b)
    (hg_cont : ContinuousOn g (Icc a b))
    (hg1 : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hg2 : ∀ s ∈ Ioo a b, HasDerivAt g' (g'' s) s)
    (ha : g a ≤ δ) (hb : g b ≤ δ)
    (hK : ∀ s ∈ Ioo a b, -K ≤ g'' s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    g t ≤ δ + (1 / 2) * K * (t - a) * (b - t) := by
  let ψ : ℝ → ℝ := fun s => g s - (1 / 2) * K * (s - a) * (b - s)
  let ψ' : ℝ → ℝ := fun s => g' s - (1 / 2) * K * (a + b - 2 * s)
  let ψ'' : ℝ → ℝ := fun s => g'' s + K
  have hpoly : Continuous (fun s : ℝ => (1 / 2) * K * (s - a) * (b - s)) := by fun_prop
  have hψ_cont : ContinuousOn ψ (Icc a b) := hg_cont.fun_sub hpoly.continuousOn
  have hψ_deriv1 : ∀ s ∈ interior (Icc a b),
      HasDerivWithinAt ψ (ψ' s) (interior (Icc a b)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have h2a : HasDerivAt (fun x : ℝ => (1 / 2) * K * (x - a)) ((1 / 2) * K * 1) s :=
      ((hasDerivAt_id' s).sub_const a).const_mul ((1 / 2) * K)
    have h2b : HasDerivAt (fun x : ℝ => b - x) (-1) s := (hasDerivAt_id' s).const_sub b
    have h2 : HasDerivAt (fun x : ℝ => (1 / 2) * K * (x - a) * (b - x))
        ((1 / 2) * K * (a + b - 2 * s)) s := by
      convert h2a.fun_mul h2b using 1
      ring
    exact ((hg1 s hs).fun_sub h2).hasDerivWithinAt
  have hψ_deriv2 : ∀ s ∈ interior (Icc a b),
      HasDerivWithinAt ψ' (ψ'' s) (interior (Icc a b)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have h2a : HasDerivAt (fun x : ℝ => a + b - 2 * x) (-(2 * 1)) s :=
      ((hasDerivAt_id' s).const_mul 2).const_sub (a + b)
    have h2 : HasDerivAt (fun x : ℝ => (1 / 2) * K * (a + b - 2 * x)) (-K) s := by
      convert h2a.const_mul ((1 / 2) * K) using 1
      ring
    have hsub := (hg2 s hs).fun_sub h2
    rw [sub_neg_eq_add] at hsub
    exact hsub.hasDerivWithinAt
  have hψ_nonneg : ∀ s ∈ interior (Icc a b), 0 ≤ ψ'' s := by
    intro s hs
    rw [interior_Icc] at hs
    dsimp only [ψ'']
    linarith [hK s hs]
  have hconv : ConvexOn ℝ (Icc a b) ψ :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hψ_cont hψ_deriv1 hψ_deriv2 hψ_nonneg
  have hba : 0 < b - a := sub_pos.mpr hlt
  let w₀ : ℝ := (b - t) / (b - a)
  let w₁ : ℝ := (t - a) / (b - a)
  have hw₀ : 0 ≤ w₀ := div_nonneg (sub_nonneg.mpr ht.2) hba.le
  have hw₁ : 0 ≤ w₁ := div_nonneg (sub_nonneg.mpr ht.1) hba.le
  have hw_sum : w₀ + w₁ = 1 := by dsimp only [w₀, w₁]; field_simp [hba.ne']; ring
  have ht_comb : w₀ • a + w₁ • b = t := by
    dsimp only [w₀, w₁, smul_eq_mul]; field_simp [hba.ne']; ring
  have hineq := hconv.2 (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hw₀ hw₁ hw_sum
  rw [ht_comb] at hineq
  have hψa : ψ a ≤ δ := by dsimp only [ψ]; rw [sub_self, mul_zero, zero_mul, sub_zero]; exact ha
  have hψb : ψ b ≤ δ := by dsimp only [ψ]; rw [sub_self, mul_zero, sub_zero]; exact hb
  have hcomb_le : w₀ • ψ a + w₁ • ψ b ≤ δ := by
    simp only [smul_eq_mul]
    calc w₀ * ψ a + w₁ * ψ b
        ≤ w₀ * δ + w₁ * δ :=
          add_le_add (mul_le_mul_of_nonneg_left hψa hw₀) (mul_le_mul_of_nonneg_left hψb hw₁)
      _ = (w₀ + w₁) * δ := by ring
      _ = δ := by rw [hw_sum, one_mul]
  have hψt : g t - (1 / 2) * K * (t - a) * (b - t) = ψ t := rfl
  linarith

/-- **Sharp 1D fiber/chord curvature error bound on `[a, b]`.** If `e : ℝ → F` into a real inner
product space is continuous on `[a, b]`, twice differentiable on `(a, b)`, satisfies `‖e a‖ ≤ δ`,
`‖e b‖ ≤ δ`, and `‖e'' s‖ ≤ K` on `(a, b)`, then for every `t ∈ [a, b]`,
`‖e t‖ ≤ δ + (1 / 2) * K * (t - a) * (b - t)` and `‖e t‖ ≤ δ + (1 / 8) * K * (b - a) ^ 2`. -/
theorem chord_error_bound_Icc
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {e : ℝ → F} {a b δ K : ℝ}
    (he_cont : ContinuousOn e (Icc a b))
    (he_diff : DifferentiableOn ℝ e (Ioo a b))
    (he_diff2 : DifferentiableOn ℝ (deriv e) (Ioo a b))
    (ha : ‖e a‖ ≤ δ) (hb : ‖e b‖ ≤ δ)
    (hK : ∀ s ∈ Ioo a b, ‖deriv (deriv e) s‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖e t‖ ≤ δ + (1 / 2) * K * (t - a) * (b - t) ∧
      ‖e t‖ ≤ δ + (1 / 8) * K * (b - a) ^ 2 := by
  have hab : a ≤ b := ht.1.trans ht.2
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hta : t = a := le_antisymm ht.2 ht.1
    subst hta
    exact ⟨by simpa only [sub_self, mul_zero, add_zero] using ha,
      by simpa only [sub_self, sq, mul_zero, add_zero] using ha⟩
  · have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK _ hmid)
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans ha
    have hpt : ‖e t‖ ≤ δ + (1 / 2) * K * (t - a) * (b - t) := by
      by_cases het : e t = 0
      · rw [het, norm_zero]
        have h1 : 0 ≤ t - a := sub_nonneg.mpr ht.1
        have h2 : 0 ≤ b - t := sub_nonneg.mpr ht.2
        have hquad : 0 ≤ (1 / 2) * K * (t - a) * (b - t) := by positivity
        linarith
      · have hnorm_pos : 0 < ‖e t‖ := norm_pos_iff.mpr het
        let u : F := (‖e t‖)⁻¹ • e t
        have hu_norm : ‖u‖ = 1 := by
          dsimp only [u]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
            inv_mul_cancel₀ hnorm_pos.ne']
        let L : F →L[ℝ] ℝ := innerSL ℝ u
        have hL_abs : ∀ v : F, |L v| ≤ ‖v‖ := fun v => by
          dsimp only [L]
          rw [innerSL_apply_apply]
          exact (abs_real_inner_le_norm u v).trans_eq (by rw [hu_norm, one_mul])
        have hL_et : L (e t) = ‖e t‖ := by
          dsimp only [L, u]
          rw [innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
            ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
        have hsc := scalar_chord_error_bound_Icc (g := L ∘ e) (g' := L ∘ deriv e)
          (g'' := L ∘ deriv (deriv e)) (K := K) hlt (L.continuous.comp_continuousOn he_cont)
          (fun s hs => L.hasFDerivAt.comp_hasDerivAt s
            ((he_diff s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt)
          (fun s hs => L.hasFDerivAt.comp_hasDerivAt s
            ((he_diff2 s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt)
          ((le_abs_self _).trans ((hL_abs (e a)).trans ha))
          ((le_abs_self _).trans ((hL_abs (e b)).trans hb))
          (fun s hs => by
            have h1 := neg_le_of_abs_le (hL_abs (deriv (deriv e) s))
            have h2 := hK s hs
            dsimp only [Function.comp_apply]
            linarith)
          ht
        dsimp only [Function.comp_apply] at hsc
        rwa [hL_et] at hsc
    have hquad : (t - a) * (b - t) ≤ (1 / 4) * (b - a) ^ 2 := by
      nlinarith [sq_nonneg (2 * t - a - b)]
    have hKhalf : 0 ≤ (1 / 2) * K := by positivity
    have hstep : (1 / 2) * K * (t - a) * (b - t) ≤ (1 / 8) * K * (b - a) ^ 2 := by
      calc (1 / 2) * K * (t - a) * (b - t)
          = (1 / 2) * K * ((t - a) * (b - t)) := by ring
        _ ≤ (1 / 2) * K * ((1 / 4) * (b - a) ^ 2) := mul_le_mul_of_nonneg_left hquad hKhalf
        _ = (1 / 8) * K * (b - a) ^ 2 := by ring
    exact ⟨hpt, by linarith⟩

/-- **Theorem V2B.1 (1D fiber constraint spacing bound on `[0, h]`).** Combines the exact
parabolic profile `δ + (1 / 2) * K * t * (h - t)` and uniform bound `δ + (1 / 8) * K * h ^ 2`. -/
theorem chord_interpolation_error_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {e : ℝ → F} {h δ K : ℝ}
    (he_cont : ContinuousOn e (Icc 0 h))
    (he_diff : DifferentiableOn ℝ e (Ioo 0 h))
    (he_diff2 : DifferentiableOn ℝ (deriv e) (Ioo 0 h))
    (h0 : ‖e 0‖ ≤ δ) (hh : ‖e h‖ ≤ δ)
    (hK : ∀ s ∈ Ioo 0 h, ‖deriv (deriv e) s‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    ‖e t‖ ≤ δ + (1 / 2) * K * t * (h - t) ∧ ‖e t‖ ≤ δ + (1 / 8) * K * h ^ 2 := by
  simpa only [sub_zero] using chord_error_bound_Icc he_cont he_diff he_diff2 h0 hh hK ht

/-- **Noisy linear chord interpolation curvature bound.** If `φ` has `‖φ''‖ ≤ κ` on `(a, b)` and
the endpoint annotations satisfy `‖y₀ - φ a‖ ≤ δ`, `‖y₁ - φ b‖ ≤ δ`, then the linear chord
`chordInterp a b y₀ y₁` approximates `φ` within `δ + (1 / 8) * κ * (b - a) ^ 2`. -/
theorem chordInterp_error_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : ℝ → F} {a b δ κ : ℝ} {y₀ y₁ : F}
    (hab : a < b)
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_diff : DifferentiableOn ℝ φ (Ioo a b))
    (hφ_diff2 : DifferentiableOn ℝ (deriv φ) (Ioo a b))
    (h0 : ‖y₀ - φ a‖ ≤ δ) (h1 : ‖y₁ - φ b‖ ≤ δ)
    (hκ : ∀ s ∈ Ioo a b, ‖deriv (deriv φ) s‖ ≤ κ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖chordInterp a b y₀ y₁ t - φ t‖ ≤ δ + (1 / 2) * κ * (t - a) * (b - t) ∧
      ‖chordInterp a b y₀ y₁ t - φ t‖ ≤ δ + (1 / 8) * κ * (b - a) ^ 2 := by
  let e : ℝ → F := fun s => chordInterp a b y₀ y₁ s - φ s
  let c : F := (b - a)⁻¹ • (y₁ - y₀)
  have hc_diff : Differentiable ℝ (chordInterp a b y₀ y₁) :=
    fun s => (hasDerivAt_chordInterp a b y₀ y₁ s).differentiableAt
  have he_cont : ContinuousOn e (Icc a b) := hc_diff.continuous.continuousOn.fun_sub hφ_cont
  have he_diff : DifferentiableOn ℝ e (Ioo a b) := hc_diff.differentiableOn.fun_sub hφ_diff
  have hEq : ∀ s ∈ Ioo a b, deriv e s = c - deriv φ s := by
    intro s hs
    have hφ_at : DifferentiableAt ℝ φ s :=
      (hφ_diff s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
    dsimp only [e, c]
    rw [deriv_fun_sub (hc_diff s) hφ_at, (hasDerivAt_chordInterp a b y₀ y₁ s).deriv]
  have he_diff2 : DifferentiableOn ℝ (deriv e) (Ioo a b) :=
    ((differentiableOn_const c).fun_sub hφ_diff2).congr hEq
  have he_a : ‖e a‖ ≤ δ := by dsimp only [e]; rwa [chordInterp_left hab.ne]
  have he_b : ‖e b‖ ≤ δ := by dsimp only [e]; rwa [chordInterp_right hab.ne]
  have he_K : ∀ s ∈ Ioo a b, ‖deriv (deriv e) s‖ ≤ κ := by
    intro s hs
    have hEv : deriv e =ᶠ[𝓝 s] fun x => c - deriv φ x :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds hs, hEq⟩
    rw [hEv.deriv_eq, deriv_const_sub, norm_neg]
    exact hκ s hs
  exact chord_error_bound_Icc he_cont he_diff he_diff2 he_a he_b he_K ht

/-! ## Section 2: Simplex Circumradius, Quad-Grid, and Value+Normal `h`-Net Bounds -/

private lemma integral_one_sub_zero_one : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x - x * x / 2) (1 - t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id' t
    have h2 : HasDerivAt (fun x : ℝ => x * x / 2) ((1 * t + t * 1) / 2) t :=
      ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2
    convert h1.fun_sub h2 using 1
    ring
  have hcont : Continuous (fun t : ℝ => (1 : ℝ) - t) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  norm_num

/-- **Sharp first-order multivariate Taylor remainder.** If `e : E → F` is `C²` along the segment
`[x, x + v]` with `‖D² e‖ ≤ K`, then `‖e (x + v) - e x - fderiv ℝ e x v‖ ≤ (1 / 2) * K * ‖v‖²`. -/
theorem norm_sub_taylor1_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {e : E → F} {x v : E} {K : ℝ}
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 e (x + t • v))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 e (x + t • v)‖ ≤ K) :
    ‖e (x + v) - e x - fderiv ℝ e x v‖ ≤ (1 / 2) * K * ‖v‖ ^ 2 := by
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := e) (x := x) (y := v)
    (fun t ht => he t ht)
  have hsum : ∑ k ∈ Finset.range 2, (Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k e x (fun _ => v) =
      e x + fderiv ℝ e x v := by
    simp [Finset.sum_range_succ, iteratedFDeriv_one_apply]
  rw [hsum] at htaylor
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, Nat.reduceAdd] at htaylor
  have hrem : e (x + v) - e x - fderiv ℝ e x v =
      ∫ t in (0 : ℝ)..1, (1 - t) • iteratedFDeriv ℝ 2 e (x + t • v) (fun _ => v) := by
    rw [htaylor]; abel
  have hpt : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ‖(1 - t) • iteratedFDeriv ℝ 2 e (x + t • v) (fun _ => v)‖ ≤ (1 - t) * (K * ‖v‖ ^ 2) := by
    intro t ht
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h2 : ‖iteratedFDeriv ℝ 2 e (x + t • v) (fun _ => v)‖ ≤ K * ‖v‖ ^ 2 := by
      calc ‖iteratedFDeriv ℝ 2 e (x + t • v) (fun _ => v)‖
          ≤ ‖iteratedFDeriv ℝ 2 e (x + t • v)‖ * ∏ _i : Fin 2, ‖v‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 e (x + t • v)‖ * ‖v‖ ^ 2 := by simp only [Fin.prod_univ_two, sq]
        _ ≤ K * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hK t (Ioc_subset_Icc_self ht)) (sq_nonneg _)
    calc ‖(1 - t) • iteratedFDeriv ℝ 2 e (x + t • v) (fun _ => v)‖
        = (1 - t) * ‖iteratedFDeriv ℝ 2 e (x + t • v) (fun _ => v)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t]
      _ ≤ (1 - t) * (K * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h2 h1t
  have hg_cont : Continuous (fun t : ℝ => (1 - t) * (K * ‖v‖ ^ 2)) := by fun_prop
  rw [hrem]
  calc ‖∫ t in (0 : ℝ)..1, (1 - t) • iteratedFDeriv ℝ 2 e (x + t • v) (fun _ => v)‖
      ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (K * ‖v‖ ^ 2) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hpt)
          (hg_cont.intervalIntegrable 0 1)
    _ = (∫ t in (0 : ℝ)..1, (1 - t)) * (K * ‖v‖ ^ 2) :=
        intervalIntegral.integral_mul_const (K * ‖v‖ ^ 2) (fun t => 1 - t)
    _ = (1 / 2) * K * ‖v‖ ^ 2 := by rw [integral_one_sub_zero_one]; ring

/-- **Hilbert variance / circumcenter identity.** For any affine combination `x = ∑ w i • p i`
(`∑ w i = 1`) in a real inner product space,
`∑ w i * ‖p i - x‖² = ∑ w i * ‖p i - c‖² - ‖x - c‖²`. -/
theorem sum_weighted_norm_sq_sub_eq
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (w : ι → ℝ) (p : ι → E) (c x : E)
    (hw1 : ∑ i ∈ s, w i = 1) (hx : ∑ i ∈ s, w i • p i = x) :
    ∑ i ∈ s, w i * ‖p i - x‖ ^ 2 = (∑ i ∈ s, w i * ‖p i - c‖ ^ 2) - ‖x - c‖ ^ 2 := by
  have hzero : ∑ i ∈ s, w i • (p i - x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hx, ← Finset.sum_smul, hw1, one_smul, sub_self]
  have hterm : ∀ i, w i * ‖p i - c‖ ^ 2 =
      w i * ‖p i - x‖ ^ 2 + 2 * inner ℝ (w i • (p i - x)) (x - c) + w i * ‖x - c‖ ^ 2 := by
    intro i
    have hsplit : p i - c = (p i - x) + (x - c) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_smul_left]
    ring
  have hsum : ∑ i ∈ s, w i * ‖p i - c‖ ^ 2 =
      (∑ i ∈ s, w i * ‖p i - x‖ ^ 2) +
        2 * inner ℝ (∑ i ∈ s, w i • (p i - x)) (x - c) +
        (∑ i ∈ s, w i) * ‖x - c‖ ^ 2 := by
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_inner]
  rw [hzero, inner_zero_left, mul_zero, add_zero, hw1, one_mul] at hsum
  linarith

/-- **Theorem V2B.2 (2D/3D simplex circumradius quadratic interpolation bound).** If nodes `p i`
lie in `Metric.closedBall c R` with `‖e (p i)‖ ≤ δ`, `‖D² e‖ ≤ K` along each ray `[x, p i]`, and
`x = ∑ w i • p i` is a convex combination, then `‖e x‖` is bounded by
`δ + (1 / 2) * K * ∑ w i * ‖p i - x‖²`, by `δ + (1 / 2) * K * (R² - ‖x - c‖²)`, and by
`δ + (1 / 2) * K * R²`. -/
theorem simplex_barycentric_quadratic_error_le
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Finset ι} {w : ι → ℝ} {p : ι → E} {c x : E} {R δ K : ℝ} {e : E → F}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i • p i = x)
    (hp_ball : ∀ i ∈ s, p i ∈ Metric.closedBall c R)
    (he_diff : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 e (x + t • (p i - x)))
    (hK : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 e (x + t • (p i - x))‖ ≤ K)
    (hK0 : 0 ≤ K)
    (hδ : ∀ i ∈ s, ‖e (p i)‖ ≤ δ) :
    ‖e x‖ ≤ δ + (1 / 2) * K * ∑ i ∈ s, w i * ‖p i - x‖ ^ 2 ∧
      ‖e x‖ ≤ δ + (1 / 2) * K * (R ^ 2 - ‖x - c‖ ^ 2) ∧
      ‖e x‖ ≤ δ + (1 / 2) * K * R ^ 2 := by
  have hzero : ∑ i ∈ s, w i • (p i - x) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, hx, ← Finset.sum_smul, hw1, one_smul, sub_self]
  have hcomb : (∑ i ∈ s, w i • e (p i)) - e x =
      ∑ i ∈ s, w i • (e (p i) - e x - fderiv ℝ e x (p i - x)) := by
    have hlin : ∑ i ∈ s, w i • fderiv ℝ e x (p i - x) = 0 := by
      calc ∑ i ∈ s, w i • fderiv ℝ e x (p i - x)
          = ∑ i ∈ s, fderiv ℝ e x (w i • (p i - x)) :=
            Finset.sum_congr rfl fun i _ => (map_smul (fderiv ℝ e x) (w i) (p i - x)).symm
        _ = fderiv ℝ e x (∑ i ∈ s, w i • (p i - x)) :=
            (map_sum (fderiv ℝ e x) (fun i => w i • (p i - x)) s).symm
        _ = 0 := by rw [hzero, map_zero]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hlin, sub_zero]
  have hrem : ‖(∑ i ∈ s, w i • e (p i)) - e x‖ ≤
      (1 / 2) * K * ∑ i ∈ s, w i * ‖p i - x‖ ^ 2 := by
    rw [hcomb, Finset.mul_sum]
    refine (norm_sum_le s _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 i hi)]
    have hti := norm_sub_taylor1_le (he_diff i hi) (hK i hi)
    rw [add_sub_cancel] at hti
    exact (mul_le_mul_of_nonneg_left hti (hw0 i hi)).trans_eq (by ring)
  have hval : ‖∑ i ∈ s, w i • e (p i)‖ ≤ δ := by
    calc ‖∑ i ∈ s, w i • e (p i)‖
        ≤ ∑ i ∈ s, ‖w i • e (p i)‖ := norm_sum_le s _
      _ ≤ ∑ i ∈ s, w i * δ := Finset.sum_le_sum fun i hi => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 i hi)]
          exact mul_le_mul_of_nonneg_left (hδ i hi) (hw0 i hi)
      _ = (∑ i ∈ s, w i) * δ := (Finset.sum_mul s w δ).symm
      _ = δ := by rw [hw1, one_mul]
  have h1 : ‖e x‖ ≤ δ + (1 / 2) * K * ∑ i ∈ s, w i * ‖p i - x‖ ^ 2 := by
    have htri : ‖e x‖ ≤ ‖∑ i ∈ s, w i • e (p i)‖ + ‖(∑ i ∈ s, w i • e (p i)) - e x‖ := by
      calc ‖e x‖ = ‖(∑ i ∈ s, w i • e (p i)) - ((∑ i ∈ s, w i • e (p i)) - e x)‖ := by
            congr 1; abel
        _ ≤ ‖∑ i ∈ s, w i • e (p i)‖ + ‖(∑ i ∈ s, w i • e (p i)) - e x‖ := norm_sub_le _ _
    linarith
  have hball_sq : ∑ i ∈ s, w i * ‖p i - c‖ ^ 2 ≤ R ^ 2 := by
    calc ∑ i ∈ s, w i * ‖p i - c‖ ^ 2
        ≤ ∑ i ∈ s, w i * R ^ 2 := Finset.sum_le_sum fun i hi => by
            have hdist : ‖p i - c‖ ≤ R := by
              simpa only [Metric.mem_closedBall, dist_eq_norm] using hp_ball i hi
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (hw0 i hi)
      _ = (∑ i ∈ s, w i) * R ^ 2 := (Finset.sum_mul s w (R ^ 2)).symm
      _ = R ^ 2 := by rw [hw1, one_mul]
  have hvar := sum_weighted_norm_sq_sub_eq s w p c x hw1 hx
  have hKhalf : 0 ≤ (1 / 2) * K := by positivity
  have h2 : ‖e x‖ ≤ δ + (1 / 2) * K * (R ^ 2 - ‖x - c‖ ^ 2) := by
    have hle : ∑ i ∈ s, w i * ‖p i - x‖ ^ 2 ≤ R ^ 2 - ‖x - c‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle hKhalf
    linarith
  have h3 : ‖e x‖ ≤ δ + (1 / 2) * K * R ^ 2 := by
    have hsub : (1 / 2) * K * (R ^ 2 - ‖x - c‖ ^ 2) =
        (1 / 2) * K * R ^ 2 - (1 / 2) * K * ‖x - c‖ ^ 2 := by ring
    have hnonneg : 0 ≤ (1 / 2) * K * ‖x - c‖ ^ 2 := by positivity
    linarith
  exact ⟨h1, h2, h3⟩

/-- Every point of a 2D square quad-cell of side `h` centered at `c` lies in the closed ball
of circumradius `h / √2` around `c`. -/
theorem quad_cell_mem_closedBall {c x : EuclideanSpace ℝ (Fin 2)} {h : ℝ} (hh : 0 ≤ h)
    (hx : ∀ j : Fin 2, |x j - c j| ≤ h / 2) :
    x ∈ Metric.closedBall c (h / Real.sqrt 2) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hR0 : 0 ≤ h / Real.sqrt 2 := div_nonneg hh (Real.sqrt_nonneg 2)
  rw [← sq_le_sq₀ (norm_nonneg _) hR0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 : ((x - c) 0) ^ 2 ≤ (h / 2) ^ 2 := by
    rw [PiLp.sub_apply, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx 0) 2
  have h1 : ((x - c) 1) ^ 2 ≤ (h / 2) ^ 2 := by
    rw [PiLp.sub_apply, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx 1) 2
  have hsq2 : (h / Real.sqrt 2) ^ 2 = h ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : (h / 2) ^ 2 + (h / 2) ^ 2 = h ^ 2 / 2 := by ring
  linarith

/-- **Theorem V2B.3 (Value + normal/gradient constraint `h`-net bound).** If `‖x - x₀‖ ≤ h`,
`‖e x₀‖ ≤ δ₀`, `‖fderiv ℝ e x₀‖ ≤ δ₁`, and `‖D² e‖ ≤ K` along `[x₀, x]`, then
`‖e x‖ ≤ δ₀ + δ₁ * h + (1 / 2) * K * h ^ 2`. -/
theorem value_normal_hnet_error_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {e : E → F} {x₀ x : E} {h δ₀ δ₁ K : ℝ}
    (hx : ‖x - x₀‖ ≤ h)
    (hδ₀ : ‖e x₀‖ ≤ δ₀) (hδ₁ : ‖fderiv ℝ e x₀‖ ≤ δ₁)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 e (x₀ + t • (x - x₀)))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 e (x₀ + t • (x - x₀))‖ ≤ K) :
    ‖e x‖ ≤ δ₀ + δ₁ * h + (1 / 2) * K * h ^ 2 := by
  have hδ₁0 : 0 ≤ δ₁ := (norm_nonneg _).trans hδ₁
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (left_mem_Icc.mpr zero_le_one))
  have hrem := norm_sub_taylor1_le he hK
  rw [add_sub_cancel] at hrem
  have hlin : ‖fderiv ℝ e x₀ (x - x₀)‖ ≤ δ₁ * h :=
    ((fderiv ℝ e x₀).le_opNorm (x - x₀)).trans (mul_le_mul hδ₁ hx (norm_nonneg _) hδ₁0)
  have hquad : (1 / 2) * K * ‖x - x₀‖ ^ 2 ≤ (1 / 2) * K * h ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (by positivity)
  have htri : ‖e x‖ ≤
      ‖e x - e x₀ - fderiv ℝ e x₀ (x - x₀)‖ + ‖e x₀‖ + ‖fderiv ℝ e x₀ (x - x₀)‖ := by
    calc ‖e x‖
        = ‖(e x - e x₀ - fderiv ℝ e x₀ (x - x₀)) + e x₀ + fderiv ℝ e x₀ (x - x₀)‖ := by
          congr 1; abel
      _ ≤ ‖(e x - e x₀ - fderiv ℝ e x₀ (x - x₀)) + e x₀‖ + ‖fderiv ℝ e x₀ (x - x₀)‖ :=
          norm_add_le _ _
      _ ≤ ‖e x - e x₀ - fderiv ℝ e x₀ (x - x₀)‖ + ‖e x₀‖ + ‖fderiv ℝ e x₀ (x - x₀)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
  linarith

/-! ## Section 3: Zero Sheet-Skip Criterion and Explicit Sampling Thresholds (`V2B.4`) -/

/-- **Zero sheet-skip criterion (half-separation margin).** If distinct foliation sheets `S j`,
`S k` are separated by at least `d_min` under `φ`, and an approximation `y` of `φ p` (`p ∈ S k`)
has error strictly less than `d_min / 2`, then `y` is strictly closer to `φ p` than to any point
`φ q` on any other sheet `S j` (`j ≠ k`). -/
theorem zero_sheet_skip_of_half_separation
    {U ι F : Type*} [NormedAddCommGroup F]
    {S : ι → Set U} {φ : U → F} {d_min : ℝ}
    (hsep : ∀ ⦃j k : ι⦄, j ≠ k → ∀ ⦃p : U⦄, p ∈ S k → ∀ ⦃q : U⦄, q ∈ S j →
      d_min ≤ ‖φ p - φ q‖)
    {k : ι} {p : U} (hp : p ∈ S k) {y : F}
    (herr : ‖y - φ p‖ < d_min / 2) :
    ∀ ⦃j : ι⦄, j ≠ k → ∀ ⦃q : U⦄, q ∈ S j → ‖y - φ p‖ < ‖y - φ q‖ := by
  intro j hjk q hq
  have hdist : d_min ≤ ‖φ p - φ q‖ := hsep hjk hp hq
  have htri : ‖φ p - φ q‖ ≤ ‖y - φ p‖ + ‖y - φ q‖ := by
    calc ‖φ p - φ q‖ = ‖-(y - φ p) + (y - φ q)‖ := by congr 1; abel
      _ ≤ ‖-(y - φ p)‖ + ‖y - φ q‖ := norm_add_le _ _
      _ = ‖y - φ p‖ + ‖y - φ q‖ := by rw [norm_neg]
  linarith

/-- **Unique nearest-sheet index recovery.** For an indexed sheet family `φ : ι → U → F` with
separation `‖φ k u - φ j u‖ ≥ d_min` for `j ≠ k`, any estimate `y` with `‖y - φ k u‖ < d_min / 2`
uniquely recovers the true sheet index `k` under nearest-sheet assignment. -/
theorem nearest_sheet_unique_of_half_separation
    {U ι F : Type*} [NormedAddCommGroup F]
    {φ : ι → U → F} {u : U} {d_min : ℝ}
    (hsep : ∀ ⦃j k : ι⦄, j ≠ k → d_min ≤ ‖φ k u - φ j u‖)
    {k : ι} {y : F} (herr : ‖y - φ k u‖ < d_min / 2) :
    ∀ ⦃j : ι⦄, ‖y - φ j u‖ ≤ ‖y - φ k u‖ → j = k := by
  intro j hj
  by_contra hjk
  have hdist : d_min ≤ ‖φ k u - φ j u‖ := hsep hjk
  have htri : ‖φ k u - φ j u‖ ≤ ‖y - φ k u‖ + ‖y - φ j u‖ := by
    calc ‖φ k u - φ j u‖ = ‖-(y - φ k u) + (y - φ j u)‖ := by congr 1; abel
      _ ≤ ‖-(y - φ k u)‖ + ‖y - φ j u‖ := norm_add_le _ _
      _ = ‖y - φ k u‖ + ‖y - φ j u‖ := by rw [norm_neg]
  linarith

/-- Algebraic 1D chord spacing threshold: `h < √(4 * (d_min - 2 * δ) / K)` implies
`δ + (1 / 8) * K * h ^ 2 < d_min / 2`. -/
theorem chord_spacing_lt_half_separation
    {h d_min δ K : ℝ} (hh0 : 0 ≤ h) (hK : 0 < K)
    (hh : h < Real.sqrt (4 * (d_min - 2 * δ) / K)) :
    δ + (1 / 8) * K * h ^ 2 < d_min / 2 := by
  have hmul : K * h ^ 2 < 4 * (d_min - 2 * δ) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp ((Real.lt_sqrt hh0).mp hh)
  have hassoc : (1 / 8) * K * h ^ 2 = (1 / 8) * (K * h ^ 2) := by ring
  linarith

/-- Algebraic 1D spacing threshold for `K = 2 * κ_max`: `h < √(2 * (d_min - 2 * δ) / κ_max)`
implies `δ + (1 / 8) * (2 * κ_max) * h ^ 2 < d_min / 2`. -/
theorem chord_spacing_lt_half_separation_two_kappa
    {h d_min δ κ_max : ℝ} (hh0 : 0 ≤ h) (hκ : 0 < κ_max)
    (hh : h < Real.sqrt (2 * (d_min - 2 * δ) / κ_max)) :
    δ + (1 / 8) * (2 * κ_max) * h ^ 2 < d_min / 2 := by
  have hEq : 2 * (d_min - 2 * δ) / κ_max = 4 * (d_min - 2 * δ) / (2 * κ_max) := by
    field_simp [hκ.ne']
    ring
  rw [hEq] at hh
  exact chord_spacing_lt_half_separation hh0 (by positivity) hh

/-- Algebraic 2D quad-grid spacing threshold for `K = 2 * κ_max`:
`h < √((d_min - 2 * δ) / κ_max)` implies `δ + (1 / 2) * (2 * κ_max) * (h / √2)² < d_min / 2`. -/
theorem quad_spacing_lt_half_separation
    {h d_min δ κ_max : ℝ} (hh0 : 0 ≤ h) (hκ : 0 < κ_max)
    (hh : h < Real.sqrt ((d_min - 2 * δ) / κ_max)) :
    δ + (1 / 2) * (2 * κ_max) * (h / Real.sqrt 2) ^ 2 < d_min / 2 := by
  have hmul : κ_max * h ^ 2 < d_min - 2 * δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hκ).mp ((Real.lt_sqrt hh0).mp hh)
  have hsq2 : (h / Real.sqrt 2) ^ 2 = h ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hrew : (1 / 2) * (2 * κ_max) * (h / Real.sqrt 2) ^ 2 = (1 / 2) * (κ_max * h ^ 2) := by
    rw [hsq2]; ring
  linarith

/-- Algebraic value+normal `h`-net spacing threshold:
`h < (-δ₁ + √(δ₁² + K * (d_min - 2 * δ₀))) / K` implies
`δ₀ + δ₁ * h + (1 / 2) * K * h² < d_min / 2`. -/
theorem hnet_spacing_lt_half_separation
    {h d_min δ₀ δ₁ K : ℝ} (hh0 : 0 ≤ h) (hδ₁ : 0 ≤ δ₁) (hK : 0 < K)
    (hh : h < (-δ₁ + Real.sqrt (δ₁ ^ 2 + K * (d_min - 2 * δ₀))) / K) :
    δ₀ + δ₁ * h + (1 / 2) * K * h ^ 2 < d_min / 2 := by
  have h1 : h * K < -δ₁ + Real.sqrt (δ₁ ^ 2 + K * (d_min - 2 * δ₀)) := (lt_div_iff₀ hK).mp hh
  have h2 : K * h + δ₁ < Real.sqrt (δ₁ ^ 2 + K * (d_min - 2 * δ₀)) := by
    linarith [mul_comm h K]
  have h3 : (K * h + δ₁) ^ 2 < δ₁ ^ 2 + K * (d_min - 2 * δ₀) :=
    (Real.lt_sqrt (by positivity)).mp h2
  have hid : (K * h + δ₁) ^ 2 - (δ₁ ^ 2 + K * (d_min - 2 * δ₀)) =
      2 * K * (δ₀ + δ₁ * h + (1 / 2) * K * h ^ 2 - d_min / 2) := by ring
  have hneg : 2 * K * (δ₀ + δ₁ * h + (1 / 2) * K * h ^ 2 - d_min / 2) < 0 := by linarith
  have h2K : 0 < 2 * K := by linarith
  have hlt : δ₀ + δ₁ * h + (1 / 2) * K * h ^ 2 - d_min / 2 < 0 := by
    by_contra hge
    have hmul := mul_nonneg h2K.le (le_of_not_gt hge)
    linarith
  linarith

private lemma norm_iteratedFDeriv2_sub_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ φ_h : E → F} {y : E} {κ_max : ℝ}
    (hφ : ContDiffAt ℝ 2 φ y) (hφ_h : ContDiffAt ℝ 2 φ_h y)
    (hκ_φ : ‖iteratedFDeriv ℝ 2 φ y‖ ≤ κ_max) (hκ_φ_h : ‖iteratedFDeriv ℝ 2 φ_h y‖ ≤ κ_max) :
    ‖iteratedFDeriv ℝ 2 (φ_h - φ) y‖ ≤ 2 * κ_max := by
  rw [iteratedFDeriv_sub_apply (i := 2) hφ_h hφ]
  have htri := norm_sub_le (iteratedFDeriv ℝ 2 φ_h y) (iteratedFDeriv ℝ 2 φ y)
  linarith

/-- **Theorem V2B.4a (Zero sheet-skip theorem for 1D `C²` fiber fits).** If `φ` and `φ_h` both have
second derivative bounded by `κ_max` on `(a, b)` with `b - a ≤ h`, match within `δ` at `a` and `b`,
and `h < √(2 * (d_min - 2 * δ) / κ_max)`, then `‖φ_h t - φ t‖ < d_min / 2` on `[a, b]` and zero
sheet skips occur. -/
theorem zero_sheet_skip_of_chord_spacing
    {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : ι → Set ℝ} {φ φ_h : ℝ → F} {a b h d_min δ κ_max : ℝ}
    (hba : b - a ≤ h) (hh0 : 0 ≤ h) (hκ : 0 < κ_max)
    (hh : h < Real.sqrt (2 * (d_min - 2 * δ) / κ_max))
    (hφ_cont : ContinuousOn φ (Icc a b)) (hφ_h_cont : ContinuousOn φ_h (Icc a b))
    (hφ_diff : DifferentiableOn ℝ φ (Ioo a b)) (hφ_h_diff : DifferentiableOn ℝ φ_h (Ioo a b))
    (hφ_diff2 : DifferentiableOn ℝ (deriv φ) (Ioo a b))
    (hφ_h_diff2 : DifferentiableOn ℝ (deriv φ_h) (Ioo a b))
    (ha : ‖φ_h a - φ a‖ ≤ δ) (hb : ‖φ_h b - φ b‖ ≤ δ)
    (hκ_φ : ∀ s ∈ Ioo a b, ‖deriv (deriv φ) s‖ ≤ κ_max)
    (hκ_φ_h : ∀ s ∈ Ioo a b, ‖deriv (deriv φ_h) s‖ ≤ κ_max)
    (hsep : ∀ ⦃j k : ι⦄, j ≠ k → ∀ ⦃p : ℝ⦄, p ∈ S k → ∀ ⦃q : ℝ⦄, q ∈ S j →
      d_min ≤ ‖φ p - φ q‖) :
    (∀ t ∈ Icc a b, ‖φ_h t - φ t‖ < d_min / 2) ∧
      (∀ ⦃k : ι⦄ ⦃t : ℝ⦄, t ∈ Icc a b → t ∈ S k →
        ∀ ⦃j : ι⦄, j ≠ k → ∀ ⦃q : ℝ⦄, q ∈ S j → ‖φ_h t - φ t‖ < ‖φ_h t - φ q‖) := by
  let e : ℝ → F := fun s => φ_h s - φ s
  have he_cont : ContinuousOn e (Icc a b) := hφ_h_cont.fun_sub hφ_cont
  have he_diff : DifferentiableOn ℝ e (Ioo a b) := hφ_h_diff.fun_sub hφ_diff
  have hEq : ∀ s ∈ Ioo a b, deriv e s = deriv φ_h s - deriv φ s := fun s hs =>
    deriv_fun_sub ((hφ_h_diff s hs).differentiableAt (isOpen_Ioo.mem_nhds hs))
      ((hφ_diff s hs).differentiableAt (isOpen_Ioo.mem_nhds hs))
  have he_diff2 : DifferentiableOn ℝ (deriv e) (Ioo a b) :=
    (hφ_h_diff2.fun_sub hφ_diff2).congr hEq
  have he_K : ∀ s ∈ Ioo a b, ‖deriv (deriv e) s‖ ≤ 2 * κ_max := by
    intro s hs
    have hEv : deriv e =ᶠ[𝓝 s] fun x => deriv φ_h x - deriv φ x :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds hs, hEq⟩
    rw [hEv.deriv_eq,
      deriv_fun_sub ((hφ_h_diff2 s hs).differentiableAt (isOpen_Ioo.mem_nhds hs))
        ((hφ_diff2 s hs).differentiableAt (isOpen_Ioo.mem_nhds hs))]
    have htri := norm_sub_le (deriv (deriv φ_h) s) (deriv (deriv φ) s)
    linarith [hκ_φ s hs, hκ_φ_h s hs]
  have herr : ∀ t ∈ Icc a b, ‖φ_h t - φ t‖ < d_min / 2 := by
    intro t ht
    have hbound := (chord_error_bound_Icc he_cont he_diff he_diff2 ha hb he_K ht).2
    have hsq : (b - a) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr (ht.1.trans ht.2)) hba 2
    have hmono : (1 / 8) * (2 * κ_max) * (b - a) ^ 2 ≤ (1 / 8) * (2 * κ_max) * h ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hlt := chord_spacing_lt_half_separation_two_kappa hh0 hκ hh
    change ‖e t‖ < d_min / 2
    linarith
  exact ⟨herr, fun k t ht htS => zero_sheet_skip_of_half_separation hsep htS (herr t ht)⟩

/-- **Theorem V2B.4b (Zero sheet-skip theorem for noisy linear chord interpolation).** Because a
linear chord has zero second derivative, the sharper spacing threshold
`h < √(4 * (d_min - 2 * δ) / κ_max)` guarantees `‖chordInterp a b y₀ y₁ t - φ t‖ < d_min / 2`
and zero sheet skips. -/
theorem zero_sheet_skip_of_linear_chord_spacing
    {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : ι → Set ℝ} {φ : ℝ → F} {a b h d_min δ κ_max : ℝ} {y₀ y₁ : F}
    (hab : a < b) (hba : b - a ≤ h) (hκ : 0 < κ_max)
    (hh : h < Real.sqrt (4 * (d_min - 2 * δ) / κ_max))
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_diff : DifferentiableOn ℝ φ (Ioo a b))
    (hφ_diff2 : DifferentiableOn ℝ (deriv φ) (Ioo a b))
    (h0 : ‖y₀ - φ a‖ ≤ δ) (h1 : ‖y₁ - φ b‖ ≤ δ)
    (hκ_φ : ∀ s ∈ Ioo a b, ‖deriv (deriv φ) s‖ ≤ κ_max)
    (hsep : ∀ ⦃j k : ι⦄, j ≠ k → ∀ ⦃p : ℝ⦄, p ∈ S k → ∀ ⦃q : ℝ⦄, q ∈ S j →
      d_min ≤ ‖φ p - φ q‖) :
    (∀ t ∈ Icc a b, ‖chordInterp a b y₀ y₁ t - φ t‖ < d_min / 2) ∧
      (∀ ⦃k : ι⦄ ⦃t : ℝ⦄, t ∈ Icc a b → t ∈ S k →
        ∀ ⦃j : ι⦄, j ≠ k → ∀ ⦃q : ℝ⦄, q ∈ S j →
          ‖chordInterp a b y₀ y₁ t - φ t‖ < ‖chordInterp a b y₀ y₁ t - φ q‖) := by
  have hh0 : 0 ≤ h := (sub_nonneg.mpr hab.le).trans hba
  have herr : ∀ t ∈ Icc a b, ‖chordInterp a b y₀ y₁ t - φ t‖ < d_min / 2 := by
    intro t ht
    have hbound := (chordInterp_error_le hab hφ_cont hφ_diff hφ_diff2 h0 h1 hκ_φ ht).2
    have hsq : (b - a) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hab.le) hba 2
    have hmono : (1 / 8) * κ_max * (b - a) ^ 2 ≤ (1 / 8) * κ_max * h ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hlt := chord_spacing_lt_half_separation hh0 hκ hh
    linarith
  exact ⟨herr, fun k t ht htS => zero_sheet_skip_of_half_separation hsep htS (herr t ht)⟩

/-- **Theorem V2B.4c (Zero sheet-skip theorem on a simplex/quad cell of circumradius `R`).**
If `φ, φ_h` have `‖D² φ‖, ‖D² φ_h‖ ≤ κ_max`, nodes `p i ∈ Metric.closedBall c R` satisfy
`‖φ_h (p i) - φ (p i)‖ ≤ δ`, `x = ∑ w i • p i` is a convex combination, and
`R < √((d_min - 2 * δ) / (2 * κ_max))`, then `‖φ_h x - φ x‖ < d_min / 2` and zero sheet skips
occur at `x`. -/
theorem zero_sheet_skip_of_simplex_spacing
    {E F α ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : ι → Set E} {φ φ_h : E → F} {s : Finset α} {w : α → ℝ} {p : α → E}
    {c x : E} {R d_min δ κ_max : ℝ} {k : ι}
    (hR0 : 0 ≤ R) (hκ : 0 < κ_max)
    (hR : R < Real.sqrt ((d_min - 2 * δ) / (2 * κ_max)))
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i • p i = x) (hxS : x ∈ S k)
    (hp_ball : ∀ i ∈ s, p i ∈ Metric.closedBall c R)
    (hφ_diff : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ (x + t • (p i - x)))
    (hφ_h_diff : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ_h (x + t • (p i - x)))
    (hκ_φ : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 φ (x + t • (p i - x))‖ ≤ κ_max)
    (hκ_φ_h : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 φ_h (x + t • (p i - x))‖ ≤ κ_max)
    (hδ : ∀ i ∈ s, ‖φ_h (p i) - φ (p i)‖ ≤ δ)
    (hsep : ∀ ⦃j m : ι⦄, j ≠ m → ∀ ⦃u : E⦄, u ∈ S m → ∀ ⦃q : E⦄, q ∈ S j →
      d_min ≤ ‖φ u - φ q‖) :
    ‖φ_h x - φ x‖ < d_min / 2 ∧
      ∀ ⦃j : ι⦄, j ≠ k → ∀ ⦃q : E⦄, q ∈ S j → ‖φ_h x - φ x‖ < ‖φ_h x - φ q‖ := by
  have hbound := (simplex_barycentric_quadratic_error_le (e := φ_h - φ) hw0 hw1 hx hp_ball
    (fun i hi t ht => (hφ_h_diff i hi t ht).sub (hφ_diff i hi t ht))
    (fun i hi t ht => norm_iteratedFDeriv2_sub_le (hφ_diff i hi t ht) (hφ_h_diff i hi t ht)
      (hκ_φ i hi t ht) (hκ_φ_h i hi t ht))
    (by positivity) hδ).2.2
  have hmul : (2 * κ_max) * R ^ 2 < d_min - 2 * δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < 2 * κ_max)).mp ((Real.lt_sqrt hR0).mp hR)
  have hrew : (1 / 2) * (2 * κ_max) * R ^ 2 = (1 / 2) * ((2 * κ_max) * R ^ 2) := by ring
  have herr : ‖φ_h x - φ x‖ < d_min / 2 := by
    change ‖(φ_h - φ) x‖ < d_min / 2
    linarith
  exact ⟨herr, zero_sheet_skip_of_half_separation hsep hxS herr⟩

/-- **Theorem V2B.4d (Zero sheet-skip theorem on a 2D square quad-grid of side `h`).**
If nodes `p i` lie in the square `[c 0 - h/2, c 0 + h/2] × [c 1 - h/2, c 1 + h/2]` and
`h < √((d_min - 2 * δ) / κ_max)`, then `‖φ_h x - φ x‖ < d_min / 2` and zero sheet skips occur. -/
theorem zero_sheet_skip_of_quad_spacing
    {F α ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : ι → Set (EuclideanSpace ℝ (Fin 2))} {φ φ_h : EuclideanSpace ℝ (Fin 2) → F}
    {s : Finset α} {w : α → ℝ} {p : α → EuclideanSpace ℝ (Fin 2)}
    {c x : EuclideanSpace ℝ (Fin 2)} {h d_min δ κ_max : ℝ} {k : ι}
    (hh0 : 0 ≤ h) (hκ : 0 < κ_max)
    (hh : h < Real.sqrt ((d_min - 2 * δ) / κ_max))
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i • p i = x) (hxS : x ∈ S k)
    (hp_quad : ∀ i ∈ s, ∀ j : Fin 2, |p i j - c j| ≤ h / 2)
    (hφ_diff : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ (x + t • (p i - x)))
    (hφ_h_diff : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ_h (x + t • (p i - x)))
    (hκ_φ : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 φ (x + t • (p i - x))‖ ≤ κ_max)
    (hκ_φ_h : ∀ i ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 φ_h (x + t • (p i - x))‖ ≤ κ_max)
    (hδ : ∀ i ∈ s, ‖φ_h (p i) - φ (p i)‖ ≤ δ)
    (hsep : ∀ ⦃j m : ι⦄, j ≠ m → ∀ ⦃u : EuclideanSpace ℝ (Fin 2)⦄, u ∈ S m →
      ∀ ⦃q : EuclideanSpace ℝ (Fin 2)⦄, q ∈ S j → d_min ≤ ‖φ u - φ q‖) :
    ‖φ_h x - φ x‖ < d_min / 2 ∧
      ∀ ⦃j : ι⦄, j ≠ k → ∀ ⦃q : EuclideanSpace ℝ (Fin 2)⦄, q ∈ S j →
        ‖φ_h x - φ x‖ < ‖φ_h x - φ q‖ := by
  have hR0 : 0 ≤ h / Real.sqrt 2 := div_nonneg hh0 (Real.sqrt_nonneg 2)
  have hR : h / Real.sqrt 2 < Real.sqrt ((d_min - 2 * δ) / (2 * κ_max)) := by
    rw [Real.lt_sqrt hR0, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : h ^ 2 < (d_min - 2 * δ) / κ_max := (Real.lt_sqrt hh0).mp hh
    have hdiv : (d_min - 2 * δ) / (2 * κ_max) = ((d_min - 2 * δ) / κ_max) / 2 := by ring
    linarith
  exact zero_sheet_skip_of_simplex_spacing hR0 hκ hR hw0 hw1 hx hxS
    (fun i hi => quad_cell_mem_closedBall hh0 (hp_quad i hi))
    hφ_diff hφ_h_diff hκ_φ hκ_φ_h hδ hsep

/-- **Theorem V2B.4e (Zero sheet-skip theorem for value + normal/gradient `h`-nets).**
Under `‖x - x₀‖ ≤ h`, `‖φ_h x₀ - φ x₀‖ ≤ δ₀`, `‖fderiv ℝ φ_h x₀ - fderiv ℝ φ x₀‖ ≤ δ₁`,
`‖D² φ‖, ‖D² φ_h‖ ≤ κ_max`, and `h < (-δ₁ + √(δ₁² + 2 * κ_max * (d_min - 2 * δ₀))) / (2 * κ_max)`,
`‖φ_h x - φ x‖ < d_min / 2` and zero sheet skips occur at `x`. -/
theorem zero_sheet_skip_of_hnet_spacing
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : ι → Set E} {φ φ_h : E → F} {x₀ x : E} {h d_min δ₀ δ₁ κ_max : ℝ} {k : ι}
    (hx : ‖x - x₀‖ ≤ h) (hxS : x ∈ S k) (hκ : 0 < κ_max)
    (hh : h < (-δ₁ + Real.sqrt (δ₁ ^ 2 + 2 * κ_max * (d_min - 2 * δ₀))) / (2 * κ_max))
    (hδ₀ : ‖φ_h x₀ - φ x₀‖ ≤ δ₀) (hδ₁ : ‖fderiv ℝ φ_h x₀ - fderiv ℝ φ x₀‖ ≤ δ₁)
    (hφ_diff : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ (x₀ + t • (x - x₀)))
    (hφ_h_diff : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ_h (x₀ + t • (x - x₀)))
    (hκ_φ : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 φ (x₀ + t • (x - x₀))‖ ≤ κ_max)
    (hκ_φ_h : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 φ_h (x₀ + t • (x - x₀))‖ ≤ κ_max)
    (hsep : ∀ ⦃j m : ι⦄, j ≠ m → ∀ ⦃u : E⦄, u ∈ S m → ∀ ⦃q : E⦄, q ∈ S j →
      d_min ≤ ‖φ u - φ q‖) :
    ‖φ_h x - φ x‖ < d_min / 2 ∧
      ∀ ⦃j : ι⦄, j ≠ k → ∀ ⦃q : E⦄, q ∈ S j → ‖φ_h x - φ x‖ < ‖φ_h x - φ q‖ := by
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hφ_at0 : ContDiffAt ℝ 2 φ x₀ := by simpa only [zero_smul, add_zero] using hφ_diff 0 h0mem
  have hφ_h_at0 : ContDiffAt ℝ 2 φ_h x₀ := by
    simpa only [zero_smul, add_zero] using hφ_h_diff 0 h0mem
  have hfderiv_e : ‖fderiv ℝ (φ_h - φ) x₀‖ ≤ δ₁ := by
    rw [fderiv_sub (hφ_h_at0.differentiableAt (by norm_num))
      (hφ_at0.differentiableAt (by norm_num))]
    exact hδ₁
  have hbound := value_normal_hnet_error_le (e := φ_h - φ) hx hδ₀ hfderiv_e
    (fun t ht => (hφ_h_diff t ht).sub (hφ_diff t ht))
    (fun t ht => norm_iteratedFDeriv2_sub_le (hφ_diff t ht) (hφ_h_diff t ht)
      (hκ_φ t ht) (hκ_φ_h t ht))
  have hlt := hnet_spacing_lt_half_separation ((norm_nonneg _).trans hx) ((norm_nonneg _).trans hδ₁)
    (by positivity : 0 < 2 * κ_max) hh
  have herr : ‖φ_h x - φ x‖ < d_min / 2 := by
    change ‖(φ_h - φ) x‖ < d_min / 2
    linarith
  exact ⟨herr, zero_sheet_skip_of_half_separation hsep hxS herr⟩

/-! ## Section 4: Matching Sharpness Lower Bounds and Sheet-Skip Counterexamples -/

/-- Parabolic arc in `E3` vanishing at `0` and `h` with constant second derivative norm `K`. -/
def parabolicArc (K h : ℝ) (t : ℝ) : E3 :=
  ((1 / 2) * K * t * (h - t)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma hasDerivAt_parabolicArc (K h t : ℝ) :
    HasDerivAt (parabolicArc K h)
      (((1 / 2) * K * (h - 2 * t)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun x : ℝ => (1 / 2) * K * x) ((1 / 2) * K * 1) t :=
    (hasDerivAt_id' t).const_mul ((1 / 2) * K)
  have h2 : HasDerivAt (fun x : ℝ => h - x) (-1) t := (hasDerivAt_id' t).const_sub h
  have hprod : HasDerivAt (fun x : ℝ => (1 / 2) * K * x * (h - x))
      ((1 / 2) * K * (h - 2 * t)) t := by
    convert h1.fun_mul h2 using 1
    ring
  exact hprod.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

/-- Exact constant second derivative of `parabolicArc K h`. -/
theorem deriv2_parabolicArc (K h t : ℝ) :
    deriv (deriv (parabolicArc K h)) t = (-K) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have h1 : deriv (parabolicArc K h) =
      fun x => ((1 / 2) * K * (h - 2 * x)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
    deriv_eq (hasDerivAt_parabolicArc K h)
  rw [h1]
  have h2a : HasDerivAt (fun x : ℝ => h - 2 * x) (-(2 * 1)) t :=
    ((hasDerivAt_id' t).const_mul 2).const_sub h
  have h2b : HasDerivAt (fun x : ℝ => (1 / 2) * K * (h - 2 * x)) (-K) t := by
    convert h2a.const_mul ((1 / 2) * K) using 1
    ring
  exact (h2b.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).deriv

/-- **Sharpness of the `1 / 8` chord curvature constant.** For every `K ≥ 0` and `h : ℝ`,
`parabolicArc K h` vanishes at `0` and `h`, has `‖e'' t‖ = K` everywhere, and attains the exact
midpoint error `‖e (h / 2)‖ = (1 / 8) * K * h ^ 2`. -/
theorem chord_error_tight {K h : ℝ} (hK : 0 ≤ K) :
    parabolicArc K h 0 = 0 ∧
      parabolicArc K h h = 0 ∧
      (∀ t : ℝ, ‖deriv (deriv (parabolicArc K h)) t‖ = K) ∧
      ‖parabolicArc K h (h / 2)‖ = (1 / 8) * K * h ^ 2 := by
  have he0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  refine ⟨by simp [parabolicArc], by simp [parabolicArc], fun t => ?_, ?_⟩
  · rw [deriv2_parabolicArc, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hK]
  · rw [parabolicArc, norm_smul, he0, mul_one, Real.norm_eq_abs]
    have hval : (1 / 2) * K * (h / 2) * (h - h / 2) = (1 / 8) * K * h ^ 2 := by ring
    rw [hval, abs_of_nonneg (by positivity)]

private lemma norm_sq_e0_e1_comb (a b : ℝ) :
    ‖a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
  have he0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := horth.1 0
  have he1 : ‖EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ = 1 := horth.1 1
  have h01 : inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = 0 := horth.2 (by decide)
  rw [norm_add_sq_real, norm_smul, norm_smul, he0, he1, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, h01]
  ring

private lemma concentric_chord_geometry {d_min E : ℝ}
    (hd : 0 < d_min) (hE0 : 0 < E) (hEhi : E < 2 * d_min) :
    ∃ (S_out S_in : Set E3) (p_minus p_plus p_mid q_mid : E3),
      (∀ p ∈ S_out, ∀ q ∈ S_in, d_min ≤ ‖p - q‖) ∧
      p_minus ∈ S_out ∧ p_plus ∈ S_out ∧ p_mid ∈ S_out ∧ q_mid ∈ S_in ∧
      ‖chordInterp 0 1 p_minus p_plus (1 / 2) - p_mid‖ = E ∧
      ‖chordInterp 0 1 p_minus p_plus (1 / 2) - q_mid‖ = |d_min - E| := by
  let S_out : Set E3 := {p | ‖p‖ = 2 * d_min}
  let S_in : Set E3 := {q | ‖q‖ = d_min}
  let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e1 : E3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let s : ℝ := Real.sqrt ((2 * d_min) ^ 2 - (2 * d_min - E) ^ 2)
  let p_minus : E3 := (2 * d_min - E) • e0 + (-s) • e1
  let p_plus : E3 := (2 * d_min - E) • e0 + s • e1
  let p_mid : E3 := (2 * d_min) • e0
  let q_mid : E3 := d_min • e0
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have hrad : 0 ≤ (2 * d_min) ^ 2 - (2 * d_min - E) ^ 2 := by
    have hfac : (2 * d_min) ^ 2 - (2 * d_min - E) ^ 2 = E * (4 * d_min - E) := by ring
    rw [hfac]
    exact mul_nonneg hE0.le (by linarith)
  have hp_minus : p_minus ∈ S_out := by
    change ‖(2 * d_min - E) • e0 + (-s) • e1‖ = 2 * d_min
    have hsq : ‖(2 * d_min - E) • e0 + (-s) • e1‖ ^ 2 = (2 * d_min) ^ 2 := by
      dsimp only [e0, e1, s]
      rw [norm_sq_e0_e1_comb, neg_sq, Real.sq_sqrt hrad]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp hsq
  have hp_plus : p_plus ∈ S_out := by
    change ‖(2 * d_min - E) • e0 + s • e1‖ = 2 * d_min
    have hsq : ‖(2 * d_min - E) • e0 + s • e1‖ ^ 2 = (2 * d_min) ^ 2 := by
      dsimp only [e0, e1, s]
      rw [norm_sq_e0_e1_comb, Real.sq_sqrt hrad]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp hsq
  have hp_mid : p_mid ∈ S_out := by
    change ‖(2 * d_min) • e0‖ = 2 * d_min
    rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hq_mid : q_mid ∈ S_in := by
    change ‖d_min • e0‖ = d_min
    rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_pos hd]
  have hy_eq : chordInterp 0 1 p_minus p_plus (1 / 2) = (2 * d_min - E) • e0 := by
    dsimp only [chordInterp, p_minus, p_plus]
    have hc1 : (1 - (1 : ℝ) / 2) / (1 - 0) = 1 / 2 := by norm_num
    have hc2 : ((1 : ℝ) / 2 - 0) / (1 - 0) = 1 / 2 := by norm_num
    simp only [hc1, hc2, smul_add, smul_smul]
    calc (1 / 2 * (2 * d_min - E)) • e0 + (1 / 2 * -s) • e1 +
          ((1 / 2 * (2 * d_min - E)) • e0 + (1 / 2 * s) • e1)
        = (1 / 2 * (2 * d_min - E) + 1 / 2 * (2 * d_min - E)) • e0 +
            (1 / 2 * -s + 1 / 2 * s) • e1 := by rw [add_smul, add_smul]; abel
      _ = (2 * d_min - E) • e0 := by
          have ha : 1 / 2 * (2 * d_min - E) + 1 / 2 * (2 * d_min - E) = 2 * d_min - E := by ring
          have hb : 1 / 2 * -s + 1 / 2 * s = 0 := by ring
          rw [ha, hb, zero_smul, add_zero]
  have hdist_out : ‖chordInterp 0 1 p_minus p_plus (1 / 2) - p_mid‖ = E := by
    rw [hy_eq]
    dsimp only [p_mid]
    rw [← sub_smul]
    have hsub : 2 * d_min - E - 2 * d_min = -E := by ring
    rw [hsub, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos hE0]
  have hdist_in : ‖chordInterp 0 1 p_minus p_plus (1 / 2) - q_mid‖ = |d_min - E| := by
    rw [hy_eq]
    dsimp only [q_mid]
    rw [← sub_smul]
    have hsub : 2 * d_min - E - d_min = d_min - E := by ring
    rw [hsub, norm_smul, he0, mul_one, Real.norm_eq_abs]
  refine ⟨S_out, S_in, p_minus, p_plus, p_mid, q_mid, fun p hp q hq => ?_,
    hp_minus, hp_plus, hp_mid, hq_mid, hdist_out, hdist_in⟩
  have htri := norm_sub_norm_le p q
  have hp' : ‖p‖ = 2 * d_min := hp
  have hq' : ‖q‖ = d_min := hq
  linarith

/-- **Boundary sharpness at `d_min / 2`.** On two concentric 3D spherical shells globally separated
by `d_min`, a linear chord midpoint of two exact outer-shell samples with error `E = d_min / 2` is
equidistant from the outer and inner shells, so strict nearest-sheet recovery fails. -/
theorem sheet_skip_boundary_tie {d_min : ℝ} (hd : 0 < d_min) :
    ∃ (S_out S_in : Set E3) (p_minus p_plus p_mid q_mid : E3),
      (∀ p ∈ S_out, ∀ q ∈ S_in, d_min ≤ ‖p - q‖) ∧
      p_minus ∈ S_out ∧ p_plus ∈ S_out ∧ p_mid ∈ S_out ∧ q_mid ∈ S_in ∧
      ‖chordInterp 0 1 p_minus p_plus (1 / 2) - p_mid‖ = d_min / 2 ∧
      ‖chordInterp 0 1 p_minus p_plus (1 / 2) - q_mid‖ = d_min / 2 := by
  obtain ⟨S_out, S_in, p_minus, p_plus, p_mid, q_mid, hsep, hpm, hpp, hpmid, hqmid, hout, hin⟩ :=
    concentric_chord_geometry hd (by linarith : 0 < d_min / 2)
      (by linarith : d_min / 2 < 2 * d_min)
  refine ⟨S_out, S_in, p_minus, p_plus, p_mid, q_mid, hsep, hpm, hpp, hpmid, hqmid, hout, ?_⟩
  rw [hin]
  have hsub : d_min - d_min / 2 = d_min / 2 := by ring
  rw [hsub, abs_of_pos (by linarith)]

/-- **Strict sheet skip past `d_min / 2`.** On two concentric 3D spherical shells globally
separated by `d_min`, whenever a chord midpoint of two exact outer-shell samples has error
`E ∈ (d_min / 2, 2 * d_min)`, it is strictly closer to the inner shell than to its true outer
shell point — exhibiting an actual sheet skip. -/
theorem sheet_skip_concentric_shells {d_min E : ℝ}
    (hd : 0 < d_min) (hElo : d_min / 2 < E) (hEhi : E < 2 * d_min) :
    ∃ (S_out S_in : Set E3) (p_minus p_plus p_mid q_mid : E3),
      (∀ p ∈ S_out, ∀ q ∈ S_in, d_min ≤ ‖p - q‖) ∧
      p_minus ∈ S_out ∧ p_plus ∈ S_out ∧ p_mid ∈ S_out ∧ q_mid ∈ S_in ∧
      ‖chordInterp 0 1 p_minus p_plus (1 / 2) - p_mid‖ = E ∧
      ‖chordInterp 0 1 p_minus p_plus (1 / 2) - q_mid‖ <
        ‖chordInterp 0 1 p_minus p_plus (1 / 2) - p_mid‖ := by
  obtain ⟨S_out, S_in, p_minus, p_plus, p_mid, q_mid, hsep, hpm, hpp, hpmid, hqmid, hout, hin⟩ :=
    concentric_chord_geometry hd (by linarith) hEhi
  refine ⟨S_out, S_in, p_minus, p_plus, p_mid, q_mid, hsep, hpm, hpp, hpmid, hqmid, hout, ?_⟩
  rw [hin, hout, abs_lt]
  constructor <;> linarith

end MathlibExt.Geometry.Euclidean.SpiralSamplingZeroSkip3D
