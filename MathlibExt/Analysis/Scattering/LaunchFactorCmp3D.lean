/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D
public import MathlibExt.Analysis.Scattering.LaunchCmpCalc3D

/-!
# The launch coordinates as `Cmp` comparisons (rung K2B-4c, step 3, part e)

The entry points of the `LaunchCmpCalc3D` calculus: for two launch maps `U` (true) and `V`
(frozen) with `‖U p − V p‖ ≤ δ ≤ s/2`, `‖V′‖ ≤ L`, `‖U′ − V′‖ ≤ δ′` (`s = s(V p)`):

* `cmp_cylS`: `s` with `η = δ`, `η′ = 8δ/s (L + δ′) + δ′`, `B = s`, `L`.
* `cmp_cylL`: `λ` with `η = 2(1+|λ|)δ/s`, `η′ = 32(1+|λ|)δ/s² (L + δ′) + (1+|λ|)/s δ′`,
  `B = |λ|`, `(1+|λ|)/s · L`.
* `cmp_dir` (`i = 1, 2`): `cos θ, sin θ` with `η = 4δ/s`, `η′ = 48δ/s² (L+δ′) + 2/s δ′`, `B = 1`,
  `2/s · L`.

Every amplitude factor (the bend `κ = A₁c² + 2Bcs + A₂s²`, `λ²/κ`, the Gaussian, the conjugation
`e^{−F(λs + κs²)}`, the ratio, the tensors) is then `Cmp.add/mul/inv/exp/comp` of these, with the
`Δ`- or `Z`-half inputs `δ, δ′, L` from `box_launch_lam_fderiv_le` / `box_launch_lam_fderivZ_le`.

The `κ`-half of `W′`: `launchMoment F S χ κ = expMom S χ² (Fλ²/2) (1/κ)` (`launchMoment_eq_expMom`);
`expMom` is differentiated under the integral (`hasDerivAt_expMom`), bounded (`abs_expMom_le`) and
pushed through the calculus (`cmp_expMom`), with `u = 1/κ` from `Cmp.inv` (`κ ≥ m`, so `|u| ≤ 2/m`
on the segment). `κ`'s floor `m` stays a named input (kappaBend / the #1783 box value).
-/

@[expose] public section

noncomputable section

open Real

open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (abs_cylS_sub_le abs_cylL_sub_le
  abs_dir_sub_le abs_apply_le_cylS)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (sD lD dirD norm_sD_le norm_lD_le
  norm_dirD_le launch_cylS_fderiv launch_cylL_fderiv launch_dir_fderiv abs_dir_le)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchFactorCmp3D

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U V : X → E3} {U' V' : X →L[ℝ] E3} {p : X} {δ δ' L : ℝ}

theorem cmp_cylS (hU : HasFDerivAt U U' p) (hV : HasFDerivAt V V' p) (hv : 0 < cylS (V p))
    (hδ : ‖U p - V p‖ ≤ δ) (hδs : δ ≤ cylS (V p) / 2) (hL : ‖V'‖ ≤ L) (hδ' : ‖U' - V'‖ ≤ δ') :
    Cmp (fun y => cylS (U y)) (fun y => cylS (V y)) ((sD (U p)).comp U') ((sD (V p)).comp V') p
      δ (8 * δ / cylS (V p) * (L + δ') + δ') (cylS (V p)) L := by
  obtain ⟨h1, h2, h3⟩ := launch_cylS_fderiv hU hV hv hδ hδs hL hδ'
  refine ⟨h1, h2, (abs_cylS_sub_le _ _).trans hδ, h3, by rw [abs_of_pos hv], ?_⟩
  calc _ ≤ ‖sD (V p)‖ * ‖V'‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * L := mul_le_mul (norm_sD_le hv) hL (norm_nonneg _) zero_le_one
    _ = L := one_mul L

theorem cmp_cylL (hU : HasFDerivAt U U' p) (hV : HasFDerivAt V V' p) (hv : 0 < cylS (V p))
    (hδ : ‖U p - V p‖ ≤ δ) (hδs : δ ≤ cylS (V p) / 2) (hL : ‖V'‖ ≤ L) (hδ' : ‖U' - V'‖ ≤ δ') :
    Cmp (fun y => cylL (U y)) (fun y => cylL (V y)) ((lD (U p)).comp U') ((lD (V p)).comp V') p
      (2 * (1 + |cylL (V p)|) * δ / cylS (V p))
      (32 * (1 + |cylL (V p)|) * δ / cylS (V p) ^ 2 * (L + δ') +
        (1 + |cylL (V p)|) / cylS (V p) * δ')
      |cylL (V p)| ((1 + |cylL (V p)|) / cylS (V p) * L) := by
  obtain ⟨h1, h2, h3⟩ := launch_cylL_fderiv hU hV hv hδ hδs hL hδ'
  refine ⟨h1, h2, ?_, h3, le_rfl, ?_⟩
  · exact (abs_cylL_sub_le hv (hδ.trans hδs)).trans (by gcongr)
  · calc _ ≤ ‖lD (V p)‖ * ‖V'‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ _ := mul_le_mul (norm_lD_le hv) hL (norm_nonneg _) (by positivity)

theorem cmp_dir (hU : HasFDerivAt U U' p) (hV : HasFDerivAt V V' p) (hv : 0 < cylS (V p))
    (hδ : ‖U p - V p‖ ≤ δ) (hδs : δ ≤ cylS (V p) / 2) (hL : ‖V'‖ ≤ L) (hδ' : ‖U' - V'‖ ≤ δ')
    (i : Fin 3) (hi : i ≠ 0) :
    Cmp (fun y => U y i / cylS (U y)) (fun y => V y i / cylS (V y)) ((dirD (U p) i).comp U')
      ((dirD (V p) i).comp V') p (4 * δ / cylS (V p))
      (48 * δ / cylS (V p) ^ 2 * (L + δ') + 2 / cylS (V p) * δ') 1 (2 / cylS (V p) * L) := by
  obtain ⟨h1, h2, h3⟩ := launch_dir_fderiv hU hV hv hδ hδs hL hδ' i hi
  refine ⟨h1, h2, ?_, h3, abs_dir_le hv i hi, ?_⟩
  · exact (abs_dir_sub_le hv (hδ.trans hδs) i hi).trans (by gcongr)
  · calc _ ≤ ‖dirD (V p) i‖ * ‖V'‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ _ := mul_le_mul (norm_dirD_le hv i hi) hL (norm_nonneg _) (by positivity)

/-! ## The moment prefactor `m(κ) = ∫ χ² e^{Fλ²/(2κ)}` as a function of `u = 1/κ` -/

/-- `G(u) = ∫_{−S}^{S} w(λ) e^{a(λ) u} dλ`; `launchMoment F S χ κ = G(1/κ)` with `w = χ²`,
`a = Fλ²/2` (`launchMoment_eq_expMom`). -/
def expMom (S : ℝ) (w a : ℝ → ℝ) (u : ℝ) : ℝ := ∫ l in (-S)..S, w l * rexp (a l * u)

theorem launchMoment_eq_expMom (F S : ℝ) (χ : ℝ → ℝ) (κ : ℝ) :
    KernelToBox3D.launchMoment F S χ κ =
      expMom S (fun l => χ l ^ 2) (fun l => F * l ^ 2 / 2) κ⁻¹ := by
  unfold KernelToBox3D.launchMoment expMom
  congr 1; funext l; congr 2; field_simp

/-- `G′ = ∫ w a e^{a u}`: differentiation under the integral (`w, a` continuous). -/
theorem hasDerivAt_expMom {S : ℝ} {w a : ℝ → ℝ} (hw : Continuous w) (ha : Continuous a) (u : ℝ) :
    HasDerivAt (expMom S w a) (expMom S (fun l => w l * a l) a u) u := by
  set bound : ℝ → ℝ := fun t => |w t * a t| * rexp (|a t| * (|u| + 1))
  have hcont : ∀ x : ℝ, Continuous fun t => w t * rexp (a t * x) := fun x => by fun_prop
  have hcont' : ∀ x : ℝ, Continuous fun t => w t * a t * rexp (a t * x) := fun x => by fun_prop
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := -S) (b := S)
    (F := fun x t => w t * rexp (a t * x)) (F' := fun x t => w t * a t * rexp (a t * x))
    (x₀ := u) (s := Metric.ball u 1) (bound := bound) (Metric.ball_mem_nhds u one_pos)
    (Filter.Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
    ((hcont u).intervalIntegrable _ _) (hcont' u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t _ x hx => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      change _ ≤ |w t * a t| * rexp (|a t| * (|u| + 1))
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (abs_nonneg _)
      have hx' : |x| ≤ |u| + 1 := by
        have := Metric.mem_ball.1 hx
        rw [Real.dist_eq] at this
        linarith [abs_sub_abs_le_abs_sub x u]
      calc a t * x ≤ |a t * x| := le_abs_self _
        _ = |a t| * |x| := abs_mul _ _
        _ ≤ |a t| * (|u| + 1) := by gcongr)
    ((by fun_prop : Continuous bound).intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun t _ x _ => by
      have := (((hasDerivAt_id' x).const_mul (a t)).exp).const_mul (w t)
      convert this using 1
      ring)
  exact h.2

/-- `|G(u)| ≤ 2S W e^{A R}` for `|w| ≤ W`, `|a| ≤ A` on `[−S, S]`, `|u| ≤ R`. -/
theorem abs_expMom_le {S W A R u : ℝ} {w a : ℝ → ℝ} (hS : 0 ≤ S)
    (hw : ∀ l ∈ Set.uIcc (-S) S, |w l| ≤ W) (ha : ∀ l ∈ Set.uIcc (-S) S, |a l| ≤ A)
    (hu : |u| ≤ R) :
    |expMom S w a u| ≤ 2 * S * (W * rexp (A * R)) := by
  unfold expMom
  have hR : 0 ≤ R := (abs_nonneg _).trans hu
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -S) (b := S)
    (C := W * rexp (A * R)) (f := fun l => w l * rexp (a l * u)) (fun l hl => by
      have hl' : l ∈ Set.uIcc (-S) S := Set.uIoc_subset_uIcc hl
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      have hA := ha l hl'
      have hW := hw l hl'
      have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
      refine mul_le_mul hW (exp_le_exp.2 ?_) (exp_pos _).le ((abs_nonneg _).trans hW)
      calc a l * u ≤ |a l * u| := le_abs_self _
        _ = |a l| * |u| := abs_mul _ _
        _ ≤ A * R := mul_le_mul hA hu (abs_nonneg _) hA0)
  rw [Real.norm_eq_abs, show |S - -S| = 2 * S by rw [abs_of_nonneg (by linarith)]; ring] at h
  linarith

/-- **The moment prefactor through the calculus.** If `u` (true/frozen `1/κ`) is a `Cmp` pair and
`|u| ≤ R` on the segment, then so is `G ∘ u`, with `A₁ = 2S W A e^{AR}`, `A₂ = 2S W A² e^{AR}`
(`W, A` bounds of `w, a` on `[−S, S]`). -/
theorem cmp_expMom {S W A R : ℝ} {w a : ℝ → ℝ} (hS : 0 ≤ S) (hwc : Continuous w)
    (hac : Continuous a) (hw : ∀ l ∈ Set.uIcc (-S) S, |w l| ≤ W)
    (ha : ∀ l ∈ Set.uIcc (-S) S, |a l| ≤ A)
    {f g : X → ℝ} {f' g' : X →L[ℝ] ℝ} {η η' B L : ℝ} (h : Cmp f g f' g' p η η' B L)
    (hR : ∀ x ∈ Set.uIcc (g p) (f p), |x| ≤ R) :
    Cmp (fun y => expMom S w a (f y)) (fun y => expMom S w a (g y))
      (expMom S (fun l => w l * a l) a (f p) • f') (expMom S (fun l => w l * a l) a (g p) • g') p
      (2 * S * (W * A * rexp (A * R)) * η)
      (2 * S * (W * A * A * rexp (A * R)) * η * (L + η') + 2 * S * (W * A * rexp (A * R)) * η')
      (2 * S * (W * rexp (A * R))) (2 * S * (W * A * rexp (A * R)) * L) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (ha S Set.right_mem_uIcc)
  have hwa : ∀ l ∈ Set.uIcc (-S) S, |w l * a l| ≤ W * A := fun l hl => by
    rw [abs_mul]; exact mul_le_mul (hw l hl) (ha l hl) (abs_nonneg _)
      ((abs_nonneg _).trans (hw l hl))
  have hwaa : ∀ l ∈ Set.uIcc (-S) S, |w l * a l * a l| ≤ W * A * A := fun l hl => by
    rw [abs_mul]; exact mul_le_mul (hwa l hl) (ha l hl) (abs_nonneg _)
      ((abs_nonneg _).trans (hwa l hl))
  have hgm : g p ∈ Set.uIcc (g p) (f p) := Set.left_mem_uIcc
  exact h.comp (φ := expMom S w a) (φ' := expMom S (fun l => w l * a l) a)
    (φ'' := expMom S (fun l => w l * a l * a l) a)
    (fun x _ => hasDerivAt_expMom hwc hac x)
    (fun x _ => hasDerivAt_expMom (hwc.mul hac) hac x)
    (fun x hx => abs_expMom_le hS hwa ha (hR x hx))
    (fun x hx => abs_expMom_le hS hwaa ha (hR x hx))
    (abs_expMom_le hS hw ha (hR _ hgm))

end MathlibExt.Analysis.Scattering.LaunchFactorCmp3D
