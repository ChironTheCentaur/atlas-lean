/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D

/-!
# Derivative version of the launch Gaussian factor (rung K2B-4c, step 3, item 2, first factor)

The steepest factor of the launch amplitude is the slope Gaussian `g(λ) = e^{−cλ²}`
(`c = F/(2κ)`, from `W′`). Its derivative bound against the λ-envelope `G = e^{−cλ²/4}`:

* `abs_gaussD_le`: `|g′(λ)| ≤ (4c + 6) e^{−cλ²/4}` (the size `hf′`, `hg′` of `factor_bounds`).
* `abs_gaussDD_le`: `|g″(ξ)| ≤ 10 c e^{−cξ²/2}`.
* `exp_shift_le`: `e^{−cξ²/2} ≤ e^{c(ξ − m)²/2} e^{−cm²/4}` (the envelope moves with the point).
* `abs_gaussD_sub_le` (mean value on `[[m, l]]`):
  `|g′(l) − g′(m)| ≤ 10 c e^{c(l − m)²/2} e^{−cm²/4} |l − m|`, the envelope taken at the FROZEN
  slope `m`.
* `launch_gauss_fderiv` (headline): for two launch maps `U, V` with slope derivatives `ΛU, ΛV`
  (from `LaunchCoordDeriv3D.launch_cylL_fderiv`) and `|λ_U − λ_V| ≤ η`,
  `‖g′(λ_U) ΛU − g′(λ_V) ΛV‖ ≤ e^{−cλ_V²/4} (10 c e^{cη²/2} η (‖ΛV‖ + ‖ΛU − ΛV‖) +
  (4c + 6) ‖ΛU − ΛV‖)`: the `hfg′` shape (relative to `G`), with `η` from `launch_lam_le` and
  `‖ΛU − ΛV‖` from `launch_cylL_fderiv`. Their polynomial growth in `λ` is paid by the remaining
  `e^{−cλ²/4}` (`LaunchCoordCompare3D.sq_mul_gauss_le`, `LaunchAxisCone3D.pow_mul_gauss_le`).

Here `c` is FIXED: the dependence of `c = F/(2κ(θ))` and of the moment on `θ` (through `κ`) is
the `κ`-half of `W′`, not done here (handoff).
-/

@[expose] public section

noncomputable section

open Real Set

open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (sq_mul_gauss_le)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (lD)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchGaussDeriv3D

/-- The slope Gaussian `e^{−cλ²}`. -/
def gauss (c l : ℝ) : ℝ := rexp (-(c * l ^ 2))

/-- Its derivative `−2cλ e^{−cλ²}`. -/
def gaussD (c l : ℝ) : ℝ := -(2 * c * l) * rexp (-(c * l ^ 2))

/-- Its second derivative `(4c²λ² − 2c) e^{−cλ²}`. -/
def gaussDD (c l : ℝ) : ℝ := (4 * c ^ 2 * l ^ 2 - 2 * c) * rexp (-(c * l ^ 2))

theorem hasDerivAt_gauss (c l : ℝ) : HasDerivAt (gauss c) (gaussD c l) l := by
  have h := ((hasDerivAt_pow 2 l).const_mul c).neg.exp
  unfold gauss gaussD
  convert h using 1
  simp; ring

theorem hasDerivAt_gaussD (c l : ℝ) : HasDerivAt (gaussD c) (gaussDD c l) l := by
  have h1 : HasDerivAt (fun l : ℝ => -(2 * c * l)) (-(2 * c)) l := by
    have := (hasDerivAt_id l).const_mul (-(2 * c))
    convert this using 1
    · funext y; simp
    · ring
  have h := h1.fun_mul (hasDerivAt_gauss c l)
  convert h using 1
  · funext y; simp [gaussD, gauss]
  · simp [gaussDD, gaussD, gauss]; ring

theorem gauss_pos (c l : ℝ) : 0 < gauss c l := exp_pos _

theorem abs_gaussDD_le {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    |gaussDD c ξ| ≤ 10 * c * rexp (-(c * ξ ^ 2 / 2)) := by
  set y := c * ξ ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hsplit : rexp (-(c * ξ ^ 2)) = rexp (-(y / 2)) * rexp (-(y / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hyb : y * rexp (-(y / 2)) ≤ 2 := by
    have := add_one_le_exp (y / 2)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith
  have hE : rexp (-(y / 2)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hEp : 0 < rexp (-(y / 2)) := exp_pos _
  unfold gaussDD
  rw [abs_mul, abs_of_pos (exp_pos _), hsplit]
  have hq : |4 * c ^ 2 * ξ ^ 2 - 2 * c| ≤ 4 * c * y + 2 * c := by
    rw [abs_le]; constructor <;> nlinarith
  have hξ : rexp (-(c * ξ ^ 2 / 2)) = rexp (-(y / 2)) := by rw [hy]
  rw [hξ]
  calc |4 * c ^ 2 * ξ ^ 2 - 2 * c| * (rexp (-(y / 2)) * rexp (-(y / 2)))
      ≤ (4 * c * y + 2 * c) * (rexp (-(y / 2)) * rexp (-(y / 2))) := by gcongr
    _ = (4 * c * (y * rexp (-(y / 2))) + 2 * c * rexp (-(y / 2))) * rexp (-(y / 2)) := by ring
    _ ≤ (4 * c * 2 + 2 * c * 1) * rexp (-(y / 2)) := by gcongr
    _ = _ := by ring

/-- The envelope moves with the point: `e^{−cξ²/2} ≤ e^{c(ξ − m)²/2} e^{−cm²/4}`. -/
theorem exp_shift_le {c : ℝ} (hc : 0 ≤ c) (ξ m : ℝ) :
    rexp (-(c * ξ ^ 2 / 2)) ≤ rexp (c * (ξ - m) ^ 2 / 2) * rexp (-(c * m ^ 2 / 4)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have : m ^ 2 ≤ 2 * ξ ^ 2 + 2 * (ξ - m) ^ 2 := by nlinarith [sq_nonneg (ξ + (ξ - m))]
  nlinarith [mul_le_mul_of_nonneg_left this hc]

/-- **Derivative Lipschitz bound, envelope at the frozen slope `m`.** -/
theorem abs_gaussD_sub_le {c : ℝ} (hc : 0 < c) (l m : ℝ) :
    |gaussD c l - gaussD c m| ≤
      10 * c * rexp (c * (l - m) ^ 2 / 2) * rexp (-(c * m ^ 2 / 4)) * |l - m| := by
  set C := 10 * c * rexp (c * (l - m) ^ 2 / 2) * rexp (-(c * m ^ 2 / 4))
  have hb : ∀ ξ ∈ uIcc m l, ‖gaussDD c ξ‖ ≤ C := by
    intro ξ hξ
    have hξm : (ξ - m) ^ 2 ≤ (l - m) ^ 2 := by
      rw [← sq_abs (ξ - m), ← sq_abs (l - m)]
      have := abs_sub_left_of_mem_uIcc hξ
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [Real.norm_eq_abs]
    calc _ ≤ 10 * c * rexp (-(c * ξ ^ 2 / 2)) := abs_gaussDD_le hc ξ
      _ ≤ 10 * c * (rexp (c * (ξ - m) ^ 2 / 2) * rexp (-(c * m ^ 2 / 4))) := by
          gcongr; exact exp_shift_le hc.le ξ m
      _ ≤ 10 * c * (rexp (c * (l - m) ^ 2 / 2) * rexp (-(c * m ^ 2 / 4))) := by
          gcongr
      _ = C := by ring
  have h := (convex_uIcc m l).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun ξ _ => (hasDerivAt_gaussD c ξ).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using h

/-- **Size of the derivative against the envelope:** `|g′(λ)| ≤ (4c + 6) e^{−cλ²/4}`. -/
theorem abs_gaussD_le {c : ℝ} (hc : 0 < c) (l : ℝ) :
    |gaussD c l| ≤ (4 * c + 6) * rexp (-(c * l ^ 2 / 4)) := by
  have hsq := sq_mul_gauss_le (c := 3 * c / 4) (by positivity) l
  have hsplit : rexp (-(c * l ^ 2)) = rexp (-(3 * c / 4 * l ^ 2)) * rexp (-(c * l ^ 2 / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hl : |l| ≤ (1 + |l|) ^ 2 := by nlinarith [abs_nonneg l]
  unfold gaussD
  rw [abs_mul, abs_neg, abs_of_pos (exp_pos _), hsplit, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc]
  have hE := exp_pos (-(c * l ^ 2 / 4))
  have h1 : |l| * rexp (-(3 * c / 4 * l ^ 2)) ≤ 2 * (1 + (3 * c / 4)⁻¹) :=
    (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans hsq
  have h2 : 2 * c * (2 * (1 + (3 * c / 4)⁻¹)) ≤ 4 * c + 6 := by
    have : 2 * c * (2 * (1 + (3 * c / 4)⁻¹)) = 4 * c + 16 / 3 := by field_simp; ring
    rw [this]; linarith
  calc 2 * c * |l| * (rexp (-(3 * c / 4 * l ^ 2)) * rexp (-(c * l ^ 2 / 4)))
      = 2 * c * (|l| * rexp (-(3 * c / 4 * l ^ 2))) * rexp (-(c * l ^ 2 / 4)) := by ring
    _ ≤ 2 * c * (2 * (1 + (3 * c / 4)⁻¹)) * rexp (-(c * l ^ 2 / 4)) := by gcongr
    _ ≤ _ := by gcongr

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Headline (item 2, slope Gaussian).** For two launch maps with slope derivatives
`ΛU = lD(U p) ∘ U′`, `ΛV = lD(V p) ∘ V′` (`launch_cylL_fderiv`) and `|λ_U − λ_V| ≤ η`:
both `g ∘ λ ∘ U` and `g ∘ λ ∘ V` are differentiable at `p` and
`‖g′(λ_U) ΛU − g′(λ_V) ΛV‖ ≤ e^{−cλ_V²/4} (10c e^{cη²/2} η (‖ΛV‖ + ‖ΛU − ΛV‖) + (4c+6)‖ΛU − ΛV‖)`,
and `‖g′(λ_V) ΛV‖ ≤ (4c + 6) ‖ΛV‖ e^{−cλ_V²/4}`. -/
theorem launch_gauss_fderiv {U V : X → E3} {U' V' : X →L[ℝ] E3} {p : X} {c η : ℝ} (hc : 0 < c)
    (hUL : HasFDerivAt (fun y => cylL (U y)) ((lD (U p)).comp U') p)
    (hVL : HasFDerivAt (fun y => cylL (V y)) ((lD (V p)).comp V') p)
    (hη : |cylL (U p) - cylL (V p)| ≤ η) :
    HasFDerivAt (fun y => gauss c (cylL (U y))) (gaussD c (cylL (U p)) • (lD (U p)).comp U') p ∧
    HasFDerivAt (fun y => gauss c (cylL (V y))) (gaussD c (cylL (V p)) • (lD (V p)).comp V') p ∧
    ‖gaussD c (cylL (V p)) • (lD (V p)).comp V'‖ ≤
      (4 * c + 6) * ‖(lD (V p)).comp V'‖ * rexp (-(c * cylL (V p) ^ 2 / 4)) ∧
    ‖gaussD c (cylL (U p)) • (lD (U p)).comp U' - gaussD c (cylL (V p)) • (lD (V p)).comp V'‖ ≤
      rexp (-(c * cylL (V p) ^ 2 / 4)) *
        (10 * c * rexp (c * η ^ 2 / 2) * η *
            (‖(lD (V p)).comp V'‖ + ‖(lD (U p)).comp U' - (lD (V p)).comp V'‖) +
          (4 * c + 6) * ‖(lD (U p)).comp U' - (lD (V p)).comp V'‖) := by
  set ΛU := (lD (U p)).comp U'
  set ΛV := (lD (V p)).comp V'
  set lu := cylL (U p)
  set lv := cylL (V p)
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hη
  have hU1 := (hasDerivAt_gauss c lu).comp_hasFDerivAt p hUL
  have hV1 := (hasDerivAt_gauss c lv).comp_hasFDerivAt p hVL
  refine ⟨hU1, hV1, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (4 * c + 6) * rexp (-(c * lv ^ 2 / 4)) * ‖ΛV‖ := by
          gcongr; exact abs_gaussD_le hc lv
      _ = _ := by ring
  have key : gaussD c lu • ΛU - gaussD c lv • ΛV =
      (gaussD c lu - gaussD c lv) • ΛU + gaussD c lv • (ΛU - ΛV) := by
    module
  have hΛU : ‖ΛU‖ ≤ ‖ΛV‖ + ‖ΛU - ΛV‖ := by
    calc ‖ΛU‖ = ‖ΛV + (ΛU - ΛV)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hd := abs_gaussD_sub_le hc lu lv
  have hexp : rexp (c * (lu - lv) ^ 2 / 2) ≤ rexp (c * η ^ 2 / 2) := by
    rw [Real.exp_le_exp]
    have : (lu - lv) ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hη 2
    nlinarith
  have hd' : |gaussD c lu - gaussD c lv| ≤
      10 * c * rexp (c * η ^ 2 / 2) * rexp (-(c * lv ^ 2 / 4)) * η :=
    hd.trans (by gcongr)
  rw [key]
  calc _ ≤ ‖(gaussD c lu - gaussD c lv) • ΛU‖ + ‖gaussD c lv • (ΛU - ΛV)‖ := norm_add_le _ _
    _ = |gaussD c lu - gaussD c lv| * ‖ΛU‖ + |gaussD c lv| * ‖ΛU - ΛV‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 10 * c * rexp (c * η ^ 2 / 2) * rexp (-(c * lv ^ 2 / 4)) * η * (‖ΛV‖ + ‖ΛU - ΛV‖) +
        (4 * c + 6) * rexp (-(c * lv ^ 2 / 4)) * ‖ΛU - ΛV‖ := by
        gcongr
        exact abs_gaussD_le hc lv
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.LaunchGaussDeriv3D
