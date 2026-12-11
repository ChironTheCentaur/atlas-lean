/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.Energy

/-!
# Radial cutoffs on `ℝᵈ` with explicit derivative bounds

`cutoff R x = φ(|x|² / R²)` for a fixed smooth bump `φ` on `ℝ` equal to `1` on `[-1, 1]` and
vanishing off `(-2, 2)`. It is smooth, compactly supported, between `0` and `1`, equal to `1` on
`|x|² ≤ R²`, and `|∂ᵢ cutoff R| ≤ C/R`, `|∂ᵢ∂ᵢ cutoff R| ≤ C/R²` for `R ≥ 1`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}

/-- The fixed one-dimensional bump: `1` on `[-1, 1]`, supported in `[-2, 2]`. -/
noncomputable def bump1 : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The profile `φ`. -/
noncomputable def prof : ℝ → ℝ := bump1

theorem contDiff_prof (k : ℕ) : ContDiff ℝ k prof := bump1.contDiff (n := k)

theorem prof_nonneg (t : ℝ) : 0 ≤ prof t := bump1.nonneg

theorem prof_le_one (t : ℝ) : prof t ≤ 1 := bump1.le_one

theorem prof_eq_one {t : ℝ} (ht : |t| ≤ 1) : prof t = 1 :=
  bump1.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht)

theorem tsupport_prof : tsupport prof ⊆ Icc (-2) 2 := by
  intro t ht
  have : t ∈ Metric.closedBall (0 : ℝ) 2 := by
    have h := bump1.tsupport_eq
    simp only [prof] at ht
    rw [h] at ht
    exact ht
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  exact abs_le.mp this

theorem contDiff_deriv_prof (k : ℕ) : ContDiff ℝ k (deriv prof) :=
  (contDiff_prof (k + 1)).deriv' |>.of_le (by push_cast; exact le_rfl)

theorem contDiff_deriv_deriv_prof (k : ℕ) : ContDiff ℝ k (deriv (deriv prof)) :=
  (contDiff_deriv_prof (k + 1)).deriv' |>.of_le (by push_cast; exact le_rfl)

theorem deriv_prof_eq_zero {t : ℝ} (ht : 2 < t) : deriv prof t = 0 := by
  by_contra h
  have := tsupport_prof (support_deriv_subset h)
  exact absurd this.2 (not_le.mpr ht)

theorem deriv_deriv_prof_eq_zero {t : ℝ} (ht : 2 < t) : deriv (deriv prof) t = 0 := by
  by_contra h
  have := tsupport_prof (tsupport_deriv_subset (support_deriv_subset h))
  exact absurd this.2 (not_le.mpr ht)

theorem exists_bound_deriv_prof : ∃ A, 0 ≤ A ∧ ∀ t, |deriv prof t| ≤ A ∧ |deriv (deriv prof) t| ≤ A := by
  have hc1 : HasCompactSupport (deriv prof) := (bump1.hasCompactSupport).deriv
  have hc2 : HasCompactSupport (deriv (deriv prof)) := hc1.deriv
  obtain ⟨A1, hA1⟩ := (contDiff_deriv_prof 0).continuous.bounded_above_of_compact_support hc1
  obtain ⟨A2, hA2⟩ := (contDiff_deriv_deriv_prof 0).continuous.bounded_above_of_compact_support hc2
  refine ⟨max (max A1 A2) 0, le_max_right _ _, fun t => ⟨?_, ?_⟩⟩
  · exact (hA1 t).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hA2 t).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The radial cutoff `x ↦ φ(|x|² / R²)`. -/
noncomputable def cutoff (R : ℝ) (x : Fin d → ℝ) : ℝ := prof (sqn x / R ^ 2)

theorem contDiff_cutoff (R : ℝ) (k : ℕ) : ContDiff ℝ k (cutoff (d := d) R) :=
  (contDiff_prof k).comp ((contDiff_sqn).div_const _)

theorem cutoff_nonneg (R : ℝ) (x : Fin d → ℝ) : 0 ≤ cutoff R x := prof_nonneg _

theorem cutoff_le_one (R : ℝ) (x : Fin d → ℝ) : cutoff R x ≤ 1 := prof_le_one _

theorem cutoff_eq_one {R : ℝ} (hR : 0 < R) {x : Fin d → ℝ} (hx : sqn x ≤ R ^ 2) :
    cutoff R x = 1 := by
  apply prof_eq_one
  rw [abs_of_nonneg (div_nonneg (sqn_nonneg x) (by positivity))]
  exact (div_le_one (by positivity)).mpr hx

theorem hasCompactSupport_cutoff {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoff (d := d) R) := by
  have hK : IsCompact {x : Fin d → ℝ | sqn x ≤ 2 * R ^ 2} := by
    refine (isCompact_closedBall (0 : Fin d → ℝ) (Real.sqrt (2 * R ^ 2))).of_isClosed_subset
      (isClosed_le continuous_sqn continuous_const) ?_
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt ((sq_le_sqn x i).trans hx)
  refine HasCompactSupport.intro hK fun x hx => ?_
  have hx' : 2 < sqn x / R ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; exact lt_of_not_ge hx
  by_contra h
  have := tsupport_prof (subset_tsupport _ h)
  exact absurd this.2 (not_le.mpr hx')

theorem cutoff_tendsto_one (x : Fin d → ℝ) :
    Tendsto (fun R : ℝ => cutoff R x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (Real.sqrt (sqn x) + 1)] with R hR
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  refine (cutoff_eq_one hR0 ?_).symm
  have h1 : Real.sqrt (sqn x) ≤ R := by linarith
  calc sqn x = Real.sqrt (sqn x) ^ 2 := (Real.sq_sqrt (sqn_nonneg x)).symm
    _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2


theorem hasDerivAt_sqn_line (i : Fin d) (x : Fin d → ℝ) (R : ℝ) :
    HasDerivAt (fun r : ℝ => sqn (x + r • Pi.single i 1) / R ^ 2) (2 * x i / R ^ 2) 0 := by
  have h := hasDerivAt_line i ((contDiff_sqn (n := 1)).differentiable one_ne_zero x)
  rw [pderiv_sqn] at h
  exact h.div_const _

theorem pderiv_cutoff (R : ℝ) (i : Fin d) (x : Fin d → ℝ) :
    pderiv i (cutoff R) x = deriv prof (sqn x / R ^ 2) * (2 * x i / R ^ 2) := by
  have h1 := hasDerivAt_line i (((contDiff_cutoff (d := d) R 1).differentiable one_ne_zero) x)
  have hp : HasDerivAt prof (deriv prof (sqn x / R ^ 2)) (sqn x / R ^ 2) :=
    ((contDiff_prof 1).differentiable one_ne_zero _).hasDerivAt
  have hg := hasDerivAt_sqn_line i x R
  have hp' : HasDerivAt prof (deriv prof (sqn (x + (0 : ℝ) • Pi.single i 1) / R ^ 2))
      (sqn (x + (0 : ℝ) • Pi.single i 1) / R ^ 2) := by simpa using hp
  have h2 := hp'.comp (0 : ℝ) hg
  simp only [zero_smul, add_zero] at h2
  exact h1.unique h2

theorem pderiv_pderiv_cutoff (R : ℝ) (i : Fin d) (x : Fin d → ℝ) :
    pderiv i (pderiv i (cutoff R)) x =
      deriv (deriv prof) (sqn x / R ^ 2) * (2 * x i / R ^ 2) ^ 2 +
        deriv prof (sqn x / R ^ 2) * (2 / R ^ 2) := by
  have hfun : pderiv i (cutoff (d := d) R) =
      fun y => deriv prof (sqn y / R ^ 2) * (2 * y i / R ^ 2) :=
    funext fun y => pderiv_cutoff R i y
  have hcoord : ContDiff ℝ 1 (fun y : Fin d → ℝ => 2 * y i / R ^ 2) := by fun_prop
  have hdiff : Differentiable ℝ
      (fun y : Fin d → ℝ => deriv prof (sqn y / R ^ 2) * (2 * y i / R ^ 2)) :=
    (((contDiff_deriv_prof 1).comp ((contDiff_sqn).div_const _)).mul hcoord).differentiable
      one_ne_zero
  rw [hfun]
  have h1 := hasDerivAt_line i (hdiff x)
  have hp : HasDerivAt (deriv prof) (deriv (deriv prof) (sqn x / R ^ 2)) (sqn x / R ^ 2) :=
    ((contDiff_deriv_prof 1).differentiable one_ne_zero _).hasDerivAt
  have hp' : HasDerivAt (deriv prof)
      (deriv (deriv prof) (sqn (x + (0 : ℝ) • Pi.single i 1) / R ^ 2))
      (sqn (x + (0 : ℝ) • Pi.single i 1) / R ^ 2) := by simpa using hp
  have hA := hp'.comp (0 : ℝ) (hasDerivAt_sqn_line i x R)
  have hB : HasDerivAt (fun r : ℝ => 2 * (x + r • (Pi.single i 1 : Fin d → ℝ)) i / R ^ 2)
      (2 / R ^ 2) 0 := by
    have : (fun r : ℝ => 2 * (x + r • (Pi.single i 1 : Fin d → ℝ)) i / R ^ 2) =
        fun r => (2 * x i + 2 * r) / R ^ 2 := by
      funext r; simp; ring
    rw [this]
    have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * x i)).div_const (R ^ 2)
    simpa using this
  have h2 := hA.mul hB
  simp only [zero_smul, add_zero] at h2
  have := h1.unique h2
  rw [this]
  simp only [Function.comp_apply, zero_smul, add_zero]
  ring

theorem abs_coord_le_of_sqn {R : ℝ} (hR : 0 < R) {x : Fin d → ℝ} (hx : sqn x / R ^ 2 ≤ 2)
    (i : Fin d) : |x i| ≤ 2 * R := by
  have h1 : x i ^ 2 ≤ 2 * R ^ 2 := by
    have := sq_le_sqn x i
    rw [div_le_iff₀ (by positivity)] at hx
    linarith
  have h2 : x i ^ 2 ≤ (2 * R) ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq' h2 (by positivity) |> fun h => abs_le.mpr h

/-- Derivative bounds for the cutoff: `|∂ᵢχ_R| ≤ 4A/R`, `|∂ᵢ∂ᵢχ_R| ≤ 18A/R²`. -/
theorem cutoff_deriv_bounds : ∃ A, 0 ≤ A ∧ ∀ {R : ℝ}, 0 < R → ∀ (i : Fin d) (x : Fin d → ℝ),
    |pderiv i (cutoff R) x| ≤ 4 * A / R ∧ |pderiv i (pderiv i (cutoff R)) x| ≤ 18 * A / R ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := exists_bound_deriv_prof
  refine ⟨A, hA0, fun {R} hR i x => ?_⟩
  rw [pderiv_cutoff, pderiv_pderiv_cutoff]
  by_cases ht : 2 < sqn x / R ^ 2
  · rw [deriv_prof_eq_zero ht, deriv_deriv_prof_eq_zero ht]
    simp only [zero_mul, abs_zero, add_zero]
    exact ⟨by positivity, by positivity⟩
  · push Not at ht
    have hxi := abs_coord_le_of_sqn hR ht i
    have hR2 : 0 < R ^ 2 := by positivity
    have hq : |2 * x i / R ^ 2| ≤ 4 / R := by
      rw [abs_div, abs_mul, abs_two, abs_of_pos hR2, div_le_div_iff₀ hR2 hR]
      nlinarith [abs_nonneg (x i)]
    have hq0 : 0 ≤ |2 * x i / R ^ 2| := abs_nonneg _
    obtain ⟨hd1, hd2⟩ := hA (sqn x / R ^ 2)
    constructor
    · rw [abs_mul]
      calc |deriv prof (sqn x / R ^ 2)| * |2 * x i / R ^ 2| ≤ A * (4 / R) :=
            mul_le_mul hd1 hq hq0 hA0
        _ = 4 * A / R := by ring
    · have hsq : (2 * x i / R ^ 2) ^ 2 ≤ (4 / R) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ hq0 hq 2
      calc |deriv (deriv prof) (sqn x / R ^ 2) * (2 * x i / R ^ 2) ^ 2 +
            deriv prof (sqn x / R ^ 2) * (2 / R ^ 2)|
          ≤ |deriv (deriv prof) (sqn x / R ^ 2)| * (2 * x i / R ^ 2) ^ 2 +
            |deriv prof (sqn x / R ^ 2)| * (2 / R ^ 2) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_pow, sq_abs, abs_of_pos (by positivity : (0:ℝ) < 2 / R ^ 2)]
        _ ≤ A * (4 / R) ^ 2 + A * (2 / R ^ 2) := by
            gcongr
        _ = 18 * A / R ^ 2 := by field_simp; ring

end MathlibExt.GameTheory.MFGUniqueness
