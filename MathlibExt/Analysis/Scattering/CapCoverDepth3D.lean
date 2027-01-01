/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.TauChartFamily3D
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The layer depth of the cap cover (B1′ repair, CAP_GLUE_SCOPE.md)

For the sphere margins `sphereMarg d r₀ R r = ![d(1+d) r/2, ((1+d)²+d²−1) r², r − r₀, R − r]`
the levels `r ≥ 0` of the margin class `m` (`∀ i, m i ≤ sphereMarg … r i`) are exactly
`thr m ≤ r ≤ R − m 3`, with the lower threshold
`thr m = max (2 m₀/(d(1+d))) (max √(m₁/c₁) (r₀ + m₂))`, `c₁ = (1+d)² + d² − 1`.

The depth is `min (η/8) (l₂η/4) ((R − R₀)/4)` (`η/8 < η/4`, the radial room of a piece below its level), cut further to `thr m − R₀` when that is positive, chosen
by an `if` (not by the positive part, which would make `depth_pos` false at `thr m = R₀`):
* if `thr m ≤ R₀`, the level `R₀` is in the class (when `R₀ ≤ R − m 3`), so caps at `rr = R₀`
  serve every `σ > R₀`;
* if `thr m > R₀`, every level `σ` of the class has `σ − depth ≥ R₀`.
-/

namespace MathlibExt.Analysis.Scattering.CapCoverDepth3D

open MathlibExt.Analysis.Scattering.TauChartFamily3D (sphereMarg)

/-- `c₁ = (1+d)² + d² − 1 = 2d(1+d)`. -/
def c1 (d : ℝ) : ℝ := (1 + d) ^ 2 + d ^ 2 - 1

theorem c1_pos {d : ℝ} (hd : 0 < d) : 0 < c1 d := by unfold c1; nlinarith

/-- The lowest level passing the three lower margins of the class `m`. -/
noncomputable def thr (d r₀ : ℝ) (m : Fin 4 → ℝ) : ℝ :=
  max (2 * m 0 / (d * (1 + d))) (max (Real.sqrt (m 1 / c1 d)) (r₀ + m 2))

/-- **The class is the interval `[thr m, R − m₃]`** (levels `r ≥ 0`), upward direction. -/
theorem mem_class_of_thr_le {d r₀ R r : ℝ} {m : Fin 4 → ℝ} (hd : 0 < d)
    (hthr : thr d r₀ m ≤ r) (htop : r ≤ R - m 3) : ∀ i, m i ≤ sphereMarg d r₀ R r i := by
  have hc := c1_pos hd
  have hdd : 0 < d * (1 + d) := by positivity
  have h0 : 2 * m 0 / (d * (1 + d)) ≤ r := (le_max_left _ _).trans hthr
  have h1 : Real.sqrt (m 1 / c1 d) ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hthr
  have h2 : r₀ + m 2 ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hthr
  intro i
  fin_cases i
  · simp only [sphereMarg]
    rw [div_le_iff₀ hdd] at h0
    change m 0 ≤ d * (1 + d) * r / 2
    linarith
  · simp only [sphereMarg]
    change m 1 ≤ ((1 + d) ^ 2 + d ^ 2 - 1) * r ^ 2
    rcases le_or_gt (m 1) 0 with hm | hm
    · have : 0 ≤ ((1 + d) ^ 2 + d ^ 2 - 1) * r ^ 2 := mul_nonneg hc.le (sq_nonneg r)
      linarith
    · have hx : 0 ≤ m 1 / c1 d := div_nonneg hm.le hc.le
      have hq : m 1 / c1 d ≤ r ^ 2 := by
        rw [← Real.sq_sqrt hx]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [div_le_iff₀ hc] at hq
      unfold c1 at hq
      linarith
  · simp only [sphereMarg]; change m 2 ≤ r - r₀; linarith
  · simp only [sphereMarg]; change m 3 ≤ R - r; linarith

/-- **The class is the interval `[thr m, R − m₃]`**, downward direction: a level `r ≥ 0` of the
class is at or above `thr m`. -/
theorem thr_le_of_mem_class {d r₀ R r : ℝ} {m : Fin 4 → ℝ} (hd : 0 < d) (hr : 0 ≤ r)
    (hm : ∀ i, m i ≤ sphereMarg d r₀ R r i) : thr d r₀ m ≤ r := by
  have hc := c1_pos hd
  have hdd : 0 < d * (1 + d) := by positivity
  have h0 : m 0 ≤ d * (1 + d) * r / 2 := hm 0
  have h1 : m 1 ≤ ((1 + d) ^ 2 + d ^ 2 - 1) * r ^ 2 := hm 1
  have h2 : m 2 ≤ r - r₀ := hm 2
  refine max_le ?_ (max_le ?_ (by linarith))
  · rw [div_le_iff₀ hdd]; linarith
  · rw [Real.sqrt_le_left hr]
    rw [div_le_iff₀ hc]; unfold c1; linarith

/-- The amount `thr m − R₀` by which the class starts above `R₀`. -/
noncomputable def rho (d r₀ R₀ : ℝ) (m : Fin 4 → ℝ) : ℝ := thr d r₀ m - R₀

/-- **The depth served by the caps at height `η`** (B1′ repair; an `if`, not the positive part). -/
noncomputable def depth (d r₀ R₀ R l₂ : ℝ) (m : Fin 4 → ℝ) (η : ℝ) : ℝ :=
  if rho d r₀ R₀ m ≤ 0 then min (min (η / 8) (l₂ * η / 4)) ((R - R₀) / 4)
  else min (min (min (η / 8) (l₂ * η / 4)) ((R - R₀) / 4)) (rho d r₀ R₀ m)

theorem depth_pos {d r₀ R₀ R l₂ : ℝ} (hR : R₀ < R) (hl : 0 < l₂) (m : Fin 4 → ℝ) {η : ℝ} (hη : 0 < η) :
    0 < depth d r₀ R₀ R l₂ m η := by
  unfold depth
  split_ifs with h
  · exact lt_min (lt_min (by linarith) (by positivity)) (by linarith)
  · exact lt_min (lt_min (lt_min (by linarith) (by positivity)) (by linarith)) (by linarith)

theorem depth_le_eighth (d r₀ R₀ R l₂ : ℝ) (m : Fin 4 → ℝ) (η : ℝ) :
    depth d r₀ R₀ R l₂ m η ≤ η / 8 := by
  unfold depth
  split_ifs
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)

/-- `depth ≤ l₂ η/4`: a cap at `rr = R₀` reaches `R₀ + l₂ η/4 > σ` whenever the layer meets `M`
(REVIEW_1804_CAPS_SECOND A1: the UC anchor above `σ` is then nonempty). -/
theorem depth_le_lateral (d r₀ R₀ R l₂ : ℝ) (m : Fin 4 → ℝ) (η : ℝ) :
    depth d r₀ R₀ R l₂ m η ≤ l₂ * η / 4 := by
  unfold depth
  split_ifs
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)

theorem depth_le_gap (d r₀ R₀ R l₂ : ℝ) (m : Fin 4 → ℝ) (η : ℝ) :
    depth d r₀ R₀ R l₂ m η ≤ (R - R₀) / 4 := by
  unfold depth
  split_ifs
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans (min_le_right _ _)

/-- **Case `thr m > R₀`**: every level `σ ≥ 0` of the class has `σ − depth ≥ R₀`. -/
theorem le_sub_depth_of_rho_pos {d r₀ R₀ R l₂ σ : ℝ} {m : Fin 4 → ℝ} (hd : 0 < d) (hσ0 : 0 ≤ σ)
    (hρ : 0 < rho d r₀ R₀ m) (hm : ∀ i, m i ≤ sphereMarg d r₀ R σ i) (η : ℝ) :
    R₀ ≤ σ - depth d r₀ R₀ R l₂ m η := by
  have ht := thr_le_of_mem_class hd hσ0 hm
  have : depth d r₀ R₀ R l₂ m η ≤ rho d r₀ R₀ m := by
    unfold depth
    split_ifs with h
    · exact absurd h (not_le.2 hρ)
    · exact min_le_right _ _
  unfold rho at this hρ
  linarith

/-- **Case `thr m ≤ R₀`**: `R₀` is a level of the class as soon as it passes the top margin. -/
theorem mem_class_R₀_of_rho_nonpos {d r₀ R₀ R : ℝ} {m : Fin 4 → ℝ} (hd : 0 < d)
    (hρ : rho d r₀ R₀ m ≤ 0) (htop : R₀ ≤ R - m 3) : ∀ i, m i ≤ sphereMarg d r₀ R R₀ i :=
  mem_class_of_thr_le hd (by unfold rho at hρ; linarith) htop

end MathlibExt.Analysis.Scattering.CapCoverDepth3D
