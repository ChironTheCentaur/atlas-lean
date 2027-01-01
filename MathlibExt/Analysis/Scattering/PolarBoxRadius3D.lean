/-
Copyright (c) 2027 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.PolarBoxFamily3D

/-!
# A height-free box radius for the polar box family (tensor rigidity 1b, REVIEW_1798_DELTA W3)

`boxRadius K := log (2 ((1 + dhi) rhi + l₂ famEta) / rlo) + √(σ_K famEta)`.

* `norm_le_boxRadius_of_region`: every point `w` of a chart's region with `c.η ≤ famEta K` has
  `‖w‖ ≤ boxRadius K` (`w₀ > 0` from `x(w) > 0`; `e^{w₀} = ρc / s₀` with `ρc ≤ (1 + d) r + l₂ η`
  and `s₀ ≥ rlo / 2`; `|y(w)| ≤ √(σ η)`).
* `Good.norm_polarBox_le`: so every box point of the family, `polarBox … (ctr k) Z` with `Z` in the
  box, has `‖·‖ ≤ boxRadius K`.

`boxRadius K` depends on the class only (not on `F`, `η`, the chart or the box), so it can be the
`ρ` of `ChartLaunchPsiCap3D.exists_capLaunchPsi`, chosen before `F`. No mathematical novelty is
claimed.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PolarBoxRadius3D

open Real
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc s₀ region)
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (ynorm)
open MathlibExt.Analysis.Scattering.BendPositivity3D (ρc_le_of_region)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet)
open MathlibExt.Analysis.Scattering.PolarBoxCover3D (ctrOf)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D

/-- **The class box radius** (F-, η- and chart-free). -/
def boxRadius (K : ChartClass) : ℝ :=
  Real.log (2 * ((1 + K.dhi) * K.rhi + K.l₂ * famEta K) / K.rlo) + √(chrSig K * famEta K)

variable {K : ChartClass}

/-- `‖w‖ ≤ |w₀| + |y(w)|`. -/
lemma norm_le_abs_add_ynorm (w : E3) : ‖w‖ ≤ |w 0| + ynorm w := by
  have hy : 0 ≤ ynorm w := Real.sqrt_nonneg _
  have hy2 : ynorm w ^ 2 = w 1 ^ 2 + w 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hn : ‖w‖ ^ 2 = w 0 ^ 2 + (w 1 ^ 2 + w 2 ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have h : ‖w‖ ^ 2 ≤ (|w 0| + ynorm w) ^ 2 := by
    rw [hn]; nlinarith [sq_abs (w 0), abs_nonneg (w 0)]
  calc ‖w‖ = √(‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((|w 0| + ynorm w) ^ 2) := Real.sqrt_le_sqrt h
    _ = |w 0| + ynorm w := Real.sqrt_sq (by positivity)

/-- **Every region point of a chart with `η ≤ famEta K` lies in the ball of radius
`boxRadius K`.** -/
theorem norm_le_boxRadius_of_region {c : ChartAt K} (hη : c.η ≤ famEta K) {w : E3}
    (hw : w ∈ region c.O c.rr c.d c.η (K.l₂ * c.η)) : ‖w‖ ≤ boxRadius K := by
  have hf := famEta_facts c.η_pos.le hη
  have hm := c.mem
  have hs := c.s₀_pos
  have hr := K.rlo_pos
  have hl := K.l₂_pos
  have hd0 : 0 ≤ c.d := hm.d_pos.le
  have hrr := hm.rr_mem
  have hdd := hm.d_mem
  -- `w₀ > 0`
  have hw0 : 0 < w 0 := by
    have h := hw.1
    unfold xc at h
    have h1 : 1 < rexp (w 0) := by
      by_contra hc; push Not at hc; nlinarith
    exact Real.one_lt_exp_iff.1 h1
  -- `s₀ ≥ rlo / 2`
  have hs2 : K.rlo / 2 ≤ s₀ c.rr c.d c.η := by
    unfold s₀; nlinarith [hf.2.2.2.2.2.1, hrr.1]
  -- `ρc ≤ (1 + dhi) rhi + l₂ famEta`
  have hρ : ρc c.rr c.d c.η w ≤ (1 + K.dhi) * K.rhi + K.l₂ * famEta K := by
    have h := ρc_le_of_region (O := c.O) hm.rr_pos.le hd0 hs hw
    have h1 : K.l₂ * c.η ≤ K.l₂ * famEta K := mul_le_mul_of_nonneg_left hη hl.le
    have h2 : c.rr + c.d * c.rr ≤ (1 + K.dhi) * K.rhi := by
      have : 0 ≤ K.rhi := hr.le.trans K.rlo_le
      nlinarith [hrr.2, hdd.2, hm.rr_pos]
    linarith
  have hexp : rexp (w 0) ≤ 2 * ((1 + K.dhi) * K.rhi + K.l₂ * famEta K) / K.rlo := by
    rw [le_div_iff₀ hr]
    have : ρc c.rr c.d c.η w = s₀ c.rr c.d c.η * rexp (w 0) := rfl
    have he := (Real.exp_pos (w 0)).le
    nlinarith
  have hlog : w 0 ≤ Real.log (2 * ((1 + K.dhi) * K.rhi + K.l₂ * famEta K) / K.rlo) := by
    rw [← Real.log_exp (w 0)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  have hy : ynorm w ≤ √(chrSig K * famEta K) :=
    (ynorm_le_of_region hη hw).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hη chrSig_nonneg))
  calc ‖w‖ ≤ |w 0| + ynorm w := norm_le_abs_add_ynorm w
    _ = w 0 + ynorm w := by rw [abs_of_pos hw0]
    _ ≤ boxRadius K := by unfold boxRadius; linarith

/-- **Every box point of the family lies in the ball of radius `boxRadius K`.** -/
theorem Good.norm_polarBox_le {c : ChartAt K} {δ : ℝ} (hη : c.η ≤ famEta K)
    {k : ℕ × ℤ × ℤ} (hk : Good c δ k) {Z : E3} (hZ : Z ∈ boxSet (famL K)) :
    ‖polarBox c.rr c.d c.η (ctrOf c.rr c.d c.η (famL K) k) Z‖ ≤ boxRadius K :=
  norm_le_boxRadius_of_region hη (hk.place hη Z hZ)

/-- The radius is nonnegative once the class height is positive (so it is a valid `ρ`). -/
lemma boxRadius_nonneg (hK : 0 < famEta K) : 0 ≤ boxRadius K := by
  have hr := K.rlo_pos
  have hl := K.l₂_pos
  have hd : 0 ≤ K.dhi := K.dlo_pos.le.trans K.dlo_le
  have hrh : K.rlo ≤ K.rhi := K.rlo_le
  have h1 : 1 ≤ 2 * ((1 + K.dhi) * K.rhi + K.l₂ * famEta K) / K.rlo := by
    rw [le_div_iff₀ hr]; nlinarith
  unfold boxRadius
  have := Real.log_nonneg h1
  have := Real.sqrt_nonneg (chrSig K * famEta K)
  linarith

end MathlibExt.Analysis.Scattering.PolarBoxRadius3D
