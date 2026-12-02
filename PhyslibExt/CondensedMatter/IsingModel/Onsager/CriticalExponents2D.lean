/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalPoint
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!

# The correlation-length exponent `ν = 1` of the square-lattice Ising model

The Kramers-Wannier dual inverse temperature `β*`, Onsager's axis mass gap `m(β) = 2(β* - β)`, and
its linear vanishing at the critical point.

## i. Overview

The dual inverse temperature is `β* = -½ log tanh β`, so that `tanh β* = e^{-2β}` (Kramers and
Wannier). Onsager's exact inverse correlation length along a lattice axis in the disordered phase is
`m(β) = 2(β* - β) = log coth β - 2β`. This file takes that formula as the definition of the mass gap
`ons_massGap`; the identification of `m(β)` with the exponential decay rate of the two-point
function is **not** proved here.

From the definition: `β_c* = β_c`, so `m(β_c) = 0`; `m` is strictly decreasing on `(0, ∞)` with
`m'(β) = -1 / (sinh β cosh β) - 2`, hence `m > 0` exactly on `(0, β_c)`; and `m'(β_c) = -4`. So
`m(β) / (β_c - β) → 4` as `β → β_c⁻`, and the correlation length `ξ = 1 / m` satisfies
`log ξ(β) / log (1 / (β_c - β)) → 1`, which is the exponent statement `ν = 1`.

The constant is `4`, not `2√2`: `dβ*/dβ = -1 / sinh 2β = -1` at `β_c`, so
`β* - β ≈ 2(β_c - β)`.

## ii. Key results

- `ons_dualBeta` : the Kramers-Wannier dual inverse temperature `β* = -½ log tanh β`
- `ons_massGap` : Onsager's axis mass gap `m(β) = 2(β* - β)`
- `ons_dualBeta_betaC` : `β_c* = β_c`
- `ons_hasDerivAt_massGap` : `m'(β) = -1 / (sinh β cosh β) - 2` for `β > 0`
- `ons_massGap_pos_iff` : for `β > 0`, `m(β) > 0 ↔ β < β_c`
- `ons_massGap_slope_tendsto` : `m(β) / (β_c - β) → 4` as `β → β_c⁻`
- `ons_nu_eq_one` : `log ξ(β) / log (1 / (β_c - β)) → 1` as `β → β_c⁻`

## iii. Table of contents

- A. The dual inverse temperature
- B. The mass gap and its derivative
- C. The exponent `ν = 1`

## iv. References

- H. A. Kramers and G. H. Wannier, *Statistics of the two-dimensional ferromagnet. Part I*, Phys.
  Rev. 60 (1941) 252-262
- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. 65 (1944) 117-149
- B. M. McCoy and T. T. Wu, *The Two-Dimensional Ising Model*, Harvard University Press (1973)

-/

@[expose] public section

open Filter Topology

namespace StatMech.Onsager

/-! ## A. The dual inverse temperature -/

/-- The Kramers-Wannier dual inverse temperature `β* = -½ log tanh β`, so `tanh β* = e^{-2β}`. -/
noncomputable def ons_dualBeta (β : ℝ) : ℝ := -(1 / 2) * Real.log (Real.tanh β)

lemma ons_tanh_eq_sinh_two_div (x : ℝ) :
    Real.tanh x = Real.sinh (2 * x) / (1 + Real.cosh (2 * x)) := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul, Real.cosh_two_mul]
  have h := Real.cosh_sq_sub_sinh_sq x
  have hden : 1 + (Real.cosh x ^ 2 + Real.sinh x ^ 2) = 2 * Real.cosh x ^ 2 := by
    linarith
  rw [hden]
  field_simp

lemma ons_cosh_two_betaC : Real.cosh (2 * ons_betaC) = Real.sqrt 2 := by
  have h := Real.cosh_sq_sub_sinh_sq (2 * ons_betaC)
  rw [ons_betaC_sinh] at h
  have hpos : 0 < Real.cosh (2 * ons_betaC) := Real.cosh_pos _
  have hsq : Real.cosh (2 * ons_betaC) ^ 2 = 2 := by linarith
  rw [← Real.sqrt_sq hpos.le, hsq]

lemma ons_tanh_betaC : Real.tanh ons_betaC = Real.sqrt 2 - 1 := by
  rw [ons_tanh_eq_sinh_two_div, ons_betaC_sinh, ons_cosh_two_betaC]
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  field_simp
  nlinarith [hs]

/-- **Self-duality of the critical point**: `β_c* = β_c`. -/
theorem ons_dualBeta_betaC : ons_dualBeta ons_betaC = ons_betaC := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  have hprod : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by nlinarith [hs]
  have hinv : Real.sqrt 2 - 1 = (1 + Real.sqrt 2)⁻¹ :=
    (inv_eq_of_mul_eq_one_right hprod).symm
  unfold ons_dualBeta
  rw [ons_tanh_betaC, hinv, Real.log_inv]
  unfold ons_betaC
  ring

/-! ## B. The mass gap and its derivative -/

/-- Onsager's inverse correlation length along a lattice axis, `m(β) = 2(β* - β)`, taken here as a
definition. Its identification with the decay rate of the two-point function is not proved. -/
noncomputable def ons_massGap (β : ℝ) : ℝ := 2 * (ons_dualBeta β - β)

/-- The correlation length `ξ(β) = 1 / m(β)`. -/
noncomputable def ons_corrLength (β : ℝ) : ℝ := (ons_massGap β)⁻¹

lemma ons_massGap_betaC : ons_massGap ons_betaC = 0 := by
  unfold ons_massGap
  rw [ons_dualBeta_betaC, sub_self, mul_zero]

/-- The derivative of the mass gap, `m'(β) = -1 / (sinh β cosh β) - 2`, for `β > 0`. -/
theorem ons_hasDerivAt_massGap {β : ℝ} (hβ : 0 < β) :
    HasDerivAt ons_massGap (-1 / (Real.sinh β * Real.cosh β) - 2) β := by
  have hsh : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hch : 0 < Real.cosh β := Real.cosh_pos β
  have htanh : HasDerivAt (fun x => Real.sinh x / Real.cosh x)
      ((Real.cosh β * Real.cosh β - Real.sinh β * Real.sinh β) / Real.cosh β ^ 2) β :=
    (Real.hasDerivAt_sinh β).div (Real.hasDerivAt_cosh β) hch.ne'
  have hfun : (fun x => Real.sinh x / Real.cosh x) = Real.tanh := by
    funext x; rw [Real.tanh_eq_sinh_div_cosh]
  rw [hfun] at htanh
  have htne : Real.tanh β ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]; positivity
  have hlog := htanh.log htne
  have hm : HasDerivAt ons_massGap
      (2 * (-(1 / 2) *
        ((Real.cosh β * Real.cosh β - Real.sinh β * Real.sinh β) / Real.cosh β ^ 2 /
          Real.tanh β) - 1)) β := by
    have := ((hlog.const_mul (-(1 / 2 : ℝ))).sub (hasDerivAt_id β)).const_mul (2 : ℝ)
    exact this
  convert hm using 1
  have h1 : Real.cosh β * Real.cosh β - Real.sinh β * Real.sinh β = 1 := by
    have := Real.cosh_sq_sub_sinh_sq β; nlinarith
  rw [h1, Real.tanh_eq_sinh_div_cosh]
  field_simp

lemma ons_massGap_deriv_neg {β : ℝ} (hβ : 0 < β) :
    -1 / (Real.sinh β * Real.cosh β) - 2 < 0 := by
  have hsh : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hch : 0 < Real.cosh β := Real.cosh_pos β
  have : 0 < 1 / (Real.sinh β * Real.cosh β) := by positivity
  rw [neg_div]
  linarith

lemma ons_massGap_deriv_betaC :
    -1 / (Real.sinh ons_betaC * Real.cosh ons_betaC) - 2 = -4 := by
  have h : Real.sinh ons_betaC * Real.cosh ons_betaC = 1 / 2 := by
    have := ons_betaC_sinh
    rw [Real.sinh_two_mul] at this
    linarith
  rw [h]
  norm_num

/-- `m'(β_c) = -4`. -/
theorem ons_hasDerivAt_massGap_betaC : HasDerivAt ons_massGap (-4) ons_betaC := by
  have h := ons_hasDerivAt_massGap ons_betaC_pos
  rwa [ons_massGap_deriv_betaC] at h

/-- The mass gap is strictly decreasing on `(0, ∞)`. -/
theorem ons_massGap_strictAntiOn : StrictAntiOn ons_massGap (Set.Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (f' := fun β => -1 / (Real.sinh β * Real.cosh β) - 2) ?_ ?_ ?_
  · intro x hx
    exact (ons_hasDerivAt_massGap hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (ons_hasDerivAt_massGap hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact ons_massGap_deriv_neg hx

/-- For `β > 0` the mass gap is positive exactly in the disordered phase `β < β_c`. -/
theorem ons_massGap_pos_iff {β : ℝ} (hβ : 0 < β) : 0 < ons_massGap β ↔ β < ons_betaC := by
  have hc : ons_betaC ∈ Set.Ioi (0 : ℝ) := ons_betaC_pos
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := ons_massGap_strictAntiOn.antitoneOn hc hβ hle
    rw [ons_massGap_betaC] at this
    linarith
  · intro h
    have := ons_massGap_strictAntiOn hβ hc h
    rwa [ons_massGap_betaC] at this

/-! ## C. The exponent `ν = 1` -/

/-- **Linear vanishing of the mass gap**: `m(β) / (β_c - β) → 4` as `β → β_c⁻`. -/
theorem ons_massGap_slope_tendsto :
    Tendsto (fun β => ons_massGap β / (ons_betaC - β)) (𝓝[<] ons_betaC) (𝓝 4) := by
  have h := hasDerivAt_iff_tendsto_slope.mp ons_hasDerivAt_massGap_betaC
  have h' : Tendsto (slope ons_massGap ons_betaC) (𝓝[<] ons_betaC) (𝓝 (-4)) :=
    h.mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  have hneg := h'.neg
  rw [neg_neg] at hneg
  refine hneg.congr' (Eventually.of_forall fun β => ?_)
  rw [slope_def_field, ons_massGap_betaC, sub_zero]
  rcases eq_or_ne β ons_betaC with rfl | hne
  · simp
  · change _ = ons_massGap β / (ons_betaC - β)
    have : ons_betaC - β = -(β - ons_betaC) := by ring
    rw [this, div_neg]

lemma ons_tendsto_log_inv_gap :
    Tendsto (fun β => Real.log (1 / (ons_betaC - β))) (𝓝[<] ons_betaC) atTop := by
  have h0 : Tendsto (fun β => ons_betaC - β) (𝓝[<] ons_betaC) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun β => ons_betaC - β) (𝓝 ons_betaC) (𝓝 (ons_betaC - ons_betaC)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact sub_pos.mpr hβ
  have hinv := tendsto_inv_nhdsGT_zero.comp h0
  have hlog := Real.tendsto_log_atTop.comp hinv
  refine hlog.congr' (Eventually.of_forall fun β => ?_)
  simp [one_div]

/-- **`ν = 1`.** The correlation length `ξ = 1 / m` satisfies
`log ξ(β) / log (1 / (β_c - β)) → 1` as `β → β_c⁻`. -/
theorem ons_nu_eq_one :
    Tendsto (fun β => Real.log (ons_corrLength β) / Real.log (1 / (ons_betaC - β)))
      (𝓝[<] ons_betaC) (𝓝 1) := by
  set L : ℝ → ℝ := fun β => Real.log (1 / (ons_betaC - β)) with hL
  set r : ℝ → ℝ := fun β => ons_massGap β / (ons_betaC - β) with hr
  have hLtop : Tendsto L (𝓝[<] ons_betaC) atTop := ons_tendsto_log_inv_gap
  have hrlim : Tendsto r (𝓝[<] ons_betaC) (𝓝 4) := ons_massGap_slope_tendsto
  have hlogr : Tendsto (fun β => Real.log (r β)) (𝓝[<] ons_betaC) (𝓝 (Real.log 4)) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp hrlim
  have hquot : Tendsto (fun β => Real.log (r β) / L β) (𝓝[<] ons_betaC) (𝓝 0) :=
    hlogr.div_atTop hLtop
  have hlim : Tendsto (fun β => 1 - Real.log (r β) / L β) (𝓝[<] ons_betaC) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hquot
  refine hlim.congr' ?_
  have hpos : ∀ᶠ β in 𝓝[<] ons_betaC, 0 < r β := hrlim.eventually (lt_mem_nhds (by norm_num))
  have hLpos : ∀ᶠ β in 𝓝[<] ons_betaC, 0 < L β := hLtop.eventually_gt_atTop 0
  filter_upwards [hpos, hLpos, self_mem_nhdsWithin] with β hrβ hLβ hβ
  have hgap : 0 < ons_betaC - β := sub_pos.mpr hβ
  have hm : ons_massGap β = r β * (ons_betaC - β) := by
    simp only [hr]; field_simp
  have hmpos : 0 < ons_massGap β := by rw [hm]; positivity
  have hξ : Real.log (ons_corrLength β) = L β - Real.log (r β) := by
    simp only [ons_corrLength, hL, Real.log_inv, hm]
    rw [Real.log_mul hrβ.ne' hgap.ne', one_div, Real.log_inv]
    ring
  change 1 - Real.log (r β) / L β = Real.log (ons_corrLength β) / L β
  rw [hξ]
  field_simp

end StatMech.Onsager
