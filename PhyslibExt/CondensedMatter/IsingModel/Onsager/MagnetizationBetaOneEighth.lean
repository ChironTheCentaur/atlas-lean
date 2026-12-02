/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalPoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!

# Yang's spontaneous magnetization and the exponent `β = 1/8`

The closed form of the spontaneous magnetization of the square-lattice Ising model with unit
couplings, and its critical behaviour at `β_c = ½ log (1 + √2)`.

## i. Overview

Onsager announced, and C. N. Yang proved (1952), that the spontaneous magnetization of the
square-lattice Ising model is
`M(β) = (1 - sinh⁻⁴ 2β)^{1/8}` for `β > β_c` and `M(β) = 0` for `β ≤ β_c`.

**Scope.** In this file `yangMagnetization` is a *definition*: the right-hand side of Yang's
formula. Its identification with the infinite-volume spontaneous magnetization of the lattice
model (the `h → 0⁺` limit of the magnetization, or the `|x| → ∞` limit of the two-point function)
is not proved here. Everything below is about the closed form.

Put `h = β - β_c` and `f(β) = 1 - sinh(2β)⁻⁴`, so `M = f^{1/8}` above `β_c`. Since
`sinh 2β_c = 1` and `cosh 2β_c = √2`,
`f'(β_c) = 8 cosh 2β_c / sinh⁵ 2β_c = 8√2 = 2^{7/2}`.
So `f(β)/h → 2^{7/2}` and `M(β)/h^{1/8} → (2^{7/2})^{1/8} = 2^{7/16}`: the exponent is `1/8` and
the amplitude is `2^{7/16} ≈ 1.3543`.

## ii. Key results

- `yangMagnetization` : Yang's closed form, `0` at and below `β_c`
- `yangMagnetization_pos`, `yangMagnetization_lt_one` : `0 < M < 1` above `β_c`
- `yangMagnetization_strictMonoOn` : `M` is strictly increasing on `(β_c, ∞)`
- `tendsto_yangMagnetization_atTop` : `M(β) → 1` as `β → ∞`
- `yangMagnetization_div_rpow_tendsto` : `M(β) / (β - β_c)^{1/8} → 2^{7/16}` as `β → β_c⁺`
  (exact exponent and exact amplitude)
- `yangMagnetization_log_div_log_tendsto` : `log M(β) / log (β - β_c) → 1/8` as `β → β_c⁺`
- `continuousAt_yangMagnetization_betaC` : `M` is continuous at `β_c` (the transition is
  continuous: no jump in the order parameter)
- `ising2D_rushbrooke`, `ising2D_josephson`, `ising2D_widom`, `ising2D_fisher` : the 2D scaling
  relations for the exact exponents

## iii. Table of contents

- A. Yang's closed form
- B. Basic properties
- C. The exponent `β = 1/8` and its amplitude
- D. Exact 2D exponents and scaling relations

## iv. References

- C. N. Yang, *The spontaneous magnetization of a two-dimensional Ising model*, Phys. Rev. 85
  (1952) 808-816
- B. M. McCoy and T. T. Wu, *The Two-Dimensional Ising Model*, Harvard University Press (1973),
  Chapter X

-/

@[expose] public section

namespace StatMech.Onsager

open Real Filter Topology Set

/-! ## A. Yang's closed form -/

/-- Yang's closed form for the spontaneous magnetization of the square-lattice Ising model with
unit couplings: `(1 - sinh⁻⁴ 2β)^{1/8}` above `β_c`, and `0` at and below `β_c`.

This is a definition of the closed form only; it is not proved here to equal the lattice
spontaneous magnetization. -/
noncomputable def yangMagnetization (β : ℝ) : ℝ :=
  if ons_betaC < β then (1 - (Real.sinh (2 * β))⁻¹ ^ 4) ^ (1 / 8 : ℝ) else 0

/-- The eighth power of the magnetization above `β_c`: `f(β) = 1 - sinh⁻⁴ 2β`. -/
noncomputable def yangMagEighth (β : ℝ) : ℝ := 1 - (Real.sinh (2 * β))⁻¹ ^ 4

/-- The amplitude `2^{7/16}` of `M(β) ~ A (β - β_c)^{1/8}`. -/
noncomputable def yangAmplitude : ℝ := (2 : ℝ) ^ (7 / 16 : ℝ)

lemma yangMagnetization_eq_of_lt {β : ℝ} (hβ : ons_betaC < β) :
    yangMagnetization β = yangMagEighth β ^ (1 / 8 : ℝ) := by
  simp [yangMagnetization, yangMagEighth, hβ]

lemma yangMagnetization_eq_zero_of_le {β : ℝ} (hβ : β ≤ ons_betaC) :
    yangMagnetization β = 0 := by
  simp [yangMagnetization, not_lt.mpr hβ]

/-! ## B. Basic properties -/

lemma one_lt_sinh_two_mul_of_lt {β : ℝ} (hβ : ons_betaC < β) : 1 < Real.sinh (2 * β) := by
  rw [← ons_betaC_sinh]
  exact Real.sinh_lt_sinh.mpr (by linarith)

lemma yangMagEighth_pos {β : ℝ} (hβ : ons_betaC < β) : 0 < yangMagEighth β := by
  have hs := one_lt_sinh_two_mul_of_lt hβ
  have hinv : (Real.sinh (2 * β))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have hinv0 : 0 < (Real.sinh (2 * β))⁻¹ := inv_pos.mpr (by linarith)
  have : (Real.sinh (2 * β))⁻¹ ^ 4 < 1 := pow_lt_one₀ hinv0.le hinv (by norm_num)
  unfold yangMagEighth; linarith

lemma yangMagEighth_lt_one {β : ℝ} (hβ : ons_betaC < β) : yangMagEighth β < 1 := by
  have hs := one_lt_sinh_two_mul_of_lt hβ
  have hinv0 : 0 < (Real.sinh (2 * β))⁻¹ := inv_pos.mpr (by linarith)
  have : 0 < (Real.sinh (2 * β))⁻¹ ^ 4 := pow_pos hinv0 4
  unfold yangMagEighth; linarith

/-- Above `β_c` the magnetization is positive. -/
theorem yangMagnetization_pos {β : ℝ} (hβ : ons_betaC < β) : 0 < yangMagnetization β := by
  rw [yangMagnetization_eq_of_lt hβ]
  exact Real.rpow_pos_of_pos (yangMagEighth_pos hβ) _

/-- Above `β_c` the magnetization is strictly less than `1`. -/
theorem yangMagnetization_lt_one {β : ℝ} (hβ : ons_betaC < β) : yangMagnetization β < 1 := by
  rw [yangMagnetization_eq_of_lt hβ]
  exact Real.rpow_lt_one (yangMagEighth_pos hβ).le (yangMagEighth_lt_one hβ) (by norm_num)

lemma yangMagnetization_nonneg (β : ℝ) : 0 ≤ yangMagnetization β := by
  by_cases hβ : ons_betaC < β
  · exact (yangMagnetization_pos hβ).le
  · rw [yangMagnetization_eq_zero_of_le (not_lt.mp hβ)]

lemma yangMagnetization_le_one (β : ℝ) : yangMagnetization β ≤ 1 := by
  by_cases hβ : ons_betaC < β
  · exact (yangMagnetization_lt_one hβ).le
  · rw [yangMagnetization_eq_zero_of_le (not_lt.mp hβ)]; norm_num

/-- The magnetization is positive exactly above `β_c`. -/
theorem yangMagnetization_pos_iff (β : ℝ) : 0 < yangMagnetization β ↔ ons_betaC < β := by
  refine ⟨fun h => ?_, yangMagnetization_pos⟩
  by_contra hβ
  rw [yangMagnetization_eq_zero_of_le (not_lt.mp hβ)] at h
  exact lt_irrefl _ h

lemma yangMagEighth_strictMonoOn : StrictMonoOn yangMagEighth (Ioi ons_betaC) := by
  intro a ha b hb hab
  have hsa := one_lt_sinh_two_mul_of_lt ha
  have hsab : Real.sinh (2 * a) < Real.sinh (2 * b) := Real.sinh_lt_sinh.mpr (by linarith)
  have hia : (Real.sinh (2 * b))⁻¹ < (Real.sinh (2 * a))⁻¹ :=
    inv_strictAnti₀ (by linarith) hsab
  have hib : 0 < (Real.sinh (2 * b))⁻¹ := inv_pos.mpr (by linarith)
  have : (Real.sinh (2 * b))⁻¹ ^ 4 < (Real.sinh (2 * a))⁻¹ ^ 4 :=
    pow_lt_pow_left₀ hia hib.le (by norm_num)
  unfold yangMagEighth; linarith

/-- The magnetization is strictly increasing in `β` on `(β_c, ∞)`. -/
theorem yangMagnetization_strictMonoOn : StrictMonoOn yangMagnetization (Ioi ons_betaC) := by
  intro a ha b hb hab
  rw [yangMagnetization_eq_of_lt ha, yangMagnetization_eq_of_lt hb]
  exact Real.rpow_lt_rpow (yangMagEighth_pos ha).le (yangMagEighth_strictMonoOn ha hb hab)
    (by norm_num)

/-- At zero temperature the magnetization saturates: `M(β) → 1` as `β → ∞`. -/
theorem tendsto_yangMagnetization_atTop : Tendsto yangMagnetization atTop (𝓝 1) := by
  have hs : Tendsto (fun β : ℝ => Real.sinh (2 * β)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
    exact Real.self_le_sinh_iff.mpr (by simp; linarith)
  have hf : Tendsto yangMagEighth atTop (𝓝 1) := by
    have h0 : Tendsto (fun β : ℝ => (Real.sinh (2 * β))⁻¹ ^ 4) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp hs).pow 4
      rw [zero_pow (by norm_num)] at this
      exact this
    have := (tendsto_const_nhds (x := (1:ℝ))).sub h0
    rw [sub_zero] at this
    exact this
  have hr : Tendsto (fun β => yangMagEighth β ^ (1 / 8 : ℝ)) atTop (𝓝 1) := by
    have := hf.rpow_const (p := (1 / 8 : ℝ)) (Or.inl one_ne_zero)
    simpa using this
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop ons_betaC] with β hβ
  rw [yangMagnetization_eq_of_lt hβ]

/-! ## C. The exponent `β = 1/8` and its amplitude -/

lemma ons_betaC_cosh : Real.cosh (2 * ons_betaC) = Real.sqrt 2 := by
  have h := Real.cosh_sq (2 * ons_betaC)
  rw [ons_betaC_sinh] at h
  have hpos : 0 < Real.cosh (2 * ons_betaC) := Real.cosh_pos _
  rw [← Real.sqrt_sq hpos.le, h]
  norm_num

lemma yangMagEighth_betaC : yangMagEighth ons_betaC = 0 := by
  simp [yangMagEighth, ons_betaC_sinh]

/-- `f'(β_c) = 8 cosh 2β_c / sinh⁵ 2β_c = 8√2`. -/
lemma hasDerivAt_yangMagEighth_betaC :
    HasDerivAt yangMagEighth (8 * Real.sqrt 2) ons_betaC := by
  have hs : HasDerivAt (fun β : ℝ => Real.sinh (2 * β))
      (Real.cosh (2 * ons_betaC) * 2) ons_betaC := by
    have := ((hasDerivAt_id ons_betaC).const_mul 2).sinh
    simpa using this
  have hne : Real.sinh (2 * ons_betaC) ≠ 0 := by rw [ons_betaC_sinh]; norm_num
  have hinv := hs.inv hne
  have hpow := hinv.pow 4
  have hf := hpow.const_sub 1
  have key : yangMagEighth = fun β => 1 - (fun x => (Real.sinh (2 * x))⁻¹) β ^ 4 := by
    funext β; rfl
  rw [key]
  convert hf using 1
  simp only [Pi.inv_apply]
  rw [ons_betaC_sinh, ons_betaC_cosh]
  norm_num
  ring

/-- `f(β)/(β - β_c) → 8√2` as `β → β_c⁺`. -/
lemma yangMagEighth_div_tendsto :
    Tendsto (fun β => yangMagEighth β / (β - ons_betaC)) (𝓝[>] ons_betaC)
      (𝓝 (8 * Real.sqrt 2)) := by
  have h := hasDerivAt_yangMagEighth_betaC.tendsto_slope
  have h' : Tendsto (fun β => yangMagEighth β / (β - ons_betaC)) (𝓝[≠] ons_betaC)
      (𝓝 (8 * Real.sqrt 2)) := by
    refine h.congr' (Eventually.of_forall fun β => ?_)
    simp [slope_def_field, yangMagEighth_betaC]
  exact h'.mono_left (nhdsGT_le_nhdsNE ons_betaC)

/-- `(8√2)^{1/8} = 2^{7/16}`. -/
lemma eight_sqrt_two_rpow : (8 * Real.sqrt 2) ^ (1 / 8 : ℝ) = yangAmplitude := by
  have h8 : (8 : ℝ) * Real.sqrt 2 = (2 : ℝ) ^ (7 / 2 : ℝ) := by
    rw [show (7 / 2 : ℝ) = 3 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.sqrt_eq_rpow]
    norm_num
  rw [h8, ← Real.rpow_mul (by norm_num), yangAmplitude]
  norm_num

/-- **Exponent `β = 1/8` with exact amplitude.** As `β → β_c⁺`,
`M(β) / (β - β_c)^{1/8} → 2^{7/16}`. -/
theorem yangMagnetization_div_rpow_tendsto :
    Tendsto (fun β => yangMagnetization β / (β - ons_betaC) ^ (1 / 8 : ℝ)) (𝓝[>] ons_betaC)
      (𝓝 yangAmplitude) := by
  have h := (yangMagEighth_div_tendsto).rpow_const (p := (1 / 8 : ℝ))
    (Or.inl (by positivity))
  rw [eight_sqrt_two_rpow] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hβ' : ons_betaC < β := hβ
  rw [yangMagnetization_eq_of_lt hβ', Real.div_rpow (yangMagEighth_pos hβ').le
    (by linarith)]

lemma yangAmplitude_pos : 0 < yangAmplitude := Real.rpow_pos_of_pos (by norm_num) _

/-- The magnetization vanishes continuously as `β → β_c⁺`. -/
theorem yangMagnetization_tendsto_zero :
    Tendsto yangMagnetization (𝓝[>] ons_betaC) (𝓝 0) := by
  have hh : Tendsto (fun β => (β - ons_betaC) ^ (1 / 8 : ℝ)) (𝓝[>] ons_betaC) (𝓝 0) := by
    have hc : Tendsto (fun β => β - ons_betaC) (𝓝[>] ons_betaC) (𝓝 0) := by
      have h0 : Tendsto (fun β : ℝ => β - ons_betaC) (𝓝 ons_betaC)
          (𝓝 (ons_betaC - ons_betaC)) := tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have := hc.rpow_const (p := (1 / 8 : ℝ)) (Or.inr (by norm_num))
    simpa using this
  have hp := yangMagnetization_div_rpow_tendsto.mul hh
  rw [mul_zero] at hp
  refine hp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  have hβ' : 0 < β - ons_betaC := sub_pos.mpr hβ
  have : (β - ons_betaC) ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hβ' _).ne'
  field_simp

/-- **Continuous transition.** `M` is continuous at `β_c`. -/
theorem continuousAt_yangMagnetization_betaC : ContinuousAt yangMagnetization ons_betaC := by
  have hval : yangMagnetization ons_betaC = 0 := yangMagnetization_eq_zero_of_le le_rfl
  have hle : Tendsto yangMagnetization (𝓝[≤] ons_betaC) (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    exact (yangMagnetization_eq_zero_of_le hβ).symm
  have := hle.sup yangMagnetization_tendsto_zero
  rw [nhdsLE_sup_nhdsGT] at this
  rw [ContinuousAt, hval]
  exact this

/-- **Exponent `β = 1/8`, logarithmic form.** As `β → β_c⁺`,
`log M(β) / log (β - β_c) → 1/8`. -/
theorem yangMagnetization_log_div_log_tendsto :
    Tendsto (fun β => Real.log (yangMagnetization β) / Real.log (β - ons_betaC))
      (𝓝[>] ons_betaC) (𝓝 (1 / 8)) := by
  have hc : Tendsto (fun β => β - ons_betaC) (𝓝[>] ons_betaC) (𝓝[>] 0) := by
    have h1 : Tendsto (fun β => β - ons_betaC) (𝓝[>] ons_betaC) (𝓝 0) := by
      have h0 : Tendsto (fun β : ℝ => β - ons_betaC) (𝓝 ons_betaC)
          (𝓝 (ons_betaC - ons_betaC)) := tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨h1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with β hβ
    exact sub_pos.mpr hβ
  have hlog : Tendsto (fun β => Real.log (β - ons_betaC)) (𝓝[>] ons_betaC) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hc
  have hinv : Tendsto (fun β => (Real.log (β - ons_betaC))⁻¹) (𝓝[>] ons_betaC) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp hlog
  have hr : Tendsto (fun β => Real.log (yangMagnetization β / (β - ons_betaC) ^ (1 / 8 : ℝ)))
      (𝓝[>] ons_betaC) (𝓝 (Real.log yangAmplitude)) :=
    (Real.continuousAt_log yangAmplitude_pos.ne').tendsto.comp
      yangMagnetization_div_rpow_tendsto
  have hsum := (hr.mul hinv).add (tendsto_const_nhds (x := (1 / 8 : ℝ)))
  rw [mul_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    hlog.eventually (eventually_lt_atBot (0 : ℝ))] with β hβ hl
  have hβ' : ons_betaC < β := hβ
  have hh : 0 < β - ons_betaC := sub_pos.mpr hβ'
  have hM := yangMagnetization_pos hβ'
  have hp : 0 < (β - ons_betaC) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hh _
  rw [Real.log_div hM.ne' hp.ne', Real.log_rpow hh, sub_mul, mul_assoc,
    mul_inv_cancel₀ hl.ne, div_eq_mul_inv]
  ring

/-! ## D. Exact 2D exponents and scaling relations

The exact critical exponents of the square-lattice Ising model. In this repository:

- `α = 0` (logarithmic specific heat) is the sharp two-sided Onsager asymptotic
  `p''(β) = (8/π) log (1/|β - β_c|) + O(1)` (`Onsager/SpecificHeatSharp.lean`,
  `Onsager/SpecificHeatBelow.lean`, stacked PRs #6 and #7);
- `ν = 1` is the axis mass gap `m(β) = 2(β* - β)` of `Onsager/CriticalExponents2D.lean` (PR #1);
- `β = 1/8` is `yangMagnetization_div_rpow_tendsto` above, for Yang's closed form.

The values `γ = 7/4`, `δ = 15` and `η = 1/4` are the literature values (Wu 1966; McCoy-Wu 1973;
Fisher 1959) and are *not* derived here. The relations below are exact arithmetic checks of the
values, not derivations of the relations. -/

/-- The exact 2D Ising specific-heat exponent `α = 0`. -/
def ising2DAlpha : ℚ := 0
/-- The exact 2D Ising magnetization exponent `β = 1/8`. -/
def ising2DBeta : ℚ := 1 / 8
/-- The 2D Ising susceptibility exponent `γ = 7/4` (literature value). -/
def ising2DGamma : ℚ := 7 / 4
/-- The 2D Ising critical-isotherm exponent `δ = 15` (literature value). -/
def ising2DDelta : ℚ := 15
/-- The exact 2D Ising correlation-length exponent `ν = 1`. -/
def ising2DNu : ℚ := 1
/-- The 2D Ising anomalous dimension `η = 1/4` (literature value). -/
def ising2DEta : ℚ := 1 / 4

/-- The exponent `ising2DBeta` is the one realised by Yang's closed form. -/
theorem ising2DBeta_eq_yang_exponent :
    Tendsto (fun β => Real.log (yangMagnetization β) / Real.log (β - ons_betaC))
      (𝓝[>] ons_betaC) (𝓝 (ising2DBeta : ℝ)) := by
  have h := yangMagnetization_log_div_log_tendsto
  simpa [ising2DBeta] using h

/-- Rushbrooke: `α + 2β + γ = 2`. -/
theorem ising2D_rushbrooke : ising2DAlpha + 2 * ising2DBeta + ising2DGamma = 2 := by
  norm_num [ising2DAlpha, ising2DBeta, ising2DGamma]

/-- Josephson (hyperscaling) in `d = 2`: `d ν = 2 - α`. -/
theorem ising2D_josephson : 2 * ising2DNu = 2 - ising2DAlpha := by
  norm_num [ising2DNu, ising2DAlpha]

/-- Widom: `γ = β (δ - 1)`. -/
theorem ising2D_widom : ising2DGamma = ising2DBeta * (ising2DDelta - 1) := by
  norm_num [ising2DGamma, ising2DBeta, ising2DDelta]

/-- Fisher: `γ = ν (2 - η)`. -/
theorem ising2D_fisher : ising2DGamma = ising2DNu * (2 - ising2DEta) := by
  norm_num [ising2DGamma, ising2DNu, ising2DEta]

/-- Hyperscaling for `β` in `d = 2`: `2β = ν (d - 2 + η)`. -/
theorem ising2D_beta_hyperscaling : 2 * ising2DBeta = ising2DNu * (2 - 2 + ising2DEta) := by
  norm_num [ising2DBeta, ising2DNu, ising2DEta]

end StatMech.Onsager
