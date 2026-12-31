/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Changing the quantisation between neighbouring boxes (rung 4f, overlap lemma)

The gauge part of `A_F` is built box by box (BRIEF_4F 16:25Z):
`A_G = Σ_j ψ_j d^s_F ⟨D_j⟩⁻³ (d^s_F)* ψ_j`, where `⟨D_j⟩⁻³` is the Fourier multiplier
`(F² + |ζ|²)^{-3/2}` in box `j`'s own scattering-normalised coordinates. On the overlap of two
neighbouring boxes `j, k`, the two coordinate systems differ by an affine map whose linear part
is `1 + O(R x_j)`; translations commute with Fourier multipliers, and a linear change `L` turns
the multiplier `m(ζ)` into `m(Lᵀ ζ)`. So the overlap term `ψ_k² (Op_k − Op_j)(φ_j u)` is
`d^s_F (⟨D_k⟩⁻³ − ⟨D_j⟩⁻³) (d^s_F)*` applied to `φ_j u`, and this file bounds the symbol of the
middle factor RELATIVE to `⟨D_j⟩⁻³`:

  `|⟨ζ'⟩⁻³ − ⟨ζ⟩⁻³| ≤ 168 ε ⟨ζ⟩⁻³`   whenever `‖ζ' − ζ‖ ≤ ε ‖ζ‖`, `0 ≤ ε ≤ 1/4`.

Hence `⟨D_k⟩⁻³ − ⟨D_j⟩⁻³` obeys every Fourier-weighted bound that `⟨D_j⟩⁻³` obeys, times `168 ε`
(`lintegral_weighted_sub_le`). With `ε = C R x_j` and the uniform bounds for `d^s_F ⟨D⟩⁻³` from
4e-op (`dM_symbol_le`), the overlap term is of the freezing shape `O(R x_j) ‖u‖_{L²(nbrs j)}`
and folds into the hypothesis `hgauge` of `ScatStarOpAssembly3D.star_op_assembly`.

## Main results

* `jw`: `⟨ζ⟩ = √(F² + ‖ζ‖²)`.
* `inv_jw_cube_sub_le`: the relative symbol bound above (explicit constant 168).
* `inv_jw_cube_linear_sub_le`: the same for `ζ' = L ζ` with `‖L − 1‖ ≤ ε`.
* `lintegral_weighted_sub_le`: the multiplier difference in any weighted `L²` norm.

As far as we know nothing here is new; it is the elementary step that box-wise quantisation
(our choice of gauge penalty, with the frozen symbol of Stefanov–Uhlmann–Vasy) needs.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatBoxQuantChange3D

open Real MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E]

/-- `⟨ζ⟩ = √(F² + ‖ζ‖²)`. -/
def jw (F : ℝ) (ζ : E) : ℝ := Real.sqrt (F ^ 2 + ‖ζ‖ ^ 2)

lemma jw_pos {F : ℝ} (hF : 0 < F) (ζ : E) : 0 < jw F ζ :=
  Real.sqrt_pos.2 (by positivity)

lemma jw_sq {F : ℝ} (ζ : E) : jw F ζ ^ 2 = F ^ 2 + ‖ζ‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- **Relative symbol bound under a change of quantisation.** If `‖ζ' − ζ‖ ≤ ε ‖ζ‖` with
`0 ≤ ε ≤ 1/4`, then `|⟨ζ'⟩⁻³ − ⟨ζ⟩⁻³| ≤ 168 ε ⟨ζ⟩⁻³`. -/
theorem inv_jw_cube_sub_le {F : ℝ} (hF : 0 < F) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    {ζ ζ' : E} (h : ‖ζ' - ζ‖ ≤ ε * ‖ζ‖) :
    |1 / jw F ζ' ^ 3 - 1 / jw F ζ ^ 3| ≤ 168 * ε * (1 / jw F ζ ^ 3) := by
  set u := jw F ζ with hu
  set u' := jw F ζ' with hu'
  have hu0 : 0 < u := jw_pos hF ζ
  have hu0' : 0 < u' := jw_pos hF ζ'
  have hn := norm_nonneg ζ
  have hn' := norm_nonneg ζ'
  -- ‖ζ'‖ is within ε‖ζ‖ of ‖ζ‖
  have hd : |‖ζ'‖ - ‖ζ‖| ≤ ε * ‖ζ‖ := (abs_norm_sub_norm_le ζ' ζ).trans h
  have hd1 := (abs_le.1 hd).1
  have hd2 := (abs_le.1 hd).2
  -- |u'² − u²| ≤ 3 ε u²
  have hsq : |u' ^ 2 - u ^ 2| ≤ 3 * ε * u ^ 2 := by
    rw [hu, hu', jw_sq, jw_sq]
    have e : F ^ 2 + ‖ζ'‖ ^ 2 - (F ^ 2 + ‖ζ‖ ^ 2) = (‖ζ'‖ - ‖ζ‖) * (‖ζ'‖ + ‖ζ‖) := by ring
    rw [e, abs_mul]
    have h2 : |‖ζ'‖ + ‖ζ‖| ≤ (2 + ε) * ‖ζ‖ := by
      rw [abs_of_nonneg (by positivity)]; linarith
    calc |‖ζ'‖ - ‖ζ‖| * |‖ζ'‖ + ‖ζ‖| ≤ (ε * ‖ζ‖) * ((2 + ε) * ‖ζ‖) :=
          mul_le_mul hd h2 (abs_nonneg _) (by positivity)
      _ ≤ 3 * ε * (F ^ 2 + ‖ζ‖ ^ 2) := by nlinarith [sq_nonneg F, mul_nonneg hε0 (sq_nonneg ‖ζ‖)]
  have hsq1 := (abs_le.1 hsq).1
  have hsq2 := (abs_le.1 hsq).2
  -- u/2 ≤ u' ≤ 2u
  have hlo : u / 2 ≤ u' := by
    by_contra hc; push Not at hc
    have : u' ^ 2 < (u / 2) ^ 2 := by nlinarith
    nlinarith
  have hhi : u' ≤ 2 * u := by
    by_contra hc; push Not at hc
    have : (2 * u) ^ 2 < u' ^ 2 := by nlinarith
    nlinarith
  -- |u' − u| ≤ 3 ε u
  have hdiff : |u' - u| ≤ 3 * ε * u := by
    have e : u' ^ 2 - u ^ 2 = (u' - u) * (u' + u) := by ring
    have hpos : 0 < u' + u := by positivity
    have : |u' - u| * (u' + u) ≤ 3 * ε * u ^ 2 := by
      have key : |u' - u| * (u' + u) = |u' ^ 2 - u ^ 2| := by
        rw [e, abs_mul, abs_of_pos hpos]
      rw [key]; exact hsq
    have h3 : |u' - u| * u ≤ 3 * ε * u * u := by
      have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hu0'.le : u ≤ u' + u)
        (abs_nonneg (u' - u))
      nlinarith
    exact le_of_mul_le_mul_right h3 hu0
  -- the cube difference
  have hcube : |u ^ 3 - u' ^ 3| ≤ 21 * ε * u ^ 3 := by
    have e : u ^ 3 - u' ^ 3 = (u - u') * (u ^ 2 + u * u' + u' ^ 2) := by ring
    rw [e, abs_mul, abs_sub_comm]
    have hq : |u ^ 2 + u * u' + u' ^ 2| ≤ 7 * u ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    calc |u' - u| * |u ^ 2 + u * u' + u' ^ 2| ≤ (3 * ε * u) * (7 * u ^ 2) :=
          mul_le_mul hdiff hq (abs_nonneg _) (by positivity)
      _ = 21 * ε * u ^ 3 := by ring
  have hu3 : 0 < u ^ 3 := by positivity
  have hu3' : u ^ 3 / 8 ≤ u' ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hlo 3
    calc u ^ 3 / 8 = (u / 2) ^ 3 := by ring
      _ ≤ u' ^ 3 := this
  have hu3'0 : 0 < u' ^ 3 := by positivity
  have e : 1 / u' ^ 3 - 1 / u ^ 3 = (u ^ 3 - u' ^ 3) / (u ^ 3 * u' ^ 3) := by
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hu3 hu3'0), div_le_iff₀ (mul_pos hu3 hu3'0)]
  calc |u ^ 3 - u' ^ 3| ≤ 21 * ε * u ^ 3 := hcube
    _ = 168 * ε * (1 / u ^ 3) * (u ^ 3 * (u ^ 3 / 8)) := by field_simp; ring
    _ ≤ 168 * ε * (1 / u ^ 3) * (u ^ 3 * u' ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hu3' hu3.le

/-- **Linear change of coordinates.** If `‖L − 1‖ ≤ ε ≤ 1/4`, then
`|⟨L ζ⟩⁻³ − ⟨ζ⟩⁻³| ≤ 168 ε ⟨ζ⟩⁻³` for every `ζ`. -/
theorem inv_jw_cube_linear_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ} (hF : 0 < F) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) {L : V →L[ℝ] V}
    (hL : ‖L - ContinuousLinearMap.id ℝ V‖ ≤ ε) (ζ : V) :
    |1 / jw F (L ζ) ^ 3 - 1 / jw F ζ ^ 3| ≤ 168 * ε * (1 / jw F ζ ^ 3) := by
  refine inv_jw_cube_sub_le hF hε0 hε ?_
  have : L ζ - ζ = (L - ContinuousLinearMap.id ℝ V) ζ := by simp
  rw [this]
  exact ((L - ContinuousLinearMap.id ℝ V).le_opNorm ζ).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- **In every weighted `L²` norm.** For any weight `W ≥ 0` and any field `g`, the difference of
the two multipliers is at most `168 ε` times `⟨D⟩⁻³`:
`∫⁻ W |(⟨ζ'⟩⁻³ − ⟨ζ⟩⁻³) g|² ≤ (168 ε)² ∫⁻ W |⟨ζ⟩⁻³ g|²`, pointwise in the frequency. -/
theorem lintegral_weighted_sub_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {F : ℝ} (hF : 0 < F) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (ζ ζ' : α → E)
    (h : ∀ ν, ‖ζ' ν - ζ ν‖ ≤ ε * ‖ζ ν‖) (W : α → ℝ) (hW : ∀ ν, 0 ≤ W ν) (g : α → ℝ) :
    ∫⁻ ν, ENNReal.ofReal (W ν * ((1 / jw F (ζ' ν) ^ 3 - 1 / jw F (ζ ν) ^ 3) * g ν) ^ 2) ∂μ ≤
      ENNReal.ofReal ((168 * ε) ^ 2) *
        ∫⁻ ν, ENNReal.ofReal (W ν * ((1 / jw F (ζ ν) ^ 3) * g ν) ^ 2) ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ν => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb := inv_jw_cube_sub_le hF hε0 hε (h ν)
  have hsq : ((1 / jw F (ζ' ν) ^ 3 - 1 / jw F (ζ ν) ^ 3) * g ν) ^ 2 ≤
      (168 * ε) ^ 2 * ((1 / jw F (ζ ν) ^ 3) * g ν) ^ 2 := by
    have h1 : (1 / jw F (ζ' ν) ^ 3 - 1 / jw F (ζ ν) ^ 3) ^ 2 ≤
        (168 * ε * (1 / jw F (ζ ν) ^ 3)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    calc ((1 / jw F (ζ' ν) ^ 3 - 1 / jw F (ζ ν) ^ 3) * g ν) ^ 2
        = (1 / jw F (ζ' ν) ^ 3 - 1 / jw F (ζ ν) ^ 3) ^ 2 * g ν ^ 2 := by ring
      _ ≤ (168 * ε * (1 / jw F (ζ ν) ^ 3)) ^ 2 * g ν ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by ring
  calc W ν * ((1 / jw F (ζ' ν) ^ 3 - 1 / jw F (ζ ν) ^ 3) * g ν) ^ 2
      ≤ W ν * ((168 * ε) ^ 2 * ((1 / jw F (ζ ν) ^ 3) * g ν) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (hW ν)
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.ScatBoxQuantChange3D
