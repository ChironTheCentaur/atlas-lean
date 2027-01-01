/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchConeSheet3D

/-!
# Region A keeps a quarter Gaussian (rung K2B-4c, step 3, item 5, rulings R1 and R2)

Review of #1793 (addendum 2027-01-01 04:05Z), rulings R1 and R2.

**R1.** `LaunchConeSheet3D.abs_sheet_le` spends both Gaussian halves of the weight on powers of
`1/m`, so its bound is a pure power of `δ/|Δ|`; that cannot meet an envelope `w ~ e^{−2c|Δ|}`
of `ray_bounds_of_factor` on `log(1/t) ≲ |Δ| ≤ R_t`. Here the same products are bounded with one
QUARTER Gaussian kept:

* `abs_sheet_le_gauss`: as `abs_sheet_le`, with last factor
  `k!/((c/4) m²)^k · e^{−(c/4) m²}` (`c/2` pays the polynomial, `c/4` the powers, `c/4` is kept).
* `cone_sheet_le_gauss`, `cone_sheet_sub_le_gauss`, `cone_sheet_box_gauss`: the cone forms, same
  hypotheses as their `LaunchConeSheet3D` twins.
* `quarter_gauss_le_exp`: on region A (`0 < ‖Δ‖ ≤ R`) with `m = ‖Δ‖/(8δ)`,
  `δ = t(2M₂‖Δ‖² + M₃/(2a)‖Δ‖³)`, the kept quarter Gaussian is at most `e^{−2c₀‖Δ‖}` once
  `512 c₀ R t² (2M₂R + M₃/(2a) R²)² ≤ c`. With `R = c₁ t^{−1/3}` the left side is
  `O(c₀ c₁⁵ t^{1/3})` (`M₃ ≠ 0`) or `O(c₀ c₁³ t)` (`M₃ = 0`), so this holds for `t` small.
* `cone_sheet_box_exp`: the box headline with the envelope `e^{−2c₀‖Δ‖}` in place of the quarter
  Gaussian; `hsmall_of_Kmax` gives its condition from one uniform in the box (`0 < K ≤ K_max`).

**R2.** `hK` (`2Kδ ≤ 1`) caps region A at `‖Δ‖ ≲ (a/(K M₃ t))^{1/3}`, so region B starts at
`R_t = c₁ t^{−1/3}`, not `t^{−2/5}`.

* `hK_of_le`: `2Kδ(‖Δ‖) ≤ 1` on `‖Δ‖ ≤ R` from the one condition at `R`.
* `far_start_ok`: `far_sub_le`'s `1 ≤ x R⁵` at `x = t`, `R = c₁ t^{−1/3}` (written `t R³ = c₁³`),
  once `1 ≤ c₁³ R²`.

What this does NOT do: the derivative on the cone, the cutoff for `‖Δ‖ ≳ c/t` (fix (b)), and the
K5c glue for region B.
-/

@[expose] public section

noncomputable section

open Real

open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeight)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec)
open MathlibExt.Analysis.Scattering.LaunchSmallFactors3D (abs_kernelTensorVec_le)
open MathlibExt.Analysis.Scattering.LaunchAxisCone3D (pow_mul_gauss_le gauss_le_of_ge
  cone_true_lam_ge cone_frozen_v0_ge)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (frozenPsi boxMapA)
open MathlibExt.Analysis.Scattering.LaunchSheetProduct3D (sheetTrue sheetFrozen prod_sheetTrue)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jUv jVv)
open MathlibExt.Analysis.Scattering.LaunchPsiFacts3D (LaunchPsiFacts)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (frozen_cylS abs_cylS_sub_le)
open MathlibExt.Analysis.Scattering.LaunchConeSheet3D (abs_weightConj_le abs_div_cylS_le
  abs_bendForm_unit_le prod_sheetFrozen)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchConeGauss3D

/-- **R1: the sheet product with a quarter Gaussian kept.** Same hypotheses as
`LaunchConeSheet3D.abs_sheet_le`; the last factor is `k!/((c/4)m²)^k · e^{−(c/4)m²}`. -/
theorem abs_sheet_le_gauss {F S χ₀ κ κ₀ κ₁ m ν D D₀ Q Q₀ : ℝ} (hF : 0 < F) (hS : 0 ≤ S)
    (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hκ₁ : κ ≤ κ₁) {χ : ℝ → ℝ}
    (hχ : ∀ l ∈ Set.uIcc (-S) S, |χ l| ≤ χ₀) {u : E3} (hs : 0 < cylS u) (hm : 1 ≤ m)
    (hl : m ≤ |cylL u|) (hκs : 2 * |κ| * cylS u ≤ m) (hν : 0 < ν) (hν0 : ν ≤ |u 0|)
    (hD : |D| ≤ D₀) (hQ : |Q| ≤ Q₀) (i j : Fin 6) (k : ℕ) :
    let c := F / (8 * κ₁)
    let CW := 2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀))) / (2 * κ₀)
    |D * ((cylS u)⁻¹ * (cylS u)⁻¹) *
        (ownBendWeight F S χ κ (cylL u) *
          rexp (-F * (cylL u * cylS u + κ * (cylS u * cylS u)))) *
        kernelTensorVec (cylL u) (u 1 / cylS u) (u 2 / cylS u) i *
        kernelTensorVec (cylL u) (u 1 / cylS u) (u 2 / cylS u) j * Q| ≤
      D₀ * Q₀ * CW * 4 * (6 / (c / 2) ^ 3) / ν ^ 2 *
        (k.factorial / (c / 4 * m ^ 2) ^ k) * rexp (-(c / 4 * m ^ 2)) := by
  intro c CW
  set l := cylL u
  set r := cylS u
  have hκ₁p : 0 < κ₁ := by linarith
  have hc : 0 < c := by positivity
  have hu0 : 0 < |u 0| := hν.trans_le hν0
  have hr1 : |r⁻¹| ≤ |l| / ν := by
    have hlr : |l| = |u 0| / r := by
      simp only [l, r, cylL, abs_div, abs_of_pos hs]
    rw [abs_inv, abs_of_pos hs, hlr, le_div_iff₀ hν, inv_mul_eq_div, div_le_div_iff_of_pos_right hs]
    exact hν0
  have hr2 : |r⁻¹ * r⁻¹| ≤ l ^ 2 / ν ^ 2 := by
    rw [abs_mul, ← sq_abs l]
    calc |r⁻¹| * |r⁻¹| ≤ (|l| / ν) * (|l| / ν) :=
          mul_le_mul hr1 hr1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hW := abs_weightConj_le hF.le hS hκ₀ hκ hκ₁ hχ l r
  have hlk : |l| / 2 ≤ |l + κ * r| := by
    have h1 := abs_sub_abs_le_abs_sub l (-(κ * r))
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos hs] at h1
    linarith
  have hG : rexp (-(F / (2 * κ₁) * (l + κ * r) ^ 2)) ≤ rexp (-(c * l ^ 2)) := by
    apply Real.exp_le_exp.2
    have h2 : l ^ 2 / 4 ≤ (l + κ * r) ^ 2 := by
      rw [← sq_abs (l + κ * r), ← sq_abs l]
      nlinarith [abs_nonneg l]
    have : c * l ^ 2 = F / (2 * κ₁) * (l ^ 2 / 4) := by simp only [c]; field_simp; ring
    rw [this]
    have : 0 ≤ F / (2 * κ₁) := by positivity
    nlinarith
  have hW' : |ownBendWeight F S χ κ l * rexp (-F * (l * r + κ * (r * r)))| ≤
      CW * rexp (-(c * l ^ 2)) :=
    hW.trans (mul_le_mul_of_nonneg_left hG (by positivity))
  have hw1 : |u 1 / r| ≤ |l| := (abs_div_cylS_le u (Or.inl rfl)).trans (by linarith)
  have hw2 : |u 2 / r| ≤ |l| := (abs_div_cylS_le u (Or.inr rfl)).trans (by linarith)
  have hTi := abs_kernelTensorVec_le le_rfl hw1 hw2 i
  have hTj := abs_kernelTensorVec_le le_rfl hw1 hw2 j
  rw [sq_abs] at hTi hTj
  have hP : (l ^ 2) ^ 3 * rexp (-(c / 2 * l ^ 2)) ≤ 6 / (c / 2) ^ 3 := by
    have := pow_mul_gauss_le (half_pos hc) 3 l
    simpa [Nat.factorial] using this
  have hc4 : 0 < c / 4 := by positivity
  have hK : rexp (-(c / 4 * l ^ 2)) ≤ k.factorial / (c / 4 * m ^ 2) ^ k :=
    gauss_le_of_ge hc4 (by linarith) hl k
  have hKeep : rexp (-(c / 4 * l ^ 2)) ≤ rexp (-(c / 4 * m ^ 2)) := by
    apply Real.exp_le_exp.2
    have hml : m ^ 2 ≤ l ^ 2 := by
      rw [← sq_abs l]; exact pow_le_pow_left₀ (by linarith) hl 2
    nlinarith
  have hsplit : rexp (-(c * l ^ 2)) =
      rexp (-(c / 2 * l ^ 2)) * (rexp (-(c / 4 * l ^ 2)) * rexp (-(c / 4 * l ^ 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hD0 : 0 ≤ D₀ := (abs_nonneg _).trans hD
  have hQ0 : 0 ≤ Q₀ := (abs_nonneg _).trans hQ
  have hCW : 0 ≤ CW := by positivity
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
  calc _ ≤ D₀ * (l ^ 2 / ν ^ 2) * (CW * rexp (-(c * l ^ 2))) * (2 * l ^ 2) * (2 * l ^ 2) *
        Q₀ := by gcongr
    _ = D₀ * Q₀ * CW * 4 / ν ^ 2 * ((l ^ 2) ^ 3 * rexp (-(c / 2 * l ^ 2))) *
        rexp (-(c / 4 * l ^ 2)) * rexp (-(c / 4 * l ^ 2)) := by rw [hsplit]; ring
    _ ≤ D₀ * Q₀ * CW * 4 / ν ^ 2 * (6 / (c / 2) ^ 3) * (k.factorial / (c / 4 * m ^ 2) ^ k) *
        rexp (-(c / 4 * m ^ 2)) := by gcongr
    _ = _ := by ring

/-- **R1 on the cone, one launch.** `LaunchConeSheet3D.cone_sheet_le` with the quarter Gaussian
kept: same hypotheses, last factor `k!/((c/4)m²)^k · e^{−(c/4)m²}`, `m = |Δ|/(8δ)`. -/
theorem cone_sheet_le_gauss (a₁ a₂ b : ℝ) {Δ u : E3} {δ F S χ₀ κ₀ D D₀ Q Q₀ : ℝ} (hF : 0 < F)
    (hS : 0 ≤ S) (hκ₀ : 0 < κ₀) {χ : ℝ → ℝ} (hχ : ∀ l ∈ Set.uIcc (-S) S, |χ l| ≤ χ₀)
    (hr : √(Δ 1 ^ 2 + Δ 2 ^ 2) ≤ 2 * δ) (h24 : 24 * δ ≤ ‖Δ‖)
    (hK : 2 * (|a₁| + 2 * |b| + |a₂|) * δ ≤ 1)
    (hu : ‖u - frozenPsi a₁ a₂ b 0 Δ‖ ≤ δ) (hs : 0 < cylS u)
    (hfl : κ₀ ≤ bendForm a₁ a₂ b (u 1 / cylS u) (u 2 / cylS u))
    (hD : |D| ≤ D₀) (hQ : |Q| ≤ Q₀) (i j : Fin 6) (k : ℕ) :
    let K := |a₁| + 2 * |b| + |a₂|
    let κ := bendForm a₁ a₂ b (u 1 / cylS u) (u 2 / cylS u)
    let c := F / (8 * K)
    let CW := 2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀))) / (2 * κ₀)
    let m := ‖Δ‖ / (8 * δ)
    |D * ((cylS u)⁻¹ * (cylS u)⁻¹) *
        (ownBendWeight F S χ κ (cylL u) *
          rexp (-F * (cylL u * cylS u + κ * (cylS u * cylS u)))) *
        kernelTensorVec (cylL u) (u 1 / cylS u) (u 2 / cylS u) i *
        kernelTensorVec (cylL u) (u 1 / cylS u) (u 2 / cylS u) j * Q| ≤
      D₀ * Q₀ * CW * 4 * (6 / (c / 2) ^ 3) / (3 * ‖Δ‖ / 8) ^ 2 *
        (k.factorial / (c / 4 * m ^ 2) ^ k) * rexp (-(c / 4 * m ^ 2)) := by
  intro K κ c CW m
  set v := frozenPsi a₁ a₂ b 0 Δ
  have hsu : cylS u ≤ 3 * δ := by
    have h1 := abs_cylS_sub_le u v
    have h2 : cylS v = √(Δ 1 ^ 2 + Δ 2 ^ 2) := frozen_cylS a₁ a₂ b Δ
    linarith [(abs_le.1 h1).2]
  have hδ : 0 < δ := by linarith
  have h8 : 8 * δ ≤ ‖Δ‖ := by linarith
  have hlam := cone_true_lam_ge a₁ a₂ b hr h8 hK hu hs
  have hm3 : 3 ≤ m := by
    simp only [m]
    rw [le_div_iff₀ (by positivity)]; linarith
  have hv0 := cone_frozen_v0_ge a₁ a₂ b hr h8 hK
  have hu0 : |u 0 - v 0| ≤ δ := by
    have : |(u - v) 0| ≤ ‖u - v‖ := by simpa using PiLp.norm_apply_le (u - v) 0
    simp only [PiLp.sub_apply] at this
    linarith
  have hν0 : 3 * ‖Δ‖ / 8 ≤ |u 0| := by
    have := abs_sub_abs_le_abs_sub (v 0) (u 0)
    rw [abs_sub_comm (v 0)] at this
    linarith
  have hκK : |κ| ≤ K := abs_bendForm_unit_le a₁ a₂ b hs
  have hκ1 : κ ≤ K := (le_abs_self _).trans hκK
  have hκs : 2 * |κ| * cylS u ≤ m := by
    have : 2 * |κ| * cylS u ≤ 2 * K * (3 * δ) :=
      mul_le_mul (by linarith) hsu hs.le (by positivity)
    linarith
  have hn : 0 < ‖Δ‖ := by linarith
  exact abs_sheet_le_gauss hF hS hκ₀ hfl hκ1 hχ hs (by linarith) hlam hκs (by positivity) hν0
    hD hQ i j k

/-- **R1, true minus frozen on the cone.** `LaunchConeSheet3D.cone_sheet_sub_le` with the quarter
Gaussian kept. -/
theorem cone_sheet_sub_le_gauss (a₁ a₂ b : ℝ) {Δ u : E3} {δ F S χ₀ κ₀ D D₀ Q₁ Q₀ B₀ : ℝ}
    (hF : 0 < F) (hS : 0 ≤ S) (hκ₀ : 0 < κ₀) {χ : ℝ → ℝ}
    (hχ : ∀ l ∈ Set.uIcc (-S) S, |χ l| ≤ χ₀) (hΔ : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2))
    (hr : √(Δ 1 ^ 2 + Δ 2 ^ 2) ≤ 2 * δ) (h24 : 24 * δ ≤ ‖Δ‖)
    (hK : 2 * (|a₁| + 2 * |b| + |a₂|) * δ ≤ 1)
    (hu : ‖u - frozenPsi a₁ a₂ b 0 Δ‖ ≤ δ) (hs : 0 < cylS u)
    (hfl : κ₀ ≤ bendForm a₁ a₂ b (u 1 / cylS u) (u 2 / cylS u))
    (hfl₀ : κ₀ ≤ bendForm a₁ a₂ b (frozenPsi a₁ a₂ b 0 Δ 1 / cylS (frozenPsi a₁ a₂ b 0 Δ))
      (frozenPsi a₁ a₂ b 0 Δ 2 / cylS (frozenPsi a₁ a₂ b 0 Δ)))
    (hD : |D| ≤ D₀) (hD₀ : 1 ≤ D₀) (hQ₁ : |Q₁| ≤ B₀) (hQ₀ : |Q₀| ≤ B₀) (i j : Fin 6) (k : ℕ) :
    let v := frozenPsi a₁ a₂ b 0 Δ
    let K := |a₁| + 2 * |b| + |a₂|
    let κ := fun w : E3 => bendForm a₁ a₂ b (w 1 / cylS w) (w 2 / cylS w)
    let P := fun (D Q : ℝ) (w : E3) => D * ((cylS w)⁻¹ * (cylS w)⁻¹) *
        (ownBendWeight F S χ (κ w) (cylL w) *
          rexp (-F * (cylL w * cylS w + κ w * (cylS w * cylS w)))) *
        kernelTensorVec (cylL w) (w 1 / cylS w) (w 2 / cylS w) i *
        kernelTensorVec (cylL w) (w 1 / cylS w) (w 2 / cylS w) j * Q
    let c := F / (8 * K)
    let CW := 2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀))) / (2 * κ₀)
    let m := ‖Δ‖ / (8 * δ)
    |P D Q₁ u - P 1 Q₀ v| ≤
      2 * (D₀ * B₀ * CW * 4 * (6 / (c / 2) ^ 3) / (3 * ‖Δ‖ / 8) ^ 2 *
        (k.factorial / (c / 4 * m ^ 2) ^ k) * rexp (-(c / 4 * m ^ 2))) := by
  intro v K κ P c CW m
  have hsv : 0 < cylS v := by simpa only [v, frozen_cylS] using hΔ
  have hδ0 : 0 ≤ δ := by linarith [hΔ.trans_le hr]
  have hvv : ‖v - v‖ ≤ δ := by simpa using hδ0
  have h1 := cone_sheet_le_gauss a₁ a₂ b hF hS hκ₀ hχ hr h24 hK hu hs hfl hD hQ₁ i j k
  have h2 := cone_sheet_le_gauss a₁ a₂ b (D := 1) hF hS hκ₀ hχ hr h24 hK hvv hsv hfl₀
    (by simpa using hD₀) hQ₀ i j k
  dsimp only at h1 h2
  calc |P D Q₁ u - P 1 Q₀ v| ≤ |P D Q₁ u| + |P 1 Q₀ v| := abs_sub _ _
    _ ≤ _ := by dsimp only [P, κ, c, CW, m, K]; linarith

/-- **R1 at the box.** `LaunchConeSheet3D.cone_sheet_box` with the quarter Gaussian kept: same
hypotheses, last factor `k!/((c′/4)m²)^k · e^{−(c′/4)m²}`. -/
theorem cone_sheet_box_gauss {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}
    (h : LaunchPsiFacts ψ c Z Δ a t M₂ M₃) {F S χ₀ κ₀ D₀ B₀ : ℝ} {χ : ℝ → ℝ}
    {Q₁ Q₀ : E3 × E3 → ℝ} (hF : 0 < F) (hS : 0 ≤ S) (hκ₀ : 0 < κ₀)
    (hχ : ∀ l ∈ Set.uIcc (-S) S, |χ l| ≤ χ₀) (hΔ : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2))
    (hr : √(Δ 1 ^ 2 + Δ 2 ^ 2) ≤ 2 * (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)))
    (h24 : 24 * (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)) ≤ ‖Δ‖)
    (hK : 2 * (|ownA₁ a ψ (boxMapA a t c Z)| + 2 * |ownB a ψ (boxMapA a t c Z)| +
      |ownA₂ a ψ (boxMapA a t c Z)|) * (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)) ≤ 1)
    (hs : 0 < cylS (jUv ψ c a t (Z, Δ)))
    (hfl : κ₀ ≤ bendForm (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
      (ownB a ψ (boxMapA a t c Z)) (jUv ψ c a t (Z, Δ) 1 / cylS (jUv ψ c a t (Z, Δ)))
      (jUv ψ c a t (Z, Δ) 2 / cylS (jUv ψ c a t (Z, Δ))))
    (hfl₀ : κ₀ ≤ bendForm (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
      (ownB a ψ (boxMapA a t c Z)) (jVv ψ c a t (Z, Δ) 1 / cylS (jVv ψ c a t (Z, Δ)))
      (jVv ψ c a t (Z, Δ) 2 / cylS (jVv ψ c a t (Z, Δ))))
    (hD : |(boxJacMat ψ (boxMapA a t c Z) a t Δ).det| ≤ D₀) (hD₀ : 1 ≤ D₀)
    (hQ₁ : |Q₁ (Z, Δ)| ≤ B₀) (hQ₀ : |Q₀ (Z, Δ)| ≤ B₀) (i j : Fin 6) (k : ℕ) :
    let K := |ownA₁ a ψ (boxMapA a t c Z)| + 2 * |ownB a ψ (boxMapA a t c Z)| +
      |ownA₂ a ψ (boxMapA a t c Z)|
    let δ := t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)
    let c' := F / (8 * K)
    let CW := 2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀))) / (2 * κ₀)
    let m := ‖Δ‖ / (8 * δ)
    |∏ k, sheetTrue ψ c a t F S χ i j Q₁ k (Z, Δ) -
        ∏ k, sheetFrozen ψ c a t F S χ i j Q₀ k (Z, Δ)| ≤
      2 * (D₀ * B₀ * CW * 4 * (6 / (c' / 2) ^ 3) / (3 * ‖Δ‖ / 8) ^ 2 *
        (k.factorial / (c' / 4 * m ^ 2) ^ k) * rexp (-(c' / 4 * m ^ 2))) := by
  intro K δ c' CW m
  rw [prod_sheetTrue, prod_sheetFrozen]
  exact cone_sheet_sub_le_gauss (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
    (ownB a ψ (boxMapA a t c Z)) (u := jUv ψ c a t (Z, Δ))
    (D := |(boxJacMat ψ (boxMapA a t c Z) a t Δ).det|) hF hS hκ₀ hχ hΔ hr h24 hK
    h.box.hδ hs hfl hfl₀ (by rwa [abs_abs]) hD₀ hQ₁ hQ₀ i j k

/-- **R1: the kept quarter Gaussian is an exponential envelope on region A.** With
`δ = t(2M₂d² + M₃/(2a)d³)`, `m = d/(8δ)`, `0 < d ≤ R`, and the one condition
`512 c₀ R t² (2M₂R + M₃/(2a)R²)² ≤ c` at the outer radius `R`: `e^{−(c/4)m²} ≤ e^{−2c₀ d}`. -/
theorem quarter_gauss_le_exp {c c₀ t M₂ M₃ a R d : ℝ} (hc₀ : 0 ≤ c₀) (ht : 0 < t)
    (hM₂ : 0 < M₂) (hM₃ : 0 ≤ M₃) (ha : 0 < a) (hd : 0 < d) (hdR : d ≤ R)
    (hsmall : 512 * c₀ * R * t ^ 2 * (2 * M₂ * R + M₃ / (2 * a) * R ^ 2) ^ 2 ≤ c) :
    let δ := t * (2 * M₂ * d ^ 2 + M₃ / (2 * a) * d ^ 3)
    let m := d / (8 * δ)
    rexp (-(c / 4 * m ^ 2)) ≤ rexp (-(2 * c₀ * d)) := by
  intro δ m
  set q := 2 * M₂ * d + M₃ / (2 * a) * d ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hm : m = 1 / (8 * t * q) := by
    simp only [m, δ, hq]; field_simp
  have hqR : q ≤ 2 * M₂ * R + M₃ / (2 * a) * R ^ 2 := by
    simp only [hq]; gcongr
  have hR0 : 0 ≤ R := hd.le.trans hdR
  have key : 512 * c₀ * d * t ^ 2 * q ^ 2 ≤ c := by
    refine le_trans ?_ hsmall
    have h1 : 0 ≤ 512 * c₀ * R * t ^ 2 := by positivity
    calc 512 * c₀ * d * t ^ 2 * q ^ 2 ≤ 512 * c₀ * R * t ^ 2 * q ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  apply Real.exp_le_exp.2
  rw [neg_le_neg_iff, hm]
  have htq : 0 < 8 * t * q := by positivity
  rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith [key]

/-- **Region A at the box with an exponential envelope.** `cone_sheet_box_gauss` followed by
`quarter_gauss_le_exp` with `c = c′ = F/(8K)`: on `0 < ‖Δ‖ ≤ R` under the one condition at `R`,
the envelope is `e^{−2c₀‖Δ‖}` (the `w` shape of `ray_bounds_of_factor`). -/
theorem cone_sheet_box_exp {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}
    (h : LaunchPsiFacts ψ c Z Δ a t M₂ M₃) {F S χ₀ κ₀ D₀ B₀ c₀ R : ℝ} {χ : ℝ → ℝ}
    {Q₁ Q₀ : E3 × E3 → ℝ} (hF : 0 < F) (hS : 0 ≤ S) (hκ₀ : 0 < κ₀)
    (hχ : ∀ l ∈ Set.uIcc (-S) S, |χ l| ≤ χ₀) (hΔ : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2))
    (hr : √(Δ 1 ^ 2 + Δ 2 ^ 2) ≤ 2 * (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)))
    (h24 : 24 * (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)) ≤ ‖Δ‖)
    (hK : 2 * (|ownA₁ a ψ (boxMapA a t c Z)| + 2 * |ownB a ψ (boxMapA a t c Z)| +
      |ownA₂ a ψ (boxMapA a t c Z)|) * (t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)) ≤ 1)
    (hs : 0 < cylS (jUv ψ c a t (Z, Δ)))
    (hfl : κ₀ ≤ bendForm (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
      (ownB a ψ (boxMapA a t c Z)) (jUv ψ c a t (Z, Δ) 1 / cylS (jUv ψ c a t (Z, Δ)))
      (jUv ψ c a t (Z, Δ) 2 / cylS (jUv ψ c a t (Z, Δ))))
    (hfl₀ : κ₀ ≤ bendForm (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
      (ownB a ψ (boxMapA a t c Z)) (jVv ψ c a t (Z, Δ) 1 / cylS (jVv ψ c a t (Z, Δ)))
      (jVv ψ c a t (Z, Δ) 2 / cylS (jVv ψ c a t (Z, Δ))))
    (hD : |(boxJacMat ψ (boxMapA a t c Z) a t Δ).det| ≤ D₀) (hD₀ : 1 ≤ D₀)
    (hQ₁ : |Q₁ (Z, Δ)| ≤ B₀) (hQ₀ : |Q₀ (Z, Δ)| ≤ B₀)
    (hc₀ : 0 ≤ c₀) (ht : 0 < t) (hM₂ : 0 < M₂) (hM₃ : 0 ≤ M₃) (ha : 0 < a) (hdR : ‖Δ‖ ≤ R)
    (hsmall : 512 * c₀ * R * t ^ 2 * (2 * M₂ * R + M₃ / (2 * a) * R ^ 2) ^ 2 ≤
      F / (8 * (|ownA₁ a ψ (boxMapA a t c Z)| + 2 * |ownB a ψ (boxMapA a t c Z)| +
        |ownA₂ a ψ (boxMapA a t c Z)|)))
    (i j : Fin 6) (k : ℕ) :
    let K := |ownA₁ a ψ (boxMapA a t c Z)| + 2 * |ownB a ψ (boxMapA a t c Z)| +
      |ownA₂ a ψ (boxMapA a t c Z)|
    let δ := t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)
    let c' := F / (8 * K)
    let CW := 2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀))) / (2 * κ₀)
    let m := ‖Δ‖ / (8 * δ)
    |∏ k, sheetTrue ψ c a t F S χ i j Q₁ k (Z, Δ) -
        ∏ k, sheetFrozen ψ c a t F S χ i j Q₀ k (Z, Δ)| ≤
      2 * (D₀ * B₀ * CW * 4 * (6 / (c' / 2) ^ 3) / (3 * ‖Δ‖ / 8) ^ 2 *
        (k.factorial / (c' / 4 * m ^ 2) ^ k) * rexp (-(2 * c₀ * ‖Δ‖))) := by
  intro K δ c' CW m
  have h1 := cone_sheet_box_gauss h hF hS hκ₀ hχ hΔ hr h24 hK hs hfl hfl₀ hD hD₀ hQ₁ hQ₀ i j k
  have hd : 0 < ‖Δ‖ := by
    have : (0 : ℝ) < √(Δ 1 ^ 2 + Δ 2 ^ 2) := hΔ
    have hδ : 0 < t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) := by linarith
    linarith
  have h2 := quarter_gauss_le_exp (c := c') hc₀ ht hM₂ hM₃ ha hd hdR hsmall
  dsimp only at h1 h2
  refine h1.trans ?_
  have hK0 : 0 ≤ K := by positivity
  have hD0 : 0 ≤ D₀ := by linarith
  have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans hQ₀
  have hCW : 0 ≤ CW := by positivity
  have hc'0 : 0 ≤ c' := by positivity
  have hm0 : 0 ≤ m := by positivity
  gcongr

/-- **The region-A condition, uniform over boxes** (review note 04:25Z): with a class bound
`0 < K(Z) ≤ K_max`, `512 c₀ R t² (…)² ≤ F/(8K_max)` implies the per-box `hsmall` of
`cone_sheet_box_exp`, since `F/(8K_max) ≤ F/(8K(Z))`. -/
theorem hsmall_of_Kmax {F K Kmax X : ℝ} (hF : 0 ≤ F) (hK : 0 < K) (hKm : K ≤ Kmax)
    (hX : X ≤ F / (8 * Kmax)) : X ≤ F / (8 * K) :=
  hX.trans (div_le_div_of_nonneg_left hF (by positivity) (by linarith))

/-- **R2: `hK` on all of region A from the one condition at its outer radius.** -/
theorem hK_of_le {K t M₂ M₃ a d R : ℝ} (hK0 : 0 ≤ K) (ht : 0 ≤ t) (hM₂ : 0 ≤ M₂)
    (hM₃ : 0 ≤ M₃) (ha : 0 < a) (hd : 0 ≤ d) (hdR : d ≤ R)
    (hR : 2 * K * (t * (2 * M₂ * R ^ 2 + M₃ / (2 * a) * R ^ 3)) ≤ 1) :
    2 * K * (t * (2 * M₂ * d ^ 2 + M₃ / (2 * a) * d ^ 3)) ≤ 1 :=
  le_trans (by gcongr) hR

/-- **R2: region B from `R_t = c₁ t^{−1/3}` meets `far_sub_le`'s `1 ≤ x R⁵`** at `x = t`,
with `R_t` given by `t R³ = c₁³`, once `1 ≤ c₁³ R²` (true for `t` small, `R → ∞`). -/
theorem far_start_ok {t R c₁ : ℝ} (hR3 : t * R ^ 3 = c₁ ^ 3) (h1 : 1 ≤ c₁ ^ 3 * R ^ 2) :
    1 ≤ t * R ^ 5 := by
  have : t * R ^ 5 = (t * R ^ 3) * R ^ 2 := by ring
  rw [this, hR3]; exact h1

end MathlibExt.Analysis.Scattering.LaunchConeGauss3D
