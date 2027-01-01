/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchSheetProduct3D
public import MathlibExt.Analysis.Scattering.LaunchAxisCone3D
public import MathlibExt.Analysis.Scattering.LaunchWeightLip3D
public import MathlibExt.Analysis.Scattering.LaunchSmallFactors3D

/-!
# The sheet product on the near-axis cone (rung K2B-4c, step 3, item 5, region A)

On the near-axis cone the relative comparison of `LaunchSheetProduct3D` is not used
(`PAPER_AXIS_CONE.md` and its review): the launch slope `λ` is large for both launches, and each
six-factor product is bounded by itself.

* `abs_weightConj_le`: `|W′(κ, λ) e^{−F(λ s + κ s²)}| ≤ C_W e^{−(F/(2κ₁))(λ + κ s)²}` for
  `κ₀ ≤ κ ≤ κ₁`, with `C_W = 2Sχ₀² e^{FS²/(2κ₀)}/(2κ₀)` (the square completes because the
  weight is evaluated at `μ = λ`).
* `abs_div_cylS_le`: the tensor directions `u_i / s` (`i = 1, 2`) are at most `1`.
* `abs_sheet_le`: for a launch `u` with `s(u) > 0`, `1 ≤ m ≤ |λ(u)|`,
  `2|κ| s ≤ m`, `0 < ν ≤ |u₀|`, the product
  `D · s⁻² · W′e^{…} · T_i · T_j · Q` is at most
  `D₀ Q₀ C_W · 4 · (6/(c/2)³) / ν² · k!/((c/2) m²)^k`, `c = F/(8κ₁)`, for every `k`.

* `abs_bendForm_unit_le`: `|κ| ≤ K` on a launch off its axis.
* `cone_sheet_le`: `abs_sheet_le` for a launch `u` within `δ` of the frozen launch on the cone
  (`√(Δ₁² + Δ₂²) ≤ 2δ`, `24δ ≤ |Δ|`, `2Kδ ≤ 1`): `m = |Δ|/(8δ) ≥ 3`, `ν = 3|Δ|/8`, `κ₁ = K`.
* `cone_sheet_sub_le` (headline): the same for the frozen launch itself, so true minus frozen is at
  most twice the bound, with the last factor `k!/((c/2)m²)^k = k! (128 δ²/(c |Δ|²))^k`: any
  power of `δ/|Δ| = O(t|Δ|)` (box smallness), times `1/|Δ|²` from `s⁻²`.

* `prod_sheetFrozen`, `cone_sheet_box`: the headline at the box, for the joint launches
  `U = jUv (Z, Δ)`, `V = jVv (Z, Δ)` and the six factors of `LaunchSheetProduct3D`, under
  `LaunchPsiFacts` (which gives `‖U − V‖ ≤ δ`), with `|det| ≤ D₀` and the two bend floors as
  hypotheses.

Region A ends where `2Kδ ≤ 1` does, at `‖Δ‖ ≈ c₁ t^{−1/3}` (review R2). These bounds are pure
powers of `δ/|Δ|`; `LaunchConeGauss3D` restates them with a quarter Gaussian kept (review R1).

What this does NOT do: the derivative of the product on the cone; region (B)
(`LaunchFarBox3D`); the bend floor `κ₀ ≤ κ(U)` for the true launch and the density bound
`|det| ≤ D₀` stay hypotheses (the twin meets them at a launch phase with
`box_det_sub_le_sharp`).
-/

@[expose] public section

noncomputable section

open Real

open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeight launchMoment)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (kernelTensorVec)
open MathlibExt.Analysis.Scattering.LaunchWeightLip3D (abs_launchMoment_le)
open MathlibExt.Analysis.Scattering.LaunchSmallFactors3D (abs_kernelTensorVec_le)
open MathlibExt.Analysis.Scattering.LaunchWeightConj3D (sumExp sumExp_self_le)
open MathlibExt.Analysis.Scattering.LaunchAxisCone3D (pow_mul_gauss_le gauss_le_of_ge
  cone_true_lam_ge cone_frozen_v0_ge cone_frozen_lam_ge)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (frozenPsi boxMapA)
open MathlibExt.Analysis.Scattering.LaunchSheetProduct3D (sheetTrue sheetFrozen prod_sheetTrue)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jUv jVv)
open MathlibExt.Analysis.Scattering.LaunchPsiFacts3D (LaunchPsiFacts)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (frozen_cylS abs_bendForm_le
  abs_cylS_sub_le)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchConeSheet3D

/-- **The weight factor is a Gaussian in `λ + κ s`.** -/
theorem abs_weightConj_le {F S χ₀ κ κ₀ κ₁ : ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S) (hκ₀ : 0 < κ₀)
    (hκ : κ₀ ≤ κ) (hκ₁ : κ ≤ κ₁) {χ : ℝ → ℝ} (hχ : ∀ l ∈ Set.uIcc (-S) S, |χ l| ≤ χ₀)
    (l r : ℝ) :
    |ownBendWeight F S χ κ l * rexp (-F * (l * r + κ * (r * r)))| ≤
      2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀))) / (2 * κ₀) *
        rexp (-(F / (2 * κ₁) * (l + κ * r) ^ 2)) := by
  have hκp : 0 < κ := hκ₀.trans_le hκ
  have hM := abs_launchMoment_le hF hS hκ₀ hκ hχ
  have he : ownBendWeight F S χ κ l * rexp (-F * (l * r + κ * (r * r))) =
      launchMoment F S χ κ / (2 * κ) * rexp (sumExp F κ l l r) := by
    unfold ownBendWeight sumExp
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
  have hE : rexp (sumExp F κ l l r) ≤ rexp (-(F / (2 * κ₁) * (l + κ * r) ^ 2)) := by
    apply Real.exp_le_exp.2
    refine (sumExp_self_le hF hκp l r).trans ?_
    have : F / (2 * κ₁) ≤ F / (2 * κ) :=
      div_le_div_of_nonneg_left hF (by positivity) (by linarith)
    nlinarith [sq_nonneg (l + κ * r)]
  rw [he, abs_mul, abs_of_pos (exp_pos _), abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * κ)]
  have h1 : |launchMoment F S χ κ| / (2 * κ) ≤
      2 * S * (χ₀ ^ 2 * rexp (F * S ^ 2 / (2 * κ₀))) / (2 * κ₀) :=
    div_le_div₀ (by positivity) hM (by positivity) (by linarith)
  exact mul_le_mul h1 hE (exp_pos _).le (by positivity)

/-- The tensor directions `u_i / s(u)`, `i = 1, 2`, are at most `1`. -/
theorem abs_div_cylS_le (u : E3) {i : Fin 3} (hi : i = 1 ∨ i = 2) : |u i / cylS u| ≤ 1 := by
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (u 1 ^ 2 + u 2 ^ 2)) with h | h
  · unfold cylS; rw [← h, div_zero, abs_zero]; exact zero_le_one
  · unfold cylS
    rw [abs_div, abs_of_pos h, div_le_one h]
    rcases hi with rfl | rfl
    · exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (u 2)])
    · exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (u 1)])

/-- **Headline (region A): the sheet product is small on its own where the slope is large.** -/
theorem abs_sheet_le {F S χ₀ κ κ₀ κ₁ m ν D D₀ Q Q₀ : ℝ} (hF : 0 < F) (hS : 0 ≤ S)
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
      D₀ * Q₀ * CW * 4 * (6 / (c / 2) ^ 3) / ν ^ 2 * (k.factorial / (c / 2 * m ^ 2) ^ k) := by
  intro c CW
  set l := cylL u
  set r := cylS u
  have hκ₁p : 0 < κ₁ := by linarith
  have hc : 0 < c := by positivity
  have hlpos : 0 < |l| := by linarith
  -- 1/s = |λ|/|u₀|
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
  -- the Gaussian in λ + κ s is a Gaussian in λ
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
  -- tensors
  have hw1 : |u 1 / r| ≤ |l| := (abs_div_cylS_le u (Or.inl rfl)).trans (by linarith)
  have hw2 : |u 2 / r| ≤ |l| := (abs_div_cylS_le u (Or.inr rfl)).trans (by linarith)
  have hTi := abs_kernelTensorVec_le le_rfl hw1 hw2 i
  have hTj := abs_kernelTensorVec_le le_rfl hw1 hw2 j
  rw [sq_abs] at hTi hTj
  -- polynomial times Gaussian
  have hP : (l ^ 2) ^ 3 * rexp (-(c / 2 * l ^ 2)) ≤ 6 / (c / 2) ^ 3 := by
    have := pow_mul_gauss_le (half_pos hc) 3 l
    simpa [Nat.factorial] using this
  have hK : rexp (-(c / 2 * l ^ 2)) ≤ k.factorial / (c / 2 * m ^ 2) ^ k :=
    gauss_le_of_ge (half_pos hc) (by linarith) hl k
  have hsplit : rexp (-(c * l ^ 2)) =
      rexp (-(c / 2 * l ^ 2)) * rexp (-(c / 2 * l ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hD0 : 0 ≤ D₀ := (abs_nonneg _).trans hD
  have hQ0 : 0 ≤ Q₀ := (abs_nonneg _).trans hQ
  have hCW : 0 ≤ CW := by positivity
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
  calc _ ≤ D₀ * (l ^ 2 / ν ^ 2) * (CW * rexp (-(c * l ^ 2))) * (2 * l ^ 2) * (2 * l ^ 2) *
        Q₀ := by gcongr
    _ = D₀ * Q₀ * CW * 4 / ν ^ 2 * ((l ^ 2) ^ 3 * rexp (-(c / 2 * l ^ 2))) *
        rexp (-(c / 2 * l ^ 2)) := by rw [hsplit]; ring
    _ ≤ D₀ * Q₀ * CW * 4 / ν ^ 2 * (6 / (c / 2) ^ 3) * (k.factorial / (c / 2 * m ^ 2) ^ k) := by
        gcongr
    _ = _ := by ring

/-- On a launch off its axis the two tensor directions are a unit vector, so `|κ| ≤ K`. -/
theorem abs_bendForm_unit_le (a₁ a₂ b : ℝ) {u : E3} (hs : 0 < cylS u) :
    |bendForm a₁ a₂ b (u 1 / cylS u) (u 2 / cylS u)| ≤ |a₁| + 2 * |b| + |a₂| := by
  have h1 : (u 1 / cylS u) ^ 2 + (u 2 / cylS u) ^ 2 = 1 := by
    have h2 : cylS u ^ 2 = u 1 ^ 2 + u 2 ^ 2 := Real.sq_sqrt (by positivity)
    rw [div_pow, div_pow, ← add_div, ← h2, div_self (by positivity)]
  have := abs_bendForm_le a₁ a₂ b (u 1 / cylS u) (u 2 / cylS u)
  rwa [h1, mul_one] at this

/-- **One sheet on the near-axis cone, for a launch `u` near the frozen one.** With the cone
conditions of `LaunchAxisCone3D` (now `24δ ≤ |Δ|`, so that the slope floor `m = |Δ|/(8δ)` is at
least `3`), a bend floor `κ₀ ≤ κ(u)`, `|D| ≤ D₀` and `|Q| ≤ Q₀`, the six-factor product at `u` is
at most `D₀ Q₀ C_W · 4 · (6/(c/2)³) / (3|Δ|/8)² · k!/((c/2) m²)^k`, `c = F/(8K)`. -/
theorem cone_sheet_le (a₁ a₂ b : ℝ) {Δ u : E3} {δ F S χ₀ κ₀ D D₀ Q Q₀ : ℝ} (hF : 0 < F)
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
        (k.factorial / (c / 2 * m ^ 2) ^ k) := by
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
  -- `|u₀| ≥ 3|Δ|/8`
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
  exact abs_sheet_le hF hS hκ₀ hfl hκ1 hχ hs (by linarith) hlam hκs (by positivity) hν0 hD hQ
    i j k

/-- **Headline (region A, values): true minus frozen sheet on the near-axis cone.** The frozen
launch `v = frozenPsi(a₁, a₂, b) 0 Δ` is itself a launch within `δ` of `v` (and off its axis since
`Δ′ ≠ 0`), so `cone_sheet_le` bounds both products, and the difference is at most twice the
bound, for every `k`. The frozen density factor is `1` (`D₀ ≥ 1`). -/
theorem cone_sheet_sub_le (a₁ a₂ b : ℝ) {Δ u : E3} {δ F S χ₀ κ₀ D D₀ Q₁ Q₀ B₀ : ℝ}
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
        (k.factorial / (c / 2 * m ^ 2) ^ k)) := by
  intro v K κ P c CW m
  have hsv : 0 < cylS v := by simpa only [v, frozen_cylS] using hΔ
  have hδ0 : 0 ≤ δ := by linarith [hΔ.trans_le hr]
  have hvv : ‖v - v‖ ≤ δ := by simpa using hδ0
  have h1 := cone_sheet_le a₁ a₂ b hF hS hκ₀ hχ hr h24 hK hu hs hfl hD hQ₁ i j k
  have h2 := cone_sheet_le a₁ a₂ b (D := 1) hF hS hκ₀ hχ hr h24 hK hvv hsv hfl₀
    (by simpa using hD₀) hQ₀ i j k
  dsimp only at h1 h2
  calc |P D Q₁ u - P 1 Q₀ v| ≤ |P D Q₁ u| + |P 1 Q₀ v| := abs_sub _ _
    _ ≤ _ := by dsimp only [P, κ, c, CW, m, K]; linarith

/-- The product of the six frozen factors, written out. -/
theorem prod_sheetFrozen (ψ : E3 × E3 → E3) (c : E3) (a t F S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6)
    (Q : E3 × E3 → ℝ) (y : E3 × E3) :
    ∏ k, sheetFrozen ψ c a t F S χ i j Q k y =
      1 * ((cylS (jVv ψ c a t y))⁻¹ * (cylS (jVv ψ c a t y))⁻¹) *
      sheetFrozen ψ c a t F S χ i j Q 2 y *
      kernelTensorVec (cylL (jVv ψ c a t y)) (jVv ψ c a t y 1 / cylS (jVv ψ c a t y))
        (jVv ψ c a t y 2 / cylS (jVv ψ c a t y)) i *
      kernelTensorVec (cylL (jVv ψ c a t y)) (jVv ψ c a t y 1 / cylS (jVv ψ c a t y))
        (jVv ψ c a t y 2 / cylS (jVv ψ c a t y)) j * Q y := by
  rw [Fin.prod_univ_six]
  rfl

/-- **Region A at the box: one sheet, true minus frozen, on the near-axis cone.** At
`p = (Z, Δ)` with the launch phase's facts (`LaunchPsiFacts`, which give `‖U − V‖ ≤ δ` for the
joint launches `U = jUv p`, `V = jVv p = frozenPsi(own z) 0 Δ`), the cone conditions, the two
bend floors, `|det| ≤ D₀` (`D₀ ≥ 1`) and `|Q₁|, |Q₀| ≤ B₀`, the six-factor products differ by at
most twice the bound of `cone_sheet_le`, with `K` the own-bend size at `z = boxMapA a t c Z`. -/
theorem cone_sheet_box {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}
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
        (k.factorial / (c' / 2 * m ^ 2) ^ k)) := by
  intro K δ c' CW m
  rw [prod_sheetTrue, prod_sheetFrozen]
  have hh := cone_sheet_sub_le (ownA₁ a ψ (boxMapA a t c Z)) (ownA₂ a ψ (boxMapA a t c Z))
    (ownB a ψ (boxMapA a t c Z)) (u := jUv ψ c a t (Z, Δ))
    (D := |(boxJacMat ψ (boxMapA a t c Z) a t Δ).det|) hF hS hκ₀ hχ hΔ hr h24 hK
    h.box.hδ hs hfl hfl₀ (by rwa [abs_abs]) hD₀ hQ₁ hQ₀ i j k
  exact hh

end MathlibExt.Analysis.Scattering.LaunchConeSheet3D
