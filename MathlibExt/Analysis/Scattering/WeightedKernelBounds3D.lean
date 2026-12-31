/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D
public import MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D
public import MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D

/-!
# Weighted kernel bounds (nonlinear rigidity, W3)

The weighted normal operator splits as `N_{J,F} = c · N_F ⊗ I + R_w`, where `R_w` is the launch
operator with amplitude `(w - c) · A` (`WeightedLaunchKernel3D.launchKernel_weight_split`, planner
RULING 17). This file carries the size bounds of the unweighted near kernel (K2B-5,
`NormalKernelFarDecay3D`) over to `R_w`, with the factor `ε ≥ sup |w - c|` (W3a).

## Main results

* `sheetConst_mul`: `sheetConst` is linear in the amplitude bound `M`.
* `weighted_sheet_le`: one sheet of the weighted amplitude, with `|w| ≤ ε`, is at most
  `ε · sheetConst · e^{-(F/(5(1+ε₁))) dsc}`.
* `weighted_launchKernel_abs_le`: if both sheets of `|A|` are bounded by `B`, the kernel of `w · A`
  is at most `2 ε B` when `|w| ≤ ε` wherever `A ≠ 0` (support form, review R1 of #1747).
* `remainder_launchKernel_abs_le`: the same for the remainder multiplier `phaseWeight a Zc z - c`
  of a phase-space weight with `|a - c| ≤ ε` at the curve data of launches in the support of `A`,
  which is the form W5 consumes.

Not here (W3b, W3c, the edge-to-box bridge): the true-minus-frozen rate part, the s-Taylor split
and the derivative bounds. Credit: Stefanov–Uhlmann–Vasy, Ann. of Math. 194 (2021),
`thm:X-ray-weights`. No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.WeightedKernelBounds3D

open Real

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin ownBendWeightCut)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D
open MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D (sheetConst sheet_le launchKernel_abs_le)
open MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D (abs_launchKernel_mul_le
  abs_launchKernel_mul_le_supp phaseWeight abs_phaseWeight_sub_le)

theorem sheetConst_mul (F S : ℝ) (χ : ℝ → ℝ) (κ c M J₀ ε₁ Cl : ℝ) :
    sheetConst F S χ κ (c * M) J₀ ε₁ Cl = c * sheetConst F S χ κ M J₀ ε₁ Cl := by
  unfold sheetConst; ring

/-- **W3a, one sheet.** A multiplier `|w| ≤ ε` scales K2B-5's sheet bound by `ε`. -/
theorem weighted_sheet_le {F S x κ μ s ε' Δ M J₀ J ε₁ Cl dsc a w ε : ℝ} {χ ζ : ℝ → ℝ}
    (hF : 0 < F) (hS : 0 ≤ S) (hκ : 0 < κ) (hζ1 : ∀ t, ζ t ≤ 1) (hε' : ε' ≤ 1 / 20)
    (hΔ : μ * s + (1 - ε') * κ * s ^ 2 ≤ Δ) (hs : s ≠ 0) (hε₁ : 0 ≤ ε₁) (hCl : 0 ≤ Cl)
    (hdsc : dsc ≤ (1 + ε₁) * (|μ * s| + κ * s ^ 2) + Cl * |s|) (h1 : 1 ≤ dsc) (hM : 0 ≤ M)
    (hJ₀ : 0 < J₀) (hJ : J₀ ≤ J) (ha : |a| ≤ M * (ownBendWeightCut F S χ ζ x κ μ * exp (-F * Δ)))
    (hε : 0 ≤ ε) (hw : |w| ≤ ε) :
    |w * a| / (s ^ 2 * J) ≤
      ε * sheetConst F S χ κ M J₀ ε₁ Cl * exp (-(F / (5 * (1 + ε₁))) * dsc) := by
  have hwa : |w * a| ≤ (ε * M) * (ownBendWeightCut F S χ ζ x κ μ * exp (-F * Δ)) := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hw ha (abs_nonneg _) hε
  have := sheet_le hF hS hκ hζ1 hε' hΔ hs hε₁ hCl hdsc h1 (mul_nonneg hε hM) hJ₀ hJ hwa
  rwa [sheetConst_mul] at this

/-- **W3a, both sheets.** If both sheets of `|A|` are bounded by `B` (as `launchKernel_abs_le`
takes them, e.g. from `sheet_le`), the kernel of `w · A` is at most `2 ε B` when `|w| ≤ ε`
wherever `A ≠ 0` (support form, review R1 of #1747). -/
theorem weighted_launchKernel_abs_le {d : Fin 3 → ℝ} {e ψz : E3 → E3} {A w : ℝ × ℝ × ℝ → ℝ}
    {y : E3} {B ε : ℝ} (hε : ∀ q, A q ≠ 0 → |w q| ≤ ε)
    (h₁ : |A (launchCoord d ψz y)| / (cylS (diagLin (dinv d) (ψz y)) ^ 2 *
      (|d 0 * d 1 * d 2| * |(fderiv ℝ e (ψz y)).det|)) ≤ B)
    (h₂ : |A (flipS (launchCoord d (fun y => -ψz y) y))| /
      (cylS (diagLin (dinv d) (ψz y)) ^ 2 * (|d 0 * d 1 * d 2| * |(fderiv ℝ e (ψz y)).det|)) ≤ B)
    (hε0 : 0 ≤ ε) :
    |launchKernel d e ψz (fun q => w q * A q) y| ≤ ε * (2 * B) := by
  have hK : launchKernel d e ψz (fun q => |A q|) y ≤ 2 * B := by
    refine (le_abs_self _).trans (launchKernel_abs_le (A := fun q => |A q|) ?_ ?_)
    · simpa only [abs_abs] using h₁
    · simpa only [abs_abs] using h₂
  exact (abs_launchKernel_mul_le_supp d e ψz A hε y).trans (mul_le_mul_of_nonneg_left hK hε0)

/-- **W3a for `R_w`.** For a phase-space weight with `|a - c| ≤ ε`, the remainder kernel
`K_{(w - c) A}` (`w = phaseWeight a Zc z`) is at most `2 ε B` under the sheet bounds of `|A|`. -/
theorem remainder_launchKernel_abs_le {P : Type*} {d : Fin 3 → ℝ} {e ψz : E3 → E3}
    {A : ℝ × ℝ × ℝ → ℝ} {y : E3} {B ε c : ℝ} {a : P → ℝ}
    (Zc : E3 → ℝ × ℝ × ℝ → P) (z : E3) (ha : ∀ q, A q ≠ 0 → |a (Zc z q) - c| ≤ ε)
    (h₁ : |A (launchCoord d ψz y)| / (cylS (diagLin (dinv d) (ψz y)) ^ 2 *
      (|d 0 * d 1 * d 2| * |(fderiv ℝ e (ψz y)).det|)) ≤ B)
    (h₂ : |A (flipS (launchCoord d (fun y => -ψz y) y))| /
      (cylS (diagLin (dinv d) (ψz y)) ^ 2 * (|d 0 * d 1 * d 2| * |(fderiv ℝ e (ψz y)).det|)) ≤ B)
    (hε0 : 0 ≤ ε) :
    |launchKernel d e ψz (fun q => (phaseWeight a Zc z q - c) * A q) y| ≤ ε * (2 * B) :=
  weighted_launchKernel_abs_le (w := fun q => phaseWeight a Zc z q - c) ha h₁ h₂ hε0

/-! ## W3c-1: a multiplier vanishing to first order on the diagonal is a Schur term

The `s · m₁` term of the s-Taylor split (`br-nl/w3/STATEMENT_W3C.md` §2) multiplies a frozen kernel
(`|K| ≲ e^{-c‖Δ‖}/‖Δ‖²`, `‖DK‖ ≲ e^{-c‖Δ‖}/‖Δ‖³`) by a factor `g` with `|g| ≤ ε ‖x - y‖` and
`‖D_x g‖ ≤ ε G`. The product loses one order of singularity and so lies in rung 4c's class
`CExpKernel` (`|·| ≲ e^{-c‖Δ‖}/‖Δ‖`, `‖D·‖ ≲ e^{-c‖Δ‖}/‖Δ‖²`) with constant `ε A (1 + G)`: by
`KernelL2ToH1Schur3D` it maps `L²` to `H¹` with norm `O(ε)`. The hypotheses on `g` are in box units
(`x - y`); W5b-3 delivers them for the launch multiplier (planner RULING 21). -/

open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D (CExpKernel decayProf decayProf_nonneg
  decayProf_one_eq)

theorem decayProf_two_eq_mul {c : ℝ} {z : E3} (hz : z ≠ 0) :
    decayProf c 2 z = ‖z‖ * decayProf c 3 z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  unfold decayProf
  rw [show (-2 : ℝ) = 1 + (-3) by norm_num, Real.rpow_add hn, Real.rpow_one]
  ring

/-- `‖a • f‖ ≤ ‖a‖ ‖f‖` for a complex scalar on a real-linear map into `ℂ`. -/
theorem norm_csmul_clm_le (a : ℂ) (f : E3 →L[ℝ] ℂ) : ‖a • f‖ ≤ ‖a‖ * ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    rw [smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (f.le_opNorm v) (norm_nonneg _)

open scoped Classical in
/-- `‖a‖ ‖b‖ ≤ B` from a bound on `‖a‖` needed only where `b ≠ 0`. -/
theorem norm_mul_le_of_ne {α β : Type*} [Norm α] [NormedAddCommGroup β] {a : α} {b : β}
    {P Q : ℝ} (ha : b ≠ 0 → ‖a‖ ≤ P) (hb : ‖b‖ ≤ Q) (hP : b ≠ 0 → 0 ≤ P) :
    ‖a‖ * ‖b‖ ≤ (if b = 0 then 0 else P * Q) := by
  split_ifs with h
  · simp [h]
  · exact mul_le_mul (ha h) hb (norm_nonneg _) (hP h)

open scoped Classical in
/-- **W3c-1, support form** (review N1 of `REVIEW_W3C1.md`). A kernel with the frozen-kernel
bounds (`|K| ≤ A e^{-c‖Δ‖}/‖Δ‖²`, `‖K'‖ ≤ A e^{-c‖Δ‖}/‖Δ‖³`, `K'` the `x`-derivative), times a
factor `g` with `|g| ≤ ε ‖x - y‖` wherever `K ≠ 0` or `K' ≠ 0`, and `‖g'‖ ≤ ε G` wherever
`K ≠ 0`, is a `CExpKernel` with constant `ε A (1 + G)` and the same rate `c`. The factor need
not be bounded off the support of the kernel (for `g = s · m₁`: only on the curve region). `g`
vanishes on the diagonal where the kernel lives, so the `m₁` fed in must be the own-point
frozen difference (review N2). -/
theorem multiplier_cexpKernel_supp {K g : E3 → E3 → ℂ} {K' g' : E3 → E3 → (E3 →L[ℝ] ℂ)}
    {A c ε G : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hKm : Measurable fun p : E3 × E3 => K p.1 p.2)
    (hKm' : ∀ v, Measurable fun p : E3 × E3 => K' p.1 p.2 v)
    (hKd : ∀ x y, x ≠ y → HasFDerivAt (fun x => K x y) (K' x y) x)
    (hK : ∀ x y, ‖K x y‖ ≤ A * decayProf c 2 (x - y))
    (hK' : ∀ x y, x ≠ y → ‖K' x y‖ ≤ A * decayProf c 3 (x - y))
    (hgm : Measurable fun p : E3 × E3 => g p.1 p.2)
    (hgm' : ∀ v, Measurable fun p : E3 × E3 => g' p.1 p.2 v)
    (hgd : ∀ x y, x ≠ y → HasFDerivAt (fun x => g x y) (g' x y) x)
    (hg : ∀ x y, K x y ≠ 0 ∨ K' x y ≠ 0 → ‖g x y‖ ≤ ε * ‖x - y‖)
    (hg' : ∀ x y, x ≠ y → K x y ≠ 0 → ‖g' x y‖ ≤ ε * G) :
    CExpKernel (fun x y => g x y * K x y) (fun x y => g x y • K' x y + K x y • g' x y)
      (ε * A * (1 + G)) c := by
  refine ⟨hc, by positivity, hgm.mul hKm, fun v => ?_, fun x y hxy => ?_, fun x y => ?_,
    fun x y hxy => ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul]
    exact (hgm.mul (hKm' v)).add (hKm.mul (hgm' v))
  · exact (hgd x y hxy).mul (hKd x y hxy)
  · rw [norm_mul, decayProf_one_eq]
    have hd := decayProf_nonneg c 2 (x - y)
    have h0 := norm_mul_le_of_ne (a := g x y) (b := K x y) (P := ε * ‖x - y‖)
      (fun h => hg x y (Or.inl h)) (hK x y) (fun _ => by positivity)
    refine h0.trans ?_
    split_ifs
    · positivity
    · have : 0 ≤ ε * A * G * (‖x - y‖ * decayProf c 2 (x - y)) := by positivity
      nlinarith
  · have hz : x - y ≠ 0 := sub_ne_zero.2 hxy
    have h3 := decayProf_two_eq_mul (c := c) hz
    have hd := decayProf_nonneg c 3 (x - y)
    have hd2 := decayProf_nonneg c 2 (x - y)
    have h1 := norm_mul_le_of_ne (a := g x y) (b := K' x y) (P := ε * ‖x - y‖)
      (fun h => hg x y (Or.inr h)) (hK' x y hxy) (fun _ => by positivity)
    have h2 := norm_mul_le_of_ne (a := g' x y) (b := K x y) (P := ε * G)
      (fun h => hg' x y hxy h) (hK x y) (fun _ => by positivity)
    have e1 : (if K' x y = 0 then (0 : ℝ) else ε * ‖x - y‖ * (A * decayProf c 3 (x - y))) ≤
        ε * A * decayProf c 2 (x - y) := by
      split_ifs
      · positivity
      · rw [h3]; nlinarith
    have e2 : (if K x y = 0 then (0 : ℝ) else ε * G * (A * decayProf c 2 (x - y))) ≤
        ε * A * G * decayProf c 2 (x - y) := by
      split_ifs
      · positivity
      · nlinarith
    calc ‖g x y • K' x y + K x y • g' x y‖ ≤ ‖g x y‖ * ‖K' x y‖ + ‖g' x y‖ * ‖K x y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_csmul_clm_le _ _)
            ((norm_csmul_clm_le _ _).trans_eq (mul_comm _ _)))
      _ ≤ ε * A * decayProf c 2 (x - y) + ε * A * G * decayProf c 2 (x - y) :=
          add_le_add (h1.trans e1) (h2.trans e2)
      _ = ε * A * (1 + G) * decayProf c 2 (x - y) := by ring

/-- **W3c-1.** The global form of `multiplier_cexpKernel_supp`: `|g| ≤ ε ‖x - y‖` and
`‖g'‖ ≤ ε G` everywhere. -/
theorem multiplier_cexpKernel {K g : E3 → E3 → ℂ} {K' g' : E3 → E3 → (E3 →L[ℝ] ℂ)}
    {A c ε G : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hKm : Measurable fun p : E3 × E3 => K p.1 p.2)
    (hKm' : ∀ v, Measurable fun p : E3 × E3 => K' p.1 p.2 v)
    (hKd : ∀ x y, x ≠ y → HasFDerivAt (fun x => K x y) (K' x y) x)
    (hK : ∀ x y, ‖K x y‖ ≤ A * decayProf c 2 (x - y))
    (hK' : ∀ x y, x ≠ y → ‖K' x y‖ ≤ A * decayProf c 3 (x - y))
    (hgm : Measurable fun p : E3 × E3 => g p.1 p.2)
    (hgm' : ∀ v, Measurable fun p : E3 × E3 => g' p.1 p.2 v)
    (hgd : ∀ x y, x ≠ y → HasFDerivAt (fun x => g x y) (g' x y) x)
    (hg : ∀ x y, ‖g x y‖ ≤ ε * ‖x - y‖)
    (hg' : ∀ x y, x ≠ y → ‖g' x y‖ ≤ ε * G) :
    CExpKernel (fun x y => g x y * K x y) (fun x y => g x y • K' x y + K x y • g' x y)
      (ε * A * (1 + G)) c :=
  multiplier_cexpKernel_supp hc hA hε hG hKm hKm' hKd hK hK' hgm hgm' hgd
    (fun x y _ => hg x y) (fun x y hxy _ => hg' x y hxy)

end MathlibExt.Analysis.Scattering.WeightedKernelBounds3D
