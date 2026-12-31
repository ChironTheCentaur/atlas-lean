/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D
public import MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D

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
  is at most `2 ε B` when `|w| ≤ ε`.
* `remainder_launchKernel_abs_le`: the same for the remainder multiplier `phaseWeight a Zc z - c`
  of a phase-space weight with `|a - c| ≤ ε`, which is the form W5 consumes.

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
open MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D (abs_launchKernel_mul_le phaseWeight
  abs_phaseWeight_sub_le)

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
takes them, e.g. from `sheet_le`), the kernel of `w · A` is at most `2 ε B` when `|w| ≤ ε`. -/
theorem weighted_launchKernel_abs_le {d : Fin 3 → ℝ} {e ψz : E3 → E3} {A w : ℝ × ℝ × ℝ → ℝ}
    {y : E3} {B ε : ℝ} (hε : ∀ q, |w q| ≤ ε)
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
  exact (abs_launchKernel_mul_le d e ψz A hε y).trans (mul_le_mul_of_nonneg_left hK hε0)

/-- **W3a for `R_w`.** For a phase-space weight with `|a - c| ≤ ε`, the remainder kernel
`K_{(w - c) A}` (`w = phaseWeight a Zc z`) is at most `2 ε B` under the sheet bounds of `|A|`. -/
theorem remainder_launchKernel_abs_le {P : Type*} {d : Fin 3 → ℝ} {e ψz : E3 → E3}
    {A : ℝ × ℝ × ℝ → ℝ} {y : E3} {B ε c : ℝ} {a : P → ℝ} (ha : ∀ p, |a p - c| ≤ ε)
    (Zc : E3 → ℝ × ℝ × ℝ → P) (z : E3)
    (h₁ : |A (launchCoord d ψz y)| / (cylS (diagLin (dinv d) (ψz y)) ^ 2 *
      (|d 0 * d 1 * d 2| * |(fderiv ℝ e (ψz y)).det|)) ≤ B)
    (h₂ : |A (flipS (launchCoord d (fun y => -ψz y) y))| /
      (cylS (diagLin (dinv d) (ψz y)) ^ 2 * (|d 0 * d 1 * d 2| * |(fderiv ℝ e (ψz y)).det|)) ≤ B)
    (hε0 : 0 ≤ ε) :
    |launchKernel d e ψz (fun q => (phaseWeight a Zc z q - c) * A q) y| ≤ ε * (2 * B) :=
  weighted_launchKernel_abs_le (fun q => abs_phaseWeight_sub_le ha Zc z q) h₁ h₂ hε0

end MathlibExt.Analysis.Scattering.WeightedKernelBounds3D
