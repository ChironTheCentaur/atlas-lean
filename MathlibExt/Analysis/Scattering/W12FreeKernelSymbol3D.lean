/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12FreeKernel3D

/-!
# The free-response kernel has a scalar symbol (RC1 rung 3, piece R3a)

The kernel `freeKerQ` of `W12FreeKernel3D` carries the multipliers `∑ₘ aₘ bₘ` and `bₘ + aₘ`,
with `aₘ = i κₘ + ζₘ`, `bₘ = i κ'ₘ - ζₘ`. Both frequencies lie on their characteristic sets:
`∑ₘ aₘ² = p_ζ(κ) = 0` and `∑ₘ bₘ² = p_{-ζ}(κ') = 0` (`habSym_circleFreq`). Hence, with
`ξ = κ + κ'` (so `aₘ + bₘ = i ξₘ`),

  `∑ₘ aₘ bₘ = ½ ∑ₘ (aₘ + bₘ)² = -½ ‖ξ‖²`,

and the kernel is the Fourier-type transform of one scalar expression at `ξ`
(`freeKerQ_symbol`):

  `K(θ', θ) = -½ ‖ξ‖² r̂(ξ) - i ∑ₘ ξₘ Ĝₘ(ξ) + V̂(ξ)`,   `ξ = κ(θ) + κ'(θ')`.

This is the paper's `(𝒬_f g, k)` kernel with `f = V - div G + ½ Δ r` in transformed form; the
`r`-term is bounded on bounded `ξ`, which the rotation test uses.

## Status

DONE (piece R3a of `RC1-w12-calderon/r3/HANDOFF_R3.md`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D

open MeasureTheory
open scoped _root_.InnerProductSpace

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12FixedPointWeakEq3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `∑ₘ ζₘ² = 0` for `ζ = τ(e₁ - i e₂)` with `e₁ ⊥ e₂` unit vectors. -/
theorem sum_habZeta_sq (τ : ℝ) (F : HabFrame) : ∑ m, habZeta τ F m ^ 2 = 0 := by
  have h1 := norm_sq_eq_sum F.e1
  have h2 := norm_sq_eq_sum F.e2
  have h12 := real_inner_eq_sum F.e1 F.e2
  rw [F.norm_e1] at h1
  rw [F.norm_e2] at h2
  rw [F.inner_e1_e2] at h12
  simp only [Fin.sum_univ_three] at h1 h2 h12 ⊢
  apply Complex.ext
  · simp only [habZeta, sq, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re]
    linear_combination (-τ ^ 2) * h1 + τ ^ 2 * h2
  · simp only [habZeta, sq, Complex.add_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_im]
    linear_combination (2 * τ ^ 2) * h12

/-- `∑ₘ (i kₘ + ζₘ)² = p_ζ(k)`. -/
theorem sum_mode_sq (τ : ℝ) (F : HabFrame) (k : R3) :
    ∑ m, (Complex.I * ((k m : ℝ) : ℂ) + habZeta τ F m) ^ 2 = habSym τ F k := by
  have hz := sum_habZeta_sq τ F
  have hn := norm_sq_eq_sum k
  rw [habSym_eq_dot, hn]
  simp only [Fin.sum_univ_three] at hz ⊢
  push_cast
  linear_combination hz + (Complex.I_sq) * (((k 0 : ℝ) : ℂ) ^ 2 + ((k 1 : ℝ) : ℂ) ^ 2 +
    ((k 2 : ℝ) : ℂ) ^ 2)

theorem modeA_eq (ζ : Fin 3 → ℂ) (k : ℝ → R3) (m : Fin 3) (θ : ℝ) :
    modeA ζ k m θ = Complex.I * ((k θ m : ℝ) : ℂ) + ζ m := by
  rw [modeA, inner_unitE]

theorem modeB_eq (ζ : Fin 3 → ℂ) (k : ℝ → R3) (m : Fin 3) (θ : ℝ) :
    modeB ζ k m θ = Complex.I * ((k θ m : ℝ) : ℂ) - ζ m := by
  rw [modeB, inner_unitE]

/-- **The symbol identity.** If `p_ζ(κ) = 0` and `p_{-ζ}(κ') = 0`, then
`∑ₘ aₘ bₘ = -½ ‖κ + κ'‖²` and `bₘ + aₘ = i (κ + κ')ₘ`. -/
theorem sum_modeA_mul_modeB (τ : ℝ) (F : HabFrame) {k k' : ℝ → R3} {θ θ' : ℝ}
    (hk : habSym τ F (k θ) = 0) (hk' : habSym τ F.neg (k' θ') = 0) :
    ∑ m, modeA (habZeta τ F) k m θ * modeB (habZeta τ F) k' m θ' =
      -(1 / 2 : ℂ) * ((‖k θ + k' θ'‖ ^ 2 : ℝ) : ℂ) := by
  have hA := sum_mode_sq τ F (k θ)
  have hB := sum_mode_sq τ F.neg (k' θ')
  rw [hk] at hA
  rw [hk', habZeta_neg_fun] at hB
  have hn := norm_sq_eq_sum (k θ + k' θ')
  simp only [PiLp.add_apply] at hn
  have key : ∀ a b : Fin 3 → ℂ, ∑ m, a m ^ 2 = 0 → ∑ m, b m ^ 2 = 0 →
      ∑ m, a m * b m = (1 / 2 : ℂ) * ∑ m, (a m + b m) ^ 2 := by
    intro a b ha hb
    simp only [Fin.sum_univ_three] at ha hb ⊢
    linear_combination (-1 / 2 : ℂ) * ha + (-1 / 2 : ℂ) * hb
  have hsum := key (fun m => modeA (habZeta τ F) k m θ) (fun m => modeB (habZeta τ F) k' m θ')
    (by simpa only [modeA_eq] using hA)
    (by simpa only [modeB_eq, sub_eq_add_neg, Pi.neg_apply] using hB)
  rw [hsum]
  have hab : ∀ m, modeA (habZeta τ F) k m θ + modeB (habZeta τ F) k' m θ' =
      Complex.I * ((((k θ m : ℝ) + (k' θ' m : ℝ) : ℝ)) : ℂ) := fun m => by
    rw [modeA_eq, modeB_eq]; push_cast; ring
  simp only [hab, mul_pow, Complex.I_sq, neg_one_mul]
  rw [hn]
  push_cast
  rw [Finset.sum_neg_distrib]
  ring

theorem modeB_add_modeA (ζ : Fin 3 → ℂ) (k k' : ℝ → R3) (m : Fin 3) (θ θ' : ℝ) :
    modeB ζ k' m θ' + modeA ζ k m θ = Complex.I * (((k θ + k' θ') m : ℝ) : ℂ) := by
  rw [modeA_eq, modeB_eq, PiLp.add_apply]
  push_cast
  ring

variable {τ : ℝ} (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
  (h13 : inner ℝ F.e1 e3 = 0) (h23 : inner ℝ F.e2 e3 = 0)

include he3 h13 h23 in
/-- **The free-response kernel as one scalar symbol**:
`K(θ', θ) = -½ ‖ξ‖² r̂(ξ) - i ∑ₘ ξₘ Ĝₘ(ξ) + V̂(ξ)` with `ξ = κ(θ) + κ'(θ')`. -/
theorem freeKerQ_symbol (r V : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (θ' θ : ℝ) :
    freeKerQ τ F e3 r V G θ' θ =
      -(1 / 2 : ℂ) * ((‖circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ'‖ ^ 2 : ℝ) : ℂ) *
          pairFT r (circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ')
        - Complex.I * ∑ m, (((circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ') m : ℝ) : ℂ) *
            pairFT (G m) (circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ')
        + pairFT V (circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ') := by
  have h13' : inner ℝ F.neg.e1 e3 = 0 := by
    simp only [HabFrame.neg, inner_neg_left, h13, neg_zero]
  have h23' : inner ℝ F.neg.e2 e3 = 0 := by
    simp only [HabFrame.neg, inner_neg_left, h23, neg_zero]
  rw [freeKerQ_eq, sum_modeA_mul_modeB τ F (habSym_circleFreq he3 h13 h23 θ)
    (habSym_circleFreq he3 h13' h23' θ'), Finset.mul_sum]
  simp only [modeB_add_modeA]
  congr 1
  rw [sub_right_inj]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D
