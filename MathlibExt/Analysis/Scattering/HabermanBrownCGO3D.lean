/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Haberman `W^{1,3}` Calderón (AH93): Lemma 6.3, the tilde frames, and Brown's identity

Part of the AH93 wiring of B. Haberman, *Uniqueness in Calderón's problem for conductivities
with unbounded gradient*, Forum Math. Sigma **3** (2015) e2 (arXiv:1410.2201).

## Proved here (0 hypotheses)

* `norm_habSym_sub_le`, `norm_le_five_mul_habWeight` and `habermanLemma63_weight`: Haberman's
  Lemma 6.3 on the symbol level, `τ + |p_ζ| ≤ (1 + 10 τ d(F,F')) (τ + |p_ζ̃|)` for `τ ≥ 1`, where
  `ζ = ζ(τ,F)`, `ζ̃ = ζ(τ,F')` and `τ d(F,F') ≥ |ζ - ζ̃| / √2`.
* `habermanLemma63`: the norm form `‖g‖²_{X^b_ζ} ≤ (1 + 10 τ d)^{2|b|} ‖g‖²_{X^b_ζ̃}`, every real `b`.
* `tildeFrame₁`, `tildeFrame₂`: Haberman's `ζ̃₁ = τe₁ + i(re₃ - √(τ²-r²)e₂)`,
  `ζ̃₂ = -τe₁ + i(re₃ + √(τ²-r²)e₂)` (proof of Thm 1.1), with `ζ̃₁ + ζ̃₂ = 2ire₃`
  (`habZeta_tilde_add`) and `τ d(F, F̃₁), τ d(-F, F̃₂) ≤ 2r` (`habFrameDist_tildeFrame₁_le`, …), so
  `X^b_{ζ_i}` and `X^b_{ζ̃_i}` have norms equivalent uniformly in `τ ≥ max 1 r`
  (`habXHat_tilde₁_le`, …).

## Brown's identity (Lemma 7.1): the interface with the DtN link

* `HabWeakSolR a v dv`: `(v, dv)` is a real weak `H¹_loc` solution of `Δv = q_a v` on `ℝ³`.
* `HabermanBrownIdentityR a₁ a₂`: Lemma 7.1's conclusion, `⟨q₁, v₁v₂⟩ = ⟨q₂, v₁v₂⟩` for real
  weak solutions. This is the statement the DtN-link piece proves from equal DtN maps.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanBrownCGO3D

open MeasureTheory Real
open scoped ENNReal

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: Haberman's Lemma 6.3 -/

section Lemma63

/-- The distance between two frames, `‖e₁ - e₁'‖ + ‖e₂ - e₂'‖`; `τ` times it bounds
`|ζ(τ,F) - ζ(τ,F')|` from above and from below up to `√2`. -/
def habFrameDist (F F' : HabFrame) : ℝ := ‖F.e1 - F'.e1‖ + ‖F.e2 - F'.e2‖

theorem habFrameDist_nonneg (F F' : HabFrame) : 0 ≤ habFrameDist F F' := by
  unfold habFrameDist; positivity

theorem habFrameDist_comm (F F' : HabFrame) : habFrameDist F F' = habFrameDist F' F := by
  simp only [habFrameDist, norm_sub_rev]

/-- `|p_ζ(k) - p_ζ̃(k)| = 2|(ζ - ζ̃)·k| ≤ 2 τ d(F,F') |k|`. -/
theorem norm_habSym_sub_le {τ : ℝ} (hτ : 0 ≤ τ) (F F' : HabFrame) (k : R3) :
    ‖habSym τ F k - habSym τ F' k‖ ≤ 2 * τ * habFrameDist F F' * ‖k‖ := by
  have hdiff : habSym τ F k - habSym τ F' k =
      ((2 * τ * inner ℝ (F.e2 - F'.e2) k : ℝ) : ℂ) +
        ((2 * τ * inner ℝ (F.e1 - F'.e1) k : ℝ) : ℂ) * Complex.I := by
    simp only [habSym, inner_sub_left]
    push_cast
    ring
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hab : ∀ u : ℝ, |2 * τ * u| = 2 * τ * |u| := fun u => by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * τ)]
  rw [hab, hab]
  have h1 := abs_real_inner_le_norm (F.e1 - F'.e1) k
  have h2 := abs_real_inner_le_norm (F.e2 - F'.e2) k
  unfold habFrameDist
  nlinarith [norm_nonneg k, norm_nonneg (F.e1 - F'.e1), norm_nonneg (F.e2 - F'.e2)]

/-- Haberman's (10) in the form used for Lemma 6.3: `|k| ≤ 5 (τ + |p_ζ(k)|)` once `τ ≥ 1`. -/
theorem norm_le_five_mul_habWeight {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) (k : R3) :
    ‖k‖ ≤ 5 * (τ + ‖habSym τ F k‖) := by
  have hp := norm_nonneg (habSym τ F k)
  rcases lt_or_ge ‖k‖ (4 * τ) with h | h
  · nlinarith
  · have hsq := half_norm_sq_le_norm_habSym (by linarith) F h
    nlinarith [norm_nonneg k]

/-- **Haberman Lemma 6.3 (symbol level).** For `τ ≥ 1`,
`τ + |p_ζ| ≤ (1 + 10 τ d(F,F')) (τ + |p_ζ̃|)`. -/
theorem habermanLemma63_weight {τ : ℝ} (hτ : 1 ≤ τ) (F F' : HabFrame) (k : R3) :
    τ + ‖habSym τ F k‖ ≤ (1 + 10 * (τ * habFrameDist F F')) * (τ + ‖habSym τ F' k‖) := by
  have hsub := norm_habSym_sub_le (by linarith) F F' k
  have hk := norm_le_five_mul_habWeight hτ F' k
  have htri : ‖habSym τ F k‖ ≤ ‖habSym τ F' k‖ + ‖habSym τ F k - habSym τ F' k‖ := by
    have := norm_add_le (habSym τ F' k) (habSym τ F k - habSym τ F' k)
    rwa [add_sub_cancel] at this
  have hd := habFrameDist_nonneg F F'
  have hτd : 0 ≤ τ * habFrameDist F F' := by positivity
  have hp' := norm_nonneg (habSym τ F' k)
  have h2 : 2 * τ * habFrameDist F F' * ‖k‖ ≤
      10 * (τ * habFrameDist F F') * (τ + ‖habSym τ F' k‖) := by
    have := mul_le_mul_of_nonneg_left hk hτd
    nlinarith
  nlinarith

/-- The `X^b_ζ` weight on the frequency side, as a real number. -/
theorem habWeight_eq_ofReal {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) (ξ : R3) :
    ‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ = ENNReal.ofReal (τ + ‖habSym τ F (freq ξ)‖) := by
  rw [ENNReal.ofReal_add hτ (norm_nonneg _), add_comm, ofReal_norm]

/-- Real form of the weight comparison with any exponent: if `w ≤ C w'` and `w' ≤ C w` with
`C ≥ 1`, `w, w' > 0`, then `w^{2b} ≤ C^{2|b|} w'^{2b}`. -/
theorem rpow_le_of_two_sided {w w' C b : ℝ} (hw : 0 < w) (hw' : 0 < w') (hC : 1 ≤ C)
    (h₁ : w ≤ C * w') (h₂ : w' ≤ C * w) :
    w ^ (2 * b) ≤ C ^ (2 * |b|) * w' ^ (2 * b) := by
  have hC0 : 0 < C := by linarith
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    calc w ^ (2 * b) ≤ (C * w') ^ (2 * b) :=
          Real.rpow_le_rpow hw.le h₁ (by linarith)
      _ = C ^ (2 * b) * w' ^ (2 * b) := Real.mul_rpow hC0.le hw'.le
  · rw [abs_of_neg hb]
    have hle : w' / C ≤ w := by rw [div_le_iff₀ hC0]; linarith
    calc w ^ (2 * b) ≤ (w' / C) ^ (2 * b) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hw' hC0) hle (by linarith)
      _ = C ^ (2 * -b) * w' ^ (2 * b) := by
          rw [Real.div_rpow hw'.le hC0.le, div_eq_mul_inv, ← Real.rpow_neg hC0.le]
          ring_nf

/-- **Haberman Lemma 6.3.** For `τ ≥ 1` and every real `b`,
`‖g‖²_{X^b_ζ} ≤ (1 + 10 τ d(F,F'))^{2|b|} ‖g‖²_{X^b_ζ̃}` (squared norms, so the exponent is
`2|b|`; Haberman's `(1 + |ζ - ζ̃|)^{|b|}` on the norms). -/
theorem habermanLemma63 {τ : ℝ} (hτ : 1 ≤ τ) (F F' : HabFrame) (b : ℝ) (g : R3 → ℂ) :
    habXHat τ F b g ≤
      ENNReal.ofReal ((1 + 10 * (τ * habFrameDist F F')) ^ (2 * |b|)) * habXHat τ F' b g := by
  unfold habXHat
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [habWeight_eq_ofReal (by linarith), habWeight_eq_ofReal (by linarith), ← mul_assoc]
  gcongr
  set C := 1 + 10 * (τ * habFrameDist F F')
  have hd := habFrameDist_nonneg F F'
  have hC : 1 ≤ C := by have : 0 ≤ τ * habFrameDist F F' := by positivity
                        linarith
  have hw : 0 < τ + ‖habSym τ F (freq ξ)‖ := by positivity
  have hw' : 0 < τ + ‖habSym τ F' (freq ξ)‖ := by positivity
  have h₁ := habermanLemma63_weight hτ F F' (freq ξ)
  have h₂ := habermanLemma63_weight hτ F' F (freq ξ)
  rw [habFrameDist_comm F' F] at h₂
  have key := rpow_le_of_two_sided (b := b) hw hw' hC h₁ h₂
  rw [ENNReal.ofReal_rpow_of_pos hw, ENNReal.ofReal_rpow_of_pos hw',
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
  exact ENNReal.ofReal_le_ofReal key

end Lemma63

/-! ## Section 2: Haberman's tilde frames (proof of Thm 1.1) -/

section Tilde

/-- An orthonormal triple: a frame and a unit `e₃` orthogonal to it. -/
structure HabTriple where
  F : HabFrame
  e3 : R3
  norm_e3 : ‖e3‖ = 1
  inner_e1_e3 : inner ℝ F.e1 e3 = 0
  inner_e2_e3 : inner ℝ F.e2 e3 = 0

variable (T : HabTriple) {τ r : ℝ}

/-- `√(τ² - r²)`. -/
def tildeS (τ r : ℝ) : ℝ := Real.sqrt (τ ^ 2 - r ^ 2)

theorem tildeS_sq {τ r : ℝ} (hr : r ≤ τ) (hr0 : 0 ≤ r) : tildeS τ r ^ 2 = τ ^ 2 - r ^ 2 :=
  Real.sq_sqrt (by nlinarith)

theorem tildeS_nonneg (τ r : ℝ) : 0 ≤ tildeS τ r := Real.sqrt_nonneg _

/-- `τ - √(τ²-r²) ≤ r` for `0 ≤ r ≤ τ`. -/
theorem sub_tildeS_le {τ r : ℝ} (hr : r ≤ τ) (hr0 : 0 ≤ r) : τ - tildeS τ r ≤ r := by
  have hs := tildeS_sq hr hr0
  have hs0 := tildeS_nonneg τ r
  nlinarith

theorem tildeS_le {τ r : ℝ} (hr : r ≤ τ) (hr0 : 0 ≤ r) : tildeS τ r ≤ τ := by
  have hs := tildeS_sq hr hr0
  have hs0 := tildeS_nonneg τ r
  nlinarith

/-- Pythagoras for `α e₂ + β e₃`. -/
theorem norm_sq_e2_e3 (α β : ℝ) : ‖α • T.F.e2 + β • T.e3‖ ^ 2 = α ^ 2 + β ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, T.F.norm_e2, T.norm_e3, inner_smul_left,
    inner_smul_right, T.inner_e2_e3]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_e1_e2_e3 (α β : ℝ) : inner ℝ T.F.e1 (α • T.F.e2 + β • T.e3) = 0 := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, T.F.inner_e1_e2, T.inner_e1_e3]
  ring

/-- `e₂' = (√(τ²-r²) e₂ - r e₃)/τ`, so `ζ(τ, F̃₁) = τe₁ + i(re₃ - √(τ²-r²)e₂) = ζ̃₁`. -/
def tildeFrame₁ (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) : HabFrame where
  e1 := T.F.e1
  e2 := (tildeS τ r / τ) • T.F.e2 + (-r / τ) • T.e3
  norm_e1 := T.F.norm_e1
  norm_e2 := by
    have h := norm_sq_e2_e3 T (tildeS τ r / τ) (-r / τ)
    rw [div_pow, div_pow, neg_sq, tildeS_sq hr hr0, ← add_div, sub_add_cancel,
      div_self (by positivity)] at h
    have := norm_nonneg ((tildeS τ r / τ) • T.F.e2 + (-r / τ) • T.e3)
    nlinarith
  inner_e1_e2 := inner_e1_e2_e3 T _ _

/-- `e₁'' = -e₁`, `e₂'' = -(√(τ²-r²) e₂ + r e₃)/τ`, so
`ζ(τ, F̃₂) = -τe₁ + i(re₃ + √(τ²-r²)e₂) = ζ̃₂`. -/
def tildeFrame₂ (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) : HabFrame where
  e1 := -T.F.e1
  e2 := (-tildeS τ r / τ) • T.F.e2 + (-r / τ) • T.e3
  norm_e1 := by rw [norm_neg, T.F.norm_e1]
  norm_e2 := by
    have h := norm_sq_e2_e3 T (-tildeS τ r / τ) (-r / τ)
    rw [div_pow, div_pow, neg_sq, neg_sq, tildeS_sq hr hr0, ← add_div, sub_add_cancel,
      div_self (by positivity)] at h
    have := norm_nonneg ((-tildeS τ r / τ) • T.F.e2 + (-r / τ) • T.e3)
    nlinarith
  inner_e1_e2 := by rw [inner_neg_left, inner_e1_e2_e3 T _ _, neg_zero]

/-- `ζ̃₁ + ζ̃₂ = 2ire₃` (componentwise). -/
theorem habZeta_tilde_add (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (j : Fin 3) :
    habZeta τ (tildeFrame₁ T hτ hr hr0) j + habZeta τ (tildeFrame₂ T hτ hr hr0) j =
      2 * Complex.I * ((r * T.e3 j : ℝ) : ℂ) := by
  simp only [habZeta, tildeFrame₁, tildeFrame₂, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
    smul_eq_mul]
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  push_cast
  field_simp
  ring

/-- `‖(√(τ²-r²)/τ - 1) e₂ - (r/τ) e₃‖ ≤ 2r/τ`. -/
theorem norm_tilde_e2_sub_le (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ‖(σ * tildeS τ r / τ) • T.F.e2 + (-r / τ) • T.e3 - σ • T.F.e2‖ ≤ 2 * r / τ := by
  have heq : (σ * tildeS τ r / τ) • T.F.e2 + (-r / τ) • T.e3 - σ • T.F.e2 =
      (σ * (tildeS τ r - τ) / τ) • T.F.e2 + (-r / τ) • T.e3 := by
    rw [add_sub_right_comm, ← sub_smul]
    congr 2
    field_simp
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, T.F.norm_e2, T.norm_e3, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hτ, abs_neg, abs_of_nonneg hr0, abs_mul]
  have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  rw [hσ1, one_mul, abs_of_nonpos (by linarith [tildeS_le hr hr0])]
  rw [← add_div, div_le_div_iff_of_pos_right hτ]
  linarith [sub_tildeS_le hr hr0]

/-- `τ d(F, F̃₁) ≤ 2r`: `|ζ₁ - ζ̃₁| ≲ r` uniformly in `τ`. -/
theorem habFrameDist_tildeFrame₁_le (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) :
    τ * habFrameDist T.F (tildeFrame₁ T hτ hr hr0) ≤ 2 * r := by
  have h := norm_tilde_e2_sub_le T hτ hr hr0 1 (Or.inl rfl)
  simp only [one_mul, one_smul] at h
  simp only [habFrameDist, tildeFrame₁, sub_self, norm_zero, zero_add]
  rw [norm_sub_rev]
  calc τ * ‖(tildeS τ r / τ) • T.F.e2 + (-r / τ) • T.e3 - T.F.e2‖ ≤ τ * (2 * r / τ) := by gcongr
    _ = 2 * r := by field_simp

/-- `τ d(-F, F̃₂) ≤ 2r`: `|ζ₂ - ζ̃₂| ≲ r` with `ζ₂ = -ζ₁`. -/
theorem habFrameDist_tildeFrame₂_le (hτ : 0 < τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) :
    τ * habFrameDist T.F.neg (tildeFrame₂ T hτ hr hr0) ≤ 2 * r := by
  have h := norm_tilde_e2_sub_le T hτ hr hr0 (-1) (Or.inr rfl)
  simp only [neg_one_mul, neg_one_smul, neg_div] at h
  simp only [habFrameDist, tildeFrame₂, HabFrame.neg, sub_self, norm_zero, zero_add]
  rw [norm_sub_rev]
  simp only [neg_div] at h ⊢
  calc τ * ‖(-(tildeS τ r / τ)) • T.F.e2 + (-(r / τ)) • T.e3 - -T.F.e2‖ ≤ τ * (2 * r / τ) := by
        gcongr
    _ = 2 * r := by field_simp

/-- **Equivalent norms (proof of Thm 1.1).** `‖g‖²_{X^b_{ζ₁}} ≤ (1 + 20 r)^{2|b|} ‖g‖²_{X^b_{ζ̃₁}}`,
and the same with the roles swapped, uniformly in `τ ≥ max 1 r`. -/
theorem habXHat_tilde₁_le (hτ : 1 ≤ τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (b : ℝ) (g : R3 → ℂ) :
    habXHat τ T.F b g ≤ ENNReal.ofReal ((1 + 20 * r) ^ (2 * |b|)) *
        habXHat τ (tildeFrame₁ T (by linarith) hr hr0) b g ∧
      habXHat τ (tildeFrame₁ T (by linarith) hr hr0) b g ≤
        ENNReal.ofReal ((1 + 20 * r) ^ (2 * |b|)) * habXHat τ T.F b g := by
  have hd := habFrameDist_tildeFrame₁_le T (by linarith) hr hr0
  have hmono : ∀ F F' : HabFrame, τ * habFrameDist F F' ≤ 2 * r →
      habXHat τ F b g ≤ ENNReal.ofReal ((1 + 20 * r) ^ (2 * |b|)) * habXHat τ F' b g := by
    intro F F' h
    refine (habermanLemma63 hτ F F' b g).trans ?_
    have : 0 ≤ τ * habFrameDist F F' := mul_nonneg (by linarith) (habFrameDist_nonneg F F')
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity))) _
  refine ⟨hmono _ _ hd, hmono _ _ ?_⟩
  rwa [habFrameDist_comm]

/-- The same for `ζ₂ = -ζ₁` and `ζ̃₂`. -/
theorem habXHat_tilde₂_le (hτ : 1 ≤ τ) (hr : r ≤ τ) (hr0 : 0 ≤ r) (b : ℝ) (g : R3 → ℂ) :
    habXHat τ T.F.neg b g ≤ ENNReal.ofReal ((1 + 20 * r) ^ (2 * |b|)) *
        habXHat τ (tildeFrame₂ T (by linarith) hr hr0) b g ∧
      habXHat τ (tildeFrame₂ T (by linarith) hr hr0) b g ≤
        ENNReal.ofReal ((1 + 20 * r) ^ (2 * |b|)) * habXHat τ T.F.neg b g := by
  have hd := habFrameDist_tildeFrame₂_le T (by linarith) hr hr0
  have hmono : ∀ F F' : HabFrame, τ * habFrameDist F F' ≤ 2 * r →
      habXHat τ F b g ≤ ENNReal.ofReal ((1 + 20 * r) ^ (2 * |b|)) * habXHat τ F' b g := by
    intro F F' h
    refine (habermanLemma63 hτ F F' b g).trans ?_
    have : 0 ≤ τ * habFrameDist F F' := mul_nonneg (by linarith) (habFrameDist_nonneg F F')
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity))) _
  refine ⟨hmono _ _ hd, hmono _ _ ?_⟩
  rwa [habFrameDist_comm]

end Tilde

/-! ## Section 3: transferring the smallness of `q` from `ζ` to `ζ̃` (Lemma 6.3 in use) -/

section Transfer

theorem habFrame_neg_neg (F : HabFrame) : F.neg.neg = F := by
  cases F
  simp [HabFrame.neg]

theorem habFrameDist_neg (F F' : HabFrame) : habFrameDist F.neg F'.neg = habFrameDist F F' := by
  simp only [habFrameDist, HabFrame.neg, ← neg_sub', norm_neg]

theorem habPotSmall_mono {τ : ℝ} {F : HabFrame} {a : R3 → R3} {ε ε' : ℝ≥0∞} (h : ε ≤ ε')
    (hs : HabPotSmall τ F a ε) : HabPotSmall τ F a ε' :=
  fun u => (hs u).trans (by gcongr)

theorem habMulSmall_mono {τ : ℝ} {F : HabFrame} {a : R3 → R3} {ε ε' : ℝ≥0∞} (h : ε ≤ ε')
    (hs : HabMulSmall τ F a ε) : HabMulSmall τ F a ε' :=
  fun u v => (hs u v).trans (by gcongr)

/-- The norm form of Lemma 6.3 for `b = 1/2`, on Schwartz functions: `‖u‖²_{X^{1/2}_ζ} ≤
(1 + 10c) ‖u‖²_{X^{1/2}_ζ̃}` when `τ d(F,F') ≤ c`. -/
theorem habX_half_le {τ c : ℝ} (hτ : 1 ≤ τ) {F F' : HabFrame} (hc : τ * habFrameDist F F' ≤ c)
    (u : SchwartzMap R3 ℂ) :
    habX τ F (1 / 2) u ≤ ENNReal.ofReal (1 + 10 * c) * habX τ F' (1 / 2) u := by
  refine (habermanLemma63 hτ F F' (1 / 2) _).trans ?_
  have h0 : 0 ≤ τ * habFrameDist F F' := mul_nonneg (by linarith) (habFrameDist_nonneg F F')
  have he : (2 : ℝ) * |1 / 2| = 1 := by norm_num [abs_of_pos]
  rw [he, Real.rpow_one]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

/-- **Smallness transfers along Lemma 6.3.** If both potentials are `ε`-small at `±ζ(τ,F)` and
`τ d(F,F') ≤ c`, they are `ε(1+10c)`-small at `±ζ(τ,F')`. -/
theorem habSmallAt_transfer {τ c ε : ℝ} (hτ : 1 ≤ τ) (hc0 : 0 ≤ c) {F F' : HabFrame}
    {a₁ a₂ : R3 → R3} (hc : τ * habFrameDist F' F ≤ c) (hs : HabSmallAt τ F a₁ a₂ ε) :
    HabSmallAt τ F' a₁ a₂ (ε * (1 + 10 * c)) := by
  have hcneg : τ * habFrameDist F'.neg F.neg ≤ c := by rwa [habFrameDist_neg]
  have hK : (1 : ℝ) ≤ 1 + 10 * c := by linarith
  have hK0 : (0 : ℝ) ≤ 1 + 10 * c := by linarith
  -- the squared constants
  have hsq1 : ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal (1 + 10 * c) ≤
      ENNReal.ofReal ((ε * (1 + 10 * c)) ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := sq_nonneg ε
    nlinarith
  have hsq2 : ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal (1 + 10 * c) *
      ENNReal.ofReal (1 + 10 * c) ≤ ENNReal.ofReal ((ε * (1 + 10 * c)) ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  intro a ha G hG
  -- the frame `H ∈ {F, F.neg}` matching `G ∈ {F', F'.neg}`
  obtain ⟨H, hH, hGH, hGHn⟩ : ∃ H, (H = F ∨ H = F.neg) ∧ τ * habFrameDist G H ≤ c ∧
      τ * habFrameDist G.neg H.neg ≤ c := by
    rcases hG with rfl | rfl
    · exact ⟨F, Or.inl rfl, hc, hcneg⟩
    · refine ⟨F.neg, Or.inr rfl, hcneg, ?_⟩
      rw [habFrame_neg_neg, habFrame_neg_neg]; exact hc
  obtain ⟨hP, hM⟩ := hs a ha H hH
  refine ⟨fun u => ?_, fun u v => ?_⟩
  · refine (hP u).trans ?_
    calc ENNReal.ofReal (ε ^ 2) * habX τ H (1 / 2) u
        ≤ ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (1 + 10 * c) * habX τ G (1 / 2) u) := by
          gcongr; exact habX_half_le hτ (c := c) (by rwa [habFrameDist_comm]) u
      _ = ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal (1 + 10 * c) * habX τ G (1 / 2) u := by ring
      _ ≤ ENNReal.ofReal ((ε * (1 + 10 * c)) ^ 2) * habX τ G (1 / 2) u := by gcongr
  · refine (hM u v).trans ?_
    have h1 := habX_half_le hτ (c := c) (F := H) (F' := G) (by rwa [habFrameDist_comm]) u
    have h2 := habX_half_le hτ (c := c) (F := H.neg) (F' := G.neg) (by rwa [habFrameDist_comm]) v
    calc ENNReal.ofReal (ε ^ 2) * habX τ H (1 / 2) u * habX τ H.neg (1 / 2) v
        ≤ ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (1 + 10 * c) * habX τ G (1 / 2) u) *
            (ENNReal.ofReal (1 + 10 * c) * habX τ G.neg (1 / 2) v) := by gcongr
      _ = ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal (1 + 10 * c) * ENNReal.ofReal (1 + 10 * c) *
            habX τ G (1 / 2) u * habX τ G.neg (1 / 2) v := by ring
      _ ≤ ENNReal.ofReal ((ε * (1 + 10 * c)) ^ 2) * habX τ G (1 / 2) u *
            habX τ G.neg (1 / 2) v := by gcongr

theorem habSmallAt_neg {τ ε : ℝ} {F : HabFrame} {a₁ a₂ : R3 → R3}
    (hs : HabSmallAt τ F a₁ a₂ ε) : HabSmallAt τ F.neg a₁ a₂ ε := by
  intro a ha G hG
  refine hs a ha G ?_
  rcases hG with rfl | rfl
  · exact Or.inr rfl
  · rw [habFrame_neg_neg]; exact Or.inl rfl

/-- **Haberman's equivalent-norms step.** Smallness at `±ζ₁` (Thm 5.3's output) gives smallness
at both tilde frames, `±ζ̃₁` and `±ζ̃₂`, with the loss `1 + 20 r` uniform in `τ ≥ max 1 r`. -/
theorem habSmallAt_tilde (T : HabTriple) {τ r ε : ℝ} (hτ : 1 ≤ τ) (hr : r ≤ τ) (hr0 : 0 ≤ r)
    {a₁ a₂ : R3 → R3} (hs : HabSmallAt τ T.F a₁ a₂ ε) :
    HabSmallAt τ (tildeFrame₁ T (by linarith) hr hr0) a₁ a₂ (ε * (1 + 10 * (2 * r))) ∧
      HabSmallAt τ (tildeFrame₂ T (by linarith) hr hr0) a₁ a₂ (ε * (1 + 10 * (2 * r))) := by
  refine ⟨habSmallAt_transfer hτ (by linarith) ?_ hs,
    habSmallAt_transfer hτ (by linarith) ?_ (habSmallAt_neg hs)⟩
  · rw [habFrameDist_comm]; exact habFrameDist_tildeFrame₁_le T (by linarith) hr hr0
  · rw [habFrameDist_comm]; exact habFrameDist_tildeFrame₂_le T (by linarith) hr hr0

end Transfer

/-! ## Section 4: Brown's identity (Lemma 7.1), the interface with the DtN link -/

section Brown

/-- `(v, dv)` is a real weak `H¹_loc` solution of `Δv = q_a v` on `ℝ³`, `q_a = div a + |a|²`:
`dv` is a weak gradient of `v`, the local integrability needed for every pairing holds, and for
every smooth compactly supported `φ`,
`∫ ⟪∇v, ∇φ⟫ + ⟨q_a, vφ⟩ = 0`, with `⟨q_a, w⟩ = ∫ |a|² w - ⟪∇w, a⟫` and `∇(vφ) = φ∇v + v∇φ`. -/
def HabWeakSolR (a : R3 → R3) (v : R3 → ℝ) (dv : R3 → R3) : Prop :=
  LocallyIntegrable v ∧ LocallyIntegrable dv ∧ LocallyIntegrable (fun x => v x ^ 2) ∧
    LocallyIntegrable (fun x => ‖dv x‖ ^ 2) ∧ LocallyIntegrable (fun x => ‖a x‖ ^ 2 * v x) ∧
    LocallyIntegrable (fun x => inner ℝ (dv x) (a x)) ∧ LocallyIntegrable (fun x => v x • a x) ∧
    WeakGradZeroR3.HasWeakGrad v dv ∧
    ∀ φ : R3 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ x, (inner ℝ (dv x) (gradient φ x) +
        (‖a x‖ ^ 2 * (v x * φ x) - inner ℝ (φ x • dv x + v x • gradient φ x) (a x))) = 0

/-- The Brown gap `⟨q₁ - q₂, v₁v₂⟩` for real `v₁, v₂` with gradients, in the weak form
(`∇(v₁v₂) = v₁∇v₂ + v₂∇v₁`). -/
def habBrownGap (a₁ a₂ : R3 → R3) (v₁ : R3 → ℝ) (dv₁ : R3 → R3) (v₂ : R3 → ℝ)
    (dv₂ : R3 → R3) : ℝ :=
  habPotFormR a₁ (fun x => v₁ x * v₂ x) (fun x => v₁ x • dv₂ x + v₂ x • dv₁ x) -
    habPotFormR a₂ (fun x => v₁ x * v₂ x) (fun x => v₁ x • dv₂ x + v₂ x • dv₁ x)

/-- The hypotheses of Lemma 7.1 on a pair of solutions: `(v₁,dv₁)` solves for `a₁`, `(v₂,dv₂)`
solves for `a₂`, and both pairings `⟨q_i, v₁v₂⟩` are absolutely convergent. -/
def HabBrownPair (a₁ a₂ : R3 → R3) (v₁ : R3 → ℝ) (dv₁ : R3 → R3) (v₂ : R3 → ℝ)
    (dv₂ : R3 → R3) : Prop :=
  HabWeakSolR a₁ v₁ dv₁ ∧ HabWeakSolR a₂ v₂ dv₂ ∧
    (∀ a, (a = a₁ ∨ a = a₂) → Integrable fun x =>
      ‖a x‖ ^ 2 * (v₁ x * v₂ x) - inner ℝ (v₁ x • dv₂ x + v₂ x • dv₁ x) (a x))

/-- **Piece (DtN link): Brown's Lemma 7.1, interior form.** For all real weak solutions
`Δv_j = q_j v_j` on `ℝ³` with convergent pairings, `⟨q₁, v₁v₂⟩ = ⟨q₂, v₁v₂⟩`. Haberman takes it
from [Bro03] for `γ₁ = γ₂` outside `Ω` and `Λ_{γ₁} = Λ_{γ₂}`; the DtN-link piece proves it from
AH64's weak `H¹` DtN equality. -/
def HabermanBrownIdentityR (a₁ a₂ : R3 → R3) : Prop :=
  ∀ v₁ dv₁ v₂ dv₂, HabBrownPair a₁ a₂ v₁ dv₁ v₂ dv₂ → habBrownGap a₁ a₂ v₁ dv₁ v₂ dv₂ = 0

/-- Satisfiability: Brown's identity holds when the potentials coincide. -/
theorem habermanBrownIdentityR_self (a : R3 → R3) : HabermanBrownIdentityR a a :=
  fun _ _ _ _ _ => sub_self _

/-- The complex Brown gap of `v₁ = v₁ʳ + i v₁ⁱ`, `v₂ = v₂ʳ + i v₂ⁱ`, i.e.
`⟨q₁ - q₂, v₁v₂⟩` expanded into its four real pieces. -/
def habBrownGapC (a₁ a₂ : R3 → R3) (v₁r : R3 → ℝ) (dv₁r : R3 → R3) (v₁i : R3 → ℝ)
    (dv₁i : R3 → R3) (v₂r : R3 → ℝ) (dv₂r : R3 → R3) (v₂i : R3 → ℝ) (dv₂i : R3 → R3) : ℂ :=
  ((habBrownGap a₁ a₂ v₁r dv₁r v₂r dv₂r - habBrownGap a₁ a₂ v₁i dv₁i v₂i dv₂i : ℝ) : ℂ) +
    ((habBrownGap a₁ a₂ v₁r dv₁r v₂i dv₂i + habBrownGap a₁ a₂ v₁i dv₁i v₂r dv₂r : ℝ) : ℂ) *
      Complex.I

/-- Complex form of Brown's identity: the real identity on the four products kills the complex
gap of complex solutions (whose real and imaginary parts are real solutions, `q` being real). -/
theorem habBrownGapC_eq_zero {a₁ a₂ : R3 → R3} (hB : HabermanBrownIdentityR a₁ a₂)
    {v₁r v₁i v₂r v₂i : R3 → ℝ} {dv₁r dv₁i dv₂r dv₂i : R3 → R3}
    (h₁ : HabBrownPair a₁ a₂ v₁r dv₁r v₂r dv₂r) (h₂ : HabBrownPair a₁ a₂ v₁i dv₁i v₂i dv₂i)
    (h₃ : HabBrownPair a₁ a₂ v₁r dv₁r v₂i dv₂i) (h₄ : HabBrownPair a₁ a₂ v₁i dv₁i v₂r dv₂r) :
    habBrownGapC a₁ a₂ v₁r dv₁r v₁i dv₁i v₂r dv₂r v₂i dv₂i = 0 := by
  simp [habBrownGapC, hB _ _ _ _ h₁, hB _ _ _ _ h₂, hB _ _ _ _ h₃, hB _ _ _ _ h₄]

end Brown

/-! ## Section 5: the CGO piece, and `HabermanCGOModel` from Brown + CGO -/

section CGOReduction

/-- **Piece (AH81 line, data-free): CGO solutions and their expansion** (Haberman Lemmas 3.3,
4.2, 6.1, 6.2 and the CGO construction of Thm 1.1). For `k = -(r/π) e₃` (so
`e^{x·(ζ̃₁+ζ̃₂)} = e^{2ir⟨x,e₃⟩}` is Mathlib's plane wave `e_k`), `τ ≥ 1`, `r ≤ min ρ τ`,
and both potentials `ε`-small at the tilde frames, there is a Banach model of the CGO equations
`ψ_j = f_j + T_jψ_j` with all norms `≤ Cε`, and for all fixed points four real solution pairs —
`v_j = e^{x·ζ̃_j}(1 + ψ_j)` split into real and imaginary parts — whose complex Brown gap is
`q̂₁(k) - q̂₂(k) + L₁ψ₁ + L₂ψ₂ + Bψ₁ψ₂`. No DtN data enter: this holds for any `a₁, a₂`
in Haberman's class. -/
structure HabermanCGOSolutions (a₁ a₂ : R3 → R3) : Prop where
  sol : ∀ ρ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ r ε : ℝ) (T : HabTriple) (hτ : 1 ≤ τ) (hr0 : 0 ≤ r)
    (hr : r ≤ τ), r ≤ ρ → 0 < ε →
    HabSmallAt τ (tildeFrame₁ T (by linarith) hr hr0) a₁ a₂ ε →
    HabSmallAt τ (tildeFrame₂ T (by linarith) hr hr0) a₁ a₂ ε →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E)
      (T₁ T₂ : E →L[ℂ] E) (f₁ f₂ : E) (L₁ L₂ : E →L[ℂ] ℂ) (B : E →L[ℂ] E →L[ℂ] ℂ),
      ‖T₁‖ ≤ C * ε ∧ ‖T₂‖ ≤ C * ε ∧ ‖f₁‖ ≤ C * ε ∧ ‖f₂‖ ≤ C * ε ∧
      ‖L₁‖ ≤ C * ε ∧ ‖L₂‖ ≤ C * ε ∧ ‖B‖ ≤ C * ε ∧
      ∀ ψ₁ ψ₂ : E, ψ₁ = f₁ + T₁ ψ₁ → ψ₂ = f₂ + T₂ ψ₂ →
        ∃ (v₁r v₁i v₂r v₂i : R3 → ℝ) (dv₁r dv₁i dv₂r dv₂i : R3 → R3),
          HabBrownPair a₁ a₂ v₁r dv₁r v₂r dv₂r ∧ HabBrownPair a₁ a₂ v₁i dv₁i v₂i dv₂i ∧
          HabBrownPair a₁ a₂ v₁r dv₁r v₂i dv₂i ∧ HabBrownPair a₁ a₂ v₁i dv₁i v₂r dv₂r ∧
          habBrownGapC a₁ a₂ v₁r dv₁r v₁i dv₁i v₂r dv₂r v₂i dv₂i =
            habPotHat a₁ (-(r / π) • T.e3) - habPotHat a₂ (-(r / π) • T.e3) +
              L₁ ψ₁ + L₂ ψ₂ + B ψ₁ ψ₂

/-- A unit vector orthogonal to a frame. -/
theorem exists_unit_perp_frame (F : HabFrame) :
    ∃ e3 : R3, ‖e3‖ = 1 ∧ inner ℝ F.e1 e3 = 0 ∧ inner ℝ F.e2 e3 = 0 := by
  set S : Submodule ℝ R3 := Submodule.span ℝ (Set.range ![F.e1, F.e2])
  have hdim : 1 ≤ Module.finrank ℝ Sᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal S
    have h1 : Module.finrank ℝ S ≤ 2 := by
      have := finrank_range_le_card (R := ℝ) ![F.e1, F.e2]
      rw [Fintype.card_fin] at this
      exact this
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h
    omega
  let b := stdOrthonormalBasis ℝ Sᗮ
  let i0 : Fin (Module.finrank ℝ Sᗮ) := ⟨0, by omega⟩
  have hmem : ∀ v : Sᗮ, ∀ w ∈ S, inner ℝ w (v : R3) = 0 := fun v w hw =>
    Submodule.inner_right_of_mem_orthogonal hw v.2
  refine ⟨(b i0 : R3), ?_, hmem _ _ (Submodule.subset_span ⟨0, by simp⟩),
    hmem _ _ (Submodule.subset_span ⟨1, by simp⟩)⟩
  rw [Submodule.norm_coe]; exact b.orthonormal.1 i0

/-- Every `k ⊥ e₁, e₂` is `-(r/π) e₃` for an orthonormal triple with `r = π‖k‖`. -/
theorem exists_habTriple_of_perp (F : HabFrame) {k : R3} (h1 : inner ℝ F.e1 k = 0)
    (h2 : inner ℝ F.e2 k = 0) :
    ∃ T : HabTriple, T.F = F ∧ k = -((π * ‖k‖) / π) • T.e3 := by
  by_cases hk : k = 0
  · obtain ⟨e3, hn, h13, h23⟩ := exists_unit_perp_frame F
    exact ⟨⟨F, e3, hn, h13, h23⟩, rfl, by simp [hk]⟩
  · have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
    refine ⟨⟨F, -(‖k‖⁻¹ • k), ?_, ?_, ?_⟩, rfl, ?_⟩
    · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [inner_neg_right, inner_smul_right, h1, mul_zero, neg_zero]
    · rw [inner_neg_right, inner_smul_right, h2, mul_zero, neg_zero]
    · rw [mul_div_cancel_left₀ _ Real.pi_pos.ne']
      simp [smul_smul, hn]

/-- **`HabermanCGOModel` from Brown's identity and the CGO piece.** Smallness at `±ζ₁` moves to
the tilde frames by Lemma 6.3 (`habSmallAt_tilde`), the CGO piece expands the Brown gap, and
Brown's identity says the gap is zero. -/
theorem habermanCGOModel_of_brown {a₁ a₂ : R3 → R3} (hS : HabermanCGOSolutions a₁ a₂)
    (hB : HabermanBrownIdentityR a₁ a₂) : HabermanCGOModel a₁ a₂ := by
  refine ⟨fun ρ => ?_⟩
  obtain ⟨C, hC, hsol⟩ := hS.sol (π * ρ)
  -- the loss from Lemma 6.3 is `1 + 20 π ρ`
  refine ⟨C * (1 + 10 * (2 * (π * |ρ|))), by positivity,
    fun τ F k ε hε hk hτρ hk1 hk2 hsmall => ?_⟩
  have hρ0 : 0 ≤ ρ := (norm_nonneg k).trans hk
  have hτ1 : 1 ≤ τ := by linarith
  obtain ⟨T, hTF, hkT⟩ := exists_habTriple_of_perp F hk1 hk2
  subst hTF
  set r := π * ‖k‖ with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hrρ : r ≤ π * ρ := by
    simp only [hr_def]; exact mul_le_mul_of_nonneg_left hk Real.pi_pos.le
  have hπ4 : π * ρ ≤ 4 * ρ := by nlinarith [Real.pi_le_four]
  have hrτ : r ≤ τ := by linarith
  obtain ⟨hs₁, hs₂⟩ := habSmallAt_tilde T hτ1 hrτ hr0 hsmall
  set ε' := ε * (1 + 10 * (2 * r))
  have hε' : 0 < ε' := by positivity
  obtain ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1, h2, h3, h4', h5, h6, h7, hid⟩ :=
    hsol τ r ε' T hτ1 hr0 hrτ hrρ hε' hs₁ hs₂
  have hCε : C * ε' ≤ C * (1 + 10 * (2 * (π * |ρ|))) * ε := by
    rw [abs_of_nonneg hρ0]
    have : ε' ≤ ε * (1 + 10 * (2 * (π * ρ))) := by
      simp only [ε']; nlinarith [hrρ, hε]
    nlinarith
  refine ⟨E, i1, i2, i3, T₁, T₂, f₁, f₂, L₁, L₂, B, h1.trans hCε, h2.trans hCε, h3.trans hCε,
    h4'.trans hCε, h5.trans hCε, h6.trans hCε, h7.trans hCε, fun ψ₁ ψ₂ hψ₁ hψ₂ => ?_⟩
  obtain ⟨v₁r, v₁i, v₂r, v₂i, dv₁r, dv₁i, dv₂r, dv₂i, p₁, p₂, p₃, p₄, hgap⟩ := hid ψ₁ ψ₂ hψ₁ hψ₂
  rw [habBrownGapC_eq_zero hB p₁ p₂ p₃ p₄, ← hkT] at hgap
  exact hgap.symm

/-- **AH93 capstone with the CGO model split (CONDITIONAL).** As
`haberman_w13_calderon_3D_of_density_conditional`, with `HabermanCGOModel` replaced by Brown's
identity from the data (`hBrown`, the DtN-link piece) and the data-free CGO piece `hS`. Remaining
named hypotheses: `HabermanGoodFrames` (AH81 Thm 5.3), `HabermanCGOSolutions`,
`EqualData → HabermanBrownIdentityR` and `HabermanTestDensity`. -/
theorem haberman_w13_calderon_3D_of_brown_conditional {EqualData : Prop} (hdata : EqualData)
    {γ₁ γ₂ f₁ f₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {G h : R3 → ℝ}
    (hγ₁ : ∀ x, γ₁ x = Real.exp (2 * f₁ x)) (hγ₂ : ∀ x, γ₂ x = Real.exp (2 * f₂ x))
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hw₁ : WeakGradZeroR3.HasWeakGrad f₁ a₁) (hw₂ : WeakGradZeroR3.HasWeakGrad f₂ a₂)
    (ha₁ : Integrable a₁) (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2)
    (ha₂ : Integrable a₂) (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2)
    (hGpos : ∀ x, 0 < G x)
    (hi₁ : Integrable fun x => ‖a₁ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₁ x))
    (hi₂ : Integrable fun x => ‖a₂ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₂ x))
    (hG : HabermanGoodFrames a₁ a₂) (hS : HabermanCGOSolutions a₁ a₂)
    (hBrown : EqualData → HabermanBrownIdentityR a₁ a₂)
    (hD : HabermanTestDensity a₁ a₂ G h) :
    γ₁ =ᵐ[volume] γ₂ :=
  haberman_w13_calderon_3D_of_density_conditional hdata hγ₁ hγ₂ hf₁ hf₂ hw₁ hw₂
    ha₁ ha₁' ha₂ ha₂' hGpos hi₁ hi₂ hG (fun hd => habermanCGOModel_of_brown hS (hBrown hd)) hD

end CGOReduction

end MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
