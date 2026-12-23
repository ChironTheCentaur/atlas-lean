/-
Copyright (c) 2026 atlas-lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma51HabT3D
public import MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

/-!
# Haberman's (22)–(23) for the gradient term of `q_a` (AH81, Q4)

The gradient part `∫ ∇(u v) · g` of `habPotForm g (u v)` (`HabermanW13Calderon3D.lean`), bounded by
Lemma 4.2 (`habLemma42`) with the hypothesis `S` supplied by Lemma 5.1:

* inside the window `m ≤ 4(k+1)` by `habA` (`HabermanLemma51HabT3D.lean`), whose cube is
  summable in the `τ`-averaged form of (23) (`habA_23`);
* outside it by the small-`ν` tail `habNuTail` (`habT_tail_le`), which needs `g = 0` outside a
  ball and is geometric in `k`.

`habGradPart`: for `0 < β < 17/24` there is `K < ∞` such that for every frame `F` and every
measurable `g ∈ L³` vanishing outside a ball there is a jointly measurable `A_k(τ, U)` with

  `|∫ ∇(uv)·g|² ≤ (A_k(τ, U) + K ‖g‖₃²) · X_{τ,UF}(u) · X_{τ,-UF}(v)` on block `k`, and
  `∑_k (k+1)⁻¹ 2^{-k} ∫_{2^k}^{2^{k+1}} ∫ A_k(τ, U)^{3/2} dρ dτ < ∞`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set
open scoped ENNReal SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem enn_add_le_two_mul_max (a b : ℝ≥0∞) : a + b ≤ 2 * max a b := by
  rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)

theorem enn_max_pow_le (a b : ℝ≥0∞) (n : ℕ) : max a b ^ n ≤ a ^ n + b ^ n := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

/-- `(a + b)ⁿ ≤ 2ⁿ (aⁿ + bⁿ)` in `ℝ≥0∞`. -/
theorem enn_add_pow_le (a b : ℝ≥0∞) (n : ℕ) : (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) :=
  calc (a + b) ^ n ≤ (2 * max a b) ^ n := pow_le_pow_left₀ bot_le (enn_add_le_two_mul_max a b) n
    _ = 2 ^ n * max a b ^ n := mul_pow _ _ _
    _ ≤ _ := mul_le_mul' le_rfl (enn_max_pow_le a b n)

theorem enn_rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **Lemma 4.2's gradient term, (22)–(23) form** (see the module docstring). -/
theorem habGradPart {β : ℝ} (hβ0 : 0 < β) (hβ : β < 17 / 24) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (F : HabFrame) {g : R3 → R3}, Measurable g →
      eLpNorm g 3 volume ≠ ⊤ → ∀ {R : ℝ}, (∀ x, R < ‖x‖ → g x = 0) →
      ∃ A : ℕ → ℝ → Rot → ℝ≥0∞, (∀ k, Measurable (Function.uncurry (A k))) ∧
        (∀ (k : ℕ) (τ : ℝ), τ ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k) → ∀ (U : Rot) (u v : 𝓢(R3, ℂ)),
          ‖∫ x, fderiv ℝ (fun y => u y * v y) x (g x)‖ₑ ^ 2 ≤
            (A k τ U + K * eLpNorm g 3 volume ^ 2) *
              (habX τ (F.map (rotU U)) (1 / 2) u * habX τ (F.map (rotU U)).neg (1 / 2) v)) ∧
        ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * ((ENNReal.ofReal (2 ^ k))⁻¹ *
          ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, A k τ U ^ (3 / 2 : ℝ) ∂rotRho) ≠ ⊤ := by
  obtain ⟨C, hC, h42⟩ := habLemma42 hβ
  refine ⟨4 * C ^ 2, by finiteness, ?_⟩
  intro F g hg hg3 R hR
  set R' := max R 0
  have hR' : ∀ x, R' < ‖x‖ → g x = 0 := fun x hx => hR x (lt_of_le_of_lt (le_max_left _ _) hx)
  set T : ℕ → ℝ≥0∞ := habNuTail R' g
  set S : ℕ → ℝ → Rot → ℝ≥0∞ := fun k τ U => habA β F g k τ U + T k
  have hSm : ∀ k, Measurable (Function.uncurry (S k)) := fun k =>
    (measurable_habA β F hg hg3 k).add_const _
  refine ⟨fun k τ U => 4 * C ^ 2 * S k τ U ^ 2, fun k => ((hSm k).pow_const 2).const_mul _,
    ?_, ?_⟩
  · intro k τ hτ U u v
    have hτ1 : 1 ≤ τ := le_trans (one_le_pow₀ (by norm_num)) hτ.1
    have hτ0 : 0 < τ := by linarith
    set G := F.map (rotU U)
    have hFG : IsNegFrame G G.neg := ⟨rfl, rfl⟩
    have hS : ∀ k' m j, ENNReal.ofReal ((habLam τ k' / τ) ^ β *
        max 1 ((habLam τ k' / habLev τ m) ^ (1 / 3 : ℝ))) *
        eLpNorm (habT τ G k' m j (fun x => ((g x j : ℝ) : ℂ))) 3 volume ≤ S k τ U := by
      intro k' m j
      rw [← habW_eq hτ0 β k' m]
      by_cases hm : m ≤ habWin k
      · refine le_trans ?_ le_self_add
        calc _ = (if m ≤ habWin k then ENNReal.ofReal (habW β k' m) else 0) *
              eLpNorm (habT (max τ 1) G k' m j (fun x => ((g x j : ℝ) : ℂ))) 3 volume := by
              simp only [hm, ↓reduceIte, max_eq_left hτ1]
          _ ≤ habA β F g k τ U := le_iSup_of_le k' (le_iSup_of_le m (le_iSup_of_le j le_rfl))
      · exact le_trans (habT_tail_le hβ0.le G hg (le_max_right R 0) hR' (not_le.1 hm) hτ1
          hτ.2 j) le_add_self
    have h := h42 hτ0 hFG hg hg3 u v (S k τ U) hS
    calc ‖∫ x, fderiv ℝ (fun y => u y * v y) x (g x)‖ₑ ^ 2
        ≤ (C * (S k τ U + eLpNorm g 3 volume) * habX τ G (1 / 2) u ^ (1 / 2 : ℝ) *
            habX τ G.neg (1 / 2) v ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ bot_le h 2
      _ = C ^ 2 * (S k τ U + eLpNorm g 3 volume) ^ 2 *
            (habX τ G (1 / 2) u * habX τ G.neg (1 / 2) v) := by
          rw [mul_pow, mul_pow, mul_pow, enn_rpow_half_sq, enn_rpow_half_sq, mul_assoc]
      _ ≤ C ^ 2 * (2 ^ 2 * (S k τ U ^ 2 + eLpNorm g 3 volume ^ 2)) *
            (habX τ G (1 / 2) u * habX τ G.neg (1 / 2) v) := by
          gcongr; exact enn_add_pow_le _ _ 2
      _ = (4 * C ^ 2 * S k τ U ^ 2 + 4 * C ^ 2 * eLpNorm g 3 volume ^ 2) *
            (habX τ G (1 / 2) u * habX τ G.neg (1 / 2) v) := by ring
  · -- (23) with `p = 3/2`
    have hA3 := lintegral_norm_three_ne_top hg hg3
    set c : ℝ≥0∞ := (4 * C ^ 2) ^ (3 / 2 : ℝ) * 2 ^ 3
    have hc : c ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by finiteness)) (by norm_num)
    set Tc := habNuTailC R' g
    have hTc : Tc ≠ ⊤ := habNuTailC_ne_top hA3
    have hT3 : ∀ k, T k ^ (3 : ℝ) = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * Tc := fun k => by
      simp only [T, habNuTail, ← ENNReal.rpow_mul]
      rw [show (1 / 3 : ℝ) * 3 = 1 by norm_num, ENNReal.rpow_one]
    have n3 : ∀ x : ℝ≥0∞, x ^ (3 : ℝ) = x ^ 3 := fun x => by
      exact_mod_cast ENNReal.rpow_natCast x 3
    have hpt : ∀ k τ U, (4 * C ^ 2 * S k τ U ^ 2) ^ (3 / 2 : ℝ) ≤
        c * habA β F g k τ U ^ (3 : ℝ) + c * (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * Tc) := by
      intro k τ U
      have e : (S k τ U ^ 2) ^ (3 / 2 : ℝ) = S k τ U ^ 3 := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]; norm_num
      calc (4 * C ^ 2 * S k τ U ^ 2) ^ (3 / 2 : ℝ) = (4 * C ^ 2) ^ (3 / 2 : ℝ) * S k τ U ^ 3 := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e]
        _ ≤ (4 * C ^ 2) ^ (3 / 2 : ℝ) * (2 ^ 3 * (habA β F g k τ U ^ 3 + T k ^ 3)) :=
            mul_le_mul' le_rfl (enn_add_pow_le _ _ 3)
        _ = _ := by rw [← hT3 k, n3, n3]; simp only [c]; ring
    have hΦ : ∀ k, Measurable fun τ => ∫⁻ U, habA β F g k τ U ^ (3 : ℝ) ∂rotRho := fun k =>
      ((measurable_habA β F hg hg3 k).pow_const _).lintegral_prod_right'
    have hUm : ∀ k τ, Measurable fun U => habA β F g k τ U ^ (3 : ℝ) := fun k τ =>
      ((measurable_habA β F hg hg3 k).comp (measurable_const.prodMk measurable_id)).pow_const _
    have hblock : ∀ k : ℕ, (ENNReal.ofReal (2 ^ k))⁻¹ *
        ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, (4 * C ^ 2 * S k τ U ^ 2) ^ (3 / 2 : ℝ)
          ∂rotRho ≤
        c * ((ENNReal.ofReal (2 ^ k))⁻¹ *
          ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, habA β F g k τ U ^ (3 : ℝ) ∂rotRho) +
        c * (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * Tc) := by
      intro k
      set t := c * (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * Tc)
      have h2 : ENNReal.ofReal (2 ^ k) ≠ 0 := by simp
      calc _ ≤ (ENNReal.ofReal (2 ^ k))⁻¹ * ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k),
            (c * ∫⁻ U, habA β F g k τ U ^ (3 : ℝ) ∂rotRho + t) := by
            gcongr with τ
            calc _ ≤ ∫⁻ U, (c * habA β F g k τ U ^ (3 : ℝ) + t) ∂rotRho :=
                  lintegral_mono fun U => hpt k τ U
              _ = _ := by
                  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (hUm k τ),
                    lintegral_const, measure_univ, mul_one]
        _ = c * ((ENNReal.ofReal (2 ^ k))⁻¹ *
              ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, habA β F g k τ U ^ (3 : ℝ) ∂rotRho) +
              t := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (hΦ k),
              setLIntegral_const, Real.volume_Icc, show 2 * 2 ^ k - (2 : ℝ) ^ k = 2 ^ k by ring,
              mul_add]
            congr 1
            · ring
            · rw [mul_comm t, ← mul_assoc, ENNReal.inv_mul_cancel h2 ENNReal.ofReal_ne_top,
                one_mul]
    have hsumA := habA_23 hβ0 F hg hg3
    have hgeo : ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≠ ⊤ := by
      have e : ∀ k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) = (2⁻¹ : ℝ≥0∞) ^ k := fun k => by
        rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp
      simp_rw [e, ENNReal.tsum_geometric]
      exact ENNReal.inv_ne_top.2 (by simp)
    refine ne_top_of_le_ne_top (b := c * (3 * habSumConst β * ∫⁻ x, ‖g x‖ₑ ^ 3) +
      c * ((∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) * Tc)) ?_ ?_
    · have := habSumConst_ne_top (β := β) hβ0
      finiteness
    calc _ ≤ ∑' k : ℕ, (c * (((k : ℝ≥0∞) + 1)⁻¹ * ((ENNReal.ofReal (2 ^ k))⁻¹ *
            ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, habA β F g k τ U ^ (3 : ℝ) ∂rotRho)) +
            c * (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * Tc)) := by
          refine tsum_le_tsum fun k => ?_
          calc _ ≤ ((k : ℝ≥0∞) + 1)⁻¹ * (c * ((ENNReal.ofReal (2 ^ k))⁻¹ *
                ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, habA β F g k τ U ^ (3 : ℝ)
                  ∂rotRho) + c * (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * Tc)) :=
                mul_le_mul' le_rfl (hblock k)
            _ ≤ _ := by
                rw [mul_add, ← mul_assoc, mul_comm _ c, mul_assoc]
                refine add_le_add le_rfl ?_
                calc _ ≤ 1 * (c * (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * Tc)) :=
                      mul_le_mul' (ENNReal.inv_le_one.2 le_add_self) le_rfl
                  _ = _ := one_mul _
      _ = c * ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * ((ENNReal.ofReal (2 ^ k))⁻¹ *
            ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, habA β F g k τ U ^ (3 : ℝ) ∂rotRho) +
            c * ((∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) * Tc) := by
          rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_right]
      _ ≤ _ := by gcongr

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
