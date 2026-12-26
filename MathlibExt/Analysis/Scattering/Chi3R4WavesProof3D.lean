/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.Chi3R4Waves3D

/-!
# χ⁽³⁾ Lemma T₂ glue: the waves of the two families, proved

`wavesA : WavesAStmt`, `wavesB : WavesBStmt`, `cover : CoverStmt` (statements frozen in
`Chi3R4Waves3D`, sha 88ba26b7).
-/

@[expose] public section

noncomputable section

open Complex

namespace MathlibExt.Analysis.Scattering.Chi3R4Waves

open MathlibExt.Analysis.Scattering.Chi3Reflect3D MathlibExt.Analysis.Scattering.Chi3R4Inv
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

theorem csqrt2_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem wA_unit (u : ℝ) (hu : u ≠ 0) : ∀ L < 3, ∑ i, wA u L i ^ 2 = 1 := by
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu
  have h2 := csqrt2_sq
  intro L hL
  interval_cases L <;> simp only [wA, Fin.sum_univ_three] <;> simp <;>
    field_simp <;> ring_nf <;> simp only [I_sq, h2] <;> ring_nf

theorem wA_orth (u : ℝ) (hu : u ≠ 0) : ∀ L < 3, ∀ c < 2, ∑ i, polA u L c i * wA u L i = 0 := by
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu
  intro L hL c hc
  interval_cases L <;> interval_cases c <;>
    simp [polA, pv, peval, Chi3FamA.polT, toC, wA, Fin.sum_univ_three] <;>
    field_simp <;> ring_nf

theorem wA_perm : ∀ a ∈ Chi3FamA.asgs, a.Perm [0, 0, 1, 2] := by decide

theorem wA_sum (u : ℝ) (hu : u ≠ 0) :
    ∀ a ∈ Chi3FamA.asgs, ∀ i, (a.map fun L => wA u L i).sum = ![0, 0, ((sA u : ℝ) : ℂ)] i := by
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu
  have h2 := csqrt2_sq
  intro a ha i
  rw [((wA_perm a ha).map _).sum_eq]
  fin_cases i <;> simp [wA, sA]
  field_simp
  ring_nf
  simp only [h2]
  ring_nf

theorem wA_nsq (u : ℝ) (hu : 0 < u) (hu2 : u ≤ 1 / 2) : ∀ L < 3, nsq (wA u L) ≤ (sA u + 2) ^ 2 := by
  have hs : 0 ≤ sA u := by unfold sA; positivity
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  have hsq : sA u ^ 2 = (1 - u) ^ 4 / (2 * u ^ 2) := by
    unfold sA; rw [div_pow, mul_pow, r2]; ring
  have key : 1 / 2 + (1 + u ^ 4) / (4 * u ^ 2) ≤ (sA u + 2) ^ 2 := by
    have : (sA u + 2) ^ 2 ≥ (1 - u) ^ 4 / (2 * u ^ 2) + 4 := by nlinarith
    refine le_trans ?_ this
    have hu0 : u ≠ 0 := hu.ne'
    have e1 : 1 / 2 + (1 + u ^ 4) / (4 * u ^ 2) = (2 * u ^ 2 + 1 + u ^ 4) / (4 * u ^ 2) := by
      field_simp; ring
    have e2 : (1 - u) ^ 4 / (2 * u ^ 2) + 4 = (2 * (1 - u) ^ 4 + 16 * u ^ 2) / (4 * u ^ 2) := by
      field_simp; ring
    rw [e1, e2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg (1 - 4 * u), mul_pos hu hu, mul_pos (mul_pos hu hu) hu]
  intro L hL
  have ea : (1 : ℂ) - (u : ℂ) ^ 2 = ((1 - u ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have eb : (1 : ℂ) + (u : ℂ) ^ 2 = ((1 + u ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have ra : |√2| = √2 := abs_of_pos r0
  have hu0 : u ≠ 0 := hu.ne'
  have big : (√2 / 4 * |1 - u ^ 2| / |u|) ^ 2 + (√2 / 2) ^ 2 + (√2 / 4 * |1 + u ^ 2| / |u|) ^ 2 =
      1 / 2 + (1 + u ^ 4) / (4 * u ^ 2) := by
    simp only [div_pow, mul_pow, sq_abs, r2]
    field_simp; ring
  interval_cases L <;> simp only [nsq, wA, Fin.sum_univ_three] <;> simp [Complex.norm_real]
  · rw [ra, div_pow, r2]; nlinarith
  all_goals
    rw [ea, eb, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ra, big]
    exact key

theorem wB_unit (v : ℝ) : ∀ L < 4, ∑ i, wB v L i ^ 2 = 1 := by
  have hv : (1 : ℂ) + (v : ℂ) ^ 2 ≠ 0 := by
    rw [show (1 : ℂ) + (v : ℂ) ^ 2 = ((1 + v ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.2 (by positivity)
  have h2 := csqrt2_sq
  have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  intro L hL
  interval_cases L <;> simp only [wB, Fin.sum_univ_three] <;> simp <;>
    field_simp <;> ring_nf <;> simp only [h2]

theorem wB_orth (v : ℝ) : ∀ L < 4, ∀ c < 2, ∑ i, polB v L c i * wB v L i = 0 := by
  have hv : (1 : ℂ) + (v : ℂ) ^ 2 ≠ 0 := by
    rw [show (1 : ℂ) + (v : ℂ) ^ 2 = ((1 + v ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.2 (by positivity)
  intro L hL c hc
  interval_cases L <;> interval_cases c <;>
    simp [polB, pv, peval, Chi3FamB.polT, toC, wB, Fin.sum_univ_three] <;>
    field_simp <;> ring_nf

theorem wB_perm : ∀ a ∈ Chi3FamB.asgs, a.Perm [0, 1, 2, 3] := by decide

theorem wB_sum (v : ℝ) :
    ∀ a ∈ Chi3FamB.asgs, ∀ i, (a.map fun L => wB v L i).sum = ![0, 0, ((sB v : ℝ) : ℂ)] i := by
  have hv : (1 : ℂ) + (v : ℂ) ^ 2 ≠ 0 := by
    rw [show (1 : ℂ) + (v : ℂ) ^ 2 = ((1 + v ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_ne_zero.2 (by positivity)
  intro a ha i
  rw [((wB_perm a ha).map _).sum_eq]
  fin_cases i <;> simp [wB, sB] <;> field_simp <;> ring_nf

theorem wB_nsq (v : ℝ) (hv : 0 ≤ v) : ∀ L < 4, nsq (wB v L) ≤ (sB v + 2) ^ 2 := by
  have hs : 0 ≤ sB v := by unfold sB; positivity
  have hv1 : 0 < 1 + v ^ 2 := by positivity
  have h1 : ∀ L < 4, nsq (wB v L) = 1 := by
    intro L hL
    interval_cases L <;> simp only [nsq, wB, Fin.sum_univ_three] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero]
    · field_simp; ring
    · field_simp; ring
    all_goals
      simp only [neg_sq, div_pow, one_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      norm_num
  intro L hL
  rw [h1 L hL]; nlinarith

theorem sA_half : sA (1 / 2) = √2 / 4 := by
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  unfold sA
  field_simp
  nlinarith

theorem sA_ge (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : 1 / (4 * √2 * ε) ≤ sA ε := by
  have r0 : 0 < √2 := by positivity
  unfold sA
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : 0 ≤ 4 * (1 - ε) ^ 2 - 1 := by nlinarith
  nlinarith [mul_nonneg h4 (mul_pos r0 h0).le]

theorem continuousOn_sA : ContinuousOn sA (Set.Ioi 0) := by
  unfold sA
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_
  have : 0 < u := hu
  positivity

theorem coverA (s : ℝ) (hs : √2 / 4 ≤ s) : ∃ u : ℝ, 0 < u ∧ u ≤ 1 / 2 ∧ sA u = s := by
  have r0 : 0 < √2 := by positivity
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  set ε := 1 / (4 * √2 * s + 2) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [mul_pos r0 hs0])
  have hge : s ≤ sA ε := by
    refine le_trans ?_ (sA_ge ε hε0 hε1)
    rw [hε, le_div_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_pos r0 hs0]
  have hc : ContinuousOn sA (Set.Icc ε (1 / 2)) :=
    continuousOn_sA.mono fun u hu => lt_of_lt_of_le hε0 hu.1
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' hε1 hc ⟨by rw [sA_half]; exact hs, hge⟩
  exact ⟨u, lt_of_lt_of_le hε0 hu.1, hu.2, hu'⟩

theorem coverB (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 8 / 5) : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 / 2 ∧ sB v = s := by
  have hc : ContinuousOn sB (Set.Icc 0 (1 / 2)) := by
    unfold sB
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun v _ => by positivity
  obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hc
    ⟨by norm_num [sB]; exact hs, by norm_num [sB]; linarith⟩
  exact ⟨v, hv.1, hv.2, hv'⟩

/-- **Family A, proved.** -/
theorem wavesA : WavesAStmt := fun u hu hu2 =>
  ⟨wA_unit u hu.ne', wA_orth u hu.ne', wA_sum u hu.ne', wA_nsq u hu hu2⟩

/-- **Family B, proved.** -/
theorem wavesB : WavesBStmt := fun v hv _ => ⟨wB_unit v, wB_orth v, wB_sum v, wB_nsq v hv⟩

/-- **Cover, proved.** -/
theorem cover : CoverStmt := ⟨coverA, coverB⟩

end MathlibExt.Analysis.Scattering.Chi3R4Waves
