/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.LaplaceMeanValue
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Harnack's inequality for harmonic functions

Proves Harnack's inequality for nonnegative harmonic functions on a connected open set `V`
compactly contained in an open domain `U`: there is a constant `C > 0`, depending only on `U`,
`V`, and `E`, such that every nonnegative harmonic function `u` on `U` satisfies `u x ≤ C * u y`
for all `x, y ∈ V`.

## Proof outline
1. Compactness of `closure V ⊆ U` provides a uniform radius `r > 0` such that
   `closedBall z (4 * r) ⊆ U` for every `z ∈ closure V`.
2. For `x, y ∈ V` with `dist x y < r`, the inclusion `closedBall x r ⊆ closedBall y (2 * r)`,
   nonnegativity of `u`, the ball mean-value property
   (`harmonicOnNhd_iff_forall_average_closedBall`), and Lebesgue volume scaling
   (`Measure.addHaar_real_closedBall'`) give `u x ≤ 2 ^ finrank ℝ E * u y`.
3. Covering `closure V` by finitely many balls of radius `r / 2` and using connectedness of `V`,
   any two nonempty cover elements `V ∩ ball c (r / 2)` are connected by a chain of overlapping
   balls of length at most the cover size `N`. Chaining the local Harnack inequality yields
   `u x ≤ (4 ^ finrank ℝ E) ^ (N + 1) * u y` for all `x, y ∈ V`.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.LaplaceMeanValueWanted

open InnerProductSpace Metric MeasureTheory Set

/-- Reachability in `k` adjacency steps inside a finite vertex set `I`. -/
private def BallChain {α : Type*} (I : Finset α) (adj : α → α → Prop) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ c ∈ I, BallChain I adj k a c ∧ adj c b

private lemma ballChain_to_walk {α : Type*} {I : Finset α} {adj : α → α → Prop} :
    ∀ {k : ℕ} {a b : α}, BallChain I adj k a b → a ∈ I → b ∈ I →
      ∃ w : ℕ → α, w 0 = a ∧ w k = b ∧ (∀ i ≤ k, w i ∈ I) ∧ ∀ i < k, adj (w i) (w (i + 1))
  | 0, a, b, h, ha, _ => by
      subst h
      exact ⟨fun _ => a, rfl, rfl, fun _ _ => ha, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, a, b, ⟨c, hcI, hprev, hadj⟩, ha, hb => by
      obtain ⟨w, hw0, hwk, hwI, hwa⟩ := ballChain_to_walk hprev ha hcI
      refine ⟨fun i => if i ≤ k then w i else b, by simp [hw0], by simp, ?_, ?_⟩
      · intro i hi
        dsimp only
        split_ifs with hle
        · exact hwI i hle
        · exact hb
      · intro i hi
        by_cases hlt : i < k
        · have h1 : i ≤ k := hlt.le
          have h2 : i + 1 ≤ k := hlt
          simp only [h1, h2, ↓reduceIte]
          exact hwa i hlt
        · have hik : i = k := by omega
          rw [hik]
          simp only [le_refl, ↓reduceIte, show ¬ k + 1 ≤ k by omega, hwk]
          exact hadj

private lemma walk_to_ballChain {α : Type*} {I : Finset α} {adj : α → α → Prop} :
    ∀ {k : ℕ} (w : ℕ → α), (∀ i < k, w i ∈ I) → (∀ i < k, adj (w i) (w (i + 1))) →
      BallChain I adj k (w 0) (w k)
  | 0, _, _, _ => rfl
  | k + 1, w, hwI, hwa =>
      ⟨w k, hwI k (Nat.lt_succ_self k),
        walk_to_ballChain w (fun i hi => hwI i (Nat.lt_succ_of_lt hi))
          (fun i hi => hwa i (Nat.lt_succ_of_lt hi)),
        hwa k (Nat.lt_succ_self k)⟩

private lemma ballChain_shorten {α : Type*} {I : Finset α} {adj : α → α → Prop} {a b : α}
    (ha : a ∈ I) (hb : b ∈ I) :
    ∀ k : ℕ, BallChain I adj k a b → ∃ m ≤ I.card, BallChain I adj m a b := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hch
      by_cases hk : k ≤ I.card
      · exact ⟨k, hk, hch⟩
      · obtain ⟨w, hw0, hwk, hwI, hwa⟩ := ballChain_to_walk hch ha hb
        let f : Fin (k + 1) → {c : α // c ∈ I} :=
          fun i => ⟨w i.1, hwI i.1 (Nat.le_of_lt_succ i.2)⟩
        have hcard : Fintype.card {c : α // c ∈ I} < Fintype.card (Fin (k + 1)) := by
          simp only [Fintype.card_coe, Fintype.card_fin]
          omega
        obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        have hweq : w i.1 = w j.1 := congrArg Subtype.val hfeq
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        obtain ⟨p, q, hpq, hqk, hwpq⟩ : ∃ p q, p < q ∧ q ≤ k ∧ w p = w q := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨i.1, j.1, hlt, Nat.le_of_lt_succ j.2, hweq⟩
          · exact ⟨j.1, i.1, hgt, Nat.le_of_lt_succ i.2, hweq.symm⟩
        let k' := k - (q - p)
        have hk'_lt : k' < k := by omega
        let w' : ℕ → α := fun t => if t ≤ p then w t else w (t + (q - p))
        have hw'0 : w' 0 = a := by simp [w', hw0]
        have hw'k : w' k' = b := by
          simp only [w']
          split_ifs with hle
          · have hpk : p = k' := by omega
            have hqk' : q = k := by omega
            rw [← hpk, hwpq, hqk', hwk]
          · have heq : k' + (q - p) = k := by omega
            rw [heq, hwk]
        have hw'I : ∀ t < k', w' t ∈ I := by
          intro t ht
          simp only [w']
          split_ifs with hle
          · exact hwI t (by omega)
          · exact hwI (t + (q - p)) (by omega)
        have hw'a : ∀ t < k', adj (w' t) (w' (t + 1)) := by
          intro t ht
          by_cases hlt : t < p
          · have h1 : t ≤ p := hlt.le
            have h2 : t + 1 ≤ p := hlt
            simp only [w', h1, h2, ↓reduceIte]
            exact hwa t (by omega)
          · by_cases heq : t = p
            · rw [heq]
              simp only [w', le_refl, ↓reduceIte, show ¬ p + 1 ≤ p by omega, hwpq]
              have hq_idx : p + 1 + (q - p) = q + 1 := by omega
              rw [hq_idx]
              exact hwa q (by omega)
            · have h1 : ¬ t ≤ p := by omega
              have h2 : ¬ t + 1 ≤ p := by omega
              simp only [w', h1, h2, ↓reduceIte]
              have hidx : t + 1 + (q - p) = t + (q - p) + 1 := by omega
              rw [hidx]
              exact hwa (t + (q - p)) (by omega)
        have hch' : BallChain I adj k' a b := by
          rw [← hw'0, ← hw'k]
          exact walk_to_ballChain w' hw'I hw'a
        exact ih k' hk'_lt hch'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Compactness of `closure V ⊆ U` provides a uniform safety radius `r > 0` with
`closedBall z (4 * r) ⊆ U` for all `z ∈ closure V`. -/
private lemma exists_uniform_ball_radius {U V : Set E} (hU : IsOpen U) (hVne : V.Nonempty)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ closure V, closedBall z (4 * r) ⊆ U := by
  classical
  have hrad : ∀ z : E, ∃ ρ : ℝ, z ∈ closure V → 0 < ρ ∧ ball z ρ ⊆ U := fun z => by
    by_cases hz : z ∈ closure V
    · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU z (hVU hz)
      exact ⟨ρ, fun _ => ⟨hρ, hsub⟩⟩
    · exact ⟨1, fun h => absurd h hz⟩
  choose ρ hρ using hrad
  obtain ⟨t_set, ht_sub, ht_fin, hcov⟩ := hVc.elim_finite_subcover_image
    (b := closure V) (c := fun z => ball z (ρ z / 2))
    (fun _ _ => isOpen_ball)
    (fun z hz => Set.mem_biUnion hz (mem_ball_self (half_pos (hρ z hz).1)))
  let t : Finset E := ht_fin.toFinset
  have ht_ne : t.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hVne
    obtain ⟨c, hc, _⟩ := Set.mem_iUnion₂.1 (hcov (subset_closure hv₀))
    exact ⟨c, ht_fin.mem_toFinset.2 hc⟩
  let S_r : Finset ℝ := t.image (fun z => ρ z / 10)
  have hSr_ne : S_r.Nonempty := ht_ne.image _
  let r : ℝ := S_r.min' hSr_ne
  have hr_pos : 0 < r := by
    have hmem := Finset.min'_mem S_r hSr_ne
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 hmem
    change 0 < S_r.min' hSr_ne
    rw [← hce]
    linarith [(hρ c (ht_sub (ht_fin.mem_toFinset.1 hc))).1]
  refine ⟨r, hr_pos, fun z hz w hw => ?_⟩
  obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.1 (hcov hz)
  have hc_fin : c ∈ t := ht_fin.mem_toFinset.2 hc
  have hr_le : r ≤ ρ c / 10 := Finset.min'_le S_r (ρ c / 10) (Finset.mem_image_of_mem _ hc_fin)
  have hwc : dist w c < ρ c := by
    have h1 : dist w z ≤ 4 * r := mem_closedBall.1 hw
    have h2 : dist z c < ρ c / 2 := mem_ball.1 hzc
    have h3 : dist w c ≤ dist w z + dist z c := dist_triangle w z c
    have hρc : 0 < ρ c := (hρ c (ht_sub hc)).1
    linarith
  exact (hρ c (ht_sub hc)).2 (mem_ball.2 hwc)

/-- Local Harnack inequality: if `u` is nonnegative harmonic on `U`, `dist x y < r`, and both
`closedBall x r` and `closedBall y (2 * r)` lie in `U`, then `u x ≤ 2 ^ finrank ℝ E * u y`. -/
private lemma local_harnack {U : Set E} (hU : IsOpen U) {u : E → ℝ} (hu : HarmonicOnNhd u U)
    (hu0 : ∀ z ∈ U, 0 ≤ u z) {r : ℝ} (hr : 0 < r) {x y : E}
    (hbx : closedBall x r ⊆ U) (hby : closedBall y (2 * r) ⊆ U) (hxy : dist x y < r) :
    u x ≤ (2 : ℝ) ^ Module.finrank ℝ E * u y := by
  have hu_c2 : ContDiffOn ℝ 2 u U := fun z hz => (hu z hz).1.contDiffWithinAt
  have hmvp := (harmonicOnNhd_iff_forall_average_closedBall hU hu_c2).1 hu
  have hx_eq : ⨍ z in closedBall x r, u z = u x := hmvp x r hr hbx
  have hy_eq : ⨍ z in closedBall y (2 * r), u z = u y := hmvp y (2 * r) (by linarith) hby
  have hsub : closedBall x r ⊆ closedBall y (2 * r) := fun z hz => by
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z x y]
  have hint_y : IntegrableOn u (closedBall y (2 * r)) volume :=
    (hu_c2.continuousOn.mono hby).integrableOn_compact (isCompact_closedBall _ _)
  have hmono : ∫ z in closedBall x r, u z ≤ ∫ z in closedBall y (2 * r), u z :=
    setIntegral_mono_set hint_y
      (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz => hu0 z (hby hz))
      (Filter.Eventually.of_forall hsub)
  have hvol_unit : 0 < volume.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume (0 : E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hvol_x : volume.real (closedBall x r) =
      r ^ Module.finrank ℝ E * volume.real (closedBall (0 : E) 1) :=
    Measure.addHaar_real_closedBall' volume x hr.le
  have hvol_y : volume.real (closedBall y (2 * r)) =
      (2 : ℝ) ^ Module.finrank ℝ E * volume.real (closedBall x r) := by
    rw [Measure.addHaar_real_closedBall' volume y (by linarith : 0 ≤ 2 * r), hvol_x, mul_pow]
    ring
  have hvol_x_pos : 0 < volume.real (closedBall x r) := by
    rw [hvol_x]; positivity
  have hvol_y_pos : 0 < volume.real (closedBall y (2 * r)) := by
    rw [hvol_y]; positivity
  rw [← hx_eq, ← hy_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol_y]
  have h1 : ((volume.real (closedBall x r))⁻¹ * ∫ z in closedBall x r, u z) ≤
      (volume.real (closedBall x r))⁻¹ * ∫ z in closedBall y (2 * r), u z :=
    mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 hvol_x_pos.le)
  refine h1.trans_eq ?_
  have h2ne : ((2 : ℝ) ^ Module.finrank ℝ E) ≠ 0 := by positivity
  field_simp [hvol_x_pos.ne', h2ne]

/-- **Harnack's inequality for harmonic functions.** Let `U` be open and let `V` be open and
connected with `closure V` compact and contained in `U`. There is a constant `C > 0`, depending
only on `V` and `U`, such that every nonnegative harmonic function `u` on `U` satisfies
`u x ≤ C u y` for all `x, y ∈ V`; equivalently `sup_V u ≤ C inf_V u`. This is Harnack's
Inequality 3.8 of M. Schmidt, *Partial Differential Equations*, lecture notes, Universität
Mannheim, HWS 2025, Chapter 3 (in its pointwise form "for all `x, y ∈ Ω′`"), and the case
`aⁱʲ = δⁱʲ` of Theorem 3 of Chapter IV.A.3 of L. C. Evans, *Entropy and Partial Differential
Equations*. -/
theorem harnack_inequality {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hVconn : IsConnected V) (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, HarmonicOnNhd u U → (∀ x ∈ U, 0 ≤ u x) →
      ∀ x ∈ V, ∀ y ∈ V, u x ≤ C * u y := by
  classical
  obtain ⟨r, hr_pos, hr_sub⟩ := exists_uniform_ball_radius hU hVconn.nonempty hVc hVU
  obtain ⟨S_set, _, hS_fin, hScov'⟩ := hVc.elim_finite_subcover_image
    (b := closure V) (c := fun c => ball c (r / 2))
    (fun _ _ => isOpen_ball)
    (fun c hc => Set.mem_biUnion hc (mem_ball_self (half_pos hr_pos)))
  let S : Finset E := hS_fin.toFinset
  have hScov : closure V ⊆ ⋃ c ∈ S, ball c (r / 2) := by
    intro z hz
    obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.1 (hScov' hz)
    exact Set.mem_biUnion (hS_fin.mem_toFinset.2 hc) hzc
  let I : Finset E := S.filter (fun c => (V ∩ ball c (r / 2)).Nonempty)
  let adj : E → E → Prop := fun a b => (V ∩ ball a (r / 2) ∩ ball b (r / 2)).Nonempty
  -- Every pair of cover centres in `I` is connected by a chain of length at most `I.card`.
  have hconn_I : ∀ a ∈ I, ∀ b ∈ I, ∃ k ≤ I.card, BallChain I adj k a b := by
    intro a ha b hb
    suffices hreach : ∃ k, BallChain I adj k a b by
      obtain ⟨k, hk⟩ := hreach
      exact ballChain_shorten ha hb k hk
    by_contra hnot
    let I_yes : Finset E := I.filter (fun c => ∃ k, BallChain I adj k a c)
    let I_no : Finset E := I.filter (fun c => ¬ ∃ k, BallChain I adj k a c)
    let A : Set E := ⋃ c ∈ I_yes, (V ∩ ball c (r / 2))
    let B : Set E := ⋃ c ∈ I_no, (V ∩ ball c (r / 2))
    have hA_open : IsOpen A := isOpen_biUnion fun _ _ => hV.inter isOpen_ball
    have hB_open : IsOpen B := isOpen_biUnion fun _ _ => hV.inter isOpen_ball
    have hV_sub : V ⊆ A ∪ B := by
      intro z hz
      obtain ⟨c, hcS, hzc⟩ := Set.mem_iUnion₂.1 (hScov (subset_closure hz))
      have hcI : c ∈ I := Finset.mem_filter.2 ⟨hcS, ⟨z, hz, hzc⟩⟩
      by_cases hrc : ∃ k, BallChain I adj k a c
      · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.2 ⟨hcI, hrc⟩) ⟨hz, hzc⟩)
      · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.2 ⟨hcI, hrc⟩) ⟨hz, hzc⟩)
    have hVA_ne : (V ∩ A).Nonempty := by
      obtain ⟨z, hzV, hza⟩ := (Finset.mem_filter.1 ha).2
      have ha_yes : a ∈ I_yes := Finset.mem_filter.2 ⟨ha, ⟨0, rfl⟩⟩
      exact ⟨z, hzV, Set.mem_biUnion ha_yes ⟨hzV, hza⟩⟩
    have hVB_ne : (V ∩ B).Nonempty := by
      obtain ⟨z, hzV, hzb⟩ := (Finset.mem_filter.1 hb).2
      have hb_no : b ∈ I_no := Finset.mem_filter.2 ⟨hb, hnot⟩
      exact ⟨z, hzV, Set.mem_biUnion hb_no ⟨hzV, hzb⟩⟩
    obtain ⟨z, _, hzA, hzB⟩ := hVconn.isPreconnected A B hA_open hB_open hV_sub hVA_ne hVB_ne
    obtain ⟨c₁, hc₁, hzV₁, hzc₁⟩ := Set.mem_iUnion₂.1 hzA
    obtain ⟨c₂, hc₂, _, hzc₂⟩ := Set.mem_iUnion₂.1 hzB
    obtain ⟨hc₁I, ⟨k, hk⟩⟩ := Finset.mem_filter.1 hc₁
    obtain ⟨_, hc₂_no⟩ := Finset.mem_filter.1 hc₂
    exact hc₂_no ⟨k + 1, c₁, hc₁I, hk, ⟨z, ⟨hzV₁, hzc₁⟩, hzc₂⟩⟩
  -- Pick one representative point `p c ∈ V ∩ ball c (r / 2)` for each `c ∈ I`.
  have hp_ex : ∀ c : E, ∃ z : E, c ∈ I → z ∈ V ∧ z ∈ ball c (r / 2) := fun c => by
    by_cases hc : c ∈ I
    · obtain ⟨z, hzV, hzc⟩ := (Finset.mem_filter.1 hc).2
      exact ⟨z, fun _ => ⟨hzV, hzc⟩⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose p hp using hp_ex
  let K : ℝ := (2 : ℝ) ^ Module.finrank ℝ E
  have hK_ge1 : 1 ≤ K := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hK_pos : 0 < K := by positivity
  refine ⟨(K ^ 2) ^ (I.card + 1), by positivity, fun u hu hu0 x hx y hy => ?_⟩
  have hstep : ∀ z₁ ∈ V, ∀ z₂ ∈ V, dist z₁ z₂ < r → u z₁ ≤ K * u z₂ := fun z₁ hz₁ z₂ hz₂ hdist =>
    local_harnack hU hu hu0 hr_pos
      ((closedBall_subset_closedBall (by linarith)).trans (hr_sub z₁ (subset_closure hz₁)))
      ((closedBall_subset_closedBall (by linarith)).trans (hr_sub z₂ (subset_closure hz₂)))
      hdist
  have hadj_bound : ∀ c₁ ∈ I, ∀ c₂ ∈ I, adj c₁ c₂ → u (p c₁) ≤ K ^ 2 * u (p c₂) := by
    intro c₁ hc₁ c₂ hc₂ ⟨z, ⟨hzV, hzc₁⟩, hzc₂⟩
    have hd1 : dist (p c₁) z < r := by
      have h1 : dist (p c₁) c₁ < r / 2 := mem_ball.1 (hp c₁ hc₁).2
      have h2 : dist c₁ z < r / 2 := by rw [dist_comm]; exact mem_ball.1 hzc₁
      linarith [dist_triangle (p c₁) c₁ z]
    have hd2 : dist z (p c₂) < r := by
      have h1 : dist z c₂ < r / 2 := mem_ball.1 hzc₂
      have h2 : dist c₂ (p c₂) < r / 2 := by rw [dist_comm]; exact mem_ball.1 (hp c₂ hc₂).2
      linarith [dist_triangle z c₂ (p c₂)]
    have h1 := hstep (p c₁) (hp c₁ hc₁).1 z hzV hd1
    have h2 := hstep z hzV (p c₂) (hp c₂ hc₂).1 hd2
    nlinarith
  have hchain_bound : ∀ k : ℕ, ∀ c₁ ∈ I, ∀ c₂ ∈ I, BallChain I adj k c₁ c₂ →
      u (p c₁) ≤ (K ^ 2) ^ k * u (p c₂) := by
    intro k
    induction k with
    | zero =>
        intro c₁ _ c₂ _ h
        subst h; simp
    | succ k ih =>
        intro c₁ hc₁ c₂ hc₂ ⟨c, hcI, hprev, hadj⟩
        have h1 := ih c₁ hc₁ c hcI hprev
        have h2 := hadj_bound c hcI c₂ hc₂ hadj
        have hpow_nn : 0 ≤ (K ^ 2) ^ k := by positivity
        calc u (p c₁) ≤ (K ^ 2) ^ k * u (p c) := h1
          _ ≤ (K ^ 2) ^ k * (K ^ 2 * u (p c₂)) := mul_le_mul_of_nonneg_left h2 hpow_nn
          _ = (K ^ 2) ^ (k + 1) * u (p c₂) := by rw [pow_succ]; ring
  obtain ⟨a, haS, hxa⟩ := Set.mem_iUnion₂.1 (hScov (subset_closure hx))
  obtain ⟨b, hbS, hyb⟩ := Set.mem_iUnion₂.1 (hScov (subset_closure hy))
  have haI : a ∈ I := Finset.mem_filter.2 ⟨haS, ⟨x, hx, hxa⟩⟩
  have hbI : b ∈ I := Finset.mem_filter.2 ⟨hbS, ⟨y, hy, hyb⟩⟩
  obtain ⟨k, hk_le, hch⟩ := hconn_I a haI b hbI
  have hdx : dist x (p a) < r := by
    have h1 : dist x a < r / 2 := mem_ball.1 hxa
    have h2 : dist a (p a) < r / 2 := by rw [dist_comm]; exact mem_ball.1 (hp a haI).2
    linarith [dist_triangle x a (p a)]
  have hdy : dist (p b) y < r := by
    have h1 : dist (p b) b < r / 2 := mem_ball.1 (hp b hbI).2
    have h2 : dist b y < r / 2 := by rw [dist_comm]; exact mem_ball.1 hyb
    linarith [dist_triangle (p b) b y]
  have h1 := hstep x hx (p a) (hp a haI).1 hdx
  have h2 := hchain_bound k a haI b hbI hch
  have h3 := hstep (p b) (hp b hbI).1 y hy hdy
  have huy_nn : 0 ≤ u y := hu0 y (hVU (subset_closure hy))
  have hK2_ge1 : 1 ≤ K ^ 2 := by nlinarith
  have hpow_le : (K ^ 2) ^ k ≤ (K ^ 2) ^ I.card := pow_le_pow_right₀ hK2_ge1 hk_le
  calc u x ≤ K * u (p a) := h1
    _ ≤ K * ((K ^ 2) ^ k * u (p b)) := mul_le_mul_of_nonneg_left h2 hK_pos.le
    _ ≤ K * ((K ^ 2) ^ k * (K * u y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hK_pos.le
    _ = K ^ 2 * (K ^ 2) ^ k * u y := by ring
    _ ≤ K ^ 2 * (K ^ 2) ^ I.card * u y := by
        gcongr
    _ = (K ^ 2) ^ (I.card + 1) * u y := by rw [pow_succ]; ring

end MathlibExt.Analysis.PDE.LaplaceMeanValueWanted
