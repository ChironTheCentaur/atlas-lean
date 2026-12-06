/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.BerksonBias
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Berkson's bias: hospital frequency theorems

Proves Berkson's (1946) selection-bias results for independent diseases with population incidences
`p_i ∈ (0, 1)` and hospital non-admission factors `t_i ∈ [0, 1]`, `t₀ ∈ (0, 1]`:

* `hospitalFrequency_lt`: among admitted persons, disease `a` is strictly less frequent given
  disease `b` than given no disease `b` whenever `a ≠ b`, `t_a < 1`, and `t_b < 1`.
* `hospitalFrequency_tables`: Berkson's Tables 7 and 9 showing spurious differences of either sign.
* `hospitalFrequency_eq_of_rate_zero`: a disease with zero selective rate (`t_c = 1`) has hospital
  frequency equal to its population incidence `p_c` in any diagnostic group defined on the other
  diseases.
* `hospitalFrequency_eq_of_equal_rates`: single-disease control groups with equal selective rates
  yield equal hospital frequencies of a third disease.

Sources: J. Berkson, "Limitations of the application of fourfold table analysis to hospital
data", Biometrics Bull. 2 (1946) 47–53; reprinted Int. J. Epidemiol. 43 (2014) 511–515.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted

open Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The population probability `∏_{i ∈ S} p_i ∏_{i ∉ S} (1 - p_i)` that the set of diseases of a
person is exactly `S`. -/
def diseaseSetProb (p : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)

/-- The admission probability `f_S = 1 - t₀ ∏_{i ∈ S} t_i` of a person whose set of diseases is
`S`. -/
def admissionProb (t₀ : ℝ) (t : ι → ℝ) (S : Finset ι) : ℝ :=
  1 - t₀ * ∏ i ∈ S, t i

/-- The hospital mass `P(diseases = S, admitted) = P(S) f_S`. -/
def hospitalMass (p : ι → ℝ) (t₀ : ℝ) (t : ι → ℝ) (S : Finset ι) : ℝ :=
  diseaseSetProb p S * admissionProb t₀ t S

/-- The frequency of disease `c` among admitted persons whose disease set satisfies `G`:
`∑_{S ∈ G, c ∈ S} P(S, admitted) / ∑_{S ∈ G} P(S, admitted)`. It is meaningful when the group has
positive admitted mass; if that mass is `0`, Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def hospitalFrequency (p : ι → ℝ) (t₀ : ℝ) (t : ι → ℝ) (G : Finset ι → Prop)
    [DecidablePred G] (c : ι) : ℝ :=
  (∑ S ∈ Finset.univ.filter (fun S => G S ∧ c ∈ S), hospitalMass p t₀ t S) /
    ∑ S ∈ Finset.univ.filter G, hospitalMass p t₀ t S

section Helpers

/-- Marginalizing `hospitalMass` over all disease sets containing `A` and disjoint from `B`. -/
private lemma sum_hospitalMass_subset_disjoint (p t : ι → ℝ) (t₀ : ℝ) {A B : Finset ι}
    (hAB : Disjoint A B) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι => A ⊆ S ∧ Disjoint S B),
        hospitalMass p t₀ t S =
      (∏ i ∈ A, p i) * (∏ i ∈ B, (1 - p i)) *
        (1 - t₀ * (∏ i ∈ A, t i) * ∏ i ∈ (A ∪ B)ᶜ, (1 - p i + p i * t i)) := by
  let R : Finset ι := (A ∪ B)ᶜ
  have hbij :
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => A ⊆ S ∧ Disjoint S B),
          hospitalMass p t₀ t S =
        ∑ U ∈ R.powerset, hospitalMass p t₀ t (A ∪ U) := by
    symm
    refine Finset.sum_bij (fun U _ => A ∪ U) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro U hU
      have hUR : U ⊆ R := Finset.mem_powerset.mp hU
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.subset_union_left, Finset.disjoint_union_left.mpr ⟨hAB, ?_⟩⟩
      exact Finset.disjoint_left.mpr fun x hxU hxB =>
        (Finset.mem_compl.mp (hUR hxU)) (Finset.mem_union_right A hxB)
    · intro U₁ hU₁ U₂ hU₂ heq
      have hU₁R : U₁ ⊆ R := Finset.mem_powerset.mp hU₁
      have hU₂R : U₂ ⊆ R := Finset.mem_powerset.mp hU₂
      ext x
      constructor
      · intro hx
        have hxA : x ∉ A := fun h =>
          (Finset.mem_compl.mp (hU₁R hx)) (Finset.mem_union_left B h)
        have hx2 : x ∈ A ∪ U₂ := heq ▸ Finset.mem_union_right A hx
        exact (Finset.mem_union.mp hx2).resolve_left hxA
      · intro hx
        have hxA : x ∉ A := fun h =>
          (Finset.mem_compl.mp (hU₂R hx)) (Finset.mem_union_left B h)
        have hx1 : x ∈ A ∪ U₁ := heq.symm ▸ Finset.mem_union_right A hx
        exact (Finset.mem_union.mp hx1).resolve_left hxA
    · intro S hS
      obtain ⟨_, hAS, hSB⟩ := Finset.mem_filter.mp hS
      refine ⟨S \ A, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hAS⟩
      intro x hx
      obtain ⟨hxS, hxA⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_compl.mpr fun hxAB => ?_
      rcases Finset.mem_union.mp hxAB with hA | hB
      · exact hxA hA
      · exact Finset.disjoint_left.mp hSB hxS hB
  rw [hbij]
  have hterm : ∀ U ∈ R.powerset,
      hospitalMass p t₀ t (A ∪ U) =
        (∏ i ∈ A, p i) * (∏ i ∈ B, (1 - p i)) *
          ((∏ i ∈ U, p i) * (∏ i ∈ R \ U, (1 - p i)) -
            (t₀ * ∏ i ∈ A, t i) * ((∏ i ∈ U, (p i * t i)) * (∏ i ∈ R \ U, (1 - p i)))) := by
    intro U hU
    have hUR : U ⊆ R := Finset.mem_powerset.mp hU
    have hAU : Disjoint A U := Finset.disjoint_right.mpr fun x hxU hxA =>
      (Finset.mem_compl.mp (hUR hxU)) (Finset.mem_union_left B hxA)
    have hcompl : (A ∪ U)ᶜ = B ∪ (R \ U) := by
      ext x
      simp only [R, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, not_or]
      constructor
      · rintro ⟨hxA, hxU⟩
        by_cases hxB : x ∈ B
        · exact Or.inl hxB
        · exact Or.inr ⟨⟨hxA, hxB⟩, hxU⟩
      · rintro (hxB | ⟨⟨hxA, _⟩, hxU⟩)
        · exact ⟨Finset.disjoint_right.mp hAB hxB, fun hxU =>
            (Finset.mem_compl.mp (hUR hxU)) (Finset.mem_union_right A hxB)⟩
        · exact ⟨hxA, hxU⟩
    have hBRU : Disjoint B (R \ U) := Finset.disjoint_left.mpr fun x hxB hxRU =>
      (Finset.mem_compl.mp (Finset.mem_sdiff.mp hxRU).1) (Finset.mem_union_right A hxB)
    unfold hospitalMass diseaseSetProb admissionProb
    rw [Finset.prod_union hAU, hcompl, Finset.prod_union hBRU, Finset.prod_union hAU,
      Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum1 : ∑ U ∈ R.powerset, (∏ i ∈ U, p i) * (∏ i ∈ R \ U, (1 - p i)) = 1 := by
    rw [← Finset.prod_add]
    exact Finset.prod_eq_one fun i _ => by ring
  have hsum2 : ∑ U ∈ R.powerset, (∏ i ∈ U, (p i * t i)) * (∏ i ∈ R \ U, (1 - p i)) =
      ∏ i ∈ R, (1 - p i + p i * t i) := by
    rw [← Finset.prod_add]
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [hsum1, hsum2]

private lemma prod_pos_of_pos {α : Type*} {f : α → ℝ} (S : Finset α)
    (hf : ∀ i ∈ S, 0 < f i) : 0 < ∏ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_pos (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma prod_nonneg_of_nonneg {α : Type*} {f : α → ℝ} (S : Finset α)
    (h0 : ∀ i ∈ S, 0 ≤ f i) : 0 ≤ ∏ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (h0 a (Finset.mem_insert_self a s))
      (ih fun i hi => h0 i (Finset.mem_insert_of_mem hi))

private lemma prod_le_one_of_bounds {α : Type*} {f : α → ℝ} (S : Finset α)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, f i ≤ 1) : ∏ i ∈ S, f i ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs1 : ∏ i ∈ s, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      prod_nonneg_of_nonneg s fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_compl_factor_pos {α : Type*} (p t : α → ℝ) (hp0 : ∀ i, 0 < p i)
    (hp1 : ∀ i, p i < 1) (ht0 : ∀ i, 0 ≤ t i) (S : Finset α) :
    0 < ∏ i ∈ S, (1 - p i + p i * t i) :=
  prod_pos_of_pos S fun i _ => by
    have h1 : 0 < 1 - p i := sub_pos.mpr (hp1 i)
    have h2 : 0 ≤ p i * t i := mul_nonneg (hp0 i).le (ht0 i)
    linarith

private lemma prod_compl_factor_le_one {α : Type*} (p t : α → ℝ) (hp0 : ∀ i, 0 < p i)
    (hp1 : ∀ i, p i < 1) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) (S : Finset α) :
    ∏ i ∈ S, (1 - p i + p i * t i) ≤ 1 :=
  prod_le_one_of_bounds S (fun i _ => by nlinarith [hp0 i, hp1 i, ht0 i])
    (fun i _ => by nlinarith [hp0 i, ht1 i])

end Helpers

/-- **Berkson's inequality** (Berkson 1946). Under the independent population disease law
(`diseaseSetProb`), let the diseases occur independently with incidences `p_i ∈ (0, 1)` and
probabilities `t_i ∈ [0, 1]` of not triggering admission, let `t₀ ∈ (0, 1]`, and let `a ≠ b` be
two diseases with `t_a < 1` and `t_b < 1` (each raises the admission probability). Then among
admitted persons, disease `a` is strictly less frequent among those with disease `b` than among
those without it: `hospitalFrequency (b ∈ S) a < hospitalFrequency (b ∉ S) a`.

Source: Berkson (1946); derived from his selection model. -/
public theorem hospitalFrequency_lt (p t : ι → ℝ) (t₀ : ℝ) (hp0 : ∀ i, 0 < p i)
    (hp1 : ∀ i, p i < 1) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1) (ht₀ : 0 < t₀)
    (ht₀' : t₀ ≤ 1) (a b : ι) (hab : a ≠ b) (ha : t a < 1) (hb : t b < 1) :
    hospitalFrequency p t₀ t (fun S => b ∈ S) a < hospitalFrequency p t₀ t (fun S => b ∉ S) a := by
  let Q : ℝ := ∏ i ∈ ({a, b} : Finset ι)ᶜ, (1 - p i + p i * t i)
  have hQ_pos : 0 < Q := prod_compl_factor_pos p t hp0 hp1 ht0 _
  have hQ_le : Q ≤ 1 := prod_compl_factor_le_one p t hp0 hp1 ht0 ht1 _
  let q : ℝ := t₀ * Q
  have hq_pos : 0 < q := mul_pos ht₀ hQ_pos
  have hq_le : q ≤ 1 := by nlinarith
  have hcompl_b : ({b} : Finset ι)ᶜ = insert a ({a, b} : Finset ι)ᶜ := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_insert, not_or]
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · simp [hxa]
  have ha_not_mem : a ∉ ({a, b} : Finset ι)ᶜ := by simp
  have hQ_b : ∏ i ∈ ({b} : Finset ι)ᶜ, (1 - p i + p i * t i) = (1 - p a + p a * t a) * Q := by
    rw [hcompl_b, Finset.prod_insert ha_not_mem]
  have hf1 : Finset.univ.filter (fun S : Finset ι => b ∈ S ∧ a ∈ S) =
      Finset.univ.filter (fun S : Finset ι => ({a, b} : Finset ι) ⊆ S ∧ Disjoint S ∅) := by
    ext S; simp [Finset.insert_subset_iff, and_comm]
  have hf2 : Finset.univ.filter (fun S : Finset ι => b ∈ S) =
      Finset.univ.filter (fun S : Finset ι => ({b} : Finset ι) ⊆ S ∧ Disjoint S ∅) := by
    ext S; simp
  have hf3 : Finset.univ.filter (fun S : Finset ι => b ∉ S ∧ a ∈ S) =
      Finset.univ.filter (fun S : Finset ι => ({a} : Finset ι) ⊆ S ∧ Disjoint S {b}) := by
    ext S; simp [and_comm]
  have hf4 : Finset.univ.filter (fun S : Finset ι => b ∉ S) =
      Finset.univ.filter (fun S : Finset ι => (∅ : Finset ι) ⊆ S ∧ Disjoint S {b}) := by
    ext S; simp
  have hnum1 : ∑ S ∈ Finset.univ.filter (fun S => b ∈ S ∧ a ∈ S), hospitalMass p t₀ t S =
      p a * p b * (1 - q * t a * t b) := by
    rw [hf1, sum_hospitalMass_subset_disjoint p t t₀ (Finset.disjoint_empty_right _)]
    simp only [Finset.prod_pair hab, Finset.prod_empty, Finset.union_empty, mul_one]
    dsimp only [q, Q]; ring
  have hden1 : ∑ S ∈ Finset.univ.filter (fun S => b ∈ S), hospitalMass p t₀ t S =
      p b * (1 - q * t b * (1 - p a + p a * t a)) := by
    rw [hf2, sum_hospitalMass_subset_disjoint p t t₀ (Finset.disjoint_empty_right _)]
    simp only [Finset.prod_singleton, Finset.prod_empty, Finset.union_empty, mul_one, hQ_b]
    dsimp only [q]; ring
  have hnum2 : ∑ S ∈ Finset.univ.filter (fun S => b ∉ S ∧ a ∈ S), hospitalMass p t₀ t S =
      p a * (1 - p b) * (1 - q * t a) := by
    have hdisj : Disjoint ({a} : Finset ι) {b} := Finset.disjoint_singleton.mpr hab
    rw [hf3, sum_hospitalMass_subset_disjoint p t t₀ hdisj]
    have hunion : ({a} : Finset ι) ∪ {b} = {a, b} := rfl
    simp only [Finset.prod_singleton, hunion]
    dsimp only [q, Q]; ring
  have hden2 : ∑ S ∈ Finset.univ.filter (fun S => b ∉ S), hospitalMass p t₀ t S =
      (1 - p b) * (1 - q * (1 - p a + p a * t a)) := by
    rw [hf4, sum_hospitalMass_subset_disjoint p t t₀ (Finset.disjoint_empty_left _)]
    simp only [Finset.prod_empty, Finset.prod_singleton, Finset.empty_union, one_mul, hQ_b]
    dsimp only [q]; ring
  unfold hospitalFrequency
  rw [hnum1, hden1, hnum2, hden2]
  have hpb_ne : p b ≠ 0 := (hp0 b).ne'
  have h1pb_ne : 1 - p b ≠ 0 := (sub_pos.mpr (hp1 b)).ne'
  have hu_le : 1 - p a + p a * t a ≤ 1 := by nlinarith [hp0 a, ha]
  have hu_lt : 1 - p a + p a * t a < 1 := by nlinarith [hp0 a, ha]
  have hu_pos : 0 < 1 - p a + p a * t a := by nlinarith [hp0 a, hp1 a, ht0 a]
  have hd1_pos : 0 < 1 - q * t b * (1 - p a + p a * t a) := by
    have h1 : q * t b ≤ t b := by nlinarith [ht0 b]
    have h2 : q * t b * (1 - p a + p a * t a) ≤ q * t b := by
      nlinarith [mul_nonneg hq_pos.le (ht0 b)]
    linarith
  have hd2_pos : 0 < 1 - q * (1 - p a + p a * t a) := by nlinarith
  have hL : p a * p b * (1 - q * t a * t b) / (p b * (1 - q * t b * (1 - p a + p a * t a))) =
      p a * (1 - q * t a * t b) / (1 - q * t b * (1 - p a + p a * t a)) := by
    rw [show p a * p b * (1 - q * t a * t b) = p b * (p a * (1 - q * t a * t b)) by ring,
      mul_div_mul_left _ _ hpb_ne]
  have hR : p a * (1 - p b) * (1 - q * t a) / ((1 - p b) * (1 - q * (1 - p a + p a * t a))) =
      p a * (1 - q * t a) / (1 - q * (1 - p a + p a * t a)) := by
    rw [show p a * (1 - p b) * (1 - q * t a) = (1 - p b) * (p a * (1 - q * t a)) by ring,
      mul_div_mul_left _ _ h1pb_ne]
  rw [hL, hR, div_lt_div_iff₀ hd1_pos hd2_pos]
  have hdiff :
      p a * (1 - q * t a) * (1 - q * t b * (1 - p a + p a * t a)) -
        p a * (1 - q * t a * t b) * (1 - q * (1 - p a + p a * t a)) =
      p a * (1 - p a) * q * (1 - t a) * (1 - t b) := by ring
  have hpos_diff : 0 < p a * (1 - p a) * q * (1 - t a) * (1 - t b) :=
    mul_pos (mul_pos (mul_pos (mul_pos (hp0 a) (sub_pos.mpr (hp1 a))) hq_pos)
      (sub_pos.mpr ha)) (sub_pos.mpr hb)
  linarith

/-- **The spurious difference can have either sign** (Berkson 1946, Tables 7 and 9). Take three
diseases, cholecystitis `0`, diabetes `1` and refractive errors `2`, with incidences
`p = (0.03, 0.01, 0.1)` and `t₀ = 1`. Compare the frequency of cholecystitis among admitted
diabetics with its frequency among admitted persons with refractive errors and no diabetes.
With equal selective rates `s = (0.05, 0.05, 0.05)` it is lower among the diabetics (Table 7:
about 5.45% against 5.69%). With `s = (0.15, 0.05, 0.20)` it is higher (Table 9: about 8.55%
against 4.72%). In the population the frequency is 3% in both groups.

Source: Berkson (1946), Tables 5, 7 and 9. -/
public theorem hospitalFrequency_tables :
    hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 1 ∈ S) 0 <
        hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 2 ∈ S ∧ 1 ∉ S) 0 ∧
      hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 2 ∈ S ∧ 1 ∉ S) 0 <
        hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 1 ∈ S) 0 := by
  have hG1 : ∀ (p t : Fin 3 → ℝ),
      hospitalFrequency p 1 t (fun S => (1 : Fin 3) ∈ S) 0 =
        (p 0 * p 1 * (1 - t 0 * t 1 * (1 - p 2 + p 2 * t 2))) /
          (p 1 * (1 - t 1 * ((1 - p 0 + p 0 * t 0) * (1 - p 2 + p 2 * t 2)))) := by
    intro p t
    have hf1 : Finset.univ.filter (fun S : Finset (Fin 3) => (1 : Fin 3) ∈ S ∧ (0 : Fin 3) ∈ S) =
        Finset.univ.filter (fun S => ({0, 1} : Finset (Fin 3)) ⊆ S ∧ Disjoint S ∅) := by
      ext S; simp [Finset.insert_subset_iff, and_comm]
    have hf2 : Finset.univ.filter (fun S : Finset (Fin 3) => (1 : Fin 3) ∈ S) =
        Finset.univ.filter (fun S => ({1} : Finset (Fin 3)) ⊆ S ∧ Disjoint S ∅) := by
      ext S; simp
    have hc1 : (({0, 1} : Finset (Fin 3)) ∪ ∅)ᶜ = {2} := by decide
    have hc2 : (({1} : Finset (Fin 3)) ∪ ∅)ᶜ = {0, 2} := by decide
    unfold hospitalFrequency
    rw [hf1, hf2,
      sum_hospitalMass_subset_disjoint p t 1 (Finset.disjoint_empty_right _),
      sum_hospitalMass_subset_disjoint p t 1 (Finset.disjoint_empty_right _), hc1, hc2]
    simp only [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_singleton, Finset.prod_empty, one_mul, mul_one]
  have hG2 : ∀ (p t : Fin 3 → ℝ),
      hospitalFrequency p 1 t (fun S => (2 : Fin 3) ∈ S ∧ (1 : Fin 3) ∉ S) 0 =
        (p 0 * p 2 * (1 - p 1) * (1 - t 0 * t 2)) /
          (p 2 * (1 - p 1) * (1 - t 2 * (1 - p 0 + p 0 * t 0))) := by
    intro p t
    have hf1 : Finset.univ.filter
          (fun S : Finset (Fin 3) => ((2 : Fin 3) ∈ S ∧ (1 : Fin 3) ∉ S) ∧ (0 : Fin 3) ∈ S) =
        Finset.univ.filter (fun S => ({0, 2} : Finset (Fin 3)) ⊆ S ∧ Disjoint S {1}) := by
      ext S; simp [Finset.insert_subset_iff]; tauto
    have hf2 : Finset.univ.filter (fun S : Finset (Fin 3) => (2 : Fin 3) ∈ S ∧ (1 : Fin 3) ∉ S) =
        Finset.univ.filter (fun S => ({2} : Finset (Fin 3)) ⊆ S ∧ Disjoint S {1}) := by
      ext S; simp
    have hc1 : (({0, 2} : Finset (Fin 3)) ∪ {1})ᶜ = ∅ := by decide
    have hc2 : (({2} : Finset (Fin 3)) ∪ {1})ᶜ = {0} := by decide
    unfold hospitalFrequency
    rw [hf1, hf2,
      sum_hospitalMass_subset_disjoint p t 1 (by decide),
      sum_hospitalMass_subset_disjoint p t 1 (by decide), hc1, hc2]
    simp only [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_singleton, Finset.prod_empty, one_mul, mul_one]
  rw [hG1, hG2, hG2, hG1]
  norm_num

set_option linter.unusedVariables false in
/-- **A disease with selective rate zero is compared validly** (Berkson 1946). Under the
independent population disease law (`diseaseSetProb`), let the diseases occur independently with
incidences `p_i ∈ (0, 1)` and probabilities `t_i ∈ [0, 1]` of not triggering admission, let
`t₀ ∈ (0, 1]`, and let disease `c` have selective rate zero, `t_c = 1`. For a diagnostic group
given by a predicate `G` on the other diseases, `S ∈ group ↔ G (S.erase c)`, with positive
admitted mass, the frequency of `c` among admitted members of the group is its population
incidence `p_c`.

Source: Berkson (1946), comment on valid comparisons. -/
public theorem hospitalFrequency_eq_of_rate_zero (p t : ι → ℝ) (t₀ : ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ 1) (c : ι) (hc : t c = 1) (G : Finset ι → Prop) [DecidablePred G]
    (hpos : 0 < ∑ S ∈ Finset.univ.filter (fun S => G (S.erase c)), hospitalMass p t₀ t S) :
    hospitalFrequency p t₀ t (fun S => G (S.erase c)) c = p c := by
  let F : Finset (Finset ι) := Finset.univ.filter (fun U : Finset ι => c ∉ U ∧ G U)
  have hpair : ∀ U : Finset ι, c ∉ U →
      hospitalMass p t₀ t (insert c U) =
        p c * (hospitalMass p t₀ t (insert c U) + hospitalMass p t₀ t U) := by
    intro U hcU
    have hc_compl : Uᶜ = insert c (insert c U)ᶜ := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_insert, not_or]
      by_cases hxc : x = c
      · subst hxc; simp [hcU]
      · simp [hxc]
    have hc_not_in : c ∉ (insert c U)ᶜ := by simp
    unfold hospitalMass diseaseSetProb admissionProb
    rw [Finset.prod_insert hcU, Finset.prod_insert hcU, hc, one_mul,
      hc_compl, Finset.prod_insert hc_not_in]
    ring
  have hnum : ∑ S ∈ Finset.univ.filter (fun S => G (S.erase c) ∧ c ∈ S), hospitalMass p t₀ t S =
      ∑ U ∈ F, hospitalMass p t₀ t (insert c U) := by
    symm
    refine Finset.sum_bij (fun U _ => insert c U) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro U hU
      obtain ⟨_, hcU, hGU⟩ := Finset.mem_filter.mp hU
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rwa [Finset.erase_insert hcU], Finset.mem_insert_self c U⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      have h1 := (Finset.mem_filter.mp hU₁).2.1
      have h2 := (Finset.mem_filter.mp hU₂).2.1
      have := congrArg (fun S => S.erase c) heq
      simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro S hS
      obtain ⟨_, hGS, hcS⟩ := Finset.mem_filter.mp hS
      exact ⟨S.erase c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase c S, hGS⟩,
        Finset.insert_erase hcS⟩
  have hnot : ∑ S ∈ Finset.univ.filter (fun S => G (S.erase c) ∧ c ∉ S), hospitalMass p t₀ t S =
      ∑ U ∈ F, hospitalMass p t₀ t U := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hGS, hcS⟩
      exact ⟨hcS, by rwa [Finset.erase_eq_of_notMem hcS] at hGS⟩
    · rintro ⟨hcS, hGS⟩
      exact ⟨by rwa [Finset.erase_eq_of_notMem hcS], hcS⟩
  have hsplit : ∑ S ∈ Finset.univ.filter (fun S => G (S.erase c)), hospitalMass p t₀ t S =
      (∑ S ∈ Finset.univ.filter (fun S => G (S.erase c) ∧ c ∈ S), hospitalMass p t₀ t S) +
        ∑ S ∈ Finset.univ.filter (fun S => G (S.erase c) ∧ c ∉ S), hospitalMass p t₀ t S := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun S => c ∈ S)]
    congr 1 <;> apply Finset.sum_congr _ (fun _ _ => rfl) <;> ext S <;> simp
  have hden : ∑ S ∈ Finset.univ.filter (fun S => G (S.erase c)), hospitalMass p t₀ t S =
      ∑ U ∈ F, (hospitalMass p t₀ t (insert c U) + hospitalMass p t₀ t U) := by
    rw [hsplit, hnum, hnot, Finset.sum_add_distrib]
  have hrel : ∑ S ∈ Finset.univ.filter (fun S => G (S.erase c) ∧ c ∈ S), hospitalMass p t₀ t S =
      p c * ∑ S ∈ Finset.univ.filter (fun S => G (S.erase c)), hospitalMass p t₀ t S := by
    rw [hnum, hden, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => hpair U (Finset.mem_filter.mp hU).2.1
  unfold hospitalFrequency
  rw [hrel, mul_div_cancel_right₀ _ hpos.ne']

set_option linter.unusedVariables false in
/-- **Single-disease groups with equal selective rates are compared validly** (Berkson 1946). Under
the independent population disease law (`diseaseSetProb`), let the diseases occur independently
with incidences `p_i ∈ (0, 1)` and probabilities `t_i ∈ [0, 1]` of not triggering admission, let
`t₀ ∈ (0, 1]`, and let `c`, `d`, `r` be three distinct diseases with `t_d = t_r`. Suppose both
groups have positive admitted mass: the admitted persons whose diseases other than `c` are
exactly `{d}`, and those whose diseases other than `c` are exactly `{r}`. Then the frequency of
`c` among the first group equals its frequency among the second.

Source: Berkson (1946), comment on valid comparisons. -/
public theorem hospitalFrequency_eq_of_equal_rates (p t : ι → ℝ) (t₀ : ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1)
    (ht₀ : 0 < t₀) (ht₀' : t₀ ≤ 1) (c d r : ι) (hcd : c ≠ d) (hcr : c ≠ r) (hdr : d ≠ r)
    (heq : t d = t r)
    (hposd : 0 < ∑ S ∈ Finset.univ.filter (fun S => S.erase c = {d}), hospitalMass p t₀ t S)
    (hposr : 0 < ∑ S ∈ Finset.univ.filter (fun S => S.erase c = {r}), hospitalMass p t₀ t S) :
    hospitalFrequency p t₀ t (fun S => S.erase c = {d}) c =
      hospitalFrequency p t₀ t (fun S => S.erase c = {r}) c := by
  have hclosed : ∀ (x : ι), c ≠ x →
      hospitalFrequency p t₀ t (fun S => S.erase c = {x}) c =
        p c * (1 - t₀ * t c * t x) / (1 - t₀ * t x * (1 - p c + p c * t c)) := by
    intro x hcx
    have hdisj_iff : ∀ S : Finset ι, Disjoint S ({c, x} : Finset ι)ᶜ ↔ S ⊆ ({c, x} : Finset ι) := by
      intro S
      rw [Finset.disjoint_left]
      exact ⟨fun h y hy => by have := h hy; rwa [Finset.mem_compl, not_not] at this,
        fun h y hy => by rw [Finset.mem_compl, not_not]; exact h hy⟩
    have hf1 : Finset.univ.filter (fun S : Finset ι => S.erase c = {x} ∧ c ∈ S) =
        Finset.univ.filter
          (fun S : Finset ι => ({c, x} : Finset ι) ⊆ S ∧ Disjoint S ({c, x} : Finset ι)ᶜ) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdisj_iff]
      constructor
      · rintro ⟨her, hcS⟩
        have hS : S = {c, x} := by
          rw [← Finset.insert_erase hcS, her]
        rw [hS]
        exact ⟨le_rfl, le_rfl⟩
      · rintro ⟨h1, h2⟩
        have hS : S = {c, x} := le_antisymm h2 h1
        rw [hS]
        exact ⟨by simp [Finset.erase_insert (Finset.notMem_singleton.mpr hcx)],
          Finset.mem_insert_self c {x}⟩
    have hf2 : Finset.univ.filter (fun S : Finset ι => S.erase c = {x}) =
        Finset.univ.filter
          (fun S : Finset ι => ({x} : Finset ι) ⊆ S ∧ Disjoint S ({c, x} : Finset ι)ᶜ) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdisj_iff,
        Finset.singleton_subset_iff]
      constructor
      · intro her
        have hxS : x ∈ S := by
          have : x ∈ S.erase c := by rw [her]; exact Finset.mem_singleton_self x
          exact Finset.mem_of_mem_erase this
        refine ⟨hxS, fun y hyS => ?_⟩
        by_cases hyc : y = c
        · simp [hyc]
        · have hyer : y ∈ S.erase c := Finset.mem_erase.mpr ⟨hyc, hyS⟩
          rw [her, Finset.mem_singleton] at hyer
          simp [hyer]
      · rintro ⟨hxS, hsub⟩
        ext y
        simp only [Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hyc, hyS⟩
          have hycx := hsub hyS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hycx
          exact hycx.resolve_left hyc
        · rintro rfl
          exact ⟨hcx.symm, hxS⟩
    have hdisj1 : Disjoint ({c, x} : Finset ι) ({c, x} : Finset ι)ᶜ := disjoint_compl_right
    have hdisj2 : Disjoint ({x} : Finset ι) ({c, x} : Finset ι)ᶜ :=
      Finset.disjoint_left.mpr fun y hy => by
        simp only [Finset.mem_singleton] at hy
        subst hy; simp
    have hcomp1 : (({c, x} : Finset ι) ∪ ({c, x} : Finset ι)ᶜ)ᶜ = ∅ := by
      ext y; simp; tauto
    have hcomp2 : (({x} : Finset ι) ∪ ({c, x} : Finset ι)ᶜ)ᶜ = {c} := by
      ext y
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      by_cases hyc : y = c <;> by_cases hyx : y = x <;> simp_all
    unfold hospitalFrequency
    rw [hf1, hf2,
      sum_hospitalMass_subset_disjoint p t t₀ hdisj1,
      sum_hospitalMass_subset_disjoint p t t₀ hdisj2, hcomp1, hcomp2]
    simp only [Finset.prod_pair hcx, Finset.prod_singleton, Finset.prod_empty, mul_one]
    let K : ℝ := p x * ∏ i ∈ ({c, x} : Finset ι)ᶜ, (1 - p i)
    have hK_pos : 0 < K :=
      mul_pos (hp0 x) (prod_pos_of_pos _ fun i _ => sub_pos.mpr (hp1 i))
    have hN : p c * p x * (∏ i ∈ ({c, x} : Finset ι)ᶜ, (1 - p i)) * (1 - t₀ * (t c * t x)) =
        K * (p c * (1 - t₀ * t c * t x)) := by dsimp only [K]; ring
    have hD : p x * (∏ i ∈ ({c, x} : Finset ι)ᶜ, (1 - p i)) *
          (1 - t₀ * t x * (1 - p c + p c * t c)) =
        K * (1 - t₀ * t x * (1 - p c + p c * t c)) := rfl
    rw [hN, hD, mul_div_mul_left _ _ hK_pos.ne']
  rw [hclosed d hcd, hclosed r hcr, heq]

end WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted
