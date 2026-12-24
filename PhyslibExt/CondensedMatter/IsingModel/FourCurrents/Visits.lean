/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.FourCurrents.Bridge
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Visits of a site by two pairs of colours

Fix a loopless multigraph and four marks `y`. Group the four colours in two pairs. In a colouring of
type `pairing y` the first pair of colours has one path of odd edges between two marks, the second
pair of colours one between the other two marks. The colourings of type `pairing y` in which both
groups visit a site `z` are as many as the colourings in which each colour `q` joins its mark `y q`
to `z` (`pairCount_star`). The latter number does not depend on how the marks are paired. With the
three pairings inequality of `Meeting` this bounds the number of visits below a multiple of the
number of meeting colourings (`sq_visits_le`).

The argument follows Section 4 of T. C. Huang, *A one-bubble inequality and non-Gaussian limits of
the critical three-dimensional Ising model* (Hexagon preprint 2612.01421v1, not refereed). We use
two of the three pairings.
-/

@[expose] public section

namespace StatMech.Ising.FourCurrents

open Finset
open scoped symmDiff
open StatMech.Sharpness StatMech.Sharpness.RandomCurrent
open StatMech.Ising.Triviality (pairSrc pairSrc_self pairSrc_of_ne)

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-! ### Switching in one pair of colours -/

omit [Fintype ι] in
open Classical in
/-- Moving the end point of a path of odd edges along a connected set. -/
lemma card_switch_pair [Finite ι] (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (A : Finset ι)
    (a b z : V) :
    #{K ∈ A.powerset | RandomCurrent.sources ends K = pairSrc a z
        ∧ RandomCurrent.sources ends (A \ K) = pairSrc b z}
      = if connK ends A a z then
          #{K ∈ A.powerset | RandomCurrent.sources ends K = pairSrc a b
            ∧ RandomCurrent.sources ends (A \ K) = ∅} else 0 := by
  have := Fintype.ofFinite ι
  have hsd : ∀ K ∈ A.powerset, RandomCurrent.sources ends (A \ K)
      = RandomCurrent.sources ends A ∆ RandomCurrent.sources ends K :=
    fun K hK => by rw [← sources_symmDiff, symmDiff_of_ge (Finset.mem_powerset.mp hK)]
  by_cases hA : RandomCurrent.sources ends A = pairSrc a b
  · have e1 : A.powerset.filter (fun K => RandomCurrent.sources ends K = pairSrc a z
        ∧ RandomCurrent.sources ends (A \ K) = pairSrc b z)
        = A.powerset.filter fun K => RandomCurrent.sources ends K = pairSrc a b ∆ pairSrc b z := by
      refine Finset.filter_congr fun K hK => ?_
      have h3 : pairSrc a b ∆ pairSrc b z = pairSrc a z := by
        unfold pairSrc
        rw [symmDiff_assoc, ← symmDiff_assoc ({b} : Finset V), symmDiff_self, bot_symmDiff]
      rw [hsd K hK, hA, h3]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rw [h, ← h3, symmDiff_symmDiff_cancel_left]
    have e2 : A.powerset.filter (fun K => RandomCurrent.sources ends K = pairSrc a b
        ∧ RandomCurrent.sources ends (A \ K) = ∅)
        = A.powerset.filter fun K => RandomCurrent.sources ends K = pairSrc a b := by
      refine Finset.filter_congr fun K hK => ?_
      rw [hsd K hK, hA]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; exact symmDiff_self _⟩⟩
    have hab : connK ends A a b := by
      by_cases hab : a = b
      · subst hab; exact Relation.ReflTransGen.refl
      · rw [pairSrc_of_ne hab] at hA
        refine RandomCurrent.path_exists ends A (fun i _ => hnd i) a b ?_ ?_ hab
        · rw [← RandomCurrent.mem_sources, hA]; simp
        · intro x hx
          rw [← RandomCurrent.mem_sources, hA] at hx
          simpa using hx
    have hc : connK ends A a z ↔ connK ends A b z :=
      ⟨fun h => (connK_symm ends A hab).trans h, fun h => hab.trans h⟩
    rw [e1, e2]
    by_cases hbz : b = z
    · subst hbz
      rw [ite_eq_left hab, pairSrc_self]
      congr 2
      funext K
      rw [show pairSrc a b ∆ (∅ : Finset V) = pairSrc a b from symmDiff_bot _]
    · rw [pairSrc_of_ne hbz, switching_card ends A (fun i _ => hnd i) _ hA hbz]
      simp only [hc]
  · have e1 : ∀ K ∈ A.powerset, ¬ (RandomCurrent.sources ends K = pairSrc a z
        ∧ RandomCurrent.sources ends (A \ K) = pairSrc b z) := by
      rintro K hK ⟨h1, h2⟩
      apply hA
      have h := hsd K hK
      rw [h2, h1] at h
      have h' := congrArg (· ∆ pairSrc a z) h
      simp only [symmDiff_symmDiff_cancel_right] at h'
      rw [← h']
      unfold pairSrc
      rw [symmDiff_comm ({a} : Finset V) {z}, symmDiff_assoc, ← symmDiff_assoc ({z} : Finset V),
        symmDiff_self, bot_symmDiff, symmDiff_comm]
    have e2 : ∀ K ∈ A.powerset, ¬ (RandomCurrent.sources ends K = pairSrc a b
        ∧ RandomCurrent.sources ends (A \ K) = ∅) := by
      rintro K hK ⟨h1, h2⟩
      apply hA
      rw [hsd K hK] at h2
      rw [← h1]
      exact symmDiff_eq_bot.mp h2
    rw [Finset.filter_eq_empty_iff.mpr fun K hK => e1 K hK,
      Finset.filter_eq_empty_iff.mpr fun K hK => e2 K hK]
    simp

/-! ### Colourings as two splittings -/

open Classical in
/-- A colouring is a set of edges for the first pair of colours, and a splitting of this set and of
its complement. -/
lemma pairCount_eq_sum (ends : ι → Sym2 V) (S : Colour → Finset V)
    (P : Bool → Finset ι → Prop) :
    pairCount ends S P = ∑ A : Finset ι,
      (if P false A then #{K ∈ A.powerset | RandomCurrent.sources ends K = S (false, false)
        ∧ RandomCurrent.sources ends (A \ K) = S (true, false)} else 0)
      * (if P true Aᶜ then #{K ∈ Aᶜ.powerset | RandomCurrent.sources ends K = S (false, true)
        ∧ RandomCurrent.sources ends (Aᶜ \ K) = S (true, true)} else 0) := by
  unfold pairCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c => pairEdges c false) (t := univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hcompl : ∀ c : ι → Colour, pairEdges c true = (pairEdges c false)ᶜ := fun c => by
    ext e; simp [pairEdges]
  have hsub : ∀ (c : ι → Colour) (a b : Bool), edgesOf c (a, b) ⊆ pairEdges c b :=
    fun c a b e he => by rw [mem_edgesOf] at he; simp [pairEdges, he]
  have hsdiff : ∀ (c : ι → Colour) (b : Bool),
      pairEdges c b \ edgesOf c (false, b) = edgesOf c (true, b) := fun c b => by
    ext e
    rcases hc : c e with ⟨a, b'⟩
    cases a <;> simp [pairEdges, hc]
  by_cases h0 : P false A
  · by_cases h1 : P true Aᶜ
    · rw [ite_eq_left h0, ite_eq_left h1, ← Finset.card_product]
      refine Finset.card_nbij' (fun c => (edgesOf c (false, false), edgesOf c (false, true)))
        (fun K e => if e ∈ A then (decide (e ∉ K.1), false) else (decide (e ∉ K.2), true))
        ?_ ?_ ?_ ?_
      · intro c hc
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hc
        obtain ⟨⟨hS, -⟩, rfl⟩ := hc
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_powerset]
        rw [← hcompl, hsdiff, hsdiff]
        exact ⟨⟨hsub c _ _, hS _, hS _⟩, hsub c _ _, hS _, hS _⟩
      · rintro ⟨K, L⟩ hKL
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_powerset] at hKL
        obtain ⟨⟨hK, hK1, hK2⟩, hL, hL1, hL2⟩ := hKL
        set c : ι → Colour :=
          fun e => if e ∈ A then (decide (e ∉ K), false) else (decide (e ∉ L), true) with hc
        have hp : pairEdges c false = A := by
          ext e; by_cases he : e ∈ A <;> simp [pairEdges, hc, he]
        have c1 : edgesOf c (false, false) = K := by
          ext e
          by_cases he : e ∈ A
          · simp [hc, he]
          · simp only [mem_edgesOf, hc, he, ite_false, Prod.mk.injEq, Bool.true_eq_false,
              and_false, false_iff]
            exact fun h => he (hK h)
        have c2 : edgesOf c (false, true) = L := by
          ext e
          by_cases he : e ∈ A
          · simp only [mem_edgesOf, hc, he, ite_true, Prod.mk.injEq, Bool.false_eq_true,
              and_false, false_iff]
            exact fun h => Finset.mem_compl.mp (hL h) he
          · simp [hc, he]
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq]
        refine ⟨⟨?_, ?_⟩, hp⟩
        · rintro ⟨_ | _, _ | _⟩
          · rw [c1, hK1]
          · rw [c2, hL1]
          · rw [← hsdiff, hp, c1, hK2]
          · rw [← hsdiff, hcompl, hp, c2, hL2]
        · rintro (_ | _)
          · rwa [hp]
          · rwa [hcompl, hp]
      · intro c hc
        simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hc
        obtain ⟨-, rfl⟩ := hc
        funext e
        rcases hce : c e with ⟨a, b⟩
        cases a <;> cases b <;> simp [pairEdges, hce]
      · rintro ⟨K, L⟩ hKL
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_powerset] at hKL
        refine Prod.ext ?_ ?_
        · ext e
          by_cases he : e ∈ A
          · simp [he]
          · simp only [mem_edgesOf, he, ite_false, Prod.mk.injEq, Bool.true_eq_false,
              and_false, false_iff]
            exact fun h => he (hKL.1.1 h)
        · ext e
          by_cases he : e ∈ A
          · simp only [mem_edgesOf, he, ite_true, Prod.mk.injEq, Bool.false_eq_true,
              and_false, false_iff]
            exact fun h => Finset.mem_compl.mp (hKL.2.1 h) he
          · simp [he]
    · rw [ite_eq_right h1, mul_zero, Finset.card_eq_zero]
      refine Finset.filter_eq_empty_iff.mpr ?_
      rintro c hc rfl
      rw [Finset.mem_filter] at hc
      exact h1 (hcompl c ▸ hc.2.2 true)
  · rw [ite_eq_right h0, zero_mul, Finset.card_eq_zero]
    refine Finset.filter_eq_empty_iff.mpr ?_
    rintro c hc rfl
    rw [Finset.mem_filter] at hc
    exact h0 (hc.2.2 false)

/-! ### Two types of colourings -/

/-- Each colour joins its mark to `z`. -/
def star (y : Colour → V) (z : V) (q : Colour) : Finset V := pairSrc (y q) z

/-- The first colour of each pair joins two marks, the second one has no sources. -/
def pairing (y : Colour → V) (q : Colour) : Finset V :=
  if q.1 then ∅ else pairSrc (y (false, q.2)) (y (true, q.2))

/-- Both pairs of colours visit `z`. -/
def Visit (ends : ι → Sym2 V) (y : Colour → V) (z : V) (b : Bool) (K : Finset ι) : Prop :=
  connK ends K (y (false, b)) z

/-- **Switching.** Colourings of type `star` are colourings of type `pairing` in which both pairs
of colours visit the site. -/
theorem pairCount_star (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (y : Colour → V)
    (z : V) :
    pairCount ends (star y z) (fun _ _ => True)
      = pairCount ends (pairing y) (Visit ends y z) := by
  classical
  rw [pairCount_eq_sum, pairCount_eq_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [ite_true]
  have e1 := card_switch_pair ends hnd A (y (false, false)) (y (true, false)) z
  have e2 := card_switch_pair ends hnd Aᶜ (y (false, true)) (y (true, true)) z
  exact congrArg₂ (· * ·) e1 e2

/-- Renaming the colours. -/
lemma pairCount_perm (ends : ι → Sym2 V) (S : Colour → Finset V) (σ : Equiv.Perm Colour) :
    pairCount ends (S ∘ σ) (fun _ _ => True) = pairCount ends S (fun _ _ => True) := by
  classical
  unfold pairCount
  refine Finset.card_nbij' (fun c => σ ∘ c) (fun c => σ.symm ∘ c) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, implies_true,
      and_true] at hc ⊢
    intro q
    have := hc (σ.symm q)
    rw [Function.comp_apply, σ.apply_symm_apply] at this
    rw [← this]
    congr 1
    ext e; simp [Equiv.eq_symm_apply]
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, implies_true,
      and_true] at hc ⊢
    intro q
    rw [Function.comp_apply, ← hc (σ q)]
    congr 1
    ext e; simp [Equiv.symm_apply_eq]
  · intro c _; funext e; simp
  · intro c _; funext e; simp

/-! ### Cauchy–Schwarz -/

omit [DecidableEq V] in
open Classical in
/-- Cauchy–Schwarz for a weighted number of visits. -/
lemma sq_sum_card_le {Ω : Type*} (C : Finset Ω) (I : V → Ω → Prop) (b : V → ℝ) :
    (∑ z, b z * #{c ∈ C | I z c}) ^ 2
      ≤ #C * ∑ z, ∑ w, b z * b w * #{c ∈ C | I z c ∧ I w c} := by
  have h1 : ∑ z, b z * (#{c ∈ C | I z c} : ℝ) = ∑ c ∈ C, ∑ z, if I z c then b z else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∑ z, ∑ w, b z * b w * (#{c ∈ C | I z c ∧ I w c} : ℝ)
      = ∑ c ∈ C, (∑ z, if I z c then b z else 0) ^ 2 := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm (s := C)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm (s := C)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : I z c <;> by_cases h' : I w c <;> simp [h, h']
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

/-- The weighted number of pairs of visits. -/
noncomputable def visitPairs (ends : ι → Sym2 V) (y : Colour → V) (b : V → ℝ) : ℝ :=
  ∑ z, ∑ w, b z * b w
    * pairCount ends (pairing y) fun a K => Visit ends y z a K ∧ Visit ends y w a K

/-- The number of visits against the number of pairs of visits. -/
lemma sq_visits_le_card (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (y : Colour → V)
    (b : V → ℝ) :
    (∑ z, b z * pairCount ends (star y z) (fun _ _ => True)) ^ 2
      ≤ pairCount ends (pairing y) (fun _ _ => True) * visitPairs ends y b := by
  classical
  have h := sq_sum_card_le
    (C := {c : ι → Colour | ∀ q, RandomCurrent.sources ends (edgesOf c q) = pairing y q})
    (I := fun z c => ∀ a, Visit ends y z a (pairEdges c a)) b
  simp_rw [pairCount_star ends hnd]
  unfold visitPairs pairCount
  simp only [Finset.filter_filter, implies_true, and_true, forall_and] at h ⊢
  convert h

/-! ### The number of visits and the number of meetings -/

/-- The marks paired the other way. -/
def flip (x : Colour → V) : Colour → V := fun q => x (q.2, q.1)

lemma pairCount_star_flip (ends : ι → Sym2 V) (x : Colour → V) (z : V) :
    pairCount ends (star (flip x) z) (fun _ _ => True)
      = pairCount ends (star x z) (fun _ _ => True) :=
  pairCount_perm ends (star x z) (Equiv.prodComm Bool Bool)

lemma colourCount_eq {u v : ι → V} (huv : ∀ e, u e ≠ v e) (x : Colour → V)
    (p : Colour → Colour) :
    colourCount u v x p = pairCount (endsOf u v) (markSet x p) (fun _ _ => True) := by
  classical
  unfold colourCount pairCount
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, implies_true, and_true,
    forall_even_iff huv]

/-- The pairing colourings are the colourings of `Meeting`, up to the names of the colours. -/
lemma pairCount_pairing {u v : ι → V} (huv : ∀ e, u e ≠ v e) {x : Colour → V}
    (hx : Function.Injective x) :
    pairCount (endsOf u v) (pairing x) (fun _ _ => True) = colourCount u v x (split (true, false))
      ∧ pairCount (endsOf u v) (pairing (flip x)) (fun _ _ => True)
        = colourCount u v x (split (false, true)) := by
  have hne : ∀ {i j : Colour}, i ≠ j → x i ≠ x j := fun h h' => h (hx h')
  constructor
  · rw [colourCount_eq huv, ← pairCount_perm _ (markSet x (split (true, false)))
      (Equiv.prodComm Bool Bool)]
    congr 1
    funext q
    rw [Function.comp_apply, markSet_eq_image hx]
    rcases q with ⟨_ | _, _ | _⟩ 
    · simp only [pairing, Bool.false_eq_true, ite_false, pairSrc_of_ne (hne (by decide :
        ((false, false) : Colour) ≠ (true, false)))]
      rw [show ({i | split (true, false) i = (Equiv.prodComm Bool Bool) (false, false)}
        : Finset Colour) = {(false, false), (true, false)} from by decide]
      simp [Finset.image_insert]
    · simp only [pairing, Bool.false_eq_true, ite_false, pairSrc_of_ne (hne (by decide :
        ((false, true) : Colour) ≠ (true, true)))]
      rw [show ({i | split (true, false) i = (Equiv.prodComm Bool Bool) (false, true)}
        : Finset Colour) = {(false, true), (true, true)} from by decide]
      simp [Finset.image_insert]
    · rw [show ({i | split (true, false) i = (Equiv.prodComm Bool Bool) (true, false)}
        : Finset Colour) = ∅ from by decide]
      simp [pairing]
    · rw [show ({i | split (true, false) i = (Equiv.prodComm Bool Bool) (true, true)}
        : Finset Colour) = ∅ from by decide]
      simp [pairing]
  · rw [colourCount_eq huv, ← pairCount_perm _ (markSet x (split (false, true)))
      (Equiv.prodComm Bool Bool)]
    congr 1
    funext q
    rw [Function.comp_apply, markSet_eq_image hx]
    rcases q with ⟨_ | _, _ | _⟩ 
    · simp only [pairing, flip, Bool.false_eq_true, ite_false, pairSrc_of_ne (hne (by decide :
        ((false, false) : Colour) ≠ (false, true)))]
      rw [show ({i | split (false, true) i = (Equiv.prodComm Bool Bool) (false, false)}
        : Finset Colour) = {(false, false), (false, true)} from by decide]
      simp [Finset.image_insert]
    · simp only [pairing, flip, Bool.false_eq_true, ite_false, pairSrc_of_ne (hne (by decide :
        ((true, false) : Colour) ≠ (true, true)))]
      rw [show ({i | split (false, true) i = (Equiv.prodComm Bool Bool) (false, true)}
        : Finset Colour) = {(true, false), (true, true)} from by decide]
      simp [Finset.image_insert]
    · rw [show ({i | split (false, true) i = (Equiv.prodComm Bool Bool) (true, false)}
        : Finset Colour) = ∅ from by decide]
      simp [pairing]
    · rw [show ({i | split (false, true) i = (Equiv.prodComm Bool Bool) (true, true)}
        : Finset Colour) = ∅ from by decide]
      simp [pairing]

/-- **Visits against meetings, at a fixed total.** The square of the weighted number of visits is at
most the number of meeting colourings times the weighted number of pairs of visits, summed over two
ways to pair the marks. -/
theorem sq_visits_le {u v : ι → V} (huv : ∀ e, u e ≠ v e) {x : Colour → V}
    (hx : Function.Injective x) {b : V → ℝ} (hb : ∀ z, 0 ≤ b z) :
    (∑ z, b z * pairCount (endsOf u v) (star x z) (fun _ _ => True)) ^ 2
      ≤ meetCount u v x
        * (visitPairs (endsOf u v) x b + visitPairs (endsOf u v) (flip x) b) := by
  have h1 := sq_visits_le_card (endsOf u v) (not_isDiag_endsOf huv) x b
  have h2 := sq_visits_le_card (endsOf u v) (not_isDiag_endsOf huv) (flip x) b
  simp_rw [pairCount_star_flip] at h2
  rw [(pairCount_pairing huv hx).1] at h1
  rw [(pairCount_pairing huv hx).2] at h2
  have h3 : (colourCount u v x (split (true, false)) * colourCount u v x (split (false, true)) : ℝ)
      ≤ meetCount u v x * (colourCount u v x (split (true, false))
        + colourCount u v x (split (false, true))) := by
    exact_mod_cast colourCount_mul_le huv hx (by decide) (by decide) (by decide)
  have hq : ∀ y : Colour → V, 0 ≤ visitPairs (endsOf u v) y b := fun y =>
    Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (hb z) (hb w)) (Nat.cast_nonneg _)
  have q1 := hq x
  have q2 := hq (flip x)
  generalize (∑ z, b z * (pairCount (endsOf u v) (star x z) (fun _ _ => True) : ℝ)) ^ 2 = M at *
  generalize visitPairs (endsOf u v) x b = Q at *
  generalize visitPairs (endsOf u v) (flip x) b = Q' at *
  have r1 : (0 : ℝ) ≤ colourCount u v x (split (true, false)) := Nat.cast_nonneg _
  have r2 : (0 : ℝ) ≤ colourCount u v x (split (false, true)) := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ meetCount u v x := Nat.cast_nonneg _
  generalize (colourCount u v x (split (true, false)) : ℝ) = r at *
  generalize (colourCount u v x (split (false, true)) : ℝ) = r' at *
  generalize (meetCount u v x : ℝ) = t at *
  rcases r1.eq_or_lt with rfl | r1
  · rw [zero_mul] at h1; exact h1.trans (by positivity)
  have hr : 0 < r + r' := by positivity
  refine le_of_mul_le_mul_right ?_ hr
  calc M * (r + r') = M * r' + M * r := by ring
    _ ≤ r * Q * r' + r' * Q' * r := by gcongr
    _ = r * r' * (Q + Q') := by ring
    _ ≤ t * (r + r') * (Q + Q') := by gcongr
    _ = t * (Q + Q') * (r + r') := by ring

end StatMech.Ising.FourCurrents
