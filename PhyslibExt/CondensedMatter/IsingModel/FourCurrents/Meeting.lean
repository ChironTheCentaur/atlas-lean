/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.FourCurrents.ColourCount
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.Switching
public import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# The four-colour counts and the meeting of two source clusters

For a loopless multigraph and four distinct marks, let `T` be the number of colourings of type
`split h` in which the four marks are connected by the edges of the two source colours
(`meetCount`). It does not depend on `h` (`meetCount_split`), and with the notation of `ColourCount`

* `L + 2 T = R₁ + R₂ + R₃` (`colourCount_together_add`),
* `T ≤ R h` (`meetCount_le`),
* `R h * R h' ≤ T (R h + R h')` for `h ≠ h'` (`colourCount_mul_le`).

This is Proposition 3.1 of T. C. Huang, *A one-bubble inequality and non-Gaussian limits of the
critical three-dimensional Ising model* (Hexagon preprint 2612.01421v1, not refereed). The first
two items are the switching lemma.
-/

@[expose] public section

namespace StatMech.Ising.FourCurrents

open Finset
open scoped symmDiff
open StatMech.Sharpness.RandomCurrent

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The unordered end points of the edges. -/
def endsOf (u v : ι → V) (e : ι) : Sym2 V := s(u e, v e)

/-- The vertices that carry an odd number of marks of colour `q`. -/
def markSet (x : Colour → V) (p : Colour → Colour) (q : Colour) : Finset V :=
  {y | Odd #{i | p i = q ∧ x i = y}}

/-- The edges of colour `q`. -/
def edgesOf (c : ι → Colour) (q : Colour) : Finset ι := {e | c e = q}

omit [DecidableEq ι] in
@[simp] lemma mem_edgesOf {c : ι → Colour} {q : Colour} {e : ι} : e ∈ edgesOf c q ↔ c e = q := by
  simp [edgesOf]

omit [DecidableEq ι] in
lemma even_colourDegree_iff {u v : ι → V} (huv : ∀ e, u e ≠ v e) (x : Colour → V)
    (p : Colour → Colour) (c : ι → Colour) (q : Colour) (y : V) :
    Even (colourDegree u v x p c q y)
      ↔ (y ∈ sources (endsOf u v) (edgesOf c q) ↔ y ∈ markSet x p q) := by
  have h : degK (endsOf u v) (edgesOf c q) y
      = #{e | c e = q ∧ u e = y} + #{e | c e = q ∧ v e = y} := by
    classical
    unfold degK edgesOf
    rw [← Finset.card_union_of_disjoint, Finset.filter_filter]
    · congr 1
      ext e
      simp only [endsOf, Sym2.mem_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, eq_comm (a := y)]
      tauto
    · refine Finset.disjoint_left.mpr fun e h1 h2 => huv e ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1.2, h2.2]
  rw [mem_sources, h, markSet, Finset.mem_filter, colourDegree, Nat.even_add]
  simp only [Finset.mem_univ, true_and, ← Nat.not_even_iff_odd]
  tauto

omit [DecidableEq ι] in
lemma forall_even_iff {u v : ι → V} (huv : ∀ e, u e ≠ v e) (x : Colour → V)
    (p : Colour → Colour) (c : ι → Colour) :
    (∀ q y, Even (colourDegree u v x p c q y))
      ↔ ∀ q, sources (endsOf u v) (edgesOf c q) = markSet x p q := by
  simp_rw [even_colourDegree_iff huv, Finset.ext_iff]

/-- The edges of the two source colours. -/
def sourceEdges (c : ι → Colour) : Finset ι := {e | (c e).2 = false}

omit [DecidableEq ι] in
@[simp] lemma mem_sourceEdges {c : ι → Colour} {e : ι} :
    e ∈ sourceEdges c ↔ (c e).2 = false := by
  simp [sourceEdges]

open Classical in
/-- The number of colourings with marks coloured by `p` for which the source edges have the
property `Q`. -/
noncomputable def countWith (u v : ι → V) (x : Colour → V) (p : Colour → Colour)
    (Q : Finset ι → Prop) : ℕ :=
  #{c : ι → Colour | (∀ q y, Even (colourDegree u v x p c q y)) ∧ Q (sourceEdges c)}

lemma countWith_mono (u v : ι → V) (x : Colour → V) (p : Colour → Colour)
    {Q Q' : Finset ι → Prop} (h : ∀ m, Q m → Q' m) :
    countWith u v x p Q ≤ countWith u v x p Q' := by
  classical
  unfold countWith
  refine Finset.card_le_card fun c hc => ?_
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, hc.2.1, h _ hc.2.2⟩

/-- Merge the two source colours. -/
def merge (c : ι → Colour) : ι → Colour := fun e => ((c e).2 && (c e).1, (c e).2)

/-- The merged colourings that can occur. -/
def mergedGood (u v : ι → V) (x : Colour → V) : Finset (ι → Colour) :=
  {b | (∀ e, (b e).2 = false → (b e).1 = false) ∧
    sources (endsOf u v) (edgesOf b (false, true)) = ∅ ∧
    sources (endsOf u v) (edgesOf b (true, true)) = ∅ ∧
    sources (endsOf u v) (sourceEdges b) = markSet x together (false, false)}

/-- The number of subsets of the source edges with given sources. -/
def subCount (u v : ι → V) (b : ι → Colour) (S : Finset V) : ℕ :=
  #((sourceEdges b).powerset.filter fun K => sources (endsOf u v) K = S)

open Classical in
/-- Colourings with given marks are counted by merging the two source colours. -/
lemma countWith_eq {u v : ι → V} (huv : ∀ e, u e ≠ v e) (x : Colour → V)
    {p : Colour → Colour} (h2 : markSet x p (false, true) = ∅) (h3 : markSet x p (true, true) = ∅)
    (h01 : markSet x p (false, false) ∆ markSet x p (true, false)
      = markSet x together (false, false)) (Q : Finset ι → Prop) :
    countWith u v x p Q = ∑ b ∈ mergedGood u v x,
      if Q (sourceEdges b) then subCount u v b (markSet x p (false, false)) else 0 := by
  have hsm : ∀ c : ι → Colour, sourceEdges (merge c) = sourceEdges c := fun c => by
    ext e; simp [merge]
  have hsplit : ∀ c : ι → Colour,
      sourceEdges c \ edgesOf c (false, false) = edgesOf c (true, false) := fun c => by
    ext e; rcases hc : c e with ⟨a, b⟩; cases a <;> cases b <;> simp [hc]
  have hsub : ∀ c : ι → Colour, edgesOf c (false, false) ⊆ sourceEdges c :=
    fun c e he => by rw [mem_edgesOf] at he; simp [he]
  have hm1 : ∀ c : ι → Colour, edgesOf (merge c) (false, true) = edgesOf c (false, true) :=
    fun c => by ext e; rcases hc : c e with ⟨a, b⟩; cases a <;> cases b <;> simp [merge, hc]
  have hm2 : ∀ c : ι → Colour, edgesOf (merge c) (true, true) = edgesOf c (true, true) :=
    fun c => by ext e; rcases hc : c e with ⟨a, b⟩; cases a <;> cases b <;> simp [merge, hc]
  have hsd : ∀ (m K : Finset ι), K ⊆ m → sources (endsOf u v) (m \ K)
      = sources (endsOf u v) m ∆ sources (endsOf u v) K := fun m K hK => by
    rw [← sources_symmDiff, symmDiff_of_ge hK]
  unfold countWith
  rw [Finset.card_eq_sum_card_fiberwise (f := merge) (t := mergedGood u v x)]
  · refine Finset.sum_congr rfl fun b hb => ?_
    simp only [mergedGood, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
    split_ifs with hQ
    · unfold subCount
      have hmem : ∀ c : ι → Colour, (c ∈ (univ.filter fun c : ι → Colour =>
          (∀ q y, Even (colourDegree u v x p c q y)) ∧ Q (sourceEdges c)).filter
            fun c => merge c = b) ↔ ((∀ q, sources (endsOf u v) (edgesOf c q) = markSet x p q)
              ∧ Q (sourceEdges c)) ∧ merge c = b := fun c => by
        rw [Finset.mem_filter, Finset.mem_filter, forall_even_iff huv]
        simp
      refine Finset.card_bij' (fun c _ => edgesOf c (false, false))
        (fun K _ e => if e ∈ sourceEdges b then (decide (e ∉ K), false) else b e) ?_ ?_ ?_ ?_
      · intro c hc
        obtain ⟨⟨hs, -⟩, rfl⟩ := (hmem c).mp hc
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hsm c ▸ hsub c, hs _⟩
      · intro K hK
        rw [Finset.mem_filter, Finset.mem_powerset] at hK
        obtain ⟨hKb, hK⟩ := hK
        set c : ι → Colour :=
          fun e => if e ∈ sourceEdges b then (decide (e ∉ K), false) else b e with hc
        have hcb : merge c = b := by
          funext e
          by_cases he : e ∈ sourceEdges b
          · have h := mem_sourceEdges.mp he
            simp only [merge, hc, he, ite_true, Bool.false_and]
            exact Prod.ext (hb0 e h).symm h.symm
          · have h : (b e).2 = true := by simpa using he
            simp only [merge, hc, he, ite_false, h, Bool.true_and]
            exact Prod.ext rfl h.symm
        have hsc : sourceEdges c = sourceEdges b := by rw [← hcb, hsm]
        have hc0 : edgesOf c (false, false) = K := by
          ext e
          rw [mem_edgesOf]
          by_cases he : e ∈ sourceEdges b
          · simp only [hc, he, ite_true]
            simp
          · have h : (b e).2 = true := by simpa using he
            simp only [hc, he, ite_false]
            exact ⟨fun h' => by simp [h'] at h, fun h' => absurd (hKb h') he⟩
        rw [hmem]
        refine ⟨⟨?_, hsc ▸ hQ⟩, hcb⟩
        rintro ⟨_ | _, _ | _⟩
        · rw [hc0, hK]
        · rw [← hm1, hcb, hb1, h2]
        · rw [← hsplit, hc0, hsc, hsd _ _ hKb, hb3, hK, ← h01, symmDiff_comm (markSet x p _),
            symmDiff_symmDiff_cancel_right]
        · rw [← hm2, hcb, hb2, h3]
      · intro c hc
        obtain ⟨⟨hc, -⟩, rfl⟩ := (hmem c).mp hc
        funext e
        rcases hce : c e with ⟨a, b⟩
        cases a <;> cases b <;> simp [merge, hce]
      · intro K hK
        rw [Finset.mem_filter, Finset.mem_powerset] at hK
        ext e
        rw [mem_edgesOf]
        by_cases he : e ∈ sourceEdges b
        · simp [he]
        · have h : (b e).2 = true := by simpa using he
          simp only [he, ite_false]
          exact ⟨fun h' => by simp [h'] at h, fun h' => absurd (hK.1 h') he⟩
    · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
      rintro c hc rfl
      simp only [Finset.mem_filter] at hc
      exact hQ (hsm c ▸ hc.2.2)
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      forall_even_iff huv] at hc
    simp only [mergedGood, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun e he => ?_, ?_, ?_, ?_⟩
    · have : (c e).2 = false := he
      simp [merge, this]
    · rw [hm1, hc.1, h2]
    · rw [hm2, hc.1, h3]
    · rw [hsm, ← h01, ← hc.1, ← hc.1, ← hsplit c, hsd _ _ (hsub c), symmDiff_comm,
        symmDiff_symmDiff_cancel_right]

/-! ### Marks -/

/-- The set of all marks. -/
def marks (x : Colour → V) : Finset V := univ.image x

/-- Is the mark `h` connected to the first mark by the edges `m`? -/
abbrev Joined (u v : ι → V) (x : Colour → V) (h : Colour) (m : Finset ι) : Prop :=
  connK (endsOf u v) m (x (false, false)) (x h)

lemma markSet_eq_image {x : Colour → V} (hx : Function.Injective x) (p : Colour → Colour)
    (q : Colour) : markSet x p q = ({i | p i = q} : Finset Colour).image x := by
  ext y
  simp only [markSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h.pos
    exact ⟨i, by simpa using hi⟩
  · rintro ⟨i, hi, rfl⟩
    have : ({j | p j = q ∧ x j = x i} : Finset Colour) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hx.eq_iff]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
    rw [this]; simp

lemma markSet_together {x : Colour → V} (hx : Function.Injective x) (q : Colour) :
    markSet x together q = if q = (false, false) then marks x else ∅ := by
  rw [markSet_eq_image hx]
  split_ifs with h
  · subst h; simp [together, marks]
  · simp [together, Ne.symm h]

lemma markSet_split {x : Colour → V} (hx : Function.Injective x) (h : Colour) :
    markSet x (split h) (false, false) = {x (false, false), x h}
      ∧ markSet x (split h) (true, false) = marks x ∆ {x (false, false), x h}
      ∧ markSet x (split h) (false, true) = ∅ ∧ markSet x (split h) (true, true) = ∅ := by
  have e : ({x (false, false), x h} : Finset V)
      = ({(false, false), h} : Finset Colour).image x := by simp [Finset.image_insert]
  simp only [markSet_eq_image hx, e, marks, ← Finset.image_symmDiff _ _ hx]
  clear e
  refine ⟨congrArg _ ?_, congrArg _ ?_, ?_, ?_⟩
  · revert h; decide
  · revert h; decide
  · rw [Finset.image_eq_empty]; revert h; decide
  · rw [Finset.image_eq_empty]; revert h; decide

/-- The number of colourings of type `together` in which the source edges join all marks. -/
noncomputable def meetCount (u v : ι → V) (x : Colour → V) : ℕ :=
  countWith u v x together fun m => ∀ h, Joined u v x h m

lemma countWith_true (u v : ι → V) (x : Colour → V) (p : Colour → Colour) :
    countWith u v x p (fun _ => True) = colourCount u v x p := by
  classical
  unfold countWith colourCount
  congr 1
  ext c; simp

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
lemma not_isDiag_endsOf {u v : ι → V} (huv : ∀ e, u e ≠ v e) (e : ι) :
    ¬ (endsOf u v e).IsDiag := by simpa [endsOf] using huv e

open Classical in
/-- The colourings of type `together`, by merged colouring. -/
lemma countWith_together {u v : ι → V} (huv : ∀ e, u e ≠ v e) {x : Colour → V}
    (hx : Function.Injective x) (Q : Finset ι → Prop) :
    countWith u v x together Q = ∑ b ∈ mergedGood u v x,
      if Q (sourceEdges b) then subCount u v b (marks x) else 0 := by
  have h := countWith_eq huv x (p := together) (by rw [markSet_together hx]; rfl)
    (by rw [markSet_together hx]; rfl) (by simp [markSet_together hx]) Q
  rwa [markSet_together hx, ite_eq_left rfl] at h

open Classical in
/-- The colourings of type `split h`, by merged colouring: they exist when the mark `h` is joined
to the first one. -/
lemma countWith_split {u v : ι → V} (huv : ∀ e, u e ≠ v e) {x : Colour → V}
    (hx : Function.Injective x) {h : Colour} (hh : h ≠ (false, false)) (Q : Finset ι → Prop) :
    countWith u v x (split h) Q = ∑ b ∈ mergedGood u v x,
      if Q (sourceEdges b) ∧ Joined u v x h (sourceEdges b)
        then subCount u v b (marks x) else 0 := by
  obtain ⟨s0, s1, s2, s3⟩ := markSet_split hx h
  rw [countWith_eq huv x s2 s3 (by
    rw [s0, s1, markSet_together hx, ite_eq_left rfl, symmDiff_comm (marks x),
      symmDiff_symmDiff_cancel_left]) Q, s0]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [mergedGood, Finset.mem_filter, Finset.mem_univ, true_and, markSet_together hx,
    ite_true] at hb
  have hne : x (false, false) ≠ x h := fun h' => hh (hx h').symm
  have hsw := switching_card (endsOf u v) (sourceEdges b) (fun i _ => not_isDiag_endsOf huv i)
    (marks x) hb.2.2.2 hne
  have hcomp : subCount u v b {x (false, false), x h}
      = #((sourceEdges b).powerset.filter fun K => sources (endsOf u v) K
        = marks x ∆ {x (false, false), x h}) := by
    unfold subCount
    refine Finset.card_nbij' (fun K => sourceEdges b \ K) (fun K => sourceEdges b \ K) ?_ ?_ ?_ ?_
    all_goals intro K hK
    all_goals simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hK ⊢
    · refine ⟨Finset.sdiff_subset, ?_⟩
      rw [← symmDiff_of_ge hK.1, sources_symmDiff, hb.2.2.2, hK.2]
    · refine ⟨Finset.sdiff_subset, ?_⟩
      rw [← symmDiff_of_ge hK.1, sources_symmDiff, hb.2.2.2, hK.2, symmDiff_symmDiff_cancel_left]
    · exact Finset.sdiff_sdiff_eq_self hK.1
    · exact Finset.sdiff_sdiff_eq_self hK.1
  rw [hcomp, hsw]
  unfold subCount
  by_cases h1 : Q (sourceEdges b) <;> by_cases h2 : Joined u v x h (sourceEdges b) <;>
    simp [h1, h2]

omit [Fintype ι] [DecidableEq ι] in
open Classical in
/-- The first mark is joined to one other mark or to all of them. -/
lemma joined_cases {u v : ι → V} (huv : ∀ e, u e ≠ v e) {x : Colour → V}
    (hx : Function.Injective x) {m : Finset ι} (hm : sources (endsOf u v) m = marks x) :
    Even #{i | Joined u v x i m} := by
  have h := sum_deg_comp_even (endsOf u v) m (fun i _ => not_isDiag_endsOf huv i)
    (x (false, false))
  rw [Finset.even_sum_iff_even_card_odd] at h
  have e : (compOf (endsOf u v) m (x (false, false))).filter
      (fun y => Odd (degK (endsOf u v) m y))
      = (univ.filter fun i => Joined u v x i m).image x := by
    ext y
    have hy : Odd (degK (endsOf u v) m y) ↔ ∃ i, x i = y := by
      rw [← mem_sources, hm]; simp [marks]
    simp only [Finset.mem_filter, mem_compOf, hy, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, i, rfl⟩; exact ⟨i, h1, rfl⟩
    · rintro ⟨i, h1, rfl⟩; exact ⟨h1, i, rfl⟩
  rw [e, Finset.card_image_of_injective _ hx] at h
  convert h

/-- The number of meeting colourings is the same for the three types of pairs. -/
theorem meetCount_split {u v : ι → V} (huv : ∀ e, u e ≠ v e) {x : Colour → V}
    (hx : Function.Injective x) {h : Colour} (hh : h ≠ (false, false)) :
    countWith u v x (split h) (fun m => ∀ i, Joined u v x i m) = meetCount u v x := by
  classical
  rw [meetCount, countWith_split huv hx hh, countWith_together huv hx]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  exact propext ⟨fun h' => h'.1, fun h' => ⟨h', h' h⟩⟩

/-- Meeting colourings are colourings. -/
theorem meetCount_le {u v : ι → V} (huv : ∀ e, u e ≠ v e) {x : Colour → V}
    (hx : Function.Injective x) {h : Colour} (hh : h ≠ (false, false)) :
    meetCount u v x ≤ colourCount u v x (split h) := by
  classical
  rw [← meetCount_split huv hx hh, ← countWith_true]
  exact countWith_mono _ _ _ _ fun _ _ => trivial

/-- **Switching at a fixed total.** The colourings with all marks in one colour, plus twice the
meeting colourings, are as many as the colourings of the three types of pairs. -/
theorem colourCount_together_add {u v : ι → V} (huv : ∀ e, u e ≠ v e) {x : Colour → V}
    (hx : Function.Injective x) :
    colourCount u v x together + 2 * meetCount u v x
      = colourCount u v x (split (true, false)) + colourCount u v x (split (false, true))
        + colourCount u v x (split (true, true)) := by
  classical
  rw [← countWith_true, ← countWith_true, ← countWith_true, ← countWith_true, meetCount,
    countWith_split huv hx (by decide), countWith_split huv hx (by decide),
    countWith_split huv hx (by decide), countWith_together huv hx, countWith_together huv hx,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [mergedGood, Finset.mem_filter, Finset.mem_univ, true_and, markSet_together hx,
    ite_true] at hb
  have hj := joined_cases huv hx hb.2.2.2
  have h0 : Joined u v x (false, false) (sourceEdges b) := Relation.ReflTransGen.refl
  rw [Finset.card_filter, Fintype.sum_prod_type] at hj
  simp only [Fintype.sum_bool, h0, ite_true] at hj
  simp only [true_and, ite_true, Prod.forall, Bool.forall_bool, h0]
  by_cases h1 : Joined u v x (true, false) (sourceEdges b) <;>
  by_cases h2 : Joined u v x (false, true) (sourceEdges b) <;>
  by_cases h3 : Joined u v x (true, true) (sourceEdges b) <;>
  simp only [h1, h2, h3, ite_true, ite_false, and_true, and_false, and_self] at hj ⊢ <;>
  first | omega | (exact absurd hj (by decide))

/-- **The three pairings inequality.** Two different types of pairs satisfy
`R h * R h' ≤ T (R h + R h')`, where `T` counts the meeting colourings. -/
theorem colourCount_mul_le {u v : ι → V} (huv : ∀ e, u e ≠ v e) {x : Colour → V}
    (hx : Function.Injective x) {h h' : Colour} (hh : h ≠ (false, false))
    (hh' : h' ≠ (false, false)) (hne : h ≠ h') :
    colourCount u v x (split h) * colourCount u v x (split h')
      ≤ meetCount u v x * (colourCount u v x (split h) + colourCount u v x (split h')) := by
  have hq := sq_colourCount_together_le u v x
  have hs := colourCount_together_add huv hx
  have t1 := meetCount_le huv hx (h := (true, false)) (by decide)
  have t2 := meetCount_le huv hx (h := (false, true)) (by decide)
  have t3 := meetCount_le huv hx (h := (true, true)) (by decide)
  have key : ∀ L T a b c : ℕ, L ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 → L + 2 * T = a + b + c → T ≤ a →
      T ≤ b → T ≤ c → a * b ≤ T * (a + b) ∧ a * c ≤ T * (a + c) ∧ b * c ≤ T * (b + c) := by
    intro L T a b c h1 h2 ha hb hc
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hc
    obtain rfl : L = T + a + b + c := by omega
    have : a * b + a * c + b * c ≤ T * T := by nlinarith
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * c),
      Nat.zero_le (b * c)]
  obtain ⟨k1, k2, k3⟩ := key _ _ _ _ _ hq hs t1 t2 t3
  rcases h with ⟨_ | _, _ | _⟩ <;> rcases h' with ⟨_ | _, _ | _⟩ 
  any_goals first | exact absurd rfl hh | exact absurd rfl hh' | exact absurd rfl hne
  · rw [mul_comm, add_comm]; exact k1
  · exact k3
  · exact k1
  · exact k2
  · rw [mul_comm, add_comm]; exact k3
  · rw [mul_comm, add_comm]; exact k2

end StatMech.Ising.FourCurrents
