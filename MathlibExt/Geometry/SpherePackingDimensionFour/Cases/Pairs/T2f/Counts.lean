/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Pair2624Explicit
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.MeanData

/-!
# The counts of the slices 2.430-2.445 of the pair (26,24) as pair rows (G3e)

The deposit's `count_part` (`checker/marked/two_class/products.py`) adds to the row of type `(0,1)`
one term `κ(w)(m − 24 [x > q'] J(u))` per count row `[m, D q', D v', c, f]` of the file's `lat`,
for the two outer points as poles (`lem:poleterms`). Here:

* `countRowA`, `addCountA`: the pair row `R + c(b)(K − N J(x, a))` and the rows with it.
* `pairMean_countRowA`: when `s ≠ p` and `n_s K = N J̄` (`N` the number of pairs of type
  `(s, p)`), the mean of the new row is the old mean plus `Σ_{j of class p} Count j s J̄ J c`.
* `count_step`: adding these counts keeps `IsCertificateF2`, `RowIdentity` and `DomainsContain`,
  once each count is a term of `IsTermF2`; `RowsBounded` and `BoundNegative` are asked of the final
  rows.
* `poleCountOK_bent`, `countCoef_bent`, `termB_bent`, `termC_bent`: the terms `countBS` /
  `countCS` of `IsTermF2` for `bentSys` with either outer point as pole, from `b₀₀ = ½`, `γ₀₀ ≥ 0`,
  the pole cosines `< 1` and the mark sum `Σ_{inner} u_i ≤ 1 − ℓ₀ − ℓ` (`ufl_inner_sum`).
* `parts2_ofM`: `Parts2` for the rows of G3b's `markedData_ofM`, without their bounds, so that the
  counts can be added before `RowsBounded` is asked.
* `Jlin`, `countRowA_le`: the deposit's rows use `J = 1 − u/v'` uncut; the cut `J = (1 − u/v')₊`
  of `Jc` is larger, so a bound on the uncut row bounds the cut one.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace D4Packing.CasePairs.T2f.Counts

open Finset D4Packing.PackingBounds D4Packing.Marked D4Packing.MarkedExplicit D4Packing.CasePairs
  D4Packing.CasePairsData D4Packing.Cases
open scoped Classical

section generic

variable {C ι : Type} [Fintype C] [Fintype ι] [DecidableEq C]

/-- The pair row `ρ` plus `c(b)(K − N J(x, a))`. -/
noncomputable def countRowA (K N : ℝ) (c : ℝ → ℝ) (J : ℝ → ℝ → ℝ) (ρ : PairRow C) : PairRow C :=
  ⟨ρ.r, ρ.s, fun y a b => ρ.R y a b + c b * (K - N * J y a), ρ.D, ρ.L⟩

/-- The rows `P` with the count added to the rows of type `(s, p)`. -/
noncomputable def addCountA (P : List (PairRow C)) (s p : C) (K N : ℝ) (c : ℝ → ℝ)
    (J : ℝ → ℝ → ℝ) : List (PairRow C) :=
  P.map fun ρ => if ρ.r = s ∧ ρ.s = p then countRowA K N c J ρ else ρ

/-- The pairs of type `(s, p)`, `s ≠ p`, are the `(i, j)` with `i` of class `s`, `j` of class
    `p`. -/
theorem sum_pairTuples_ne (S : System C ι) {s p : C} (hsp : s ≠ p) (f : ι → ι → ℝ) :
    ∑ q ∈ S.pairTuples s p, f q.1 q.2 =
      ∑ j ∈ univ.filter (fun j => S.cls j = p), ∑ i ∈ univ.filter (fun i => S.cls i = s), f i j
          := by
  rw [Finset.sum_comm, ← Finset.sum_product']
  apply Finset.sum_congr
  · ext ⟨i, j⟩
    simp only [System.pairTuples, mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨_, hi, hj⟩; exact ⟨hi, hj⟩
    · rintro ⟨hi, hj⟩
      refine ⟨fun e => hsp ?_, hi, hj⟩
      rw [← hi, ← hj, e]
  · intro _ _; rfl

/-- The number of pairs of type `(s, p)`, `s ≠ p`. -/
theorem card_pairTuples_ne (S : System C ι) {s p : C} (hsp : s ≠ p) :
    ((S.pairTuples s p).card : ℝ) =
      ((univ.filter (fun i => S.cls i = s)).card : ℝ) *
        ((univ.filter (fun j => S.cls j = p)).card : ℝ) := by
  have e := sum_pairTuples_ne S hsp (fun _ _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at e
  rw [e, mul_comm]

/-- The mean of the row with the count: the old mean plus `Σ_{j of class p} Count j s J̄ J c`. -/
theorem pairMean_countRowA (S : System C ι) (ρ : PairRow C) (hsp : ρ.r ≠ ρ.s)
    (hne : (S.pairTuples ρ.r ρ.s).Nonempty) (Jbar K : ℝ) (c : ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hK : ((univ.filter (fun i => S.cls i = ρ.r)).card : ℝ) * K =
      ((S.pairTuples ρ.r ρ.s).card : ℝ) * Jbar) (x : ι → E4) (u : ι → ℝ) :
    S.pairMean (countRowA K ((S.pairTuples ρ.r ρ.s).card : ℝ) c J ρ) x u =
      S.pairMean ρ x u +
        ∑ j ∈ univ.filter (fun j => S.cls j = ρ.s), S.Count j ρ.r Jbar J c x u := by
  set N : ℝ := ((S.pairTuples ρ.r ρ.s).card : ℝ)
  have hN : N ≠ 0 := by
    simp only [N]; exact_mod_cast (Finset.card_pos.2 hne).ne'
  unfold System.pairMean countRowA
  simp only
  rw [sum_add_distrib, add_div]
  congr 1
  rw [sum_pairTuples_ne S hsp (fun i j => c (u j) * (K - N * J (inner ℝ (x i) (x j)) (u i)))]
  rw [div_eq_iff hN, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [System.Count, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [Finset.mul_sum]
  have e : (((univ.filter (fun i => S.cls i = ρ.r)).card : ℝ)) * (c (u j) * K) =
      c (u j) * Jbar * N := by
    simp only [N] at hK ⊢; rw [mul_left_comm, hK]; ring
  rw [e, sub_mul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr (by ext; simp) fun i _ => ?_
  ring

/-- `IsCertificateF2`, `RowIdentity` and `DomainsContain`: the three parts of `MarkedData2` that
mention neither the bounds nor the constant's sign. -/
def Parts2 (S : System C ι) (Υ : (ι → E4) → (ι → ℝ) → ℝ) (c : ℝ) (P : List (PairRow C))
    (T : List (TripleRow C)) : Prop :=
  IsCertificateF2 S Υ ∧ RowIdentity S Υ c P T ∧ DomainsContain S P T

theorem Parts2.toData2 {S : System C ι} {Υ : (ι → E4) → (ι → ℝ) → ℝ} {c : ℝ}
    {P : List (PairRow C)} {T : List (TripleRow C)} (h : Parts2 S Υ c P T)
    (hR : RowsBounded P T) (hN : BoundNegative c P T) : MarkedData2 S Υ c P T :=
  ⟨h.1, h.2.1, h.2.2, hR, hN⟩

open D4Packing.MarkedBridge in
/-- **`Parts2` from G3b's data** (`markedData_ofM` without `RowsBounded` and `BoundNegative`). -/
theorem parts2_ofM (S : System C ι) (hS : S.MarksOK) (D : FormDataM C) (M : MoveData C)
    (cap : C → C → ℝ → ℝ → ℝ) (Lp : C × C → ℝ) (Lt : C × C × C → ℝ) (c : ℝ)
    (hpos : ∀ r, 0 < S.h r)
    (hQ : ∀ k < D.fd.K, (D.fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < D.fd.nr α r → (D.fd.Fm α r k).PosSemidef)
    (hD : ∀ δ, D.mode = .disc δ →
      CapsS3 S ∧ ∀ k < D.fd.K, S.DiscountOK (k + 1) fun r => (δ (k + 1) r : ℝ))
    (hM : ∀ m ∈ D.moms, ∀ u ∈ S.U, 0 ≤ m.eval S u)
    (hβ : ∀ r s a b, 0 ≤ a → a ≤ S.h r → 0 ≤ b → b ≤ S.h s → S.β r s a b ≤ cap r s a b)
    (hP : ∀ p ∈ M.ps, (S.pairTuples p.1 p.2).Nonempty)
    (hT : ∀ t ∈ M.ts, (S.tripleTuples t.1 t.2.1 t.2.2).Nonempty)
    (hWP : ∀ i j, i ≠ j → wP M.ps (S.cls i) (S.cls j) = 1)
    (hWT : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → wT M.ts (S.cls i) (S.cls j) (S.cls l) = 1)
    (hside : ∀ t ∈ M.ts, ∀ e, (M.ps.map fun p => ind (sideT t e = p)).sum = 1)
    (hW : ∀ p ∈ M.ps, ∀ q, MarkedBridge.ncl S.cls q - ind (p.1 = q) - ind (p.2 = q) = 0 ∨ wE
        M.ts p q = 1)
    (hc : c + M.lam = D.c0 + ∑ q, MarkedBridge.ncl S.cls q * D.G1M S q 0)
    (hS1 : ∀ q, MarkedBridge.ncl S.cls q ≠ 0 →
      (shC M q - mgC M q) / MarkedBridge.ncl S.cls q = D.G1M S q 1 - D.G1M S q 0 + M.lam) :
    Parts2 S (D.ups S) c (pairRowsG S (D.G2M S) M (pairD S.h cap) Lp)
      (tripleRowsG S (D.fd.G3 S) M (tripleD S.h cap) Lt) := by
  obtain ⟨ts, hts, hsum⟩ := D.isCertificateF S hpos hQ hF hD hM
  exact ⟨⟨ts, fun t ht => .base (hts t ht), hsum⟩,
    rowIdentity_of_decomp S (D.decomp S hpos) (D.affine1_G1M S) M _ Lp _ Lt c hP hT hWP hWT
      hside hW hc hS1,
    domainsContain_G S hS _ _ M cap Lp Lt hβ⟩

theorem lsum_add_ite {α : Type} (P : List α) (f : α → ℝ) (g : α → Prop) [DecidablePred g]
    (X : ℝ) :
    (P.map fun a => f a + (if g a then (1 : ℝ) else 0) * X).sum =
      (P.map f).sum + (P.map fun a => if g a then (1 : ℝ) else 0).sum * X := by
  induction P with
  | nil => simp
  | cons a P ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **One count with every point of class `p` as pole.** If each `Count j s J̄ J c` (`j` of class
`p`) is a term of `IsTermF2`, then adding their sum to `Υ` and `c(b)(K − N J)` to the one row of
type `(s, p)` keeps `Parts2`. -/
theorem count_step (S : System C ι) {Υ : (ι → E4) → (ι → ℝ) → ℝ} {c0 : ℝ}
    {P : List (PairRow C)} {T : List (TripleRow C)} (H : Parts2 S Υ c0 P T)
    {s p : C} (hsp : s ≠ p) (Jbar K : ℝ) (c : ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hK : ((univ.filter (fun i => S.cls i = s)).card : ℝ) * K =
      ((S.pairTuples s p).card : ℝ) * Jbar)
    (hone : (P.map fun ρ => if ρ.r = s ∧ ρ.s = p then (1 : ℝ) else 0).sum = 1)
    (hterm : ∀ j, S.cls j = p → IsTermF2 S (S.Count j s Jbar J c)) :
    Parts2 S (fun x u => Υ x u + ∑ j ∈ univ.filter (fun j => S.cls j = p), S.Count j s Jbar J c x u)
      c0 (addCountA P s p K ((S.pairTuples s p).card : ℝ) c J) T := by
  obtain ⟨⟨ts, hts, hΥ⟩, hI, hD⟩ := H
  set N : ℝ := ((S.pairTuples s p).card : ℝ)
  have hrs : ∀ ρ' ∈ addCountA P s p K N c J, ∃ ρ ∈ P, ρ'.r = ρ.r ∧ ρ'.s = ρ.s ∧ ρ'.D = ρ.D := by
    intro ρ' hρ'
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hρ'
    refine ⟨ρ, hρ, ?_⟩
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have hsp' : ∀ ρ ∈ P, ρ.r = s ∧ ρ.s = p → (S.pairTuples s p).Nonempty := by
    intro ρ hρ ⟨h1, h2⟩; have := hI.1 ρ hρ; rwa [h1, h2] at this
  refine ⟨⟨ts ++ (univ.filter (fun j => S.cls j = p)).toList.map
      (fun j => S.Count j s Jbar J c), ?_, ?_⟩, ⟨?_, hI.2.1, ?_⟩, ⟨?_, hD.2⟩⟩
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact hts t ht
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
      exact hterm j (mem_filter.1 (mem_toList.1 hj)).2
  · intro x u
    rw [List.map_append, List.sum_append, ← hΥ, List.map_map]
    change Υ x u + _ = Υ x u + _
    congr 1
    simp only [Function.comp_def]
    rw [Finset.sum_map_toList]
  · intro ρ' hρ'
    obtain ⟨ρ, hρ, hr, hs, _⟩ := hrs ρ' hρ'
    rw [hr, hs]; exact hI.1 ρ hρ
  · intro x u hx hu
    have hmap : ((addCountA P s p K N c J).map fun ρ => S.pairMean ρ x u) =
        P.map fun ρ => S.pairMean ρ x u + (if ρ.r = s ∧ ρ.s = p then (1 : ℝ) else 0) *
          ∑ j ∈ univ.filter (fun j => S.cls j = p), S.Count j s Jbar J c x u := by
      unfold addCountA
      rw [List.map_map]
      refine List.map_congr_left fun ρ hρ => ?_
      simp only [Function.comp_apply]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        have hne := hsp' ρ hρ ⟨h1, h2⟩
        have e := pairMean_countRowA S ρ (by rw [h1, h2]; exact hsp) (by rw [h1, h2]; exact hne)
          Jbar K c J (by rw [h1, h2]; exact hK) x u
        rw [h1, h2] at e
        rw [e]; ring
      · ring
    change Υ x u + _ = _
    rw [hI.2.2 x u hx hu, hmap, lsum_add_ite, hone]
    ring
  · intro ρ' hρ'
    obtain ⟨ρ, hρ, hr, hs, hd⟩ := hrs ρ' hρ'
    rw [hr, hs, hd]; exact hD.1 ρ hρ

/-- The rows keep their bounds `L`. -/
theorem addCountA_L (P : List (PairRow C)) (s p : C) (K N : ℝ) (c : ℝ → ℝ) (J : ℝ → ℝ → ℝ) :
    ((addCountA P s p K N c J).map fun ρ => ρ.L) = P.map fun ρ => ρ.L := by
  unfold addCountA
  rw [List.map_map]
  refine List.map_congr_left fun ρ _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- The rows keep their types. -/
theorem addCountA_types (P : List (PairRow C)) (s p : C) (K N : ℝ) (c : ℝ → ℝ)
    (J : ℝ → ℝ → ℝ) :
    ((addCountA P s p K N c J).map fun ρ => if ρ.r = s ∧ ρ.s = p then (1 : ℝ) else 0) =
      P.map fun ρ => if ρ.r = s ∧ ρ.s = p then (1 : ℝ) else 0 := by
  unfold addCountA
  rw [List.map_map]
  refine List.map_congr_left fun ρ _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp_all [countRowA]

/-- A count of the list: `J̄`, the coefficient `c(u_*)` and `J`. -/
structure CountSpec where
  Jbar : ℝ
  c : ℝ → ℝ
  J : ℝ → ℝ → ℝ

/-- The rows with every count of the list added to the rows of type `(s, p)`, `K = Kf J̄`. -/
noncomputable def addCountsP (s p : C) (Kf : ℝ → ℝ) (N : ℝ) :
    List (PairRow C) → List CountSpec → List (PairRow C)
  | P, [] => P
  | P, k :: L => addCountsP s p Kf N (addCountA P s p (Kf k.Jbar) N k.c k.J) L

/-- The sum of the counts of the list, every point of class `p` as pole. -/
noncomputable def countsSum (S : System C ι) (s p : C) (L : List CountSpec) (x : ι → E4)
    (u : ι → ℝ) : ℝ :=
  (L.map fun k => ∑ j ∈ univ.filter (fun j => S.cls j = p), S.Count j s k.Jbar k.J k.c x u).sum

/-- **The counts of a list**, by `count_step` once per count. -/
theorem counts_steps (S : System C ι) {s p : C} (hsp : s ≠ p) (Kf : ℝ → ℝ)
    (hK : ∀ Jbar, ((univ.filter (fun i => S.cls i = s)).card : ℝ) * Kf Jbar =
      ((S.pairTuples s p).card : ℝ) * Jbar) :
    ∀ (L : List CountSpec), (∀ k ∈ L, ∀ j, S.cls j = p → IsTermF2 S (S.Count j s k.Jbar k.J k.c)) →
    ∀ {Υ : (ι → E4) → (ι → ℝ) → ℝ} {c0 : ℝ} {P : List (PairRow C)} {T : List (TripleRow C)},
    Parts2 S Υ c0 P T →
    (P.map fun ρ => if ρ.r = s ∧ ρ.s = p then (1 : ℝ) else 0).sum = 1 →
    Parts2 S (fun x u => Υ x u + countsSum S s p L x u) c0
      (addCountsP s p Kf ((S.pairTuples s p).card : ℝ) P L) T
  | [], _, Υ, c0, P, T, H, _ => by
    simpa [countsSum, addCountsP] using H
  | k :: L, hL, Υ, c0, P, T, H, hone => by
    have H1 := count_step S H hsp k.Jbar (Kf k.Jbar) k.c k.J (hK k.Jbar) hone
      (hL k List.mem_cons_self)
    have H2 := counts_steps S hsp Kf hK L (fun k' hk' => hL k' (List.mem_cons_of_mem k hk')) H1
      (by rw [addCountA_types]; exact hone)
    simp only [addCountsP]
    convert H2 using 2
    rename_i x u
    simp only [countsSum, List.map_cons, List.sum_cons]
    ring_nf

end generic

/-! ### The uncut `J` of the deposit's rows -/

/-- `J(x, u) = [x > q'](1 − u/v')`, uncut, as in the deposit's `count_part`. -/
noncomputable def Jlin (q v : ℝ) (x u : ℝ) : ℝ := if q < x then 1 - u / v else 0

theorem Jlin_le_Jc (q v x u : ℝ) : Jlin q v x u ≤ Jc q v x u := by
  unfold Jlin Jc; split_ifs <;> simp

/-- The row with the cut `J` is at most the row with the uncut one, where `c(b) ≥ 0`. -/
theorem countRowA_le {C : Type} (K N : ℝ) (hN : 0 ≤ N) (c : ℝ → ℝ) (ρ : PairRow C) (q v y a b : ℝ)
    (hc : 0 ≤ c b) :
    (countRowA K N c (Jc q v) ρ).R y a b ≤ (countRowA K N c (Jlin q v) ρ).R y a b := by
  simp only [countRowA]
  have := Jlin_le_Jc q v y a
  have : N * Jlin q v y a ≤ N * Jc q v y a := mul_le_mul_of_nonneg_left this hN
  nlinarith [mul_le_mul_of_nonneg_left this hc]

/-! ### The terms for `bentSys` -/

section bent

variable {h : Fin 2 → ℝ} {ℓ0 ℓ : ℝ} {b w γ : Fin 2 → Fin 2 → ℝ}

theorem cls_pole {pole : Fin 26} (hp : cls26 pole = 1) : (bentSys h ℓ0 ℓ b w γ).cls pole = 1 := hp

/-- `PoleCountOK` for an outer pole and the inner class, with `α₀ = w₀₀`. -/
theorem poleCountOK_bent {pole : Fin 26} (hp : cls26 pole = 1) (hb : b 0 0 = 1 / 2)
    (hγ : 0 ≤ γ 0 0) (hw : 0 < w 0 0) (hγ1 : 0 ≤ γ 0 1) (hw01 : 0 ≤ w 0 1) (hw10 : 0 ≤ w 1 0)
    (hcos : b 0 1 + w 0 1 * h 0 + w 1 0 * h 1 < 1) :
    PoleCountOK (bentSys h ℓ0 ℓ b w γ) pole 0 (w 0 0) := by
  refine ⟨?_, hw, ?_, ?_⟩
  · change cls26 pole ≠ 0; rw [hp]; decide
  · intro a a' _ _ _ _
    change bentRHS (b 0 0) (w 0 0 * a + w 0 0 * a') (γ 0 0) _ ≤ _
    unfold bentRHS
    rw [hb]
    nlinarith [le_max_right (w 0 0 * a + w 0 0 * a' - tb h w 0 0) 0,
      mul_nonneg hγ (le_max_right (w 0 0 * a + w 0 0 * a' - tb h w 0 0) 0)]
  · intro a a' ha0 ha1 hb0 hb1
    have hc : (bentSys h ℓ0 ℓ b w γ).cls pole = 1 := hp
    rw [hc] at hb1 ⊢
    have hb1' : a' ≤ h 1 := hb1
    change bentRHS (b 0 1) (w 0 1 * a + w 1 0 * a') (γ 0 1) _ < 1
    unfold bentRHS
    have ha1' : a ≤ h 0 := ha1
    nlinarith [mul_nonneg hγ1 (le_max_right (w 0 1 * a + w 1 0 * a' - tb h w 0 1) 0),
      mul_le_mul_of_nonneg_left ha1' hw01, mul_le_mul_of_nonneg_left hb1' hw10]

/-- An affine coefficient `α + β t` that is `≥ 0` at `t = 0` and `t = ū₁` is a `CountCoef` for an
outer pole. -/
theorem countCoef_bent {pole : Fin 26} (hp : cls26 pole = 1) (α β : ℝ) (h0 : 0 ≤ α)
    (h1 : 0 ≤ α + β * h 1) :
    D4Packing.Engine.CountCoef (bentSys h ℓ0 ℓ b w γ).toSysS pole (fun t => α + β * t) := by
  refine Or.inr ⟨α, β, fun _ => rfl, fun u hu => ?_⟩
  obtain ⟨⟨hb, _⟩, _⟩ := hu
  obtain ⟨hu0, hu1⟩ := hb pole
  rw [hp] at hu1
  have hh : 0 ≤ h 1 := le_trans hu0 hu1
  rcases le_or_gt 0 β with hβ | hβ
  · nlinarith [mul_nonneg hβ hu0]
  · -- `α + β u` is above the chord between `0` and `ū₁`
    rcases eq_or_lt_of_le hh with e | hpos
    · rw [← e] at hu1; have : u pole = 0 := le_antisymm hu1 hu0; rw [this]; simpa
    · have : β * u pole ≥ β * h 1 := by nlinarith
      linarith

theorem inner_sum_bent (h : Fin 2 → ℝ) (ℓ0 ℓ : ℝ) (b w γ : Fin 2 → Fin 2 → ℝ) :
    ∀ u ∈ (bentSys h ℓ0 ℓ b w γ).U,
      ∑ i ∈ univ.filter (fun i => (bentSys h ℓ0 ℓ b w γ).cls i = 0), u i ≤ 1 - ℓ0 - ℓ :=
  fun _ hu => ufl_inner_sum hu

/-- The count of Lemma C.4 (b) (`v' = 0`, `J = [x > q']`, `J̄ = m`) with an outer pole. -/
theorem termB_bent {pole : Fin 26} (hp : cls26 pole = 1) (hb : b 0 0 = 1 / 2)
    (hγ : 0 ≤ γ 0 0) (hw : 0 < w 0 0) (hγ1 : 0 ≤ γ 0 1) (hw01 : 0 ≤ w 0 1) (hw10 : 0 ≤ w 1 0)
    (hcos : b 0 1 + w 0 1 * h 0 + w 1 0 * h 1 < 1) (hS : 0 < 1 - ℓ0 - ℓ) (hS1 : 1 - ℓ0 - ℓ ≤ 1)
    (α β : ℝ) (h0 : 0 ≤ α) (h1 : 0 ≤ α + β * h 1) (q : ℝ) (m : ℕ)
    (hct : D4Packing.Radial.CountTest q m (w 0 0 * (1 - ℓ0 - ℓ))) :
    IsTermF2 (bentSys h ℓ0 ℓ b w γ)
      ((bentSys h ℓ0 ℓ b w γ).Count pole 0 (m : ℝ) (Jb q) (fun t => α + β * t)) :=
  .countBS pole 0 (w 0 0) (poleCountOK_bent hp hb hγ hw hγ1 hw01 hw10 hcos) _
    (countCoef_bent hp α β h0 h1) q m (1 - ℓ0 - ℓ) hS hS1
    (fun u hu => by convert inner_sum_bent h ℓ0 ℓ b w γ u hu) hct

/-- The count of Lemma C.5 (a) (`v' > 0`, `J = [x > q'](1 − u/v')₊`, `J̄ = 6`) with an outer
    pole. -/
theorem termC_bent {pole : Fin 26} (hp : cls26 pole = 1) (hb : b 0 0 = 1 / 2)
    (hγ : 0 ≤ γ 0 0) (hw : 0 < w 0 0) (hγ1 : 0 ≤ γ 0 1) (hw01 : 0 ≤ w 0 1) (hw10 : 0 ≤ w 1 0)
    (hcos : b 0 1 + w 0 1 * h 0 + w 1 0 * h 1 < 1) (hS : 0 < 1 - ℓ0 - ℓ) (hS1 : 1 - ℓ0 - ℓ ≤ 1)
    (α β : ℝ) (h0 : 0 ≤ α) (h1 : 0 ≤ α + β * h 1) (q v : ℝ) (hv : 0 < v)
    (h7 : D4Packing.Radial.CountTest q 7 (w 0 0 * (1 - ℓ0 - ℓ)))
    (h6 : D4Packing.Radial.CountTest q 6 (w 0 0 * v)) :
    IsTermF2 (bentSys h ℓ0 ℓ b w γ)
      ((bentSys h ℓ0 ℓ b w γ).Count pole 0 6 (Jc q v) (fun t => α + β * t)) :=
  .countCS pole 0 (w 0 0) (poleCountOK_bent hp hb hγ hw hγ1 hw01 hw10 hcos) _
    (countCoef_bent hp α β h0 h1) q v (1 - ℓ0 - ℓ) hS hS1
    (fun u hu => by convert inner_sum_bent h ℓ0 ℓ b w γ u hu) hv h7 h6

/-- The class sizes of (26,24): 24 inner points, 48 pairs of type `(0, 1)`. -/
theorem card_inner_nat : (univ.filter (fun i : Fin 26 => cls26 i = 0)).card = 24 := by decide

theorem card_outer_nat : (univ.filter (fun i : Fin 26 => cls26 i = 1)).card = 2 := by decide

theorem card_inner : ((univ.filter (fun i : Fin 26 => cls26 i = 0)).card : ℝ) = 24 := by
  rw [card_inner_nat]; norm_num

theorem bent_cls (i : Fin 26) : (bentSys h ℓ0 ℓ b w γ).cls i = cls26 i := rfl

theorem card_bent0 :
    ((univ.filter (fun i => (bentSys h ℓ0 ℓ b w γ).cls i = 0)).card : ℝ) = 24 := by
  have e : (univ.filter (fun i => (bentSys h ℓ0 ℓ b w γ).cls i = 0)).card = 24 := by
    convert card_inner_nat using 3; rfl
  rw [e]; norm_num

theorem card_bent1 :
    ((univ.filter (fun i => (bentSys h ℓ0 ℓ b w γ).cls i = 1)).card : ℝ) = 2 := by
  have e : (univ.filter (fun i => (bentSys h ℓ0 ℓ b w γ).cls i = 1)).card = 2 := by
    convert card_outer_nat using 3; rfl
  rw [e]; norm_num

theorem card_pairs01 :
    (((bentSys h ℓ0 ℓ b w γ).pairTuples 0 1).card : ℝ) = 48 := by
  rw [card_pairTuples_ne _ (by decide : (0 : Fin 2) ≠ 1)]
  have e := congrArg₂ (· * ·) (card_bent0 (h := h) (ℓ0 := ℓ0) (ℓ := ℓ) (b := b) (w := w) (γ := γ))
    (card_bent1 (h := h) (ℓ0 := ℓ0) (ℓ := ℓ) (b := b) (w := w) (γ := γ))
  rw [show (48 : ℝ) = 24 * 2 by norm_num, ← e]

/-- `n₀ K = N J̄` with `K = 2 J̄`. -/
theorem hK_bent (Jbar : ℝ) :
    ((univ.filter (fun i => (bentSys h ℓ0 ℓ b w γ).cls i = 0)).card : ℝ) * (2 * Jbar) =
      (((bentSys h ℓ0 ℓ b w γ).pairTuples 0 1).card : ℝ) * Jbar := by
  rw [card_pairs01]
  have e := card_bent0 (h := h) (ℓ0 := ℓ0) (ℓ := ℓ) (b := b) (w := w) (γ := γ)
  rw [show (48 : ℝ) * Jbar = 24 * (2 * Jbar) by ring, ← e]

end bent

end D4Packing.CasePairs.T2f.Counts
