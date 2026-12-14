/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.NumberTheory.HyperLeonardoPRec
public import MathlibExt.NumberTheory.IncompleteLeonardoP
public import MathlibExt.NumberTheory.IncompleteLeonardoPBinomialSum
public import MathlibExt.NumberTheory.IncompleteLeonardoPPartialSum
public import MathlibExt.NumberTheory.LeonardoP
public import MathlibExt.NumberTheory.LeonardoPClosed
public import MathlibExt.NumberTheory.LeonardoPTilings
public import MathlibExt.NumberTheory.LeonardoPTilingsCardLeonardoPTilings
public import MathlibExt.NumberTheory.LucasLeonardoPFromLucas
public import MathlibExt.NumberTheory.LucasLeonardoPIdentity
public import MathlibExt.NumberTheory.LucasLeonardoPPrefixSum
public import MathlibExt.NumberTheory.LucasLeonardoPStrideSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Leonardo `p`-numbers and Lucas–Leonardo `p`-numbers: closed results

Proves all six remaining theorems from Amine Belkhir and Elif Tan, *Combinatorial Insights into
Leonardo `p`-Numbers and Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57
(<https://math.colgate.edu/~integers/z57/z57.pdf>):

* `leonardoPK_self_homogeneous` (Proposition 2)
* `leonardoPK_eq_incomplete_add_hyper` (Proposition 11)
* `card_lucasLeonardoBracelets` (Proposition 12)
* `incompleteLucasLeonardoP_succ` (Proposition 17)
* `sum_choose_mul_incompleteLucasLeonardoP` (Proposition 18)
* `hyperLucasLeonardoP_eq` (Proposition 19)
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.NumberTheory.LeonardoPWanted

/-! ### Proposition 2: Homogeneous recurrence for Leonardo `p`-numbers -/

/-- **Homogeneous recurrence for the Leonardo $p$-numbers.** Let $p \ge 1$ and write
$\mathcal{L}_{p,n}$ for the Leonardo $p$-number $\mathcal{L}_{p,p}(n)$, the generalized Leonardo
$p$-number with $k = p$. Then $\mathcal{L}_{p,n} = \mathcal{L}_{p,n-1} + \mathcal{L}_{p,n-p} -
\mathcal{L}_{p,n-2p-1}$ for every $n \ge 2p + 1$, $\mathcal{L}_{p,i} = 1$ for every $i \le p$,
and $\mathcal{L}_{p,p+j} = (j + 1) + jp$ for every $j$ with $1 \le j \le p$.

Source: Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo `p`-Numbers and
Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57, Proposition 2. -/
public theorem leonardoPK_self_homogeneous (p : ℕ) (hp : 1 ≤ p) :
    (∀ n, 2 * p + 1 ≤ n →
      leonardoPK p p n =
        leonardoPK p p (n - 1) + leonardoPK p p (n - p) - leonardoPK p p (n - 2 * p - 1)) ∧
    (∀ i, i ≤ p → leonardoPK p p i = 1) ∧
    (∀ j, 1 ≤ j → j ≤ p → leonardoPK p p (p + j) = (j : ℤ) + 1 + j * p) := by
  have _ := hp
  refine ⟨?_, fun i hi => leonardoPK_of_le p p i hi, ?_⟩
  · intro n hn
    have h1 := leonardoPK_recurrence p p (n - p - 1)
    have h2 := leonardoPK_recurrence p p (n - 2 * p - 1)
    rw [show p + (n - p - 1) + 1 = n by omega, show p + (n - p - 1) = n - 1 by omega] at h1
    rw [show p + (n - 2 * p - 1) + 1 = n - p by omega,
      show p + (n - 2 * p - 1) = n - p - 1 by omega] at h2
    linear_combination h1 - h2
  · intro j hj1 hjp
    induction j, hj1 using Nat.le_induction with
    | base =>
      have hrec := leonardoPK_recurrence p p 0
      simp only [Nat.add_zero] at hrec
      rw [hrec, leonardoPK_of_le p p p le_rfl, leonardoPK_of_le p p 0 (Nat.zero_le p)]
      push_cast
      ring
    | succ j hj1 ih =>
      have hrec := leonardoPK_recurrence p p j
      rw [show p + (j + 1) = p + j + 1 by omega, hrec, ih (by omega),
        leonardoPK_of_le p p j (by omega)]
      push_cast
      ring

/-! ### Proposition 11: Splitting Leonardo `p`-numbers into incomplete and hyper parts -/

private theorem leonardoPK_eq_incomplete_add_hyper_all (p n k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    leonardoPK p p (n + (p + 1) * k) =
      incompleteLeonardoP p (n + (p + 1) * k) (k - 1) + hyperLeonardoP p n k +
        p * ((n + k).choose k : ℤ) := by
  have hzero := (hyperLeonardoP_rec p hp).2 (n + (p + 1) * k)
  rw [← hzero]
  unfold hyperLeonardoP incompleteLeonardoP
  have hdiv : (n + (p + 1) * k) / (p + 1) = n / (p + 1) + k := by
    rw [Nat.mul_comm (p + 1) k, Nat.add_mul_div_right _ _ (by omega)]
  rw [hdiv, show n / (p + 1) + k + 1 = k + (n / (p + 1) + 1) by omega, Finset.sum_range_add,
    show k - 1 + 1 = k by omega]
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have htail :
      ∑ x ∈ Finset.range (n / (p + 1) + 1),
          ((n + (p + 1) * k - p * (k + x)).choose (k + x) : ℤ) =
        ∑ i ∈ Finset.range (n / (p + 1) + 1), ((n + k - p * i).choose (i + k) : ℤ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : n + (p + 1) * k - p * (k + i) = n + k - p * i := by
      have : (p + 1) * k = p * k + k := by ring
      have : p * (k + i) = p * k + p * i := by ring
      omega
    rw [h1, Nat.add_comm k i]
  rw [htail]
  ring

/-- **Leonardo p-numbers split into incomplete and hyper parts.** For natural numbers $p \ge 1$,
$n > p$ and $k \ge 1$, let $N = n + (p + 1)k$. Then
$$
\mathcal{L}_{p,N} = \mathcal{L}_{p,N}(k - 1) + \mathcal{L}^{(k)}_{p,n} + p \binom{n + k}{k},
$$
where $\mathcal{L}_{p,N}$ is the Leonardo $p$-number (the generalized Leonardo $p$-numbers with
additive constant $p$: $\mathcal{L}_{p,m} = 1$ for $m \le p$ and
$\mathcal{L}_{p,m} = \mathcal{L}_{p,m-1} + \mathcal{L}_{p,m-p-1} + p$ for $m > p$),
$\mathcal{L}_{p,N}(k - 1)$ is the incomplete Leonardo $p$-number and $\mathcal{L}^{(k)}_{p,n}$ is
the hyper Leonardo $p$-number.

Source: Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo `p`-Numbers and
Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57, Proposition 11. -/
public theorem leonardoPK_eq_incomplete_add_hyper (p n k : ℕ) (hp : 1 ≤ p)
    (hn : p < n) (hk : 1 ≤ k) :
    leonardoPK p p (n + (p + 1) * k) =
      incompleteLeonardoP p (n + (p + 1) * k) (k - 1) + hyperLeonardoP p n k +
        p * ((n + k).choose k : ℤ) := by
  have _ := hn
  exact leonardoPK_eq_incomplete_add_hyper_all p n k hp hk

/-! ### Proposition 12: Counting Lucas–Leonardo bracelets -/

namespace card_lucasLeonardoBracelets_proof

private theorem mem_bracelets {p n : ℕ} {f : BraceletFirstTile p} {bs : List Bool} :
    (f, bs) ∈ lucasLeonardoBracelets p n ↔
      (∀ c l, f = .longTile c l → p + 2 ≤ l) ∧
        f.length + (bs.map fun t => if t then p + 1 else 1).sum = n := by
  simp only [lucasLeonardoBracelets, Set.mem_ofPred_eq]

private theorem firstTile_length_pos {p : ℕ} {f : BraceletFirstTile p}
    (hf : ∀ c l, f = .longTile c l → p + 2 ≤ l) : 1 ≤ f.length := by
  cases f with
  | square => simp [BraceletFirstTile.length]
  | mino _ => simp [BraceletFirstTile.length]
  | shortTile _ _ => simp [BraceletFirstTile.length]
  | longTile c l =>
    have := hf c l rfl
    simp only [BraceletFirstTile.length]
    omega

private theorem bracelets_zero (p : ℕ) : lucasLeonardoBracelets p 0 = ∅ := by
  ext ⟨f, bs⟩
  simp only [mem_bracelets, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hf, hsum⟩
  have hpos := firstTile_length_pos hf
  omega

private def bAppendSquare {p : ℕ} :
    BraceletFirstTile p × List Bool → BraceletFirstTile p × List Bool
  | (f, bs) => (f, bs ++ [false])

private def bAppendMino {p : ℕ} :
    BraceletFirstTile p × List Bool → BraceletFirstTile p × List Bool
  | (f, bs) => (f, bs ++ [true])

private theorem bAppendSquare_inj (p : ℕ) : Function.Injective (@bAppendSquare p) := by
  rintro ⟨f, bs⟩ ⟨f', bs'⟩ h
  simp only [bAppendSquare, Prod.mk.injEq] at h
  exact Prod.ext h.1 (List.append_left_injective [false] h.2)

private theorem bAppendMino_inj (p : ℕ) : Function.Injective (@bAppendMino p) := by
  rintro ⟨f, bs⟩ ⟨f', bs'⟩ h
  simp only [bAppendMino, Prod.mk.injEq] at h
  exact Prod.ext h.1 (List.append_left_injective [true] h.2)

private def bA (p n : ℕ) : Set (BraceletFirstTile p × List Bool) :=
  {b | b ∈ lucasLeonardoBracelets p n ∧ ∃ bs, b.2 = bs ++ [false]}

private def bB (p n : ℕ) : Set (BraceletFirstTile p × List Bool) :=
  {b | b ∈ lucasLeonardoBracelets p n ∧ ∃ bs, b.2 = bs ++ [true]}

private def bC (p n : ℕ) : Set (BraceletFirstTile p × List Bool) :=
  {b | b ∈ lucasLeonardoBracelets p n ∧ b.2 = []}

private theorem union_bABC (p n : ℕ) :
    lucasLeonardoBracelets p n = bA p n ∪ bB p n ∪ bC p n := by
  ext b
  simp only [bA, bB, bC, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · intro hb
    rcases List.eq_nil_or_concat' b.2 with h | ⟨bs, t, h⟩
    · exact Or.inr ⟨hb, h⟩
    · cases t
      · exact Or.inl (Or.inl ⟨hb, bs, h⟩)
      · exact Or.inl (Or.inr ⟨hb, bs, h⟩)
  · rintro ((⟨hb, -⟩ | ⟨hb, -⟩) | ⟨hb, -⟩) <;> exact hb

private theorem disjoint_bAB (p n : ℕ) : Disjoint (bA p n) (bB p n) := by
  rw [Set.disjoint_left]
  rintro b ⟨-, bs, hbs⟩ ⟨-, bs', hbs'⟩
  have h : bs ++ [false] = bs' ++ [true] := hbs.symm.trans hbs'
  simp at h

private theorem disjoint_bAC (p n : ℕ) : Disjoint (bA p n) (bC p n) := by
  rw [Set.disjoint_left]
  rintro b ⟨-, bs, hbs⟩ ⟨-, hnil⟩
  have h := congrArg List.length (hbs.symm.trans hnil)
  simp at h

private theorem disjoint_bBC (p n : ℕ) : Disjoint (bB p n) (bC p n) := by
  rw [Set.disjoint_left]
  rintro b ⟨-, bs, hbs⟩ ⟨-, hnil⟩
  have h := congrArg List.length (hbs.symm.trans hnil)
  simp at h

private theorem bA_eq_image (p n : ℕ) :
    bA p (n + 1) = bAppendSquare '' lucasLeonardoBracelets p n := by
  ext ⟨f, bs'⟩
  simp only [Set.mem_image, bA, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hb, bs, hbs⟩
    refine ⟨(f, bs), ?_, Prod.ext rfl hbs.symm⟩
    rw [mem_bracelets] at hb ⊢
    obtain ⟨hf, hsum⟩ := hb
    rw [hbs] at hsum
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsum
    exact ⟨hf, by omega⟩
  · rintro ⟨⟨f', bs⟩, hb, heq⟩
    simp only [bAppendSquare, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨?_, bs, rfl⟩
    rw [mem_bracelets] at hb ⊢
    obtain ⟨hf, hsum⟩ := hb
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ⟨hf, by omega⟩

private theorem bB_eq_image (p n : ℕ) (h : p + 1 ≤ n + 1) :
    bB p (n + 1) = bAppendMino '' lucasLeonardoBracelets p (n + 1 - p - 1) := by
  ext ⟨f, bs'⟩
  simp only [Set.mem_image, bB, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hb, bs, hbs⟩
    refine ⟨(f, bs), ?_, Prod.ext rfl hbs.symm⟩
    rw [mem_bracelets] at hb ⊢
    obtain ⟨hf, hsum⟩ := hb
    rw [hbs] at hsum
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, ↓reduceIte, Nat.add_zero] at hsum
    exact ⟨hf, by omega⟩
  · rintro ⟨⟨f', bs⟩, hb, heq⟩
    simp only [bAppendMino, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨?_, bs, rfl⟩
    rw [mem_bracelets] at hb ⊢
    obtain ⟨hf, hsum⟩ := hb
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, ↓reduceIte, Nat.add_zero]
    exact ⟨hf, by omega⟩

private theorem bB_eq_empty (p n : ℕ) (h : n + 1 < p + 1) : bB p (n + 1) = ∅ := by
  ext ⟨f, bs'⟩
  simp only [bB, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hb, bs, hbs⟩
  rw [mem_bracelets] at hb
  obtain ⟨-, hsum⟩ := hb
  rw [hbs] at hsum
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, ↓reduceIte, Nat.add_zero] at hsum
  omega

private theorem bC_one (p : ℕ) (hp : 1 ≤ p) : bC p 1 = {(.square, [])} := by
  ext ⟨f, bs⟩
  simp only [bC, mem_bracelets, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hf, hsum⟩, rfl⟩
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hsum
    cases f with
    | square => exact ⟨rfl, rfl⟩
    | mino _ => simp [BraceletFirstTile.length] at hsum; omega
    | shortTile _ _ => simp [BraceletFirstTile.length] at hsum; omega
    | longTile c l =>
      have := hf c l rfl
      simp [BraceletFirstTile.length] at hsum
      omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨?_, by simp [BraceletFirstTile.length]⟩, rfl⟩
    intro c l h
    cases h

private theorem bC_mid (p n : ℕ) (hn1 : 2 ≤ n) (hnp : n ≤ p) : bC p n = ∅ := by
  ext ⟨f, bs⟩
  simp only [bC, mem_bracelets, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hf, hsum⟩, rfl⟩
  simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hsum
  cases f with
  | square => simp [BraceletFirstTile.length] at hsum; omega
  | mino _ => simp [BraceletFirstTile.length] at hsum; omega
  | shortTile _ _ => simp [BraceletFirstTile.length] at hsum; omega
  | longTile c l =>
    have := hf c l rfl
    simp [BraceletFirstTile.length] at hsum
    omega

private theorem bC_succ_p (p : ℕ) (hp : 1 ≤ p) :
    bC p (p + 1) =
      ((fun r : Fin (p + 1) => (.mino r, ([] : List Bool))) '' Set.univ) ∪
      ((fun cr : Fin p × Fin (p + 1) => (.shortTile cr.1 cr.2, ([] : List Bool))) '' Set.univ) := by
  ext ⟨f, bs⟩
  simp only [bC, mem_bracelets, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_univ,
    true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hf, hsum⟩, rfl⟩
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hsum
    cases f with
    | square => simp [BraceletFirstTile.length] at hsum; omega
    | mino r => exact Or.inl ⟨r, rfl, rfl⟩
    | shortTile c r => exact Or.inr ⟨(c, r), rfl, rfl⟩
    | longTile c l =>
      have := hf c l rfl
      simp [BraceletFirstTile.length] at hsum
      omega
  · rintro (⟨r, rfl, rfl⟩ | ⟨⟨c, r⟩, rfl, rfl⟩)
    · refine ⟨⟨(fun _ _ h => by cases h), by simp [BraceletFirstTile.length]⟩, rfl⟩
    · refine ⟨⟨(fun _ _ h => by cases h), by simp [BraceletFirstTile.length]⟩, rfl⟩

private theorem bC_long (p n : ℕ) (hn : p + 2 ≤ n) :
    bC p n = (fun c : Fin p => (BraceletFirstTile.longTile c n, ([] : List Bool))) '' Set.univ := by
  ext ⟨f, bs⟩
  simp only [bC, mem_bracelets, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hf, hsum⟩, rfl⟩
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hsum
    cases f with
    | square => simp [BraceletFirstTile.length] at hsum; omega
    | mino _ => simp [BraceletFirstTile.length] at hsum; omega
    | shortTile _ _ => simp [BraceletFirstTile.length] at hsum; omega
    | longTile c l =>
      simp only [BraceletFirstTile.length] at hsum
      subst hsum
      exact ⟨c, rfl, rfl⟩
  · rintro ⟨c, rfl, rfl⟩
    refine ⟨⟨?_, by simp [BraceletFirstTile.length]⟩, rfl⟩
    intro c' l h
    injection h with _ hl
    omega

private theorem finite_bC (p n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) : (bC p n).Finite := by
  by_cases h1 : n = 1
  · subst h1; rw [bC_one p hp]; exact Set.finite_singleton _
  · by_cases hle : n ≤ p
    · rw [bC_mid p n (by omega) hle]; exact Set.finite_empty
    · by_cases heq : n = p + 1
      · subst heq; rw [bC_succ_p p hp]
        exact (Set.finite_univ.image _).union (Set.finite_univ.image _)
      · rw [bC_long p n (by omega)]; exact Set.finite_univ.image _

private theorem finite_bracelets (p n : ℕ) (hp : 1 ≤ p) : (lucasLeonardoBracelets p n).Finite := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [bracelets_zero]; exact Set.finite_empty
    | succ n =>
      rw [union_bABC p (n + 1)]
      have fA : (bA p (n + 1)).Finite := by
        rw [bA_eq_image]; exact (ih n (by omega)).image _
      have fB : (bB p (n + 1)).Finite := by
        by_cases h : p + 1 ≤ n + 1
        · rw [bB_eq_image p n h]; exact (ih (n + 1 - p - 1) (by omega)).image _
        · rw [bB_eq_empty p n (by omega)]; exact Set.finite_empty
      exact (fA.union fB).union (finite_bC p (n + 1) hp (by omega))

private theorem ncard_bC_succ_p (p : ℕ) (hp : 1 ≤ p) :
    (bC p (p + 1)).ncard = (p + 1) + p * (p + 1) := by
  rw [bC_succ_p p hp]
  have hdisj : Disjoint
      ((fun r : Fin (p + 1) =>
        (BraceletFirstTile.mino r, ([] : List Bool))) '' Set.univ)
      ((fun cr : Fin p × Fin (p + 1) =>
        (BraceletFirstTile.shortTile cr.1 cr.2, ([] : List Bool))) '' Set.univ) := by
    rw [Set.disjoint_left]
    rintro b ⟨r, -, hr⟩ ⟨⟨c, r'⟩, -, hcr⟩
    have h := hr.trans hcr.symm
    cases h
  have hinj1 : Function.Injective
      (fun r : Fin (p + 1) => (BraceletFirstTile.mino r, ([] : List Bool))) := by
    intro r₁ r₂ h
    injection h with h1
    injection h1
  have hinj2 : Function.Injective
      (fun cr : Fin p × Fin (p + 1) =>
        (BraceletFirstTile.shortTile cr.1 cr.2, ([] : List Bool))) := by
    rintro ⟨c₁, r₁⟩ ⟨c₂, r₂⟩ h
    injection h with h1
    injection h1 with hc hr
    exact Prod.ext hc hr
  rw [Set.ncard_union_eq hdisj (Set.finite_univ.image _) (Set.finite_univ.image _),
    Set.ncard_image_of_injective _ hinj1, Set.ncard_image_of_injective _ hinj2,
    Set.ncard_univ, Set.ncard_univ, Nat.card_fin, Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem ncard_bracelets_eq (p n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) :
    ((lucasLeonardoBracelets p n).ncard : ℤ) = lucasLeonardoP p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have fA : (bA p (m + 1)).Finite := by
      rw [bA_eq_image]; exact (finite_bracelets p m hp).image _
    have fB : (bB p (m + 1)).Finite := by
      by_cases h : p + 1 ≤ m + 1
      · rw [bB_eq_image p m h]; exact (finite_bracelets p (m + 1 - p - 1) hp).image _
      · rw [bB_eq_empty p m (by omega)]; exact Set.finite_empty
    have fC : (bC p (m + 1)).Finite := finite_bC p (m + 1) hp (by omega)
    have hunion : (lucasLeonardoBracelets p (m + 1)).ncard =
        (bA p (m + 1)).ncard + (bB p (m + 1)).ncard + (bC p (m + 1)).ncard := by
      have d1 : Disjoint (bA p (m + 1) ∪ bB p (m + 1)) (bC p (m + 1)) :=
        Set.disjoint_union_left.mpr ⟨disjoint_bAC p (m + 1), disjoint_bBC p (m + 1)⟩
      rw [union_bABC, Set.ncard_union_eq d1 (fA.union fB) fC,
        Set.ncard_union_eq (disjoint_bAB p (m + 1)) fA fB]
    have eA : (bA p (m + 1)).ncard = (lucasLeonardoBracelets p m).ncard := by
      rw [bA_eq_image]; exact Set.ncard_image_of_injective _ (bAppendSquare_inj p)
    by_cases h1 : m + 1 = 1
    · have hm0 : m = 0 := by omega
      subst m
      have eB : (bB p 1).ncard = 0 := by rw [bB_eq_empty p 0 (by omega), Set.ncard_empty]
      have eC : (bC p 1).ncard = 1 := by rw [bC_one p hp, Set.ncard_singleton]
      rw [hunion, eA, bracelets_zero, Set.ncard_empty, eB, eC,
        lucasLeonardoP_of_le p le_rfl hp]
      norm_num
    · by_cases hle : m + 1 ≤ p
      · have eB : (bB p (m + 1)).ncard = 0 := by
          rw [bB_eq_empty p m (by omega), Set.ncard_empty]
        have eC : (bC p (m + 1)).ncard = 0 := by
          rw [bC_mid p (m + 1) (by omega) hle, Set.ncard_empty]
        rw [hunion, eA, eB, eC, add_zero, add_zero, ih m (by omega) (by omega),
          lucasLeonardoP_of_le p (by omega) (by omega),
          lucasLeonardoP_of_le p (by omega) hle]
      · by_cases heq : m + 1 = p + 1
        · have hmp : m = p := by omega
          subst m
          have eB : (bB p (p + 1)).ncard = 0 := by
            rw [bB_eq_image p p le_rfl, show p + 1 - p - 1 = 0 by omega, bracelets_zero,
              Set.image_empty, Set.ncard_empty]
          have eC : (bC p (p + 1)).ncard = (p + 1) + p * (p + 1) := ncard_bC_succ_p p hp
          rw [hunion, eA, eB, eC, add_zero, Nat.cast_add, ih p (by omega) hp,
            lucasLeonardoP_of_le p hp le_rfl, lucasLeonardoP_of_lt p (by omega),
            Nat.add_one_sub_one, show p + 1 - p - 1 = 0 by omega,
            lucasLeonardoP_of_le p hp le_rfl, lucasLeonardoP_zero]
          push_cast
          ring
        · have hge : p + 2 ≤ m + 1 := by omega
          have eB : (bB p (m + 1)).ncard = (lucasLeonardoBracelets p (m + 1 - p - 1)).ncard := by
            rw [bB_eq_image p m (by omega)]
            exact Set.ncard_image_of_injective _ (bAppendMino_inj p)
          have hinj : Function.Injective
              (fun c : Fin p => (BraceletFirstTile.longTile c (m + 1), ([] : List Bool))) := by
            intro c₁ c₂ h
            injection h with h1
            injection h1
          have eC : (bC p (m + 1)).ncard = p := by
            rw [bC_long p (m + 1) hge, Set.ncard_image_of_injective _ hinj,
              Set.ncard_univ, Nat.card_fin]
          rw [hunion, eA, eB, eC, Nat.cast_add, Nat.cast_add,
            ih m (by omega) (by omega), ih (m + 1 - p - 1) (by omega) (by omega)]
          conv_rhs => rw [Nat.succ_eq_add_one, lucasLeonardoP_of_lt p (by omega),
            Nat.add_one_sub_one]

end card_lucasLeonardoBracelets_proof

/-- **Counting Lucas–Leonardo bracelets.** For all natural numbers $p \ge 1$ and $n \ge 1$, let
$B_{p,n}$ be the set of tilings of a circular $n$-board by curved squares (length $1$), curved
$p$-minos (length $p + 1$) and at most one curved $p$-tile in one of $p$ colors, which if present
is the tile covering cell $1$ and either has length $p + 1$, in any of its $p + 1$ phases, or has
length at least $p + 2$ and starts at cell $1$. Then the number of bracelets in $B_{p,n}$ equals
the Lucas–Leonardo $p$-number $R_{p,n}$, given by $R_{p,0} = p^2 + p + 1$, $R_{p,i} = 1$ for
$1 \le i \le p$ and $R_{p,n} = R_{p,n-1} + R_{p,n-p-1} + p$ for $n > p$.

Source: Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo `p`-Numbers and
Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57, Proposition 12. -/
public theorem card_lucasLeonardoBracelets (p n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (Nat.card (lucasLeonardoBracelets p n) : ℤ) = lucasLeonardoP p n := by
  rw [Nat.card_coe_set_eq]
  exact card_lucasLeonardoBracelets_proof.ncard_bracelets_eq p n hp hn

/-! ### Propositions 17, 18, and 19: Incomplete and hyper Lucas–Leonardo `p`-numbers -/

private theorem weighted_choose_aux (p a b : ℕ) (hb : b ≤ a + 1) :
    ((a : ℚ) + 1 + p * b) / (a + 1) * ((a + 1).choose b : ℚ) =
      (p + 1) * ((a + 1).choose b : ℚ) - p * (a.choose b : ℚ) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq a b)
  push_cast [Nat.cast_sub hb] at h
  have ha : (a : ℚ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  field_simp [ha]
  linear_combination (p : ℚ) * h

private theorem incompleteLucasLeonardoP_eq_incompleteLeonardoP (p n k : ℕ) (hn : 1 ≤ n) :
    incompleteLucasLeonardoP p n k =
      ((p : ℚ) + 1) * (incompleteLeonardoP p n k : ℚ) -
        p * (incompleteLeonardoP p (n - 1) k : ℚ) := by
  unfold incompleteLucasLeonardoP incompleteLeonardoP
  push_cast
  have hsum :
      ∑ i ∈ Finset.range (k + 1),
          (n : ℚ) / ((n - p * i : ℕ) : ℚ) * ((n - p * i).choose i : ℚ) =
        ((p : ℚ) + 1) * ∑ i ∈ Finset.range (k + 1), ((n - p * i).choose i : ℚ) -
          p * ∑ i ∈ Finset.range (k + 1), ((n - 1 - p * i).choose i : ℚ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i with
    | zero =>
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp [hn']
    | succ j =>
      by_cases hle : j + 1 ≤ n - p * (j + 1)
      · have hpi : p * (j + 1) ≤ n - 1 := by omega
        have ht : n - p * (j + 1) = (n - 1 - p * (j + 1)) + 1 := by omega
        have hnum : (n : ℚ) =
            ((n - 1 - p * (j + 1) : ℕ) : ℚ) + 1 + p * ((j + 1 : ℕ) : ℚ) := by
          rw [Nat.cast_sub hpi, Nat.cast_sub hn]
          push_cast
          ring
        rw [ht, hnum]
        simpa only [Nat.cast_add, Nat.cast_one] using
          weighted_choose_aux p (n - 1 - p * (j + 1)) (j + 1) (by omega)
      · rw [Nat.choose_eq_zero_of_lt (by omega : n - p * (j + 1) < j + 1),
          Nat.choose_eq_zero_of_lt (by omega : n - 1 - p * (j + 1) < j + 1)]
        simp
  rw [hsum]
  ring

private theorem incompleteLeonardoP_succ_any (p n k : ℕ) (hn : p < n) :
    incompleteLeonardoP p n (k + 1) =
      incompleteLeonardoP p (n - 1) (k + 1) + incompleteLeonardoP p (n - p - 1) k + p := by
  have pascal (i : ℕ) :
      (n - p * (i + 1)).choose (i + 1) =
        (n - p - 1 - p * i).choose i + (n - 1 - p * (i + 1)).choose (i + 1) := by
    rw [Nat.mul_succ]
    have h₁ : n - p - 1 - p * i = n - (p * i + p) - 1 := by omega
    have h₂ : n - 1 - (p * i + p) = n - (p * i + p) - 1 := by omega
    rw [h₁, h₂]
    by_cases h : 0 < n - (p * i + p)
    · exact Nat.choose_succ_right _ _ h
    · have hi : i ≠ 0 := by
        rintro rfl
        exact h (by simpa using Nat.sub_pos_of_lt hn)
      rw [show n - (p * i + p) = 0 by omega]
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
  unfold incompleteLeonardoP
  rw [Finset.sum_range_succ' _ (k + 1),
    Finset.sum_range_succ' (fun i => ((n - 1 - p * i).choose i : ℤ)) (k + 1)]
  simp_rw [pascal]
  simp only [Nat.cast_add, Finset.sum_add_distrib, Nat.choose_zero_right]
  ring

/-- **Recurrence for incomplete Lucas-Leonardo p-numbers.** For natural numbers $p \ge 1$,
$n > p + 1$ and $k \le \lfloor n/(p+1) \rfloor$, the incomplete Lucas-Leonardo $p$-numbers
$R_{p,m}(j)$ satisfy
$$
R_{p,n}(k + 1) = R_{p,n-1}(k + 1) + R_{p,n-p-1}(k) + p.
$$

At $n = p + 1$ the term $R_{p,0}(k)$ would contain the undefined summand
$\frac{0}{0} \binom{0}{0}$, so that case is excluded.

Source: Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo `p`-Numbers and
Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57, Proposition 17. -/
public theorem incompleteLucasLeonardoP_succ (p n k : ℕ) (hp : 1 ≤ p)
    (hn : p + 1 < n) (hk : k ≤ n / (p + 1)) :
    incompleteLucasLeonardoP p n (k + 1) =
      incompleteLucasLeonardoP p (n - 1) (k + 1) + incompleteLucasLeonardoP p (n - p - 1) k +
        p := by
  have _ := hp
  have _ := hk
  rw [incompleteLucasLeonardoP_eq_incompleteLeonardoP p n (k + 1) (by omega),
    incompleteLucasLeonardoP_eq_incompleteLeonardoP p (n - 1) (k + 1) (by omega),
    incompleteLucasLeonardoP_eq_incompleteLeonardoP p (n - p - 1) k (by omega)]
  have h1 : (incompleteLeonardoP p n (k + 1) : ℚ) =
      (incompleteLeonardoP p (n - 1) (k + 1) : ℚ) +
        (incompleteLeonardoP p (n - p - 1) k : ℚ) + p := by
    exact_mod_cast incompleteLeonardoP_succ_any p n k (by omega)
  have h2 : (incompleteLeonardoP p (n - 1) (k + 1) : ℚ) =
      (incompleteLeonardoP p (n - 1 - 1) (k + 1) : ℚ) +
        (incompleteLeonardoP p (n - 1 - p - 1) k : ℚ) + p := by
    exact_mod_cast incompleteLeonardoP_succ_any p (n - 1) k (by omega)
  rw [show n - 1 - p - 1 = n - p - 1 - 1 by omega] at h2
  linear_combination ((p : ℚ) + 1) * h1 - (p : ℚ) * h2

/-- **Binomial sum identity for incomplete Lucas-Leonardo p-numbers.** For natural numbers
$p \ge 1$, $n$, $r$ and $k$ with $n \ge p + r$ and $k \le \lfloor (n - p - r)/(p + 1) \rfloor$,
the incomplete Lucas-Leonardo $p$-numbers $R_{p,m}(j)$ satisfy, as rational numbers,
$$
\sum_{i=0}^{r} \binom{r}{i} R_{p,n+pi}(k + i) + (2^r - 1) p = R_{p,n+(p+1)r}(k + r).
$$

The paper prints the range as $0 \le n \le \lfloor (n - p - r)/(p + 1) \rfloor$; the first $n$
is read as $k$, as in Proposition 7.

Source: Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo `p`-Numbers and
Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57, Proposition 18. -/
public theorem sum_choose_mul_incompleteLucasLeonardoP (p n r k : ℕ) (hp : 1 ≤ p)
    (hnr : p + r ≤ n) (hk : k ≤ (n - p - r) / (p + 1)) :
    ∑ i ∈ Finset.range (r + 1),
        (r.choose i : ℚ) * incompleteLucasLeonardoP p (n + p * i) (k + i) +
        ((2 : ℚ) ^ r - 1) * p =
      incompleteLucasLeonardoP p (n + (p + 1) * r) (k + r) := by
  induction r generalizing n k with
  | zero => simp
  | succ r ih =>
    have hk' : k * (p + 1) ≤ n - p - (r + 1) := (Nat.le_div_iff_mul_le (by omega)).1 hk
    have h₁ := ih n k (by omega) (hk.trans (Nat.div_le_div_right (by omega)))
    have h₂ := ih (n + p) (k + 1) (by omega)
      ((Nat.le_div_iff_mul_le (by omega)).2 (by rw [add_mul, one_mul]; omega))
    have h₃ : incompleteLucasLeonardoP p (n + (p + 1) * (r + 1)) (k + (r + 1)) =
        incompleteLucasLeonardoP p (n + p + (p + 1) * r) (k + 1 + r) +
          incompleteLucasLeonardoP p (n + (p + 1) * r) (k + r) + p := by
      have h := incompleteLucasLeonardoP_succ p (n + p + (p + 1) * r + 1) (k + r) hp (by omega)
        ((Nat.le_div_iff_mul_le (by omega)).2 (by rw [add_mul, mul_comm r]; omega))
      rw [show n + p + (p + 1) * r + 1 - 1 = n + p + (p + 1) * r by omega,
        show n + p + (p + 1) * r + 1 - p - 1 = n + (p + 1) * r by omega] at h
      rw [show n + (p + 1) * (r + 1) = n + p + (p + 1) * r + 1 by ring,
        show k + (r + 1) = k + r + 1 by omega, show k + 1 + r = k + r + 1 by omega]
      exact h
    rw [Finset.sum_choose_succ_mul (fun i _ => incompleteLucasLeonardoP p (n + p * i) (k + i)) r]
    have e : ∀ i ∈ Finset.range (r + 1),
        (r.choose i : ℚ) * incompleteLucasLeonardoP p (n + p * (i + 1)) (k + (i + 1)) =
          (r.choose i : ℚ) * incompleteLucasLeonardoP p (n + p + p * i) (k + 1 + i) := by
      intro i _
      rw [show n + p * (i + 1) = n + p + p * i by ring, show k + (i + 1) = k + 1 + i by omega]
    rw [Finset.sum_congr rfl e]
    linear_combination h₁ + h₂ - h₃

/-- **Hyper Lucas–Leonardo numbers from incomplete ones.** For natural numbers $p \ge 1$, $n > p$
and $k \ge 1$, write $R_{p,m}$ for the Lucas–Leonardo $p$-numbers and $R_{p,m}(j)$ for the
incomplete Lucas–Leonardo $p$-numbers. Then the hyper Lucas–Leonardo $p$-number $R^{(k)}_{p,n}$
satisfies

$$R^{(k)}_{p,n} = R_{p,n+(p+1)k} - R_{p,n+(p+1)k}(k - 1) - p \binom{n + k}{k}.$$

Source: Amine Belkhir and Elif Tan, *Combinatorial Insights into Leonardo `p`-Numbers and
Lucas-Leonardo `p`-Numbers*, INTEGERS 25 (2025), Article A57, Proposition 19. -/
public theorem hyperLucasLeonardoP_eq (p n k : ℕ) (hp : 1 ≤ p) (hn : p < n)
    (hk : 1 ≤ k) :
    hyperLucasLeonardoP p n k =
      lucasLeonardoP p (n + (p + 1) * k) -
        incompleteLucasLeonardoP p (n + (p + 1) * k) (k - 1) - p * ((n + k).choose k : ℚ) := by
  let N := n + (p + 1) * k
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hNsub : N - 1 = (n - 1) + (p + 1) * k := by dsimp [N]; omega
  have hhyp := hyperLucasLeonardoP_eq_hyperLeonardoP p n k hp hn hk
  have hluc : (lucasLeonardoP p N : ℚ) =
      ((p : ℚ) + 1) * (leonardoPK p p N : ℚ) - p * (leonardoPK p p (N - 1) : ℚ) := by
    have h := lucasLeonardoP_eq_leonardoPK p N hp
    have hz : leonardoPKZ p p ((N : ℤ) - 1) = leonardoPK p p (N - 1) := by
      unfold leonardoPKZ
      rw [ite_eq_left (by omega : (0 : ℤ) ≤ (N : ℤ) - 1),
        show ((N : ℤ) - 1).toNat = N - 1 by omega]
    rw [hz] at h
    exact_mod_cast h
  have hinc := incompleteLucasLeonardoP_eq_incompleteLeonardoP p N (k - 1) hN1
  have hL1 : (leonardoPK p p N : ℚ) =
      (incompleteLeonardoP p N (k - 1) : ℚ) + (hyperLeonardoP p n k : ℚ) +
        p * ((n + k).choose k : ℚ) := by
    exact_mod_cast leonardoPK_eq_incomplete_add_hyper_all p n k hp hk
  have hL2 : (leonardoPK p p (N - 1) : ℚ) =
      (incompleteLeonardoP p (N - 1) (k - 1) : ℚ) + (hyperLeonardoP p (n - 1) k : ℚ) +
        p * ((n - 1 + k).choose k : ℚ) := by
    rw [hNsub]
    exact_mod_cast leonardoPK_eq_incomplete_add_hyper_all p (n - 1) k hp hk
  have hpas : ((n + k).choose k : ℚ) =
      ((n - 1 + k).choose k : ℚ) + ((n + k - 1).choose (k - 1) : ℚ) := by
    have h := Nat.choose_succ_succ' (n - 1 + k) (k - 1)
    rw [show n - 1 + k + 1 = n + k by omega, show k - 1 + 1 = k by omega] at h
    rw [show n + k - 1 = n - 1 + k by omega]
    exact_mod_cast h.trans (Nat.add_comm _ _)
  linear_combination hhyp - hluc + hinc - ((p : ℚ) + 1) * hL1 + (p : ℚ) * hL2 -
    (p : ℚ) ^ 2 * hpas

end

end MetaMathlibExt
