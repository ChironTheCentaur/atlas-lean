/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Reduce
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Computability.PartrecCode
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Refutation of Kourovka Notebook Problem 4.20(a)

Proves `cartesianSquareManyOneReducible_refuted`: there exists a normal subgroup `N` of the free
group `FreeGroup ℕ` whose Cartesian square is not many-one reducible to `N`.

The subgroup `N` is constructed as the kernel of a homomorphism
`FreeGroup ℕ →* Multiplicative (ZMod 2)` obtained by diagonalizing over the countable family of
computable reductions `List (ℕ × Bool) × List (ℕ × Bool) → List (ℕ × Bool)`. For each computable
candidate `g`, two fresh generators `(a, b)` are chosen; the conjunction `f a = 0 ∧ f b = 0` holds
for an odd number (`1`) of assignments in `(ZMod 2)²`, whereas the parity of the output word
`g ([(a, true)], [(b, true)])` is an affine linear equation over `ZMod 2` with an even number
(`0`, `2`, or `4`) of solutions, guaranteeing a witnessing assignment `(x, y)` that defeats `g`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.20(a)
(M. K. Valiev); resolution: O. V. Belegradek, m-Degrees of the word problem, Siberian Math. J. 19
(1978), 867-870, https://doi.org/10.1007/BF00972790.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CartesianSquareManyOneReducibleKourovka4Problem20aWanted

/-- Kourovka 4.20(a) (M. K. Valiev): for every free group `F` (on a countable, computably coded
set `α` of generators) and every normal subgroup `N`, the Cartesian square of `N` is
`m`-reducible to `N`: some computable map sends a pair of words `(w₁, w₂)` to a word `w` with
`w₁ ∈ N ∧ w₂ ∈ N ↔ w ∈ N`. Words are lists of letters `(a, ε)`, `ε` selecting `a` or `a⁻¹`. -/
def cartesianSquareManyOneReducible : Prop :=
  ∀ (α : Type) [Primcodable α] (N : Subgroup (FreeGroup α)), N.Normal →
    ManyOneReducible
      (fun w : List (α × Bool) × List (α × Bool) => FreeGroup.mk w.1 ∈ N ∧ FreeGroup.mk w.2 ∈ N)
      (fun w : List (α × Bool) => FreeGroup.mk w ∈ N)

private abbrev Word := List (ℕ × Bool)

private instance countable_computable {α σ : Type*} [Primcodable α] [Primcodable σ] :
    Countable {f : α → σ // Computable f} := by
  let emb : {f : α → σ // Computable f} → Nat.Partrec.Code :=
    fun f => Classical.choose (Nat.Partrec.Code.exists_code.mp f.2)
  refine Function.Injective.countable (f := emb) ?_
  intro f g h
  have hf := Classical.choose_spec (Nat.Partrec.Code.exists_code.mp f.2)
  have hg := Classical.choose_spec (Nat.Partrec.Code.exists_code.mp g.2)
  have heq : (fun n => Part.bind (Encodable.decode (α := α) n)
      (fun a => ((f.1 : α →. σ) a).map Encodable.encode)) =
      (fun n => Part.bind (Encodable.decode (α := α) n)
      (fun a => ((g.1 : α →. σ) a).map Encodable.encode)) := by
    rw [← hf, ← hg]
    exact congrArg Nat.Partrec.Code.eval h
  ext a
  have hval := congrFun heq (Encodable.encode a)
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some, PFun.coe_val, Part.map_some,
    Part.some_inj] at hval
  exact Encodable.encode_injective hval

private def wordSum (f : ℕ → ZMod 2) (w : Word) : ZMod 2 :=
  (w.map fun p => f p.1).sum

private def wordBound (w : Word) : ℕ :=
  w.foldr (fun p m => max (p.1 + 1) m) 0

private lemma lt_wordBound {w : Word} {p : ℕ × Bool} (hp : p ∈ w) : p.1 < wordBound w := by
  induction w with
  | nil => cases hp
  | cons hd tl ih =>
    simp only [wordBound, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | htl
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih htl) (le_max_right _ _)

private lemma wordSum_congr {f₁ f₂ : ℕ → ZMod 2} {w : Word}
    (h : ∀ p ∈ w, f₁ p.1 = f₂ p.1) : wordSum f₁ w = wordSum f₂ w := by
  unfold wordSum
  congr 1
  exact List.map_congr_left h

private lemma lift_mk_eq_wordSum (f : ℕ → ZMod 2) (w : Word) :
    FreeGroup.lift (fun n => Multiplicative.ofAdd (f n)) (FreeGroup.mk w) =
      Multiplicative.ofAdd (wordSum f w) := by
  induction w with
  | nil =>
    change FreeGroup.lift _ (1 : FreeGroup ℕ) = Multiplicative.ofAdd 0
    simp
  | cons p tl ih =>
    rcases p with ⟨n, b⟩
    have hcons : FreeGroup.mk ((n, b) :: tl) = FreeGroup.mk [(n, b)] * FreeGroup.mk tl := rfl
    rw [hcons, map_mul, ih]
    have hletter : FreeGroup.lift (fun k => Multiplicative.ofAdd (f k)) (FreeGroup.mk [(n, b)]) =
        Multiplicative.ofAdd (f n) := by
      cases b
      · change FreeGroup.lift _ (FreeGroup.of n)⁻¹ = _
        rw [map_inv, FreeGroup.lift_apply_of, ← ofAdd_neg]
        congr 1
        have : ∀ x : ZMod 2, -x = x := by decide
        exact this (f n)
      · change FreeGroup.lift _ (FreeGroup.of n) = _
        rw [FreeGroup.lift_apply_of]
    rw [hletter, ← ofAdd_add]
    rfl

private def update2 (vals : ℕ → ZMod 2) (a b : ℕ) (x y : ZMod 2) : ℕ → ZMod 2 :=
  fun n => if n = a then x else if n = b then y else vals n

private lemma wordSum_update2 (vals : ℕ → ZMod 2) {a b : ℕ} (hab : a ≠ b)
    (x y : ZMod 2) (w : Word) :
    wordSum (update2 vals a b x y) w =
      (w.map fun p => if p.1 = a then (1 : ZMod 2) else 0).sum * x +
      (w.map fun p => if p.1 = b then (1 : ZMod 2) else 0).sum * y +
      (w.map fun p => if p.1 = a ∨ p.1 = b then 0 else vals p.1).sum := by
  induction w with
  | nil => simp [wordSum]
  | cons p tl ih =>
    simp only [wordSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    unfold update2
    by_cases ha : p.1 = a
    · simp only [ha, hab, ↓reduceIte, true_or]
      ring
    · by_cases hb : p.1 = b
      · simp only [hb, hab.symm, ↓reduceIte, or_true]
        ring
      · simp only [ha, hb, ↓reduceIte, or_self]
        ring

private lemma zmod2_not_and_iff_affine (ca cb C : ZMod 2) :
    ∃ x y : ZMod 2, ¬ ((x = 0 ∧ y = 0) ↔ ca * x + cb * y + C = 0) := by
  decide +revert

private lemma exists_defeating_pair (vals : ℕ → ZMod 2) {a b : ℕ} (hab : a ≠ b) (w : Word) :
    ∃ xy : ZMod 2 × ZMod 2,
      ¬ ((xy.1 = 0 ∧ xy.2 = 0) ↔ wordSum (update2 vals a b xy.1 xy.2) w = 0) := by
  obtain ⟨x, y, hxy⟩ := zmod2_not_and_iff_affine
    (w.map fun p => if p.1 = a then (1 : ZMod 2) else 0).sum
    (w.map fun p => if p.1 = b then (1 : ZMod 2) else 0).sum
    (w.map fun p => if p.1 = a ∨ p.1 = b then 0 else vals p.1).sum
  refine ⟨(x, y), ?_⟩
  rw [wordSum_update2 vals hab x y w]
  exact hxy

/--
Resolved false: Belegradek shows that the Cartesian square of a normal subgroup of a free group need
not be `m`-reducible to it; the Kourovka Archive answers 4.20(a) "No, it is not true". Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.20(a) (M. K. Valiev);
resolution: O. V. Belegradek, m-Degrees of the word problem, Siberian Math. J. 19 (1978), 867-870,
Kourovka Archive of Solved Problems, Problem 4.20: a) No, it is not true,
https://doi.org/10.1007/BF00972790.
-/
public theorem cartesianSquareManyOneReducible_refuted : ¬ cartesianSquareManyOneReducible := by
  classical
  intro hred
  have hne : Nonempty {g : Word × Word → Word // Computable g} :=
    ⟨⟨fun _ => [], Computable.const []⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat {g : Word × Word → Word // Computable g}
  let g (k : ℕ) : Word × Word → Word := (enum k).1
  let step : ℕ → ℕ × (ℕ → ZMod 2) → ℕ × (ℕ → ZMod 2) := fun k st =>
    let M := st.1
    let vals := st.2
    let w := g k ([(M, true)], [(M + 1, true)])
    let xy := Classical.choose (exists_defeating_pair vals (Nat.ne_of_lt (Nat.lt_succ_self M)) w)
    (max (M + 2) (wordBound w), update2 vals M (M + 1) xy.1 xy.2)
  let stage : ℕ → ℕ × (ℕ → ZMod 2) := fun k => Nat.rec (0, fun _ => 0) step k
  have hM_step : ∀ k, (stage k).1 + 2 ≤ (stage (k + 1)).1 := fun k => le_max_left _ _
  have hM_mono : ∀ {k j}, k ≤ j → (stage k).1 ≤ (stage j).1 := by
    intro k j hkj
    induction hkj with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (le_trans (Nat.le_add_right _ 2) (hM_step _))
  have hM_ge : ∀ k, 2 * k ≤ (stage k).1 := by
    intro k
    induction k with
    | zero => simp [stage]
    | succ k ih =>
      have := hM_step k
      omega
  have hvals_step : ∀ k n, n < (stage k).1 → (stage (k + 1)).2 n = (stage k).2 n := by
    intro k n hn
    change update2 (stage k).2 (stage k).1 ((stage k).1 + 1) _ _ n = (stage k).2 n
    have h1 : n ≠ (stage k).1 := Nat.ne_of_lt hn
    have h2 : n ≠ (stage k).1 + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hn)
    simp [update2, h1, h2]
  have hvals_stable : ∀ {k j} n, k ≤ j → n < (stage k).1 → (stage j).2 n = (stage k).2 n := by
    intro k j n hkj hn
    induction hkj with
    | refl => rfl
    | @step m hm ih =>
      rw [hvals_step m n (lt_of_lt_of_le hn (hM_mono hm)), ih]
  let f : ℕ → ZMod 2 := fun n => (stage (n + 1)).2 n
  have hf_eq : ∀ k n, n < (stage k).1 → f n = (stage k).2 n := by
    intro k n hn
    change (stage (n + 1)).2 n = (stage k).2 n
    rcases le_total k (n + 1) with hle | hle
    · exact hvals_stable n hle hn
    · have hn' : n < (stage (n + 1)).1 := by
        have := hM_ge (n + 1)
        omega
      exact (hvals_stable n hle hn').symm
  let φ : FreeGroup ℕ →* Multiplicative (ZMod 2) :=
    FreeGroup.lift (fun n => Multiplicative.ofAdd (f n))
  let N : Subgroup (FreeGroup ℕ) := φ.ker
  have hmem : ∀ w : Word, FreeGroup.mk w ∈ N ↔ wordSum f w = 0 := by
    intro w
    change φ (FreeGroup.mk w) = 1 ↔ wordSum f w = 0
    rw [lift_mk_eq_wordSum]
    change Multiplicative.ofAdd (wordSum f w) = Multiplicative.ofAdd (0 : ZMod 2) ↔ _
    exact Multiplicative.ofAdd.injective.eq_iff
  obtain ⟨h, hh_comp, hh_iff⟩ := hred ℕ N (MonoidHom.normal_ker φ)
  obtain ⟨k, hk⟩ := henum ⟨h, hh_comp⟩
  have hgk : g k = h := congrArg Subtype.val hk
  let M := (stage k).1
  let w := g k ([(M, true)], [(M + 1, true)])
  have hspec := Classical.choose_spec
    (exists_defeating_pair (stage k).2 (Nat.ne_of_lt (Nat.lt_succ_self M)) w)
  have hM_lt : M < (stage (k + 1)).1 := by
    have := hM_step k
    omega
  have hM1_lt : M + 1 < (stage (k + 1)).1 := by
    have := hM_step k
    omega
  have hwb_le : wordBound w ≤ (stage (k + 1)).1 := le_max_right _ _
  have hfM : f M = (Classical.choose
      (exists_defeating_pair (stage k).2 (Nat.ne_of_lt (Nat.lt_succ_self M)) w)).1 := by
    rw [hf_eq (k + 1) M hM_lt]
    change update2 (stage k).2 M (M + 1) _ _ M = _
    simp [update2]
  have hfM1 : f (M + 1) = (Classical.choose
      (exists_defeating_pair (stage k).2 (Nat.ne_of_lt (Nat.lt_succ_self M)) w)).2 := by
    rw [hf_eq (k + 1) (M + 1) hM1_lt]
    change update2 (stage k).2 M (M + 1) _ _ (M + 1) = _
    simp [update2]
  have hfw : wordSum f w = wordSum (stage (k + 1)).2 w :=
    wordSum_congr fun p hp => hf_eq (k + 1) p.1 (lt_of_lt_of_le (lt_wordBound hp) hwb_le)
  have hsingle : ∀ n : ℕ, wordSum f [(n, true)] = f n := fun n => by simp [wordSum]
  have hcontra := hh_iff ([(M, true)], [(M + 1, true)])
  rw [← hgk] at hcontra
  change (FreeGroup.mk [(M, true)] ∈ N ∧ FreeGroup.mk [(M + 1, true)] ∈ N) ↔
    FreeGroup.mk w ∈ N at hcontra
  rw [hmem, hmem, hmem, hsingle, hsingle, hfM, hfM1, hfw] at hcontra
  exact hspec hcontra

end MathlibExt.GroupTheory.CartesianSquareManyOneReducibleKourovka4Problem20aWanted
