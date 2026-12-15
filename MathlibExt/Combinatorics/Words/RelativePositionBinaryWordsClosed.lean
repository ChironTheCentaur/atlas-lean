/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import MathlibExt.Combinatorics.InfiniteWord.ThueMorse
public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
public import MathlibExt.Combinatorics.Words.BalancedPrefixPositions
public import MathlibExt.Combinatorics.Words.ClonedWordPositions
public import MathlibExt.Combinatorics.Words.FibonacciIccanobiF
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
public import MathlibExt.Combinatorics.Words.RelativePositionFrequency
public import MathlibExt.Combinatorics.Words.RelativePositionInjective
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Stream.Init
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Relative position in binary words: closed statements

Proves statements from Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative
Position in Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5
(arXiv:2410.12173), that were listed in
`WantedExt.Combinatorics.RelativePositionBinaryWordsWanted`: the reflection of words
(Proposition 11), the letter-frequency equivalences (Theorem 30) and the characterizations of
the Thue–Morse word and its clones by their relative positions (Theorem 70, Corollary 71,
Theorem 72), deletion after an equilibrious prefix (Lemma 21), the Fibonacci switch
(Theorem 45), the periodicity criteria (Lemma 16, Lemma 19), the upper and lower letter
densities (Corollary 29), the position identities of the extended Pisa substitution
(Theorem 57), the words with linear and eventually linear relative position (Theorem 64,
Proposition 65), the letter frequencies of substitution images (Theorem 35) and the gap codings
that single out the Fibonacci word and its reflection (Theorem 46, Corollaries 48 and 49),
the mean values of the position functions in the extended reals (Proposition 33, Theorem 34),
and the asymptotics of fixed points of primitive substitutions (Lemma 32, Lemma 41,
Proposition 62, Theorem 67).

For Lemma 32 we use a route of our own that avoids spectral theory. Write `P, Q, R, S` for the
entries of the substitution matrix and let `M (u, 1)ᵀ = c (u, 1)ᵀ` with `u > 0`. Primitivity gives
`Q, R ≥ 1` and `P + S ≥ 1`. For a finite word `v` the discrepancy `D(v) = |v|_a - u |v|_b`
satisfies `D(ϱ v) = μ D(v)` with `μ = P + S - c`, and the weight `G(v) = R u |v|_a + Q |v|_b`
satisfies `G(ϱ v) = c G(v)`; moreover `c - μ = R u + Q / u > 0` and `c + μ = P + S > 0`, so
`|μ| < c`. Cutting a prefix of the fixed point `w = ϱ(w)` at the block it ends in and iterating
`k` times gives `|D(w[0,m))| ≤ E_k + C (|μ| / c)^k m`, hence `#_a(m)/m → u/(u+1)`; Theorem 30 then
gives the position limits. Lemma 41, Proposition 62 and Theorem 67 compare those limits for the
positive eigenvector `(u₀, 1)` (the root of `R u² + (S - P) u - Q = 0`) with the prescribed
values; the matrix shapes in Theorem 67 follow from the irrationality of `√(k² + 4)`, and
Proposition 62 derives that both letters occur infinitely often from `b ∈ ϱ(a)`, `a ∈ ϱ(b)`.

For Proposition 33 and Theorem 34 we use a route of our own (the paper's step
`limsup (p_b(n)/n - p_a(n)/n) = limsup p_b(n)/n - liminf p_a(n)/n` does not hold in general).
Counting letters gives `min(p_a(n), p_b(n)) ≤ 2n - 2 ≤ max(p_a(n), p_b(n))`, so a finite limit
`x` of `r(n)/n` bounds `p_a(n)/n` and `p_b(n)/n`, and `x = 0` forces `p_a(n)/n → 2`. Comparing
the `k`-th `a` with the `n`-th `b` for `k = #_a(p_b(n))` (and symmetrically) gives
`(liminf p_a(n)/n - 1)(limsup p_b(n)/n - 1) = 1` and the same with `a` and `b` exchanged; since
`limsup p_b(n)/n = limsup p_a(n)/n + x` and likewise for `liminf`, subtracting the two identities
gives `x (liminf - limsup) = 0`, so for `x ≠ 0` the limit of `p_a(n)/n` exists. Lemma 28 then
turns it into the frequency of `b`, which gives every limit in the statements.

For Theorem 46, a word starting with `a` is determined by the coding of its `a`-gaps (the first
position where two such words differ would carry the same `a` in both). The `a`-coding of `f`
is `a ↦ 2, b ↦ 1` and that of `(ab)^ω` is constant `2`; every other coding is refuted within the
first nine letters by comparing the positions forced by the two codings.

For Theorem 57, the `n`-th `b` of a fixed point of `a ↦ aᵏ b aˡ`, `b ↦ aᵐ` is the `b` of the block
of its `n`-th `a`, as in `PisaRelativePosition.lean`; uniqueness holds because two words in which
the `n`-th `b` follows the `n`-th `a` and is placed by the same rule from `p_a(n)` cannot first
differ at any position.

For the Fibonacci switch we use the conjugation $ab\,\mu(x) = \varphi^2(x)\,ab$ for finite
words $x$, where $\varphi$ is the Fibonacci morphism: it shows that $\mu(f)$ is $f$ with its
first two letters removed, which is $D(f)$.

The Thue–Morse proofs follow one route of our own. If $|r(n)| = k$ for every $n \ge 1$, then the
word is made of blocks $x^k \bar x^k$ of length $2k$: the $(km+1)$-st occurrence of the letter
$x$ opening a block has its partner exactly $k$ positions later. So the word is the clone
$\varphi_k(v)$ of a word $v$ made of $ab$ and $ba$ blocks, and the coding hypothesis turns into
$v(2m) = v(m)$, which is the Thue–Morse recursion.
-/

namespace MetaMathlibExt

namespace relativePositionBinaryWordsClosed

/-! ### Positions and counts -/

private theorem letterCount_eq_count (w : ℕ → Bool) (α : Bool) (m : ℕ) :
    letterCount w α m = Nat.count (fun i => w i = α) m := by
  rw [Nat.count_eq_card_filter_range]
  rfl

/-- The `n`-th occurrence of `α` is at `i` exactly when `w i = α` and `n - 1` letters `α`
come before `i`. -/
private theorem letterPosition_eq_iff {w : ℕ → Bool} {α : Bool}
    (hα : {i | w i = α}.Infinite) {n : ℕ} (_hn : 1 ≤ n) (i : ℕ) :
    letterPosition w α n = i ↔ w i = α ∧ letterCount w α i = n - 1 := by
  rw [letterCount_eq_count]
  constructor
  · rintro rfl
    exact ⟨Nat.nth_mem_of_infinite hα (n - 1), Nat.count_nth_of_infinite hα (n - 1)⟩
  · rintro ⟨hi, hc⟩
    simp only [letterPosition]
    rw [← hc]
    exact Nat.nth_count (p := fun i => w i = α) hi

/-- Counting over `[a, a + d)`. -/
private theorem letterCount_add (w : ℕ → Bool) (α : Bool) (a d : ℕ) :
    letterCount w α (a + d) = letterCount w α a + letterCount (fun i => w (a + i)) α d := by
  simp only [letterCount_eq_count]
  exact Nat.count_add _ _ _

private theorem letterCount_const {w : ℕ → Bool} {α : Bool} {d : ℕ}
    (h : ∀ i < d, w i = α) : letterCount w α d = d := by
  rw [letterCount_eq_count]
  exact Nat.count_iff_forall.mpr h

private theorem letterCount_const_ne {w : ℕ → Bool} {α : Bool} {d : ℕ}
    (h : ∀ i < d, w i = !α) : letterCount w α d = 0 := by
  rw [letterCount_eq_count]
  exact Nat.count_iff_forall_not.mpr fun i hi => by simp [h i hi]

private theorem letterCount_eq_zero_iff {w : ℕ → Bool} {α : Bool} {d : ℕ} :
    letterCount w α d = 0 ↔ ∀ i < d, w i = !α := by
  rw [letterCount_eq_count, Nat.count_iff_forall_not]
  refine forall₂_congr fun i _ => ?_
  cases w i <;> cases α <;> simp

private theorem letterCount_mono (w : ℕ → Bool) (α : Bool) {a b : ℕ} (h : a ≤ b) :
    letterCount w α a ≤ letterCount w α b := by
  simp only [letterCount_eq_count]
  exact Nat.count_monotone _ h

/-- A word in which every letter at an even position is followed by the other letter contains
both letters infinitely often. -/
private theorem bothLettersInfinite_of_dimers {v : ℕ → Bool}
    (hdim : ∀ m, v (2 * m + 1) = !v (2 * m)) : BothLettersInfinite v := by
  have key (α : Bool) : {i | v i = α}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    by_cases h : v (2 * (a + 1)) = α
    · exact ⟨2 * (a + 1), h, by omega⟩
    · refine ⟨2 * (a + 1) + 1, ?_, by omega⟩
      change v (2 * (a + 1) + 1) = α
      rw [hdim]
      cases hv : v (2 * (a + 1)) <;> cases α <;> simp_all
  exact ⟨key true, key false⟩

/-! ### Block structure of words with `|r(n)| = k` -/

/-- One block: if the prefix of length `s` has `c` letters of each kind and $|r(n)| = k$ for all
$n \ge 1$, then $w$ reads $x^k \bar x^k$ from position `s` on, where $x = w(s)$. -/
private theorem block_step {w : ℕ → Bool} (hw : BothLettersInfinite w)
    {k : ℕ} (hr : ∀ n, 1 ≤ n → |relativePosition w n| = k) {s c : ℕ}
    (hs : ∀ α, letterCount w α s = c) :
    (∀ i < k, w (s + i) = w s) ∧ (∀ i < k, w (s + k + i) = !w s) ∧
      ∀ α, letterCount w α (s + 2 * k) = c + k := by
  have hinf (α : Bool) : {i | w i = α}.Infinite := by
    cases α
    · exact hw.2
    · exact hw.1
  have habs (n : ℕ) (hn : 1 ≤ n) (α : Bool) :
      ((letterPosition w (!α) n : ℤ) - letterPosition w α n = k) ∨
        ((letterPosition w (!α) n : ℤ) - letterPosition w α n = -k) := by
    have h := hr n hn
    unfold relativePosition at h
    cases α
    · simp only [Bool.not_false]
      rcases abs_eq (by positivity : (0 : ℤ) ≤ k) |>.mp h with h | h
      · right; linarith
      · left; linarith
    · simp only [Bool.not_true]
      exact abs_eq (by positivity : (0 : ℤ) ≤ k) |>.mp h
  set x := w s with hx
  -- the opposite letter after a prefix where it has `c' ≥ c` earlier occurrences
  have after (c' : ℕ) (hc' : c ≤ c') (P : ℕ) (hP : w P = !x)
      (hPc : letterCount w (!x) P = c') : s ≤ P := by
    by_contra! hlt
    have h1 := letterCount_mono w (!x) (Nat.succ_le_of_lt hlt)
    rw [letterCount_succ, hPc, ite_eq_left hP, hs] at h1
    omega
  -- first half
  have hpx : letterPosition w x (c + 1) = s :=
    (letterPosition_eq_iff (hinf x) (by omega) s).2 ⟨rfl, by simp [hs]⟩
  set P := letterPosition w (!x) (c + 1) with hPdef
  obtain ⟨hP, hPc⟩ := (letterPosition_eq_iff (hinf (!x)) (by omega) P).1 rfl
  simp only [Nat.add_sub_cancel] at hPc
  have hsP : s ≤ P := after c le_rfl P hP hPc
  have hPk : P = s + k := by
    rcases habs (c + 1) (by omega) x with h | h <;> rw [hpx, ← hPdef] at h
    · omega
    · have : P ≠ s := fun he => by
        rw [he, ← hx] at hP
        cases x <;> simp at hP
      omega
  have first : ∀ i < k, w (s + i) = x := by
    have hcnt := letterCount_add w (!x) s k
    rw [← hPk, hPc, hs] at hcnt
    have h0 : letterCount (fun i => w (s + i)) (!x) k = 0 := by omega
    intro i hi
    simpa using letterCount_eq_zero_iff.1 h0 i hi
  -- second half
  have second : ∀ i < k, w (s + k + i) = !x := by
    intro i hi
    have hcx : letterCount w x (s + i) = c + i := by
      rw [letterCount_add, hs, letterCount_const fun j hj => first j (by omega)]
    have hpos : letterPosition w x (c + 1 + i) = s + i :=
      (letterPosition_eq_iff (hinf x) (by omega) (s + i)).2 ⟨first i hi, by rw [hcx]; omega⟩
    set Q := letterPosition w (!x) (c + 1 + i) with hQdef
    obtain ⟨hQ, hQc⟩ := (letterPosition_eq_iff (hinf (!x)) (by omega) Q).1 rfl
    have hQc' : letterCount w (!x) Q = c + i := by rw [hQc]; omega
    have hkQ : s + k ≤ Q := by
      by_contra! hlt
      have h1 := letterCount_mono w (!x) (Nat.succ_le_of_lt hlt)
      rw [letterCount_succ, hQc', ite_eq_left hQ, ← hPk, hPc] at h1
      omega
    have hQv : Q = s + k + i := by
      rcases habs (c + 1 + i) (by omega) x with h | h <;> rw [hpos, ← hQdef] at h <;> omega
    rw [← hQv]
    exact hQ
  refine ⟨first, second, fun α => ?_⟩
  rw [show s + 2 * k = (s + k) + k by ring, letterCount_add, letterCount_add, hs]
  by_cases hα : α = x
  · subst hα
    rw [letterCount_const fun j hj => first j hj,
      letterCount_const_ne fun j hj => by simpa using second j hj]
    ring
  · have hα' : α = !x := Bool.eq_not_iff.2 hα
    subst hα'
    rw [letterCount_const_ne fun j hj => by simpa using first j hj,
      letterCount_const fun j hj => second j hj]
    ring

/-- If $|r(n)| = k$ for all $n \ge 1$, the block of length $2k$ starting at $2km$ is
$x^k \bar x^k$ with $x = w(2km)$, and every prefix of length $2km$ is balanced. -/
private theorem blocks_of_abs_relativePosition {w : ℕ → Bool} (hw : BothLettersInfinite w)
    {k : ℕ} (hr : ∀ n, 1 ≤ n → |relativePosition w n| = k) (m : ℕ) :
    (∀ α, letterCount w α (2 * k * m) = k * m) ∧
      (∀ i < k, w (2 * k * m + i) = w (2 * k * m)) ∧
      ∀ i < k, w (2 * k * m + k + i) = !w (2 * k * m) := by
  have bal : ∀ m, ∀ α, letterCount w α (2 * k * m) = k * m := by
    intro m
    induction m with
    | zero => simp [letterCount_zero]
    | succ m ih =>
      intro α
      have h := (block_step hw hr ih).2.2 α
      rw [show 2 * k * (m + 1) = 2 * k * m + 2 * k by ring, h]
      ring
  obtain ⟨h1, h2, -⟩ := block_step hw hr (bal m)
  exact ⟨bal m, h1, h2⟩

/-! ### The Thue–Morse recursion -/

private theorem thueMorse_two_mul (i : ℕ) : thueMorse (2 * i) = thueMorse i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rfl
  · unfold thueMorse
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left i (by norm_num : 0 < 2)]

private theorem thueMorse_two_mul_add_one (i : ℕ) : thueMorse (2 * i + 1) = !thueMorse i := by
  unfold thueMorse
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [h1, h2, List.count_cons_self]
  rcases Nat.mod_two_eq_zero_or_one ((Nat.digits 2 i).count 1) with h | h <;> simp [h, Nat.add_mod]

/-- A word with $v(0) = a$, $v(2m) = v(m)$ and $v(2m+1) = \bar v(m)$ is the Thue–Morse word. -/
private theorem eq_thueMorse_of_rec {v : ℕ → Bool} (h₀ : v 0 = true)
    (heven : ∀ m, v (2 * m) = v m) (hodd : ∀ m, v (2 * m + 1) = !v m) :
    v = fun i => !thueMorse i := by
  funext i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [h₀, thueMorse]
    · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [heven, ih m (by omega), thueMorse_two_mul]
      · rw [hodd, ih m (by omega), thueMorse_two_mul_add_one]

private theorem thueMorse_dimers (m : ℕ) :
    (fun i => !thueMorse i) (2 * m + 1) = !(fun i => !thueMorse i) (2 * m) := by
  simp [thueMorse_two_mul, thueMorse_two_mul_add_one]

/-! ### Reflection and letter counts -/

private theorem letterPosition_not (w : ℕ → Bool) (α : Bool) (n : ℕ) :
    letterPosition (fun i => !w i) α n = letterPosition w (!α) n := by
  unfold letterPosition
  congr 1
  funext i
  cases h : w i <;> cases α <;> simp [h]

private theorem relativePosition_not (w : ℕ → Bool) (n : ℕ) :
    relativePosition (fun i => !w i) n = -relativePosition w n := by
  simp only [relativePosition, letterPosition_not, Bool.not_false, Bool.not_true]
  ring

private theorem bothLettersInfinite_not {w : ℕ → Bool} :
    BothLettersInfinite (fun i => !w i) ↔ BothLettersInfinite w := by
  simp only [BothLettersInfinite, Bool.not_eq_true', Bool.not_eq_false']
  exact And.comm

private theorem letterCount_true_add_false (w : ℕ → Bool) (m : ℕ) :
    letterCount w true m + letterCount w false m = m := by
  induction m with
  | zero => simp [letterCount_zero]
  | succ m ih =>
    rw [letterCount_succ, letterCount_succ]
    cases w m <;> simp <;> omega

/-! ### Self-coding words with $|r(n)| = k$ -/

/-- The relative positions of the clone $\varphi_k(t)$ of the Thue–Morse word $t$. -/
private theorem relativePosition_clone_thueMorse {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n) :
    relativePosition (fun i => !thueMorse (i / k)) n =
      if !thueMorse ((n - 1) / k) then (k : ℤ) else -k := by
  set t : ℕ → Bool := fun i => !thueMorse i
  have ht : BothLettersInfinite t := bothLettersInfinite_of_dimers thueMorse_dimers
  have hn' : n = (n - 1) / k * k + ((n - 1) % k + 1) := by
    have := Nat.div_add_mod (n - 1) k
    rw [Nat.mul_comm] at this
    omega
  have hclone := (letterPosition_clone ht k ((n - 1) / k) ((n - 1) % k + 1) (by omega)
    (Nat.succ_le_of_lt (Nat.mod_lt _ (by omega)))).2.2
  rw [← hn'] at hclone
  change relativePosition (fun i => t (i / k)) n = _
  rw [hclone, relativePosition_of_dimers (fun i => by
      simp [t, thueMorse_two_mul, thueMorse_two_mul_add_one]) ((n - 1) / k + 1)
      (Nat.le_add_left 1 _)]
  simp only [Nat.add_sub_cancel]
  change (k : ℤ) * (if !thueMorse (2 * ((n - 1) / k)) then 1 else -1) = _
  rw [thueMorse_two_mul]
  split_ifs <;> simp

/-- **Self-coding words with relative position $\pm k$.** For $k \ge 1$, a word $w \in a\mathcal W$
with $r(n) = k$ when $\ell_{n-1} = a$ and $r(n) = -k$ when $\ell_{n-1} = b$ is the clone
$\varphi_k(t)$ of the Thue–Morse word. -/
private theorem self_coding_iff_clone_thueMorse {k : ℕ} (hk : 1 ≤ k)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (h₀ : w 0 = true) :
    (∀ n, 1 ≤ n → relativePosition w n = if w (n - 1) then (k : ℤ) else -k) ↔
      w = fun i => !thueMorse (i / k) := by
  constructor
  swap
  · rintro rfl n hn
    exact relativePosition_clone_thueMorse hk n hn
  intro hcode
  have hr : ∀ n, 1 ≤ n → |relativePosition w n| = k := fun n hn => by
    rw [hcode n hn]
    split_ifs <;> simp
  have hblk := blocks_of_abs_relativePosition hw hr
  set v : ℕ → Bool := fun i => w (k * i) with hvdef
  have hwv : ∀ a r, r < k → w (k * a + r) = v a := by
    intro a r hr
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' a
    · have h := (hblk q).2.1 r hr
      have h' := (hblk q).2.1 0 (by omega)
      simp only [Nat.add_zero] at h'
      simp only [hvdef]
      rw [show k * (2 * q) + r = 2 * k * q + r by ring, h, show k * (2 * q) = 2 * k * q by ring]
    · have h := (hblk q).2.2 r hr
      have h' := (hblk q).2.2 0 (by omega)
      simp only [Nat.add_zero] at h'
      simp only [hvdef]
      rw [show k * (2 * q + 1) + r = 2 * k * q + k + r by ring, h,
        show k * (2 * q + 1) = 2 * k * q + k by ring, h']
  have hwfun : w = fun i => v (i / k) := by
    funext i
    have := hwv (i / k) (i % k) (Nat.mod_lt _ (by omega))
    rwa [Nat.div_add_mod] at this
  have hdim : ∀ m, v (2 * m + 1) = !v (2 * m) := by
    intro m
    have h := (hblk m).2.2 0 (by omega)
    simp only [Nat.add_zero] at h
    simp only [hvdef]
    rw [show k * (2 * m + 1) = 2 * k * m + k by ring, h, show k * (2 * m) = 2 * k * m by ring]
  have hv : BothLettersInfinite v := bothLettersInfinite_of_dimers hdim
  have heven : ∀ m, v (2 * m) = v m := by
    intro m
    have hclone := (letterPosition_clone hv k m 1 le_rfl hk).2.2
    rw [← hwfun, hcode (m * k + 1) (by omega), Nat.add_sub_cancel] at hclone
    have hwm : w (m * k) = v m := by
      rw [Nat.mul_comm]
    rw [hwm, relativePosition_of_dimers (fun i => by rw [hdim]; cases v (2 * i) <;> simp)
      (m + 1) (by omega), Nat.add_sub_cancel] at hclone
    have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    cases h1 : v m <;> cases h2 : v (2 * m) <;> simp only [h1, h2] at hclone ⊢ <;>
      (exfalso; simp at hclone; omega)
  have hv0 : v 0 = true := by simpa [hvdef] using h₀
  have hvt := eq_thueMorse_of_rec hv0 heven fun m => by rw [hdim, heven]
  rw [hwfun, hvt]

/-! ### Words that are their own image under `a ↦ ab`, `b ↦ a` -/

private theorem letterCount_congr {w w' : ℕ → Bool} {α : Bool} {m : ℕ}
    (h : ∀ i < m, w i = w' i) : letterCount w α m = letterCount w' α m := by
  unfold letterCount
  congr 1
  exact Finset.filter_congr fun i hi => by rw [h i (Finset.mem_range.1 hi)]

private theorem letterCount_not (w : ℕ → Bool) (α : Bool) (m : ℕ) :
    letterCount (fun i => !w i) α m = letterCount w (!α) m := by
  unfold letterCount
  congr 1
  exact Finset.filter_congr fun i _ => by cases h : w i <;> cases α <;> simp [h]

/-- The block structure of a word `w` (with `a = true`) that is its own image under
`a ↦ ab`, `b ↦ a`: the block of the `j`-th letter starts at `j + #_a(j)` with an `a`, followed
by a `b` when the `j`-th letter is `a`. -/
private def FibBlocks (w : ℕ → Bool) : Prop :=
  ∀ j, w (j + letterCount w true j) = true ∧
    (w j = true → w (j + letterCount w true j + 1) = false)

private theorem FibBlocks.counts {w : ℕ → Bool} (hb : FibBlocks w) (j : ℕ) :
    letterCount w true (j + letterCount w true j) = j ∧
      letterCount w false (j + letterCount w true j) = letterCount w true j := by
  induction j with
  | zero => simp [letterCount_zero]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := hb j
    rw [letterCount_succ w true j]
    by_cases hj : w j = true
    · rw [ite_eq_left hj, show j + 1 + (letterCount w true j + 1) =
        j + letterCount w true j + 1 + 1 by ring, letterCount_succ, letterCount_succ,
        letterCount_succ, letterCount_succ, h2 hj, h1, ih.1, ih.2]
      simp
    · rw [ite_eq_right hj, show j + 1 + (letterCount w true j + 0) =
        j + letterCount w true j + 1 by ring, letterCount_succ, letterCount_succ, h1, ih.1, ih.2]
      simp

private theorem FibBlocks.bothLettersInfinite {w : ℕ → Bool} (hb : FibBlocks w) :
    BothLettersInfinite w := by
  have ht : {i | w i = true}.Infinite :=
    Set.infinite_of_forall_exists_gt fun a => ⟨a + 1 + letterCount w true (a + 1),
      (hb (a + 1)).1, by omega⟩
  refine ⟨ht, Set.infinite_of_forall_exists_gt fun a => ?_⟩
  obtain ⟨p, hp, hpa⟩ := ht.exists_gt a
  exact ⟨p + letterCount w true p + 1, (hb p).2 hp, by omega⟩

private theorem FibBlocks.positions {w : ℕ → Bool} (hb : FibBlocks w) (n : ℕ) (hn : 1 ≤ n) :
    letterPosition w true n = n - 1 + letterCount w true (n - 1) ∧
      letterPosition w false n = letterPosition w true n + n := by
  have hw := hb.bothLettersInfinite
  have ha : letterPosition w true n = n - 1 + letterCount w true (n - 1) :=
    (letterPosition_eq_iff hw.1 hn _).2 ⟨(hb (n - 1)).1, (hb.counts (n - 1)).1⟩
  refine ⟨ha, ?_⟩
  set p := letterPosition w true n
  obtain ⟨hp, hpc⟩ := (letterPosition_eq_iff hw.1 hn p).1 rfl
  refine (letterPosition_eq_iff hw.2 hn _).2 ⟨?_, ?_⟩
  · have := (hb p).2 hp
    rwa [hpc, show p + (n - 1) + 1 = p + n by omega] at this
  · rw [show p + n = p + letterCount w true p + 1 by omega, letterCount_succ, (hb p).1,
      (hb.counts p).2, hpc]
    simp

/-- The finite Fibonacci words carry the block structure of `0 ↦ 01`, `1 ↦ 0`. -/
private theorem fibMorph_blocks (u : List Bool) (j : ℕ) (hj : j < u.length) :
    j + letterCount (fun i => u.getD i false) false j < (fibMorph u).length ∧
      (fibMorph u).getD (j + letterCount (fun i => u.getD i false) false j) false = false ∧
      (u.getD j false = false →
        j + letterCount (fun i => u.getD i false) false j + 1 < (fibMorph u).length ∧
        (fibMorph u).getD (j + letterCount (fun i => u.getD i false) false j + 1) false =
          true) := by
  induction u generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    rcases j with _ | j
    · cases x <;> simp [fibMorph, fibSubst, letterCount_zero]
    · have hj' : j < xs.length := by simpa using hj
      have hc : letterCount (fun i => (x :: xs).getD i false) false (j + 1) =
          (if x = false then 1 else 0) + letterCount (fun i => xs.getD i false) false j := by
        clear ih hj hj'
        induction j with
        | zero => simp [letterCount_succ, letterCount_zero]
        | succ j ihj =>
          rw [letterCount_succ, ihj, letterCount_succ, List.getD_cons_succ, Nat.add_assoc]
      obtain ⟨i1, i2, i3⟩ := ih j hj'
      rw [hc]
      cases x
      · simp only [fibMorph, fibSubst, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil]; omega
        · rw [show j + 1 + (1 + letterCount (fun i => xs.getD i false) false j) =
            (j + letterCount (fun i => xs.getD i false) false j) + 2 by ring]
          simpa using i2
        · intro h
          rw [show j + 1 + (1 + letterCount (fun i => xs.getD i false) false j) + 1 =
            (j + letterCount (fun i => xs.getD i false) false j + 1) + 2 by ring]
          have := i3 (by simpa using h)
          exact ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
            by simpa using this.2⟩
      · simp only [fibMorph, fibSubst, Bool.true_eq_false, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil]; omega
        · rw [show j + 1 + (0 + letterCount (fun i => xs.getD i false) false j) =
            (j + letterCount (fun i => xs.getD i false) false j) + 1 by ring]
          simpa using i2
        · intro h
          rw [show j + 1 + (0 + letterCount (fun i => xs.getD i false) false j) + 1 =
            (j + letterCount (fun i => xs.getD i false) false j + 1) + 1 by ring]
          have := i3 (by simpa using h)
          exact ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
            by simpa using this.2⟩

/-- The Fibonacci word `f = abaab⋯` (`a = true`) has the block structure. -/
private theorem fibBlocks_fibonacci : FibBlocks (fun i => !fibInf i) := by
  intro j
  rw [letterCount_not]
  simp only [Bool.not_true]
  set u := fibWord (j + 2)
  have hju : j < u.length := fibInf_bound j
  have hcount : letterCount (fun i => u.getD i false) false j = letterCount fibInf false j :=
    letterCount_congr fun i hi => fibInf_agrees _ i (lt_trans hi hju)
  obtain ⟨b1, b2, b3⟩ := fibMorph_blocks u j hju
  rw [hcount] at b1 b2 b3
  have hmorph : fibMorph u = fibWord (j + 3) := rfl
  rw [hmorph] at b1 b2 b3
  refine ⟨?_, fun h => ?_⟩
  · rw [← fibInf_agrees _ _ b1, b2]
    rfl
  · have h' : u.getD j false = false := by
      rw [fibInf_agrees _ _ hju]
      simpa using h
    obtain ⟨c1, c2⟩ := b3 h'
    rw [← fibInf_agrees _ _ c1, c2]
    rfl

private theorem bothLettersInfinite_prepend (u : List Bool) {w : ℕ → Bool}
    (hw : BothLettersInfinite w) : BothLettersInfinite (u ++ₛ w) := by
  have key (α : Bool) (hα : {i | w i = α}.Infinite) : {i | (u ++ₛ w) i = α}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨i, hi, hia⟩ := hα.exists_gt a
    exact ⟨u.length + i, (Stream'.get_append_right i u w).trans hi, by omega⟩
  exact ⟨key true hw.1, key false hw.2⟩

private theorem alternating_prepend (j : ℕ) (w : ℕ → Bool) (i : ℕ) (hi : i < 2 * j) :
    ((List.replicate j [true, false]).flatten ++ₛ w) i = decide (i % 2 = 0) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [List.replicate_succ, List.flatten_cons]
    rcases i with _ | _ | i
    · rfl
    · rfl
    · change ((List.replicate j [true, false]).flatten ++ₛ w) i = _
      exact (ih i (by omega)).trans (by congr 1; apply propext; omega)

private theorem letterCount_alternating (α : Bool) (m : ℕ) :
    letterCount (fun i => decide (i % 2 = 0)) α (2 * m) = m := by
  induction m with
  | zero => simp [letterCount_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, letterCount_succ, letterCount_succ, ih]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    cases α <;> simp [h1, h2]

private theorem relativePosition_alternating_prefix {v : ℕ → Bool} (hv : BothLettersInfinite v)
    {j : ℕ} (hval : ∀ i < 2 * j, v i = decide (i % 2 = 0)) (n : ℕ) (hn : 1 ≤ n) (hnj : n ≤ j) :
    relativePosition v n = 1 := by
  have ha : letterPosition v true n = 2 * (n - 1) := by
    refine (letterPosition_eq_iff hv.1 hn _).2 ⟨?_, ?_⟩
    · rw [hval _ (by omega)]
      simp
    · rw [letterCount_congr fun i hi => hval i (by omega), letterCount_alternating]
  have hb : letterPosition v false n = 2 * (n - 1) + 1 := by
    refine (letterPosition_eq_iff hv.2 hn _).2 ⟨?_, ?_⟩
    · rw [hval _ (by omega)]
      simp [Nat.add_mod]
    · rw [letterCount_succ, letterCount_congr fun i hi => hval i (by omega),
        letterCount_alternating, hval _ (by omega)]
      simp
  simp only [relativePosition, ha, hb]
  push_cast
  ring

private theorem relativePosition_fibonacci (n : ℕ) (hn : 1 ≤ n) :
    relativePosition (fun i => !fibInf i) n = n := by
  have h := fibBlocks_fibonacci.positions n hn
  simp only [relativePosition, h.2]
  push_cast
  ring

/-! ### Deleting the first occurrence of a letter -/

private theorem letterPosition_lt_letterPosition {w : ℕ → Bool} {α : Bool}
    (hα : {i | w i = α}.Infinite) {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    letterPosition w α m < letterPosition w α n :=
  Nat.nth_strictMono hα (by omega)

private theorem le_letterPosition {w : ℕ → Bool} {α : Bool}
    (hα : {i | w i = α}.Infinite) (n : ℕ) : n - 1 ≤ letterPosition w α n := by
  have h := Nat.count_nth_of_infinite hα (n - 1)
  have := Nat.count_le (p := fun i => w i = α) (n := Nat.nth (fun i => w i = α) (n - 1))
  unfold letterPosition
  omega

private theorem bothLettersInfinite_deleteFirst {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (α : Bool) : BothLettersInfinite (deleteFirst w α) := by
  have key (β : Bool) (hβ : {i | w i = β}.Infinite) : {i | deleteFirst w α i = β}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨i, hi, hia⟩ := hβ.exists_gt (a + letterPosition w α 1 + 1)
    refine ⟨i - 1, ?_, by omega⟩
    change (if i - 1 < letterPosition w α 1 then w (i - 1) else w (i - 1 + 1)) = β
    rw [ite_eq_right (by omega), show i - 1 + 1 = i by omega]
    exact hi
  exact ⟨key true hw.1, key false hw.2⟩

private theorem letterCount_deleteFirst {w : ℕ → Bool} {α : Bool} (hα : {i | w i = α}.Infinite)
    (β : Bool) {i : ℕ} (hi : letterPosition w α 1 ≤ i) :
    letterCount (deleteFirst w α) β i + (if α = β then 1 else 0) = letterCount w β (i + 1) := by
  set q := letterPosition w α 1 with hq
  have hwq : w q = α := (letterPosition_eq_iff hα le_rfl q).1 rfl |>.1
  induction i, hi using Nat.le_induction with
  | base =>
    rw [letterCount_succ, hwq,
      letterCount_congr (w' := w) fun j hj => by simp [deleteFirst, ← hq, hj]]
  | succ i hi ih =>
    rw [letterCount_succ, letterCount_succ w β (i + 1), ← ih]
    have : deleteFirst w α i = w (i + 1) := by simp [deleteFirst, ← hq, show ¬ i < q by omega]
    rw [this]
    ring

/-- After deleting the first `α`, an occurrence of `β` lying after the deleted letter moves one
place to the left. -/
private theorem letterPosition_deleteFirst {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (α β : Bool) {n : ℕ} (hn : 1 ≤ n)
    (h : letterPosition w α 1 < letterPosition w β (n + if α = β then 1 else 0)) :
    letterPosition (deleteFirst w α) β n + 1 =
      letterPosition w β (n + if α = β then 1 else 0) := by
  have hinf (γ : Bool) : {i | w i = γ}.Infinite := by
    cases γ
    · exact hw.2
    · exact hw.1
  have hv := bothLettersInfinite_deleteFirst hw α
  have hvinf : {i | deleteFirst w α i = β}.Infinite := by
    cases β
    · exact hv.2
    · exact hv.1
  set P := letterPosition w β (n + if α = β then 1 else 0) with hP
  obtain ⟨hPw, hPc⟩ := (letterPosition_eq_iff (hinf β) (by split_ifs <;> omega) P).1 rfl
  have hcount := letterCount_deleteFirst (hinf α) β (i := P - 1) (by omega)
  rw [show P - 1 + 1 = P by omega, hPc] at hcount
  have hpos : letterPosition (deleteFirst w α) β n = P - 1 := by
    refine (letterPosition_eq_iff hvinf hn _).2 ⟨?_, ?_⟩
    · simp only [deleteFirst, ite_eq_right (show ¬ P - 1 < letterPosition w α 1 by omega),
        show P - 1 + 1 = P by omega, hPw]
    · split_ifs at hcount <;> omega
  omega

/-- Deleting the first `b` and then the first `a` shifts the relative position by one index,
once both deleted letters come before the `n`-th occurrences. -/
private theorem relativePosition_deletion_of {w : ℕ → Bool} (hw : BothLettersInfinite w)
    {n : ℕ} (hn : 1 ≤ n) (h1 : letterPosition w false 1 < letterPosition w true (n + 1))
    (h2 : letterPosition (deleteFirst w false) true 1 <
      letterPosition (deleteFirst w false) false n) :
    relativePosition (deletion w) n = relativePosition w (n + 1) := by
  have hv := bothLettersInfinite_deleteFirst hw false
  have hbb := letterPosition_deleteFirst hw false false hn
    (letterPosition_lt_letterPosition hw.2 le_rfl (by simp; omega))
  have hab := letterPosition_deleteFirst hw false true (n := n + 1) (by omega)
    h1
  have haa := letterPosition_deleteFirst hv true true hn
    (letterPosition_lt_letterPosition hv.1 le_rfl (by simp; omega))
  have hba := letterPosition_deleteFirst hv true false hn (by simpa using h2)
  simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Nat.add_zero] at hbb hab haa hba
  unfold relativePosition deletion
  omega

private theorem bothLettersInfinite_deletion {w : ℕ → Bool} (hw : BothLettersInfinite w) :
    BothLettersInfinite (deletion w) :=
  bothLettersInfinite_deleteFirst (bothLettersInfinite_deleteFirst hw false) true

/-- Eventually, deletion shifts the relative position by one index. -/
private theorem relativePosition_deletion_eventually {w : ℕ → Bool}
    (hw : BothLettersInfinite w) :
    ∃ N, ∀ n, N < n → relativePosition (deletion w) n = relativePosition w (n + 1) := by
  have hv := bothLettersInfinite_deleteFirst hw false
  refine ⟨letterPosition w false 1 + letterPosition (deleteFirst w false) true 1 + 2,
    fun n hn => relativePosition_deletion_of hw (by omega) ?_ ?_⟩
  · have := le_letterPosition hw.1 (n + 1)
    omega
  · have := le_letterPosition hv.2 n
    omega

/-! ### The iccanobiF substitution -/

private theorem fib_prefix_agrees (a b : Bool) (m i : ℕ)
    (hi : i < (a :: b :: (fibWord m).map (!·)).length) :
    (a :: b :: (fibWord m).map (!·)).getD i false = ([a, b] ++ₛ fun i => !fibInf i) i := by
  rcases i with _ | _ | j
  · rfl
  · rfl
  · have hj : j < (fibWord m).length := by simpa using hi
    change _ = !fibInf j
    rw [← fibInf_agrees m j hj]
    simp [hj, List.getD_eq_getElem?_getD]

/-- A prefix of a list agrees with whatever the whole list agrees with. -/
private theorem getD_of_append_eq {L M A : List Bool} (h : L ++ M = A) {s : ℕ → Bool}
    (hA : ∀ i < A.length, A.getD i false = s i) (i : ℕ) (hi : i < L.length) :
    L.getD i false = s i := by
  rw [← hA i (by rw [← h, List.length_append]; omega), ← h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-! ### Deleting a letter from a word with a finite prefix -/

/-- Deleting the first `α` from a word whose first letter is not `α`. -/
private theorem deleteFirst_cons_ne {x : ℕ → Bool} {α : Bool} (hx : {i | x i = α}.Infinite)
    (h0 : x 0 ≠ α) :
    deleteFirst x α = Stream'.cons (x 0) (deleteFirst (Stream'.tail x) α) := by
  have ht : {i | Stream'.tail x i = α}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨i, hi, hia⟩ := hx.exists_gt (a + 1)
    exact ⟨i - 1, by
      change x (i - 1 + 1) = α
      rwa [show i - 1 + 1 = i by omega], by omega⟩
  set q := letterPosition (Stream'.tail x) α 1 with hq
  obtain ⟨hqv, hqc⟩ := (letterPosition_eq_iff ht le_rfl q).1 rfl
  have hp : letterPosition x α 1 = q + 1 := by
    refine (letterPosition_eq_iff hx le_rfl _).2 ⟨hqv, ?_⟩
    rw [Nat.sub_self, letterCount_eq_zero_iff]
    have hz := letterCount_eq_zero_iff.1 (show letterCount (Stream'.tail x) α q = 0 by
      rw [hqc])
    intro i hi
    rcases i with _ | i
    · cases hx0 : x 0 <;> cases α <;> simp_all
    · exact hz i (by omega)
  funext i
  rcases i with _ | i
  · simp [deleteFirst, hp, Stream'.cons]
  · change (if i + 1 < letterPosition x α 1 then x (i + 1) else x (i + 1 + 1)) =
      (if i < q then Stream'.tail x i else Stream'.tail x (i + 1))
    rw [hp]
    by_cases hiq : i < q
    · simp only [show i + 1 < q + 1 by omega, hiq, ↓reduceIte]
      rfl
    · simp only [show ¬ i + 1 < q + 1 by omega, hiq, ↓reduceIte]
      rfl

private theorem deleteFirst_append_mem {w : ℕ → Bool} (hw : BothLettersInfinite w) {α : Bool}
    {u : List Bool} (hu : α ∈ u) : deleteFirst (u ++ₛ w) α = u.erase α ++ₛ w := by
  induction u with
  | nil => simp at hu
  | cons a u ih =>
    by_cases ha : a = α
    · subst ha
      rw [List.erase_cons_head]
      exact deleteFirst_of_head rfl
    · have hu' : α ∈ u := by simpa [Ne.symm ha] using hu
      have hinf : {i | ((a :: u) ++ₛ w) i = α}.Infinite := by
        have := bothLettersInfinite_prepend (a :: u) hw
        cases α
        · exact this.2
        · exact this.1
      rw [List.erase_cons_tail (by simpa using ha)]
      exact (deleteFirst_cons_ne hinf ha).trans (congrArg (Stream'.cons a) (ih hu'))

private theorem deleteFirst_append_not_mem {w : ℕ → Bool} (hw : BothLettersInfinite w)
    {α : Bool} {u : List Bool} (hu : α ∉ u) : deleteFirst (u ++ₛ w) α = u ++ₛ deleteFirst w α := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have ha : a ≠ α := fun h => hu (h ▸ List.mem_cons_self)
    have hu' : α ∉ u := fun h => hu (List.mem_cons_of_mem a h)
    have hinf : {i | ((a :: u) ++ₛ w) i = α}.Infinite := by
      have := bothLettersInfinite_prepend (a :: u) hw
      cases α
      · exact this.2
      · exact this.1
    exact (deleteFirst_cons_ne hinf ha).trans (congrArg (Stream'.cons a) (ih hu'))

private theorem count_true_add_count_false (u : List Bool) :
    u.count true + u.count false = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp <;> omega

/-- `j` deletions remove `j` letters of each kind from a prefix that has that many. -/
private theorem deletion_iterate_append {w : ℕ → Bool} (hw : BothLettersInfinite w) (j : ℕ) :
    ∀ u : List Bool, j ≤ u.count true → j ≤ u.count false →
      ∃ u' : List Bool, deletion^[j] (u ++ₛ w) = u' ++ₛ w ∧
        u'.count true = u.count true - j ∧ u'.count false = u.count false - j := by
  induction j with
  | zero => exact fun u _ _ => ⟨u, rfl, rfl, rfl⟩
  | succ j ih =>
    intro u ht hf
    have hfm : false ∈ u := List.count_pos_iff.1 (by omega)
    have htm : true ∈ u.erase false :=
      (List.mem_erase_of_ne (by simp)).2 (List.count_pos_iff.1 (by omega))
    have hd : deletion (u ++ₛ w) = (u.erase false).erase true ++ₛ w := by
      unfold deletion
      rw [deleteFirst_append_mem hw hfm, deleteFirst_append_mem hw htm]
    have c1 : ((u.erase false).erase true).count true = u.count true - 1 := by
      simp
    have c2 : ((u.erase false).erase true).count false = u.count false - 1 := by
      simp
    obtain ⟨u', h1, h2, h3⟩ := ih ((u.erase false).erase true) (by omega) (by omega)
    refine ⟨u', ?_, by omega, by omega⟩
    change deletion^[j] (deletion (u ++ₛ w)) = _
    rw [hd, h1]

/-- Deletions applied to a word that starts with a run of one letter shorten the run. -/
private theorem deletion_iterate_replicate (β : Bool) (i : ℕ) :
    ∀ (m : ℕ) (w : ℕ → Bool), BothLettersInfinite w → i ≤ m →
      ∃ w', deletion^[i] (List.replicate m β ++ₛ w) = List.replicate (m - i) β ++ₛ w' := by
  induction i with
  | zero => exact fun m w _ _ => ⟨w, rfl⟩
  | succ i ih =>
    intro m w hw him
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hstep : ∃ w', BothLettersInfinite w' ∧
        deletion (List.replicate (m + 1) β ++ₛ w) = List.replicate m β ++ₛ w' := by
      cases β
      · refine ⟨deleteFirst w true, bothLettersInfinite_deleteFirst hw true, ?_⟩
        unfold deletion
        rw [deleteFirst_append_mem hw (by simp), List.replicate_succ, List.erase_cons_head,
          deleteFirst_append_not_mem hw (by simp)]
      · have hw' := bothLettersInfinite_deleteFirst hw false
        refine ⟨deleteFirst w false, hw', ?_⟩
        unfold deletion
        rw [deleteFirst_append_not_mem hw (by simp), deleteFirst_append_mem hw' (by simp),
          List.replicate_succ, List.erase_cons_head]
    obtain ⟨w', hw', hd⟩ := hstep
    obtain ⟨w'', h⟩ := ih m w' hw' (by omega)
    refine ⟨w'', ?_⟩
    change deletion^[i] (deletion _) = _
    rw [hd, h]
    congr 2
    omega

/-- A list with no letter `!β` is a run of `β`. -/
private theorem eq_replicate_of_count_not {u : List Bool} {β : Bool} (h : u.count (!β) = 0) :
    u = List.replicate (u.count β) β := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have ha : a = β := by
      by_contra hab
      obtain rfl : a = !β := by cases a <;> cases β <;> simp_all
      simp at h
    subst ha
    have h' : u.count (!a) = 0 := by simpa using h
    rw [List.count_cons_self, List.replicate_succ, ← ih h']

private theorem count_map_fin (u : List Bool) :
    (u.map fun x => if x then (0 : Fin 2) else 1).count 0 = u.count true ∧
      (u.map fun x => if x then (0 : Fin 2) else 1).count 1 = u.count false := by
  induction u with
  | nil => simp
  | cons a u ih => cases a <;> simp [ih.1, ih.2]

/-- If a prefix of length `2k` has more than `k` letters `β`, then `k` deletions leave a word
starting with `β`. -/
private theorem deletion_iterate_head_of_lt {u : List Bool} {k : ℕ} {β : Bool}
    (hu : u.count β + u.count (!β) = 2 * k) (hlt : k < u.count β) {w : ℕ → Bool}
    (hw : BothLettersInfinite w) : deletion^[k] (u ++ₛ w) 0 = β := by
  set s := u.count (!β)
  have hst : s ≤ u.count true ∧ s ≤ u.count false := by
    cases β <;> simp only [s, Bool.not_true, Bool.not_false] at hu ⊢ <;> omega
  obtain ⟨u', h1, h2, h3⟩ := deletion_iterate_append hw s u hst.1 hst.2
  have hc : u'.count (!β) = 0 ∧ u'.count β = u.count β - s := by
    cases β <;> simp only [s, Bool.not_true, Bool.not_false] at h2 h3 ⊢ <;> omega
  have hrep := eq_replicate_of_count_not hc.1
  rw [hc.2] at hrep
  obtain ⟨w', h⟩ := deletion_iterate_replicate β (k - s) (u.count β - s) w hw (by omega)
  have e := Function.iterate_add_apply deletion (k - s) s (u ++ₛ w)
  rw [Nat.sub_add_cancel (by omega : s ≤ k), h1, hrep, h] at e
  refine (congrFun e 0).trans ?_
  obtain ⟨n, hn⟩ : ∃ n, u.count β - s - (k - s) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
    (by omega)).symm⟩
  rw [hn, List.replicate_succ]
  rfl

/-! ### The Fibonacci switch -/

/-- The switch substitution `a ↦ aab`, `b ↦ ab` in the coding of `fibInf` (`a = false`). -/
private def switchSubst : Bool → List Bool
  | false => [false, false, true]
  | true => [false, true]

/-- Conjugation: `ab · μ(x) = φ²(x) · ab`. -/
private theorem switch_conj (x : List Bool) :
    [false, true] ++ x.flatMap switchSubst = fibMorph (fibMorph x) ++ [false, true] := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have h : fibMorph (fibMorph (a :: x)) = fibMorph (fibSubst a) ++ fibMorph (fibMorph x) := by
      rw [show fibMorph (a :: x) = fibSubst a ++ fibMorph x from rfl, fibMorph_append]
    rw [h, List.append_assoc, ← ih, List.flatMap_cons, ← List.append_assoc,
      ← List.append_assoc]
    cases a <;> rfl

/-- A prefix of the Fibonacci word maps to a prefix of the Fibonacci word. -/
private theorem fibMorph_prefix {u : List Bool} (hu : ∀ i < u.length, u.getD i false = fibInf i) :
    ∀ i < (fibMorph u).length, (fibMorph u).getD i false = fibInf i := by
  set N := u.length
  have hN : N < (fibWord N).length := by have := fibWord_length N; omega
  have htake : (fibWord N).take N = u := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    have e1 := hu i h2
    have e2 := fibInf_agrees N i (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      List.getElem?_eq_getElem (show i < (fibWord N).length by omega), Option.getD_some] at e1 e2
    simp [e1, e2]
  have hsplit : fibWord (N + 1) = fibMorph u ++ fibMorph ((fibWord N).drop N) := by
    rw [show fibWord (N + 1) = fibMorph (fibWord N) from rfl, ← fibMorph_append, ← htake,
      List.take_append_drop]
  intro i hi
  rw [← fibInf_agrees (N + 1) i (by rw [hsplit, List.length_append]; omega), hsplit,
    getD_append_prefix _ _ _ hi]

/-- The switched image of a prefix of the Fibonacci word is the Fibonacci word shifted by two. -/
private theorem switch_prefix {u : List Bool} {x : Bool}
    (hu : ∀ i < (u ++ [x]).length, (u ++ [x]).getD i false = fibInf i) :
    ∀ i < (u.flatMap switchSubst).length,
      (u.flatMap switchSubst).getD i false = fibInf (i + 2) := by
  intro i hi
  have hc := switch_conj (u ++ [x])
  have hl := congrArg List.length hc
  have hx : 2 ≤ (switchSubst x).length := by cases x <;> simp [switchSubst]
  simp only [List.flatMap_append, List.length_append, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at hl
  have h1 := congrArg (fun l => l.getD (i + 2) false) hc
  have e1 : ([false, true] ++ (u ++ [x]).flatMap switchSubst).getD (i + 2) false =
      (u.flatMap switchSubst).getD i false := by
    rw [List.getD_append_right _ _ _ _ (by simp), List.flatMap_append,
      show i + 2 - [false, true].length = i by simp]
    exact getD_append_prefix _ _ _ hi
  have e2 : (fibMorph (fibMorph (u ++ [x])) ++ [false, true]).getD (i + 2) false =
      fibInf (i + 2) := by
    rw [getD_append_prefix _ _ _ (by omega)]
    exact fibMorph_prefix (fibMorph_prefix hu) _ (by omega)
  exact e1.symm.trans (h1.trans e2)

private theorem length_le_flatMap_switch (l : List Bool) :
    l.length ≤ (l.flatMap fun x => if x then [true, true, false] else [true, false]).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.length_nil] <;> omega

private theorem flatMap_switch_map_not (l : List Bool) :
    (l.map (!·)).flatMap (fun x => if x then [true, true, false] else [true, false]) =
      (l.flatMap switchSubst).map (!·) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ih, switchSubst]

private theorem getD_map_not {l : List Bool} {i : ℕ} (hi : i < l.length) :
    (l.map (!·)).getD i false = !(l.getD i false) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem deletion_fibonacci :
    deletion (fun i => !fibInf i) = fun i => !fibInf (i + 2) := by
  set f : ℕ → Bool := fun i => !fibInf i
  have hw := fibBlocks_fibonacci.bothLettersInfinite
  have h0 : f 0 = true := rfl
  have h1 : f 1 = false := rfl
  have hp : letterPosition f false 1 = 1 :=
    (letterPosition_eq_iff hw.2 le_rfl 1).2 ⟨h1, by
      rw [letterCount_succ, letterCount_zero]
      decide⟩
  have hd : deleteFirst f false = fun i => if i < 1 then f i else f (i + 1) := by
    funext i
    simp [deleteFirst, hp]
  unfold deletion
  rw [hd, deleteFirst_of_head (by simp [h0])]
  funext i
  simp [f]

/-! ### Periodic words and periodic gaps -/

/-- In a word of period `Q`, every window of length `Q` holds the same number of letters `β`. -/
private theorem letterCount_window {x : ℕ → Bool} {Q : ℕ} (hx : ∀ i, x (i + Q) = x i)
    (β : Bool) (p : ℕ) :
    letterCount (fun i => x (p + i)) β Q = letterCount x β Q := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← ih]
    set y : ℕ → Bool := fun i => x (p + i) with hy
    have h1 := letterCount_add y β 1 Q
    have h2 := letterCount_add y β Q 1
    have h3 : letterCount (fun i => y (Q + i)) β 1 = letterCount y β 1 :=
      letterCount_congr fun i hi => by
        have : i = 0 := by omega
        subst this
        simp only [hy, add_zero, hx]
    have h4 : (fun i => y (1 + i)) = fun i => x (p + 1 + i) := by
      funext i; simp only [hy]; congr 1; omega
    rw [h4] at h1
    rw [add_comm 1 Q] at h1
    omega

private theorem periodic_mod {x : ℕ → Bool} {Q : ℕ} (hx : ∀ i, x (i + Q) = x i) (i : ℕ) :
    x (i % Q) = x i := by
  conv_rhs => rw [← Nat.mod_add_div i Q]
  generalize i / Q = k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, hx, ih]

/-- A periodic word shifts the occurrences of each letter by a fixed amount. -/
private theorem letterPosition_add_period {x : ℕ → Bool} {β : Bool}
    (hβ : {i | x i = β}.Infinite) {Q : ℕ} (hQ : 0 < Q) (hx : ∀ i, x (i + Q) = x i) :
    1 ≤ letterCount x β Q ∧ ∀ n, 1 ≤ n →
      letterPosition x β (n + letterCount x β Q) = letterPosition x β n + Q := by
  refine ⟨?_, fun n hn => ?_⟩
  · obtain ⟨i, hi⟩ := hβ.nonempty
    by_contra h
    have h0 : letterCount x β Q = 0 := by omega
    have := (letterCount_eq_zero_iff.1 h0) (i % Q) (Nat.mod_lt _ hQ)
    rw [periodic_mod hx] at this
    simp only [Set.mem_ofPred_eq] at hi
    rw [hi] at this
    cases β <;> simp at this
  · obtain ⟨hmem, hcnt⟩ := (letterPosition_eq_iff hβ hn _).1 rfl
    refine (letterPosition_eq_iff hβ (by omega) _).2 ⟨by rw [hx, hmem], ?_⟩
    rw [letterCount_add, hcnt, letterCount_window hx]
    omega

/-- Periodic gaps between the occurrences of the first letter make the word periodic. -/
private theorem periodic_of_letterPosition_diff {x : ℕ → Bool} {β : Bool}
    (hβ : {i | x i = β}.Infinite) (h₀ : x 0 = β) {q : ℕ} (hq : 0 < q)
    (hd : ∀ n, 1 ≤ n → letterPosition x β (n + q + 1) - letterPosition x β (n + q) =
      letterPosition x β (n + 1) - letterPosition x β n) :
    ∃ Q, 0 < Q ∧ ∀ i, x (i + Q) = x i := by
  set P := letterPosition x β with hP
  have hP1 : P 1 = 0 := letterPosition_one_of_head h₀
  have hmono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : P m < P n :=
    letterPosition_lt_letterPosition hβ hm hmn
  set Q := P (q + 1) with hQ
  have hQpos : 0 < Q := by
    have := hmono le_rfl (show 1 < q + 1 by omega); omega
  have hshift : ∀ n, 1 ≤ n → P (n + q) = P n + Q := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [hP1, add_comm]; simp [hQ]
    | succ n hn ih =>
      have e1 := hd n hn
      have m1 := hmono (by omega : 1 ≤ n + q) (by omega : n + q < n + q + 1)
      have m2 := hmono hn (by omega : n < n + 1)
      rw [show n + 1 + q = n + q + 1 by omega]
      omega
  have hmemiff (i : ℕ) : x i = β ↔ ∃ n, 1 ≤ n ∧ P n = i := by
    constructor
    · intro hi
      refine ⟨letterCount x β i + 1, by omega, (letterPosition_eq_iff hβ (by omega) i).2 ⟨hi, ?_⟩⟩
      omega
    · rintro ⟨n, hn, rfl⟩
      exact ((letterPosition_eq_iff hβ hn _).1 rfl).1
  have hkey (i : ℕ) : x (i + Q) = β ↔ x i = β := by
    rw [hmemiff, hmemiff]
    constructor
    · rintro ⟨m, hm, hPm⟩
      have hmq : q + 1 ≤ m := by
        by_contra h
        have : P m < Q := hmono hm (by omega)
        omega
      refine ⟨m - q, by omega, ?_⟩
      have := hshift (m - q) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      omega
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n + q, by omega, hshift n hn⟩
  refine ⟨Q, hQpos, fun i => ?_⟩
  have := hkey i
  revert this
  cases x (i + Q) <;> cases x i <;> cases β <;> simp

/-- Deleting the initial run of `a`'s is a shift. -/
private theorem deleteFirst_true_iterate {w : ℕ → Bool} {k : ℕ} (hk : ∀ i < k, w i = true)
    (j : ℕ) (hj : j ≤ k) :
    (fun v => deleteFirst v true)^[j] w = fun i => w (i + j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    rw [deleteFirst_of_head (by simpa using hk j (by omega))]
    funext i
    congr 1
    omega

/-- Positions of `β` after deleting a prefix free of `β`. -/
private theorem letterPosition_shift {w : ℕ → Bool} {β : Bool} (hβ : {i | w i = β}.Infinite)
    {k : ℕ} (hk : ∀ i < k, w i = !β) :
    {i | w (i + k) = β}.Infinite ∧ ∀ n, 1 ≤ n →
      letterPosition w β n = letterPosition (fun i => w (i + k)) β n + k := by
  have hv : {i | w (i + k) = β}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨i, hi, hia⟩ := hβ.exists_gt (a + k)
    exact ⟨i - k, by
      have : k ≤ i := by
        by_contra h
        have := hk i (by omega)
        simp only [Set.mem_ofPred_eq] at hi
        rw [hi] at this; cases β <;> simp at this
      simpa [Nat.sub_add_cancel this] using hi, by omega⟩
  refine ⟨hv, fun n hn => ?_⟩
  obtain ⟨hmem, hcnt⟩ := (letterPosition_eq_iff hv hn _).1 rfl
  refine (letterPosition_eq_iff hβ hn _).2 ⟨hmem, ?_⟩
  rw [add_comm, letterCount_add, letterCount_const_ne hk, zero_add, ← hcnt]
  exact letterCount_congr fun i _ => by rw [add_comm]

/-- Counting a letter in the periodic word `u^ω` over one period. -/
private theorem letterCount_list {w : ℕ → Bool} (u : List Bool)
    (hw : ∀ i < u.length, w i = u.getD i false) (α : Bool) :
    letterCount w α u.length = u.count α := by
  induction u using List.reverseRecOn with
  | nil => simp [letterCount_zero]
  | append_singleton l x ih =>
    have hl : ∀ i < l.length, w i = l.getD i false := fun i hi => by
      rw [hw i (by simp; omega), List.getD_append _ _ _ _ hi]
    rw [List.length_append, List.length_singleton, letterCount_succ, ih hl, List.count_append,
      hw l.length (by simp), List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    simp only [List.getD_cons_zero, List.count_singleton]
    cases x <;> cases α <;> simp

/-! ### Upper and lower limits -/

open Filter Topology in
private theorem limsup_le_limsup_of_le_comp {u v : ℕ → ℝ} {s : ℕ → ℕ} {e : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (hu : IsBoundedUnder (· ≥ ·) atTop u) (hv : IsBoundedUnder (· ≤ ·) atTop v)
    (h : ∀ᶠ m in atTop, u m ≤ v (s m) + e m) :
    limsup u atTop ≤ limsup v atTop := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have h1 : ∀ᶠ n in atTop, v n < limsup v atTop + ε / 4 :=
    eventually_lt_of_limsup_lt (by linarith) hv
  have h2 : ∀ᶠ m in atTop, e m < ε / 4 := he.eventually (gt_mem_nhds (by linarith))
  calc limsup u atTop ≤ limsup v atTop + ε / 4 + ε / 4 := by
        refine limsup_le_of_le hu.isCoboundedUnder_le ?_
        filter_upwards [hs.eventually h1, h2, h] with m h1 h2 h
        linarith
    _ < limsup v atTop + ε := by linarith

open Filter Topology in
private theorem liminf_le_liminf_of_comp_le {u v : ℕ → ℝ} {s : ℕ → ℕ} {e : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (hu : IsBoundedUnder (· ≤ ·) atTop u) (hv : IsBoundedUnder (· ≥ ·) atTop v)
    (h : ∀ᶠ m in atTop, v (s m) - e m ≤ u m) :
    liminf v atTop ≤ liminf u atTop := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have h1 : ∀ᶠ n in atTop, liminf v atTop - ε / 4 < v n :=
    eventually_lt_of_lt_liminf (by linarith) hv
  have h2 : ∀ᶠ m in atTop, e m < ε / 4 := he.eventually (gt_mem_nhds (by linarith))
  have : liminf v atTop - ε / 4 - ε / 4 ≤ liminf u atTop := by
    refine le_liminf_of_le hu.isCoboundedUnder_ge ?_
    filter_upwards [hs.eventually h1, h2, h] with m h1 h2 h
    linarith
  linarith

/-! ### Extended Pisa fixed points

The block analysis of `PisaRelativePosition.lean` (whose lemmas are private there), repeated
for the fixed point of `a ↦ aᵏ b aˡ`, `b ↦ aᵐ`: the `n`-th `b` is the `b` of the block of the
`n`-th `a`, which gives `p_b(n + 1) + n m = n (k + 1 + l) + p_a(n + 1) m + k`. -/

namespace pisaFix

private def img (ϱ : Bool → List Bool) (w : ℕ → Bool) (j : ℕ) : List Bool :=
  (List.ofFn fun i : Fin j => w i).flatMap ϱ

private theorem img_zero (ϱ : Bool → List Bool) (w : ℕ → Bool) : img ϱ w 0 = [] := by
  simp [img]

private theorem img_succ (ϱ : Bool → List Bool) (w : ℕ → Bool) (j : ℕ) :
    img ϱ w (j + 1) = img ϱ w j ++ ϱ (w j) := by
  rw [img, List.ofFn_succ']
  simp [img]

private theorem apply_length_add {ϱ : Bool → List Bool} {w : ℕ → Bool}
    (hfix : IsSubstitutionImage ϱ w w) (j : ℕ) {i : ℕ} (hi : i < (ϱ (w j)).length) :
    w ((img ϱ w j).length + i) = (ϱ (w j)).getD i false := by
  have hlen : (img ϱ w j).length + i < (img ϱ w (j + 1)).length := by
    rw [img_succ, List.length_append]
    omega
  have h : w _ = (img ϱ w (j + 1)).getD _ false := hfix.2 (j + 1) _ hlen
  rw [h, img_succ, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

private theorem count_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  simp only [Nat.count_eq_card_filter_range]
  exact congrArg Finset.card (Finset.filter_congr fun i hi => h i (Finset.mem_range.1 hi))

private def pisa (k l m : ℕ) : Bool → List Bool := fun x : Bool =>
  if x then List.replicate k true ++ [false] ++ List.replicate l true else List.replicate m true

variable {k l m : ℕ} {w : ℕ → Bool}

private theorem length_pisa_true : (pisa k l m true).length = k + 1 + l := by
  simp [pisa]
  omega

private theorem length_pisa_false : (pisa k l m false).length = m := by
  simp [pisa]

private theorem getD_pisa_true {i : ℕ} (hi : i < k + 1 + l) :
    (pisa k l m true).getD i false = decide (i ≠ k) := by
  simp only [pisa, ite_true]
  rcases lt_trichotomy i k with h | rfl | h
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
      List.getD_replicate _ h]
    simp [h.ne]
  · rw [List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_replicate _ (by simp; omega)]
    simp [h.ne']

private theorem getD_pisa_false {i : ℕ} (hi : i < m) :
    (pisa k l m false).getD i false = true := by
  simp only [pisa, Bool.false_eq_true, ite_false]
  exact List.getD_replicate _ hi

private theorem apply_length_img (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hfix : IsSubstitutionImage (pisa k l m) w w) (j : ℕ) :
    w (img (pisa k l m) w j).length = true := by
  cases h : w j with
  | false =>
    have := apply_length_add hfix j (i := 0) (by rw [h, length_pisa_false]; omega)
    rwa [Nat.add_zero, h, getD_pisa_false (by omega)] at this
  | true =>
    have := apply_length_add hfix j (i := 0) (by rw [h, length_pisa_true]; omega)
    rw [Nat.add_zero, h, getD_pisa_true (by omega)] at this
    exact this.trans (decide_eq_true (by omega))

private theorem le_length_img (hk : 1 ≤ k) (hm : 1 ≤ m) (j : ℕ) :
    j ≤ (img (pisa k l m) w j).length := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [img_succ, List.length_append]
    cases w j
    · rw [length_pisa_false]
      omega
    · rw [length_pisa_true]
      omega

private theorem infinite_true (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hfix : IsSubstitutionImage (pisa k l m) w w) : {i | w i = true}.Infinite :=
  Set.infinite_of_forall_exists_gt fun N =>
    ⟨_, apply_length_img hk hm hfix (N + 1),
      Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (le_length_img (w := w) (l := l) hk hm (N + 1))⟩

/-- The `b` of the block of an `a` at position `j` is at `|σ(w₀ ⋯ w_{j-1})| + k`. -/
private theorem false_of_true (_hk : 1 ≤ k)
    (hfix : IsSubstitutionImage (pisa k l m) w w) {j : ℕ} (hwj : w j = true) :
    w ((img (pisa k l m) w j).length + k) = false := by
  have hlt : k < (pisa k l m (w j)).length := by
    rw [hwj, length_pisa_true]
    omega
  rw [apply_length_add hfix j hlt, hwj, getD_pisa_true (by omega)]
  simp

private theorem infinite_false (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hfix : IsSubstitutionImage (pisa k l m) w w) : {i | w i = false}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨j, hj, hjN⟩ := (infinite_true hk hm hfix).exists_gt N
  exact ⟨_, false_of_true hk hfix hj,
    by have := le_length_img (w := w) (l := l) hk hm j; omega⟩

private theorem count_add_count (j : ℕ) :
    Nat.count (fun i => w i = true) j + Nat.count (fun i => w i = false) j = j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.count_succ, Nat.count_succ]
    cases w j <;> simp <;> omega

private theorem length_img (j : ℕ) :
    (img (pisa k l m) w j).length =
      Nat.count (fun i => w i = true) j * (k + 1 + l) + Nat.count (fun i => w i = false) j * m := by
  induction j with
  | zero => simp [img_zero]
  | succ j ih =>
    rw [img_succ, List.length_append, ih, Nat.count_succ, Nat.count_succ]
    cases w j
    · simp [length_pisa_false]
      ring
    · simp [length_pisa_true]
      ring

private theorem count_false_length_img (hfix : IsSubstitutionImage (pisa k l m) w w) (j : ℕ) :
    Nat.count (fun i => w i = false) (img (pisa k l m) w j).length =
      Nat.count (fun i => w i = true) j := by
  induction j with
  | zero => simp [img_zero]
  | succ j ih =>
    rw [img_succ, List.length_append, Nat.count_add, ih, Nat.count_succ]
    cases h : w j with
    | false =>
      rw [length_pisa_false, Nat.count_of_forall_not
        (p := fun i => w ((img (pisa k l m) w j).length + i) = false) fun i hi => ?_]
      · simp
      · rw [apply_length_add hfix j (by rw [h, length_pisa_false]; exact hi), h,
          getD_pisa_false hi]
        simp
    | true =>
      rw [length_pisa_true, count_congr
        (p := fun i => w ((img (pisa k l m) w j).length + i) = false) (q := fun i => i = k)
        fun i hi => ?_]
      · have hone : Nat.count (fun i => i = k) (k + 1 + l) = 1 := by
          rw [Nat.count_eq_card_filter_range, Finset.filter_eq']
          simp [show k < k + 1 + l by omega]
        simp [hone]
      · rw [apply_length_add hfix j (by rw [h, length_pisa_true]; exact hi), h,
          getD_pisa_true hi]
        simp

private theorem letterPosition_false_succ (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hfix : IsSubstitutionImage (pisa k l m) w w) (n : ℕ) :
    letterPosition w false (n + 1) + n * m =
      n * (k + 1 + l) + letterPosition w true (n + 1) * m + k := by
  have hinf := infinite_true hk hm hfix
  have hwj : w (Nat.nth (fun i => w i = true) n) = true := Nat.nth_mem_of_infinite hinf n
  have hcj := Nat.count_nth_of_infinite hinf n
  have hj : letterPosition w true (n + 1) = Nat.nth (fun i => w i = true) n := by
    simp [letterPosition]
  rw [hj]
  generalize Nat.nth (fun i => w i = true) n = j at hwj hcj
  have hb := false_of_true (l := l) (m := m) hk hfix hwj
  have hcount : Nat.count (fun i => w i = false) ((img (pisa k l m) w j).length + k) = n := by
    rw [Nat.count_add, count_false_length_img hfix, hcj, Nat.count_of_forall_not
      (p := fun i => w ((img (pisa k l m) w j).length + i) = false) fun i hi => ?_, Nat.add_zero]
    rw [apply_length_add hfix j (by rw [hwj, length_pisa_true]; omega), hwj,
      getD_pisa_true (by omega)]
    simp
    omega
  have hpos : letterPosition w false (n + 1) = (img (pisa k l m) w j).length + k := by
    have := Nat.nth_count (p := fun i => w i = false) hb
    rw [hcount] at this
    simpa [letterPosition] using this
  have hsum := count_add_count (w := w) j
  rw [hcj] at hsum
  rw [hpos, length_img, hcj]
  generalize Nat.count (fun i => w i = false) j = c at hsum ⊢
  subst hsum
  ring

/-- The identity `p_b(n) = m p_a(n) + (k + l + 1 - m) n + m - l - 1` of Theorem 57. -/
private theorem letterPosition_identity (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hfix : IsSubstitutionImage (pisa k l m) w w) (n : ℕ) (hn : 1 ≤ n) :
    (letterPosition w false n : ℤ) =
      m * letterPosition w true n + (k + l + 1 - m : ℤ) * n + m - l - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := letterPosition_false_succ hk hm hfix n
  have hz : (letterPosition w false (n + 1) : ℤ) + n * m =
      n * (k + 1 + l) + letterPosition w true (n + 1) * m + k := by
    exact_mod_cast h
  push_cast
  linear_combination hz

end pisaFix

/-- Two words in `𝒲` in which the `n`-th `b` comes after the `n`-th `a` and is placed by the same
rule `p_b(n) = F(p_a(n), n)` are equal: at the first position where they differ, the word
with the letter `b` there would force the other one to have its `b` there too. -/
private theorem eq_of_letterPosition_rule_aux {w w' : ℕ → Bool} (hw : BothLettersInfinite w)
    (hw' : BothLettersInfinite w') (F : ℕ → ℕ → ℤ)
    (h : ∀ n, 1 ≤ n → (letterPosition w false n : ℤ) = F (letterPosition w true n) n)
    (h' : ∀ n, 1 ≤ n → (letterPosition w' false n : ℤ) = F (letterPosition w' true n) n)
    (hlt' : ∀ n, 1 ≤ n → letterPosition w' true n < letterPosition w' false n)
    {i : ℕ} (hpre : ∀ j < i, w j = w' j) (hi : w i = true) (hi' : w' i = false) : False := by
  set n := letterCount w' false i + 1 with hn
  have hb' : letterPosition w' false n = i :=
    (letterPosition_eq_iff hw'.2 (by omega) i).2 ⟨hi', by omega⟩
  have hlt := hlt' n (by omega)
  rw [hb'] at hlt
  obtain ⟨hja, hjc⟩ := (letterPosition_eq_iff hw'.1 (by omega) (letterPosition w' true n)).1 rfl
  have ha : letterPosition w true n = letterPosition w' true n := by
    refine (letterPosition_eq_iff hw.1 (by omega) _).2 ⟨?_, ?_⟩
    · rw [hpre _ hlt, hja]
    · rw [letterCount_congr fun t ht => hpre t (by omega), hjc]
  have hb : letterPosition w false n = i := by
    have := h n (by omega)
    rw [ha, ← h' n (by omega), hb'] at this
    exact_mod_cast this
  have := ((letterPosition_eq_iff hw.2 (by omega) _).1 hb).1
  rw [hi] at this
  exact absurd this (by simp)

private theorem eq_of_letterPosition_rule {w w' : ℕ → Bool} (hw : BothLettersInfinite w)
    (hw' : BothLettersInfinite w') (F : ℕ → ℕ → ℤ)
    (h : ∀ n, 1 ≤ n → (letterPosition w false n : ℤ) = F (letterPosition w true n) n)
    (h' : ∀ n, 1 ≤ n → (letterPosition w' false n : ℤ) = F (letterPosition w' true n) n)
    (hlt : ∀ n, 1 ≤ n → letterPosition w true n < letterPosition w false n)
    (hlt' : ∀ n, 1 ≤ n → letterPosition w' true n < letterPosition w' false n) : w = w' := by
  by_contra hne
  have hex : ∃ i, w i ≠ w' i := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hne (funext hall)
  classical
  set i := Nat.find hex
  have hi : w i ≠ w' i := Nat.find_spec hex
  have hpre : ∀ j < i, w j = w' j := fun j hj => by
    by_contra hj'
    exact Nat.find_min hex hj hj'
  cases h1 : w i <;> cases h2 : w' i <;> rw [h1, h2] at hi
  · exact hi rfl
  · exact eq_of_letterPosition_rule_aux hw' hw F h' h hlt (fun j hj => (hpre j hj).symm) h2 h1
  · exact eq_of_letterPosition_rule_aux hw hw' F h h' hlt' hpre h1 h2
  · exact hi rfl

/-- The `n`-th `b` comes after the `n`-th `a` in a word satisfying the Pisa identity. -/
private theorem letterPosition_lt_of_pisa_identity {w : ℕ → Bool} (hw : BothLettersInfinite w)
    {k l m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (h : ∀ n, 1 ≤ n → (letterPosition w false n : ℤ) =
      m * letterPosition w true n + (k + l + 1 - m : ℤ) * n + m - l - 1)
    (n : ℕ) (hn : 1 ≤ n) : letterPosition w true n < letterPosition w false n := by
  have h1 := h n hn
  have h2 := le_letterPosition hw.1 n
  have h3 : ((n - 1 : ℕ) : ℤ) ≤ letterPosition w true n := by exact_mod_cast h2
  push_cast [Nat.cast_sub hn] at h3
  have h4 : (0 : ℤ) ≤ ((m : ℤ) - 1) * (letterPosition w true n - (n - 1)) :=
    mul_nonneg (by have : (1 : ℤ) ≤ m := by exact_mod_cast hm
                   linarith) (by linarith)
  have : (letterPosition w true n : ℤ) < letterPosition w false n := by
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  exact_mod_cast this

/-- The periodic word `(aʲ bʲ)^ω` is the clone `φ_j((ab)^ω)`. -/
private theorem blocks_eq_clone {j : ℕ} (hj : 1 ≤ j) :
    (fun i => decide (i % (2 * j) < j)) = fun i => (fun i => decide (i % 2 = 0)) (i / j) := by
  funext i
  have h := Nat.mod_mul_right_div_self i j 2
  rw [Nat.mul_comm j 2] at h
  have hlt : i % (2 * j) < j ↔ i % (2 * j) / j = 0 := by
    rw [Nat.div_eq_zero_iff]
    omega
  simp only [decide_eq_decide]
  rw [hlt, h]

/-! ### Frequencies of substitution images -/

private theorem count_img (μ : Bool → List Bool) (w : ℕ → Bool) (α : Bool) (j : ℕ) :
    (pisaFix.img μ w j).count α =
      letterCount w true j * (μ true).count α + letterCount w false j * (μ false).count α := by
  induction j with
  | zero => simp [pisaFix.img_zero, letterCount_zero]
  | succ j ih =>
    rw [pisaFix.img_succ, List.count_append, ih, letterCount_succ, letterCount_succ]
    cases w j <;> simp <;> ring

private theorem length_img_gen (μ : Bool → List Bool) (w : ℕ → Bool) (j : ℕ) :
    (pisaFix.img μ w j).length =
      letterCount w true j * (μ true).length + letterCount w false j * (μ false).length := by
  induction j with
  | zero => simp [pisaFix.img_zero, letterCount_zero]
  | succ j ih =>
    rw [pisaFix.img_succ, List.length_append, ih, letterCount_succ, letterCount_succ]
    cases w j <;> simp <;> ring

private theorem letterCount_le_self (x : ℕ → Bool) (α : Bool) (d : ℕ) : letterCount x α d ≤ d := by
  simpa [letterCount] using Finset.card_filter_le (Finset.range d) (fun i => x i = α)

open Filter Topology in
/-- A ratio `t/s` within a bounded distance of `p x + q (s - x)`, with `x/s → f`, tends to
`p f + q (1 - f)`. -/
private theorem tendsto_ratio_of_near {s x t : ℕ → ℕ} {f p q K : ℝ}
    (hs : Tendsto s atTop atTop)
    (hf : Tendsto (fun M => (x M : ℝ) / s M) atTop (𝓝 f))
    (h1 : ∀ M, p * x M + q * ((s M : ℝ) - x M) ≤ t M)
    (h2 : ∀ M, (t M : ℝ) ≤ p * x M + q * ((s M : ℝ) - x M) + K) :
    Tendsto (fun M => (t M : ℝ) / s M) atTop (𝓝 (p * f + q * (1 - f))) := by
  have he : Tendsto (fun M => ((t M : ℝ) - (p * x M + q * ((s M : ℝ) - x M))) / s M) atTop
      (𝓝 0) := by
    have hK : Tendsto (fun M => K / (s M : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat K).comp hs
    refine squeeze_zero (fun M => div_nonneg (by linarith [h1 M]) (Nat.cast_nonneg _))
      (fun M => ?_) hK
    exact div_le_div_of_nonneg_right (by linarith [h2 M]) (Nat.cast_nonneg _)
  have hmain := ((hf.const_mul p).add (((tendsto_const_nhds (x := (1 : ℝ))).sub hf).const_mul
    q)).add he
  rw [add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [hs.eventually_ge_atTop 1] with M hM
  have hs0 : (s M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp
  ring

open Filter Topology in
private theorem frequency_image_aux (μ : Bool → List Bool) (hμa : μ true ≠ [])
    (hμb : μ false ≠ []) {w v : ℕ → Bool} (hv : IsSubstitutionImage μ w v) {f : ℝ}
    (hf : Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 f)) (α : Bool) :
    Tendsto (fun m : ℕ => (letterCount v α m : ℝ) / m) atTop
      (𝓝 (((μ true).count α * f + (μ false).count α * (1 - f)) /
        ((μ true).length * f + (μ false).length * (1 - f)))) := by
  have hA : 1 ≤ (μ true).length := List.length_pos_iff.2 hμa
  have hB : 1 ≤ (μ false).length := List.length_pos_iff.2 hμb
  set K := (μ true).length + (μ false).length with hK
  have hlen := length_img_gen μ w
  have hge : ∀ j, j ≤ (pisaFix.img μ w j).length := fun j => by
    rw [hlen]
    have := letterCount_true_add_false w j
    nlinarith
  have hle : ∀ j, (pisaFix.img μ w j).length ≤ K * j := fun j => by
    rw [hlen]
    have := letterCount_true_add_false w j
    nlinarith
  let s : ℕ → ℕ := fun M => Nat.findGreatest (fun m => (pisaFix.img μ w m).length ≤ M) M
  have hs1 : ∀ M, (pisaFix.img μ w (s M)).length ≤ M := fun M =>
    Nat.findGreatest_spec (P := fun m => (pisaFix.img μ w m).length ≤ M) (Nat.zero_le M)
      (by simp [pisaFix.img_zero])
  have hs2 : ∀ M, M < (pisaFix.img μ w (s M)).length + K := fun M => by
    have hsucc : M < (pisaFix.img μ w (s M + 1)).length := by
      by_cases h : s M + 1 ≤ M
      · exact lt_of_not_ge (Nat.findGreatest_is_greatest
        (P := fun m => (pisaFix.img μ w m).length ≤ M) (n := M) (k := s M + 1) (lt_add_one _) h)
      · have := hge (s M + 1)
        omega
    have : (pisaFix.img μ w (s M + 1)).length ≤ (pisaFix.img μ w (s M)).length + K := by
      rw [pisaFix.img_succ, List.length_append]
      cases w (s M) <;> simp only [K] <;> omega
    omega
  have hs : Tendsto s atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨K * b + K, fun M hM => ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 := hs2 M
    have h2 := hle (s M)
    have h3 : K * s M ≤ K * b := Nat.mul_le_mul_left _ hlt.le
    omega
  -- the counts at the cut points
  have hcount : ∀ j, letterCount v α (pisaFix.img μ w j).length = (pisaFix.img μ w j).count α :=
    fun j => letterCount_list _ (fun i hi => hv.2 j i hi) α
  have hfalse : ∀ j, (letterCount w false j : ℝ) = (j : ℝ) - letterCount w true j := fun j => by
    have := letterCount_true_add_false w j
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast this
  have hfs : Tendsto (fun M => (letterCount w true (s M) : ℝ) / s M) atTop (𝓝 f) := hf.comp hs
  -- numerator
  have hnum : Tendsto (fun M => (letterCount v α M : ℝ) / s M) atTop
      (𝓝 ((μ true).count α * f + (μ false).count α * (1 - f))) := by
    refine tendsto_ratio_of_near (K := K) hs hfs (fun (M : ℕ) => ?_) (fun (M : ℕ) => ?_)
    · have hsplit := letterCount_add v α (pisaFix.img μ w (s M)).length
        (M - (pisaFix.img μ w (s M)).length)
      rw [Nat.add_sub_cancel' (hs1 M), hcount, count_img] at hsplit
      rw [hsplit, ← hfalse]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ)
        (letterCount (fun i => v ((pisaFix.img μ w (s M)).length + i)) α
        (M - (pisaFix.img μ w (s M)).length))]
    · have hsplit := letterCount_add v α (pisaFix.img μ w (s M)).length
        (M - (pisaFix.img μ w (s M)).length)
      rw [Nat.add_sub_cancel' (hs1 M), hcount, count_img] at hsplit
      have hr := letterCount_le_self (fun i => v ((pisaFix.img μ w (s M)).length + i)) α
        (M - (pisaFix.img μ w (s M)).length)
      have hr' : M - (pisaFix.img μ w (s M)).length ≤ K := by have := hs2 M; omega
      have hr'' : (letterCount (fun i => v ((pisaFix.img μ w (s M)).length + i)) α
          (M - (pisaFix.img μ w (s M)).length) : ℝ) ≤ K := by exact_mod_cast hr.trans hr'
      rw [hsplit, ← hfalse]
      push_cast
      linarith
  -- denominator
  have hden : Tendsto (fun M : ℕ => (M : ℝ) / s M) atTop
      (𝓝 ((μ true).length * f + (μ false).length * (1 - f))) := by
    refine tendsto_ratio_of_near (t := fun M => M) (K := K) hs hfs (fun (M : ℕ) => ?_)
      (fun (M : ℕ) => ?_)
    · have := hs1 M
      rw [hlen] at this
      have h' : ((letterCount w true (s M) * (μ true).length +
          letterCount w false (s M) * (μ false).length : ℕ) : ℝ) ≤ M := by exact_mod_cast this
      push_cast at h'
      rw [hfalse] at h'
      linarith
    · have := hs2 M
      rw [hlen] at this
      have h' : (M : ℝ) < ((letterCount w true (s M) * (μ true).length +
          letterCount w false (s M) * (μ false).length + K : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      rw [hfalse] at h'
      linarith
  -- the limit of `f` lies in `[0, 1]`, so the mean length is positive
  have hf0 : 0 ≤ f := ge_of_tendsto' hf fun m => by positivity
  have hf1 : f ≤ 1 := le_of_tendsto' hf fun m =>
    div_le_one_of_le₀ (by exact_mod_cast letterCount_le_self w true m) (Nat.cast_nonneg _)
  have hAr : (1 : ℝ) ≤ (μ true).length := by exact_mod_cast hA
  have hBr : (1 : ℝ) ≤ (μ false).length := by exact_mod_cast hB
  have hL : ((μ true).length * f + (μ false).length * (1 - f) : ℝ) ≠ 0 := by nlinarith
  refine (hnum.div hden hL).congr' ?_
  filter_upwards [hs.eventually_ge_atTop 1] with M hM
  have hs0 : (s M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact div_div_div_cancel_right₀ hs0 _ _

/-! ### Gap codings -/

private theorem gap_step {w : ℕ → Bool} {α : Bool} (hα : {i | w i = α}.Infinite)
    {σ : Bool → ℕ}
    (h : ∀ n, 1 ≤ n → letterPosition w α (n + 1) - letterPosition w α n = σ (w (n - 1)))
    (n : ℕ) (hn : 1 ≤ n) :
    letterPosition w α (n + 1) = letterPosition w α n + σ (w (n - 1)) := by
  have := letterPosition_lt_letterPosition hα hn (show n < n + 1 by omega)
  have := h n hn
  omega

/-- A word starting with `a` is determined by the coding of the gaps between its `a`'s. -/
private theorem gap_coding_unique {w w' : ℕ → Bool} (ha : {i | w i = true}.Infinite)
    (ha' : {i | w' i = true}.Infinite) (h0 : w 0 = true) (h0' : w' 0 = true) {σ : Bool → ℕ}
    (h : ∀ n, 1 ≤ n → letterPosition w true (n + 1) - letterPosition w true n = σ (w (n - 1)))
    (h' : ∀ n, 1 ≤ n → letterPosition w' true (n + 1) - letterPosition w' true n =
      σ (w' (n - 1))) : w = w' := by
  funext i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [h0, h0']
  have hc' : letterCount w' true i = letterCount w true i :=
    (letterCount_congr fun j hj => ih j hj).symm
  have hc1 : 1 ≤ letterCount w true i := by
    have := letterCount_mono w true (show 1 ≤ i from hi)
    simp [letterCount_succ, letterCount_zero, h0] at this
    omega
  have hci : letterCount w true i ≤ i := by
    simpa [letterCount] using Finset.card_filter_le (Finset.range i) (fun j => w j = true)
  set c := letterCount w true i with hc
  set j := letterPosition w true c with hj
  have hji : j < i := by
    simp only [hj, letterPosition]
    exact Nat.nth_lt_of_lt_count (by rw [← letterCount_eq_count]; omega)
  have hjw := (letterPosition_eq_iff ha hc1 j).1 hj.symm
  have hj' : letterPosition w' true c = j := by
    refine (letterPosition_eq_iff ha' hc1 j).2 ⟨?_, ?_⟩
    · rw [← ih j hji]
      exact hjw.1
    · rw [← letterCount_congr fun k hk => ih k (by omega)]
      exact hjw.2
  have hs := gap_step ha h c hc1
  have hs' := gap_step ha' h' c hc1
  rw [← hj] at hs
  rw [hj', ← ih (c - 1) (by omega)] at hs'
  rw [Bool.eq_iff_iff]
  rw [show (w i = true) ↔ letterPosition w true (c + 1) = i from
      ((letterPosition_eq_iff ha (by omega) i).trans (by simp [hc])).symm,
    show (w' i = true) ↔ letterPosition w' true (c + 1) = i from
      ((letterPosition_eq_iff ha' (by omega) i).trans (by simp [hc'])).symm, hs, hs']

private theorem letterPosition_const_true (n : ℕ) (hn : 1 ≤ n) :
    letterPosition (fun _ => true) true n = n - 1 :=
  (letterPosition_eq_iff (by simp [Set.infinite_univ]) hn _).2
    ⟨rfl, letterCount_const fun _ _ => rfl⟩

private theorem bothLettersInfinite_alternating :
    BothLettersInfinite fun i => decide (i % 2 = 0) :=
  bothLettersInfinite_of_dimers fun m => by
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m) % 2 = 0 := by omega
    simp [h1, h2]

private theorem letterPosition_alternating (n : ℕ) (hn : 1 ≤ n) :
    letterPosition (fun i => decide (i % 2 = 0)) true n = 2 * (n - 1) ∧
      letterPosition (fun i => decide (i % 2 = 0)) false n = 2 * (n - 1) + 1 := by
  have hv := bothLettersInfinite_alternating
  constructor
  · refine (letterPosition_eq_iff hv.1 hn _).2 ⟨?_, ?_⟩
    · simp
    · rw [letterCount_alternating]
  · refine (letterPosition_eq_iff hv.2 hn _).2 ⟨?_, ?_⟩
    · simp [Nat.add_mod]
    · rw [letterCount_succ, letterCount_alternating]
      simp

/-- The forward half of Theorem 46: if the gaps of a word starting with `a` are coded by its
letters, the `a`-gap coding is `(2, 1)` or `(2, 2)`, and the word is `f` or `(ab)^ω`. -/
private theorem gap_codings_forward {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (h₀ : w 0 = true) {σa σb : Bool → ℕ}
    (hca : ∀ n, 1 ≤ n →
      letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)))
    (hcb : ∀ n, 1 ≤ n →
      letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1)))
    {f : ℕ → Bool} (hf : {i | f i = true}.Infinite) (hf0 : f 0 = true)
    (hfc : σa true = 2 → σa false = 1 → ∀ n, 1 ≤ n →
      letterPosition f true (n + 1) - letterPosition f true n = σa (f (n - 1))) :
    w = f ∨ w = fun i => decide (i % 2 = 0) := by
  have SA := gap_step hw.1 hca
  have SB := gap_step hw.2 hcb
  have PA : ∀ n j, 1 ≤ n → w j = true → letterCount w true j = n - 1 →
      letterPosition w true n = j := fun n j hn h1 h2 =>
    (letterPosition_eq_iff hw.1 hn j).2 ⟨h1, h2⟩
  have PB : ∀ n j, 1 ≤ n → w j = false → letterCount w false j = n - 1 →
      letterPosition w false n = j := fun n j hn h1 h2 =>
    (letterPosition_eq_iff hw.2 hn j).2 ⟨h1, h2⟩
  have QA : ∀ n j, 1 ≤ n → letterPosition w true n = j →
      w j = true ∧ letterCount w true j = n - 1 := fun n j hn h =>
    (letterPosition_eq_iff hw.1 hn j).1 h
  have QB : ∀ n j, 1 ≤ n → letterPosition w false n = j →
      w j = false ∧ letterCount w false j = n - 1 := fun n j hn h =>
    (letterPosition_eq_iff hw.2 hn j).1 h
  have pa1 : letterPosition w true 1 = 0 := letterPosition_one_of_head h₀
  rcases Bool.eq_false_or_eq_true (w 1) with h1 | h1
  · -- `w = aa⋯`: the `a`-gaps are all `1` and `w` is the all-`a` word
    exfalso
    have pa2 := PA 2 1 (by norm_num) h1 (by simp [letterCount_succ, letterCount_zero, h₀])
    have e := SA 1 le_rfl
    simp only [Nat.reduceAdd, Nat.reduceSub, pa2, pa1, h₀] at e
    replace e : σa true = 1 := by omega
    have hc : w = fun _ => true := by
      refine gap_coding_unique hw.1 (by simp [Set.infinite_univ]) h₀ rfl hca fun n hn => ?_
      show _ - _ = σa true
      rw [letterPosition_const_true _ (by omega), letterPosition_const_true _ hn]
      omega
    have := hw.2
    rw [hc] at this
    simp at this
  have pb1 := PB 1 1 le_rfl h1 (by simp [letterCount_succ, letterCount_zero, h₀])
  rcases Bool.eq_false_or_eq_true (w 2) with h2 | h2
  · -- `w = aba⋯`
    have pa2 := PA 2 2 (by norm_num) h2 (by simp [letterCount_succ, letterCount_zero, h₀, h1])
    have e1 := SA 1 le_rfl
    simp only [Nat.reduceAdd, Nat.reduceSub, pa2, pa1, h₀] at e1
    replace e1 : σa true = 2 := by omega
    by_cases hy1 : σa false = 1
    · exact Or.inl (gap_coding_unique hw.1 hf h₀ hf0 hca (hfc e1 hy1))
    by_cases hy2 : σa false = 2
    · refine Or.inr (gap_coding_unique hw.1 bothLettersInfinite_alternating.1 h₀ rfl hca
        fun n hn => ?_)
      rw [(letterPosition_alternating _ (by omega)).1, (letterPosition_alternating _ hn).1]
      have : ∀ x, σa x = 2 := fun x => by cases x <;> assumption
      rw [this]
      omega
    exfalso
    have h3 : w 3 = false := by
      by_contra h3
      rw [Bool.not_eq_false] at h3
      have pa3 := PA 3 3 (by norm_num) h3
        (by simp [letterCount_succ, letterCount_zero, h₀, h1, h2])
      have e := SA 2 (by norm_num)
      simp only [Nat.reduceAdd, Nat.reduceSub, pa3, pa2, h1] at e
      omega
    have h4 : w 4 = false := by
      by_contra h4
      rw [Bool.not_eq_false] at h4
      have pa3 := PA 3 4 (by norm_num) h4
        (by simp [letterCount_succ, letterCount_zero, h₀, h1, h2, h3])
      have e := SA 2 (by norm_num)
      simp only [Nat.reduceAdd, Nat.reduceSub, pa3, pa2, h1] at e
      omega
    have pb2 := PB 2 3 (by norm_num) h3 (by simp [letterCount_succ, letterCount_zero, h₀, h1, h2])
    have pb3 := PB 3 4 (by norm_num) h4
      (by simp [letterCount_succ, letterCount_zero, h₀, h1, h2, h3])
    have f1 := SB 1 le_rfl
    simp only [Nat.reduceAdd, Nat.reduceSub, pb2, pb1, h₀] at f1
    replace f1 : σb true = 2 := by omega
    have f2 := SB 2 (by norm_num)
    simp only [Nat.reduceAdd, Nat.reduceSub, pb3, pb2, h1] at f2
    replace f2 : σb false = 1 := by omega
    have f3 := SB 3 (by norm_num)
    simp only [Nat.reduceAdd, Nat.reduceSub, pb3, h2, f1] at f3
    replace f3 : letterPosition w false 4 = 6 := by omega
    have f4 := SB 4 (by norm_num)
    simp only [Nat.reduceAdd, Nat.reduceSub, f3, h3, f2] at f4
    replace f4 : letterPosition w false 5 = 7 := by omega
    have q4 := QB 4 6 (by norm_num) f3
    have h5 : w 5 = true := by
      by_contra h5
      rw [Bool.not_eq_true] at h5
      have := q4.2
      simp [letterCount_succ, letterCount_zero, h₀, h1, h2, h3, h4, h5] at this
    have pa3 := PA 3 5 (by norm_num) h5
      (by simp [letterCount_succ, letterCount_zero, h₀, h1, h2, h3, h4])
    have e3 := SA 3 (by norm_num)
    simp only [Nat.reduceAdd, Nat.reduceSub, pa3, h2, e1] at e3
    replace e3 : letterPosition w true 4 = 7 := by omega
    have := (QA 4 7 (by norm_num) e3).1
    rw [(QB 5 7 (by norm_num) f4).1] at this
    exact Bool.false_ne_true this
  · -- `w = abb⋯`
    exfalso
    have pb2 := PB 2 2 (by norm_num) h2 (by simp [letterCount_succ, letterCount_zero, h₀, h1])
    have f1 := SB 1 le_rfl
    simp only [Nat.reduceAdd, Nat.reduceSub, pb2, pb1, h₀] at f1
    replace f1 : σb true = 1 := by omega
    rcases Bool.eq_false_or_eq_true (w 3) with h3 | h3
    · -- `w = abba⋯`
      have pa2 := PA 2 3 (by norm_num) h3
        (by simp [letterCount_succ, letterCount_zero, h₀, h1, h2])
      have e1 := SA 1 le_rfl
      simp only [Nat.reduceAdd, Nat.reduceSub, pa2, pa1, h₀] at e1
      replace e1 : σa true = 3 := by omega
      rcases Bool.eq_false_or_eq_true (w 4) with h4 | h4
      · have pa3 := PA 3 4 (by norm_num) h4
          (by simp [letterCount_succ, letterCount_zero, h₀, h1, h2, h3])
        have e2 := SA 2 (by norm_num)
        simp only [Nat.reduceAdd, Nat.reduceSub, pa3, pa2, h1] at e2
        replace e2 : σa false = 1 := by omega
        have e3 := SA 3 (by norm_num)
        simp only [Nat.reduceAdd, Nat.reduceSub, pa3, h2, e2] at e3
        replace e3 : letterPosition w true 4 = 5 := by omega
        have h5 := (QA 4 5 (by norm_num) e3).1
        have e4 := SA 4 (by norm_num)
        simp only [Nat.reduceAdd, Nat.reduceSub, e3, h3, e1] at e4
        replace e4 : letterPosition w true 5 = 8 := by omega
        have q5 := (QA 5 8 (by norm_num) e4).2
        have h6 : w 6 = false := by
          by_contra h6
          rw [Bool.not_eq_false] at h6
          simp [letterCount_succ, letterCount_zero, h₀, h1, h2, h3, h4, h5, h6] at q5
          split_ifs at q5 <;> omega
        have h7 : w 7 = false := by
          by_contra h7
          rw [Bool.not_eq_false] at h7
          simp [letterCount_succ, letterCount_zero, h₀, h1, h2, h3, h4, h5, h6, h7] at q5
        have pb3 := PB 3 6 (by norm_num) h6
          (by simp [letterCount_succ, letterCount_zero, h₀, h1, h2, h3, h4, h5])
        have pb4 := PB 4 7 (by norm_num) h7
          (by simp [letterCount_succ, letterCount_zero, h₀, h1, h2, h3, h4, h5, h6])
        have f2 := SB 2 (by norm_num)
        simp only [Nat.reduceAdd, Nat.reduceSub, pb3, pb2, h1] at f2
        replace f2 : σb false = 4 := by omega
        have f3 := SB 3 (by norm_num)
        simp only [Nat.reduceAdd, Nat.reduceSub, pb3, pb4, h2, f2] at f3
        omega
      · have pb3 := PB 3 4 (by norm_num) h4
          (by simp [letterCount_succ, letterCount_zero, h₀, h1, h2, h3])
        have f2 := SB 2 (by norm_num)
        simp only [Nat.reduceAdd, Nat.reduceSub, pb3, pb2, h1] at f2
        replace f2 : σb false = 2 := by omega
        have f3 := SB 3 (by norm_num)
        simp only [Nat.reduceAdd, Nat.reduceSub, pb3, h2, f2] at f3
        replace f3 : letterPosition w false 4 = 6 := by omega
        have f4 := SB 4 (by norm_num)
        simp only [Nat.reduceAdd, Nat.reduceSub, f3, h3, f1] at f4
        replace f4 : letterPosition w false 5 = 7 := by omega
        have q4 := QB 4 6 (by norm_num) f3
        have h5 : w 5 = true := by
          by_contra h5
          rw [Bool.not_eq_true] at h5
          have := q4.2
          simp [letterCount_succ, letterCount_zero, h₀, h1, h2, h3, h4, h5] at this
        have pa3 := PA 3 5 (by norm_num) h5
          (by simp [letterCount_succ, letterCount_zero, h₀, h1, h2, h3, h4])
        have e2 := SA 2 (by norm_num)
        simp only [Nat.reduceAdd, Nat.reduceSub, pa3, pa2, h1] at e2
        replace e2 : σa false = 2 := by omega
        have e3 := SA 3 (by norm_num)
        simp only [Nat.reduceAdd, Nat.reduceSub, pa3, h2, e2] at e3
        replace e3 : letterPosition w true 4 = 7 := by omega
        have := (QA 4 7 (by norm_num) e3).1
        rw [(QB 5 7 (by norm_num) f4).1] at this
        exact Bool.false_ne_true this
    · -- `w = abbb⋯`: all `b`-gaps are `1`, so `w` has a single `a`
      have pb3 := PB 3 3 (by norm_num) h3
        (by simp [letterCount_succ, letterCount_zero, h₀, h1, h2])
      have f2 := SB 2 (by norm_num)
      simp only [Nat.reduceAdd, Nat.reduceSub, pb3, pb2, h1] at f2
      replace f2 : σb false = 1 := by omega
      have hσ : ∀ x, σb x = 1 := fun x => by cases x <;> assumption
      have hpb : ∀ n, 1 ≤ n → letterPosition w false n = n := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          rcases Nat.eq_zero_or_pos n with rfl | hpos
          · exact pb1
          · rw [SB n hpos, ih hpos, hσ]
      refine hw.1 ((Set.finite_singleton 0).subset fun i hi => ?_)
      by_contra h
      have := (QB i i (by simp at h; omega) (hpb i (by simp at h; omega))).1
      simp_all

/-! ### Reflecting gap codings -/

private theorem gap_codings_not (w : ℕ → Bool) (P : (Bool → ℕ) → Prop)
    (hP : ∀ σ, P σ → P fun x => σ (!x)) :
    (∃ σa σb : Bool → ℕ, P σa ∧ P σb ∧ ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) →
      ∃ σa σb : Bool → ℕ, P σa ∧ P σb ∧ ∀ n, 1 ≤ n →
        letterPosition (fun i => !w i) true (n + 1) - letterPosition (fun i => !w i) true n =
            σa ((fun i => !w i) (n - 1)) ∧
          letterPosition (fun i => !w i) false (n + 1) - letterPosition (fun i => !w i) false n =
            σb ((fun i => !w i) (n - 1)) := by
  rintro ⟨σa, σb, ha, hb, h⟩
  refine ⟨fun x => σb (!x), fun x => σa (!x), hP _ hb, hP _ ha, fun n hn => ?_⟩
  simp only [letterPosition_not, Bool.not_true, Bool.not_false, Bool.not_not]
  exact ⟨(h n hn).2, (h n hn).1⟩

private theorem gap_codings_not_iff (w : ℕ → Bool) (P : (Bool → ℕ) → Prop)
    (hP : ∀ σ, P σ → P fun x => σ (!x)) :
    (∃ σa σb : Bool → ℕ, P σa ∧ P σb ∧ ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
      ∃ σa σb : Bool → ℕ, P σa ∧ P σb ∧ ∀ n, 1 ≤ n →
        letterPosition (fun i => !w i) true (n + 1) - letterPosition (fun i => !w i) true n =
            σa ((fun i => !w i) (n - 1)) ∧
          letterPosition (fun i => !w i) false (n + 1) - letterPosition (fun i => !w i) false n =
            σb ((fun i => !w i) (n - 1)) := by
  refine ⟨gap_codings_not w P hP, fun h => ?_⟩
  have := gap_codings_not (fun i => !w i) P hP h
  simpa only [Bool.not_not] using this

private theorem not_eq_iff {w v : ℕ → Bool} : ((fun i => !w i) = fun i => !v i) ↔ w = v := by
  constructor
  · intro h
    funext i
    simpa using congrFun h i
  · rintro rfl
    rfl

/-! ### Mean values of the position functions (Proposition 33, Theorem 34) -/

namespace meanValues

open Filter Topology

private theorem infinite_of {w : ℕ → Bool} (hw : BothLettersInfinite w) (α : Bool) :
    {i | w i = α}.Infinite := by
  cases α with
  | false => exact hw.2
  | true => exact hw.1

/-- `p_α(k) < m` exactly when at least `k` letters `α` come before `m`. -/
private theorem pos_lt_iff {w : ℕ → Bool} {α : Bool} (hα : {i | w i = α}.Infinite) {k m : ℕ}
    (hk : 1 ≤ k) : letterPosition w α k < m ↔ k ≤ letterCount w α m := by
  rw [letterCount_eq_count, letterPosition]
  rw [← Nat.lt_nth_iff_count_lt (p := fun i => w i = α) hα]
  omega


private theorem count_pos_self {w : ℕ → Bool} {α : Bool} (hα : {i | w i = α}.Infinite) {n : ℕ}
    (_hn : 1 ≤ n) : letterCount w α (letterPosition w α n) = n - 1 := by
  rw [letterCount_eq_count, letterPosition]
  exact Nat.count_nth_of_infinite hα (n - 1)

private theorem mem_pos {w : ℕ → Bool} {α : Bool} (hα : {i | w i = α}.Infinite) (n : ℕ) :
    w (letterPosition w α n) = α :=
  Nat.nth_mem_of_infinite hα (n - 1)

private theorem count_add_count_not (w : ℕ → Bool) (α : Bool) (m : ℕ) :
    letterCount w α m + letterCount w (!α) m = m := by
  induction m with
  | zero => simp [letterCount_zero]
  | succ m ih =>
    rw [letterCount_succ, letterCount_succ]
    cases α <;> cases h : w m <;> simp_all <;> omega

private theorem pos_ne {w : ℕ → Bool} {α : Bool} (hw : BothLettersInfinite w) (k n : ℕ) :
    letterPosition w α k ≠ letterPosition w (!α) n := by
  intro h
  have h1 := mem_pos (infinite_of hw α) k
  have h2 := mem_pos (infinite_of hw (!α)) n
  rw [h] at h1
  rw [h1] at h2
  cases α <;> simp at h2

/-- If the `n`-th `α` comes before the `n`-th `!α`, then `p_α(n) ≤ 2n - 2 < p_{!α}(n)`. -/
private theorem between_of_lt {w : ℕ → Bool} {α : Bool} (hw : BothLettersInfinite w) {n : ℕ}
    (hn : 1 ≤ n) (h : letterPosition w α n < letterPosition w (!α) n) :
    letterPosition w α n + 2 ≤ 2 * n ∧ 2 * n ≤ letterPosition w (!α) n + 1 := by
  have hα := infinite_of hw α
  have hβ := infinite_of hw (!α)
  have c1 := count_pos_self hα hn
  have c2 := count_pos_self hβ hn
  have s1 := count_add_count_not w α (letterPosition w α n)
  have s2 := count_add_count_not w α (letterPosition w (!α) n)
  have h1 : letterCount w (!α) (letterPosition w α n) < n := by
    by_contra hc
    have := (pos_lt_iff hβ hn).2 (not_lt.1 hc)
    omega
  have h2 : n ≤ letterCount w α (letterPosition w (!α) n) := (pos_lt_iff hα hn).1 h
  omega

/-- `|p_α(n) - (2n-2)| ≤ |r(n)|`, in real form. -/
private theorem abs_pos_sub_le {w : ℕ → Bool} (hw : BothLettersInfinite w) {n : ℕ} (hn : 1 ≤ n) :
    |(letterPosition w true n : ℝ) - (2 * n - 2)| ≤
      |(letterPosition w false n : ℝ) - letterPosition w true n| := by
  rcases lt_or_gt_of_ne (pos_ne (α := true) hw n n) with h | h
  · have := between_of_lt (α := true) hw hn h
    simp only [Bool.not_true] at this
    have a1 : (letterPosition w true n : ℝ) + 2 ≤ 2 * n := by exact_mod_cast this.1
    have a2 : (2 * n : ℝ) ≤ letterPosition w false n + 1 := by exact_mod_cast this.2
    have := le_abs_self ((letterPosition w false n : ℝ) - letterPosition w true n)
    rw [abs_le]; constructor <;> linarith
  · have := between_of_lt (α := false) hw hn h
    simp only [Bool.not_false] at this
    have a1 : (letterPosition w false n : ℝ) + 2 ≤ 2 * n := by exact_mod_cast this.1
    have a2 : (2 * n : ℝ) ≤ letterPosition w true n + 1 := by exact_mod_cast this.2
    have := neg_abs_le ((letterPosition w false n : ℝ) - letterPosition w true n)
    rw [abs_le]; constructor <;> linarith

private theorem pos_ge {w : ℕ → Bool} (hw : BothLettersInfinite w) (α : Bool) (n : ℕ) : n - 1 ≤
    letterPosition w α n := by
  have h := Nat.count_nth_of_infinite (infinite_of hw α) (n - 1)
  have := Nat.count_le (p := fun i => w i = α) (n := Nat.nth (fun i => w i = α) (n - 1))
  unfold letterPosition
  omega

/-- Cross relation, first half: with `k = #_α(p_{!α}(n))`, `(U k - 1)(V n - 1) < 1`. -/
private theorem cross_lt {w : ℕ → Bool} (hw : BothLettersInfinite w) (α : Bool) {n : ℕ} (hn : 1 ≤ n)
    (hv : n ≤ letterPosition w (!α) n) :
    ((letterPosition w α (letterPosition w (!α) n - n + 1) : ℝ) /
        ((letterPosition w (!α) n - n + 1 : ℕ) : ℝ) - 1) *
      ((letterPosition w (!α) n : ℝ) / n - 1) < 1 := by
  set v := letterPosition w (!α) n with hv_def
  set k := v - n + 1 with hk_def
  have hk : 1 ≤ k := by omega
  have hc : letterCount w (!α) v = n - 1 := count_pos_self (infinite_of hw (!α)) hn
  have hs := count_add_count_not w α v
  have hlt : letterPosition w α k < v := (pos_lt_iff (infinite_of hw α) hk).2 (by omega)
  have hge := pos_ge hw α k
  set u := letterPosition w α k
  have hu1 : (u : ℝ) + 1 ≤ v := by exact_mod_cast hlt
  have hu2 : (k : ℝ) - 1 ≤ u := by
    have : k - 1 + 1 = k := by omega
    have h' : ((k - 1 : ℕ) : ℝ) ≤ u := by exact_mod_cast hge
    rw [Nat.cast_sub hk] at h'; simpa using h'
  have hvk : (v : ℝ) = n + k - 1 := by
    have : v + 1 = n + k := by omega
    have : (v : ℝ) + 1 = n + k := by exact_mod_cast this
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_sub_one hkpos.ne', div_sub_one hnpos.ne', div_mul_div_comm, div_lt_one (by positivity)]
  rw [hvk]
  nlinarith

/-- Cross relation, second half: with `j = #_{!α}(p_α(n))`, `p_{!α}(j+1) > p_α(n) = n + j - 1`. -/
private theorem cross_gt {w : ℕ → Bool} (hw : BothLettersInfinite w) (α : Bool) {n : ℕ} (hn : 1 ≤
    n) :
    letterPosition w α n + 1 = n + letterCount w (!α) (letterPosition w α n) ∧
      letterPosition w α n < letterPosition w (!α) (letterCount w (!α) (letterPosition w α n) +
          1) := by
  have hc : letterCount w α (letterPosition w α n) = n - 1 := count_pos_self (infinite_of hw α) hn
  have hs := count_add_count_not w α (letterPosition w α n)
  refine ⟨by omega, ?_⟩
  rcases lt_or_gt_of_ne (pos_ne (α := α) hw n
    (letterCount w (!α) (letterPosition w α n) + 1)) with h | h
  · exact h
  · have := (pos_lt_iff (infinite_of hw (!α)) (by omega)).1 h
    omega

private theorem one_le_liminf {w : ℕ → Bool} (hw : BothLettersInfinite w) (α : Bool)
    (hU : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (letterPosition w α n : ℝ) / n)) :
    1 ≤ liminf (fun n : ℕ => (letterPosition w α n : ℝ) / n) atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hcob : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ => (letterPosition w α n : ℝ) / n) :=
    hU.isCoboundedUnder_ge
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hle : 1 - ε ≤ liminf (fun n : ℕ => (letterPosition w α n : ℝ) / n) atTop := by
    apply le_liminf_of_le hcob
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hge : ((n : ℝ) - 1) ≤ letterPosition w α n := by
      have h := pos_ge hw α n
      have : ((n - 1 : ℕ) : ℝ) ≤ letterPosition w α n := by exact_mod_cast h
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    rw [le_div_iff₀ (by linarith)]
    have hNn : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have : 1 < ε * N := by rwa [div_lt_iff₀ hε, mul_comm] at hN
    nlinarith
  linarith

private theorem cross_eq {w : ℕ → Bool} (hw : BothLettersInfinite w) (α : Bool)
    (hU : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (letterPosition w α n : ℝ) / n))
    (hV : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (letterPosition w (!α) n : ℝ) / n)) :
    (liminf (fun n : ℕ => (letterPosition w α n : ℝ) / n) atTop - 1) *
      (limsup (fun n : ℕ => (letterPosition w (!α) n : ℝ) / n) atTop - 1) = 1 := by
  set U := fun n : ℕ => (letterPosition w α n : ℝ) / n with hU_def
  set V := fun n : ℕ => (letterPosition w (!α) n : ℝ) / n with hV_def
  have hU0 : ∀ n, 0 ≤ U n := fun n => by positivity
  have hV0 : ∀ n, 0 ≤ V n := fun n => by positivity
  have hUb : IsBoundedUnder (· ≥ ·) atTop U := ⟨0, eventually_map.2 (Eventually.of_forall hU0)⟩
  have hVb : IsBoundedUnder (· ≥ ·) atTop V := ⟨0, eventually_map.2 (Eventually.of_forall hV0)⟩
  have hγ : 1 ≤ liminf U atTop := one_le_liminf hw α hU
  have hβ : 1 ≤ limsup V atTop :=
    (one_le_liminf hw (!α) hV).trans (liminf_le_limsup hV hVb)
  set γ := liminf U atTop
  set β := limsup V atTop
  rcases lt_trichotomy ((γ - 1) * (β - 1)) 1 with hlt | heq | hgt
  · exfalso
    -- choose s > γ, t > β with (s-1)(t-1) < 1
    have hcont : Tendsto (fun δ : ℝ => (γ + δ - 1) * (β + δ - 1)) (𝓝 0)
        (𝓝 ((γ + 0 - 1) * (β + 0 - 1))) :=
      ((((continuous_const.add continuous_id).sub continuous_const).mul
        ((continuous_const.add continuous_id).sub continuous_const)).tendsto 0)
    obtain ⟨δ, hδ1, hδ0⟩ := ((tendsto_nhdsWithin_of_tendsto_nhds hcont).eventually
      (gt_mem_nhds (by simpa using hlt))).and self_mem_nhdsWithin |>.exists (f := 𝓝[>] (0 : ℝ))
    replace hδ0 : 0 < δ := hδ0
    set s := γ + δ
    set t := β + δ
    set c := (s - 1) * (t - 1)
    have hc0 : 0 < c := mul_pos (show 0 < γ + δ - 1 by linarith) (show 0 < β + δ - 1 by linarith)
    have hfreq := frequently_lt_of_liminf_lt hU.isCoboundedUnder_ge (show γ < s by linarith)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt (show β < t by linarith) hV)
    -- j(n) → ∞
    have hj : ∀ J : ℕ, ∀ᶠ n in atTop, J ≤ letterCount w (!α) (letterPosition w α n) := by
      intro J
      filter_upwards [eventually_ge_atTop (letterPosition w (!α) (J + 1) + 2)] with n hn
      have h1 := pos_ge hw α n
      have := (pos_lt_iff (infinite_of hw (!α)) (show 1 ≤ J + 1 by omega)
        (m := letterPosition w α n)).1 (by omega)
      omega
    obtain ⟨J, hJ⟩ := exists_nat_gt (4 / (1 - c) + M)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - c))
    obtain ⟨n, hnU, hnj, hnN⟩ := (hfreq.and_eventually ((hj J).and (eventually_ge_atTop (N +
        1)))).exists
    have hn : 1 ≤ n := by omega
    obtain ⟨hu, hlt'⟩ := cross_gt hw α hn
    set j := letterCount w (!α) (letterPosition w α n)
    have hJM : M ≤ j + 1 := by
      have : (M : ℝ) < J := by
        have : 0 < 4 / (1 - c) := div_pos (by norm_num) (by linarith)
        linarith
      have : M < J := by exact_mod_cast this
      omega
    have hVj := hM (j + 1) hJM
    simp only [hV_def] at hVj
    simp only [hU_def] at hnU
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hj1pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    rw [div_lt_iff₀ hnpos] at hnU
    rw [div_lt_iff₀ hj1pos] at hVj
    have e1 : (letterPosition w α n : ℝ) + 1 = n + j := by exact_mod_cast hu
    have e2 : (letterPosition w α n : ℝ) + 1 ≤ letterPosition w (!α) (j + 1) := by exact_mod_cast
        hlt'
    push_cast at hVj
    have hjJ : (J : ℝ) ≤ j := by exact_mod_cast hnj
    have hnN' : (N : ℝ) + 1 ≤ n := by exact_mod_cast hnN
    have h1c : 0 < 1 - c := by linarith
    have hA : 4 ≤ (1 - c) * (j + 1) := by
      have : 4 / (1 - c) < j + 1 := by
        have : (0 : ℝ) ≤ M := by positivity
        linarith
      rw [div_lt_iff₀ h1c] at this; linarith
    have hB : 2 ≤ (1 - c) * n := by
      have : 2 / (1 - c) < n := by linarith
      rw [div_lt_iff₀ h1c] at this; linarith
    -- n - 1 < (t-1)(j+1), j - 1 < (s-1) n
    have i1 : (n : ℝ) - 1 < (t - 1) * (j + 1) := by nlinarith
    have i2 : (j : ℝ) - 1 < (s - 1) * n := by nlinarith
    have hj1 : (1 : ℝ) ≤ j := by
      have : (1 - c) * (j + 1) ≤ j + 1 := by nlinarith
      linarith
    have := mul_lt_mul'' i1 i2 (by linarith) (by linarith)
    nlinarith
  · exact heq
  · exfalso
    have hγ1 : 1 < γ := by
      by_contra h
      have : (γ - 1) * (β - 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
    have hβ1 : 1 < β := by
      by_contra h
      have : (γ - 1) * (β - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    have hcont : Tendsto (fun δ : ℝ => (γ - δ - 1) * (β - δ - 1)) (𝓝 0)
        (𝓝 ((γ - 0 - 1) * (β - 0 - 1))) :=
      ((((continuous_const.sub continuous_id).sub continuous_const).mul
        ((continuous_const.sub continuous_id).sub continuous_const)).tendsto 0)
    have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < γ - 1 ∧ δ < β - 1 :=
      (gt_mem_nhds (by linarith : (0 : ℝ) < γ - 1)).and (gt_mem_nhds (by linarith))
    obtain ⟨δ, ⟨hδ1, hδ2, hδ3⟩, hδ0⟩ := ((tendsto_nhdsWithin_of_tendsto_nhds hcont).eventually
      (lt_mem_nhds (by simpa using hgt))).and (nhdsWithin_le_nhds hsmall) |>.and self_mem_nhdsWithin
      |>.exists (f := 𝓝[>] (0 : ℝ))
    replace hδ0 : 0 < δ := hδ0
    set s := γ - δ
    set t := β - δ
    obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf (show s < γ by linarith) hUb)
    have hfreq := frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop hV0) (show t < β by
        linarith)
    have hgrow : Tendsto (fun n : ℕ => (t - 1) * (n : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop).const_mul_atTop (by linarith)
    obtain ⟨n, hnV, hnK, hn1⟩ := (hfreq.and_eventually
      ((hgrow.eventually_ge_atTop (K : ℝ)).and (eventually_ge_atTop 1))).exists
    simp only [hV_def] at hnV
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [lt_div_iff₀ hnpos] at hnV
    have hvn : n + K ≤ letterPosition w (!α) n := by
      have : (n : ℝ) + K < letterPosition w (!α) n := by nlinarith
      exact_mod_cast this.le
    have hcr := cross_lt hw α hn1 (by omega)
    have hUk := hK (letterPosition w (!α) n - n + 1) (by omega)
    simp only [hU_def] at hUk
    have hV1 : t - 1 < (letterPosition w (!α) n : ℝ) / n - 1 := by
      rw [lt_sub_iff_add_lt, sub_add_cancel, lt_div_iff₀ hnpos]; linarith
    have hU1 : s - 1 < (letterPosition w α (letterPosition w (!α) n - n + 1) : ℝ) /
        ((letterPosition w (!α) n - n + 1 : ℕ) : ℝ) - 1 := by linarith
    have hst : 1 < (s - 1) * (t - 1) := hδ1
    have := mul_lt_mul'' hU1 hV1 (by linarith) (by linarith)
    linarith

private theorem rel_div_eq (w : ℕ → Bool) (n : ℕ) :
    (relativePosition w n : ℝ) / n =
      (letterPosition w false n : ℝ) / n - (letterPosition w true n : ℝ) / n := by
  simp only [relativePosition, Int.cast_sub, Int.cast_natCast, sub_div]

private theorem freq_sum {w : ℕ → Bool} {m : ℕ} (hm : m ≠ 0) :
    (letterCount w true m : ℝ) / m = 1 - (letterCount w false m : ℝ) / m := by
  have h := count_add_count_not w true m
  simp only [Bool.not_true] at h
  have h' : (letterCount w true m : ℝ) + letterCount w false m = m := by exact_mod_cast h
  rw [eq_sub_iff_add_eq, ← add_div, h', div_self (Nat.cast_ne_zero.2 hm)]

private theorem freqB_of_freqA {w : ℕ → Bool} {d : ℝ}
    (h : Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 d)) :
    Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 (1 - d)) := by
  refine (tendsto_const_nhds.sub h).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  rw [freq_sum hm]; ring

private theorem freqA_of_freqB {w : ℕ → Bool} {d : ℝ}
    (h : Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d)) :
    Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 (1 - d)) := by
  refine (tendsto_const_nhds.sub h).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  rw [freq_sum hm]

/-- A real limit of `p_α(n)/n` gives the frequency of `α`. -/
private theorem freq_of_pos_tendsto {w : ℕ → Bool} (hw : BothLettersInfinite w) (α : Bool) {c : ℝ}
    (h : Tendsto (fun n : ℕ => (letterPosition w α n : ℝ) / n) atTop (𝓝 c)) :
    1 ≤ c ∧ Tendsto (fun m : ℕ => (letterCount w α m : ℝ) / m) atTop (𝓝 (1 / c)) := by
  have hc : 1 ≤ c := by
    have := one_le_liminf hw α h.isBoundedUnder_le
    rwa [h.liminf_eq] at this
  refine ⟨hc, ?_⟩
  have hd : (0 : ℝ) < 1 / c := by positivity
  refine ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw α).1 (1 / c) hd ?_).2 ?_
  · rw [div_le_one (by linarith)]; exact hc
  · rwa [one_div_one_div]

/-- If `r(n)/n` converges in the extended reals, the frequency of `b` exists. -/
private theorem master {w : ℕ → Bool} (hw : BothLettersInfinite w) {L : EReal}
    (hL : Tendsto (fun n : ℕ => (((relativePosition w n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 L)) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
      Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d) := by
  set A := fun n : ℕ => (letterPosition w true n : ℝ) / n with hA_def
  set B := fun n : ℕ => (letterPosition w false n : ℝ) / n with hB_def
  set r := fun n : ℕ => (relativePosition w n : ℝ) / n with hr_def
  have hrAB : ∀ n, r n = B n - A n := fun n => rel_div_eq w n
  have hA0 : ∀ n, 0 ≤ A n := fun n => by positivity
  have hB0 : ∀ n, 0 ≤ B n := fun n => by positivity
  induction L using EReal.rec with
  | bot =>
    have hr : Tendsto r atTop atBot := EReal.tendsto_coe_nhds_bot_iff.1 hL
    have hA : Tendsto A atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) (tendsto_neg_atBot_atTop.comp hr)
      simp only [Function.comp, hrAB]; linarith [hB0 n]
    have := (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).2.2 hA
    exact ⟨1, by norm_num, le_rfl, by simpa using freqB_of_freqA this⟩
  | top =>
    have hr : Tendsto r atTop atTop := EReal.tendsto_coe_nhds_top_iff.1 hL
    have hB : Tendsto B atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) hr
      rw [hrAB]; linarith [hA0 n]
    exact ⟨0, le_rfl, by norm_num,
      (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).2.2 hB⟩
  | coe x =>
    have hr : Tendsto r atTop (𝓝 x) := EReal.tendsto_coe.1 hL
    -- `|A n - (2 - 2/n)| ≤ |r n|`
    have hsq : ∀ n, 1 ≤ n → |A n - (2 - 2 / n)| ≤ |r n| := by
      intro n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have h := abs_pos_sub_le hw hn
      have e1 : A n - (2 - 2 / n) = ((letterPosition w true n : ℝ) - (2 * n - 2)) / n := by
        simp only [hA_def]; field_simp
      have e2 : r n = ((letterPosition w false n : ℝ) - letterPosition w true n) / n := by
        rw [hrAB]; simp only [hA_def, hB_def]; ring
      rw [e1, e2, abs_div, abs_div, abs_of_pos hnpos]
      exact div_le_div_of_nonneg_right h hnpos.le
    have hAbdd : IsBoundedUnder (· ≤ ·) atTop A := by
      refine ⟨|x| + 3, eventually_map.2 ?_⟩
      filter_upwards [hr.eventually (Metric.ball_mem_nhds x one_pos), eventually_ge_atTop 1]
        with n hn hn1
      have h1 := hsq n hn1
      rw [Real.dist_eq] at hn
      have : |r n| ≤ |x| + 1 := by
        have := abs_sub_abs_le_abs_sub (r n) x; linarith
      have h2 := (abs_le.1 (h1.trans this)).2
      have : (0 : ℝ) ≤ 2 / n := by positivity
      linarith
    have hBbdd : IsBoundedUnder (· ≤ ·) atTop B := by
      obtain ⟨C, hC⟩ := hAbdd
      refine ⟨C + |x| + 1, eventually_map.2 ?_⟩
      filter_upwards [eventually_map.1 hC, hr.eventually (Metric.ball_mem_nhds x one_pos)]
        with n hn hn'
      rw [Real.dist_eq] at hn'
      have := (abs_lt.1 hn').2
      have := le_abs_self x
      have e := hrAB n
      linarith
    -- `A` converges
    obtain ⟨c, hc⟩ : ∃ c, Tendsto A atTop (𝓝 c) := by
      rcases eq_or_ne x 0 with rfl | hx
      · refine ⟨2, ?_⟩
        have h2 : Tendsto (fun n : ℕ => (2 : ℝ) - 2 / n) atTop (𝓝 2) := by
          simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
        have hdiff : Tendsto (fun n => A n - (2 - 2 / n)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (by simpa using hr.abs)
          filter_upwards [eventually_ge_atTop 1] with n hn
          rw [Real.norm_eq_abs]; exact hsq n hn
        simpa using hdiff.add h2
      · have hAb : IsBoundedUnder (· ≥ ·) atTop A := ⟨0, eventually_map.2 (Eventually.of_forall
          hA0)⟩
        have hBb : IsBoundedUnder (· ≥ ·) atTop B := ⟨0, eventually_map.2 (Eventually.of_forall
            hB0)⟩
        have c1 := cross_eq hw true hAbdd (by simpa using hBbdd)
        have c2 := cross_eq hw false hBbdd (by simpa using hAbdd)
        simp only [Bool.not_true, Bool.not_false] at c1 c2
        change (liminf A atTop - 1) * (limsup B atTop - 1) = 1 at c1
        change (liminf B atTop - 1) * (limsup A atTop - 1) = 1 at c2
        have hBA : B = A + r := by funext n; simp only [Pi.add_apply, hrAB]; ring
        have hrU := hr.isBoundedUnder_le
        have hrL := hr.isBoundedUnder_ge
        have hsup : limsup B atTop = limsup A atTop + x := by
          rw [hBA]
          apply le_antisymm
          · have := limsup_add_le hAb hAbdd hrL.isCoboundedUnder_le hrU
            rwa [hr.limsup_eq] at this
          · have := le_limsup_add hAbdd hAb.isCoboundedUnder_le hrU hrL
            rwa [hr.liminf_eq] at this
        have hinf : liminf B atTop = liminf A atTop + x := by
          rw [hBA]
          apply le_antisymm
          · have := liminf_add_le hrL hrU hAb hAbdd.isCoboundedUnder_ge
            rw [hr.limsup_eq] at this
            rw [add_comm A r, add_comm (liminf A atTop)]
            exact this
          · have := le_liminf_add hAb hAbdd hrL hrU.isCoboundedUnder_ge
            rwa [hr.liminf_eq] at this
        rw [hsup] at c1
        rw [hinf] at c2
        have heq : liminf A atTop = limsup A atTop := by
          have : x * (liminf A atTop - limsup A atTop) = 0 := by linear_combination c1 - c2
          rcases mul_eq_zero.1 this with h | h
          · exact absurd h hx
          · linarith
        exact ⟨limsup A atTop, tendsto_of_liminf_eq_limsup heq rfl hAbdd hAb⟩
    obtain ⟨hc1, hfa⟩ := freq_of_pos_tendsto hw true hc
    have hd : 0 < 1 / c := by positivity
    have : 1 / c ≤ 1 := by rw [div_le_one (by linarith)]; exact hc1
    exact ⟨1 - 1 / c, by linarith, by linarith, freqB_of_freqA hfa⟩

private theorem conseq0 {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (hfb : Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (((letterPosition w false n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 ⊤) ∧
      Tendsto (fun n : ℕ => (((letterPosition w true n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (((relativePosition w n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 ⊤) := by
  have hB := (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).2.1 hfb
  have hfa := freqA_of_freqB hfb
  rw [sub_zero] at hfa
  have hA := ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).1 1
    one_pos le_rfl).1 hfa
  rw [div_one] at hA
  refine ⟨EReal.tendsto_coe_nhds_top_iff.2 hB, by simpa using EReal.tendsto_coe.2 hA,
    EReal.tendsto_coe_nhds_top_iff.2 ?_⟩
  refine (hB.atTop_add hA.neg).congr fun n => ?_
  rw [rel_div_eq]; ring

private theorem conseq1 {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (hfb : Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (((letterPosition w false n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (((letterPosition w true n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 ⊤) ∧
      Tendsto (fun n : ℕ => (((relativePosition w n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 ⊥) := by
  have hfa := freqA_of_freqB hfb
  rw [sub_self] at hfa
  have hA := (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).2.1 hfa
  have hB := ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).1 1
    one_pos le_rfl).1 hfb
  rw [div_one] at hB
  refine ⟨by simpa using EReal.tendsto_coe.2 hB, EReal.tendsto_coe_nhds_top_iff.2 hA,
    EReal.tendsto_coe_nhds_bot_iff.2 ?_⟩
  refine (tendsto_neg_atTop_atBot.comp (hA.atTop_add hB.neg)).congr fun n => ?_
  simp only [Function.comp, rel_div_eq]; ring

private theorem conseqMid {w : ℕ → Bool} (hw : BothLettersInfinite w) {d : ℝ} (hd0 : 0 < d) (hd1
    : d < 1)
    (hfb : Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (((letterPosition w false n : ℝ) / n : ℝ) : EReal)) atTop
        (𝓝 ((1 / d : ℝ) : EReal)) ∧
      Tendsto (fun n : ℕ => (((letterPosition w true n : ℝ) / n : ℝ) : EReal)) atTop
        (𝓝 ((1 / (1 - d) : ℝ) : EReal)) ∧
      Tendsto (fun n : ℕ => (((relativePosition w n : ℝ) / n : ℝ) : EReal)) atTop
        (𝓝 ((1 / d - 1 / (1 - d) : ℝ) : EReal)) := by
  have hB := ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).1 d hd0
    hd1.le).1 hfb
  have hA := ((tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).1 (1 - d)
    (by linarith) (by linarith)).1 (freqA_of_freqB hfb)
  exact ⟨EReal.tendsto_coe.2 hB, EReal.tendsto_coe.2 hA,
    EReal.tendsto_coe.2 (tendsto_relativePosition_div_of_frequency hd0 hd1 hfb)⟩

private theorem freq_of_P {w : ℕ → Bool} (hw : BothLettersInfinite w) {y : EReal}
    (h : Tendsto (fun n : ℕ => (((letterPosition w false n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 y)) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
      Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d) := by
  induction y using EReal.rec with
  | bot =>
    obtain ⟨n, hn⟩ := ((EReal.tendsto_coe_nhds_bot_iff.1 h).eventually
      (eventually_lt_atBot (-1))).exists
    have : (0 : ℝ) ≤ (letterPosition w false n : ℝ) / n := by positivity
    linarith
  | top => exact ⟨0, le_rfl, zero_le_one,
      (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).2.2
        (EReal.tendsto_coe_nhds_top_iff.1 h)⟩
  | coe c =>
    obtain ⟨hc, hf⟩ := freq_of_pos_tendsto hw false (EReal.tendsto_coe.1 h)
    refine ⟨1 / c, by positivity, ?_, hf⟩
    rw [div_le_one (by linarith)]; exact hc

private theorem freq_of_Q {w : ℕ → Bool} (hw : BothLettersInfinite w) {z : EReal}
    (h : Tendsto (fun n : ℕ => (((letterPosition w true n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 z)) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
      Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d) := by
  induction z using EReal.rec with
  | bot =>
    obtain ⟨n, hn⟩ := ((EReal.tendsto_coe_nhds_bot_iff.1 h).eventually
      (eventually_lt_atBot (-1))).exists
    have : (0 : ℝ) ≤ (letterPosition w true n : ℝ) / n := by positivity
    linarith
  | top =>
    have := (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).2.2
        (EReal.tendsto_coe_nhds_top_iff.1 h)
    exact ⟨1, zero_le_one, le_rfl, by simpa using freqB_of_freqA this⟩
  | coe c =>
    obtain ⟨hc, hf⟩ := freq_of_pos_tendsto hw true (EReal.tendsto_coe.1 h)
    have : 1 / c ≤ 1 := by rw [div_le_one (by linarith)]; exact hc
    have : 0 < 1 / c := by positivity
    exact ⟨1 - 1 / c, by linarith, by linarith, freqB_of_freqA hf⟩

/-- The three cases of a frequency `d ∈ [0, 1]`. -/
private theorem freq_cases {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : d = 0 ∨ d = 1 ∨ (0 < d ∧ d < 1)
    := by
  rcases hd0.eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases hd1.eq_or_lt with h' | h'
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr ⟨h, h'⟩)

private theorem all_of_freq {w : ℕ → Bool} (hw : BothLettersInfinite w) {d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1)
    (hfb : Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d)) :
    (∃ x, Tendsto (fun n : ℕ => (((relativePosition w n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 x)) ∧
      (∃ y, Tendsto (fun n : ℕ => (((letterPosition w false n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 y)) ∧
      (∃ z, Tendsto (fun n : ℕ => (((letterPosition w true n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 z))
          := by
  rcases freq_cases hd0 hd1 with rfl | rfl | ⟨h0, h1⟩
  · obtain ⟨a, b, c⟩ := conseq0 hw hfb; exact ⟨⟨_, c⟩, ⟨_, a⟩, ⟨_, b⟩⟩
  · obtain ⟨a, b, c⟩ := conseq1 hw hfb; exact ⟨⟨_, c⟩, ⟨_, a⟩, ⟨_, b⟩⟩
  · obtain ⟨a, b, c⟩ := conseqMid hw h0 h1 hfb; exact ⟨⟨_, c⟩, ⟨_, a⟩, ⟨_, b⟩⟩

/-- `√(4 + x²) = 1/d + 1/(1-d) - 2` for `x = 1/d - 1/(1-d)`. -/
private theorem sqrt_eq {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    Real.sqrt (4 + (1 / d - 1 / (1 - d)) ^ 2) = 1 / d + 1 / (1 - d) - 2 := by
  have h1d : 0 < 1 - d := by linarith
  have hp : 1 ≤ 1 / d := by rw [le_div_iff₀ hd0]; linarith
  have hq : 1 ≤ 1 / (1 - d) := by rw [le_div_iff₀ h1d]; linarith
  have hpq : 1 / d * (1 / (1 - d)) = 1 / d + 1 / (1 - d) := by
    field_simp; ring
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by linarith)]
  nlinarith [hpq]

private theorem ereal_inv_add (d : ℝ) :
    ((1 / d : ℝ) : EReal)⁻¹ + ((1 / (1 - d) : ℝ) : EReal)⁻¹ = 1 := by
  rw [← EReal.coe_inv, ← EReal.coe_inv, ← EReal.coe_add, one_div, one_div, inv_inv, inv_inv,
    add_sub_cancel, EReal.coe_one]

end meanValues

end relativePositionBinaryWordsClosed

open relativePositionBinaryWordsClosed

@[expose] public section

/-- **Reflection of binary words and relative position.** Let $\mathcal{W}$ be the set of
infinite words over $\{a, b\}$ in which both letters occur infinitely often, and let
$a\mathcal{W}$ and $b\mathcal{W}$ be its words that begin with $a$ and with $b$. For a word $w$
let $\bar w$ be its reflection, obtained by exchanging $a$ and $b$ at every position, and let
$r_w(n) = p_b(n) - p_a(n)$ be its relative position function, where $p_a(n)$ and $p_b(n)$ are
the positions of the $n$-th $a$ and the $n$-th $b$ in $w$. Then (a) the map $w \mapsto \bar w$
sends $a\mathcal{W}$ onto $b\mathcal{W}$ and $b\mathcal{W}$ onto $a\mathcal{W}$; and (b) for all
$w, w' \in \mathcal{W}$, $\bar w = w'$ if and only if $r_w(n) = -r_{w'}(n)$ for every $n \ge 1$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 11
(`jis-2025-25.1.5-prop-11`). -/
public theorem reflection_image_and_relativePosition :
    ((fun w : ℕ → Bool => fun i => !w i) '' {w | BothLettersInfinite w ∧ w 0 = true} =
        {w | BothLettersInfinite w ∧ w 0 = false}) ∧
      ((fun w : ℕ → Bool => fun i => !w i) '' {w | BothLettersInfinite w ∧ w 0 = false} =
        {w | BothLettersInfinite w ∧ w 0 = true}) ∧
      ∀ w w' : ℕ → Bool, BothLettersInfinite w → BothLettersInfinite w' →
        ((fun i => !w i) = w' ↔ ∀ n, 1 ≤ n → relativePosition w n = -relativePosition w' n) := by
  refine ⟨?_, ?_, fun w w' hw hw' => ?_⟩
  · ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨hw, h0⟩, rfl⟩
      exact ⟨bothLettersInfinite_not.2 hw, by simp [h0]⟩
    · rintro ⟨hv, h0⟩
      exact ⟨fun i => !v i, ⟨bothLettersInfinite_not.2 hv, by simp [h0]⟩, by simp⟩
  · ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨hw, h0⟩, rfl⟩
      exact ⟨bothLettersInfinite_not.2 hw, by simp [h0]⟩
    · rintro ⟨hv, h0⟩
      exact ⟨fun i => !v i, ⟨bothLettersInfinite_not.2 hv, by simp [h0]⟩, by simp⟩
  · rw [eq_iff_relativePosition_eq (bothLettersInfinite_not.2 hw) hw']
    refine forall₂_congr fun n _ => ?_
    rw [relativePosition_not]
    constructor <;> intro h <;> linarith

open Filter Topology in
/-- **Letter frequencies and the growth of the position functions.** Let $w$ be an infinite
binary word over the letters $a$ and $b$ in which both letters occur infinitely often, and let
$0 < d < 1$. For a letter $\alpha$, let $\#_\alpha(m)$ be the number of letters $\alpha$ among the
first $m$ letters of $w$, and let $p_\alpha(n)$ be the position (counting from $0$) of the $n$-th
occurrence of $\alpha$ in $w$. Then the following are equivalent: $\#_b(m)/m \to d$ as
$m \to \infty$; $\#_a(m)/m \to 1 - d$; $p_b(n)/n \to 1/d$ as $n \to \infty$;
$p_a(n)/n \to 1/(1 - d)$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 30
(`jis-2025-25.1.5-thm-30`). -/
public theorem letter_frequency_tfae {w : ℕ → Bool} (hw : BothLettersInfinite w) {d : ℝ}
    (hd₀ : 0 < d) (hd₁ : d < 1) :
    [Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d),
      Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 (1 - d)),
      Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (1 / d)),
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 / (1 - d)))].TFAE := by
  have h13 := (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw false).1 d hd₀ hd₁.le
  have h24 := (tendsto_letterCount_div_iff_tendsto_letterPosition_div hw true).1 (1 - d)
    (by linarith) (by linarith)
  have hsum (m : ℕ) (hm : 1 ≤ m) :
      (letterCount w true m : ℝ) / m = 1 - (letterCount w false m : ℝ) / m := by
    have h := letterCount_true_add_false w m
    have hm' : (m : ℝ) ≠ 0 := by positivity
    field_simp
    have h' : (letterCount w true m : ℝ) + letterCount w false m = m := by exact_mod_cast h
    linarith
  have h12 : Tendsto (fun m : ℕ => (letterCount w false m : ℝ) / m) atTop (𝓝 d) ↔
      Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 (1 - d)) := by
    constructor
    · intro h
      refine (tendsto_const_nhds.sub h).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [hsum m hm]
    · intro h
      have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
      rw [sub_sub_cancel] at h'
      refine h'.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [hsum m hm]
      ring
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 4 := by simpa using h24
  tfae_have 1 ↔ 2 := h12
  tfae_finish

/-- **Characterization of the Thue–Morse word by its relative positions.** Let
$w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite word over $\{a, b\}$ that starts with $a$ and in
which both letters occur infinitely often, and let $r$ be its relative position function. Then
$r(n) = 1$ when $\ell_{n-1} = a$ and $r(n) = -1$ when $\ell_{n-1} = b$, for all $n \ge 1$, if and
only if $w$ is the Thue–Morse word $t = abbabaab\cdots$ (the Thue–Morse sequence with $0$ read as
$a$ and $1$ as $b$).

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 70
(`jis-2025-25.1.5-thm-70`). -/
public theorem relativePosition_self_coding_iff_thueMorse {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (h₀ : w 0 = true) :
    (∀ n, 1 ≤ n → relativePosition w n = if w (n - 1) then 1 else -1) ↔
      w = (fun i => !thueMorse i) := by
  have h := self_coding_iff_clone_thueMorse (k := 1) le_rfl hw h₀
  simpa using h

/-- **Characterization of the Thue–Morse word among words starting with $abba$.** Let
$w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite word over $\{a, b\}$ that begins with $abba$ and in
which both letters occur infinitely often, and let $r$ be its relative position function. Then
there is an injective map $\sigma \colon \{a, b\} \to \mathbb{Z}$ with $r(n) = \sigma(\ell_{n-1})$
for all $n \ge 1$ if and only if $w$ is the Thue–Morse word $t = abbabaab\cdots$ (the Thue–Morse
sequence with $0$ read as $a$ and $1$ as $b$).

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 71
(`jis-2025-25.1.5-cor-71`). -/
public theorem relativePosition_isomorphic_iff_thueMorse {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (h₀ : w 0 = true) (h₁ : w 1 = false) (h₂ : w 2 = false)
    (h₃ : w 3 = true) :
    (∃ σ : Bool → ℤ, Function.Injective σ ∧ ∀ n, 1 ≤ n → relativePosition w n = σ (w (n - 1))) ↔
      w = (fun i => !thueMorse i) := by
  have hb1 : letterPosition w false 1 = 1 :=
    (letterPosition_eq_iff hw.2 le_rfl 1).2 ⟨h₁, by simp [letterCount_succ, letterCount_zero, h₀]⟩
  have hb2 : letterPosition w false 2 = 2 :=
    (letterPosition_eq_iff hw.2 (by norm_num) 2).2
      ⟨h₂, by simp [letterCount_succ, letterCount_zero, h₀, h₁]⟩
  have ha2 : letterPosition w true 2 = 3 :=
    (letterPosition_eq_iff hw.1 (by norm_num) 3).2
      ⟨h₃, by simp [letterCount_succ, letterCount_zero, h₀, h₁, h₂]⟩
  have hr2 : relativePosition w 2 = -1 := by
    simp [relativePosition, hb2, ha2]
  have hr1 : relativePosition w 1 = 1 := relativePosition_one_of_head_ab h₀ h₁
  rw [← relativePosition_self_coding_iff_thueMorse hw h₀]
  constructor
  · rintro ⟨σ, -, hσ⟩ n hn
    have hσt : σ true = 1 := by rw [← h₀, ← hσ 1 le_rfl, hr1]
    have hσf : σ false = -1 := by
      have := hσ 2 (by norm_num)
      rw [show 2 - 1 = 1 by rfl, h₁, hr2] at this
      exact this.symm
    rw [hσ n hn]
    cases w (n - 1) <;> simp [hσt, hσf]
  · intro h
    refine ⟨fun b => if b then 1 else -1, fun a b hab => ?_, h⟩
    cases a <;> cases b <;> simp_all

/-- **Characterization of the cloned Thue–Morse words by their relative positions.** Let $k > 1$
be an integer, let $w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite word over $\{a, b\}$ that starts
with $a$ and in which both letters occur infinitely often, and let $r$ be its relative position
function. Then $r(n) = k$ when $\ell_{n-1} = a$ and $r(n) = -k$ when $\ell_{n-1} = b$, for all
$n \ge 1$, if and only if $w = \varphi_k(t)$, the word whose letter at position $i$ is
$t_{\lfloor i/k \rfloor}$, where $t = abbabaab\cdots$ is the Thue–Morse word (the Thue–Morse
sequence with $0$ read as $a$ and $1$ as $b$).

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 72
(`jis-2025-25.1.5-thm-72`). -/
public theorem relativePosition_self_coding_iff_clone_thueMorse (k : ℕ) (hk : 1 < k)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (h₀ : w 0 = true) :
    (∀ n, 1 ≤ n → relativePosition w n = if w (n - 1) then (k : ℤ) else -k) ↔
      w = fun i => !thueMorse (i / k) := by
  exact self_coding_iff_clone_thueMorse hk.le hw h₀

/-- **Position differences in the Fibonacci word.** Let $f = \ell_0 \ell_1 \ell_2 \cdots =
abaab\cdots$ be the Fibonacci word, the infinite Fibonacci word with each $0$ written as $a$
and each $1$ as $b$. Let $p_a(n)$ and $p_b(n)$ be the positions (counted from $0$) of the
$n$-th $a$ and the $n$-th $b$ in $f$, and let $r(n) = p_b(n) - p_a(n)$. Then for every $n \ge 1$:
$p_a(n+1) - p_a(n)$ is $2$ if $\ell_{n-1} = a$ and $1$ if $\ell_{n-1} = b$;
$p_b(n+1) - p_b(n)$ is $3$ if $\ell_{n-1} = a$ and $2$ if $\ell_{n-1} = b$; and $r(n) = n$.

The printed statement gives the codings $(1, 2)$ and $(2, 3)$ instead, which are false:
$p_a$ takes the values $0, 2, 3, 5, \ldots$, so $p_a(2) - p_a(1) = 2$ while $f$ starts with
$a$. The codings above are the ones derived in the paper's proof.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 38
(`jis-2025-25.1.5-thm-38`). -/
public theorem fibonacciWord_letterPosition_diff :
    let f := (fun i => !fibInf i)
    (∀ n, 1 ≤ n → letterPosition f true (n + 1) - letterPosition f true n =
        if f (n - 1) then 2 else 1) ∧
      (∀ n, 1 ≤ n → letterPosition f false (n + 1) - letterPosition f false n =
        if f (n - 1) then 3 else 2) ∧
      ∀ n, 1 ≤ n → relativePosition f n = n := by
  dsimp only
  have hb := fibBlocks_fibonacci
  have hstep (n : ℕ) (hn : 1 ≤ n) :
      letterPosition (fun i => !fibInf i) true (n + 1) =
        letterPosition (fun i => !fibInf i) true n + if !fibInf (n - 1) then 2 else 1 := by
    rw [(hb.positions (n + 1) (by omega)).1, (hb.positions n hn).1]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, letterCount_succ]
    rcases Bool.eq_false_or_eq_true (fibInf m) with h | h <;> simp [h] <;> omega
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => relativePosition_fibonacci n hn⟩
  · rw [hstep n hn]
    omega
  · rw [(hb.positions (n + 1) (by omega)).2, (hb.positions n hn).2, hstep n hn]
    rcases Bool.eq_false_or_eq_true (fibInf (n - 1)) with h | h <;> simp [h] <;> omega

/-- **Relative positions of the Fibonacci word with an equilibrious word prepended.** Let
$f = abaab\cdots$ be the infinite Fibonacci word with $0$ read as $a$ and $1$ as $b$, let $j \ge 0$,
let $u$ be a finite word over $\{a, b\}$ of length $2j$ in which $a$ and $b$ occur equally often
(an equilibrious word), and let $r$ be the relative position function of the concatenation $uf$.
Then $r(n) = n - j$ for all $n > j$. If moreover $u = (ab)^j$, then $r(n) = 1$ for all
$1 \le n \le j$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 55
(`jis-2025-25.1.5-thm-55`). -/
public theorem relativePosition_prepend_equilibrious_fibonacci (u : List Bool) {j : ℕ}
    (hu : u.length = 2 * j) (hequi : IsEquilibriousWord (u.map fun x => if x then 0 else 1)) :
    (∀ n, j < n → relativePosition (u ++ₛ (fun i => !fibInf i)) n = n - j) ∧
      (u = (List.replicate j [true, false]).flatten →
        ∀ n, 1 ≤ n → n ≤ j → relativePosition (u ++ₛ (fun i => !fibInf i)) n = 1) := by
  have hf := fibBlocks_fibonacci.bothLettersInfinite
  refine ⟨fun n hn => ?_, fun hu' n hn hnj => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + j := ⟨n - j, by omega⟩
    rw [(letterPosition_prepend_equilibrious u hu hequi hf m (by omega)).2.2,
      relativePosition_fibonacci m (by omega)]
    push_cast
    ring
  · subst hu'
    exact relativePosition_alternating_prefix
      (bothLettersInfinite_prepend (List.replicate j [true, false]).flatten hf)
      (alternating_prepend j (fun i => !fibInf i)) n hn hnj

/-- **Relative position of the deleted Fibonacci word.** Let $f = abaababaabaab\cdots$ be the
Fibonacci word, the fixed point of $a \mapsto ab$, $b \mapsto a$. Let $D(f)$ be the word obtained
from $f$ by deleting its first $b$ and then the first $a$ of the result, and for an infinite
word $v$ over $\{a, b\}$ let $r_v(n) = p_b(n) - p_a(n)$, where $p_a(n)$ and $p_b(n)$ are the
positions of the $n$-th $a$ and the $n$-th $b$ in $v$. Then $r_{D(f)}(n) = n + 1$ for every
$n \ge 1$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 43
(`jis-2025-25.1.5-thm-43`). -/
public theorem relativePosition_deletion_fibonacciWord (n : ℕ) (hn : 1 ≤ n) :
    relativePosition (deletion (fun i => !fibInf i)) n = n + 1 := by
  have hb := fibBlocks_fibonacci
  have hw := hb.bothLettersInfinite
  have h0 : (fun i => !fibInf i) 0 = true := by decide
  have h1 : (fun i => !fibInf i) 1 = false := by decide
  have hq : letterPosition (fun i => !fibInf i) false 1 = 1 :=
    (letterPosition_eq_iff hw.2 le_rfl 1).2 ⟨h1, by simp [letterCount_succ, letterCount_zero, h0]⟩
  have hv0 : deleteFirst (fun i => !fibInf i) false 0 = true := by
    simp [deleteFirst, hq, h0]
  have hv := bothLettersInfinite_deleteFirst hw false
  rw [relativePosition_deletion_of hw hn ?_ ?_, relativePosition_fibonacci (n + 1) (by omega)]
  · push_cast
    ring
  · rw [hq]
    have h2 : letterPosition (fun i => !fibInf i) true 2 = 2 :=
      (letterPosition_eq_iff hw.1 (by norm_num) 2).2
        ⟨by decide, by simp [letterCount_succ, letterCount_zero, h0, h1]⟩
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      rw [show (1 : ℕ) + 1 = 2 from rfl, h2]
      norm_num
    · have := letterPosition_lt_letterPosition hw.1 (m := 2) (n := n + 1) (by norm_num) (by omega)
      omega
  · rw [letterPosition_one_of_head hv0]
    by_contra! hle
    have hzero : letterPosition (deleteFirst (fun i => !fibInf i) false) false n = 0 := by omega
    have := ((letterPosition_eq_iff hv.2 hn _).1 hzero).1
    rw [hv0] at this
    exact Bool.noConfusion this

/-- **Relative position of iterated deletions of the Fibonacci word.** Let
$f = abaababaabaab\cdots$ be the Fibonacci word, the fixed point of $a \mapsto ab$,
$b \mapsto a$. Let $D$ be the operator on infinite words over $\{a, b\}$ that deletes the first
$b$ and then the first $a$ of the result, and for such a word $v$ let
$r_v(n) = p_b(n) - p_a(n)$, where $p_a(n)$ and $p_b(n)$ are the positions of the $n$-th $a$ and
the $n$-th $b$ in $v$. Then for every natural number $k$ there is an $N$ such that
$r_{D^k(f)}(n) = n + k$ for all $n > N$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 44
(`jis-2025-25.1.5-thm-44`). -/
public theorem relativePosition_deletion_iterate_fibonacciWord (k : ℕ) :
    ∃ N, ∀ n, N < n → relativePosition (deletion^[k] (fun i => !fibInf i)) n = n + k := by
  have hf := fibBlocks_fibonacci.bothLettersInfinite
  have hinf : ∀ k, BothLettersInfinite (deletion^[k] (fun i => !fibInf i)) := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact bothLettersInfinite_deletion ih
  induction k with
  | zero =>
    refine ⟨0, fun n hn => ?_⟩
    simpa using relativePosition_fibonacci n (by omega)
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := relativePosition_deletion_eventually (hinf k)
    refine ⟨max N M, fun n hn => ?_⟩
    rw [Function.iterate_succ_apply', hM n (by omega), hN (n + 1) (by omega)]
    push_cast
    ring

/-- **The iccanobiF iterates approximate $abf$ and $baf$.** Let $f = abaab\cdots$ be the
Fibonacci word, the infinite Fibonacci word with each $0$ written as $a$ and each $1$ as $b$,
and let $\varrho_F'$ be the iccanobiF substitution $a \mapsto ba$, $b \mapsto a$, extended to
finite words by concatenation. For every $n \ge 0$, the word $(\varrho_F')^{2n}(a)$ is a prefix
of the infinite word $abf$ and $(\varrho_F')^{2n}(b)$ is a prefix of $baf$, and for every $N$
there is an $n$ such that $(\varrho_F')^{2n}(a)$ and $(\varrho_F')^{2n}(b)$ both have length at
least $N$. Moreover, the relative position functions of $abf$ and $baf$ satisfy
$r_{abf}(1) = 1$, $r_{baf}(1) = -1$ and $r_{abf}(n) = r_{baf}(n) = n - 1$ for every $n \ge 2$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 53
(`jis-2025-25.1.5-thm-53`). -/
public theorem iccanobiF_fixed_points :
    let f := (fun i => !fibInf i)
    let it := fun (n : ℕ) (x : Bool) => (fun u : List Bool => u.flatMap fun x => if x then [false,
        true] else [true])^[2 * n] [x]
    (∀ n i, i < (it n true).length → (it n true).getD i false = ([true, false] ++ₛ f) i) ∧
      (∀ n i, i < (it n false).length → (it n false).getD i false = ([false, true] ++ₛ f) i) ∧
      (∀ N, ∃ n, N ≤ (it n true).length ∧ N ≤ (it n false).length) ∧
      relativePosition ([true, false] ++ₛ f) 1 = 1 ∧
      relativePosition ([false, true] ++ₛ f) 1 = -1 ∧
      ∀ n, 2 ≤ n → relativePosition ([true, false] ++ₛ f) n = n - 1 ∧
        relativePosition ([false, true] ++ₛ f) n = n - 1 := by
  intro f it
  have hf := fibBlocks_fibonacci.bothLettersInfinite
  have hit (n : ℕ) (x : Bool) : it n x = (fun u : List Bool => u.flatMap fun x =>
      if x then [false, true] else [true])^[2 * n] [x] := rfl
  have ha (n : ℕ) (hn : 1 ≤ n) := (fibonacci_iccanobiF_conjugate_a n hn).1
  have hb (n : ℕ) (hn : 1 ≤ n) := (fibonacci_iccanobiF_conjugate_b n hn).2
  have hequi (u : List Bool) (hu : u = [true, false] ∨ u = [false, true]) (n : ℕ) (hn : 2 ≤ n) :
      relativePosition (u ++ₛ f) n = n - 1 := by
    have h := (relativePosition_prepend_equilibrious_fibonacci u (j := 1)
      (by rcases hu with rfl | rfl <;> rfl) (by rcases hu with rfl | rfl <;> decide)).1 n
      (by omega)
    simpa using h
  refine ⟨fun n i hi => ?_, fun n i hi => ?_, fun N => ⟨N + 1, ?_, ?_⟩, ?_, ?_,
    fun n hn => ⟨hequi _ (Or.inl rfl) n hn, hequi _ (Or.inr rfl) n hn⟩⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : i = 0 := by simpa [hit] using hi
      rfl
    · exact getD_of_append_eq (ha n hn).symm (fib_prefix_agrees true false (2 * n)) i hi
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : i = 0 := by simpa [hit] using hi
      rfl
    · exact getD_of_append_eq (hb n hn).symm (fib_prefix_agrees false true (2 * n - 1)) i hi
  · have h := congrArg List.length (ha (N + 1) (by omega))
    have hl := fibWord_length (2 * (N + 1))
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at h
    rw [hit]
    omega
  · have h := congrArg List.length (hb (N + 1) (by omega))
    have hl := fibWord_length (2 * (N + 1) - 1)
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at h
    rw [hit]
    omega
  · exact relativePosition_one_of_head_ab rfl rfl
  · have hw := bothLettersInfinite_prepend [false, true] hf
    have hb1 : letterPosition ([false, true] ++ₛ f) false 1 = 0 := letterPosition_one_of_head rfl
    have ha1 : letterPosition ([false, true] ++ₛ f) true 1 = 1 :=
      (letterPosition_eq_iff hw.1 le_rfl 1).2 ⟨rfl, rfl⟩
    simp [relativePosition, hb1, ha1]


/-- **Prepending an equilibrious word is undone by deletion.** Let $u$ be a finite word in the
letters $a$ and $b$ of length $2k$. Then $u$ is equilibrious, that is, $a$ and $b$ occur equally
often in $u$, if and only if $D^k(uw) = w$ for every infinite binary word $w$ in which both
letters occur infinitely often, where $D$ deletes the first $b$ and the first $a$ of a word.

Here $a$ and $b$ play the roles of the letters $0$ and $1$ in the definition of equilibrious
words.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 21
(`jis-2025-25.1.5-lem-21`). -/
public theorem isEquilibriousWord_iff_deletion_iterate_prepend (u : List Bool) {k : ℕ}
    (hu : u.length = 2 * k) :
    IsEquilibriousWord (u.map fun x => if x then 0 else 1) ↔
      ∀ w, BothLettersInfinite w → deletion^[k] (u ++ₛ w) = w := by
  have hc := count_true_add_count_false u
  unfold IsEquilibriousWord
  rw [(count_map_fin u).1, (count_map_fin u).2]
  constructor
  · intro heq w hw
    obtain ⟨u', h1, h2, h3⟩ := deletion_iterate_append hw k u (by omega) (by omega)
    have hnil : u' = [] := by
      have := count_true_add_count_false u'
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [h1, hnil]
    rfl
  · intro H
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hw : BothLettersInfinite fun i => decide (i % 2 = 0) :=
        bothLettersInfinite_of_dimers fun m => by
          have h1 : (2 * m + 1) % 2 = 1 := by omega
          have h2 : (2 * m) % 2 = 0 := by omega
          simp [h1, h2]
      have h := deletion_iterate_head_of_lt (β := false) (u := u) (k := k)
        (by simp only [Bool.not_false]; omega) (by omega) hw
      rw [H _ hw] at h
      simp at h
    · have hw : BothLettersInfinite fun i => decide (i % 2 = 1) :=
        bothLettersInfinite_of_dimers fun m => by
          have h1 : (2 * m + 1) % 2 = 1 := by omega
          have h2 : (2 * m) % 2 = 0 := by omega
          simp [h1, h2]
      have h := deletion_iterate_head_of_lt (β := true) (u := u) (k := k)
        (by simp only [Bool.not_true]; omega) (by omega) hw
      rw [H _ hw] at h
      simp at h


/-- **The Fibonacci switch.** Let $f = abaab\cdots$ be the Fibonacci word, the infinite
Fibonacci word with each $0$ written as $a$ and each $1$ as $b$, and let $\mu$ be the
substitution $a \mapsto aab$, $b \mapsto ab$. Then $D(f)$ is the image $\mu(f)$ of $f$ under
$\mu$, where $D$ deletes the first $b$ and the first $a$ of a word.

In the paper's description, $\mu(f)$ is the word obtained from $f$ by replacing each level-2
supertile $aba$ by $aab$ and keeping each $ab$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 45
(`jis-2025-25.1.5-thm-45`). -/
public theorem fibonacci_switch :
    IsSubstitutionImage (fun x => if x then [true, true, false] else [true,
        false]) (fun i => !fibInf i)
      (deletion (fun i => !fibInf i)) := by
  refine ⟨fun N => ⟨N, ?_⟩, fun m i hi => ?_⟩
  · simpa using length_le_flatMap_switch (List.ofFn fun j : Fin N => !fibInf j)
  · rw [deletion_fibonacci]
    have hof : (List.ofFn fun j : Fin m => !fibInf j) =
        (List.ofFn fun j : Fin m => fibInf j).map (!·) := by
      rw [List.map_ofFn]
      rfl
    rw [hof, flatMap_switch_map_not] at hi ⊢
    rw [getD_map_not (by simpa using hi)]
    simp only [List.length_map] at hi
    have hP : ∀ i < ((List.ofFn fun j : Fin m => fibInf j) ++ [fibInf m]).length,
        ((List.ofFn fun j : Fin m => fibInf j) ++ [fibInf m]).getD i false = fibInf i := by
      have he : (List.ofFn fun j : Fin m => fibInf j) ++ [fibInf m] =
          List.ofFn fun j : Fin (m + 1) => fibInf j := by
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [he]
      intro i hi
      rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
    rw [switch_prefix hP i hi]

open Filter in
/-- **Upper and lower densities of a letter from its position function.** Let $w$ be an infinite
binary word in which both letters occur infinitely often and let $\alpha$ be a letter. Write
$\#_\alpha(m)$ for the number of occurrences of $\alpha$ among the first $m$ letters of $w$, and
$p_\alpha(n)$ for the position (counted from $0$) of the $n$-th occurrence of $\alpha$. Then
$\limsup_{m \to \infty} \#_\alpha(m)/m = \limsup_{n \to \infty} n/p_\alpha(n)$ and
$\liminf_{m \to \infty} \#_\alpha(m)/m = \liminf_{n \to \infty} n/p_\alpha(n)$.

Both sequences are bounded, so these are the classical upper and lower limits in $\mathbb{R}$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 29
(`jis-2025-25.1.5-cor-29`). -/
public theorem limsup_liminf_letterCount_div {w : ℕ → Bool} (hw : BothLettersInfinite w)
    (α : Bool) :
    limsup (fun m : ℕ => (letterCount w α m : ℝ) / m) atTop =
        limsup (fun n : ℕ => (n : ℝ) / letterPosition w α n) atTop ∧
      liminf (fun m : ℕ => (letterCount w α m : ℝ) / m) atTop =
        liminf (fun n : ℕ => (n : ℝ) / letterPosition w α n) atTop := by
  let p : ℕ → Prop := fun i => w i = α
  have hp : (Set.ofPred p).Infinite := by
    cases α with
    | false => exact hw.2
    | true => exact hw.1
  set t := letterCount w α with ht_def
  set P := letterPosition w α with hP_def
  have ht_eq (m : ℕ) : t m = Nat.count p m := (Nat.count_eq_card_filter_range p m).symm
  have ht : Tendsto t atTop atTop := by
    rw [show t = Nat.count p from funext ht_eq]
    exact (Nat.count_monotone p).tendsto_atTop_atTop fun k =>
      ⟨Nat.nth p k, (Nat.count_nth_of_infinite hp k).ge⟩
  have hP_ge (n : ℕ) : n - 1 ≤ P n := (Nat.nth_strictMono hp).id_le (n - 1)
  have hP : Tendsto P atTop atTop :=
    tendsto_atTop_mono hP_ge (tendsto_sub_atTop_nat 1)
  have hcountP (n : ℕ) (hn : 1 ≤ n) : t (P n + 1) = n := by
    rw [ht_eq]
    have := Nat.count_nth_succ_of_infinite hp (n - 1)
    simp only [hP_def, letterPosition]
    rw [this]; omega
  have hlt (m : ℕ) (hm : 1 ≤ t m) : P (t m) < m := by
    change Nat.nth p (t m - 1) < m
    apply Nat.nth_lt_of_lt_count
    rw [← ht_eq]
    omega
  have hle (m : ℕ) : m ≤ P (t m + 1) := by
    simpa only [hP_def, letterPosition, Nat.add_sub_cancel, ht_eq] using Nat.le_nth_count hp m
  set a : ℕ → ℝ := fun m => (t m : ℝ) / m with ha_def
  set b : ℕ → ℝ := fun n => (n : ℝ) / P n with hb_def
  set e : ℕ → ℝ := fun n => 1 / (P n : ℝ) with he_def
  have he : Tendsto e atTop (nhds 0) := by
    have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hP).inv_tendsto_atTop
    refine h.congr fun n => ?_
    simp [he_def]
  have ht_le (m : ℕ) : t m ≤ m := by
    rw [ht_eq]; exact Nat.count_le _
  have ha0 (m : ℕ) : 0 ≤ a m := by positivity
  have ha1 (m : ℕ) : a m ≤ 1 := by
    simp only [ha_def]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [div_le_one (by exact_mod_cast hm)]; exact_mod_cast ht_le m
  have hb0 (n : ℕ) : 0 ≤ b n := by positivity
  have hb2 (n : ℕ) : b n ≤ 2 := by
    simp only [hb_def]
    rcases Nat.eq_zero_or_pos (P n) with h0 | hpos
    · simp [h0]
    · rw [div_le_iff₀ (by exact_mod_cast hpos)]
      have := hP_ge n
      have : (n : ℝ) ≤ P n + 1 := by exact_mod_cast (by omega : n ≤ P n + 1)
      have : (1 : ℝ) ≤ P n := by exact_mod_cast hpos
      linarith
  have haU : IsBoundedUnder (· ≤ ·) atTop a := ⟨1, eventually_map.2 (Eventually.of_forall ha1)⟩
  have haL : IsBoundedUnder (· ≥ ·) atTop a := ⟨0, eventually_map.2 (Eventually.of_forall ha0)⟩
  have hbU : IsBoundedUnder (· ≤ ·) atTop b := ⟨2, eventually_map.2 (Eventually.of_forall hb2)⟩
  have hbL : IsBoundedUnder (· ≥ ·) atTop b := ⟨0, eventually_map.2 (Eventually.of_forall hb0)⟩
  have hs : Tendsto (fun n => P n + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hP
  -- eventually the positions are at least 1
  have hPpos : ∀ᶠ n in atTop, 1 ≤ P n := hP.eventually_ge_atTop 1
  have htpos : ∀ᶠ m in atTop, 2 ≤ t m := ht.eventually_ge_atTop 2
  -- (U1) a m ≤ b (t m)
  have hU1 : ∀ᶠ m in atTop, a m ≤ b (t m) + 0 := by
    filter_upwards [htpos, ht.eventually hPpos] with m htm hPm
    have h1 := hlt m (by omega)
    simp only [ha_def, hb_def, add_zero]
    apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hPm)
    exact_mod_cast h1.le
  -- (U2) b n ≤ a (P n + 1) + e n
  have hU2 : ∀ᶠ n in atTop, b n ≤ a (P n + 1) + e n := by
    filter_upwards [hPpos, eventually_ge_atTop 1] with n hPn hn
    simp only [ha_def, hb_def, he_def, hcountP n hn]
    have hPr : (1 : ℝ) ≤ P n := by exact_mod_cast hPn
    have hnP : (n : ℝ) ≤ P n + 1 := by exact_mod_cast (by have := hP_ge n; omega : n ≤ P n + 1)
    rw [Nat.cast_add, Nat.cast_one, div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- (L1) b (t m + 1) - e (t m + 1) ≤ a m
  have hL1 : ∀ᶠ m in atTop, b (t m + 1) - e (t m + 1) ≤ a m := by
    filter_upwards [eventually_ge_atTop 1, (ht.eventually (eventually_ge_atTop 0)) ] with m hm _
    have hPm := hle m
    have hPpos' : (1 : ℝ) ≤ P (t m + 1) := by exact_mod_cast (le_trans hm hPm)
    simp only [ha_def, hb_def, he_def]
    rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hm)
    exact_mod_cast hPm
  -- (L2) a (P n + 1) - 0 ≤ b n
  have hL2 : ∀ᶠ n in atTop, a (P n + 1) - 0 ≤ b n := by
    filter_upwards [hPpos, eventually_ge_atTop 1] with n hPn hn
    simp only [ha_def, hb_def, hcountP n hn, sub_zero]
    apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hPn)
    push_cast; linarith
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact limsup_le_limsup_of_le_comp ht tendsto_const_nhds haL hbU hU1
  · exact limsup_le_limsup_of_le_comp hs he hbL haU hU2
  · exact liminf_le_liminf_of_comp_le hs tendsto_const_nhds hbU haL hL2
  · exact liminf_le_liminf_of_comp_le ((tendsto_add_atTop_nat 1).comp ht)
      (he.comp ((tendsto_add_atTop_nat 1).comp ht)) haU hbL hL1

/-- **Periodicity of a word and of the gaps between occurrences of its letters.** Let
$w = w_0 w_1 w_2 \cdots$ be an infinite binary word over $\{a, b\}$ that starts with $a$ and in
which both letters occur infinitely often. Let $p_\alpha(n)$ be the position (counted from $0$)
of the $n$-th occurrence of the letter $\alpha$ in $w$, and $\Delta p_\alpha(n) =
p_\alpha(n+1) - p_\alpha(n)$. Call a sequence $s$ periodic if there is $q > 0$ with
$s(n + q) = s(n)$ for all $n \ge 1$. The following are equivalent: $w$ is periodic, that is,
$w_{i+q} = w_i$ for some $q > 0$ and all $i \ge 0$; $\Delta p_a$ is periodic; $\Delta p_a$ and
$\Delta p_b$ are both periodic. Moreover, if $w = u^\omega$ for a nonempty finite word $u$ with
$k$ letters $a$ and $j$ letters $b$, then $\Delta p_a(n + k) = \Delta p_a(n)$ and
$\Delta p_b(n + j) = \Delta p_b(n)$ for all $n \ge 1$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 16
(`jis-2025-25.1.5-lem-16`). -/
public theorem periodic_iff_letterPosition_diff_periodic {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (h₀ : w 0 = true) :
    let dpa := fun n => letterPosition w true (n + 1) - letterPosition w true n
    let dpb := fun n => letterPosition w false (n + 1) - letterPosition w false n
    let Per := fun f : ℕ → ℕ => ∃ q, 0 < q ∧ ∀ n, 1 ≤ n → f (n + q) = f n
    ((∃ q, 0 < q ∧ ∀ i, w (i + q) = w i) ↔ Per dpa) ∧ (Per dpa ↔ Per dpa ∧ Per dpb) ∧
      ∀ u : List Bool, 0 < u.length → (∀ i, w i = u.getD (i % u.length) false) →
        (∀ n, 1 ≤ n → dpa (n + u.count true) = dpa n) ∧
          ∀ n, 1 ≤ n → dpb (n + u.count false) = dpb n := by
  intro dpa dpb Per
  have ha := hw.1
  have hb := hw.2
  have hper_dpa : ∀ Q, 0 < Q → (∀ i, w (i + Q) = w i) → Per dpa := by
    intro Q hQ hx
    obtain ⟨hc, hadd⟩ := letterPosition_add_period ha hQ hx
    refine ⟨letterCount w true Q, hc, fun n hn => ?_⟩
    simp only [dpa]
    rw [show n + letterCount w true Q + 1 = n + 1 + letterCount w true Q by omega,
      hadd _ (by omega), hadd _ hn]
    omega
  have hper_dpb : ∀ Q, 0 < Q → (∀ i, w (i + Q) = w i) → Per dpb := by
    intro Q hQ hx
    obtain ⟨hc, hadd⟩ := letterPosition_add_period hb hQ hx
    refine ⟨letterCount w false Q, hc, fun n hn => ?_⟩
    simp only [dpb]
    rw [show n + letterCount w false Q + 1 = n + 1 + letterCount w false Q by omega,
      hadd _ (by omega), hadd _ hn]
    omega
  have hdpa_per : Per dpa → ∃ Q, 0 < Q ∧ ∀ i, w (i + Q) = w i := by
    rintro ⟨q, hq, hd⟩
    exact periodic_of_letterPosition_diff ha h₀ hq fun n hn => by
      have := hd n hn
      simp only [dpa] at this
      rw [show n + q + 1 = n + 1 + q by omega]
      rw [show n + 1 + q = n + q + 1 by omega]
      exact this
  refine ⟨⟨fun ⟨Q, hQ, hx⟩ => hper_dpa Q hQ hx, hdpa_per⟩,
    ⟨fun h => ⟨h, by obtain ⟨Q, hQ, hx⟩ := hdpa_per h; exact hper_dpb Q hQ hx⟩, fun h => h.1⟩,
    fun u hu hwu => ?_⟩
  have hx : ∀ i, w (i + u.length) = w i := fun i => by
    rw [hwu, hwu, Nat.add_mod_right]
  have hlist : ∀ i < u.length, w i = u.getD i false := fun i hi => by
    rw [hwu, Nat.mod_eq_of_lt hi]
  obtain ⟨-, hadda⟩ := letterPosition_add_period ha hu hx
  obtain ⟨-, haddb⟩ := letterPosition_add_period hb hu hx
  rw [letterCount_list u hlist] at hadda haddb
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only [dpa]
    rw [show n + u.count true + 1 = n + 1 + u.count true by omega, hadda _ (by omega), hadda _ hn]
    omega
  · simp only [dpb]
    rw [show n + u.count false + 1 = n + 1 + u.count false by omega, haddb _ (by omega),
      haddb _ hn]
    omega

/-- **Periodicity of the gaps between the $b$'s.** Let $w$ be an infinite binary word over the
letters $a$ and $b$ in which both letters occur infinitely often, let $p_b(n)$ be the position
(counting from $0$) of the $n$-th $b$ in $w$, and let $\Delta p_b(n) = p_b(n+1) - p_b(n)$. Let
$D_a$ delete the first $a$ of a word, and let $v = D_a^{p_b(1)}(w)$, the word $w$ with its initial
run of $a$'s deleted. Then there is $q > 0$ with $\Delta p_b(n + q) = \Delta p_b(n)$ for all
$n \ge 1$ if and only if there is $q > 0$ such that, for every $i \ge 0$, the letters of $v$ at
positions $i + q$ and $i$ are equal.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 19
(`jis-2025-25.1.5-lem-19`). -/
public theorem letterPosition_diff_periodic_iff_deleteFirst_periodic {w : ℕ → Bool}
    (hw : BothLettersInfinite w) :
    (∃ q, 0 < q ∧ ∀ n, 1 ≤ n → letterPosition w false (n + q + 1) - letterPosition w false (n + q) =
        letterPosition w false (n + 1) - letterPosition w false n) ↔
      ∃ q, 0 < q ∧ ∀ i,
        (fun v => deleteFirst v true)^[letterPosition w false 1] w (i + q) =
          (fun v => deleteFirst v true)^[letterPosition w false 1] w i := by
  have hb := hw.2
  set k := letterPosition w false 1 with hk_def
  have hk : ∀ i < k, w i = !false := by
    have := ((letterPosition_eq_iff hb le_rfl k).1 rfl).2
    exact letterCount_eq_zero_iff.1 (by simpa using this)
  have hit := deleteFirst_true_iterate (w := w) (k := k) (fun i hi => by simpa using hk i hi) k
    le_rfl
  rw [hit]
  obtain ⟨hv, hsh⟩ := letterPosition_shift hb hk
  have hv0 : w (0 + k) = false := by
    simpa using ((letterPosition_eq_iff hb le_rfl k).1 rfl).1
  constructor
  · rintro ⟨q, hq, hd⟩
    refine periodic_of_letterPosition_diff hv hv0 hq fun n hn => ?_
    have := hd n hn
    rw [hsh _ (by omega), hsh _ (by omega), hsh _ (by omega), hsh _ hn] at this
    omega
  · rintro ⟨Q, hQ, hper⟩
    obtain ⟨hc, hadd⟩ := letterPosition_add_period hv hQ hper
    refine ⟨letterCount (fun i => w (i + k)) false Q, hc, fun n hn => ?_⟩
    rw [hsh _ (by omega), hsh _ (by omega), hsh _ (by omega), hsh _ hn,
      show n + letterCount (fun i => w (i + k)) false Q + 1 =
        n + 1 + letterCount (fun i => w (i + k)) false Q by omega,
      hadd _ (by omega), hadd _ hn]
    omega

-- The hypothesis `h₀` follows from `hfix` and is kept for fidelity with the source statement.
set_option linter.unusedVariables false in
/-- **Position identities for the extended Pisa substitution.** Let $k \ge 1$, $l \ge 0$ and
$m \ge 1$ be natural numbers, let $\sigma$ be the substitution $a \mapsto a^k b a^l$,
$b \mapsto a^m$, and let $w$ be a one-sided fixed point of $\sigma$ (so $\sigma(w) = w$) that
begins with $a$. For an infinite word $v$ over $\{a, b\}$ and $n \ge 1$, let $p_a(n)$ and
$p_b(n)$ be the positions (counted from $0$) of the $n$-th $a$ and the $n$-th $b$ in $v$, and let
$r(n) = p_b(n) - p_a(n)$. Then for $v = w$ and every $n \ge 1$,
$$p_b(n) = m\,p_a(n) + (k + l + 1 - m)n + m - l - 1$$
and
$$r(n) = (m - 1)p_a(n) + (k + l + 1 - m)n + m - l - 1.$$
Moreover, every infinite word $v$ over $\{a, b\}$ in which both letters occur infinitely often
and whose functions $r$ and $p_a$ satisfy the second identity for all $n \ge 1$ equals $w$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 57
(`jis-2025-25.1.5-thm-57`). -/
public theorem pisa_letterPosition_identity (k l m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    {w : ℕ → Bool} (hfix : IsSubstitutionImage (fun x : Bool => if x then List.replicate k true ++
        [false] ++ List.replicate l true else List.replicate m true) w w)
    (h₀ : w 0 = true) :
    (∀ n, 1 ≤ n → (letterPosition w false n : ℤ) =
        m * letterPosition w true n + (k + l + 1 - m : ℤ) * n + m - l - 1) ∧
      (∀ n, 1 ≤ n → relativePosition w n =
        (m - 1 : ℤ) * letterPosition w true n + (k + l + 1 - m : ℤ) * n + m - l - 1) ∧
      ∀ w' : ℕ → Bool, BothLettersInfinite w' →
        (∀ n, 1 ≤ n → relativePosition w' n =
          (m - 1 : ℤ) * letterPosition w' true n + (k + l + 1 - m : ℤ) * n + m - l - 1) →
        w' = w := by
  have hid := pisaFix.letterPosition_identity (l := l) hk hm hfix
  have hw : BothLettersInfinite w :=
    ⟨pisaFix.infinite_true (l := l) hk hm hfix, pisaFix.infinite_false (l := l) hk hm hfix⟩
  have hrel : ∀ n, 1 ≤ n → relativePosition w n =
      (m - 1 : ℤ) * letterPosition w true n + (k + l + 1 - m : ℤ) * n + m - l - 1 := by
    intro n hn
    rw [relativePosition, hid n hn]
    ring
  refine ⟨hid, hrel, fun w' hw' hr' => ?_⟩
  have hid' : ∀ n, 1 ≤ n → (letterPosition w' false n : ℤ) =
      m * letterPosition w' true n + (k + l + 1 - m : ℤ) * n + m - l - 1 := by
    intro n hn
    have := hr' n hn
    rw [relativePosition] at this
    linear_combination this
  exact eq_of_letterPosition_rule hw' hw
    (fun x n => m * (x : ℤ) + (k + l + 1 - m : ℤ) * n + m - l - 1) hid' hid
    (letterPosition_lt_of_pisa_identity hw' hk hm hid')
    (letterPosition_lt_of_pisa_identity hw hk hm hid)

/-- **Words with linear relative position function.** For integers $k, l, m \ge 0$ write
$\sigma_{k,l,m}$ for the substitution $a \mapsto a^k b a^l$, $b \mapsto a^m$, and for a binary
word $v$ let $r_v(n) = p_{b,v}(n) - p_{a,v}(n)$, where $p_{\alpha,v}(n)$ is the position (counted
from $0$) of the $n$-th occurrence of the letter $\alpha$ in $v$.
(a) For every $j \ge 1$, the word $v = (a^j b^j)^\omega$ has $r_v(n) = j$ for all $n \ge 1$.
(b) For integers $0 \le j < k$, every fixed point $w$ of $\sigma_{k-j,j,1}$ that starts with $a$
has $r_w(n) = kn - j$ for all $n \ge 1$.
(c) For every $k \ge 1$, if $w$ is a fixed point of $\sigma_{1,k-1,1}$ that starts with $a$ and
$D(w)$ is the word $w$ with its first $a$ and its first $b$ deleted, then $r_{D(w)}(n) = kn + 1$
for all $n \ge 1$.

The paper writes $k \ge 0$ in (c), but $\sigma_{1,k-1,1}$ needs $k \ge 1$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 64
(`jis-2025-25.1.5-thm-64`). -/
public theorem linear_relativePosition_examples :
    (∀ j, 1 ≤ j → ∀ n, 1 ≤ n →
        relativePosition (fun i => decide (i % (2 * j) < j)) n = j) ∧
      (∀ k j : ℕ, j + 1 ≤ k → ∀ w : ℕ → Bool,
        IsSubstitutionImage (fun x : Bool => if x then List.replicate (k - j) true ++ [false] ++
            List.replicate j true else List.replicate 1 true) w w → w 0 = true →
        ∀ n, 1 ≤ n → relativePosition w n = k * n - j) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ w : ℕ → Bool,
        IsSubstitutionImage (fun x : Bool => if x then List.replicate 1 true ++ [false] ++
            List.replicate (k - 1) true else List.replicate 1 true) w w → w 0 = true →
        ∀ n, 1 ≤ n → relativePosition (deletion w) n = k * n + 1 := by
  -- (b), from the Pisa identity with `m = 1`
  have partB : ∀ k j : ℕ, j + 1 ≤ k → ∀ w : ℕ → Bool,
      IsSubstitutionImage (fun x : Bool => if x then List.replicate (k - j) true ++ [false] ++
          List.replicate j true else List.replicate 1 true) w w → w 0 = true →
      ∀ n, 1 ≤ n → relativePosition w n = k * n - j := by
    intro k j hjk w hfix h₀ n hn
    rw [(pisa_letterPosition_identity (k - j) j 1 (by omega) le_rfl hfix h₀).2.1 n hn]
    push_cast [Nat.cast_sub (show j ≤ k by omega)]
    ring
  refine ⟨fun j hj n hn => ?_, partB, fun k hk w hfix h₀ n hn => ?_⟩
  · -- (a): the clone `φ_j((ab)^ω)`
    rw [blocks_eq_clone hj]
    have ht : BothLettersInfinite fun i => decide (i % 2 = 0) :=
      bothLettersInfinite_of_dimers fun m => by
        have h1 : (2 * m + 1) % 2 = 1 := by omega
        have h2 : (2 * m) % 2 = 0 := by omega
        simp [h1, h2]
    have hn' : n = (n - 1) / j * j + ((n - 1) % j + 1) := by
      have := Nat.div_add_mod (n - 1) j
      rw [Nat.mul_comm] at this
      omega
    have hclone := (letterPosition_clone ht j ((n - 1) / j) ((n - 1) % j + 1) (by omega)
      (Nat.succ_le_of_lt (Nat.mod_lt _ (by omega)))).2.2
    rw [← hn'] at hclone
    rw [hclone, relativePosition_of_dimers (fun i => by
        have h1 : (2 * i + 1) % 2 = 1 := by omega
        have h2 : (2 * i) % 2 = 0 := by omega
        simp [h1, h2]) ((n - 1) / j + 1) (Nat.le_add_left 1 _)]
    simp
  · -- (c): `w` starts with `ab`, so `r_{D(w)}(n) = r_w(n + 1)`
    have hfix' : IsSubstitutionImage (pisaFix.pisa 1 (k - 1) 1) w w := hfix
    have hw : BothLettersInfinite w :=
      ⟨pisaFix.infinite_true le_rfl le_rfl hfix', pisaFix.infinite_false le_rfl le_rfl hfix'⟩
    have hB := partB k (k - 1) (by omega) w
      (by rw [show k - (k - 1) = 1 by omega]; exact hfix) h₀
    have h1 : w 1 = false := by
      have := pisaFix.false_of_true (l := k - 1) (m := 1) le_rfl hfix' h₀
      simpa [pisaFix.img] using this
    have hb1 : letterPosition w false 1 = 1 := by
      refine (letterPosition_eq_iff hw.2 le_rfl 1).2 ⟨h1, ?_⟩
      rw [letterCount_succ, letterCount_zero, h₀]
      simp
    have hD : deleteFirst w false = fun i => if i < 1 then w i else w (i + 1) := by
      funext i
      simp [deleteFirst, hb1]
    have hv := bothLettersInfinite_deleteFirst hw false
    have hva : letterPosition (deleteFirst w false) true 1 = 0 :=
      letterPosition_one_of_head (by rw [hD]; simpa using h₀)
    rw [relativePosition_deletion_of hw hn ?_ ?_, hB (n + 1) (by omega)]
    · push_cast [Nat.cast_sub hk]
      ring
    · have := letterPosition_lt_letterPosition hw.1 (m := 1) (n := n + 1) le_rfl (by omega)
      rw [letterPosition_one_of_head h₀] at this
      have hne : letterPosition w true (n + 1) ≠ 1 := fun h => by
        have := ((letterPosition_eq_iff hw.1 (by omega) 1).1 h).1
        rw [h1] at this
        exact absurd this (by simp)
      rw [hb1]
      omega
    · rw [hva]
      have := letterPosition_lt_letterPosition hv.2 (m := 1) (n := n + 1) le_rfl (by omega)
      by_contra hcon
      have h0 : letterPosition (deleteFirst w false) false n = 0 := by omega
      have := ((letterPosition_eq_iff hv.2 hn 0).1 h0).1
      rw [hD] at this
      simp [h₀] at this

-- The hypothesis `hk` follows from `hr` and is kept for fidelity with the source statement.
set_option linter.unusedVariables false in
/-- **Eventually linear relative position functions with positive slope.** Let $k \ge 1$, $q$
and $c$ be integers with $0 \le c \le k - 1$, and put $j = qk - c$. Let $w$ be an infinite word
over $\{a, b\}$ that starts with $a$ and is a fixed point of the Pisa substitution
$\sigma_{k-c,c,1}$, given by $a \mapsto a^{k-c} b a^c$ and $b \mapsto a$. For an infinite word $v$
write $r_v$ for its relative position function, and let $D$ be the deletion operator, which
deletes the first $b$ and then the first $a$ of a word. (a) If $q \ge 0$, then
$r_{D^q(w)}(n) = kn + j$ for all sufficiently large $n$. (b) If $q < 0$, then for every finite
word $u$ over $\{a, b\}$ of length $-2q$ in which $a$ and $b$ occur equally often (an
equilibrious word), $r_{uw}(n) = kn + j$ for all sufficiently large $n$.

The paper takes $w$ to be the fixed point of $\sigma_{1,k-1,1}$ for every $c$, which is false
unless $c = k - 1$: for $k = 2$ and $j = 2$ ($q = 1$, $c = 0$) that fixed point has
$r_{D(w)}(n) = 2n + 1$ (Theorem 64(c)), not $2n + 2$. The substitution $\sigma_{k-c,c,1}$ is the
one Theorem 64(b) provides ($r_w(n) = kn - c$), from which $D$ (with $r_{D(w)}(n) = r_w(n+1)$
for words that start with $ab$ or $ba$ and contain both letters infinitely often) and
equilibrious prefixes (Lemma 22) shift the index by $q$, giving every progression $kn + j$ with
$k \ge 1$; for $c = k - 1$ it is the paper's $\sigma_{1,k-1,1}$. The paper writes $k \ge 0$, but
the range $0 \le c \le k - 1$ is then empty.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 65
(`jis-2025-25.1.5-prop-65`). -/
public theorem relativePosition_eventually_eq_linear (k r : ℕ) (hk : 1 ≤ k) (hr : r < k)
    (q j : ℤ) (hj : j = q * k - r) (w : ℕ → Bool)
    (hw : IsSubstitutionImage (fun x : Bool => if x then List.replicate (k - r) true ++ [false] ++
        List.replicate r true else List.replicate 1 true) w w)
    (hw0 : w 0 = true) :
    (0 ≤ q → ∀ᶠ n in Filter.atTop, relativePosition (deletion^[q.toNat] w) n = k * n + j) ∧
      (q < 0 → ∀ u : List Bool, u.length = 2 * (-q).toNat →
        IsEquilibriousWord (u.map fun x => if x then 0 else 1) →
          ∀ᶠ n in Filter.atTop, relativePosition (u ++ₛ w) n = k * n + j) := by
  have hfix' : IsSubstitutionImage (pisaFix.pisa (k - r) r 1) w w := hw
  have hW : BothLettersInfinite w :=
    ⟨pisaFix.infinite_true (by omega) le_rfl hfix', pisaFix.infinite_false (by omega) le_rfl hfix'⟩
  have hB := linear_relativePosition_examples.2.1 k r (by omega) w hw hw0
  -- iterated deletion shifts the index, eventually
  have hiter : ∀ (t : ℕ) (v : ℕ → Bool), BothLettersInfinite v →
      ∃ N, ∀ n, N < n → relativePosition (deletion^[t] v) n = relativePosition v (n + t) := by
    intro t
    induction t with
    | zero => exact fun v _ => ⟨0, fun n _ => rfl⟩
    | succ t ih =>
      intro v hv
      obtain ⟨N₁, h₁⟩ := relativePosition_deletion_eventually hv
      obtain ⟨N₂, h₂⟩ := ih (deletion v) (bothLettersInfinite_deletion hv)
      refine ⟨N₁ + N₂, fun n hn => ?_⟩
      rw [Function.iterate_succ_apply, h₂ n (by omega), h₁ (n + t) (by omega)]
      ring_nf
  refine ⟨fun hq => ?_, fun hq u hu heq => ?_⟩
  · obtain ⟨N, hN⟩ := hiter q.toNat w hW
    refine Filter.eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
    rw [hN n (by omega), hB (n + q.toNat) (by omega), hj]
    have : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq
    push_cast
    rw [this]
    ring
  · set t := (-q).toNat with ht
    have htq : (t : ℤ) = -q := Int.toNat_of_nonneg (by omega)
    have hD := (isEquilibriousWord_iff_deletion_iterate_prepend u hu).1 heq w hW
    obtain ⟨N, hN⟩ := hiter t (u ++ₛ w) (bothLettersInfinite_prepend u hW)
    refine Filter.eventually_atTop.2 ⟨N + t + 1, fun n hn => ?_⟩
    have h1 := hN (n - t) (by omega)
    rw [hD, Nat.sub_add_cancel (by omega), hB (n - t) (by omega)] at h1
    rw [← h1, hj]
    push_cast [Nat.cast_sub (show t ≤ n by omega)]
    rw [htq]
    ring

-- The hypotheses `hab` and `hw` are not needed for the conclusion and are kept for fidelity
-- with the source statement.
set_option linter.unusedVariables false in
open Filter Topology in
/-- **Letter frequencies of a substitution image.** Let $\mu$ be a substitution sending the
letters $a$ and $b$ to nonempty finite words, extended to words by concatenation, such that both
$a$ and $b$ occur in $\mu(a)\mu(b)$. For a word $x$ and a letter $\alpha$ write $\#_\alpha(x, m)$
for the number of letters $\alpha$ among the first $m$ letters of $x$; for a finite word $u$
write $|u|$ for its length and $|u|_\alpha$ for the number of letters $\alpha$ in it. Let $w$ be
an infinite binary word in which both letters occur infinitely often, let $v = \mu(w)$, suppose
that $\#_a(w, m)/m \to f$ for a real number $f$, and let $L = |\mu(a)|\,f + |\mu(b)|\,(1 - f)$.
Then

$$\frac{\#_a(v, m)}{m} \to \frac{|\mu(a)|_a\,f + |\mu(b)|_a\,(1 - f)}{L}, \qquad
\frac{\#_b(v, m)}{m} \to \frac{|\mu(a)|_b\,f + |\mu(b)|_b\,(1 - f)}{L}.$$

The paper allows erasing substitutions, but then the formula fails: for $\mu(a)$ empty,
$\mu(b) = ab$ and $w$ with $b$ exactly at the perfect squares, the frequency of $a$ in $w$ is $1$
and $\mu(w) = (ab)^\omega$ has frequency of $a$ equal to $1/2$, while $L = 0$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 35
(`jis-2025-25.1.5-thm-35`). -/
public theorem frequency_substitution_image (μ : Bool → List Bool)
    (hμa : μ true ≠ []) (hμb : μ false ≠ [])
    (hab : true ∈ μ true ++ μ false ∧ false ∈ μ true ++ μ false)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) {v : ℕ → Bool} (hv : IsSubstitutionImage μ w v)
    {f : ℝ} (hf : Tendsto (fun m : ℕ => (letterCount w true m : ℝ) / m) atTop (𝓝 f)) :
    let L := (μ true).length * f + (μ false).length * (1 - f)
    Tendsto (fun m : ℕ => (letterCount v true m : ℝ) / m) atTop
        (𝓝 (((μ true).count true * f + (μ false).count true * (1 - f)) / L)) ∧
      Tendsto (fun m : ℕ => (letterCount v false m : ℝ) / m) atTop
        (𝓝 (((μ true).count false * f + (μ false).count false * (1 - f)) / L)) := by
  intro L
  exact ⟨frequency_image_aux μ hμa hμb hv hf true, frequency_image_aux μ hμa hμb hv hf false⟩

/-- **Gap codings single out the Fibonacci word among words starting with $a$.** Let
$w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite binary word over the letters $a$ and $b$ in which
both letters occur infinitely often and $\ell_0 = a$. For a letter $\alpha$ let $p_\alpha(n)$ be
the position (counting from $0$) of the $n$-th occurrence of $\alpha$ in $w$ and
$\Delta p_\alpha(n) = p_\alpha(n+1) - p_\alpha(n)$. Call $\Delta p_a$ and $\Delta p_b$ codings of
$w$ if there are maps $\sigma_a, \sigma_b$ from $\{a, b\}$ to the natural numbers with
$\Delta p_a(n) = \sigma_a(\ell_{n-1})$ and $\Delta p_b(n) = \sigma_b(\ell_{n-1})$ for all
$n \ge 1$, and injective codings if moreover $\sigma_a$ and $\sigma_b$ are injective. Let
$f = abaab\cdots$ be the infinite Fibonacci word written with $a$ for $0$ and $b$ for $1$. Then
$\Delta p_a$ and $\Delta p_b$ are codings of $w$ if and only if $w = f$ or $w = (ab)^\omega$, and
they are injective codings of $w$ if and only if $w = f$.

The second part drops the paper's word "aperiodic": for $(ab)^\omega$ the sequences $\Delta p_a$
and $\Delta p_b$ are constant, so they are not injective codings, and the characterization holds
for every such $w$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 46
(`jis-2025-25.1.5-thm-46`). -/
public theorem letterPosition_diff_codings_iff_fibonacci {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (h₀ : w 0 = true) :
    ((∃ σa σb : Bool → ℕ, ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
        w = (fun i => !fibInf i) ∨ w = fun i => decide (i % 2 = 0)) ∧
      ((∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
        ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
        w = (fun i => !fibInf i)) := by
  have hfib := fibonacciWord_letterPosition_diff
  dsimp only at hfib
  obtain ⟨hfa, hfb, -⟩ := hfib
  have hfinf : {i | (fun i => !fibInf i) i = true}.Infinite :=
    (FibBlocks.bothLettersInfinite fibBlocks_fibonacci).1
  have hf0 : (fun i => !fibInf i) 0 = true := by decide
  have fwd : ∀ σa σb : Bool → ℕ, (∀ n, 1 ≤ n →
      letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
        letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) →
      w = (fun i => !fibInf i) ∨ w = fun i => decide (i % 2 = 0) := by
    intro σa σb h
    refine gap_codings_forward hw h₀ (fun n hn => (h n hn).1) (fun n hn => (h n hn).2) hfinf hf0
      fun e1 e2 n hn => ?_
    rw [hfa n hn]
    change (if (!fibInf (n - 1)) = true then 2 else 1) = σa (!fibInf (n - 1))
    cases fibInf (n - 1) <;> simp [e1, e2]
  have alt_gaps : ∀ n, 1 ≤ n →
      letterPosition (fun i => decide (i % 2 = 0)) true (n + 1) -
          letterPosition (fun i => decide (i % 2 = 0)) true n = 2 ∧
        letterPosition (fun i => decide (i % 2 = 0)) false (n + 1) -
          letterPosition (fun i => decide (i % 2 = 0)) false n = 2 := fun n hn => by
    rw [(letterPosition_alternating _ (by omega)).1, (letterPosition_alternating _ hn).1,
      (letterPosition_alternating _ (by omega)).2, (letterPosition_alternating _ hn).2]
    omega
  have fib_codes : ∀ n, 1 ≤ n →
      letterPosition (fun i => !fibInf i) true (n + 1) -
          letterPosition (fun i => !fibInf i) true n =
          (fun b : Bool => if b then 2 else 1) ((fun i => !fibInf i) (n - 1)) ∧
        letterPosition (fun i => !fibInf i) false (n + 1) -
          letterPosition (fun i => !fibInf i) false n =
          (fun b : Bool => if b then 3 else 2) ((fun i => !fibInf i) (n - 1)) :=
    fun n hn => ⟨hfa n hn, hfb n hn⟩
  refine ⟨⟨fun ⟨σa, σb, h⟩ => fwd σa σb h, ?_⟩, ⟨fun ⟨σa, σb, hia, _, h⟩ => ?_, ?_⟩⟩
  · rintro (rfl | rfl)
    · exact ⟨fun b => if b then 2 else 1, fun b => if b then 3 else 2, fib_codes⟩
    · exact ⟨fun _ => 2, fun _ => 2, alt_gaps⟩
  · rcases fwd σa σb h with hf | halt
    · exact hf
    · exfalso
      subst halt
      have e1 := (h 1 le_rfl).1
      have e2 := (h 2 (by norm_num)).1
      rw [(alt_gaps 1 le_rfl).1] at e1
      rw [(alt_gaps 2 (by norm_num)).1] at e2
      have := hia (e1.symm.trans e2)
      simp at this
  · rintro rfl
    refine ⟨fun b => if b then 2 else 1, fun b => if b then 3 else 2, fun a b hab => ?_,
      fun a b hab => ?_, fib_codes⟩ <;>
      cases a <;> cases b <;> simp_all

/-- **Gap codings single out the reflected Fibonacci word among words starting with $b$.** Let
$w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite binary word over the letters $a$ and $b$ in which
both letters occur infinitely often and $\ell_0 = b$. For a letter $\alpha$ let $p_\alpha(n)$ be
the position (counting from $0$) of the $n$-th occurrence of $\alpha$ in $w$ and
$\Delta p_\alpha(n) = p_\alpha(n+1) - p_\alpha(n)$. Call $\Delta p_a$ and $\Delta p_b$ codings of
$w$ if there are maps $\sigma_a, \sigma_b$ from $\{a, b\}$ to the natural numbers with
$\Delta p_a(n) = \sigma_a(\ell_{n-1})$ and $\Delta p_b(n) = \sigma_b(\ell_{n-1})$ for all
$n \ge 1$, and injective codings if moreover $\sigma_a$ and $\sigma_b$ are injective. Let
$\bar f = babba\cdots$ be the infinite Fibonacci word written with $b$ for $0$ and $a$ for $1$
(the Fibonacci word $f = abaab\cdots$ with $a$ and $b$ exchanged). Then $\Delta p_a$ and
$\Delta p_b$ are codings of $w$ if and only if $w = \bar f$ or $w = (ba)^\omega$, and they are
injective codings of $w$ if and only if $w = \bar f$.

The second part drops the paper's word "aperiodic": for $(ba)^\omega$ the sequences $\Delta p_a$
and $\Delta p_b$ are constant, so they are not injective codings.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 48
(`jis-2025-25.1.5-cor-48`). -/
public theorem letterPosition_diff_codings_iff_fibonacci_reflect {w : ℕ → Bool}
    (hw : BothLettersInfinite w) (h₀ : w 0 = false) :
    ((∃ σa σb : Bool → ℕ, ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
        w = fibInf ∨ w = fun i => decide (i % 2 = 1)) ∧
      ((∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
        ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
        w = fibInf) := by
  have hw' : BothLettersInfinite fun i => !w i := bothLettersInfinite_not.2 hw
  have h46 := letterPosition_diff_codings_iff_fibonacci hw' (by simp [h₀])
  have halt : (fun i => decide (i % 2 = 0)) = fun i => !decide (i % 2 = 1) := by
    funext i
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
  rw [halt, not_eq_iff, not_eq_iff] at h46
  have e1 := gap_codings_not_iff w (fun _ => True) fun _ _ => trivial
  have e2 := gap_codings_not_iff w Function.Injective fun σ hσ a b hab => by
    simpa using hσ hab
  simp only [true_and] at e1
  rw [e1, e2]
  exact h46

/-- **The Fibonacci word and its reflection are the words isomorphic to their gap sequences.**
Let $w = \ell_0 \ell_1 \ell_2 \cdots$ be an infinite binary word over the letters $a$ and $b$ in
which both letters occur infinitely often. For a letter $\alpha$ let $p_\alpha(n)$ be
the position (counting from $0$) of the $n$-th occurrence of $\alpha$ in $w$ and
$\Delta p_\alpha(n) = p_\alpha(n+1) - p_\alpha(n)$. Call $\Delta p_a$ and $\Delta p_b$ codings of
$w$ if there are maps $\sigma_a, \sigma_b$ from $\{a, b\}$ to the natural numbers with
$\Delta p_a(n) = \sigma_a(\ell_{n-1})$ and $\Delta p_b(n) = \sigma_b(\ell_{n-1})$ for all
$n \ge 1$, and injective codings if moreover $\sigma_a$ and $\sigma_b$ are injective. Let
$f = abaab\cdots$ be the infinite Fibonacci word written with $a$ for $0$ and $b$ for $1$, and
$\bar f$ the word $f$ with $a$ and $b$ exchanged. Then $\Delta p_a$ and $\Delta p_b$ are injective
codings of $w$ if and only if $w = f$ or $w = \bar f$.

The paper's word "aperiodic" is dropped, as in Theorem 46 and Corollary 48.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Corollary 49
(`jis-2025-25.1.5-cor-49`). -/
public theorem letterPosition_diff_isomorphic_iff_fibonacci {w : ℕ → Bool}
    (hw : BothLettersInfinite w) :
    (∃ σa σb : Bool → ℕ, Function.Injective σa ∧ Function.Injective σb ∧
        ∀ n, 1 ≤ n →
        letterPosition w true (n + 1) - letterPosition w true n = σa (w (n - 1)) ∧
          letterPosition w false (n + 1) - letterPosition w false n = σb (w (n - 1))) ↔
      w = (fun i => !fibInf i) ∨ w = fibInf := by
  rcases Bool.eq_false_or_eq_true (w 0) with h₀ | h₀
  · rw [(letterPosition_diff_codings_iff_fibonacci hw h₀).2]
    have : w ≠ fibInf := fun h => by
      have := congrFun h 0
      rw [h₀] at this
      revert this
      decide
    tauto
  · rw [(letterPosition_diff_codings_iff_fibonacci_reflect hw h₀).2]
    have : w ≠ fun i => !fibInf i := fun h => by
      have := congrFun h 0
      rw [h₀] at this
      revert this
      decide
    tauto


open Filter Topology in
/-- **The frequency of $b$ from the growth of the relative position.** Let $w$ be an infinite
binary word in which both letters $a$ and $b$ occur infinitely often, let $r$ be its relative
position function, and suppose that $r(n)/n$ converges to $L$ in the extended real line
$[-\infty, \infty]$. Let $\#_b(m)$ be the number of letters $b$ among the first $m$ letters of
$w$. Then $\#_b(m)/m$ converges, and its limit, the frequency of $b$ in $w$, is $0$ if
$L = \infty$, $1$ if $L = -\infty$, $1/2$ if $L = 0$, and
$(2 + L - \sqrt{4 + L^2})/(2L)$ if $L$ is a nonzero real number.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 33
(`jis-2025-25.1.5-prop-33`). -/
public theorem frequency_of_tendsto_relativePosition_div {w : ℕ → Bool}
    (hw : BothLettersInfinite w) {L : EReal}
    (hL : Tendsto (fun n : ℕ => (((relativePosition w n : ℝ) / n : ℝ) : EReal)) atTop (𝓝 L)) :
    let freqB := fun m : ℕ => (letterCount w false m : ℝ) / m
    (L = ⊤ → Tendsto freqB atTop (𝓝 0)) ∧ (L = ⊥ → Tendsto freqB atTop (𝓝 1)) ∧
      (L = 0 → Tendsto freqB atTop (𝓝 (1 / 2))) ∧
      ∀ x : ℝ, L = x → x ≠ 0 →
        Tendsto freqB atTop (𝓝 ((2 + x - Real.sqrt (4 + x ^ 2)) / (2 * x))) := by
  intro freqB
  obtain ⟨d, hd0, hd1, hfb⟩ := meanValues.master hw hL
  rcases meanValues.freq_cases hd0 hd1 with rfl | rfl | ⟨h0, h1⟩
  · have hT := tendsto_nhds_unique hL (meanValues.conseq0 hw hfb).2.2
    subst hT
    exact ⟨fun _ => hfb, fun h => absurd h (by simp), fun h => absurd h (by simp),
      fun x h => absurd h (by simp)⟩
  · have hT := tendsto_nhds_unique hL (meanValues.conseq1 hw hfb).2.2
    subst hT
    exact ⟨fun h => absurd h (by simp), fun _ => hfb, fun h => absurd h (by simp),
      fun x h => absurd h (by simp)⟩
  · have hT := tendsto_nhds_unique hL (meanValues.conseqMid hw h0 h1 hfb).2.2
    subst hT
    have h1d : 0 < 1 - d := by linarith
    refine ⟨fun h => absurd h (EReal.coe_ne_top _), fun h => absurd h (EReal.coe_ne_bot _), fun h
        => ?_,
      fun x hx hx0 => ?_⟩
    · have h' : 1 / d - 1 / (1 - d) = 0 := by exact_mod_cast h
      have : d = 1 / 2 := by
        field_simp at h'
        linarith
      rwa [this] at hfb
    · have hx' : x = 1 / d - 1 / (1 - d) := (EReal.coe_injective hx).symm
      have hs := meanValues.sqrt_eq h0 h1
      rw [← hx'] at hs
      have hd : d = (2 + x - Real.sqrt (4 + x ^ 2)) / (2 * x) := by
        rw [hs, hx', eq_div_iff (by rw [← hx']; positivity)]
        field_simp
        ring
      rwa [hd] at hfb

open Filter Topology in
/-- **Mean values of the position functions.** Let $w$ be an infinite word over $\{a, b\}$ in
which both letters occur infinitely often, with letter position functions $p_a$, $p_b$ and
relative position function $r$, and consider the sequences $r(n)/n$, $p_b(n)/n$ and $p_a(n)/n$
in the extended reals $[-\infty, \infty]$. If one of the three sequences converges, then so do
the other two. If $p_b(n)/n \to p$ and $p_a(n)/n \to q$, then $1/p + 1/q = 1$, where
$1/\infty = 0$. If $r(n)/n \to x$ with $x$ real, then
$p_b(n)/n \to (2 + x + \sqrt{4 + x^2})/2$ and $p_a(n)/n \to (2 - x + \sqrt{4 + x^2})/2$. If
$r(n)/n \to \infty$, then $p_b(n)/n \to \infty$ and $p_a(n)/n \to 1$; if $r(n)/n \to -\infty$,
then $p_b(n)/n \to 1$ and $p_a(n)/n \to \infty$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 34
(`jis-2025-25.1.5-thm-34`). -/
public theorem relativePosition_letterPosition_mean_values {w : ℕ → Bool}
    (hw : BothLettersInfinite w) :
    let R := fun n : ℕ => (((relativePosition w n : ℝ) / n : ℝ) : EReal)
    let P := fun n : ℕ => (((letterPosition w false n : ℝ) / n : ℝ) : EReal)
    let Q := fun n : ℕ => (((letterPosition w true n : ℝ) / n : ℝ) : EReal)
    ((∃ x, Tendsto R atTop (𝓝 x)) ↔ ∃ y, Tendsto P atTop (𝓝 y)) ∧
      ((∃ x, Tendsto R atTop (𝓝 x)) ↔ ∃ z, Tendsto Q atTop (𝓝 z)) ∧
      (∀ y z, Tendsto P atTop (𝓝 y) → Tendsto Q atTop (𝓝 z) → y⁻¹ + z⁻¹ = 1) ∧
      (∀ x : ℝ, Tendsto R atTop (𝓝 x) →
        Tendsto P atTop (𝓝 (((2 + x + Real.sqrt (4 + x ^ 2)) / 2 : ℝ) : EReal)) ∧
          Tendsto Q atTop (𝓝 (((2 - x + Real.sqrt (4 + x ^ 2)) / 2 : ℝ) : EReal))) ∧
      (Tendsto R atTop (𝓝 ⊤) → Tendsto P atTop (𝓝 ⊤) ∧ Tendsto Q atTop (𝓝 1)) ∧
      (Tendsto R atTop (𝓝 ⊥) → Tendsto P atTop (𝓝 1) ∧ Tendsto Q atTop (𝓝 ⊤)) := by
  intro R P Q
  refine ⟨⟨fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_⟩, ⟨fun ⟨_, h⟩ => ?_, fun ⟨_, h⟩ => ?_⟩,
    fun y z hy hz => ?_, fun x hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨d, h0, h1, hf⟩ := meanValues.master hw h; exact (meanValues.all_of_freq hw h0 h1 hf).2.1
  · obtain ⟨d, h0, h1, hf⟩ := meanValues.freq_of_P hw h; exact (meanValues.all_of_freq hw h0 h1
      hf).1
  · obtain ⟨d, h0, h1, hf⟩ := meanValues.master hw h; exact (meanValues.all_of_freq hw h0 h1 hf).2.2
  · obtain ⟨d, h0, h1, hf⟩ := meanValues.freq_of_Q hw h; exact (meanValues.all_of_freq hw h0 h1
      hf).1
  · obtain ⟨d, h0, h1, hf⟩ := meanValues.freq_of_P hw hy
    rcases meanValues.freq_cases h0 h1 with rfl | rfl | ⟨h0', h1'⟩
    · obtain ⟨a, b, -⟩ := meanValues.conseq0 hw hf
      rw [tendsto_nhds_unique hy a, tendsto_nhds_unique hz b]; simp
    · obtain ⟨a, b, -⟩ := meanValues.conseq1 hw hf
      rw [tendsto_nhds_unique hy a, tendsto_nhds_unique hz b]; simp
    · obtain ⟨a, b, -⟩ := meanValues.conseqMid hw h0' h1' hf
      rw [tendsto_nhds_unique hy a, tendsto_nhds_unique hz b]
      exact meanValues.ereal_inv_add d
  · obtain ⟨d, h0, h1, hf⟩ := meanValues.master hw hx
    rcases meanValues.freq_cases h0 h1 with rfl | rfl | ⟨h0', h1'⟩
    · exact absurd (tendsto_nhds_unique hx (meanValues.conseq0 hw hf).2.2) (by simp)
    · exact absurd (tendsto_nhds_unique hx (meanValues.conseq1 hw hf).2.2) (by simp)
    · obtain ⟨a, b, c⟩ := meanValues.conseqMid hw h0' h1' hf
      have hx' : x = 1 / d - 1 / (1 - d) := EReal.coe_injective (tendsto_nhds_unique hx c)
      have hs := meanValues.sqrt_eq h0' h1'
      rw [← hx'] at hs
      rw [hs, hx']
      constructor
      · convert a using 3; ring
      · convert b using 3; ring
  · obtain ⟨d, h0, h1, hf⟩ := meanValues.master hw hx
    rcases meanValues.freq_cases h0 h1 with rfl | rfl | ⟨h0', h1'⟩
    · exact ⟨(meanValues.conseq0 hw hf).1, (meanValues.conseq0 hw hf).2.1⟩
    · exact absurd (tendsto_nhds_unique hx (meanValues.conseq1 hw hf).2.2) (by simp)
    · exact absurd (tendsto_nhds_unique hx (meanValues.conseqMid hw h0' h1' hf).2.2)
        (EReal.coe_ne_top _).symm
  · obtain ⟨d, h0, h1, hf⟩ := meanValues.master hw hx
    rcases meanValues.freq_cases h0 h1 with rfl | rfl | ⟨h0', h1'⟩
    · exact absurd (tendsto_nhds_unique hx (meanValues.conseq0 hw hf).2.2) (by simp)
    · exact ⟨(meanValues.conseq1 hw hf).1, (meanValues.conseq1 hw hf).2.1⟩
    · exact absurd (tendsto_nhds_unique hx (meanValues.conseqMid hw h0' h1' hf).2.2)
        (EReal.coe_ne_bot _).symm

end

namespace relativePositionBinaryWordsClosed

/-! ### Primitive two-letter substitutions (Perron–Frobenius group) -/

namespace perronFrob

private theorem pow_01 (M : Matrix (Fin 2) (Fin 2) ℕ) (h : M 0 1 = 0) (k : ℕ) :
    (M ^ k) 0 1 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, h]; simp

private theorem pow_10 (M : Matrix (Fin 2) (Fin 2) ℕ) (h : M 1 0 = 0) (k : ℕ) :
    (M ^ k) 1 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, h]; simp

private theorem pow_trace (M : Matrix (Fin 2) (Fin 2) ℕ) (h0 : M 0 0 = 0) (h1 : M 1 1 = 0)
    (k : ℕ) : ((M ^ k) 0 0 = 0 ∧ (M ^ k) 1 1 = 0) ∨ ((M ^ k) 0 1 = 0 ∧ (M ^ k) 1 0 = 0) := by
  induction k with
  | zero => right; simp
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, h0, h1, mul_zero, zero_add,
      add_zero]
    rcases ih with ⟨a, b⟩ | ⟨a, b⟩
    · right; simp [a, b]
    · left; simp [a, b]

/-- A primitive `2 × 2` matrix has positive off-diagonal entries and positive trace. -/
private theorem primitive_pos {M : Matrix (Fin 2) (Fin 2) ℕ} (h : ∃ p, ∀ i j, 0 < (M ^ p) i j) :
    0 < M 0 1 ∧ 0 < M 1 0 ∧ 0 < M 0 0 + M 1 1 := by
  obtain ⟨p, hp⟩ := h
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.pos_of_ne_zero fun h0 => ?_,
    Nat.pos_of_ne_zero fun h0 => ?_⟩
  · have := hp 0 1; rw [pow_01 M h0] at this; exact lt_irrefl _ this
  · have := hp 1 0; rw [pow_10 M h0] at this; exact lt_irrefl _ this
  · rcases pow_trace M (by omega) (by omega) p with ⟨a, _⟩ | ⟨a, _⟩
    · have := hp 0 0; omega
    · have := hp 0 1; omega

private theorem primitive_counts {ϱ : Bool → List Bool} (hprim : ∃ p, ∀ i j, 0 <
    ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
    (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j) :
    1 ≤ (ϱ false).count true ∧ 1 ≤ (ϱ true).count false ∧
      1 ≤ (ϱ true).count true + (ϱ false).count false := by
  obtain ⟨h1, h2, h3⟩ := primitive_pos hprim
  exact ⟨h1, h2, h3⟩

private theorem le_img_length {ϱ : Bool → List Bool} (ha : ϱ true ≠ []) (hb : ϱ false ≠ [])
    (w : ℕ → Bool) (j : ℕ) : j ≤ (pisaFix.img ϱ w j).length := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pisaFix.img_succ, List.length_append]
    have : 1 ≤ (ϱ (w j)).length := by
      cases w j
      · exact List.length_pos_iff.2 hb
      · exact List.length_pos_iff.2 ha
    omega

/-- Every prefix length `m` falls in the block `ϱ(w_j)` of some `j`. -/
private theorem cut {ϱ : Bool → List Bool} (ha : ϱ true ≠ []) (hb : ϱ false ≠ [])
    (w : ℕ → Bool) (m : ℕ) : ∃ j, (pisaFix.img ϱ w j).length ≤ m ∧
      m < (pisaFix.img ϱ w j).length + ((ϱ true).length + (ϱ false).length) := by
  classical
  have ex : ∃ j, m < (pisaFix.img ϱ w (j + 1)).length :=
    ⟨m, by have := le_img_length ha hb w (m + 1); omega⟩
  refine ⟨Nat.find ex, ?_, ?_⟩
  · rcases h : Nat.find ex with _ | i
    · simp [pisaFix.img_zero]
    · have := Nat.find_min ex (m := i) (by omega)
      omega
  · have h := Nat.find_spec ex
    rw [pisaFix.img_succ, List.length_append] at h
    have : (ϱ (w (Nat.find ex))).length ≤ (ϱ true).length + (ϱ false).length := by
      cases w (Nat.find ex) <;> simp
    omega

open Filter Topology in
/-- Abstract decay: a sequence `f` that loses a factor `μ` per step while a comparable weight
`g` gains a factor `c > |μ|` is `o(m)`. -/
private theorem decay {f g : ℕ → ℝ} {μ c E a b G : ℝ} (hc : 0 < c) (hμ : |μ| < c)
    (_hE : 0 ≤ E) (ha : 0 < a) (hG : 0 ≤ G)
    (hstep : ∀ m, ∃ j, |f m - μ * f j| ≤ E ∧ c * g j ≤ g m)
    (hgj : ∀ j, a * j ≤ g j) (hgm : ∀ m, g m ≤ b * m) (hfj : ∀ j, |f j| ≤ G * j) :
    Tendsto (fun m : ℕ => f m / m) atTop (𝓝 0) := by
  have iter : ∀ k m, ∃ j, |f m - μ ^ k * f j| ≤ E * ∑ i ∈ Finset.range k, |μ| ^ i ∧
      c ^ k * g j ≤ g m := by
    intro k
    induction k with
    | zero => intro m; exact ⟨m, by simp, by simp⟩
    | succ k ih =>
      intro m
      obtain ⟨j, hj1, hj2⟩ := ih m
      obtain ⟨j', hj1', hj2'⟩ := hstep j
      refine ⟨j', ?_, ?_⟩
      · have e : f m - μ ^ (k + 1) * f j' = (f m - μ ^ k * f j) + μ ^ k * (f j - μ * f j') := by
          ring
        rw [e, Finset.sum_range_succ, mul_add]
        refine (abs_add_le _ _).trans (add_le_add hj1 ?_)
        rw [abs_mul, abs_pow, mul_comm E]
        exact mul_le_mul_of_nonneg_left hj1' (by positivity)
      · rw [pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hj2' (by positivity)).trans hj2
  have hb : 0 ≤ b := by
    have h1 := hgj 1; have h2 := hgm 1; simp at h1 h2; linarith
  have bound : ∀ k m, |f m| ≤ E * (∑ i ∈ Finset.range k, |μ| ^ i) +
      G * b / a * (|μ| / c) ^ k * m := by
    intro k m
    obtain ⟨j, hj1, hj2⟩ := iter k m
    have hck : 0 < c ^ k := pow_pos hc k
    have hj : (j : ℝ) ≤ b * m / (a * c ^ k) := by
      rw [le_div_iff₀ (by positivity)]
      have := hgj j
      have := hgm m
      have : c ^ k * (a * j) ≤ c ^ k * g j := mul_le_mul_of_nonneg_left (hgj j) hck.le
      nlinarith
    have hfj' : |μ ^ k * f j| ≤ G * b / a * (|μ| / c) ^ k * m := by
      rw [abs_mul, abs_pow]
      calc |μ| ^ k * |f j| ≤ |μ| ^ k * (G * j) :=
            mul_le_mul_of_nonneg_left (hfj j) (by positivity)
        _ ≤ |μ| ^ k * (G * (b * m / (a * c ^ k))) := by gcongr
        _ = G * b / a * (|μ| / c) ^ k * m := by
            rw [div_pow]; field_simp
    have := abs_sub_abs_le_abs_sub (f m) (μ ^ k * f j)
    have := abs_le.1 hj1
    linarith [abs_sub_abs_le_abs_sub (f m) (μ ^ k * f j)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hρk : Tendsto (fun k : ℕ => G * b / a * (|μ| / c) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hc).2 hμ)).const_mul (G * b / a)
  obtain ⟨k, hk⟩ := (hρk.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (E * ∑ i ∈ Finset.range k, |μ| ^ i) / ε)
  refine ⟨N + 1, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hNm : (N : ℝ) + 1 ≤ m := by exact_mod_cast hm
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hm0, div_lt_iff₀ hm0]
  have hb' := bound k m
  have hT : E * ∑ i ∈ Finset.range k, |μ| ^ i < ε / 2 * m := by
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  have : G * b / a * (|μ| / c) ^ k * m ≤ ε / 2 * m :=
    mul_le_mul_of_nonneg_right hk.le hm0.le
  linarith

/-- The discrepancy `|w[0,m)|_a - u |w[0,m)|_b`. -/
private noncomputable def disc (u : ℝ) (w : ℕ → Bool) (m : ℕ) : ℝ :=
  (letterCount w true m : ℝ) - u * letterCount w false m

/-- The weight `R u |w[0,m)|_a + Q |w[0,m)|_b`. -/
private noncomputable def wt (R Q u : ℝ) (w : ℕ → Bool) (m : ℕ) : ℝ :=
  R * u * letterCount w true m + Q * letterCount w false m

private theorem countAB (w : ℕ → Bool) (m : ℕ) :
    (letterCount w true m : ℝ) + letterCount w false m = m := by
  have := letterCount_true_add_false w m
  exact_mod_cast this

/-- One substitution step for the discrepancy and the weight. -/
private theorem step_word {ϱ : Bool → List Bool} {u c : ℝ} (hu : 0 < u)
    (ha : ϱ true ≠ []) (hb : ϱ false ≠ [])
    (h1 : ((ϱ true).count true : ℝ) * u + (ϱ false).count true = c * u)
    (h2 : ((ϱ true).count false : ℝ) * u + (ϱ false).count false = c)
    {w : ℕ → Bool} (hfix : IsSubstitutionImage ϱ w w) (m : ℕ) :
    ∃ j, |disc u w m - ((ϱ true).count true + (ϱ false).count false - c) * disc u w j| ≤
        (1 + u) * ((ϱ true).length + (ϱ false).length : ℕ) ∧
      c * wt ((ϱ true).count false) ((ϱ false).count true) u w j ≤
        wt ((ϱ true).count false) ((ϱ false).count true) u w m := by
  have hcount : ∀ j α, letterCount w α (pisaFix.img ϱ w j).length =
      (pisaFix.img ϱ w j).count α :=
    fun j α => letterCount_list _ (fun i hi => hfix.2 j i hi) α
  obtain ⟨j, hL, hLK⟩ := cut ha hb w m
  have hAL := hcount j true
  have hBL := hcount j false
  rw [count_img] at hAL hBL
  have hdA := letterCount_mono w true hL
  have hdB := letterCount_mono w false hL
  have hsum := countAB w m
  have hsumL := countAB w (pisaFix.img ϱ w j).length
  have hmL : (m : ℝ) < (pisaFix.img ϱ w j).length +
      ((ϱ true).length + (ϱ false).length : ℕ) := by exact_mod_cast hLK
  generalize (pisaFix.img ϱ w j).length = L at *
  have hAL' : (letterCount w true L : ℝ) = letterCount w true j * ((ϱ true).count true : ℝ) +
      letterCount w false j * ((ϱ false).count true : ℝ) := by exact_mod_cast hAL
  have hBL' : (letterCount w false L : ℝ) = letterCount w true j * ((ϱ true).count false : ℝ) +
      letterCount w false j * ((ϱ false).count false : ℝ) := by exact_mod_cast hBL
  have hdA' : (letterCount w true L : ℝ) ≤ letterCount w true m := by exact_mod_cast hdA
  have hdB' : (letterCount w false L : ℝ) ≤ letterCount w false m := by exact_mod_cast hdB
  have hR0 : (0 : ℝ) ≤ (ϱ true).count false := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ (ϱ false).count true := Nat.cast_nonneg _
  clear hAL hBL hdA hdB hLK hL hcount
  simp only [disc, wt]
  refine ⟨j, ?_, ?_⟩
  · have hfL : (letterCount w true L : ℝ) - u * letterCount w false L =
        ((ϱ true).count true + (ϱ false).count false - c) *
          ((letterCount w true j : ℝ) - u * letterCount w false j) := by
      rw [hAL', hBL']
      linear_combination (letterCount w false j : ℝ) * h1 - (letterCount w true j : ℝ) * h2
    rw [← hfL, abs_le]
    have hK : (0 : ℝ) ≤ ((ϱ true).length + (ϱ false).length : ℕ) := Nat.cast_nonneg _
    have hdAm : (letterCount w true m : ℝ) - letterCount w true L ≤
        ((ϱ true).length + (ϱ false).length : ℕ) := by linarith
    have hdBm : (letterCount w false m : ℝ) - letterCount w false L ≤
        ((ϱ true).length + (ϱ false).length : ℕ) := by linarith
    have h3 := mul_le_mul_of_nonneg_left hdBm hu.le
    have h4 := mul_nonneg hu.le (sub_nonneg.2 hdB')
    constructor <;> nlinarith
  · have hgL : (ϱ true).count false * u * (letterCount w true L : ℝ) +
        (ϱ false).count true * letterCount w false L =
        c * ((ϱ true).count false * u * letterCount w true j +
          (ϱ false).count true * letterCount w false j) := by
      rw [hAL', hBL']
      linear_combination ((ϱ true).count false * (letterCount w true j : ℝ)) * h1 +
        ((ϱ false).count true * (letterCount w false j : ℝ)) * h2
    rw [← hgL]
    nlinarith [mul_nonneg (mul_nonneg hR0 hu.le) (sub_nonneg.2 hdA'),
      mul_nonneg hQ0 (sub_nonneg.2 hdB')]

open Filter Topology in
/-- **Frequency of `a` in a fixed point of a primitive substitution** (core of Lemma 32). With
`D(v) = |v|_a - u |v|_b` one has `D(ϱ v) = μ D(v)` for `μ = tr M - c`, and `|μ| < c`; the
weight `G(v) = R u |v|_a + Q |v|_b` satisfies `G(ϱ v) = c G(v)`. -/
private theorem freq_true {ϱ : Bool → List Bool} {u c : ℝ} (hu : 0 < u)
    (hq : 1 ≤ (ϱ false).count true) (hr : 1 ≤ (ϱ true).count false)
    (htr : 1 ≤ (ϱ true).count true + (ϱ false).count false)
    (h1 : ((ϱ true).count true : ℝ) * u + (ϱ false).count true = c * u)
    (h2 : ((ϱ true).count false : ℝ) * u + (ϱ false).count false = c)
    {w : ℕ → Bool} (hfix : IsSubstitutionImage ϱ w w) :
    Tendsto (fun n : ℕ => (letterCount w true n : ℝ) / n) atTop (𝓝 (u / (u + 1))) := by
  have ha : ϱ true ≠ [] := fun h => by simp [h] at hr
  have hb : ϱ false ≠ [] := fun h => by simp [h] at hq
  have hQ1 : (1 : ℝ) ≤ (ϱ false).count true := by exact_mod_cast hq
  have hR1 : (1 : ℝ) ≤ (ϱ true).count false := by exact_mod_cast hr
  have hPS : (1 : ℝ) ≤ (ϱ true).count true + (ϱ false).count false := by exact_mod_cast htr
  have hP0 : (0 : ℝ) ≤ (ϱ true).count true := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ (ϱ false).count false := Nat.cast_nonneg _
  have hc : 0 < c := by nlinarith
  have hμ : |((ϱ true).count true + (ϱ false).count false - c : ℝ)| < c := by
    rw [abs_lt]
    constructor
    · linarith
    · have e : u * (c - ((ϱ true).count true + (ϱ false).count false - c)) =
          (ϱ false).count true + (ϱ true).count false * u * u := by
        linear_combination (-1 : ℝ) * h1 - u * h2
      have : 0 < u * (c - ((ϱ true).count true + (ϱ false).count false - c)) := by
        rw [e]; positivity
      have := (mul_pos_iff_of_pos_left hu).1 this
      linarith
  have hgmin : 0 < min (((ϱ true).count false : ℝ) * u) ((ϱ false).count true) :=
    lt_min (by nlinarith) (by linarith)
  have hf0 := decay (f := disc u w) (g := wt ((ϱ true).count false) ((ϱ false).count true) u w)
    (E := (1 + u) * ((ϱ true).length + (ϱ false).length : ℕ))
    (b := ((ϱ true).count false : ℝ) * u + (ϱ false).count true) (G := 1 + u)
    hc hμ (by positivity) hgmin (by positivity) (step_word hu ha hb h1 h2 hfix)
    (fun j => by
      have e := countAB w j
      have h1' := min_le_left (((ϱ true).count false : ℝ) * u) ((ϱ false).count true)
      have h2' := min_le_right (((ϱ true).count false : ℝ) * u) ((ϱ false).count true)
      have hA : (0 : ℝ) ≤ letterCount w true j := Nat.cast_nonneg _
      have hB : (0 : ℝ) ≤ letterCount w false j := Nat.cast_nonneg _
      simp only [wt]
      rw [← e]
      nlinarith)
    (fun m => by
      have e := countAB w m
      have hA : (0 : ℝ) ≤ letterCount w true m := Nat.cast_nonneg _
      have hB : (0 : ℝ) ≤ letterCount w false m := Nat.cast_nonneg _
      have hRu : 0 ≤ ((ϱ true).count false : ℝ) * u := by positivity
      simp only [wt]
      rw [← e]
      nlinarith)
    (fun j => by
      have e := countAB w j
      have hA : (0 : ℝ) ≤ letterCount w true j := Nat.cast_nonneg _
      have hB : (0 : ℝ) ≤ letterCount w false j := Nat.cast_nonneg _
      simp only [disc]
      rw [← e, abs_le]
      constructor <;> nlinarith)
  have hmain := (hf0.add_const u).div_const (1 + u)
  rw [zero_add, add_comm 1 u] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have := countAB w m
  simp only [disc]
  field_simp
  linear_combination (-u) * this

/-- The entry equations of `M (x, y)ᵀ = c (x, y)ᵀ`. -/
private theorem eig_iff (ϱ : Bool → List Bool) (x y c : ℝ) :
    ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![x, y] =
        c • ![x, y] ↔
      ((ϱ true).count true : ℝ) * x + (ϱ false).count true * y = c * x ∧
      ((ϱ true).count false : ℝ) * x + (ϱ false).count false * y = c * y := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith

open Filter Topology in
/-- The five limits of Lemma 32. -/
private theorem mean_values {ϱ : Bool → List Bool}
    (hq : 1 ≤ (ϱ false).count true) (hr : 1 ≤ (ϱ true).count false)
    (htr : 1 ≤ (ϱ true).count true + (ϱ false).count false) {u c : ℝ} (hu : 0 < u)
    (h1 : ((ϱ true).count true : ℝ) * u + (ϱ false).count true = c * u)
    (h2 : ((ϱ true).count false : ℝ) * u + (ϱ false).count false = c)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (hfix : IsSubstitutionImage ϱ w w) :
    Tendsto (fun n : ℕ => (letterCount w true n : ℝ) / n) atTop (𝓝 (u / (u + 1))) ∧
      Tendsto (fun n : ℕ => (letterCount w false n : ℝ) / n) atTop (𝓝 (1 / (u + 1))) ∧
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 + 1 / u)) ∧
      Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (u + 1)) ∧
      Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (u - 1 / u)) := by
  have hA := freq_true hu hq hr htr h1 h2 hfix
  have hd0 : 0 < 1 / (u + 1) := by positivity
  have hd1 : 1 / (u + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have tf := letter_frequency_tfae hw hd0 hd1
  have e1 : 1 - 1 / (u + 1) = u / (u + 1) := by field_simp; ring
  rw [e1] at tf
  have hB := (tf.out 2 1).1 hA
  have hpb := (tf.out 2 3).1 hA
  have hpa := (tf.out 2 4).1 hA
  have e2 : 1 / (1 / (u + 1)) = u + 1 := by field_simp
  have e3 : 1 / (u / (u + 1)) = 1 + 1 / u := by field_simp
  rw [e2] at hpb
  rw [e3] at hpa
  refine ⟨hA, hB, hpa, hpb, ?_⟩
  have := hpb.sub hpa
  have e4 : u + 1 - (1 + 1 / u) = u - 1 / u := by ring
  rw [e4] at this
  refine this.congr fun n => ?_
  simp only [relativePosition, Int.cast_sub, Int.cast_natCast, sub_div]

/-- A primitive matrix has a positive eigenvector `(u, 1)`. -/
private theorem pos_eig {ϱ : Bool → List Bool} (hq : 1 ≤ (ϱ false).count true)
    (hr : 1 ≤ (ϱ true).count false) :
    ∃ u c : ℝ, 0 < u ∧ ((ϱ true).count true : ℝ) * u + (ϱ false).count true = c * u ∧
      ((ϱ true).count false : ℝ) * u + (ϱ false).count false = c := by
  have hQ : (1 : ℝ) ≤ (ϱ false).count true := by exact_mod_cast hq
  have hR : (1 : ℝ) ≤ (ϱ true).count false := by exact_mod_cast hr
  generalize ((ϱ true).count true : ℝ) = P at *
  generalize ((ϱ false).count true : ℝ) = Q at *
  generalize ((ϱ true).count false : ℝ) = R at *
  generalize ((ϱ false).count false : ℝ) = S at *
  set D := (P - S) ^ 2 + 4 * Q * R with hD
  have hD0 : 0 ≤ D := by positivity
  have hsq := Real.sq_sqrt hD0
  have hlt : S - P < Real.sqrt D := by
    have : |S - P| < Real.sqrt D := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [hD]; nlinarith)
    exact lt_of_le_of_lt (le_abs_self _) this
  refine ⟨((P - S) + Real.sqrt D) / (2 * R), R * (((P - S) + Real.sqrt D) / (2 * R)) + S,
    div_pos (by linarith) (by linarith), ?_, rfl⟩
  field_simp
  nlinarith [hsq]

open Filter Topology in
/-- Under primitivity the relative position grows like `u₀ - 1/u₀` for the positive eigenvector
`(u₀, 1)`, and any positive eigenvector `(x, 1)` has `x = u₀`. -/
private theorem rel_lim {ϱ : Bool → List Bool} (hprim : ∃ p, ∀ i j, 0 <
    ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
    (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (hfix : IsSubstitutionImage ϱ w w) :
    ∃ u c : ℝ, 0 < u ∧ ((ϱ true).count true : ℝ) * u + (ϱ false).count true = c * u ∧
      ((ϱ true).count false : ℝ) * u + (ϱ false).count false = c ∧
      Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (u - 1 / u)) ∧
      ∀ x c' : ℝ, 0 < x → ((ϱ true).count true : ℝ) * x + (ϱ false).count true = c' * x →
        ((ϱ true).count false : ℝ) * x + (ϱ false).count false = c' → x = u := by
  obtain ⟨hq, hr, htr⟩ := primitive_counts hprim
  obtain ⟨u, c, hu, h1, h2⟩ := pos_eig hq hr
  have hm := mean_values hq hr htr hu h1 h2 hw hfix
  refine ⟨u, c, hu, h1, h2, hm.2.2.2.2, fun x c' hx h1' h2' => ?_⟩
  have hm' := mean_values hq hr htr hx h1' h2' hw hfix
  have := tendsto_nhds_unique hm'.2.2.2.1 hm.2.2.2.1
  linarith

/-- `u - 1/u` is injective on positive reals. -/
private theorem sub_inv_inj {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u - 1 / u = v - 1 / v) :
    u = v := by
  field_simp at h
  have : (u - v) * (u * v + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · nlinarith [mul_pos hu hv]

/-- `√(k² + 4)` is irrational for `k ≥ 1`. -/
private theorem irrational_sqrt_k {k : ℕ} (hk : 1 ≤ k) : Irrational (Real.sqrt (k ^ 2 + 4)) := by
  have : ¬ IsSquare (k ^ 2 + 4) := by
    rintro ⟨r, hr⟩
    have h1 : k < r := by nlinarith
    have h2 : r < k + 2 := by nlinarith
    have h3 : r = k + 1 := by omega
    subst h3
    ring_nf at hr
    omega
  have h := irrational_sqrt_natCast_iff.2 this
  push_cast at h
  exact h

/-- If `x + y τ = 0` with integers `x, y` and `τ = (k + √(k²+4))/2`, then `x = y = 0`. -/
private theorem int_lin_tau {k : ℕ} (hk : 1 ≤ k) {x y : ℤ}
    (h : (x : ℝ) + y * ((k + Real.sqrt (k ^ 2 + 4)) / 2) = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hy
    have hirr := ((irrational_sqrt_k hk).intCast_mul hy).intCast_add (y * k + 2 * x)
    apply hirr.ne_zero
    push_cast
    linear_combination 2 * h
  subst hy
  simpa using h

/-- A fixed point of a substitution with `b ∈ ϱ(a)` and `a ∈ ϱ(b)` has both letters infinitely
often. -/
private theorem bothInf {ϱ : Bool → List Bool} (hq : 1 ≤ (ϱ false).count true)
    (hr : 1 ≤ (ϱ true).count false) {w : ℕ → Bool} (hfix : IsSubstitutionImage ϱ w w) :
    BothLettersInfinite w := by
  have ha : ϱ true ≠ [] := fun h => by simp [h] at hr
  have hb : ϱ false ≠ [] := fun h => by simp [h] at hq
  have key : ∀ j, ∃ i, j ≤ i ∧ w i = !(w j) := by
    intro j
    have hmem : (!(w j)) ∈ ϱ (w j) := by
      cases h : w j
      · exact List.count_pos_iff.1 hq
      · exact List.count_pos_iff.1 hr
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    refine ⟨(pisaFix.img ϱ w j).length + i, ?_, ?_⟩
    · have := le_img_length ha hb w j; omega
    · rw [pisaFix.apply_length_add hfix j hi, List.getD_eq_getElem _ _ hi, hget]
  have all : ∀ α N, ∃ i, N < i ∧ w i = α := by
    intro α N
    obtain ⟨i, hi, hwi⟩ := key (N + 1)
    by_cases h : w (N + 1) = α
    · exact ⟨N + 1, by omega, h⟩
    · refine ⟨i, by omega, ?_⟩
      rw [hwi]
      cases α <;> cases hw : w (N + 1) <;> simp_all
  exact ⟨Set.infinite_of_forall_exists_gt fun N => by
      obtain ⟨i, h1, h2⟩ := all true N; exact ⟨i, h2, h1⟩,
    Set.infinite_of_forall_exists_gt fun N => by
      obtain ⟨i, h1, h2⟩ := all false N; exact ⟨i, h2, h1⟩⟩

end perronFrob

end relativePositionBinaryWordsClosed

open relativePositionBinaryWordsClosed

@[expose] public section

open Filter Topology in
/-- **Letter frequencies and mean positions of primitive fixed points.** Let $\varrho$ be a
substitution on the letters $a, b$ with substitution matrix $M$, where $M_{11} = |\varrho(a)|_a$,
$M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and $M_{22} = |\varrho(b)|_b$ ($|v|_x$ is
the number of letters $x$ in $v$). Suppose $\varrho$ is primitive (some power of $M$ has all
entries positive), and let $u > 0$ and $\lambda$ be real numbers with
$M (u, 1)^T = \lambda (u, 1)^T$. Let $w$ be a one-sided fixed point of $\varrho$ (so
$\varrho(w) = w$) in which both letters occur infinitely often. Let $N_a(n)$ and $N_b(n)$ be the
numbers of letters $a$ and $b$ among the first $n$ letters of $w$, let $p_a(n)$ and $p_b(n)$ be
the positions of the $n$-th $a$ and the $n$-th $b$ in $w$, and let $r(n) = p_b(n) - p_a(n)$.
Then, as $n \to \infty$, $N_a(n)/n \to u/(u + 1)$, $N_b(n)/n \to 1/(u + 1)$,
$p_a(n)/n \to 1 + 1/u$, $p_b(n)/n \to u + 1$ and $r(n)/n \to u - 1/u$, and each of these five
limits lies in the subfield $\mathbb{Q}(\lambda)$ of $\mathbb{R}$.

A positive eigenvector of a primitive matrix belongs to its Perron–Frobenius eigenvalue, so
$(u, 1)^T$ is a right Perron–Frobenius eigenvector of $M$ and $\lambda$ is its eigenvalue.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 32
(`jis-2025-25.1.5-lem-32`). -/
public theorem primitive_fixed_point_mean_values (ϱ : Bool → List Bool) (hprim : ∃ p, ∀ i j,
    0 < ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
    (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {u c : ℝ} (hu : 0 < u)
        (heig : ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![u, 1] =
        c • ![u, 1])
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (hfix : IsSubstitutionImage ϱ w w) :
    Tendsto (fun n : ℕ => (letterCount w true n : ℝ) / n) atTop (𝓝 (u / (u + 1))) ∧
      Tendsto (fun n : ℕ => (letterCount w false n : ℝ) / n) atTop (𝓝 (1 / (u + 1))) ∧
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 + 1 / u)) ∧
      Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (u + 1)) ∧
      Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (u - 1 / u)) ∧
      ∀ x ∈ ({u / (u + 1), 1 / (u + 1), 1 + 1 / u, u + 1, u - 1 / u} : Set ℝ),
        x ∈ IntermediateField.adjoin ℚ {c} := by
  obtain ⟨hq, hr, htr⟩ := perronFrob.primitive_counts hprim
  obtain ⟨h1, h2⟩ := (perronFrob.eig_iff ϱ u 1 c).1 heig
  simp only [mul_one] at h1 h2
  obtain ⟨hA, hB, hpa, hpb, hr'⟩ := perronFrob.mean_values hq hr htr hu h1 h2 hw hfix
  refine ⟨hA, hB, hpa, hpb, hr', ?_⟩
  have hcF : c ∈ IntermediateField.adjoin ℚ {c} := IntermediateField.mem_adjoin_simple_self ℚ c
  have hQ1 : (1 : ℝ) ≤ (ϱ false).count true := by exact_mod_cast hq
  have hcP : c - (ϱ true).count true ≠ 0 := by
    intro h0
    have : c = (ϱ true).count true := by linarith
    rw [this] at h1
    linarith
  have hu_eq : u = (ϱ false).count true / (c - (ϱ true).count true) := by
    rw [eq_div_iff hcP]; linarith
  have huF : u ∈ IntermediateField.adjoin ℚ {c} := by
    rw [hu_eq]
    exact div_mem (IntermediateField.natCast_mem _ _)
      (sub_mem hcF (IntermediateField.natCast_mem _ _))
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact div_mem huF (add_mem huF (one_mem _))
  · exact div_mem (one_mem _) (add_mem huF (one_mem _))
  · exact add_mem (one_mem _) (div_mem (one_mem _) huF)
  · exact add_mem huF (one_mem _)
  · exact sub_mem huF (div_mem (one_mem _) huF)

open Filter Topology in
/-- **Relative position asymptotic to $n$ and the golden ratio.** Let $\varrho$ be a substitution
on the letters $a, b$ with substitution matrix $M$, where $M_{11} = |\varrho(a)|_a$,
$M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and $M_{22} = |\varrho(b)|_b$ ($|v|_x$ is
the number of letters $x$ in $v$), and suppose $\varrho$ is primitive (some power of $M$ has all
entries positive). Let $w$ be a one-sided fixed point of $\varrho$ (so $\varrho(w) = w$) in which
both letters occur infinitely often, let $p_a(n)$ and $p_b(n)$ be the positions of the $n$-th $a$
and the $n$-th $b$ in $w$, and let $r(n) = p_b(n) - p_a(n)$. Then $r(n)/n \to 1$ as
$n \to \infty$ if and only if $(\varphi, 1)^T$ is an eigenvector of $M$, where
$\varphi = (1 + \sqrt 5)/2$ is the golden ratio.

Since $(\varphi, 1)^T$ is positive, this is the same as being a right Perron–Frobenius
eigenvector of $M$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 41
(`jis-2025-25.1.5-lem-41`). -/
public theorem primitive_relativePosition_div_tendsto_one_iff (ϱ : Bool → List Bool)
    (hprim : ∃ p, ∀ i j, 0 < ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (hfix : IsSubstitutionImage ϱ w w) :
    Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 1) ↔
      ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
          (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec
          ![Real.goldenRatio, 1] = c • ![Real.goldenRatio, 1] := by
  obtain ⟨u, c, hu, h1, h2, hlim, huniq⟩ := perronFrob.rel_lim hprim hw hfix
  have hφ1 : Real.goldenRatio - 1 / Real.goldenRatio = 1 := by
    rw [one_div, Real.inv_goldenRatio, sub_neg_eq_add, Real.goldenRatio_add_goldenConj]
  constructor
  · intro h
    have e := tendsto_nhds_unique hlim h
    have hφ : u = Real.goldenRatio :=
      perronFrob.sub_inv_inj hu Real.goldenRatio_pos (by rw [e, hφ1])
    subst hφ
    exact ⟨c, (perronFrob.eig_iff ϱ _ 1 c).2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨c', hc'⟩
    obtain ⟨h1', h2'⟩ := (perronFrob.eig_iff ϱ _ 1 c').1 hc'
    simp only [mul_one] at h1' h2'
    have := huniq _ c' Real.goldenRatio_pos h1' h2'
    rw [← this, hφ1] at hlim
    exact hlim

open Filter Topology in
/-- **Primitive substitutions with asymptotically linear relative position.** Let $\varrho$ be a
substitution on the letters $a, b$ with substitution matrix $M$, where $M_{11} = |\varrho(a)|_a$,
$M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and $M_{22} = |\varrho(b)|_b$ ($|v|_x$ is
the number of letters $x$ in $v$). Suppose $\varrho$ is primitive (some power of $M$ has all
entries positive), and let $w$ be a one-sided fixed point of $\varrho$ (so $\varrho(w) = w$) in
which both letters occur infinitely often. Let $p_a(n)$ and $p_b(n)$ be the positions of the
$n$-th $a$ and the $n$-th $b$ in $w$, let $r(n) = p_b(n) - p_a(n)$, let $k \ge 1$ be a natural
number and let $\tau = (k + \sqrt{k^2 + 4})/2$. With all limits taken as $n \to \infty$:
(a) the following are equivalent: $r(n)/n \to k$; $(\tau, 1)^T$ is an eigenvector of $M$;
$M$ has rows $(km + t, m)$ and $(m, t)$ for some natural numbers $m \ge 1$ and $t \ge 0$.
(b) the following are equivalent: $r(n)/n \to -k$; $(1, \tau)^T$ is an eigenvector of $M$;
$M$ has rows $(t, m)$ and $(m, km + t)$ for some natural numbers $m \ge 1$ and $t \ge 0$.
(c) the following are equivalent: $r(n)/n \to 0$; $(1, 1)^T$ is an eigenvector of $M$;
$M_{11} + M_{12} = M_{21} + M_{22}$.

These vectors are positive, so being an eigenvector of the primitive matrix $M$ is the same as
being its right Perron–Frobenius eigenvector.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 67
(`jis-2025-25.1.5-thm-67`). -/
public theorem primitive_asymptotically_linear_classification (ϱ : Bool → List Bool)
    (hprim : ∃ p, ∀ i j, 0 < ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (hfix : IsSubstitutionImage ϱ w w)
    (k : ℕ) (hk : 1 ≤ k) :
    let τ : ℝ := (k + Real.sqrt (k ^ 2 + 4)) / 2
    [Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (k : ℝ)),
        ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![τ,
            1] = c • ![τ, 1],
        ∃ m n : ℕ, 1 ≤ m ∧ (!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) = !![k * m + n, m; m, n]].TFAE ∧
      [Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (-(k : ℝ))),
        ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![1,
            τ] = c • ![1, τ],
        ∃ m n : ℕ, 1 ≤ m ∧ (!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) = !![n, m; m, k * m + n]].TFAE ∧
      [Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 0),
        ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![1,
            1] = c • ![1, 1],
        (!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) 0 0 +
            (!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) 0 1 =
            (!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) 1 0 +
            (!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
            (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) 1 1].TFAE := by
  intro τ
  have hτdef : τ = (k + Real.sqrt (k ^ 2 + 4)) / 2 := rfl
  clear_value τ
  obtain ⟨hq, hr, htr⟩ := perronFrob.primitive_counts hprim
  obtain ⟨u, c, hu, h1, h2, hlim, huniq⟩ := perronFrob.rel_lim hprim hw hfix
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ k ^ 2 + 4 by positivity)
  have hs0 := Real.sqrt_nonneg ((k : ℝ) ^ 2 + 4)
  have hτ2 : τ ^ 2 = k * τ + 1 := by rw [hτdef]; nlinarith [hs]
  have hτpos : 0 < τ := by rw [hτdef]; positivity
  have hτk : τ - 1 / τ = k := by field_simp; nlinarith [hτ2]
  have hτi : 1 / τ - 1 / (1 / τ) = -(k : ℝ) := by rw [one_div_one_div]; linarith
  refine ⟨?_, ?_, ?_⟩
  · tfae_have 1 → 2 := fun h => by
      have e := tendsto_nhds_unique hlim h
      have : u = τ := perronFrob.sub_inv_inj hu hτpos (by rw [e, hτk])
      subst this
      exact ⟨c, (perronFrob.eig_iff ϱ _ 1 c).2 ⟨by linarith, by linarith⟩⟩
    tfae_have 2 → 1 := fun ⟨c', hc'⟩ => by
      obtain ⟨h1', h2'⟩ := (perronFrob.eig_iff ϱ _ 1 c').1 hc'
      simp only [mul_one] at h1' h2'
      have := huniq _ c' hτpos h1' h2'
      rw [← this, hτk] at hlim
      exact hlim
    tfae_have 2 → 3 := fun ⟨c', hc'⟩ => by
      obtain ⟨h1', h2'⟩ := (perronFrob.eig_iff ϱ _ 1 c').1 hc'
      simp only [mul_one] at h1' h2'
      obtain ⟨hx, hy⟩ := perronFrob.int_lin_tau hk
        (x := ((ϱ false).count true : ℤ) - (ϱ true).count false)
        (y := ((ϱ true).count true : ℤ) - (ϱ true).count false * k - (ϱ false).count false)
        (by push_cast; rw [← hτdef]; linear_combination h1' - τ * h2' +
          ((ϱ true).count false : ℝ) * hτ2)
      refine ⟨(ϱ true).count false, (ϱ false).count false, hr, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> lia
    tfae_have 3 → 2 := fun ⟨m, n, _, hM⟩ => by
      have e00 : (ϱ true).count true = k * m + n := congrFun (congrFun hM 0) 0
      have e01 : (ϱ false).count true = m := congrFun (congrFun hM 0) 1
      have e10 : (ϱ true).count false = m := congrFun (congrFun hM 1) 0
      have e11 : (ϱ false).count false = n := congrFun (congrFun hM 1) 1
      refine ⟨m * τ + n, (perronFrob.eig_iff ϱ _ 1 _).2 ⟨?_, ?_⟩⟩
      · rw [e00, e01]; push_cast; linear_combination (-(m : ℝ)) * hτ2
      · rw [e10, e11]; ring
    tfae_finish
  · tfae_have 1 → 2 := fun h => by
      have e := tendsto_nhds_unique hlim h
      have : u = 1 / τ := perronFrob.sub_inv_inj hu (by positivity) (by rw [e, hτi])
      subst this
      refine ⟨c, (perronFrob.eig_iff ϱ _ _ c).2 ⟨?_, ?_⟩⟩
      · field_simp at h1; linarith
      · field_simp at h2; linarith
    tfae_have 2 → 1 := fun ⟨c', hc'⟩ => by
      obtain ⟨h1', h2'⟩ := (perronFrob.eig_iff ϱ _ _ c').1 hc'
      have := huniq (1 / τ) c' (by positivity) (by field_simp; linarith)
        (by field_simp; linarith)
      rw [← this, hτi] at hlim
      exact hlim
    tfae_have 2 → 3 := fun ⟨c', hc'⟩ => by
      obtain ⟨h1', h2'⟩ := (perronFrob.eig_iff ϱ _ _ c').1 hc'
      obtain ⟨hx, hy⟩ := perronFrob.int_lin_tau hk
        (x := ((ϱ true).count false : ℤ) - (ϱ false).count true)
        (y := ((ϱ false).count false : ℤ) - (ϱ true).count true - (ϱ false).count true * k)
        (by push_cast; rw [← hτdef]; linear_combination h2' - τ * h1' +
          ((ϱ false).count true : ℝ) * hτ2)
      refine ⟨(ϱ false).count true, (ϱ true).count true, hq, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> lia
    tfae_have 3 → 2 := fun ⟨m, n, _, hM⟩ => by
      have e00 : (ϱ true).count true = n := congrFun (congrFun hM 0) 0
      have e01 : (ϱ false).count true = m := congrFun (congrFun hM 0) 1
      have e10 : (ϱ true).count false = m := congrFun (congrFun hM 1) 0
      have e11 : (ϱ false).count false = k * m + n := congrFun (congrFun hM 1) 1
      refine ⟨m * τ + n, (perronFrob.eig_iff ϱ _ _ _).2 ⟨?_, ?_⟩⟩
      · rw [e00, e01]; ring
      · rw [e10, e11]; push_cast; linear_combination (-(m : ℝ)) * hτ2
    tfae_finish
  · tfae_have 1 → 2 := fun h => by
      have e := tendsto_nhds_unique hlim h
      have : u = 1 := perronFrob.sub_inv_inj hu one_pos (by rw [e]; norm_num)
      subst this
      exact ⟨c, (perronFrob.eig_iff ϱ _ _ c).2 ⟨by linarith, by linarith⟩⟩
    tfae_have 2 → 1 := fun ⟨c', hc'⟩ => by
      obtain ⟨h1', h2'⟩ := (perronFrob.eig_iff ϱ _ _ c').1 hc'
      simp only [mul_one] at h1' h2'
      have := huniq 1 c' one_pos (by linarith) (by linarith)
      rw [← this] at hlim
      simpa using hlim
    tfae_have 2 → 3 := fun ⟨c', hc'⟩ => by
      obtain ⟨h1', h2'⟩ := (perronFrob.eig_iff ϱ _ _ c').1 hc'
      simp only [mul_one] at h1' h2'
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      exact_mod_cast (h1'.trans h2'.symm)
    tfae_have 3 → 2 := fun h => by
      simp at h
      refine ⟨(ϱ true).count true + (ϱ false).count true, (perronFrob.eig_iff ϱ _ _ _).2 ⟨?_, ?_⟩⟩
      · ring
      · have : ((ϱ true).count false : ℝ) + (ϱ false).count false =
            (ϱ true).count true + (ϱ false).count true := by exact_mod_cast h.symm
        linarith
    tfae_finish

open Filter Topology in
/-- **Frequency and position criteria for an eigenvector of a primitive substitution.** Let
$j \ge 1$ and $m \ge 1$ be natural numbers with $m \ne j + 1$, and let
$\tau = (j + \sqrt{j^2 + 4m})/2$. Let
$\varrho$ be a substitution on the letters $a, b$ with substitution matrix $M$, where
$M_{11} = |\varrho(a)|_a$, $M_{12} = |\varrho(b)|_a$, $M_{21} = |\varrho(a)|_b$ and
$M_{22} = |\varrho(b)|_b$ ($|v|_x$ is the number of letters $x$ in $v$). Suppose $\varrho$ is
primitive (some power of $M$ has all entries positive), and let $w$ be a one-sided fixed point
of $\varrho$ (so $\varrho(w) = w$). Let $N_a(n)$ and $N_b(n)$ be the numbers of letters $a$ and
$b$ among the first $n$ letters of $w$, let $p_a(n)$ and $p_b(n)$ be the positions (counted from
$0$) of the $n$-th $a$ and the $n$-th $b$ in $w$, and let $r(n) = p_b(n) - p_a(n)$. Then the
following are equivalent, all limits taken as $n \to \infty$:
(i) $N_a(n)/n \to (\tau - m)/(j + 1 - m)$;
(ii) $N_b(n)/n \to (j + 1 - \tau)/(j + 1 - m)$;
(iii) $p_a(n)/n \to 1 + (\tau - j)/m$;
(iv) $p_b(n)/n \to \tau + 1$;
(v) $r(n)/n \to ((m - 1)\tau + j)/m$;
(vi) $p_a(n)/n$ converges to some real number $q$ and $r(n)/n \to (m - 1)q + j + 1 - m$;
(vii) $(\tau, 1)^T$ is an eigenvector of $M$.

The hypothesis $m \ne j + 1$ is added to the paper's statement: for $m = j + 1$ one has
$\tau = j + 1 = m$, so (i) and (ii) read $0/0$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Proposition 62
(`jis-2025-25.1.5-prop-62`). -/
public theorem pisa_frequency_tfae (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) (hjm : m ≠ j + 1)
    (ϱ : Bool → List Bool) (hprim : ∃ p, ∀ i j, 0 <
        ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
        (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ) ^ p) i j)
    {w : ℕ → Bool} (hfix : IsSubstitutionImage ϱ w w) :
    let τ : ℝ := (j + Real.sqrt (j ^ 2 + 4 * m)) / 2
    [Tendsto (fun n : ℕ => (letterCount w true n : ℝ) / n) atTop (𝓝 ((τ - m) / (j + 1 - m))),
      Tendsto (fun n : ℕ => (letterCount w false n : ℝ) / n) atTop (𝓝 ((j + 1 - τ) / (j + 1 - m))),
      Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 + (τ - j) / m)),
      Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (τ + 1)),
      Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (((m - 1) * τ + j) / m)),
      ∃ q : ℝ, Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 q) ∧
        Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 ((m - 1) * q + (j + 1 - m))),
      ∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
          (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![τ,
          1] = c • ![τ, 1]].TFAE := by
  intro τ
  have hτdef : τ = (j + Real.sqrt (j ^ 2 + 4 * m)) / 2 := rfl
  clear_value τ
  obtain ⟨hq, hr, htr⟩ := perronFrob.primitive_counts hprim
  have hw := perronFrob.bothInf hq hr hfix
  obtain ⟨u, c, hu, h1, h2, -, huniq⟩ := perronFrob.rel_lim hprim hw hfix
  obtain ⟨hA, hB, hpa, hpb, hrel⟩ := perronFrob.mean_values hq hr htr hu h1 h2 hw hfix
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hjm' : (j : ℝ) + 1 - m ≠ 0 := by
    intro h0
    apply hjm
    have : (m : ℝ) = j + 1 := by linarith
    exact_mod_cast this
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ j ^ 2 + 4 * m by positivity)
  have hs0 := Real.sqrt_nonneg ((j : ℝ) ^ 2 + 4 * m)
  have hτ2 : τ ^ 2 = j * τ + m := by rw [hτdef]; nlinarith [hs]
  have hτpos : 0 < τ := by rw [hτdef]; positivity
  have hτj : (j : ℝ) < τ := by nlinarith
  have hτ1 : τ + 1 ≠ 0 := by linarith
  have root : ∀ x : ℝ, 0 < x → x ^ 2 = j * x + m → x = τ := fun x hx h => by
    have : (x - τ) * (x + τ - j) = 0 := by linear_combination h - hτ2
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  have v1 : (τ - m) / (j + 1 - m) = τ / (τ + 1) := by
    rw [div_eq_div_iff hjm' hτ1]; linear_combination hτ2
  have v2 : (j + 1 - τ) / (j + 1 - m) = 1 / (τ + 1) := by
    rw [div_eq_div_iff hjm' hτ1]; linear_combination -hτ2
  have v3 : 1 + (τ - j) / m = 1 + 1 / τ := by
    congr 1
    rw [div_eq_div_iff (by positivity) hτpos.ne']; linear_combination hτ2
  have v5 : ((m - 1) * τ + j) / m = τ - 1 / τ := by
    field_simp
    linear_combination -hτ2
  have v6 : (m - 1) * (1 + 1 / τ) + (j + 1 - m) = τ - 1 / τ := by
    field_simp
    linear_combination -hτ2
  rw [v1, v2, v3, v5]
  -- everything is equivalent to `u = τ`
  have toU1 : Tendsto (fun n : ℕ => (letterCount w true n : ℝ) / n) atTop (𝓝 (τ / (τ + 1))) →
      u = τ := fun h => by
    have e := tendsto_nhds_unique hA h
    rw [div_eq_div_iff (by linarith) hτ1] at e
    linarith
  have toU2 : Tendsto (fun n : ℕ => (letterCount w false n : ℝ) / n) atTop (𝓝 (1 / (τ + 1))) →
      u = τ := fun h => by
    have e := tendsto_nhds_unique hB h
    rw [div_eq_div_iff (by linarith) hτ1] at e
    linarith
  have toU3 : Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 (1 + 1 / τ)) →
      u = τ := fun h => by
    have e := tendsto_nhds_unique hpa h
    have e' : 1 / u = 1 / τ := by linarith
    rw [div_eq_div_iff hu.ne' hτpos.ne'] at e'
    linarith
  have toU4 : Tendsto (fun n : ℕ => (letterPosition w false n : ℝ) / n) atTop (𝓝 (τ + 1)) →
      u = τ := fun h => by
    have e := tendsto_nhds_unique hpb h
    linarith
  have toU5 : Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop (𝓝 (τ - 1 / τ)) →
      u = τ := fun h => perronFrob.sub_inv_inj hu hτpos (tendsto_nhds_unique hrel h)
  have toU6 : (∃ q : ℝ, Tendsto (fun n : ℕ => (letterPosition w true n : ℝ) / n) atTop (𝓝 q) ∧
      Tendsto (fun n : ℕ => (relativePosition w n : ℝ) / n) atTop
        (𝓝 ((m - 1) * q + (j + 1 - m)))) → u = τ := fun ⟨q, hq1, hq2⟩ => by
    have eq := tendsto_nhds_unique hpa hq1
    have er := tendsto_nhds_unique hrel hq2
    rw [← eq] at er
    refine root u hu ?_
    field_simp at er
    linear_combination er
  have toU7 : (∃ c : ℝ, ((!![(ϱ true).count true, (ϱ false).count true; (ϱ true).count false,
      (ϱ false).count false] : Matrix (Fin 2) (Fin 2) ℕ).map (Nat.cast : ℕ → ℝ)).mulVec ![τ,
      1] = c • ![τ, 1]) → u = τ := fun ⟨c', hc'⟩ => by
    obtain ⟨h1', h2'⟩ := (perronFrob.eig_iff ϱ _ 1 c').1 hc'
    simp only [mul_one] at h1' h2'
    exact (huniq τ c' hτpos h1' h2').symm
  tfae_have 1 → 2 := fun h => by have e := toU1 h; subst e; exact hB
  tfae_have 2 → 3 := fun h => by have e := toU2 h; subst e; exact hpa
  tfae_have 3 → 4 := fun h => by have e := toU3 h; subst e; exact hpb
  tfae_have 4 → 5 := fun h => by have e := toU4 h; subst e; exact hrel
  tfae_have 5 → 6 := fun h => by
    have e := toU5 h; subst e; exact ⟨_, hpa, by rw [v6]; exact hrel⟩
  tfae_have 6 → 7 := fun h => by
    have e := toU6 h; subst e
    exact ⟨c, (perronFrob.eig_iff ϱ _ 1 c).2 ⟨by linarith, by linarith⟩⟩
  tfae_have 7 → 1 := fun h => by have e := toU7 h; subst e; exact hA
  tfae_finish

end

end MetaMathlibExt
