/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ReducedComplexities
public import MathlibExt.NumberTheory.TothOddZeta
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paperfolding and Thue–Morse series for odd Riemann zeta values

We prove László Tóth's Lemma 5 (the unweighted `(2 f_n - 1)` paperfolding Dirichlet series at odd
integers `2k + 1 ≥ 3`) and Theorem 2 (the paperfolding and Thue–Morse Dirichlet series for
`ζ(2k + 1) - 2^(2k - 1) |E_{2k}| π^(2k + 1) / (2k)!`), from *Evaluating `ζ(s)` at Odd Positive
Integers Using Automatic Dirichlet Series*, Journal of Integer Sequences 28 (2025), Article 25.4.4.
-/

namespace MetaMathlibExt

open MathlibExt.Analysis.Ramanujan.Part1Ch5.Entry10bEuleriansymmetry
open MathlibExt.Combinatorics.ReducedComplexitiesWanted (paperfoldingSeq)

namespace TothOddZetaSeries

private lemma thueMorse_two_mul (n : ℕ) : thueMorse (2 * n) = thueMorse n := by
  by_cases hn : n = 0
  · subst hn; rfl
  · unfold thueMorse
    have hpos : 0 < 2 * n := by omega
    rw [Nat.digits_def' one_lt_two hpos]
    have hmod : 2 * n % 2 = 0 := by omega
    have hdiv : 2 * n / 2 = n := by omega
    rw [hmod, hdiv, List.count_cons_of_ne (by decide)]

private lemma thueMorse_two_mul_add_one (n : ℕ) : thueMorse (2 * n + 1) = !(thueMorse n) := by
  unfold thueMorse
  have hpos : 0 < 2 * n + 1 := by omega
  rw [Nat.digits_def' one_lt_two hpos]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv, List.count_cons_self]
  rcases Nat.mod_two_eq_zero_or_one ((Nat.digits 2 n).count 1) with h | h
  · simp [Nat.add_mod, h]
  · simp [Nat.add_mod, h]

private lemma thueMorse_toNat_two_mul (n : ℕ) :
    ((thueMorse (2 * n)).toNat : ℝ) = ((thueMorse n).toNat : ℝ) := by
  rw [thueMorse_two_mul]

private lemma thueMorse_toNat_two_mul_add_one (n : ℕ) :
    ((thueMorse (2 * n + 1)).toNat : ℝ) = 1 - ((thueMorse n).toNat : ℝ) := by
  rw [thueMorse_two_mul_add_one]
  cases thueMorse n <;> norm_num

private lemma summable_one_div_succ_pow {s : ℕ} (hs : 1 < s) :
    Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s) :=
  (Real.summable_one_div_nat_pow.mpr hs).comp_injective
    (i := fun n : ℕ => n + 1) (by intro a b h; dsimp at h; omega)

private lemma summable_bool_div_succ_pow {s : ℕ} (hs : 1 < s) (f : ℕ → Bool) :
    Summable (fun n : ℕ => ((f n).toNat : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_one_div_succ_pow hs)
  gcongr
  cases f n <;> norm_num

private lemma summable_paperfolding_term {s : ℕ} (hs : 1 < s) :
    Summable (fun n : ℕ =>
      (2 * ((paperfoldingSeq n).toNat : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) ^ s) := by
  refine Summable.of_norm ?_
  refine (summable_one_div_succ_pow hs).congr fun n => ?_
  have hden : 0 < ((n + 1 : ℕ) : ℝ) ^ s := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
  cases paperfoldingSeq n <;> norm_num

private lemma tsum_even_add_odd_split {f : ℕ → ℝ} (hf : Summable f) :
    (∑' m : ℕ, f (2 * m)) + (∑' m : ℕ, f (2 * m + 1)) = ∑' n : ℕ, f n :=
  tsum_even_add_odd
    (hf.comp_injective (i := fun m : ℕ => 2 * m) (by intro a b h; dsimp at h; omega))
    (hf.comp_injective (i := fun m : ℕ => 2 * m + 1) (by intro a b h; dsimp at h; omega))

private lemma tsum_thueMorse_identity {s : ℕ} (hs : 1 < s) :
    ∑' n : ℕ,
      (((2 : ℝ) ^ s)⁻¹ * (((2 : ℝ) ^ s + 1) * ((thueMorse n).toNat : ℝ) +
        ((2 : ℝ) ^ s - 1) * ((thueMorse (n + 1)).toNat : ℝ))) / ((n + 1 : ℕ) : ℝ) ^ s =
    ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s := by
  have hZ : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s) :=
    summable_one_div_succ_pow hs
  have hA : Summable (fun n : ℕ => ((thueMorse n).toNat : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s) :=
    summable_bool_div_succ_pow hs thueMorse
  have hB : Summable (fun n : ℕ => ((thueMorse (n + 1)).toNat : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s) :=
    summable_bool_div_succ_pow hs (fun n => thueMorse (n + 1))
  set Z : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s
  set A : ℝ := ∑' n : ℕ, ((thueMorse n).toNat : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s
  set B : ℝ := ∑' n : ℕ, ((thueMorse (n + 1)).toNat : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s
  set Zodd : ℝ := ∑' m : ℕ, (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ s
  set Aodd : ℝ := ∑' m : ℕ, ((thueMorse m).toNat : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ s
  have hZodd : Summable (fun m : ℕ => (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ s) :=
    hZ.comp_injective (i := fun m : ℕ => 2 * m) (by intro a b h; dsimp at h; omega)
  have hAodd : Summable (fun m : ℕ => ((thueMorse m).toNat : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ s) := by
    refine (hA.comp_injective (i := fun m : ℕ => 2 * m)
      (by intro a b h; dsimp at h; omega)).congr fun m => ?_
    simp only [Function.comp_apply, thueMorse_toNat_two_mul]
  have hpow2 (m : ℕ) : ((2 * m + 1 + 1 : ℕ) : ℝ) ^ s = (2 : ℝ) ^ s * ((m + 1 : ℕ) : ℝ) ^ s := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  have hZsplit : Zodd + ((2 : ℝ) ^ s)⁻¹ * Z = Z := by
    have h := tsum_even_add_odd_split hZ
    have hodd : (∑' m : ℕ, (1 : ℝ) / ((2 * m + 1 + 1 : ℕ) : ℝ) ^ s) = ((2 : ℝ) ^ s)⁻¹ * Z := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [hpow2 m]; field_simp
    rwa [hodd] at h
  have hAsplit : Aodd + ((2 : ℝ) ^ s)⁻¹ * (Z - A) = A := by
    have h := tsum_even_add_odd_split hA
    have hev : (∑' m : ℕ, ((thueMorse (2 * m)).toNat : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ s) = Aodd :=
      tsum_congr fun m => by rw [thueMorse_toNat_two_mul]
    have hodd : (∑' m : ℕ, ((thueMorse (2 * m + 1)).toNat : ℝ) / ((2 * m + 1 + 1 : ℕ) : ℝ) ^ s) =
        ((2 : ℝ) ^ s)⁻¹ * (Z - A) := by
      rw [← hZ.tsum_sub hA, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [thueMorse_toNat_two_mul_add_one, hpow2 m]
      field_simp
    rwa [hev, hodd] at h
  have hBsplit : (Zodd - Aodd) + ((2 : ℝ) ^ s)⁻¹ * B = B := by
    have h := tsum_even_add_odd_split hB
    have hev : (∑' m : ℕ, ((thueMorse (2 * m + 1)).toNat : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ s) =
        Zodd - Aodd := by
      rw [← hZodd.tsum_sub hAodd]
      refine tsum_congr fun m => ?_
      rw [thueMorse_toNat_two_mul_add_one, sub_div]
    have hodd : (∑' m : ℕ,
        ((thueMorse (2 * m + 1 + 1)).toNat : ℝ) / ((2 * m + 1 + 1 : ℕ) : ℝ) ^ s) =
        ((2 : ℝ) ^ s)⁻¹ * B := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, thueMorse_toNat_two_mul,
        Nat.cast_mul, Nat.cast_ofNat, mul_pow]
      field_simp
    rwa [hev, hodd] at h
  have hcomb : ((2 : ℝ) ^ s)⁻¹ * (((2 : ℝ) ^ s + 1) * A + ((2 : ℝ) ^ s - 1) * B) = Z := by
    have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
    have hAB : A + B = Z + ((2 : ℝ) ^ s)⁻¹ * (B - A) := by linarith
    field_simp [h2] at hAB ⊢
    linarith
  have hlhs :
      (∑' n : ℕ, (((2 : ℝ) ^ s)⁻¹ * (((2 : ℝ) ^ s + 1) * ((thueMorse n).toNat : ℝ) +
          ((2 : ℝ) ^ s - 1) * ((thueMorse (n + 1)).toNat : ℝ))) / ((n + 1 : ℕ) : ℝ) ^ s) =
      ((2 : ℝ) ^ s)⁻¹ * (((2 : ℝ) ^ s + 1) * A + ((2 : ℝ) ^ s - 1) * B) := by
    have hrewrite : ∀ n : ℕ,
        (((2 : ℝ) ^ s)⁻¹ * (((2 : ℝ) ^ s + 1) * ((thueMorse n).toNat : ℝ) +
          ((2 : ℝ) ^ s - 1) * ((thueMorse (n + 1)).toNat : ℝ))) / ((n + 1 : ℕ) : ℝ) ^ s =
        ((2 : ℝ) ^ s)⁻¹ * (((2 : ℝ) ^ s + 1) *
            (((thueMorse n).toNat : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s) +
          ((2 : ℝ) ^ s - 1) * (((thueMorse (n + 1)).toNat : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s)) := by
      intro n; ring
    simp_rw [hrewrite, tsum_mul_left]
    congr 1
    rw [Summable.tsum_add (hA.mul_left _) (hB.mul_left _), tsum_mul_left, tsum_mul_left]
  exact hlhs.trans hcomb

private lemma riemannZeta_nat_eq_succ_tsum {s : ℕ} (hs : 1 < s) :
    riemannZeta (s : ℂ) = ((∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one hs, Complex.ofReal_tsum]
  have hR := Real.summable_one_div_nat_pow.mpr hs
  have hshift : (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ s) =
      ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s := by
    rw [hR.tsum_eq_zero_add]
    simp [zero_pow (by omega : s ≠ 0)]
  rw [← Complex.ofReal_tsum, ← hshift, Complex.ofReal_tsum]
  refine tsum_congr fun n => by simp

end TothOddZetaSeries

@[expose] public section

/-- **A paperfolding Dirichlet series at odd integers.** Let $(f_n)_{n \ge 0}$ be the regular
paperfolding sequence, indexed from $0$, and let $E_{2k}$ be the even-index Euler number. For
every integer $k \ge 1$,
$$
(2^{4k+1} - 2^{2k}) \sum_{n \ge 0} \frac{2 f_n - 1}{(n+1)^{2k+1}}
= -\frac{2^{2k-1} \pi^{2k+1} |E_{2k}|}{(2k)!}.
$$

In the source's indexing $b_n = f_{n-1}$ for $n \ge 1$, the sum is
$\sum_{n \ge 1} (2 b_n - 1)/n^{2k+1}$.

Source: László Tóth, *Evaluating ζ(s) at Odd Positive Integers Using Automatic Dirichlet
Series*, Journal of Integer Sequences 28 (2025), Article 25.4.4, Lemma 5 (`jis-2025-25.4.4-lem-5`);
`bₙ` read from arXiv:2508.04151v1. -/
public theorem tsum_paperfolding_two_mul_add_one (k : ℕ) (hk : 1 ≤ k) :
    ((2 : ℝ) ^ (4 * k + 1) - 2 ^ (2 * k)) *
        ∑' n : ℕ, (2 * ((paperfoldingSeq n).toNat : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) ^ (2 * k + 1) =
      -((2 : ℝ) ^ (2 * k - 1) / (2 * k).factorial) * Real.pi ^ (2 * k + 1) *
        ((|chapter5EulerEven k| : ℤ) : ℝ) := by
  have hneg : ∀ n : ℕ,
      (2 * ((paperfoldingSeq n).toNat : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) ^ (2 * k + 1) =
      -((-1 : ℝ) ^ (paperfoldingSeq n).toNat / ((n + 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by
    intro n
    rw [← neg_div]
    congr 1
    cases paperfoldingSeq n <;> norm_num
  simp_rw [hneg, tsum_neg]
  rw [tsum_neg_one_pow_paperfolding k hk]
  have hfac : (2 : ℝ) ^ (4 * k + 1) - 2 ^ (2 * k) =
      2 ^ (2 * k - 1) * (2 ^ (2 * k + 2) - 2) := by
    have h1 : (2 : ℝ) ^ (2 * k - 1) * 2 ^ (2 * k + 2) = 2 ^ (4 * k + 1) := by
      rw [← pow_add, show 2 * k - 1 + (2 * k + 2) = 4 * k + 1 by omega]
    have h2 : (2 : ℝ) ^ (2 * k - 1) * 2 = 2 ^ (2 * k) := by
      rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
    linarith
  have hden : (2 : ℝ) ^ (2 * k + 2) - 2 ≠ 0 := by
    have hlt : (2 : ℝ) < 2 ^ (2 * k + 2) := by
      have h1 : (2 : ℝ) ^ 1 < 2 ^ (2 * k + 2) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      simpa using h1
    linarith
  rw [hfac]
  field_simp [hden]

/-- **Tóth's paperfolding and Thue–Morse series for $\zeta(2k+1)$.** Let $(f_n)_{n \ge 0}$ be the
regular paperfolding sequence and $(t_n)_{n \ge 0}$ the Thue–Morse sequence, both indexed from
$0$, and let $E_{2k}$ be the even-index Euler number. For every integer $k \ge 1$,
$$
\zeta(2k+1) - \frac{2^{2k-1} |E_{2k}| \pi^{2k+1}}{(2k)!} =
\sum_{n \ge 0} \frac{N_k(n)}{(n+1)^{2k+1}},
$$
where
$$
N_k(n) = (2^{4k+1} - 2^{2k})(2 f_n - 1) +
2^{-(2k+1)} \bigl((2^{2k+1} + 1) t_n + (2^{2k+1} - 1) t_{n+1}\bigr).
$$

In the source's indexing $b_n = f_{n-1}$ for $n \ge 1$ (so $b_{2n} = b_n$, $b_{4n+1} = 0$ and
$b_{4n+3} = 1$), the right side is $\sum_{n \ge 1} N(n;k)/n^{2k+1}$ with
$N(n;k) = (2^{4k+1} - 2^{2k})(2b_n - 1) +
2^{-(2k+1)}((2^{2k+1} + 1) t_{n-1} + (2^{2k+1} - 1) t_n)$.

Source: László Tóth, *Evaluating ζ(s) at Odd Positive Integers Using Automatic Dirichlet
Series*, Journal of Integer Sequences 28 (2025), Article 25.4.4, Theorem 2
(`jis-2025-25.4.4-thm-2`); `bₙ`, `tₙ` read from arXiv:2508.04151v1. -/
public theorem riemannZeta_two_mul_add_one_sub_eq_tsum_paperfolding_thueMorse (k : ℕ)
    (hk : 1 ≤ k) :
    riemannZeta (2 * k + 1) - (2 : ℂ) ^ (2 * k - 1) / (2 * k).factorial *
        ((|chapter5EulerEven k| : ℤ) : ℂ) * (Real.pi : ℂ) ^ (2 * k + 1) =
      ((∑' n : ℕ, (((2 : ℝ) ^ (4 * k + 1) - 2 ^ (2 * k)) *
            (2 * ((paperfoldingSeq n).toNat : ℝ) - 1) +
          ((2 : ℝ) ^ (2 * k + 1))⁻¹ * (((2 : ℝ) ^ (2 * k + 1) + 1) * ((thueMorse n).toNat : ℝ) +
            ((2 : ℝ) ^ (2 * k + 1) - 1) * ((thueMorse (n + 1)).toNat : ℝ))) /
          ((n + 1 : ℕ) : ℝ) ^ (2 * k + 1) : ℝ) : ℂ) := by
  let s : ℕ := 2 * k + 1
  have hs : 1 < s := by dsimp [s]; omega
  rw [show (2 * (k : ℂ) + 1) = (s : ℂ) by simp [s],
    TothOddZetaSeries.riemannZeta_nat_eq_succ_tsum hs]
  suffices hR :
      (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s) -
        (2 : ℝ) ^ (2 * k - 1) / (2 * k).factorial *
          ((|chapter5EulerEven k| : ℤ) : ℝ) * Real.pi ^ s =
      ∑' n : ℕ, (((2 : ℝ) ^ (4 * k + 1) - 2 ^ (2 * k)) *
            (2 * ((paperfoldingSeq n).toNat : ℝ) - 1) +
          ((2 : ℝ) ^ s)⁻¹ * (((2 : ℝ) ^ s + 1) * ((thueMorse n).toNat : ℝ) +
            ((2 : ℝ) ^ s - 1) * ((thueMorse (n + 1)).toNat : ℝ))) /
          ((n + 1 : ℕ) : ℝ) ^ s by
    simpa only [s, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_ofNat] using
      congrArg Complex.ofReal hR
  have hPsum : Summable (fun n : ℕ =>
      (((2 : ℝ) ^ (4 * k + 1) - 2 ^ (2 * k)) *
        (2 * ((paperfoldingSeq n).toNat : ℝ) - 1)) / ((n + 1 : ℕ) : ℝ) ^ s) := by
    simpa only [mul_div_assoc] using (TothOddZetaSeries.summable_paperfolding_term hs).mul_left _
  have hTsum : Summable (fun n : ℕ =>
      (((2 : ℝ) ^ s)⁻¹ * (((2 : ℝ) ^ s + 1) * ((thueMorse n).toNat : ℝ) +
        ((2 : ℝ) ^ s - 1) * ((thueMorse (n + 1)).toNat : ℝ))) / ((n + 1 : ℕ) : ℝ) ^ s) := by
    have hA := TothOddZetaSeries.summable_bool_div_succ_pow hs thueMorse
    have hB := TothOddZetaSeries.summable_bool_div_succ_pow hs (fun n => thueMorse (n + 1))
    refine (((hA.mul_left ((2 : ℝ) ^ s + 1)).add (hB.mul_left ((2 : ℝ) ^ s - 1))).mul_left
      ((2 : ℝ) ^ s)⁻¹).congr fun n => ?_
    ring
  have hsplit :
      (∑' n : ℕ, (((2 : ℝ) ^ (4 * k + 1) - 2 ^ (2 * k)) *
            (2 * ((paperfoldingSeq n).toNat : ℝ) - 1) +
          ((2 : ℝ) ^ s)⁻¹ * (((2 : ℝ) ^ s + 1) * ((thueMorse n).toNat : ℝ) +
            ((2 : ℝ) ^ s - 1) * ((thueMorse (n + 1)).toNat : ℝ))) /
          ((n + 1 : ℕ) : ℝ) ^ s) =
      (∑' n : ℕ, (((2 : ℝ) ^ (4 * k + 1) - 2 ^ (2 * k)) *
            (2 * ((paperfoldingSeq n).toNat : ℝ) - 1)) / ((n + 1 : ℕ) : ℝ) ^ s) +
      (∑' n : ℕ, (((2 : ℝ) ^ s)⁻¹ * (((2 : ℝ) ^ s + 1) * ((thueMorse n).toNat : ℝ) +
            ((2 : ℝ) ^ s - 1) * ((thueMorse (n + 1)).toNat : ℝ))) / ((n + 1 : ℕ) : ℝ) ^ s) := by
    simp_rw [add_div]
    exact hPsum.tsum_add hTsum
  rw [hsplit, TothOddZetaSeries.tsum_thueMorse_identity hs]
  have hPval :
      (∑' n : ℕ, (((2 : ℝ) ^ (4 * k + 1) - 2 ^ (2 * k)) *
          (2 * ((paperfoldingSeq n).toNat : ℝ) - 1)) / ((n + 1 : ℕ) : ℝ) ^ s) =
      -((2 : ℝ) ^ (2 * k - 1) / (2 * k).factorial) * Real.pi ^ s *
        ((|chapter5EulerEven k| : ℤ) : ℝ) := by
    simp_rw [mul_div_assoc, tsum_mul_left]
    exact tsum_paperfolding_two_mul_add_one k hk
  rw [hPval]
  ring

end

end MetaMathlibExt
