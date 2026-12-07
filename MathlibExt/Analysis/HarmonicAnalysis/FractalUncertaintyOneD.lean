/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Discrete fractal uncertainty principle for one-dimensional Cantor sets

Fix an integer base `M ≥ 2` and an alphabet `A ⊆ {0, …, M - 1}`. The discrete Cantor set
`C_k ⊆ {0, …, M^k - 1}` consists of the integers all of whose `k` base-`M` digits lie in `A`. Let
`F_N` (`N = M^k`) be the unitary discrete Fourier transform
`F_N u(ξ) = N^{-1/2} ∑ₓ e^{-2πi xξ/N} u(x)` and let
`r_k = ‖𝟙_{C_k} F_N 𝟙_{C_k}‖` be the operator norm (`fupNorm`, the least admissible constant
in the restricted Plancherel inequality `IsFUPBound`). We prove:

* `fupNorm_le_one`: `r_k ≤ 1` (Plancherel);
* `fupNorm_add_le`: **sub-multiplicativity** `r_{k+l} ≤ r_k r_l`, from the Cooley–Tukey
  factorisation of `F_{M^{k+l}}` along the digit decomposition `x = x₀ + M^k x₁`;
* `fupNorm_lt_one`: if `|A| < M` and `|A|^k M ≤ M^k`, then `r_k < 1`. An extremiser of the
  restricted Plancherel inequality would have its Fourier transform vanishing on the
  `M^{k-1} ≥ |C_k|` consecutive frequencies whose top digit is a missing digit, and a Vandermonde
  determinant forces it to vanish;
* `exists_fupNorm_le_rpow`: the **fractal uncertainty principle** with a positive exponent:
  if `|A| < M` there are `β > 0` and `C` with `r_k ≤ C N^{-β}` for every `k`. Explicitly
  `β = -log ρ / (k₀ log M)` where `k₀` is any `k` with `|A|^k M ≤ M^k` and
  `ρ = max (r_{k₀}) (1/2) < 1`.

Reference: S. Dyatlov and L. Jin, *Resonances for open quantum maps and a fractal uncertainty
principle*, Comm. Math. Phys. 354 (2017), 269–316.
-/

@[expose] public section

namespace MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

open Complex Finset

variable (M : ℕ) (A : Finset ℕ)

/-- **Discrete Cantor set.** `cantorSet M A k` is the set of integers `∑_{i<k} aᵢ Mⁱ` with all
digits `aᵢ ∈ A` (built lowest digit first). -/
def cantorSet : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (A ×ˢ cantorSet k).image fun p => p.1 + M * p.2

/-- The phase `e(-t) = exp(-2πit)`. -/
noncomputable def ephase (t : ℝ) : ℂ := cexp (-(2 * Real.pi * t * I))

/-- The unnormalised restricted discrete Fourier transform
`ξ ↦ ∑_{x ∈ C_k} e^{-2πi xξ/M^k} u(x)`. -/
noncomputable def cantorDFT (k : ℕ) (u : ℕ → ℂ) (ξ : ℕ) : ℂ :=
  ∑ x ∈ cantorSet M A k, ephase ((x : ℝ) * ξ / (M : ℝ) ^ k) * u x

/-- **Admissible fractal uncertainty constants.** `c` is admissible at level `k` when
`‖𝟙_{C_k} F_N 𝟙_{C_k} u‖ ≤ c ‖𝟙_{C_k} u‖` for every `u`, with `F_N` unitary (`N = M^k`). -/
def IsFUPBound (k : ℕ) (c : ℝ) : Prop :=
  ∀ u : ℕ → ℂ, ∑ ξ ∈ cantorSet M A k, ‖cantorDFT M A k u ξ‖ ^ 2 ≤
    c ^ 2 * (M : ℝ) ^ k * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2

/-- **Fractal uncertainty norm** `r_k = ‖𝟙_{C_k} F_{M^k} 𝟙_{C_k}‖`, the infimum of the
nonnegative admissible constants. -/
noncomputable def fupNorm (k : ℕ) : ℝ := sInf {c : ℝ | 0 ≤ c ∧ IsFUPBound M A k c}

variable {M A}

section Phase

theorem ephase_add (s t : ℝ) : ephase (s + t) = ephase s * ephase t := by
  simp only [ephase, ← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_ephase (t : ℝ) : ‖ephase t‖ = 1 := by
  rw [ephase, show (-(2 * (Real.pi : ℂ) * t * I)) = ((-(2 * Real.pi * t) : ℝ) : ℂ) * I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem ephase_ne_zero (t : ℝ) : ephase t ≠ 0 := Complex.exp_ne_zero _

theorem ephase_natCast (n : ℕ) : ephase n = 1 := by
  rw [ephase, Complex.exp_eq_one_iff]
  exact ⟨-n, by push_cast; ring⟩

theorem ephase_natCast_mul (n : ℕ) (t : ℝ) : ephase (n * t) = ephase t ^ n := by
  rw [ephase, ephase, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem conj_ephase (t : ℝ) : (starRingEnd ℂ) (ephase t) = ephase (-t) := by
  rw [ephase, ← Complex.exp_conj, ephase]
  congr 1
  simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem ephase_injOn {N : ℕ} {x y : ℕ} (hx : x < N) (hy : y < N)
    (h : ephase ((x : ℝ) / N) = ephase ((y : ℝ) / N)) : x = y := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  rw [ephase, ephase, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  push_cast at hn
  have h4 : ((x : ℂ) / N - y / N + n) * (2 * Real.pi * I) = 0 := by
    linear_combination (-1 : ℂ) * hn
  have h5 := (mul_eq_zero.mp h4).resolve_right h2
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h6 : (x : ℂ) - y + n * N = 0 := by
    have : (x : ℂ) - y + n * N = ((x : ℂ) / N - y / N + n) * N := by field_simp
    rw [this, h5, zero_mul]
  have hz : (x : ℤ) - y + n * N = 0 := by exact_mod_cast h6
  have hx' : (x : ℤ) < N := by exact_mod_cast hx
  have hy' : (y : ℤ) < N := by exact_mod_cast hy
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  subst hn0
  omega

end Phase

section CantorSet

theorem lt_of_mem_cantorSet (hA : ∀ a ∈ A, a < M) {k x : ℕ} (hx : x ∈ cantorSet M A k) :
    x < M ^ k := by
  induction k generalizing x with
  | zero => simp [cantorSet] at hx; simp [hx]
  | succ k ih =>
    simp only [cantorSet, mem_image, mem_product] at hx
    obtain ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩ := hx
    have h1 := hA a ha
    have h2 := ih hy
    calc a + M * y < M + M * y := by omega
      _ = M * (y + 1) := by ring
      _ ≤ M * M ^ k := Nat.mul_le_mul_left _ h2
      _ = M ^ (k + 1) := by ring

theorem add_mul_injective {B a a' y y' : ℕ} (ha : a < B) (ha' : a' < B)
    (h : a + B * y = a' + B * y') : a = a' ∧ y = y' := by
  have hB : 0 < B := Nat.zero_lt_of_lt ha
  have h1 : (a + B * y) % B = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (a' + B * y') % B = a' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha']
  have h3 : (a + B * y) / B = y := by
    rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha, zero_add]
  have h4 : (a' + B * y') / B = y' := by
    rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha', zero_add]
  refine ⟨?_, ?_⟩
  · rw [← h1, ← h2, h]
  · rw [← h3, ← h4, h]

theorem cantorSet_one : cantorSet M A 1 = A := by
  ext a
  simp [cantorSet]

/-- **Digit decomposition.** `C_{k+l} = C_k + M^k C_l`. -/
theorem cantorSet_add (k l : ℕ) :
    cantorSet M A (k + l) = (cantorSet M A k ×ˢ cantorSet M A l).image
      fun p => p.1 + M ^ k * p.2 := by
  induction k with
  | zero =>
    ext x
    simp [cantorSet]
  | succ k ih =>
    rw [show k + 1 + l = (k + l) + 1 by ring]
    ext x
    simp only [cantorSet, ih, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨a, y, ⟨ha, x₀, x₁, ⟨hx₀, hx₁⟩, rfl⟩, rfl⟩
      exact ⟨a + M * x₀, x₁, ⟨⟨a, x₀, ⟨ha, hx₀⟩, rfl⟩, hx₁⟩, by ring⟩
    · rintro ⟨z, x₁, ⟨⟨a, x₀, ⟨ha, hx₀⟩, rfl⟩, hx₁⟩, rfl⟩
      exact ⟨a, x₀ + M ^ k * x₁, ⟨ha, x₀, x₁, ⟨hx₀, hx₁⟩, rfl⟩, by ring⟩

theorem injOn_cantorSet_add (hA : ∀ a ∈ A, a < M) (k l : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 + M ^ k * p.2)
      (cantorSet M A k ×ˢ cantorSet M A l : Finset (ℕ × ℕ)) := by
  rintro ⟨x₀, x₁⟩ hp ⟨y₀, y₁⟩ hq h
  simp only [coe_product, Set.mem_prod, mem_coe] at hp hq
  obtain ⟨h1, h2⟩ := add_mul_injective (lt_of_mem_cantorSet hA hp.1)
    (lt_of_mem_cantorSet hA hq.1) h
  exact Prod.ext h1 h2

theorem sum_cantorSet_add (hA : ∀ a ∈ A, a < M) (k l : ℕ) {β : Type*} [AddCommMonoid β]
    (f : ℕ → β) :
    ∑ x ∈ cantorSet M A (k + l), f x =
      ∑ x₀ ∈ cantorSet M A k, ∑ x₁ ∈ cantorSet M A l, f (x₀ + M ^ k * x₁) := by
  rw [cantorSet_add, sum_image (injOn_cantorSet_add hA k l), sum_product]

theorem card_cantorSet (hA : ∀ a ∈ A, a < M) (k : ℕ) :
    (cantorSet M A k).card = A.card ^ k := by
  induction k with
  | zero => simp [cantorSet]
  | succ k ih =>
    rw [cantorSet, card_image_of_injOn, card_product, ih, pow_succ, mul_comm]
    rintro ⟨a, y⟩ hp ⟨a', y'⟩ hq h
    simp only [coe_product, Set.mem_prod, mem_coe] at hp hq
    obtain ⟨h1, h2⟩ := add_mul_injective (hA a hp.1) (hA a' hq.1) h
    exact Prod.ext h1 h2

theorem div_pow_mem_of_mem_cantorSet (hA : ∀ a ∈ A, a < M) {k x : ℕ}
    (hx : x ∈ cantorSet M A (k + 1)) : x / M ^ k ∈ A := by
  rw [cantorSet_add, cantorSet_one] at hx
  simp only [mem_image, mem_product] at hx
  obtain ⟨⟨x₀, a⟩, ⟨hx₀, ha⟩, rfl⟩ := hx
  have h0 := lt_of_mem_cantorSet hA hx₀
  have hpos : 0 < M ^ k := Nat.zero_lt_of_lt h0
  simp only
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt h0, zero_add]
  exact ha

end CantorSet

section Plancherel

theorem sum_ephase_mul_conj {N x y : ℕ} (hx : x < N) (hy : y < N) :
    ∑ ξ ∈ range N, ephase ((x : ℝ) * ξ / N) * (starRingEnd ℂ) (ephase ((y : ℝ) * ξ / N)) =
      if x = y then (N : ℂ) else 0 := by
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := Nat.zero_lt_of_lt hx
    positivity
  set r : ℂ := ephase (((x : ℝ) - y) / N) with hr
  have hterm : ∀ ξ : ℕ, ephase ((x : ℝ) * ξ / N) * (starRingEnd ℂ) (ephase ((y : ℝ) * ξ / N)) =
      r ^ ξ := by
    intro ξ
    rw [conj_ephase, ← ephase_add, hr, ← ephase_natCast_mul]
    congr 1; field_simp; ring
  simp_rw [hterm]
  split_ifs with hxy
  · subst hxy
    simp [hr, ephase]
  · have hr1 : r ≠ 1 := by
      intro h1
      apply hxy
      apply ephase_injOn hx hy
      have : ephase ((x : ℝ) / N) = ephase ((x : ℝ) / N - (y : ℝ) / N) * ephase ((y : ℝ) / N) := by
        rw [← ephase_add]; ring_nf
      rw [this, show (x : ℝ) / N - (y : ℝ) / N = ((x : ℝ) - y) / N by ring, ← hr, h1, one_mul]
    rw [geom_sum_eq hr1]
    have hrN : r ^ N = 1 := by
      rw [hr, ← ephase_natCast_mul, show (N : ℝ) * (((x : ℝ) - y) / N) = ((x : ℝ) - y) by
        field_simp]
      rw [show ((x : ℝ) - y) = ((x : ℝ) - y) from rfl]
      have hx1 := ephase_natCast x
      have hy1 := ephase_natCast y
      have : ephase (x : ℝ) = ephase (((x : ℝ) - y)) * ephase (y : ℝ) := by
        rw [← ephase_add]; ring_nf
      rw [hx1, hy1, mul_one] at this
      exact this.symm
    rw [hrN, sub_self, zero_div]

/-- **Plancherel for the restricted transform.** Summing over all frequencies `ξ < M^k`. -/
theorem sum_range_norm_cantorDFT_sq (hA : ∀ a ∈ A, a < M) (k : ℕ) (u : ℕ → ℂ) :
    ∑ ξ ∈ range (M ^ k), ‖cantorDFT M A k u ξ‖ ^ 2 =
      (M : ℝ) ^ k * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, ((‖z‖ : ℂ)) ^ 2 = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  simp_rw [hsq, cantorDFT, map_sum, map_mul, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [show ((M : ℂ) ^ k) = ((M ^ k : ℕ) : ℂ) by push_cast; ring, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  have hxl := lt_of_mem_cantorSet hA hx
  have key : ∀ y ∈ cantorSet M A k,
      ∑ ξ ∈ range (M ^ k), ephase ((x : ℝ) * ξ / (M : ℝ) ^ k) * u x *
        ((starRingEnd ℂ) (ephase ((y : ℝ) * ξ / (M : ℝ) ^ k)) * (starRingEnd ℂ) (u y)) =
      if x = y then ((M ^ k : ℕ) : ℂ) * (u x * (starRingEnd ℂ) (u y)) else 0 := by
    intro y hy
    have hyl := lt_of_mem_cantorSet hA hy
    have h := sum_ephase_mul_conj hxl hyl
    push_cast at h
    rw [show (∑ ξ ∈ range (M ^ k), ephase ((x : ℝ) * ξ / (M : ℝ) ^ k) * u x *
        ((starRingEnd ℂ) (ephase ((y : ℝ) * ξ / (M : ℝ) ^ k)) * (starRingEnd ℂ) (u y))) =
        (∑ ξ ∈ range (M ^ k), ephase ((x : ℝ) * ξ / (M : ℝ) ^ k) *
          (starRingEnd ℂ) (ephase ((y : ℝ) * ξ / (M : ℝ) ^ k))) * (u x * (starRingEnd ℂ) (u y))
        by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ξ _ => by ring, h]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
  simp [hx]

theorem isFUPBound_one (hA : ∀ a ∈ A, a < M) (k : ℕ) : IsFUPBound M A k 1 := by
  intro u
  rw [one_pow, one_mul, ← sum_range_norm_cantorDFT_sq hA]
  apply sum_le_sum_of_subset_of_nonneg
  · intro ξ hξ
    exact mem_range.mpr (lt_of_mem_cantorSet hA hξ)
  · intros; positivity

end Plancherel

section NormProperties

theorem IsFUPBound.mono {k : ℕ} {c d : ℝ} (h : IsFUPBound M A k c) (hc : 0 ≤ c) (hcd : c ≤ d) :
    IsFUPBound M A k d := by
  intro u
  refine (h u).trans ?_
  have : c ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hc hcd 2
  have hS : 0 ≤ ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  gcongr

theorem fupNorm_nonneg (k : ℕ) : 0 ≤ fupNorm M A k :=
  Real.sInf_nonneg fun _ hc => hc.1

theorem fupNorm_le {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : IsFUPBound M A k c) : fupNorm M A k ≤ c :=
  csInf_le ⟨0, fun _ hd => hd.1⟩ ⟨hc, h⟩

theorem fupNorm_le_one (hA : ∀ a ∈ A, a < M) (k : ℕ) : fupNorm M A k ≤ 1 :=
  fupNorm_le zero_le_one (isFUPBound_one hA k)

/-- The infimum is attained: `r_k` is itself admissible. -/
theorem isFUPBound_fupNorm (hA : ∀ a ∈ A, a < M) (k : ℕ) : IsFUPBound M A k (fupNorm M A k) := by
  intro u
  set r := fupNorm M A k
  have hne : ({c : ℝ | 0 ≤ c ∧ IsFUPBound M A k c}).Nonempty :=
    ⟨1, zero_le_one, isFUPBound_one hA k⟩
  have hall : ∀ ε > 0, ∑ ξ ∈ cantorSet M A k, ‖cantorDFT M A k u ξ‖ ^ 2 ≤
      (r + ε) ^ 2 * (M : ℝ) ^ k * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := by
    intro ε hε
    obtain ⟨c, ⟨hc0, hc⟩, hcr⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right r hε)
    exact (hc.mono hc0 hcr.le) u
  have hlim : Filter.Tendsto (fun ε : ℝ => (r + ε) ^ 2 * (M : ℝ) ^ k *
      ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (r ^ 2 * (M : ℝ) ^ k * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2)) := by
    have hc : Continuous fun ε : ℝ => (r + ε) ^ 2 * (M : ℝ) ^ k *
        ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := by fun_prop
    have := hc.tendsto 0
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hall ε hε)

end NormProperties

section Submultiplicativity

theorem ephase_split (k l x₀ x₁ η₀ η₁ : ℕ) (hM : (M : ℝ) ≠ 0) :
    ephase (((x₀ + M ^ k * x₁ : ℕ) : ℝ) * ((η₀ + M ^ l * η₁ : ℕ) : ℝ) / (M : ℝ) ^ (k + l)) =
      ephase ((x₀ : ℝ) * η₁ / (M : ℝ) ^ k) *
        (ephase ((x₀ : ℝ) * η₀ / (M : ℝ) ^ (k + l)) * ephase ((x₁ : ℝ) * η₀ / (M : ℝ) ^ l)) := by
  have hk : (M : ℝ) ^ k ≠ 0 := pow_ne_zero _ hM
  have hl : (M : ℝ) ^ l ≠ 0 := pow_ne_zero _ hM
  have hsplit : ((x₀ + M ^ k * x₁ : ℕ) : ℝ) * ((η₀ + M ^ l * η₁ : ℕ) : ℝ) / (M : ℝ) ^ (k + l) =
      ((x₀ : ℝ) * η₁ / (M : ℝ) ^ k + ((x₀ : ℝ) * η₀ / (M : ℝ) ^ (k + l) +
        (x₁ : ℝ) * η₀ / (M : ℝ) ^ l)) + ((x₁ * η₁ : ℕ) : ℝ) := by
    push_cast
    rw [pow_add]
    field_simp
    ring
  simp only [hsplit, ephase_add, ephase_natCast, mul_one]

/-- **Sub-multiplicativity of admissible constants** (Cooley–Tukey). -/
theorem IsFUPBound.add (hA : ∀ a ∈ A, a < M) (hM : 1 ≤ M) {k l : ℕ} {c d : ℝ}
    (hk : IsFUPBound M A k c) (hl : IsFUPBound M A l d) : IsFUPBound M A (k + l) (c * d) := by
  intro u
  have hM0 : (M : ℝ) ≠ 0 := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    exact this.ne'
  -- the slice `x₁ ↦ u (x₀ + M^k x₁)` and the twiddled partial transform
  set W : ℕ → ℕ → ℂ := fun η₀ x₀ => ephase ((x₀ : ℝ) * η₀ / (M : ℝ) ^ (k + l)) *
    cantorDFT M A l (fun x₁ => u (x₀ + M ^ k * x₁)) η₀ with hW
  have hfact : ∀ η₀ η₁ : ℕ, cantorDFT M A (k + l) u (η₀ + M ^ l * η₁) =
      cantorDFT M A k (W η₀) η₁ := by
    intro η₀ η₁
    rw [cantorDFT, sum_cantorSet_add hA k l, cantorDFT]
    refine Finset.sum_congr rfl fun x₀ _ => ?_
    rw [hW]
    simp only [cantorDFT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [ephase_split k l x₀ x₁ η₀ η₁ hM0]
    ring
  have hfreq : ∀ g : ℕ → ℝ, ∑ ξ ∈ cantorSet M A (k + l), g ξ =
      ∑ η₀ ∈ cantorSet M A l, ∑ η₁ ∈ cantorSet M A k, g (η₀ + M ^ l * η₁) := by
    intro g
    rw [add_comm k l]
    exact sum_cantorSet_add hA l k g
  calc ∑ ξ ∈ cantorSet M A (k + l), ‖cantorDFT M A (k + l) u ξ‖ ^ 2
      = ∑ η₀ ∈ cantorSet M A l, ∑ η₁ ∈ cantorSet M A k, ‖cantorDFT M A k (W η₀) η₁‖ ^ 2 := by
        rw [hfreq]; simp_rw [hfact]
    _ ≤ ∑ η₀ ∈ cantorSet M A l, c ^ 2 * (M : ℝ) ^ k *
          ∑ x₀ ∈ cantorSet M A k, ‖W η₀ x₀‖ ^ 2 :=
        Finset.sum_le_sum fun η₀ _ => hk (W η₀)
    _ = c ^ 2 * (M : ℝ) ^ k * ∑ x₀ ∈ cantorSet M A k, ∑ η₀ ∈ cantorSet M A l,
          ‖cantorDFT M A l (fun x₁ => u (x₀ + M ^ k * x₁)) η₀‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun η₀ _ => ?_
        rw [hW]
        simp only [norm_mul, norm_ephase, one_mul]
    _ ≤ c ^ 2 * (M : ℝ) ^ k * ∑ x₀ ∈ cantorSet M A k, d ^ 2 * (M : ℝ) ^ l *
          ∑ x₁ ∈ cantorSet M A l, ‖u (x₀ + M ^ k * x₁)‖ ^ 2 := by
        gcongr with x₀ _
        exact hl _
    _ = (c * d) ^ 2 * (M : ℝ) ^ (k + l) * ∑ x ∈ cantorSet M A (k + l), ‖u x‖ ^ 2 := by
        rw [sum_cantorSet_add hA k l, ← Finset.mul_sum, pow_add]
        ring

/-- **Sub-multiplicativity of the fractal uncertainty norm**: `r_{k+l} ≤ r_k r_l`. -/
theorem fupNorm_add_le (hA : ∀ a ∈ A, a < M) (hM : 1 ≤ M) (k l : ℕ) :
    fupNorm M A (k + l) ≤ fupNorm M A k * fupNorm M A l :=
  fupNorm_le (mul_nonneg (fupNorm_nonneg k) (fupNorm_nonneg l))
    ((isFUPBound_fupNorm hA k).add hA hM (isFUPBound_fupNorm hA l))

end Submultiplicativity

section Gain

/-- **No nonzero vector has `|K|` consecutive vanishing Fourier coefficients.** -/
theorem eq_zero_of_consecutive {K : Finset ℕ} {N : ℕ} (hK : ∀ x ∈ K, x < N) (ξ₀ : ℕ)
    (v : ℕ → ℂ)
    (h : ∀ j < K.card, ∑ x ∈ K, ephase ((x : ℝ) * (ξ₀ + j : ℕ) / N) * v x = 0) :
    ∀ x ∈ K, v x = 0 := by
  classical
  set n := Fintype.card K with hn
  have hcard : n = K.card := by rw [hn, Fintype.card_coe]
  let e : K ≃ Fin n := Fintype.equivFin K
  let z : Fin n → ℂ := fun i => ephase (((e.symm i : ℕ) : ℝ) / N)
  let d : Fin n → ℂ := fun i =>
    v (e.symm i) * ephase (((e.symm i : ℕ) : ℝ) * ξ₀ / N)
  have hz : Function.Injective z := by
    intro i i' hii'
    have := ephase_injOn (hK _ (e.symm i).2) (hK _ (e.symm i').2) hii'
    exact e.symm.injective (Subtype.ext this)
  have hdet : (Matrix.vandermonde z).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hvec : Matrix.vecMul d (Matrix.vandermonde z) = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    have hj : (j : ℕ) < K.card := hcard ▸ j.2
    rw [← h j hj, ← Finset.sum_coe_sort K]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [d, z]
    rw [← ephase_natCast_mul, mul_assoc, mul_comm (v _), ← ephase_add]
    congr 2
    push_cast
    ring
  have hd := Matrix.eq_zero_of_vecMul_eq_zero hdet hvec
  intro x hx
  have := congrFun hd (e ⟨x, hx⟩)
  simp only [d, Equiv.symm_apply_apply, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_right (ephase_ne_zero _)

theorem exists_missing_digit (hAM : A.card < M) : ∃ b < M, b ∉ A := by
  have h : A.card < (range M).card := by rw [card_range]; exact hAM
  obtain ⟨b, hb, hbA⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨b, mem_range.mp hb, hbA⟩

/-- **The fractal uncertainty gain at a single level.** If some digit is missing and
`|A|^k M ≤ M^k`, then `r_k < 1`. -/
theorem fupNorm_lt_one (hA : ∀ a ∈ A, a < M) (hM : 2 ≤ M) (hAM : A.card < M) {k : ℕ}
    (hk : A.card ^ k * M ≤ M ^ k) : fupNorm M A k < 1 := by
  classical
  -- `k ≥ 1`
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
    rcases k with _ | k
    · simp at hk; omega
    · exact ⟨k, rfl⟩
  set K := cantorSet M A (k + 1) with hK
  set N := M ^ (k + 1) with hN
  have hKN : ∀ x ∈ K, x < N := fun x hx => lt_of_mem_cantorSet hA hx
  obtain ⟨b, hbM, hbA⟩ := exists_missing_digit hAM
  -- the block of frequencies with top digit `b` misses `C_{k+1}`
  have hblock : ∀ j < M ^ k, b * M ^ k + j ∉ K ∧ b * M ^ k + j < N := by
    intro j hj
    have hdiv : (b * M ^ k + j) / M ^ k = b := by
      rw [show b * M ^ k + j = j + M ^ k * b by ring,
        Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, zero_add]
    refine ⟨fun hmem => hbA (hdiv ▸ div_pow_mem_of_mem_cantorSet hA hmem), ?_⟩
    calc b * M ^ k + j < b * M ^ k + M ^ k := by omega
      _ = (b + 1) * M ^ k := by ring
      _ ≤ M * M ^ k := Nat.mul_le_mul_right _ hbM
      _ = N := by rw [hN]; ring
  have hcardK : K.card ≤ M ^ k := by
    rw [hK, card_cantorSet hA]
    have h1 : A.card ^ (k + 1) * M ≤ M ^ k * M := by rw [← pow_succ]; exact hk
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  -- the quadratic form on the unit sphere of `ℂ^K`
  set V := EuclideanSpace ℂ K
  let ext : V → ℕ → ℂ := fun v x => if hx : x ∈ K then v ⟨x, hx⟩ else 0
  let Q : V → ℝ := fun v => ∑ ξ ∈ K, ‖cantorDFT M A (k + 1) (ext v) ξ‖ ^ 2
  have hnormV : ∀ v : V, ∑ x ∈ K, ‖ext v x‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity),
      ← Finset.sum_coe_sort K]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [ext, x.2]
  have hQcont : Continuous Q := by
    have hlin : ∀ ξ, Continuous fun v : V => cantorDFT M A (k + 1) (ext v) ξ := by
      intro ξ
      simp only [cantorDFT]
      refine continuous_finsetSum _ fun x hx => ?_
      have : Continuous fun v : V => ext v x := by
        have hx' : x ∈ K := hx
        simp only [ext, hx', ↓reduceDIte]
        exact (EuclideanSpace.proj (𝕜 := ℂ) (⟨x, hx⟩ : K)).continuous
      exact continuous_const.mul this
    exact continuous_finsetSum _ fun ξ _ => ((hlin ξ).norm).pow 2
  by_cases hKe : K = ∅
  · have h0 : IsFUPBound M A (k + 1) 0 := by
      intro u
      simp [← hK, hKe]
    exact (fupNorm_le le_rfl h0).trans_lt zero_lt_one
  have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hKe
  obtain ⟨x₀, hx₀⟩ := hKne
  have hsph : (Metric.sphere (0 : V) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨x₀, hx₀⟩ 1, ?_⟩
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp only [EuclideanSpace.single, Real.sqrt_eq_one]
    rw [Finset.sum_eq_single (⟨x₀, hx₀⟩ : K)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  obtain ⟨v₀, hv₀, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn hsph hQcont.continuousOn
  have hv₀n : ‖v₀‖ = 1 := by simpa using hv₀
  set m := Q v₀ with hm
  have hQle : ∀ v : V, Q v ≤ (N : ℝ) * ‖v‖ ^ 2 := by
    intro v
    have := isFUPBound_one hA (k + 1) (ext v)
    rw [hnormV] at this
    simpa [Q, hN] using this
  -- `m < N`: otherwise `v₀` would be an extremiser
  have hmN : m < N := by
    by_contra hge
    push Not at hge
    have hmeq : m = N := le_antisymm (by simpa [hv₀n] using hQle v₀) hge
    have hfull := sum_range_norm_cantorDFT_sq hA (k + 1) (ext v₀)
    rw [hnormV, hv₀n, one_pow, mul_one] at hfull
    have hsub : ∑ ξ ∈ range N \ K, ‖cantorDFT M A (k + 1) (ext v₀) ξ‖ ^ 2 = 0 := by
      have hsplit := Finset.sum_sdiff (f := fun ξ => ‖cantorDFT M A (k + 1) (ext v₀) ξ‖ ^ 2)
        (show K ⊆ range N from fun x hx => mem_range.mpr (hKN x hx))
      have hQ : Q v₀ = (N : ℝ) := hmeq
      simp only [Q] at hQ
      push_cast [hN] at hfull hsplit hQ ⊢
      linarith
    have hzero : ∀ ξ ∈ range N \ K, cantorDFT M A (k + 1) (ext v₀) ξ = 0 := by
      intro ξ hξ
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hsub ξ hξ
      simpa using this
    have hv : ∀ x ∈ K, ext v₀ x = 0 := by
      apply eq_zero_of_consecutive hKN (b * M ^ k) (ext v₀)
      intro j hj
      have hjb := hblock j (lt_of_lt_of_le hj hcardK)
      have := hzero (b * M ^ k + j) (mem_sdiff.mpr ⟨mem_range.mpr hjb.2, hjb.1⟩)
      simpa [cantorDFT, hN] using this
    have : v₀ = 0 := by
      ext ⟨x, hx⟩
      have := hv x hx
      simpa [ext, hx] using this
    rw [this, norm_zero] at hv₀n
    exact zero_ne_one hv₀n
  -- conclude with the constant `√(m/N)`
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by rw [hN]; positivity
    exact_mod_cast this
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => by positivity
  have hbound : IsFUPBound M A (k + 1) (Real.sqrt (m / N)) := by
    intro u
    let v : V := (WithLp.equiv 2 _).symm fun x => u x
    have hext : ∀ x ∈ K, ext v x = u x := fun x hx => by simp [ext, hx, v]
    have hDFT : ∀ ξ, cantorDFT M A (k + 1) u ξ = cantorDFT M A (k + 1) (ext v) ξ := by
      intro ξ
      simp only [cantorDFT]
      exact Finset.sum_congr rfl fun x hx => by rw [hext x hx]
    have hnu : ∑ x ∈ K, ‖u x‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← hnormV]; exact Finset.sum_congr rfl fun x hx => by rw [hext x hx]
    simp_rw [hDFT]
    change Q v ≤ _
    rw [Real.sq_sqrt (div_nonneg hm0 hNpos.le), ← hK, hnu]
    have hscale : Q v ≤ m * ‖v‖ ^ 2 := by
      rcases eq_or_ne v 0 with hv0 | hv0
      · have : Q v = 0 := by
          simp [Q, hv0, ext, cantorDFT]
        rw [this, hv0, norm_zero]; simp
      · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        set w : V := (‖v‖⁻¹ : ℂ) • v
        have hw : w ∈ Metric.sphere (0 : V) 1 := by
          simp [w, norm_smul, hvpos.ne']
        have hQw : Q w = ‖v‖⁻¹ ^ 2 * Q v := by
          simp only [Q, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          have : cantorDFT M A (k + 1) (ext w) ξ =
              (‖v‖⁻¹ : ℂ) * cantorDFT M A (k + 1) (ext v) ξ := by
            simp only [cantorDFT, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ K
            · simp only [ext, hx, ↓reduceDIte, w]
              rw [show ((‖v‖⁻¹ : ℂ) • v).ofLp ⟨x, hx⟩ = (‖v‖⁻¹ : ℂ) * v.ofLp ⟨x, hx⟩ from rfl]
              ring
            · simp [ext, hx]
          rw [this, norm_mul, mul_pow]
          simp
        have := hmax hw
        simp only [Set.mem_ofPred_eq] at this
        rw [hQw] at this
        have h2 : 0 < ‖v‖⁻¹ ^ 2 := by positivity
        calc Q v = ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * Q v) := by field_simp
          _ ≤ ‖v‖ ^ 2 * m := by gcongr
          _ = m * ‖v‖ ^ 2 := by ring
    calc Q v ≤ m * ‖v‖ ^ 2 := hscale
      _ = m / N * (M : ℝ) ^ (k + 1) * ‖v‖ ^ 2 := by
          rw [hN] at hNpos ⊢; push_cast at hNpos ⊢; field_simp
  have hlt : Real.sqrt (m / N) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hNpos]
    exact hmN
  exact (fupNorm_le (Real.sqrt_nonneg _) hbound).trans_lt hlt

/-- A level with `|A|^k M ≤ M^k` exists when a digit is missing. -/
theorem exists_level (hM : 2 ≤ M) (hAM : A.card < M) : ∃ k, A.card ^ k * M ≤ M ^ k := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hq : (A.card : ℝ) / M < 1 := by
    rw [div_lt_one hMpos]; exact_mod_cast hAM
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hMpos) hq
  refine ⟨k, ?_⟩
  rw [div_pow, div_lt_iff₀ (by positivity)] at hk
  have h : (A.card : ℝ) ^ k * M < (M : ℝ) ^ k := by
    calc (A.card : ℝ) ^ k * M < (M : ℝ)⁻¹ * (M : ℝ) ^ k * M := by gcongr
      _ = (M : ℝ) ^ k := by field_simp
  exact_mod_cast h.le

end Gain

section Decay

theorem fupNorm_mul_le (hA : ∀ a ∈ A, a < M) (hM : 1 ≤ M) (k₀ : ℕ) {ρ : ℝ}
    (hρ : fupNorm M A k₀ ≤ ρ) (n : ℕ) : fupNorm M A (n * k₀) ≤ ρ ^ n := by
  induction n with
  | zero => simpa using fupNorm_le_one hA 0
  | succ n ih =>
    rw [add_mul, one_mul]
    calc fupNorm M A (n * k₀ + k₀) ≤ fupNorm M A (n * k₀) * fupNorm M A k₀ :=
          fupNorm_add_le hA hM _ _
      _ ≤ ρ ^ n * ρ := by
          gcongr
          · exact fupNorm_nonneg _
          · exact (fupNorm_nonneg _).trans ih
      _ = ρ ^ (n + 1) := by ring

/-- **Fractal uncertainty principle for discrete Cantor sets.** If `A ⊆ {0, …, M-1}` misses a
digit, there are `β > 0` and `C` such that `‖𝟙_{C_k} F_N 𝟙_{C_k}‖ ≤ C N^{-β}` for all `k`,
`N = M^k`. -/
theorem exists_fupNorm_le_rpow (hA : ∀ a ∈ A, a < M) (hM : 2 ≤ M) (hAM : A.card < M) :
    ∃ β : ℝ, 0 < β ∧ ∃ C : ℝ, ∀ k, fupNorm M A k ≤ C * ((M : ℝ) ^ k) ^ (-β) := by
  obtain ⟨k₀, hk₀⟩ := exists_level hM hAM
  have hk₀pos : 0 < k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with h | h
    · subst h; simp at hk₀; omega
    · exact h
  set ρ := max (fupNorm M A k₀) (1 / 2) with hρ
  have hρlt : ρ < 1 := max_lt (fupNorm_lt_one hA hM hAM hk₀) (by norm_num)
  have hρpos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρpos hρlt
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hlogM : 0 < Real.log M := Real.log_pos hM1
  refine ⟨-Real.log ρ / (k₀ * Real.log M), ?_, ρ⁻¹, fun k => ?_⟩
  · apply div_pos (neg_pos.mpr hlogρ); positivity
  set n := k / k₀
  set j := k % k₀
  have hk : k = n * k₀ + j := by rw [Nat.div_add_mod' k k₀]
  have hj : j < k₀ := Nat.mod_lt _ hk₀pos
  have h1 : fupNorm M A k ≤ ρ ^ n := by
    rw [hk]
    calc fupNorm M A (n * k₀ + j) ≤ fupNorm M A (n * k₀) * fupNorm M A j :=
          fupNorm_add_le hA (by omega) _ _
      _ ≤ ρ ^ n * 1 :=
          mul_le_mul (fupNorm_mul_le hA (by omega) k₀ (le_max_left _ _) n)
            (fupNorm_le_one hA j) (fupNorm_nonneg _) (pow_nonneg hρpos.le _)
      _ = ρ ^ n := mul_one _
  have hMk : (0 : ℝ) < (M : ℝ) ^ k := by positivity
  -- `(M^k)^(-β) = ρ^(k/k₀)`
  have hrpow : ((M : ℝ) ^ k) ^ (-(-Real.log ρ / (k₀ * Real.log M))) =
      ρ ^ ((k : ℝ) / k₀) := by
    rw [Real.rpow_def_of_pos hMk, Real.rpow_def_of_pos hρpos, Real.log_pow]
    congr 1
    field_simp
  rw [hrpow]
  have hexp : (k : ℝ) / k₀ ≤ (n : ℝ) + 1 := by
    rw [div_le_iff₀ (by exact_mod_cast hk₀pos)]
    have : (k : ℝ) = n * k₀ + j := by exact_mod_cast hk
    have hj' : (j : ℝ) < k₀ := by exact_mod_cast hj
    nlinarith
  have h2 : ρ ^ ((n : ℝ) + 1) ≤ ρ ^ ((k : ℝ) / k₀) :=
    Real.rpow_le_rpow_of_exponent_ge hρpos hρlt.le hexp
  rw [Real.rpow_add hρpos, Real.rpow_one, Real.rpow_natCast] at h2
  calc fupNorm M A k ≤ ρ ^ n := h1
    _ = ρ⁻¹ * (ρ ^ n * ρ) := by field_simp
    _ ≤ ρ⁻¹ * ρ ^ ((k : ℝ) / k₀) := by gcongr

end Decay

end MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
