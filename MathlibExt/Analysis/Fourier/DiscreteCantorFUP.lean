/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import MathlibExt.Analysis.Fourier.DFTMatrix

/-!
# Fractal uncertainty for discrete Cantor sets

Fix a base `M ≥ 1` and an alphabet `A ⊆ {0, …, M-1}`. The discrete Cantor set of depth `k`
is `C_k = {∑_{j<k} a_j M^j : a_j ∈ A} ⊆ {0, …, M^k - 1}`. With `N = M^k` and the unitary
discrete Fourier transform `(F_N u)(y) = N^{-1/2} ∑_x e^{-2π i x y / N} u(x)`, the
*fractal uncertainty principle* (Dyatlov–Jin) asks for `β > 0` with
`‖1_{C_k} F_N 1_{C_k}‖ ≤ C N^{-β}`.

We work with the squared, unnormalised form of that operator inequality:
`FUPBound N X Y K` says that for every `u`,
`∑_{y ∈ Y} |∑_{x ∈ X} e^{-2π i x y / N} u(x)|² ≤ K · N · ∑_{x ∈ X} |u(x)|²`,
that is `‖1_Y F_N 1_X‖² ≤ K`.

## Main results

* `FUPBound.mul`: the Cooley–Tukey factorisation bound. If `X` splits as `X₁ + N₁ X₂` and
  `Y` as `Y₂ + N₂ Y₁`, then the constants multiply.
* `cantorFUP_add`: exact submultiplicativity `‖B_{k+m}‖² ≤ ‖B_k‖² ‖B_m‖²` for the Cantor
  operators `B_k = 1_{C_k} F_{M^k} 1_{C_k}`.
* `fupBound_of_rowSum`: a Schur (row-sum) test for `FUPBound` through the Gram kernel.
* `fivePair_fup`: for `M = 5`, `A = {0, 2}`, the bound `‖B_n‖ ≤ N^{-β₅}` for every `N = 5^n`
  with `β₅ = log (10 / (5 + √5)) / (2 log 5) ≈ 0.10050`, and `β₅ > 1/2 - log 2 / log 5`
  (the trivial exponent `1/2 - δ`, `δ = dim_H C`) in `fivePair_beta_gt_trivial`.
* `middleThirds_fup`: for the middle-thirds set (`M = 3`, `A = {0, 2}`), where the trivial
  exponent `1/2 - δ` is negative, a genuine fractal uncertainty bound
  `‖B_k‖² ≤ (15/14) N^{-2β₃}` for every `N = 3^k`, with `β₃ = log (15/14) / (4 log 3) > 0`.
  The certificate is the row-sum test at depth `2` (`‖B_2‖² ≤ 14/15`).
-/

@[expose] public section

open Finset Complex
open scoped ComplexConjugate Matrix

namespace MathlibExt.Analysis.Fourier.DiscreteCantorFUP

/-! ### The Fourier phase -/

/-- **Unit-circle exponential.** For a real `t`, `expI t = exp (t i)`. -/
noncomputable def expI (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

/-- **Discrete Fourier phase.** For `N, x, y ∈ ℕ`, `phase N x y = e^{-2π i x y / N}`. -/
noncomputable def phase (N x y : ℕ) : ℂ := expI (-(2 * Real.pi * x * y / N))

theorem norm_expI (t : ℝ) : ‖expI t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem norm_phase (N x y : ℕ) : ‖phase N x y‖ = 1 := norm_expI _

theorem expI_add (s t : ℝ) : expI (s + t) = expI s * expI t := by
  simp only [expI, ofReal_add, add_mul, Complex.exp_add]

theorem expI_zero : expI 0 = 1 := by simp [expI]

theorem conj_expI (t : ℝ) : conj (expI t) = expI (-t) := by
  simp only [expI, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg]
  ring_nf

theorem expI_neg_nat_mul_two_pi (n : ℕ) : expI (-(n * (2 * Real.pi))) = 1 := by
  have h : ((-(n * (2 * Real.pi)) : ℝ) : ℂ) * I = -((n : ℂ) * (2 * Real.pi * I)) := by
    push_cast; ring
  rw [expI, h, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]

/-- **Cooley–Tukey phase splitting.** For `N₁, N₂ ≠ 0`,
`e^{-2π i (a + N₁ b)(d + N₂ c)/(N₁N₂)} = e^{-2π i a c/N₁} e^{-2π i b d/N₂} e^{-2π i a d/(N₁N₂)}`. -/
theorem phase_mul_split {N₁ N₂ : ℕ} (h₁ : N₁ ≠ 0) (h₂ : N₂ ≠ 0) (a b c d : ℕ) :
    phase (N₁ * N₂) (a + N₁ * b) (d + N₂ * c) =
      phase N₁ a c * phase N₂ b d * phase (N₁ * N₂) a d := by
  have h₁' : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₁
  have h₂' : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₂
  have key : -(2 * Real.pi * ((a + N₁ * b : ℕ) : ℝ) * ((d + N₂ * c : ℕ) : ℝ) /
      ((N₁ * N₂ : ℕ) : ℝ)) =
      ((-(2 * Real.pi * a * c / N₁)) + (-(2 * Real.pi * b * d / N₂)) +
        (-(2 * Real.pi * a * d / ((N₁ * N₂ : ℕ) : ℝ)))) +
        -(((b * c : ℕ) : ℝ) * (2 * Real.pi)) := by
    push_cast
    field_simp
    ring
  rw [phase, key, expI_add, expI_neg_nat_mul_two_pi, mul_one, expI_add, expI_add]
  rfl

/-! ### The uncertainty bound -/

/-- **Squared fractal uncertainty bound.** For `N ∈ ℕ`, finite `X, Y ⊆ ℕ` and `K ∈ ℝ`,
`FUPBound N X Y K` states `∑_{y∈Y} |∑_{x∈X} e^{-2π i x y/N} u(x)|² ≤ K N ∑_{x∈X} |u(x)|²`
for every `u : ℕ → ℂ`, i.e. `‖1_Y F_N 1_X‖² ≤ K` for the unitary DFT `F_N`. -/
def FUPBound (N : ℕ) (X Y : Finset ℕ) (K : ℝ) : Prop :=
  ∀ u : ℕ → ℂ, ∑ y ∈ Y, ‖∑ x ∈ X, phase N x y * u x‖ ^ 2 ≤ K * N * ∑ x ∈ X, ‖u x‖ ^ 2

theorem FUPBound.mono {N : ℕ} {X Y : Finset ℕ} {K K' : ℝ} (h : FUPBound N X Y K)
    (hK : K ≤ K') : FUPBound N X Y K' := by
  intro u
  refine (h u).trans ?_
  have : 0 ≤ (N : ℝ) * ∑ x ∈ X, ‖u x‖ ^ 2 := by positivity
  nlinarith

private theorem injOn_add_mul {N : ℕ} {S T : Finset ℕ} (hS : ∀ a ∈ S, a < N) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 + N * p.2) ↑(S ×ˢ T) := by
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
  simp only [coe_product, Set.mem_prod, mem_coe] at hab hab'
  simp only at h
  have ha := hS a hab.1
  have ha' := hS a' hab'.1
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le a) ha
  have e1 : (a + N * b) % N = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have e2 : (a' + N * b') % N = a' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha']
  have e3 : (a + N * b) / N = b := by
    rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt ha, zero_add]
  have e4 : (a' + N * b') / N = b' := by
    rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt ha', zero_add]
  rw [h] at e1 e3
  exact Prod.ext (e1.symm.trans e2) (e3.symm.trans e4)

/-- **Factorisation bound for split index sets.** Let `N₁, N₂ ≠ 0`, `X₁ ⊆ [0, N₁)`,
`Y₂ ⊆ [0, N₂)` and `0 ≤ K₁`. If `‖1_{Y₁} F_{N₁} 1_{X₁}‖² ≤ K₁` and
`‖1_{Y₂} F_{N₂} 1_{X₂}‖² ≤ K₂`, then for `X = X₁ + N₁ X₂` and `Y = Y₂ + N₂ Y₁`,
`‖1_Y F_{N₁N₂} 1_X‖² ≤ K₁ K₂`. -/
theorem FUPBound.mul {N₁ N₂ : ℕ} (h₁ : N₁ ≠ 0) (h₂ : N₂ ≠ 0)
    {X₁ Y₁ X₂ Y₂ : Finset ℕ} {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁)
    (hX₁ : ∀ a ∈ X₁, a < N₁) (hY₂ : ∀ d ∈ Y₂, d < N₂)
    (H₁ : FUPBound N₁ X₁ Y₁ K₁) (H₂ : FUPBound N₂ X₂ Y₂ K₂) :
    FUPBound (N₁ * N₂) ((X₁ ×ˢ X₂).image fun p => p.1 + N₁ * p.2)
      ((Y₂ ×ˢ Y₁).image fun p => p.1 + N₂ * p.2) (K₁ * K₂) := by
  intro u
  set v : ℕ → ℕ → ℂ := fun d a =>
    phase (N₁ * N₂) a d * ∑ b ∈ X₂, phase N₂ b d * u (a + N₁ * b) with hv
  have inner : ∀ d c : ℕ,
      ∑ x ∈ (X₁ ×ˢ X₂).image (fun p => p.1 + N₁ * p.2),
          phase (N₁ * N₂) x (d + N₂ * c) * u x =
        ∑ a ∈ X₁, phase N₁ a c * v d a := by
    intro d c
    rw [sum_image (injOn_add_mul hX₁), sum_product]
    refine sum_congr rfl fun a _ => ?_
    simp only [hv, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [phase_mul_split h₁ h₂]
    ring
  have hnv : ∀ d a, ‖v d a‖ = ‖∑ b ∈ X₂, phase N₂ b d * u (a + N₁ * b)‖ := by
    intro d a
    rw [hv, norm_mul, norm_phase, one_mul]
  have hK₁N : 0 ≤ K₁ * N₁ := by positivity
  calc ∑ y ∈ (Y₂ ×ˢ Y₁).image (fun p => p.1 + N₂ * p.2),
          ‖∑ x ∈ (X₁ ×ˢ X₂).image (fun p => p.1 + N₁ * p.2), phase (N₁ * N₂) x y * u x‖ ^ 2
      = ∑ d ∈ Y₂, ∑ c ∈ Y₁, ‖∑ a ∈ X₁, phase N₁ a c * v d a‖ ^ 2 := by
        rw [sum_image (injOn_add_mul hY₂), sum_product]
        refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
        rw [inner]
    _ ≤ ∑ d ∈ Y₂, K₁ * N₁ * ∑ a ∈ X₁, ‖v d a‖ ^ 2 :=
        sum_le_sum fun d _ => H₁ (v d)
    _ = K₁ * N₁ * ∑ a ∈ X₁, ∑ d ∈ Y₂, ‖∑ b ∈ X₂, phase N₂ b d * u (a + N₁ * b)‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
        simp only [hnv]
    _ ≤ K₁ * N₁ * ∑ a ∈ X₁, K₂ * N₂ * ∑ b ∈ X₂, ‖u (a + N₁ * b)‖ ^ 2 := by
        gcongr with a ha
        exact H₂ (fun b => u (a + N₁ * b))
    _ = K₁ * K₂ * ((N₁ * N₂ : ℕ) : ℝ) *
          ∑ x ∈ (X₁ ×ˢ X₂).image (fun p => p.1 + N₁ * p.2), ‖u x‖ ^ 2 := by
        rw [sum_image (injOn_add_mul hX₁), sum_product, ← mul_sum]
        push_cast
        ring

/-! ### Discrete Cantor sets -/

/-- **Discrete Cantor set.** For a base `M ∈ ℕ` and an alphabet `A ⊆ ℕ`, `cantor M A k` is
the set of `∑_{j<k} a_j M^j` with all digits `a_j ∈ A`; `cantor M A 0 = {0}`. -/
def cantor (M : ℕ) (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (cantor M A k ×ˢ A).image fun p => p.1 + M ^ k * p.2

theorem cantor_lt {M : ℕ} {A : Finset ℕ} (hA : ∀ a ∈ A, a < M) :
    ∀ k, ∀ x ∈ cantor M A k, x < M ^ k
  | 0, x, hx => by simp_all [cantor]
  | k + 1, x, hx => by
    simp only [cantor, mem_image, mem_product] at hx
    obtain ⟨⟨y, e⟩, ⟨hy, he⟩, rfl⟩ := hx
    have h1 := cantor_lt hA k y hy
    have h2 := hA e he
    rw [pow_succ]
    calc y + M ^ k * e < M ^ k + M ^ k * e := by omega
      _ = M ^ k * (e + 1) := by ring
      _ ≤ M ^ k * M := Nat.mul_le_mul_left _ h2

/-- **Digit splitting of Cantor sets.** `C_{k+m} = C_k + M^k C_m`. -/
theorem cantor_add (M : ℕ) (A : Finset ℕ) (k : ℕ) :
    ∀ m, cantor M A (k + m) =
      (cantor M A k ×ˢ cantor M A m).image fun p => p.1 + M ^ k * p.2
  | 0 => by
    ext x
    simp [cantor]
  | m + 1 => by
    rw [← Nat.add_assoc]
    ext x
    simp only [cantor, cantor_add M A k m, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨y, e, ⟨⟨a, b, ⟨ha, hb⟩, rfl⟩, he⟩, rfl⟩
      exact ⟨a, b + M ^ m * e, ⟨ha, b, e, ⟨hb, he⟩, rfl⟩, by rw [pow_add]; ring⟩
    · rintro ⟨a, b', ⟨ha, b, e, ⟨hb, he⟩, rfl⟩, rfl⟩
      exact ⟨a + M ^ k * b, e, ⟨⟨a, b, ⟨ha, hb⟩, rfl⟩, he⟩, by rw [pow_add]; ring⟩

/-- **Exact submultiplicativity of Cantor FUP constants.** For `M ≠ 0` and
`A ⊆ [0, M)`, if `‖B_k‖² ≤ K₁` and `‖B_m‖² ≤ K₂` with `K₁ ≥ 0`, where
`B_k = 1_{C_k} F_{M^k} 1_{C_k}`, then `‖B_{k+m}‖² ≤ K₁ K₂`. -/
theorem cantorFUP_add {M : ℕ} {A : Finset ℕ} (hM : M ≠ 0) (hA : ∀ a ∈ A, a < M)
    {k m : ℕ} {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁)
    (H₁ : FUPBound (M ^ k) (cantor M A k) (cantor M A k) K₁)
    (H₂ : FUPBound (M ^ m) (cantor M A m) (cantor M A m) K₂) :
    FUPBound (M ^ (k + m)) (cantor M A (k + m)) (cantor M A (k + m)) (K₁ * K₂) := by
  have h := FUPBound.mul (pow_ne_zero k hM) (pow_ne_zero m hM) hK₁
    (cantor_lt hA k) (cantor_lt hA m) H₁ H₂
  rw [← cantor_add, ← cantor_add, ← pow_add, Nat.add_comm m k] at h
  exact h

theorem fupBound_one_zero : FUPBound 1 {0} {0} 1 := by
  intro u
  simp [phase, expI]

/-- **Iterated Cantor FUP.** Under the hypotheses of `cantorFUP_add`, a depth-`k` bound
`‖B_k‖² ≤ K` gives `‖B_{kn}‖² ≤ K^n` for every `n`. -/
theorem cantorFUP_pow {M : ℕ} {A : Finset ℕ} (hM : M ≠ 0) (hA : ∀ a ∈ A, a < M)
    {k : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (H : FUPBound (M ^ k) (cantor M A k) (cantor M A k) K) :
    ∀ n, FUPBound (M ^ (k * n)) (cantor M A (k * n)) (cantor M A (k * n)) (K ^ n)
  | 0 => by simpa [cantor] using fupBound_one_zero
  | n + 1 => by
    have h := cantorFUP_add hM hA (pow_nonneg hK n) (cantorFUP_pow hM hA hK H n) H
    rwa [← pow_succ, ← Nat.mul_succ] at h

/-! ### The matrix form -/

/-- **Restricted Fourier matrix.** For `N ∈ ℕ` and finite `X, Y ⊆ ℕ`, `restrictedDFT N X Y` is
`1_Y F_N 1_X`, where `F_N = Matrix.dftMatrix N (-1)` has entries `e^{-2π i l j/N}/√N` and the
indicators act as diagonal matrices on `Fin N`. -/
noncomputable def restrictedDFT (N : ℕ) (X Y : Finset ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun l : Fin N => if (l : ℕ) ∈ Y then (1 : ℂ) else 0) *
    Matrix.dftMatrix N (-1) *
      Matrix.diagonal (fun j : Fin N => if (j : ℕ) ∈ X then (1 : ℂ) else 0)

theorem dftMatrix_neg_one_apply (N : ℕ) (l j : Fin N) :
    Matrix.dftMatrix N (-1) l j = (Real.sqrt N : ℂ)⁻¹ * phase N j l := by
  rw [Matrix.dftMatrix_apply, phase, expI, div_eq_inv_mul]
  congr 2
  push_cast
  ring

/-- **Matrix form of the uncertainty bound.** For `N ∈ ℕ`, finite `X, Y ⊆ ℕ` and `0 ≤ K`, if
`FUPBound N X Y K` then `‖(1_Y F_N 1_X) v‖² ≤ K ‖v‖²` for every `v : Fin N → ℂ`, with
`F_N = Matrix.dftMatrix N (-1)` the unitary DFT. -/
theorem FUPBound.restrictedDFT_mulVec {N : ℕ} {X Y : Finset ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h : FUPBound N X Y K) (v : Fin N → ℂ) :
    ∑ l, ‖(restrictedDFT N X Y *ᵥ v) l‖ ^ 2 ≤ K * ∑ l, ‖v l‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set u : ℕ → ℂ := fun x => if hx : x < N then v ⟨x, hx⟩ else 0 with hu
  set S : ℕ → ℂ := fun y => ∑ x ∈ X, phase N x y * u x with hS
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : ‖((Real.sqrt N : ℝ) : ℂ)⁻¹‖ ^ 2 = (N : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hNr.le]
  -- the inner sum over `Fin N` is the sum over `X`
  have hin : ∀ l : Fin N, ∑ j : Fin N, Matrix.dftMatrix N (-1) l j *
      ((if (j : ℕ) ∈ X then (1 : ℂ) else 0) * v j) =
      ((Real.sqrt N : ℝ) : ℂ)⁻¹ * S l := by
    intro l
    simp only [dftMatrix_neg_one_apply, hS, mul_sum]
    have hv : ∀ j : Fin N, v j = u j := fun j => by simp [hu, j.isLt]
    simp only [hv]
    rw [Fin.sum_univ_eq_sum_range (fun j => ((Real.sqrt N : ℝ) : ℂ)⁻¹ * phase N j l *
      ((if j ∈ X then (1 : ℂ) else 0) * u j)) N]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [← sum_filter]
    have hsub : ∑ x ∈ X, ((Real.sqrt N : ℝ) : ℂ)⁻¹ * (phase N x l * u x) =
        ∑ x ∈ X.filter (· < N), ((Real.sqrt N : ℝ) : ℂ)⁻¹ * (phase N x l * u x) := by
      rw [sum_filter_of_ne]
      intro x _ hx
      by_contra hlt
      apply hx
      simp [hu, hlt]
    rw [hsub]
    refine sum_congr ?_ fun x _ => by ring
    ext x
    simp [and_comm]
  have hrow : ∀ l : Fin N, ‖(restrictedDFT N X Y *ᵥ v) l‖ ^ 2 =
      if (l : ℕ) ∈ Y then (N : ℝ)⁻¹ * ‖S l‖ ^ 2 else 0 := by
    intro l
    have hD : Matrix.diagonal (fun j : Fin N => if (j : ℕ) ∈ X then (1 : ℂ) else 0) *ᵥ v =
        fun j : Fin N => (if (j : ℕ) ∈ X then (1 : ℂ) else 0) * v j :=
      funext fun j => Matrix.mulVec_diagonal _ _ _
    rw [restrictedDFT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
      hD]
    simp only [Matrix.mulVec, dotProduct]
    rw [hin l]
    split_ifs
    · rw [one_mul, norm_mul, mul_pow, hsq]
    · simp
  have hY : ∑ l : Fin N, (if (l : ℕ) ∈ Y then (N : ℝ)⁻¹ * ‖S l‖ ^ 2 else 0) ≤
      (N : ℝ)⁻¹ * ∑ y ∈ Y, ‖S y‖ ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => if l ∈ Y then (N : ℝ)⁻¹ * ‖S l‖ ^ 2 else 0) N,
      ← sum_filter, ← mul_sum]
    gcongr
    · intro y hy
      exact (mem_filter.mp hy).2
  have hX : ∑ x ∈ X, ‖u x‖ ^ 2 ≤ ∑ l : Fin N, ‖v l‖ ^ 2 := by
    have hv : ∀ l : Fin N, ‖v l‖ ^ 2 = ‖u l‖ ^ 2 := fun l => by simp [hu, l.isLt]
    simp only [hv]
    rw [Fin.sum_univ_eq_sum_range (fun x => ‖u x‖ ^ 2) N]
    calc ∑ x ∈ X, ‖u x‖ ^ 2 = ∑ x ∈ X.filter (· < N), ‖u x‖ ^ 2 := by
          rw [sum_filter_of_ne]
          intro x _ hx
          by_contra hlt
          apply hx
          simp [hu, hlt]
      _ ≤ ∑ x ∈ range N, ‖u x‖ ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro x hx
            simpa using (mem_filter.mp hx).2
          · exact fun _ _ _ => sq_nonneg _
  calc ∑ l, ‖(restrictedDFT N X Y *ᵥ v) l‖ ^ 2
      = ∑ l : Fin N, (if (l : ℕ) ∈ Y then (N : ℝ)⁻¹ * ‖S l‖ ^ 2 else 0) :=
        sum_congr rfl fun l _ => hrow l
    _ ≤ (N : ℝ)⁻¹ * ∑ y ∈ Y, ‖S y‖ ^ 2 := hY
    _ ≤ (N : ℝ)⁻¹ * (K * N * ∑ x ∈ X, ‖u x‖ ^ 2) := by
        gcongr
        exact h u
    _ = K * ∑ x ∈ X, ‖u x‖ ^ 2 := by
        field_simp
    _ ≤ K * ∑ l, ‖v l‖ ^ 2 := by gcongr

/-! ### A row-sum (Schur) test -/

/-- **Gram kernel of a restricted DFT.** For `N ∈ ℕ`, finite `Y ⊆ ℕ` and `x, x' ∈ ℕ`,
`gram N Y x x' = ∑_{y∈Y} e^{-2π i x y/N} \overline{e^{-2π i x' y/N}}`. -/
noncomputable def gram (N : ℕ) (Y : Finset ℕ) (x x' : ℕ) : ℂ :=
  ∑ y ∈ Y, phase N x y * conj (phase N x' y)

theorem conj_gram (N : ℕ) (Y : Finset ℕ) (x x' : ℕ) :
    conj (gram N Y x x') = gram N Y x' x := by
  simp only [gram, map_sum, map_mul, Complex.conj_conj]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem norm_gram_comm (N : ℕ) (Y : Finset ℕ) (x x' : ℕ) :
    ‖gram N Y x x'‖ = ‖gram N Y x' x‖ := by
  rw [← conj_gram, Complex.norm_conj]

/-- **Row-sum test.** For `N ∈ ℕ`, finite `X, Y ⊆ ℕ` and `K ∈ ℝ`, if every row of the Gram
kernel satisfies `∑_{x'∈X} |gram N Y x x'| ≤ K N` for `x ∈ X`, then
`‖1_Y F_N 1_X‖² ≤ K`. -/
theorem fupBound_of_rowSum {N : ℕ} {X Y : Finset ℕ} {K : ℝ}
    (h : ∀ x ∈ X, ∑ x' ∈ X, ‖gram N Y x x'‖ ≤ K * N) : FUPBound N X Y K := by
  intro u
  have expand : ∀ y, ‖∑ x ∈ X, phase N x y * u x‖ ^ 2 =
      (∑ x ∈ X, ∑ x' ∈ X, (phase N x y * u x) * conj (phase N x' y * u x')).re := by
    intro y
    rw [← sum_mul_sum, ← map_sum, Complex.mul_conj']
    norm_cast
  have regroup : ∑ y ∈ Y, ∑ x ∈ X, ∑ x' ∈ X,
      (phase N x y * u x) * conj (phase N x' y * u x') =
      ∑ x ∈ X, ∑ x' ∈ X, u x * conj (u x') * gram N Y x x' := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x' _ => ?_
    simp only [gram, mul_sum, map_mul]
    refine sum_congr rfl fun y _ => ?_
    ring
  have amgm : ∀ x x', ‖u x‖ * ‖u x'‖ * ‖gram N Y x x'‖ ≤
      (‖u x‖ ^ 2 / 2) * ‖gram N Y x x'‖ + (‖u x'‖ ^ 2 / 2) * ‖gram N Y x x'‖ := by
    intro x x'
    have hg : 0 ≤ ‖gram N Y x x'‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖u x‖ - ‖u x'‖)]
  calc ∑ y ∈ Y, ‖∑ x ∈ X, phase N x y * u x‖ ^ 2
      = (∑ x ∈ X, ∑ x' ∈ X, u x * conj (u x') * gram N Y x x').re := by
        simp only [expand, ← Complex.re_sum, regroup]
    _ ≤ ‖∑ x ∈ X, ∑ x' ∈ X, u x * conj (u x') * gram N Y x x'‖ := Complex.re_le_norm _
    _ ≤ ∑ x ∈ X, ∑ x' ∈ X, ‖u x‖ * ‖u x'‖ * ‖gram N Y x x'‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x' _ => ?_))
        rw [norm_mul, norm_mul, Complex.norm_conj]
    _ ≤ ∑ x ∈ X, ∑ x' ∈ X,
          ((‖u x‖ ^ 2 / 2) * ‖gram N Y x x'‖ + (‖u x'‖ ^ 2 / 2) * ‖gram N Y x x'‖) :=
        sum_le_sum fun x _ => sum_le_sum fun x' _ => amgm x x'
    _ = ∑ x ∈ X, (‖u x‖ ^ 2 / 2) * ∑ x' ∈ X, ‖gram N Y x x'‖ +
          ∑ x' ∈ X, (‖u x'‖ ^ 2 / 2) * ∑ x ∈ X, ‖gram N Y x' x‖ := by
        simp only [sum_add_distrib, mul_sum]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun x' _ => sum_congr rfl fun x _ => by rw [norm_gram_comm]
    _ ≤ ∑ x ∈ X, (‖u x‖ ^ 2 / 2) * (K * N) + ∑ x' ∈ X, (‖u x'‖ ^ 2 / 2) * (K * N) := by
        gcongr with x hx x hx
        · exact h x hx
        · exact h x hx
    _ = K * N * ∑ x ∈ X, ‖u x‖ ^ 2 := by
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun x _ => by ring

/-! ### Gram kernels of two- and four-point frequency sets -/

theorem phase_mul_conj (N x x' y : ℕ) :
    phase N x y * conj (phase N x' y) =
      expI (y * (2 * Real.pi * ((x' : ℝ) - x) / N)) := by
  rw [phase, phase, conj_expI, ← expI_add]
  congr 1
  ring

theorem two_cos_eq_expI (θ : ℝ) : ((2 * Real.cos θ : ℝ) : ℂ) = expI θ + expI (-θ) := by
  rw [ofReal_mul, ofReal_cos, Complex.cos, expI, expI]
  push_cast
  ring_nf

theorem one_add_expI_two_mul (θ : ℝ) :
    1 + expI (2 * θ) = expI θ * ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [two_cos_eq_expI, mul_add, ← expI_add, ← expI_add]
  ring_nf
  rw [expI_zero]
  ring

theorem norm_one_add_expI_two_mul (θ : ℝ) : ‖1 + expI (2 * θ)‖ = 2 * |Real.cos θ| := by
  rw [one_add_expI_two_mul, norm_mul, norm_expI, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_two]

/-- **Gram kernel for the frequency set `{0, 2}`.** With `θ = 2π (x' - x)/N`,
`|gram N {0,2} x x'| = 2 |cos θ|`. -/
theorem norm_gram_pair (N x x' : ℕ) :
    ‖gram N {0, 2} x x'‖ = 2 * |Real.cos (2 * Real.pi * ((x' : ℝ) - x) / N)| := by
  set θ := 2 * Real.pi * ((x' : ℝ) - x) / N with hθ
  have h : gram N {0, 2} x x' = 1 + expI (2 * θ) := by
    simp only [gram, phase_mul_conj]
    rw [sum_pair (by decide)]
    simp [expI_zero, hθ]
  rw [h, norm_one_add_expI_two_mul]

/-- **Gram kernel for the frequency set `{0, 2, 6, 8}`.** With `θ = 2π (x' - x)/N`,
`|gram N {0,2,6,8} x x'| = 4 |cos θ| |cos 3θ|`. -/
theorem norm_gram_quad (N x x' : ℕ) :
    ‖gram N {0, 2, 6, 8} x x'‖ =
      4 * |Real.cos (2 * Real.pi * ((x' : ℝ) - x) / N)| *
        |Real.cos (3 * (2 * Real.pi * ((x' : ℝ) - x) / N))| := by
  set θ := 2 * Real.pi * ((x' : ℝ) - x) / N with hθ
  have h : gram N {0, 2, 6, 8} x x' = (1 + expI (2 * θ)) * (1 + expI (2 * (3 * θ))) := by
    simp only [gram, phase_mul_conj]
    rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
    have e8 : expI (8 * θ) = expI (2 * θ) * expI (2 * (3 * θ)) := by
      rw [← expI_add]; ring_nf
    simp only [Nat.cast_zero, zero_mul, expI_zero, Nat.cast_ofNat, ← hθ]
    rw [e8, show (6 : ℝ) * θ = 2 * (3 * θ) by ring]
    ring
  rw [h, norm_mul, norm_one_add_expI_two_mul, norm_one_add_expI_two_mul]
  ring

/-! ### Base 5, digits `{0, 2}` -/

theorem cantor_five_one : cantor 5 {0, 2} 1 = {0, 2} := by decide

theorem abs_cos_four_pi_div_five : |Real.cos (2 * Real.pi * 2 / 5)| = (1 + √5) / 4 := by
  rw [show 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, abs_neg,
    Real.cos_pi_div_five, abs_of_pos (by positivity)]

/-- **Depth-one certificate for `M = 5`, `A = {0, 2}`.** `‖B_1‖² ≤ (5 + √5)/10`. -/
theorem fivePair_depth_one :
    FUPBound (5 ^ 1) (cantor 5 {0, 2} 1) (cantor 5 {0, 2} 1) ((5 + √5) / 10) := by
  rw [cantor_five_one]
  apply fupBound_of_rowSum
  intro x hx
  simp only [norm_gram_pair]
  rw [sum_pair (by decide)]
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · norm_num
    rw [abs_cos_four_pi_div_five]
    linarith
  · norm_num
    rw [neg_div, Real.cos_neg, abs_cos_four_pi_div_five]
    linarith

/-- **All depths for `M = 5`, `A = {0, 2}`.** `‖B_n‖² ≤ ((5 + √5)/10)^n` for every `n`. -/
theorem fivePair_fup_pow (n : ℕ) :
    FUPBound (5 ^ n) (cantor 5 {0, 2} n) (cantor 5 {0, 2} n) (((5 + √5) / 10) ^ n) := by
  have h := cantorFUP_pow (by norm_num) (by decide) (by positivity) fivePair_depth_one n
  simpa only [one_mul] using h

/-- **FUP exponent for `M = 5`, `A = {0, 2}`.** `β₅ = log (10/(5+√5)) / (2 log 5)`,
numerically `0.10050…`. -/
noncomputable def betaFive : ℝ := Real.log (10 / (5 + √5)) / (2 * Real.log 5)

/-- **Fractal uncertainty for `M = 5`, `A = {0, 2}`.** For every `n`, with `N = 5^n`,
`‖1_{C_n} F_N 1_{C_n}‖² ≤ N^{-2β₅}`, i.e. `‖1_{C_n} F_N 1_{C_n}‖ ≤ N^{-β₅}`. -/
theorem fivePair_fup (n : ℕ) :
    FUPBound (5 ^ n) (cantor 5 {0, 2} n) (cantor 5 {0, 2} n)
      (((5 ^ n : ℕ) : ℝ) ^ (-(2 * betaFive))) := by
  have hr : 0 < (5 + √5) / 10 := by positivity
  have h5 : Real.log 5 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e : ((5 ^ n : ℕ) : ℝ) ^ (-(2 * betaFive)) = ((5 + √5) / 10) ^ n := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.rpow_natCast,
      Real.rpow_def_of_pos hr]
    congr 1
    rw [Nat.cast_pow, Real.log_pow, betaFive, show (5 + √5) / 10 = (10 / (5 + √5))⁻¹ by
      rw [inv_div], Real.log_inv]
    push_cast
    field_simp
  rw [e]
  exact fivePair_fup_pow n

/-- **The `M = 5` exponent beats the trivial one.** With `δ = log 2 / log 5` the dimension of
the Cantor set, `β₅ > 1/2 - δ` (`0.10050… > 0.06932…`); equivalently `(5 + √5)/10 < 4/5`. -/
theorem fivePair_beta_gt_trivial : 1 / 2 - Real.log 2 / Real.log 5 < betaFive := by
  have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hs : √5 < 3 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : Real.log (5 / 4) < Real.log (10 / (5 + √5)) := by
    apply Real.log_lt_log (by norm_num)
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have e4 : Real.log (5 / 4) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    push_cast
    ring
  have lhs : 1 / 2 - Real.log 2 / Real.log 5 = Real.log (5 / 4) / (2 * Real.log 5) := by
    rw [e4]
    field_simp
  rw [lhs, betaFive]
  exact div_lt_div_of_pos_right hlt (by positivity)

/-! ### Middle-thirds Cantor set: base 3, digits `{0, 2}` -/

theorem cantor_three_one : cantor 3 {0, 2} 1 = {0, 2} := by decide

theorem cantor_three_two : cantor 3 {0, 2} 2 = {0, 2, 6, 8} := by decide

private theorem cos_three_mul_two : Real.cos (3 * (2 * Real.pi * 2 / 9)) = -(1 / 2) := by
  rw [show 3 * (2 * Real.pi * 2 / 9) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]

private theorem cos_three_mul_four : Real.cos (3 * (2 * Real.pi * 4 / 9)) = -(1 / 2) := by
  rw [show 3 * (2 * Real.pi * 4 / 9) = (Real.pi - Real.pi / 3) + ((1 : ℕ) : ℝ) * (2 * Real.pi) by
    push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]

private theorem cos_six : Real.cos (2 * Real.pi * 6 / 9) = -(1 / 2) := by
  rw [show 2 * Real.pi * 6 / 9 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]

private theorem cos_three_mul_eight : Real.cos (3 * (2 * Real.pi * 8 / 9)) = -(1 / 2) := by
  rw [show 3 * (2 * Real.pi * 8 / 9) = (Real.pi / 3 + Real.pi) + ((2 : ℕ) : ℝ) * (2 * Real.pi) by
    push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_three]

private theorem abs_cos_two_le : |Real.cos (2 * Real.pi * 2 / 9)| ≤ Real.pi / 18 := by
  have hp := Real.pi_pos
  rw [show 2 * Real.pi * 2 / 9 = Real.pi / 2 - Real.pi / 18 by ring, Real.cos_pi_div_two_sub,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))]
  exact Real.sin_le (by positivity)

private theorem quad_two :
    4 * |Real.cos (2 * Real.pi * 2 / 9)| * |Real.cos (3 * (2 * Real.pi * 2 / 9))| ≤
      Real.pi / 9 := by
  rw [cos_three_mul_two]
  have := abs_cos_two_le
  norm_num
  linarith

private theorem quad_four :
    4 * |Real.cos (2 * Real.pi * 4 / 9)| * |Real.cos (3 * (2 * Real.pi * 4 / 9))| ≤ 2 := by
  rw [cos_three_mul_four]
  have := Real.abs_cos_le_one (2 * Real.pi * 4 / 9)
  norm_num
  linarith

private theorem quad_six :
    4 * |Real.cos (2 * Real.pi * 6 / 9)| * |Real.cos (3 * (2 * Real.pi * 6 / 9))| ≤ 2 := by
  rw [cos_six]
  have := Real.abs_cos_le_one (3 * (2 * Real.pi * 6 / 9))
  norm_num
  linarith

private theorem quad_eight :
    4 * |Real.cos (2 * Real.pi * 8 / 9)| * |Real.cos (3 * (2 * Real.pi * 8 / 9))| ≤ 2 := by
  rw [cos_three_mul_eight]
  have := Real.abs_cos_le_one (2 * Real.pi * 8 / 9)
  norm_num
  linarith

/-- **Depth-two certificate for the middle-thirds set.** `‖B_2‖² ≤ 14/15`, by the row-sum
test: each row of the `4 × 4` Gram kernel sums to at most `4 + π/9 + 2 + 2 ≤ 9 · 14/15`. -/
theorem middleThirds_depth_two :
    FUPBound (3 ^ 2) (cantor 3 {0, 2} 2) (cantor 3 {0, 2} 2) (14 / 15) := by
  rw [cantor_three_two]
  apply fupBound_of_rowSum
  intro x hx
  simp only [norm_gram_quad]
  rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  simp only [mem_insert, mem_singleton] at hx
  have hpi : Real.pi < 63 / 20 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;>
    try simp only [neg_div, mul_neg, Real.cos_neg]
  all_goals
    linarith [quad_two, quad_four, quad_six, quad_eight]

/-- **Depth-one bound for the middle-thirds set.** `‖B_1‖² ≤ 1`. -/
theorem middleThirds_depth_one :
    FUPBound (3 ^ 1) (cantor 3 {0, 2} 1) (cantor 3 {0, 2} 1) 1 := by
  rw [cantor_three_one]
  apply fupBound_of_rowSum
  intro x hx
  simp only [norm_gram_pair]
  rw [sum_pair (by decide)]
  have hc : Real.cos (2 * Real.pi * 2 / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> norm_num <;> try simp only [neg_div, Real.cos_neg]
  all_goals rw [hc]; norm_num

/-- **All depths for the middle-thirds set.** `‖B_k‖² ≤ (14/15)^{⌊k/2⌋}` for every `k`. -/
theorem middleThirds_fup_pow (k : ℕ) :
    FUPBound (3 ^ k) (cantor 3 {0, 2} k) (cantor 3 {0, 2} k) ((14 / 15) ^ (k / 2)) := by
  have hpow := cantorFUP_pow (by norm_num) (by decide) (by norm_num) middleThirds_depth_two
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [show 2 * n / 2 = n by omega]
    exact hpow n
  · have h := cantorFUP_add (by norm_num) (by decide) (by positivity) (hpow n)
      middleThirds_depth_one
    rw [show (2 * n + 1) / 2 = n by omega]
    simpa only [mul_one] using h

/-- **FUP exponent for the middle-thirds set.** `β₃ = log (15/14) / (4 log 3)`,
numerically `0.0157…`. -/
noncomputable def betaThree : ℝ := Real.log (15 / 14) / (4 * Real.log 3)

theorem betaThree_pos : 0 < betaThree := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h : 0 < Real.log (15 / 14) := Real.log_pos (by norm_num)
  unfold betaThree
  positivity

/-- **Fractal uncertainty for the middle-thirds Cantor set.** For every `k`, with `N = 3^k`,
`‖1_{C_k} F_N 1_{C_k}‖² ≤ (15/14) N^{-2β₃}` with `β₃ = log (15/14)/(4 log 3) > 0`. The
trivial exponent `1/2 - log 2/log 3` is negative here, so this is a genuine gain. -/
theorem middleThirds_fup (k : ℕ) :
    FUPBound (3 ^ k) (cantor 3 {0, 2} k) (cantor 3 {0, 2} k)
      (15 / 14 * ((3 ^ k : ℕ) : ℝ) ^ (-(2 * betaThree))) := by
  have hr : (0 : ℝ) < 14 / 15 := by norm_num
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e : ((3 ^ k : ℕ) : ℝ) ^ (-(2 * betaThree)) = (14 / 15 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hr]
    congr 1
    rw [Nat.cast_pow, Real.log_pow, betaThree, show (14 / 15 : ℝ) = (15 / 14)⁻¹ by norm_num,
      Real.log_inv]
    field_simp
    ring_nf
  refine (middleThirds_fup_pow k).mono ?_
  rw [e]
  have hk : (k : ℝ) / 2 ≤ ((k / 2 : ℕ) : ℝ) + 1 := by
    have : k ≤ 2 * (k / 2) + 1 := by omega
    have : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hmono : (14 / 15 : ℝ) ^ (((k / 2 : ℕ) : ℝ) + 1) ≤ (14 / 15 : ℝ) ^ ((k : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hr (by norm_num) hk
  rw [Real.rpow_add hr, Real.rpow_natCast, Real.rpow_one] at hmono
  nlinarith [pow_nonneg hr.le (k / 2)]

/-! ### Headline statements in matrix form -/

/-- **Fractal uncertainty for `M = 5`, `A = {0, 2}`, matrix form.** For every `n`, with
`N = 5^n` and `C_n` the Cantor set, `‖(1_{C_n} F_N 1_{C_n}) v‖² ≤ N^{-2β₅} ‖v‖²` for every
`v : Fin N → ℂ`, where `F_N = Matrix.dftMatrix N (-1)`. -/
theorem fivePair_fup_matrix (n : ℕ) (v : Fin (5 ^ n) → ℂ) :
    ∑ l, ‖(restrictedDFT (5 ^ n) (cantor 5 {0, 2} n) (cantor 5 {0, 2} n) *ᵥ v) l‖ ^ 2 ≤
      ((5 ^ n : ℕ) : ℝ) ^ (-(2 * betaFive)) * ∑ l, ‖v l‖ ^ 2 :=
  (fivePair_fup n).restrictedDFT_mulVec (by positivity) v

/-- **Fractal uncertainty for the middle-thirds set, matrix form.** For every `k`, with
`N = 3^k`, `‖(1_{C_k} F_N 1_{C_k}) v‖² ≤ (15/14) N^{-2β₃} ‖v‖²` for every `v : Fin N → ℂ`,
where `F_N = Matrix.dftMatrix N (-1)` and `β₃ = log (15/14)/(4 log 3) > 0`. -/
theorem middleThirds_fup_matrix (k : ℕ) (v : Fin (3 ^ k) → ℂ) :
    ∑ l, ‖(restrictedDFT (3 ^ k) (cantor 3 {0, 2} k) (cantor 3 {0, 2} k) *ᵥ v) l‖ ^ 2 ≤
      15 / 14 * ((3 ^ k : ℕ) : ℝ) ^ (-(2 * betaThree)) * ∑ l, ‖v l‖ ^ 2 :=
  (middleThirds_fup k).restrictedDFT_mulVec (by positivity) v

end MathlibExt.Analysis.Fourier.DiscreteCantorFUP
