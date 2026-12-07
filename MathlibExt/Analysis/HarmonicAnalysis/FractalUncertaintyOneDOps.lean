/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
public import Mathlib.Analysis.Subadditive

/-!
# Operations on the discrete Cantor fractal uncertainty norm

Let `r_k = fupNorm M A k = ‖𝟙_{C_k} F_{M^k} 𝟙_{C_k}‖` be the fractal uncertainty norm of the
discrete Cantor set `C_k = cantorSet M A k`. We prove:

* `cantorSet_mono`, `fupNorm_mono_alphabet`: `r_k` is monotone in the alphabet `A`;
* `fupNorm_reflectAlphabet`: `r_k` is invariant under the digit reflection `a ↦ M - 1 - a`, which
  maps `C_k(A)` onto `C_k(reflectAlphabet M A)` by `x ↦ M^k - 1 - x`;
* `fupNorm_antitone`, `fupNorm_mul_nat_le`: `r_k` is antitone in `k` and `r_{mk} ≤ r_k ^ m`;
* `fupNorm_pos`: `r_k > 0` for a nonempty alphabet (point-mass lower bound `1 ≤ r_k² M^k`);
* `tendsto_neg_log_fupNorm_div`: **Fekete's lemma** for the subadditive sequence `log r_k` gives
  the asymptotic exponent `fupExponent M A = lim_k (-log r_k) / (k log M)`;
* `fupExponent_pos`: the exponent is positive when a digit is missing;
* `rpow_neg_fupExponent_le_fupNorm`: `N^{-β} ≤ r_k` for `N = M^k` and `β = fupExponent M A`,
  so `fupExponent M A` is the optimal exponent in the fractal uncertainty principle.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

open Finset

variable {M : ℕ} {A : Finset ℕ}

section Alphabet

/-- The Cantor sets are monotone in the alphabet. -/
theorem cantorSet_mono {A B : Finset ℕ} (hAB : A ⊆ B) (k : ℕ) :
    cantorSet M A k ⊆ cantorSet M B k := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    simp only [cantorSet]
    exact Finset.image_subset_image (Finset.product_subset_product hAB ih)

/-- An admissible constant for a larger alphabet is admissible for a smaller one. -/
theorem IsFUPBound.of_subset {A B : Finset ℕ} (hAB : A ⊆ B) {k : ℕ} {c : ℝ}
    (h : IsFUPBound M B k c) : IsFUPBound M A k c := by
  intro u
  have hsub := cantorSet_mono (M := M) hAB k
  set v : ℕ → ℂ := fun x => if x ∈ cantorSet M A k then u x else 0 with hv
  have hdft : ∀ ξ, cantorDFT M B k v ξ = cantorDFT M A k u ξ := by
    intro ξ
    simp only [cantorDFT]
    symm
    refine Finset.sum_subset_zero_on_sdiff hsub (fun x hx => ?_) (fun x hx => ?_)
    · simp [hv, (Finset.mem_sdiff.mp hx).2]
    · simp [hv, hx]
  have hnorm : ∑ x ∈ cantorSet M B k, ‖v x‖ ^ 2 = ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := by
    symm
    refine Finset.sum_subset_zero_on_sdiff hsub (fun x hx => ?_) (fun x hx => ?_)
    · simp [hv, (Finset.mem_sdiff.mp hx).2]
    · simp [hv, hx]
  calc ∑ ξ ∈ cantorSet M A k, ‖cantorDFT M A k u ξ‖ ^ 2
      ≤ ∑ ξ ∈ cantorSet M B k, ‖cantorDFT M A k u ξ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ ξ ∈ cantorSet M B k, ‖cantorDFT M B k v ξ‖ ^ 2 := by simp only [hdft]
    _ ≤ c ^ 2 * (M : ℝ) ^ k * ∑ x ∈ cantorSet M B k, ‖v x‖ ^ 2 := h v
    _ = c ^ 2 * (M : ℝ) ^ k * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := by rw [hnorm]

/-- **Alphabet monotonicity**: `A ⊆ B` implies `r_k(A) ≤ r_k(B)`. -/
theorem fupNorm_mono_alphabet {A B : Finset ℕ} (hAB : A ⊆ B) (hB : ∀ b ∈ B, b < M) (k : ℕ) :
    fupNorm M A k ≤ fupNorm M B k :=
  fupNorm_le (fupNorm_nonneg k) ((isFUPBound_fupNorm hB k).of_subset hAB)

end Alphabet

section Reflection

/-- The reflected alphabet `{M - 1 - a : a ∈ A}`. -/
def reflectAlphabet (M : ℕ) (A : Finset ℕ) : Finset ℕ := A.image fun a => M - 1 - a

theorem lt_of_mem_reflectAlphabet (hA : ∀ a ∈ A, a < M) : ∀ b ∈ reflectAlphabet M A, b < M := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  have := hA a ha
  omega

theorem reflectAlphabet_reflectAlphabet (hA : ∀ a ∈ A, a < M) :
    reflectAlphabet M (reflectAlphabet M A) = A := by
  ext b
  simp only [reflectAlphabet, mem_image]
  constructor
  · rintro ⟨c, ⟨a, ha, rfl⟩, rfl⟩
    have := hA a ha
    rwa [show M - 1 - (M - 1 - a) = a by omega]
  · intro hb
    have := hA b hb
    exact ⟨M - 1 - b, ⟨b, hb, rfl⟩, by omega⟩

/-- Reflecting every digit reflects the Cantor set: `C_k(M - 1 - A) = M^k - 1 - C_k(A)`. -/
theorem cantorSet_reflectAlphabet (hA : ∀ a ∈ A, a < M) (k : ℕ) :
    cantorSet M (reflectAlphabet M A) k = (cantorSet M A k).image fun x => M ^ k - 1 - x := by
  induction k with
  | zero => simp [cantorSet]
  | succ k ih =>
    have key : ∀ a ∈ A, ∀ y ∈ cantorSet M A k,
        (M - 1 - a) + M * (M ^ k - 1 - y) = M ^ (k + 1) - 1 - (a + M * y) := by
      intro a ha y hy
      have h1 := hA a ha
      have h2 := lt_of_mem_cantorSet hA hy
      have h3 : M ^ (k + 1) = M * M ^ k := pow_succ' M k
      have h4 : M * (M ^ k - 1 - y) + M * y + M = M * M ^ k := by
        rw [← mul_add, ← mul_add_one, show M ^ k - 1 - y + y + 1 = M ^ k by omega]
      omega
    simp only [cantorSet]
    rw [ih]
    ext z
    simp only [reflectAlphabet, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨b, w, ⟨⟨a, ha, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
      exact ⟨a + M * y, ⟨a, y, ⟨ha, hy⟩, rfl⟩, (key a ha y hy).symm⟩
    · rintro ⟨x, ⟨a, y, ⟨ha, hy⟩, rfl⟩, rfl⟩
      exact ⟨M - 1 - a, M ^ k - 1 - y, ⟨⟨a, ha, rfl⟩, ⟨y, hy, rfl⟩⟩, key a ha y hy⟩

theorem ephase_intCast (n : ℤ) : ephase n = 1 := by
  rw [ephase, Complex.exp_eq_one_iff]
  exact ⟨-n, by push_cast; ring⟩

/-- The phase of the reflected pair `(N - 1 - x, N - 1 - ξ)`. -/
theorem ephase_reflect {N x ξ : ℕ} (hx : x < N) (hξ : ξ < N) :
    ephase (((N - 1 - x : ℕ) : ℝ) * ((N - 1 - ξ : ℕ) : ℝ) / N) =
      ephase ((1 + (ξ : ℝ)) / N) * (ephase ((x : ℝ) / N) * ephase ((x : ℝ) * ξ / N)) := by
  have hN : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hx
    exact this.ne'
  have hsplit : ((N - 1 - x : ℕ) : ℝ) * ((N - 1 - ξ : ℕ) : ℝ) / N =
      ((1 + (ξ : ℝ)) / N + ((x : ℝ) / N + (x : ℝ) * ξ / N)) +
        (((N : ℤ) - 2 - x - ξ : ℤ) : ℝ) := by
    rw [Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (by omega : 1 + x ≤ N),
      Nat.cast_sub (by omega : 1 + ξ ≤ N)]
    push_cast
    field_simp
    ring
  rw [hsplit, ephase_add, ephase_add, ephase_add, ephase_intCast, mul_one]

/-- Admissible constants transfer to the reflected alphabet. -/
theorem IsFUPBound.reflect (hA : ∀ a ∈ A, a < M) {k : ℕ} {c : ℝ} (h : IsFUPBound M A k c) :
    IsFUPBound M (reflectAlphabet M A) k c := by
  intro u
  have hinj : Set.InjOn (fun x => M ^ k - 1 - x) (cantorSet M A k : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := lt_of_mem_cantorSet hA (mem_coe.mp hx)
    have h2 := lt_of_mem_cantorSet hA (mem_coe.mp hy)
    have h3 : M ^ k - 1 - x = M ^ k - 1 - y := hxy
    omega
  set w : ℕ → ℂ := fun x => ephase ((x : ℝ) / (M : ℝ) ^ k) * u (M ^ k - 1 - x) with hw
  have hdft : ∀ ξ ∈ cantorSet M A k,
      ‖cantorDFT M (reflectAlphabet M A) k u (M ^ k - 1 - ξ)‖ = ‖cantorDFT M A k w ξ‖ := by
    intro ξ hξ
    have hξN := lt_of_mem_cantorSet hA hξ
    have hph : ∀ x ∈ cantorSet M A k,
        ephase (((M ^ k - 1 - x : ℕ) : ℝ) * ((M ^ k - 1 - ξ : ℕ) : ℝ) / (M : ℝ) ^ k) =
          ephase ((1 + (ξ : ℝ)) / (M : ℝ) ^ k) *
            (ephase ((x : ℝ) / (M : ℝ) ^ k) * ephase ((x : ℝ) * ξ / (M : ℝ) ^ k)) := by
      intro x hx
      have e := ephase_reflect (lt_of_mem_cantorSet hA hx) hξN
      rwa [Nat.cast_pow] at e
    have hD : cantorDFT M (reflectAlphabet M A) k u (M ^ k - 1 - ξ) =
        ephase ((1 + (ξ : ℝ)) / (M : ℝ) ^ k) * cantorDFT M A k w ξ := by
      simp only [cantorDFT, hw]
      rw [cantorSet_reflectAlphabet hA k, sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hph x hx]
      ring
    rw [hD, norm_mul, norm_ephase, one_mul]
  have hnorm : ∑ x ∈ cantorSet M A k, ‖w x‖ ^ 2 =
      ∑ x ∈ cantorSet M (reflectAlphabet M A) k, ‖u x‖ ^ 2 := by
    rw [cantorSet_reflectAlphabet hA k, sum_image hinj]
    simp only [hw, norm_mul, norm_ephase, one_mul]
  calc ∑ ξ ∈ cantorSet M (reflectAlphabet M A) k,
        ‖cantorDFT M (reflectAlphabet M A) k u ξ‖ ^ 2
      = ∑ ξ ∈ cantorSet M A k, ‖cantorDFT M A k w ξ‖ ^ 2 := by
        rw [cantorSet_reflectAlphabet hA k, sum_image hinj]
        exact Finset.sum_congr rfl fun ξ hξ => by rw [hdft ξ hξ]
    _ ≤ c ^ 2 * (M : ℝ) ^ k * ∑ x ∈ cantorSet M A k, ‖w x‖ ^ 2 := h w
    _ = c ^ 2 * (M : ℝ) ^ k * ∑ x ∈ cantorSet M (reflectAlphabet M A) k, ‖u x‖ ^ 2 := by
        rw [hnorm]

/-- **Digit-reflection invariance** of the fractal uncertainty norm. -/
theorem fupNorm_reflectAlphabet (hA : ∀ a ∈ A, a < M) (k : ℕ) :
    fupNorm M (reflectAlphabet M A) k = fupNorm M A k := by
  have hA' := lt_of_mem_reflectAlphabet hA
  refine le_antisymm (fupNorm_le (fupNorm_nonneg k) ((isFUPBound_fupNorm hA k).reflect hA)) ?_
  have h := (isFUPBound_fupNorm hA' k).reflect hA'
  rw [reflectAlphabet_reflectAlphabet hA] at h
  exact fupNorm_le (fupNorm_nonneg k) h

end Reflection

section Level

/-- `r_k` is antitone in the level `k`. -/
theorem fupNorm_antitone (hM : 1 ≤ M) (hA : ∀ a ∈ A, a < M) : Antitone (fupNorm M A) := by
  intro k l hkl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  calc fupNorm M A (k + d) ≤ fupNorm M A k * fupNorm M A d := fupNorm_add_le hA hM k d
    _ ≤ fupNorm M A k * 1 := mul_le_mul_of_nonneg_left (fupNorm_le_one hA d) (fupNorm_nonneg k)
    _ = fupNorm M A k := mul_one _

/-- `r_{mk} ≤ r_k ^ m`. -/
theorem fupNorm_mul_nat_le (hM : 1 ≤ M) (hA : ∀ a ∈ A, a < M) (m k : ℕ) :
    fupNorm M A (m * k) ≤ fupNorm M A k ^ m :=
  fupNorm_mul_le hA hM k le_rfl m

theorem one_le_of_alphabet_nonempty (hA : ∀ a ∈ A, a < M) (hAne : A.Nonempty) : 1 ≤ M := by
  obtain ⟨a, ha⟩ := hAne
  have := hA a ha
  omega

theorem cantorSet_nonempty (hA : ∀ a ∈ A, a < M) (hAne : A.Nonempty) (k : ℕ) :
    (cantorSet M A k).Nonempty := by
  rw [← Finset.card_pos, card_cantorSet hA]
  exact pow_pos hAne.card_pos k

/-- **Point-mass lower bound** `1 ≤ r_k² M^k`, i.e. `r_k ≥ N^{-1/2}`. -/
theorem one_le_fupNorm_sq_mul (hA : ∀ a ∈ A, a < M) (hAne : A.Nonempty) (k : ℕ) :
    1 ≤ fupNorm M A k ^ 2 * (M : ℝ) ^ k := by
  obtain ⟨x₀, hx₀⟩ := cantorSet_nonempty hA hAne k
  set u : ℕ → ℂ := fun x => if x = x₀ then 1 else 0 with hu
  have hdft : ∀ ξ, ‖cantorDFT M A k u ξ‖ = 1 := by
    intro ξ
    simp only [cantorDFT, hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hx₀,
      ↓reduceIte, norm_ephase]
  have hL : (1 : ℝ) ≤ ∑ ξ ∈ cantorSet M A k, ‖cantorDFT M A k u ξ‖ ^ 2 := by
    have := Finset.single_le_sum (f := fun ξ => ‖cantorDFT M A k u ξ‖ ^ 2)
      (fun _ _ => by positivity) hx₀
    simpa only [hdft, one_pow] using this
  have hR : ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single_of_mem x₀ hx₀ fun x _ hx => by simp [hu, hx]]
    simp [hu]
  have h := isFUPBound_fupNorm hA k u
  rw [hR, mul_one] at h
  linarith

/-- `r_k > 0` for a nonempty alphabet. -/
theorem fupNorm_pos (hA : ∀ a ∈ A, a < M) (hAne : A.Nonempty) (k : ℕ) : 0 < fupNorm M A k := by
  refine (fupNorm_nonneg k).lt_of_ne' fun h0 => ?_
  have h := one_le_fupNorm_sq_mul hA hAne k
  rw [h0] at h
  norm_num at h

end Level

section Exponent

/-- `k ↦ log r_k` is subadditive. -/
theorem subadditive_log_fupNorm (hA : ∀ a ∈ A, a < M) (hAne : A.Nonempty) :
    Subadditive fun k => Real.log (fupNorm M A k) := by
  intro m n
  have hM := one_le_of_alphabet_nonempty hA hAne
  change Real.log (fupNorm M A (m + n)) ≤ Real.log (fupNorm M A m) + Real.log (fupNorm M A n)
  rw [← Real.log_mul (fupNorm_pos hA hAne m).ne' (fupNorm_pos hA hAne n).ne']
  exact Real.log_le_log (fupNorm_pos hA hAne _) (fupNorm_add_le hA hM m n)

theorem neg_log_div_two_le_log_fupNorm_div (hA : ∀ a ∈ A, a < M) (hAne : A.Nonempty) (k : ℕ) :
    -Real.log M / 2 ≤ Real.log (fupNorm M A k) / k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero, div_zero]
    have := Real.log_natCast_nonneg M
    linarith
  · have hr := fupNorm_pos hA hAne k
    have hM : (0 : ℝ) < M := by exact_mod_cast one_le_of_alphabet_nonempty hA hAne
    have h1 := Real.log_le_log one_pos (one_le_fupNorm_sq_mul hA hAne k)
    rw [Real.log_one, Real.log_mul (pow_ne_zero 2 hr.ne') (pow_ne_zero k hM.ne'),
      Real.log_pow, Real.log_pow] at h1
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [le_div_iff₀ hkpos]
    push_cast at h1
    linarith

theorem bddBelow_log_fupNorm_div (hA : ∀ a ∈ A, a < M) (hAne : A.Nonempty) :
    BddBelow (Set.range fun k : ℕ => Real.log (fupNorm M A k) / k) := by
  refine ⟨-Real.log M / 2, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact neg_log_div_two_le_log_fupNorm_div hA hAne k

/-- The **asymptotic fractal uncertainty exponent**
`β(M, A) = -inf_{k ≥ 1} (log r_k / k) / log M = lim_k -log r_k / log M^k`. -/
noncomputable def fupExponent (M : ℕ) (A : Finset ℕ) : ℝ :=
  -(sInf ((fun k : ℕ => Real.log (fupNorm M A k) / k) '' Set.Ici 1)) / Real.log M

theorem fupExponent_eq_neg_lim (h : Subadditive fun k => Real.log (fupNorm M A k)) :
    fupExponent M A = -h.lim / Real.log M := by
  rw [fupExponent, Subadditive.lim]

/-- **Fekete's lemma** for the fractal uncertainty norm:
`-log r_k / log M^k → fupExponent M A`. -/
theorem tendsto_neg_log_fupNorm_div (hA : ∀ a ∈ A, a < M) (hAne : A.Nonempty) :
    Filter.Tendsto (fun k : ℕ => -Real.log (fupNorm M A k) / (k * Real.log M)) Filter.atTop
      (nhds (fupExponent M A)) := by
  have h := subadditive_log_fupNorm hA hAne
  have hT := (h.tendsto_lim (bddBelow_log_fupNorm_div hA hAne)).neg.div_const (Real.log M)
  rw [fupExponent_eq_neg_lim h]
  refine Filter.Tendsto.congr (fun k => ?_) hT
  ring

theorem fupExponent_nonneg (hA : ∀ a ∈ A, a < M) : 0 ≤ fupExponent M A := by
  rw [fupExponent]
  refine div_nonneg ?_ (Real.log_natCast_nonneg M)
  rw [neg_nonneg]
  apply Real.sInf_nonpos
  rintro _ ⟨k, _, rfl⟩
  exact div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (fupNorm_nonneg k) (fupNorm_le_one hA k)) (Nat.cast_nonneg k)

/-- **Positivity of the fractal uncertainty exponent** when a digit is missing. -/
theorem fupExponent_pos (hM : 2 ≤ M) (hA : ∀ a ∈ A, a < M) (hAne : A.Nonempty)
    (hAM : A.card < M) : 0 < fupExponent M A := by
  have h := subadditive_log_fupNorm hA hAne
  obtain ⟨k₀, hk₀⟩ := exists_level hM hAM
  have hk₀0 : k₀ ≠ 0 := by
    rintro rfl
    simp only [pow_zero, one_mul] at hk₀
    omega
  have hr := fupNorm_pos hA hAne k₀
  have hlt := fupNorm_lt_one hA hM hAM hk₀
  have hlogM : 0 < Real.log M := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hk : (0 : ℝ) < k₀ := by exact_mod_cast Nat.pos_of_ne_zero hk₀0
  have hle : h.lim ≤ Real.log (fupNorm M A k₀) / k₀ :=
    h.lim_le_div (bddBelow_log_fupNorm_div hA hAne) hk₀0
  have hneg : Real.log (fupNorm M A k₀) / k₀ < 0 := div_neg_of_neg_of_pos (Real.log_neg hr hlt) hk
  rw [fupExponent_eq_neg_lim h]
  exact div_pos (by linarith) hlogM

/-- **Optimality of the exponent**: `(M^k)^{-β} ≤ r_k` for every `k`, `β = fupExponent M A`. -/
theorem rpow_neg_fupExponent_le_fupNorm (hM : 2 ≤ M) (hA : ∀ a ∈ A, a < M)
    (hAne : A.Nonempty) (k : ℕ) : ((M : ℝ) ^ k) ^ (-fupExponent M A) ≤ fupNorm M A k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, Real.one_rpow]
    have h1 := one_le_fupNorm_sq_mul hA hAne 0
    rw [pow_zero, mul_one] at h1
    nlinarith [fupNorm_nonneg (M := M) (A := A) 0, fupNorm_le_one hA 0]
  have h := subadditive_log_fupNorm hA hAne
  have hr := fupNorm_pos hA hAne k
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlogM : 0 < Real.log M := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hle : h.lim ≤ Real.log (fupNorm M A k) / k :=
    h.lim_le_div (bddBelow_log_fupNorm_div hA hAne) hk.ne'
  rw [le_div_iff₀ hkpos] at hle
  have hβ : fupExponent M A * Real.log M = -h.lim := by
    rw [fupExponent_eq_neg_lim h, div_mul_cancel₀ _ hlogM.ne']
  rw [Real.rpow_def_of_pos (pow_pos hMpos k), Real.log_pow, ← Real.exp_log hr]
  apply Real.exp_le_exp.mpr
  calc (k : ℝ) * Real.log M * -fupExponent M A = -(k * (fupExponent M A * Real.log M)) := by
        ring
    _ = k * h.lim := by rw [hβ]; ring
    _ ≤ Real.log (fupNorm M A k) := by linarith

end Exponent

end MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
