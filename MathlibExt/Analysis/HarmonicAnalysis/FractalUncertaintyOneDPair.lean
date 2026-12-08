/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

/-!
# Two-alphabet discrete fractal uncertainty principle

For alphabets `A, B ⊆ {0, …, M - 1}` and `N = M^k`, let
`r_k(A, B) = ‖𝟙_{C_k(B)} F_N 𝟙_{C_k(A)}‖` (`fupPairNorm`): the least `c ≥ 0` with
`∑_{ξ ∈ C_k(B)} |F_N u(ξ)|² ≤ c² ∑_{x ∈ C_k(A)} |u(x)|²` for the unitary transform `F_N`.
We prove:

* `fupPairNorm_self`: `r_k(A, A) = r_k(A)` (`fupNorm`);
* `fupPairNorm_symm`: `r_k(A, B) = r_k(B, A)` (adjoint duality);
* `fupPairNorm_le_volume`: `r_k(A, B) ≤ √(|A|^k |B|^k / M^k)`;
* `fupPairNorm_add_le`: `r_{k+l}(A, B) ≤ r_k(A, B) r_l(A, B)` (Cooley–Tukey);
* `fupPairNorm_lt_one`: `r_k(A, B) < 1` if `|B| < M` and `|A|^k M ≤ M^k`;
* `exists_fupPairNorm_le_rpow`: if `|A| < M` and `|B| < M`, then `r_k(A, B) ≤ C N^{-β}` for
  some `β > 0`.

Reference: S. Dyatlov and L. Jin, *Resonances for open quantum maps and a fractal uncertainty
principle*, Comm. Math. Phys. 354 (2017), 269–316.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD

open Complex Finset

/-- **Two-alphabet fractal uncertainty norm** `r_k(A, B) = ‖𝟙_{C_k(B)} F_{M^k} 𝟙_{C_k(A)}‖`. -/
noncomputable def fupPairNorm (M : ℕ) (A B : Finset ℕ) (k : ℕ) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ u : ℕ → ℂ,
    ∑ ξ ∈ cantorSet M B k, ‖cantorDFT M A k u ξ‖ ^ 2 ≤
      c ^ 2 * (M : ℝ) ^ k * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2}

theorem fupPairNorm_nonneg (M : ℕ) (A B : Finset ℕ) (k : ℕ) : 0 ≤ fupPairNorm M A B k :=
  Real.sInf_nonneg fun _ hc => hc.1

theorem fupPairNorm_self (M : ℕ) (A : Finset ℕ) (k : ℕ) :
    fupPairNorm M A A k = fupNorm M A k :=
  rfl

variable {M : ℕ} {A B : Finset ℕ}

theorem fupPairNorm_le {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ u : ℕ → ℂ,
    ∑ ξ ∈ cantorSet M B k, ‖cantorDFT M A k u ξ‖ ^ 2 ≤
      c ^ 2 * (M : ℝ) ^ k * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2) : fupPairNorm M A B k ≤ c :=
  csInf_le ⟨0, fun _ hd => hd.1⟩ ⟨hc, h⟩

/-- Plancherel bound for the two-alphabet restricted transform. -/
theorem sum_norm_cantorDFT_pair_sq_le (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M) (k : ℕ)
    (u : ℕ → ℂ) : ∑ ξ ∈ cantorSet M B k, ‖cantorDFT M A k u ξ‖ ^ 2 ≤
      (M : ℝ) ^ k * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := by
  rw [← sum_range_norm_cantorDFT_sq hA]
  exact sum_le_sum_of_subset_of_nonneg (fun ξ hξ => mem_range.mpr (lt_of_mem_cantorSet hB hξ))
    fun _ _ _ => by positivity

theorem fupPairNorm_le_one (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M) (k : ℕ) :
    fupPairNorm M A B k ≤ 1 :=
  fupPairNorm_le zero_le_one fun u => by
    rw [one_pow, one_mul]; exact sum_norm_cantorDFT_pair_sq_le hA hB k u

/-- The infimum is attained: `r_k(A, B)` is itself an admissible constant. -/
theorem norm_cantorDFT_pair_le (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M) (k : ℕ)
    (u : ℕ → ℂ) : ∑ ξ ∈ cantorSet M B k, ‖cantorDFT M A k u ξ‖ ^ 2 ≤
      (fupPairNorm M A B k) ^ 2 * (M : ℝ) ^ k * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := by
  set r := fupPairNorm M A B k
  have hS : 0 ≤ ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hall : ∀ ε > 0, ∑ ξ ∈ cantorSet M B k, ‖cantorDFT M A k u ξ‖ ^ 2 ≤
      (r + ε) ^ 2 * (M : ℝ) ^ k * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := by
    intro ε hε
    obtain ⟨c, ⟨hc0, hc⟩, hcr⟩ := exists_lt_of_csInf_lt (by
      exact ⟨1, zero_le_one, fun u => by
        rw [one_pow, one_mul]; exact sum_norm_cantorDFT_pair_sq_le hA hB k u⟩)
      (lt_add_of_pos_right r hε)
    refine (hc u).trans ?_
    have : c ^ 2 ≤ (r + ε) ^ 2 := pow_le_pow_left₀ hc0 hcr.le 2
    gcongr
  have hlim : Filter.Tendsto (fun ε : ℝ => (r + ε) ^ 2 * (M : ℝ) ^ k *
      ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (r ^ 2 * (M : ℝ) ^ k * ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2)) := by
    have hc : Continuous fun ε : ℝ => (r + ε) ^ 2 * (M : ℝ) ^ k *
        ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2 := by fun_prop
    have := hc.tendsto 0
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hall ε hε)

/-- One half of adjoint duality: `r_k(A, B) ≤ r_k(B, A)`. -/
theorem fupPairNorm_le_swap (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M) (k : ℕ) :
    fupPairNorm M A B k ≤ fupPairNorm M B A k := by
  refine fupPairNorm_le (fupPairNorm_nonneg M B A k) fun u => ?_
  set v := cantorDFT M A k u
  set w : ℕ → ℂ := fun ξ => starRingEnd ℂ (v ξ) with hw
  set S := ∑ ξ ∈ cantorSet M B k, ‖v ξ‖ ^ 2 with hSdef
  set T := ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hT : 0 ≤ T := sum_nonneg fun _ _ => by positivity
  -- `S = ⟨F u, F u⟩_{C_k(B)} = ⟨u, F* (F u)⟩_{C_k(A)}`
  have hdual : (S : ℂ) = ∑ x ∈ cantorSet M A k, u x * cantorDFT M B k w x := by
    have hS1 : (S : ℂ) = ∑ ξ ∈ cantorSet M B k, w ξ * v ξ := by
      rw [hSdef]; push_cast
      exact sum_congr rfl fun ξ _ => (Complex.conj_mul' (v ξ)).symm
    rw [hS1]
    simp only [v, cantorDFT, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun x _ => sum_congr rfl fun ξ _ => by
      rw [mul_comm (ξ : ℝ) (x : ℝ)]; ring)
  have h1 : S ≤ ∑ x ∈ cantorSet M A k, ‖u x‖ * ‖cantorDFT M B k w x‖ := by
    have := congrArg norm hdual
    rw [Complex.norm_of_nonneg hS] at this
    rw [this]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)
  have hwS : ∑ ξ ∈ cantorSet M B k, ‖w ξ‖ ^ 2 = S := sum_congr rfl fun ξ _ => by simp [w]
  have hCS : S ^ 2 ≤ T * (fupPairNorm M B A k ^ 2 * (M : ℝ) ^ k * S) :=
    calc S ^ 2 ≤ (∑ x ∈ cantorSet M A k, ‖u x‖ * ‖cantorDFT M B k w x‖) ^ 2 :=
          pow_le_pow_left₀ hS h1 2
      _ ≤ T * ∑ x ∈ cantorSet M A k, ‖cantorDFT M B k w x‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ T * (fupPairNorm M B A k ^ 2 * (M : ℝ) ^ k * S) :=
          mul_le_mul_of_nonneg_left (hwS ▸ norm_cantorDFT_pair_le hB hA k w) hT
  rcases hS.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (by positivity) hT
  · exact le_of_mul_le_mul_right (by nlinarith [hCS]) hpos

/-- **Adjoint duality** `r_k(A, B) = r_k(B, A)`. -/
theorem fupPairNorm_symm (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M) (k : ℕ) :
    fupPairNorm M A B k = fupPairNorm M B A k :=
  le_antisymm (fupPairNorm_le_swap hA hB k) (fupPairNorm_le_swap hB hA k)

/-- **Volume bound** `r_k(A, B) ≤ √(|C_k(A)| |C_k(B)| / N)`. -/
theorem fupPairNorm_le_volume (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M) (k : ℕ) :
    fupPairNorm M A B k ≤ Real.sqrt ((A.card : ℝ) ^ k * (B.card : ℝ) ^ k / (M : ℝ) ^ k) := by
  refine fupPairNorm_le (Real.sqrt_nonneg _) fun u => ?_
  set T := ∑ x ∈ cantorSet M A k, ‖u x‖ ^ 2
  have hT : 0 ≤ T := sum_nonneg fun _ _ => by positivity
  have hpt : ∀ ξ, ‖cantorDFT M A k u ξ‖ ^ 2 ≤ (A.card : ℝ) ^ k * T := fun ξ => by
    have h1 : ‖cantorDFT M A k u ξ‖ ≤ ∑ x ∈ cantorSet M A k, 1 * ‖u x‖ :=
      (norm_sum_le _ _).trans_eq (sum_congr rfl fun x _ => by rw [norm_mul, norm_ephase])
    calc ‖cantorDFT M A k u ξ‖ ^ 2 ≤ (∑ x ∈ cantorSet M A k, 1 * ‖u x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ x ∈ cantorSet M A k, (1 : ℝ) ^ 2) * T := sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (A.card : ℝ) ^ k * T := by simp [card_cantorSet hA]
  have hc : (A.card : ℝ) ^ k * (B.card : ℝ) ^ k ≤
      Real.sqrt ((A.card : ℝ) ^ k * (B.card : ℝ) ^ k / (M : ℝ) ^ k) ^ 2 * (M : ℝ) ^ k := by
    rw [Real.sq_sqrt (by positivity)]
    rcases eq_or_ne ((M : ℝ) ^ k) 0 with h0 | h0
    · obtain ⟨hM, hk⟩ := pow_eq_zero_iff'.mp h0
      have hM' : M = 0 := by exact_mod_cast hM
      have hA0 : A.card = 0 := card_eq_zero.mpr
        (eq_empty_of_forall_notMem fun a ha => by have := hA a ha; omega)
      simp [hA0, hk, h0]
    · rw [div_mul_cancel₀ _ h0]
  calc ∑ ξ ∈ cantorSet M B k, ‖cantorDFT M A k u ξ‖ ^ 2
      ≤ ∑ ξ ∈ cantorSet M B k, (A.card : ℝ) ^ k * T := sum_le_sum fun ξ _ => hpt ξ
    _ = (A.card : ℝ) ^ k * (B.card : ℝ) ^ k * T := by
        rw [sum_const, card_cantorSet hB, nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hT

/-- **Sub-multiplicativity** (Cooley–Tukey): `r_{k+l}(A, B) ≤ r_k(A, B) r_l(A, B)`. -/
theorem fupPairNorm_add_le (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M) (hM : 1 ≤ M)
    (k l : ℕ) : fupPairNorm M A B (k + l) ≤ fupPairNorm M A B k * fupPairNorm M A B l := by
  refine fupPairNorm_le (mul_nonneg (fupPairNorm_nonneg M A B k) (fupPairNorm_nonneg M A B l))
    fun u => ?_
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set W : ℕ → ℕ → ℂ := fun η₀ x₀ => ephase ((x₀ : ℝ) * η₀ / (M : ℝ) ^ (k + l)) *
    cantorDFT M A l (fun x₁ => u (x₀ + M ^ k * x₁)) η₀ with hW
  have hfact : ∀ η₀ η₁ : ℕ, cantorDFT M A (k + l) u (η₀ + M ^ l * η₁) =
      cantorDFT M A k (W η₀) η₁ := by
    intro η₀ η₁
    rw [cantorDFT, sum_cantorSet_add hA k l, cantorDFT]
    refine sum_congr rfl fun x₀ _ => ?_
    simp only [hW, cantorDFT, mul_sum]
    refine sum_congr rfl fun x₁ _ => ?_
    rw [ephase_split k l x₀ x₁ η₀ η₁ hM0]
    ring
  have hfreq : ∀ g : ℕ → ℝ, ∑ ξ ∈ cantorSet M B (k + l), g ξ =
      ∑ η₀ ∈ cantorSet M B l, ∑ η₁ ∈ cantorSet M B k, g (η₀ + M ^ l * η₁) := fun g => by
    rw [add_comm k l]; exact sum_cantorSet_add hB l k g
  calc ∑ ξ ∈ cantorSet M B (k + l), ‖cantorDFT M A (k + l) u ξ‖ ^ 2
      = ∑ η₀ ∈ cantorSet M B l, ∑ η₁ ∈ cantorSet M B k, ‖cantorDFT M A k (W η₀) η₁‖ ^ 2 := by
        rw [hfreq]; simp_rw [hfact]
    _ ≤ ∑ η₀ ∈ cantorSet M B l, fupPairNorm M A B k ^ 2 * (M : ℝ) ^ k *
          ∑ x₀ ∈ cantorSet M A k, ‖W η₀ x₀‖ ^ 2 :=
        sum_le_sum fun η₀ _ => norm_cantorDFT_pair_le hA hB k (W η₀)
    _ = fupPairNorm M A B k ^ 2 * (M : ℝ) ^ k * ∑ x₀ ∈ cantorSet M A k,
          ∑ η₀ ∈ cantorSet M B l, ‖cantorDFT M A l (fun x₁ => u (x₀ + M ^ k * x₁)) η₀‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun x₀ _ => sum_congr rfl fun η₀ _ => ?_
        rw [hW]
        simp only [norm_mul, norm_ephase, one_mul]
    _ ≤ fupPairNorm M A B k ^ 2 * (M : ℝ) ^ k * ∑ x₀ ∈ cantorSet M A k,
          fupPairNorm M A B l ^ 2 * (M : ℝ) ^ l *
            ∑ x₁ ∈ cantorSet M A l, ‖u (x₀ + M ^ k * x₁)‖ ^ 2 := by
        gcongr with x₀ _
        exact norm_cantorDFT_pair_le hA hB l _
    _ = _ := by
        rw [sum_cantorSet_add hA k l, ← mul_sum, pow_add]
        ring

/-- **Two-alphabet gain at a single level.** If `B` misses a digit and `|A|^k M ≤ M^k`, then
`r_k(A, B) < 1`: an extremiser would have `M^{k-1} ≥ |C_k(A)|` consecutive vanishing Fourier
coefficients (top digit missing from `B`), so it vanishes. -/
theorem fupPairNorm_lt_one (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M) (hM : 2 ≤ M)
    (hBM : B.card < M) {k : ℕ} (hk : A.card ^ k * M ≤ M ^ k) : fupPairNorm M A B k < 1 := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
    rcases k with _ | k
    · simp at hk; omega
    · exact ⟨k, rfl⟩
  set K := cantorSet M A (k + 1) with hK
  set L := cantorSet M B (k + 1) with hL
  set N := M ^ (k + 1) with hN
  have hLN : L ⊆ range N := fun ξ hξ => mem_range.mpr (lt_of_mem_cantorSet hB hξ)
  obtain ⟨b, hbM, hbB⟩ := exists_missing_digit hBM
  -- the block of frequencies with top digit `b` misses `C_{k+1}(B)`
  have hblock : ∀ j < M ^ k, b * M ^ k + j ∈ range N \ L := by
    intro j hj
    have hdiv : (b * M ^ k + j) / M ^ k = b := by
      rw [show b * M ^ k + j = j + M ^ k * b by ring,
        Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, zero_add]
    refine mem_sdiff.mpr ⟨mem_range.mpr ?_,
      fun hmem => hbB (hdiv ▸ div_pow_mem_of_mem_cantorSet hB hmem)⟩
    calc b * M ^ k + j < b * M ^ k + M ^ k := by omega
      _ = (b + 1) * M ^ k := by ring
      _ ≤ M * M ^ k := Nat.mul_le_mul_right _ hbM
      _ = N := by rw [hN]; ring
  have hcardK : K.card ≤ M ^ k := by
    rw [hK, card_cantorSet hA]
    have h1 : A.card ^ (k + 1) * M ≤ M ^ k * M := by rw [← pow_succ]; exact hk
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  -- the quadratic form on the unit ball of `ℂ^K`
  set V := EuclideanSpace ℂ K
  let ext : V → ℕ → ℂ := fun v x => if hx : x ∈ K then v ⟨x, hx⟩ else 0
  let Q : V → ℝ := fun v => ∑ ξ ∈ L, ‖cantorDFT M A (k + 1) (ext v) ξ‖ ^ 2
  have hnormV : ∀ v : V, ∑ x ∈ K, ‖ext v x‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => by positivity),
      ← sum_coe_sort K]
    refine sum_congr rfl fun x _ => ?_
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
  obtain ⟨v₀, hv₀, hmax⟩ := (isCompact_closedBall (0 : V) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hQcont.continuousOn
  set m := Q v₀ with hm
  have hm' : m = ∑ ξ ∈ L, ‖cantorDFT M A (k + 1) (ext v₀) ξ‖ ^ 2 := rfl
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by rw [hN]; positivity
    exact_mod_cast this
  have hm0 : 0 ≤ m := sum_nonneg fun _ _ => by positivity
  -- `m < N`: otherwise `F (ext v₀)` vanishes off `C_{k+1}(B)`, forcing `v₀ = 0`
  have hmN : m < N := by
    by_contra hge
    rw [not_lt] at hge
    have hv1 : ‖v₀‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hv₀)
    have hsub : ∑ ξ ∈ range N \ L, ‖cantorDFT M A (k + 1) (ext v₀) ξ‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sum_nonneg fun _ _ => by positivity)
      have hfull := sum_range_norm_cantorDFT_sq hA (k + 1) (ext v₀)
      rw [hnormV] at hfull
      have hsplit := sum_sdiff (f := fun ξ => ‖cantorDFT M A (k + 1) (ext v₀) ξ‖ ^ 2) hLN
      have hNv : (N : ℝ) * ‖v₀‖ ^ 2 ≤ N := mul_le_of_le_one_right hNpos.le hv1
      push_cast [hN] at hfull hsplit hNv hge ⊢
      linarith
    have hzero : ∀ ξ ∈ range N \ L, cantorDFT M A (k + 1) (ext v₀) ξ = 0 := fun ξ hξ => by
      simpa using (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp hsub ξ hξ
    have hv : ∀ x ∈ K, ext v₀ x = 0 :=
      eq_zero_of_consecutive (fun x hx => lt_of_mem_cantorSet hA hx) (b * M ^ k) (ext v₀)
        fun j hj => by simpa [cantorDFT, hN] using hzero _ (hblock j (hj.trans_le hcardK))
    have hD : ∀ ξ, cantorDFT M A (k + 1) (ext v₀) ξ = 0 := fun ξ =>
      sum_eq_zero fun x hx => by simp [hv x hx]
    have : m = 0 := by rw [hm']; exact sum_eq_zero fun ξ _ => by simp [hD]
    linarith
  -- conclude with the constant `√(m/N)`
  have hbound : ∀ u : ℕ → ℂ, ∑ ξ ∈ L, ‖cantorDFT M A (k + 1) u ξ‖ ^ 2 ≤
      Real.sqrt (m / N) ^ 2 * (M : ℝ) ^ (k + 1) * ∑ x ∈ K, ‖u x‖ ^ 2 := by
    intro u
    let v : V := (WithLp.equiv 2 _).symm fun x => u x
    have hext : ∀ x ∈ K, ext v x = u x := fun x hx => by simp [ext, hx, v]
    have hDFT : ∀ ξ, cantorDFT M A (k + 1) u ξ = cantorDFT M A (k + 1) (ext v) ξ := fun ξ =>
      sum_congr rfl fun x hx => by rw [hext x hx]
    have hnu : ∑ x ∈ K, ‖u x‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← hnormV]; exact sum_congr rfl fun x hx => by rw [hext x hx]
    simp_rw [hDFT]
    change Q v ≤ _
    rw [Real.sq_sqrt (div_nonneg hm0 hNpos.le), hnu]
    have hscale : Q v ≤ m * ‖v‖ ^ 2 := by
      rcases eq_or_ne v 0 with hv0 | hv0
      · have : Q v = 0 := by
          simp [Q, hv0, ext, cantorDFT]
        rw [this, hv0, norm_zero]; simp
      · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        set w : V := (‖v‖⁻¹ : ℂ) • v
        have hw : w ∈ Metric.closedBall (0 : V) 1 :=
          Metric.sphere_subset_closedBall (by simp [w, norm_smul, hvpos.ne'])
        have hQw : Q w = ‖v‖⁻¹ ^ 2 * Q v := by
          simp only [Q, mul_sum]
          refine sum_congr rfl fun ξ _ => ?_
          have : cantorDFT M A (k + 1) (ext w) ξ =
              (‖v‖⁻¹ : ℂ) * cantorDFT M A (k + 1) (ext v) ξ := by
            simp only [cantorDFT, mul_sum]
            refine sum_congr rfl fun x _ => ?_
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
  exact (fupPairNorm_le (Real.sqrt_nonneg _) hbound).trans_lt hlt

/-- **Two-alphabet fractal uncertainty principle.** If `A` and `B` both miss a digit, there are
`β > 0` and `C` with `r_k(A, B) ≤ C N^{-β}` for all `k`, `N = M^k`. -/
theorem exists_fupPairNorm_le_rpow (hA : ∀ a ∈ A, a < M) (hB : ∀ b ∈ B, b < M) (hM : 2 ≤ M)
    (hAM : A.card < M) (hBM : B.card < M) :
    ∃ β : ℝ, 0 < β ∧ ∃ C : ℝ, ∀ k, fupPairNorm M A B k ≤ C * ((M : ℝ) ^ k) ^ (-β) := by
  obtain ⟨k₀, hk₀⟩ := exists_level hM hAM
  have hk₀pos : 0 < k₀ := Nat.pos_of_ne_zero fun h => by subst h; simp at hk₀; omega
  set ρ := max (fupPairNorm M A B k₀) (1 / 2) with hρ
  have hρlt : ρ < 1 := max_lt (fupPairNorm_lt_one hA hB hM hBM hk₀) (by norm_num)
  have hρpos : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρpos hρlt
  have hlogM : 0 < Real.log M := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hpow : ∀ n, fupPairNorm M A B (n * k₀) ≤ ρ ^ n := by
    intro n
    induction n with
    | zero => simpa using fupPairNorm_le_one hA hB 0
    | succ n ih =>
      rw [add_mul, one_mul, pow_succ]
      exact (fupPairNorm_add_le hA hB (by omega) _ _).trans
        (mul_le_mul ih (le_max_left _ _) (fupPairNorm_nonneg ..) (pow_nonneg hρpos.le _))
  refine ⟨-Real.log ρ / (k₀ * Real.log M), ?_, ρ⁻¹, fun k => ?_⟩
  · apply div_pos (neg_pos.mpr hlogρ); positivity
  set n := k / k₀
  set j := k % k₀
  have hk : k = n * k₀ + j := by rw [Nat.div_add_mod' k k₀]
  have hj : j < k₀ := Nat.mod_lt _ hk₀pos
  have h1 : fupPairNorm M A B k ≤ ρ ^ n := by
    rw [hk]
    exact (fupPairNorm_add_le hA hB (by omega) _ _).trans <| (mul_le_mul (hpow n)
      (fupPairNorm_le_one hA hB j) (fupPairNorm_nonneg ..) (pow_nonneg hρpos.le _)).trans_eq
      (mul_one _)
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
  calc fupPairNorm M A B k ≤ ρ ^ n := h1
    _ = ρ⁻¹ * (ρ ^ n * ρ) := by field_simp
    _ ≤ ρ⁻¹ * ρ ^ ((k : ℝ) / k₀) := by gcongr

end MathlibExt.Analysis.HarmonicAnalysis.FractalUncertaintyOneD
