/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Approximation.SparseRestrictedIsometry

/-!
# Stable sparse recovery by `ℓ₁` minimization under the restricted isometry property

Under the restricted isometry property `δ_{2s} < √2 - 1`, basis pursuit recovers every vector up
to an error controlled by its ℓ₁ mass outside any set of at most `s` coordinates (E. J. Candès,
*The restricted isometry property and its implications for compressed sensing*, C. R. Acad. Sci.
Paris, Ser. I 346 (2008) 589–592, Theorems 1.2 and 1.3):

* `sum_abs_sub_le_of_hasRIP`: the noiseless ℓ₁ error bound, Theorem 1.2, eq. (4);
* `sqrt_sum_sq_sub_le_of_hasRIP`: the noiseless ℓ₂ error bound, Theorem 1.2, eq. (5);
* `sqrt_sum_sq_sub_le_of_hasRIP_of_noisy`: the noisy ℓ₂ error bound, Theorem 1.3, eq. (8).

The ℓ₂ bounds follow Candès's proof of Theorem 1.3: with `h = x̂ - x`, `T₀ = S` and `T₁` the `s`
largest entries of `|h|` off `T₀`, the estimate `‖h_{T₀ ∪ T₁}‖₂ ≤ α ε + ρ s^{-1/2} ‖h_{T₀ᶜ}‖₁` of
eq. (12) is combined with the cone constraint (13). The tail `h_{(T₀ ∪ T₁)ᶜ}` is bounded by
`‖h_{(T₀ ∪ T₁)ᶜ}‖₂² ≤ ‖h_{(T₀ ∪ T₁)ᶜ}‖_∞ ‖h_{(T₀ ∪ T₁)ᶜ}‖₁ ≤ s⁻¹ ‖h_{T₀ᶜ}‖₁²` in place of the block
decomposition (10)–(11); the block decomposition is still used for the cross terms of Lemma 2.1.
-/

@[expose] public section

open Finset Matrix MathlibExt.Analysis.Approximation.SparseRestrictedIsometry

namespace MathlibExt.Analysis.Approximation.SparseRecoveryRIPWanted

/-- The cone constraint obtained by comparing the ℓ₁ norms on `S` and its complement. -/
private lemma sum_abs_sub_compl_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x xhat : ι → ℝ} (hle : ∑ j, |xhat j| ≤ ∑ j, |x j|) (S : Finset ι) :
    ∑ j ∈ Sᶜ, |xhat j - x j| ≤ ∑ j ∈ S, |xhat j - x j| + 2 * ∑ j ∈ Sᶜ, |x j| := by
  have hhead := sum_le_sum (s := S) fun j _ =>
    (abs_sub_abs_le_abs_sub (x j) (xhat j)).trans_eq (abs_sub_comm _ _)
  have htail := sum_le_sum (s := Sᶜ) fun j _ => abs_sub (xhat j) (x j)
  rw [sum_sub_distrib] at hhead
  rw [sum_add_distrib] at htail
  rw [← sum_add_sum_compl S (fun j => |xhat j|), ← sum_add_sum_compl S (fun j => |x j|)] at hle
  linarith

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The vector equal to `h` on `W` and zero elsewhere (Candès's `h_W`). -/
private def restr (h : ι → ℝ) (W : Finset ι) : ι → ℝ := fun j => if j ∈ W then h j else 0

omit [Fintype ι] in
private lemma restr_of_notMem {h : ι → ℝ} {W : Finset ι} {j : ι} (hj : j ∉ W) :
    restr h W j = 0 := by
  simp [restr, hj]

private lemma sum_restr_sq (h : ι → ℝ) (W : Finset ι) :
    ∑ j, restr h W j ^ 2 = ∑ j ∈ W, h j ^ 2 := by
  simp [restr, ite_pow, sum_ite_mem]

omit [Fintype ι] in
/-- Among the indices of `R`, a set `T` of `min s #R` indices carrying the largest entries of
`|h|`. -/
private lemma exists_top (h : ι → ℝ) (R : Finset ι) (s : ℕ) :
    ∃ T ⊆ R, #T = min s #R ∧ ∀ j ∈ T, ∀ k ∈ R \ T, |h k| ≤ |h j| := by
  obtain ⟨T, hT, hmax⟩ := (R.powersetCard (min s #R)).exists_max_image
    (fun T => ∑ j ∈ T, |h j|) (powersetCard_nonempty.mpr (min_le_right _ _))
  rw [mem_powersetCard] at hT
  refine ⟨T, hT.1, hT.2, fun j hj k hk => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  rw [mem_sdiff] at hk
  have hkT : k ∉ T.erase j := fun h => hk.2 (mem_of_mem_erase h)
  have hT' : insert k (T.erase j) ∈ R.powersetCard (min s #R) := by
    rw [mem_powersetCard]
    refine ⟨insert_subset hk.1 ((erase_subset _ _).trans hT.1), ?_⟩
    rw [card_insert_of_notMem hkT, card_erase_of_mem hj, hT.2]
    have := card_pos.mpr ⟨j, hj⟩
    omega
  have hle := hmax _ hT'
  have hsum : ∑ i ∈ insert k (T.erase j), |h i| = ∑ i ∈ T, |h i| - |h j| + |h k| := by
    rw [sum_insert hkT, ← add_sum_erase T _ hj]
    ring
  linarith

/-- The `ℓ₂` norm of `h_W` is at most `M / √s` when `#W ≤ s` and `s |h j| ≤ s t ≤ M` on `W`. -/
private lemma sqrt_sum_restr_sq_le {h : ι → ℝ} {W : Finset ι} {s : ℕ} (hs : 1 ≤ s)
    (hW : #W ≤ s) {t M : ℝ} (ht : 0 ≤ t) (hbound : ∀ j ∈ W, |h j| ≤ t) (hM : s * t ≤ M) :
    √(∑ j, restr h W j ^ 2) ≤ M / √s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsq : 0 < √(s : ℝ) := Real.sqrt_pos.mpr hs0
  rw [sum_restr_sq]
  have h1 : ∑ j ∈ W, h j ^ 2 ≤ s * t ^ 2 := by
    calc ∑ j ∈ W, h j ^ 2 ≤ ∑ _j ∈ W, t ^ 2 := sum_le_sum fun j hj => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound j hj) 2
      _ = #W * t ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ s * t ^ 2 := by gcongr
  calc √(∑ j ∈ W, h j ^ 2) ≤ √(s * t ^ 2) := Real.sqrt_le_sqrt h1
    _ = √s * t := by rw [Real.sqrt_mul hs0.le, Real.sqrt_sq ht]
    _ ≤ M / √s := by
      rw [le_div_iff₀ hsq, mul_comm, ← mul_assoc, Real.mul_self_sqrt hs0.le]
      exact hM

/-- The blockwise estimate of Candès (2008), (10) with Lemma 2.1: for `u` supported on `U` with
`#U ≤ s` and `W` disjoint from `U`, if `|h| ≤ t` on `W` and `s t ≤ M`, then
`|⟪Φ u, Φ h_W⟫| ≤ δ ‖u‖₂ (M + ‖h_W‖₁) / √s`. Proved by peeling off the `s` largest entries of
`h` on `W` (Candès's blocks `T₂, T₃, …`). -/
private lemma abs_dotProduct_restr_le {Φ : Matrix (Fin m) ι ℝ} {s : ℕ} {δ : ℝ} (hs : 1 ≤ s)
    (hΦ : HasRIP Φ (s + s) δ) (hδ : 0 ≤ δ) (h u : ι → ℝ) {U : Finset ι} (hU : #U ≤ s)
    (hu : ∀ j ∉ U, u j = 0) :
    ∀ (n : ℕ) (W : Finset ι), #W ≤ n → Disjoint U W → ∀ t M : ℝ, 0 ≤ t →
      (∀ j ∈ W, |h j| ≤ t) → s * t ≤ M →
      |(Φ *ᵥ u) ⬝ᵥ (Φ *ᵥ restr h W)| ≤
        δ * √(∑ j, u j ^ 2) * ((M + ∑ j ∈ W, |h j|) / √s) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hδu : 0 ≤ δ * √(∑ j, u j ^ 2) := mul_nonneg hδ (Real.sqrt_nonneg _)
  have hW1 : ∀ W : Finset ι, 0 ≤ ∑ j ∈ W, |h j| := fun W => sum_nonneg fun j _ => abs_nonneg _
  have base : ∀ W : Finset ι, #W ≤ s → Disjoint U W → ∀ t M : ℝ, 0 ≤ t →
      (∀ j ∈ W, |h j| ≤ t) → s * t ≤ M →
      |(Φ *ᵥ u) ⬝ᵥ (Φ *ᵥ restr h W)| ≤ δ * √(∑ j, u j ^ 2) * (M / √s) := by
    intro W hW hUW t M ht hbound hM
    refine (abs_dotProduct_mulVec_le hΦ hU hW hUW hu fun j hj => restr_of_notMem hj).trans ?_
    exact mul_le_mul_of_nonneg_left (sqrt_sum_restr_sq_le hs hW ht hbound hM) hδu
  intro n
  induction n with
  | zero =>
    intro W hW hUW t M ht hbound hM
    refine (base W (hW.trans (Nat.zero_le _)) hUW t M ht hbound hM).trans ?_
    gcongr
    exact le_add_of_nonneg_right (hW1 W)
  | succ n ih =>
    intro W hW hUW t M ht hbound hM
    by_cases hWs : #W ≤ s
    · refine (base W hWs hUW t M ht hbound hM).trans ?_
      gcongr
      exact le_add_of_nonneg_right (hW1 W)
    rw [not_le] at hWs
    obtain ⟨T, hTW, hTcard, htop⟩ := exists_top h W s
    rw [min_eq_left hWs.le] at hTcard
    have hsplit : restr h W = restr h T + restr h (W \ T) := by
      funext j
      by_cases hjT : j ∈ T
      · simp [restr, hjT, hTW hjT]
      · by_cases hjW : j ∈ W <;> simp [restr, hjT, hjW]
    have hT := base T hTcard.le (disjoint_of_subset_right hTW hUW) t M ht
      (fun j hj => hbound j (hTW hj)) hM
    have hrest := ih (W \ T) (by rw [card_sdiff_of_subset hTW]; omega)
      (disjoint_of_subset_right sdiff_subset hUW) ((∑ j ∈ T, |h j|) / s) (∑ j ∈ T, |h j|)
      (div_nonneg (hW1 T) hs0.le)
      (fun k hk => by
        rw [le_div_iff₀ hs0]
        calc |h k| * s = ∑ _j ∈ T, |h k| := by rw [sum_const, hTcard, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ T, |h j| := sum_le_sum fun j hj => htop j hj k hk)
      (by rw [mul_div_cancel₀ _ hs0.ne'])
    have hsum : ∑ j ∈ T, |h j| + ∑ j ∈ W \ T, |h j| = ∑ j ∈ W, |h j| := by
      rw [add_comm, sum_sdiff hTW]
    rw [hsplit, mulVec_add, dotProduct_add]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ δ * √(∑ j, u j ^ 2) * (M / √s) +
          δ * √(∑ j, u j ^ 2) * ((∑ j ∈ T, |h j| + ∑ j ∈ W \ T, |h j|) / √s) :=
          add_le_add hT hrest
      _ = δ * √(∑ j, u j ^ 2) * ((M + ∑ j ∈ W, |h j|) / √s) := by
          rw [hsum]; ring

omit [DecidableEq ι] in
/-- Cauchy–Schwarz in coordinates: `|∑ a i b i| ≤ ‖a‖₂ ‖b‖₂`. -/
private lemma abs_sum_mul_le {κ : Type*} [Fintype κ] (a b : κ → ℝ) :
    |∑ i, a i * b i| ≤ √(∑ i, a i ^ 2) * √(∑ i, b i ^ 2) := by
  rw [← Real.sqrt_mul (sum_nonneg fun i _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq _ _ _)

omit [DecidableEq ι] in
/-- The triangle inequality in coordinates: `‖a - b‖₂ ≤ ‖a‖₂ + ‖b‖₂`. -/
private lemma sqrt_sum_sq_sub_le' {κ : Type*} [Fintype κ] (a b : κ → ℝ) :
    √(∑ i, (a i - b i) ^ 2) ≤ √(∑ i, a i ^ 2) + √(∑ i, b i ^ 2) := by
  have hA : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hcs := abs_sum_mul_le a b
  have hexp : ∑ i, (a i - b i) ^ 2 = ∑ i, a i ^ 2 + ∑ i, b i ^ 2 - 2 * ∑ i, a i * b i := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [Real.sqrt_le_left (by positivity), hexp]
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, neg_abs_le (∑ i, a i * b i)]

/-- **The noisy null-space estimate** (E. J. Candès, *The restricted isometry property and its
implications for compressed sensing*, C. R. Acad. Sci. Paris, Ser. I 346 (2008) 589–592, proof of
Theorem 1.3, eq. (12) and the tail bound (11)): for every `h` and every set `T₀` of at most `s`
indices there is `N ≥ 0` (Candès's `‖h_{T₀ ∪ T₁}‖₂`) with `‖h_{T₀}‖₁ ≤ √s N`,
`N ≤ √(1 + δ) / (1 - δ) ‖Φ h‖₂ + ρ ‖h_{T₀ᶜ}‖₁ / √s` and `‖h‖₂ ≤ N + ‖h_{T₀ᶜ}‖₁ / √s`. -/
private lemma exists_head_bound {Φ : Matrix (Fin m) ι ℝ} {s : ℕ} {δ : ℝ} (hs : 1 ≤ s)
    (hΦ : HasRIP Φ (2 * s) δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h : ι → ℝ)
    {T₀ : Finset ι} (hT₀ : #T₀ ≤ s) :
    ∃ N : ℝ, 0 ≤ N ∧ ∑ j ∈ T₀, |h j| ≤ √s * N ∧
      N ≤ √(1 + δ) / (1 - δ) * √(∑ i, (Φ *ᵥ h) i ^ 2) +
        √2 * δ / (1 - δ) * ((∑ j ∈ T₀ᶜ, |h j|) / √s) ∧
      √(∑ j, h j ^ 2) ≤ N + (∑ j ∈ T₀ᶜ, |h j|) / √s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsq : 0 < √(s : ℝ) := Real.sqrt_pos.mpr hs0
  have hΦ' : HasRIP Φ (s + s) δ := by rwa [← two_mul]
  -- `T₁`: the `s` largest entries of `|h|` off `T₀`; `W`: the remaining indices.
  obtain ⟨T₁, hT₁R, hT₁card, htop⟩ := exists_top h T₀ᶜ s
  set W := T₀ᶜ \ T₁ with hWdef
  set M := ∑ j ∈ T₁, |h j| with hMdef
  have hT₁s : #T₁ ≤ s := hT₁card.trans_le (min_le_left _ _)
  have hdisj01 : Disjoint T₀ T₁ := disjoint_of_subset_right hT₁R disjoint_compl_right
  have hdisj0W : Disjoint T₀ W := disjoint_of_subset_right sdiff_subset disjoint_compl_right
  have hdisj1W : Disjoint T₁ W := disjoint_sdiff
  have hM0 : 0 ≤ M := sum_nonneg fun j _ => abs_nonneg _
  have hbound : ∀ k ∈ W, |h k| ≤ M / s := by
    intro k hk
    have hcard : #T₁ = s := by
      by_contra hne
      have hlt : #T₀ᶜ < s := by
        rcases le_total s #T₀ᶜ with hle | hle
        · rw [min_eq_left hle] at hT₁card; exact absurd hT₁card hne
        · rw [min_eq_right hle] at hT₁card; omega
      have : T₁ = T₀ᶜ := eq_of_subset_of_card_le hT₁R (by
        rw [hT₁card]; exact (min_eq_right hlt.le).ge)
      rw [hWdef, this, sdiff_self] at hk
      exact absurd hk (notMem_empty k)
    rw [le_div_iff₀ hs0]
    calc |h k| * s = ∑ _j ∈ T₁, |h k| := by rw [sum_const, hcard, nsmul_eq_mul, mul_comm]
      _ ≤ M := sum_le_sum fun j hj => htop j hj k hk
  set L := ∑ j ∈ T₀ᶜ, |h j| with hLdef
  set K := L / √s with hK
  have hKL : M + ∑ j ∈ W, |h j| = L := by
    rw [add_comm, hMdef, hWdef, sum_sdiff hT₁R]
  have hW1 : 0 ≤ ∑ j ∈ W, |h j| := sum_nonneg fun j _ => abs_nonneg _
  have hL0 : 0 ≤ L := by rw [← hKL]; positivity
  have hK0 : 0 ≤ K := div_nonneg hL0 hsq.le
  -- The cross terms, by the block estimate (10) and Lemma 2.1.
  have hb0 := abs_dotProduct_restr_le hs hΦ' hδ0 h (restr h T₀) hT₀
    (fun j hj => restr_of_notMem hj) _ W le_rfl hdisj0W (M / s) M
    (div_nonneg hM0 hs0.le) hbound (by rw [mul_div_cancel₀ _ hs0.ne'])
  have hb1 := abs_dotProduct_restr_le hs hΦ' hδ0 h (restr h T₁) hT₁s
    (fun j hj => restr_of_notMem hj) _ W le_rfl hdisj1W (M / s) M
    (div_nonneg hM0 hs0.le) hbound (by rw [mul_div_cancel₀ _ hs0.ne'])
  rw [hKL, ← hK, sum_restr_sq] at hb0
  rw [hKL, ← hK, sum_restr_sq] at hb1
  -- `h = h_{T₀} + h_{T₁} + h_W`.
  have hdecomp : h = restr h T₀ + restr h T₁ + restr h W := by
    funext j
    by_cases h0 : j ∈ T₀
    · have h1 : j ∉ T₁ := disjoint_left.mp hdisj01 h0
      have h2 : j ∉ W := disjoint_left.mp hdisj0W h0
      simp [restr, h0, h1, h2]
    · by_cases h1 : j ∈ T₁
      · have h2 : j ∉ W := disjoint_left.mp hdisj1W h1
        simp [restr, h0, h1, h2]
      · have h2 : j ∈ W := by rw [hWdef, mem_sdiff, mem_compl]; exact ⟨h0, h1⟩
        simp [restr, h0, h1, h2]
  set u := restr h T₀ + restr h T₁ with hu
  have hΦu : Φ *ᵥ u = Φ *ᵥ h - Φ *ᵥ restr h W := by
    have hΦh : Φ *ᵥ h = Φ *ᵥ u + Φ *ᵥ restr h W := by
      rw [← mulVec_add]; exact congrArg (Φ *ᵥ ·) hdecomp
    rw [hΦh, add_sub_cancel_right]
  have husp : hammingNorm u ≤ 2 * s := by
    refine (hammingNorm_le_card (T := T₀ ∪ T₁) fun j hj => ?_).trans
      ((card_union_le _ _).trans (by omega))
    rw [mem_union, not_or] at hj
    simp [hu, restr, hj.1, hj.2]
  set A := ∑ j ∈ T₀, h j ^ 2 with hA
  set B := ∑ j ∈ T₁, h j ^ 2 with hB
  have hA0 : 0 ≤ A := sum_nonneg fun j _ => sq_nonneg _
  have hB0 : 0 ≤ B := sum_nonneg fun j _ => sq_nonneg _
  have hunorm : ∑ j, u j ^ 2 = A + B := by
    have : u = restr h (T₀ ∪ T₁) := by
      funext j
      by_cases h0 : j ∈ T₀
      · have h1 : j ∉ T₁ := disjoint_left.mp hdisj01 h0
        simp [hu, restr, h0, h1]
      · by_cases h1 : j ∈ T₁ <;> simp [hu, restr, h0, h1]
    rw [this, sum_restr_sq, sum_union hdisj01]
  obtain ⟨hlow, hupp⟩ := hΦ u husp
  rw [hunorm] at hlow hupp
  set P := ∑ i, (Φ *ᵥ u) i ^ 2 with hP
  set η := √(∑ i, (Φ *ᵥ h) i ^ 2) with hη
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hP0 : 0 ≤ P := sum_nonneg fun i _ => sq_nonneg _
  -- `‖Φ u‖₂² = ⟪Φ u, Φ h⟫ - ⟪Φ h_{T₀}, Φ h_W⟫ - ⟪Φ h_{T₁}, Φ h_W⟫`.
  have hPexp : P = (Φ *ᵥ u) ⬝ᵥ (Φ *ᵥ h) -
      (Φ *ᵥ restr h T₀) ⬝ᵥ (Φ *ᵥ restr h W) - (Φ *ᵥ restr h T₁) ⬝ᵥ (Φ *ᵥ restr h W) := by
    have : P = (Φ *ᵥ u) ⬝ᵥ (Φ *ᵥ u) := by simp only [hP, dotProduct, sq]
    rw [this]
    nth_rw 2 [hΦu]
    have hsplit : (Φ *ᵥ u) ⬝ᵥ (Φ *ᵥ restr h W) =
        (Φ *ᵥ restr h T₀) ⬝ᵥ (Φ *ᵥ restr h W) + (Φ *ᵥ restr h T₁) ⬝ᵥ (Φ *ᵥ restr h W) := by
      rw [hu, mulVec_add, add_dotProduct]
    rw [dotProduct_sub, hsplit]
    ring
  have hcs : |(Φ *ᵥ u) ⬝ᵥ (Φ *ᵥ h)| ≤ √P * η := abs_sum_mul_le _ _
  set N := √(A + B) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = A + B := Real.sq_sqrt (by positivity)
  have hPN : √P ≤ √(1 + δ) * N := by
    rw [hN, ← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt hupp
  set a := √A with ha
  set b := √B with hb
  have hab : a + b ≤ √2 * N := by
    have h2 : (a + b) ^ 2 ≤ 2 * (A + B) := by
      have ha2 : a ^ 2 = A := Real.sq_sqrt hA0
      have hb2 : b ^ 2 = B := Real.sq_sqrt hB0
      have e1 : (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
      have e2 : (a - b) ^ 2 = a ^ 2 - 2 * (a * b) + b ^ 2 := by ring
      linarith [sq_nonneg (a - b)]
    calc a + b = √((a + b) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(2 * (A + B)) := Real.sqrt_le_sqrt h2
      _ = √2 * N := by rw [Real.sqrt_mul (by norm_num)]
  have hpos : 0 < 1 - δ := by linarith
  -- `(1 - δ) N² ≤ N (√(1 + δ) η + √2 δ K)`, so `N ≤ (√(1 + δ) η + √2 δ K) / (1 - δ)`.
  have hmain : (1 - δ) * N ^ 2 ≤ N * (√(1 + δ) * η + √2 * δ * K) := by
    have h0 := neg_abs_le ((Φ *ᵥ restr h T₀) ⬝ᵥ (Φ *ᵥ restr h W))
    have h1 := neg_abs_le ((Φ *ᵥ restr h T₁) ⬝ᵥ (Φ *ᵥ restr h W))
    have h2 := le_abs_self ((Φ *ᵥ u) ⬝ᵥ (Φ *ᵥ h))
    have h3 : √P * η ≤ √(1 + δ) * N * η := mul_le_mul_of_nonneg_right hPN hη0
    have h4 : δ * (a + b) * K ≤ δ * (√2 * N) * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab hδ0) hK0
    have e1 : δ * (a + b) * K = δ * a * K + δ * b * K := by ring
    have e2 : N * (√(1 + δ) * η + √2 * δ * K) = √(1 + δ) * N * η + δ * (√2 * N) * K := by ring
    rw [hN2, e2]
    linarith
  have hNle : N ≤ √(1 + δ) / (1 - δ) * η + √2 * δ / (1 - δ) * K := by
    have : (1 - δ) * N ≤ √(1 + δ) * η + √2 * δ * K := by
      rcases hN0.eq_or_lt with hN00 | hN00
      · rw [← hN00, mul_zero]; positivity
      · refine le_of_mul_le_mul_left ?_ hN00
        calc N * ((1 - δ) * N) = (1 - δ) * N ^ 2 := by ring
          _ ≤ _ := hmain
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hpos]
    linarith
  -- Cauchy–Schwarz: `‖h_{T₀}‖₁ ≤ √s ‖h_{T₀}‖₂ ≤ √s N`.
  have hcsT : ∑ j ∈ T₀, |h j| ≤ √s * N := by
    have h1 : (∑ j ∈ T₀, |h j|) ^ 2 ≤ s * A := by
      calc (∑ j ∈ T₀, |h j|) ^ 2 ≤ #T₀ * ∑ j ∈ T₀, |h j| ^ 2 := sq_sum_le_card_mul_sum_sq
        _ = #T₀ * A := by simp only [sq_abs, hA]
        _ ≤ s * A := by gcongr
    calc ∑ j ∈ T₀, |h j| ≤ √(s * A) := (le_abs_self _).trans (Real.abs_le_sqrt h1)
      _ = √s * a := Real.sqrt_mul hs0.le _
      _ ≤ √s * N :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right hB0))
          (Real.sqrt_nonneg _)
  -- The tail: `‖h_W‖₂² ≤ max_W |h| ‖h_W‖₁ ≤ (M / s) (L - M) ≤ L² / s`.
  clear_value a b N η P u K L M W
  set R := ∑ j ∈ W, h j ^ 2 with hR
  have hR0 : 0 ≤ R := sum_nonneg fun j _ => sq_nonneg _
  have hRle : R ≤ K ^ 2 := by
    have h1 : R ≤ M / s * ∑ j ∈ W, |h j| := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (hbound j hj) (abs_nonneg _)
    have h2 : M / s * ∑ j ∈ W, |h j| ≤ L ^ 2 / s := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hs0.le
      rw [← hKL]
      have e : (M + ∑ j ∈ W, |h j|) ^ 2 =
          M ^ 2 + M * ∑ j ∈ W, |h j| + (M * ∑ j ∈ W, |h j| + (∑ j ∈ W, |h j|) ^ 2) := by ring
      rw [e]
      linarith [sq_nonneg M, sq_nonneg (∑ j ∈ W, |h j|), mul_nonneg hM0 hW1]
    have hK2 : K ^ 2 = L ^ 2 / s := by rw [hK, div_pow, Real.sq_sqrt hs0.le]
    rw [hK2]
    exact h1.trans h2
  have htot : ∑ j, h j ^ 2 = A + B + R := by
    rw [hR, hA, hB, hWdef, ← sum_add_sum_compl T₀, ← sum_sdiff hT₁R]
    ring
  refine ⟨N, hN0, hcsT, hNle, ?_⟩
  rw [htot, ← hN2, Real.sqrt_le_left (by positivity)]
  have e : (N + K) ^ 2 = N ^ 2 + 2 * (N * K) + K ^ 2 := by ring
  rw [e]
  linarith [mul_nonneg hN0 hK0]

end Helpers

/-- **Noiseless recovery, `ℓ₁` error** (E. J. Candès, *The restricted isometry property and its
implications for compressed sensing*, C. R. Acad. Sci. Paris, Ser. I 346 (2008) 589–592,
Theorem 1.2, eq. (4)): let `s ≥ 1` and let `Φ` have the restricted isometry property of order
`2 s` with a constant `δ < √2 - 1`. Let `xhat` be a solution of `min ‖x̃‖₁` subject to
`Φ x̃ = Φ x`. Then `‖xhat - x‖₁ ≤ C₀ ‖x - x_s‖₁` with `C₀ = 2 (1 + ρ) / (1 - ρ)` and
`ρ = √2 δ / (1 - δ)`; here `‖x - x_s‖₁` is replaced by `∑_{j ∉ S} |x j|` for an arbitrary set
`S` of at most `s` indices, an equivalent formulation since `x_s` is the best `s`-term
approximation of `x`. -/
theorem sum_abs_sub_le_of_hasRIP {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {Φ : Matrix (Fin m) ι ℝ} {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hΦ : HasRIP Φ (2 * s) δ)
    (hδ : δ < √2 - 1) {x xhat : ι → ℝ} (hfeas : Φ *ᵥ xhat = Φ *ᵥ x)
    (hmin : ∀ w : ι → ℝ, Φ *ᵥ w = Φ *ᵥ x → ∑ j, |xhat j| ≤ ∑ j, |w j|)
    {S : Finset ι} (hS : #S ≤ s) :
    ∑ j, |xhat j - x j| ≤
      2 * (1 + √2 * δ / (1 - δ)) / (1 - √2 * δ / (1 - δ)) * ∑ j ∈ Sᶜ, |x j| := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.univ_eq_empty, Finset.eq_empty_of_isEmpty Sᶜ]
  have hδ1 : δ < 1 := by
    have : √(2 : ℝ) < 2 := by norm_num [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    linarith
  set ρ := √2 * δ / (1 - δ)
  have hρ0 : 0 ≤ ρ :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hΦ.nonneg (by omega))) (sub_nonneg.mpr hδ1.le)
  have hρ : ρ < 1 := by
    rw [div_lt_one (sub_pos.mpr hδ1)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      mul_pos (sub_pos.mpr hδ) (show 0 < √(2 : ℝ) + 1 by positivity)]
  have hker : Φ *ᵥ (xhat - x) = 0 := by rw [mulVec_sub, hfeas, sub_self]
  have hnull := sum_abs_le_of_mulVec_eq_zero hs hΦ hδ1 hker hS
  change ∑ j ∈ S, |xhat j - x j| ≤ ρ * ∑ j ∈ Sᶜ, |xhat j - x j| at hnull
  have hcone := sum_abs_sub_compl_le (hmin x rfl) S
  have htail : ∑ j ∈ Sᶜ, |xhat j - x j| ≤ (2 * ∑ j ∈ Sᶜ, |x j|) / (1 - ρ) := by
    apply (le_div_iff₀ (sub_pos.mpr hρ)).2
    linarith only [hcone, hnull]
  calc
    ∑ j, |xhat j - x j| = ∑ j ∈ S, |xhat j - x j| + ∑ j ∈ Sᶜ, |xhat j - x j| :=
      (sum_add_sum_compl S _).symm
    _ ≤ (1 + ρ) * ∑ j ∈ Sᶜ, |xhat j - x j| := by linarith only [hnull]
    _ ≤ (1 + ρ) * ((2 * ∑ j ∈ Sᶜ, |x j|) / (1 - ρ)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by ring

/-- **Noisy recovery** (E. J. Candès, *The restricted isometry property and its implications for
compressed sensing*, C. R. Acad. Sci. Paris, Ser. I 346 (2008) 589–592, Theorem 1.3, eq. (8)):
let `s ≥ 1` and let `Φ` have the restricted isometry property of order `2 s` with a constant
`δ < √2 - 1`. Observe `y = Φ x + z` with `‖z‖₂ ≤ ε`, and let `xhat` be a solution of
`min ‖x̃‖₁` subject to `‖y - Φ x̃‖₂ ≤ ε` (problem (7)). Then
`‖xhat - x‖₂ ≤ C₀ s^{-1/2} ‖x - x_s‖₁ + C₁ ε` with `ρ = √2 δ / (1 - δ)`,
`α = 2 √(1 + δ) / (1 - δ)`, `C₀ = 2 (1 + ρ) / (1 - ρ)` and `C₁ = 2 α / (1 - ρ)`; here
`‖x - x_s‖₁` is replaced by `∑_{j ∉ S} |x j|` for an arbitrary set `S` of at most `s` indices,
an equivalent formulation since `x_s` is the best `s`-term approximation of `x`. -/
theorem sqrt_sum_sq_sub_le_of_hasRIP_of_noisy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {Φ : Matrix (Fin m) ι ℝ} {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hΦ : HasRIP Φ (2 * s) δ)
    (hδ : δ < √2 - 1) {x xhat : ι → ℝ} {y z : Fin m → ℝ} (hy : y = Φ *ᵥ x + z) {ε : ℝ}
    (hz : √(∑ i, z i ^ 2) ≤ ε) (hfeas : √(∑ i, (y - Φ *ᵥ xhat) i ^ 2) ≤ ε)
    (hmin : ∀ w : ι → ℝ, √(∑ i, (y - Φ *ᵥ w) i ^ 2) ≤ ε → ∑ j, |xhat j| ≤ ∑ j, |w j|)
    {S : Finset ι} (hS : #S ≤ s) :
    √(∑ j, (xhat j - x j) ^ 2) ≤
      2 * (1 + √2 * δ / (1 - δ)) / (1 - √2 * δ / (1 - δ)) / √s * ∑ j ∈ Sᶜ, |x j| +
        2 * (2 * √(1 + δ) / (1 - δ)) / (1 - √2 * δ / (1 - δ)) * ε := by
  have hδ1 : δ < 1 := by
    have : √(2 : ℝ) < 2 := by norm_num [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  set ρ := √2 * δ / (1 - δ) with hρdef
  have hρ : ρ < 1 := by
    rw [div_lt_one hpos]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      mul_pos (sub_pos.mpr hδ) (show 0 < √(2 : ℝ) + 1 by positivity)]
  have hρpos : 0 < 1 - ρ := sub_pos.mpr hρ
  have hε : 0 ≤ ε := (Real.sqrt_nonneg _).trans hz
  set κ := √(1 + δ) / (1 - δ) with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (Real.sqrt_nonneg _) hpos.le
  have hC1 : 2 * (2 * √(1 + δ) / (1 - δ)) / (1 - ρ) = 4 * κ / (1 - ρ) := by
    rw [hκ]; ring
  rw [hC1]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Finset.univ_eq_empty, Finset.eq_empty_of_isEmpty Sᶜ, sum_empty,
      Real.sqrt_zero, mul_zero, zero_add]
    positivity
  have hδ0 : 0 ≤ δ := hΦ.nonneg (by omega)
  have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hδ0) hpos.le
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsq : 0 < √(s : ℝ) := Real.sqrt_pos.mpr hs0
  set h := xhat - x with hh
  -- `‖Φ h‖₂ ≤ ‖z‖₂ + ‖y - Φ xhat‖₂ ≤ 2 ε`.
  have hΦh : √(∑ i, (Φ *ᵥ h) i ^ 2) ≤ 2 * ε := by
    have hΦh' : Φ *ᵥ h = fun i => z i - (y - Φ *ᵥ xhat) i := by
      funext i
      simp only [hh, mulVec_sub, hy, Pi.sub_apply, Pi.add_apply]
      ring
    rw [hΦh']
    linarith [sqrt_sum_sq_sub_le' z (y - Φ *ᵥ xhat)]
  obtain ⟨N, hN0, hhead, hN, htotal⟩ := exists_head_bound hs hΦ hδ0 hδ1 h hS
  -- The cone constraint (13), since `x` is feasible.
  have hxfeas : √(∑ i, (y - Φ *ᵥ x) i ^ 2) ≤ ε := by
    have : y - Φ *ᵥ x = z := by rw [hy]; abel
    rwa [this]
  have hcone := sum_abs_sub_compl_le (hmin x hxfeas) S
  change ∑ j ∈ Sᶜ, |h j| ≤ ∑ j ∈ S, |h j| + 2 * ∑ j ∈ Sᶜ, |x j| at hcone
  set L := ∑ j ∈ Sᶜ, |h j| with hL
  set e := ∑ j ∈ Sᶜ, |x j| with he
  set η := √(∑ i, (Φ *ᵥ h) i ^ 2) with hη
  -- With `Λ = L / √s`: `(1 - ρ) Λ ≤ κ η + 2 e / √s`.
  have hΛ : (1 - ρ) * (L / √s) ≤ κ * η + 2 * (e / √s) := by
    have h1 : L / √s ≤ N + 2 * (e / √s) := by
      rw [div_le_iff₀ hsq, add_mul, mul_assoc 2, div_mul_cancel₀ _ hsq.ne']
      nlinarith
    nlinarith
  have hfin : (1 - ρ) * √(∑ j, h j ^ 2) ≤ 2 * κ * η + 2 * (1 + ρ) * (e / √s) := by
    nlinarith
  have hη2 : 2 * κ * η ≤ 4 * κ * ε := by nlinarith
  have hgoal : √(∑ j, h j ^ 2) ≤ (2 * κ * η + 2 * (1 + ρ) * (e / √s)) / (1 - ρ) := by
    rw [le_div_iff₀ hρpos]; linarith
  refine hgoal.trans ?_
  rw [div_le_iff₀ hρpos]
  have : (2 * (1 + ρ) / (1 - ρ) / √s * e + 4 * κ / (1 - ρ) * ε) * (1 - ρ) =
      2 * (1 + ρ) * (e / √s) + 4 * κ * ε := by
    field_simp
  rw [this]
  linarith

/-- **Noiseless recovery, `ℓ₂` error** (E. J. Candès, *The restricted isometry property and its
implications for compressed sensing*, C. R. Acad. Sci. Paris, Ser. I 346 (2008) 589–592,
Theorem 1.2, eq. (5)): let `s ≥ 1` and let `Φ` have the restricted isometry property of order
`2 s` with a constant `δ < √2 - 1`. Let `xhat` be a solution of `min ‖x̃‖₁` subject to
`Φ x̃ = Φ x`. Then `‖xhat - x‖₂ ≤ C₀ s^{-1/2} ‖x - x_s‖₁` with `C₀ = 2 (1 + ρ) / (1 - ρ)` and
`ρ = √2 δ / (1 - δ)`; here `‖x - x_s‖₁` is replaced by `∑_{j ∉ S} |x j|` for an arbitrary set
`S` of at most `s` indices, an equivalent formulation since `x_s` is the best `s`-term
approximation of `x`. This is the case `z = 0`, `ε = 0` of
`sqrt_sum_sq_sub_le_of_hasRIP_of_noisy`. -/
theorem sqrt_sum_sq_sub_le_of_hasRIP {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {Φ : Matrix (Fin m) ι ℝ} {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hΦ : HasRIP Φ (2 * s) δ)
    (hδ : δ < √2 - 1) {x xhat : ι → ℝ} (hfeas : Φ *ᵥ xhat = Φ *ᵥ x)
    (hmin : ∀ w : ι → ℝ, Φ *ᵥ w = Φ *ᵥ x → ∑ j, |xhat j| ≤ ∑ j, |w j|)
    {S : Finset ι} (hS : #S ≤ s) :
    √(∑ j, (xhat j - x j) ^ 2) ≤
      2 * (1 + √2 * δ / (1 - δ)) / (1 - √2 * δ / (1 - δ)) / √s * ∑ j ∈ Sᶜ, |x j| := by
  have hzero : ∀ w : ι → ℝ, √(∑ i, (Φ *ᵥ x - Φ *ᵥ w) i ^ 2) ≤ 0 ↔ Φ *ᵥ w = Φ *ᵥ x := by
    intro w
    constructor
    · intro hw
      have h0 : ∑ i, (Φ *ᵥ x - Φ *ᵥ w) i ^ 2 = 0 :=
        le_antisymm (Real.sqrt_eq_zero'.mp (le_antisymm hw (Real.sqrt_nonneg _)))
          (sum_nonneg fun i _ => sq_nonneg _)
      funext i
      have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h0 i (mem_univ i)
      rw [Pi.sub_apply, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at hi
      exact hi.symm
    · intro hw
      rw [hw, sub_self]
      simp
  have hnoisy := sqrt_sum_sq_sub_le_of_hasRIP_of_noisy hs hΦ hδ (y := Φ *ᵥ x) (z := 0)
    (by rw [add_zero]) (by simp) ((hzero xhat).mpr hfeas)
    (fun w hw => hmin w ((hzero w).mp hw)) hS
  rwa [mul_zero, add_zero] at hnoisy

end MathlibExt.Analysis.Approximation.SparseRecoveryRIPWanted
