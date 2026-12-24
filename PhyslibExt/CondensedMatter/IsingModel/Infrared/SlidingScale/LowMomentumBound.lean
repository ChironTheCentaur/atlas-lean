/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.SlidingScaleBound
import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DInfiniteBubbleLog

/-!
# The Fourier transform at low momentum is at least the box sum

Let `d ≥ 3`, `0 ≤ β < β_c(d)`, `Ĝ = shat d β` the Fourier transform of the free Ising two-point
function and `χ_R` its sum over `[-R, R]^d`. There is `c = c(d) > 0` with

`Ĝ(k) ≥ c χ_R` for all `R ≥ 1` and all `k` with `|k i| ≤ 1 / R`   (`low_momentum_lower_bound`).

For `d = 3` and `β_c / 2 ≤ β < β_c` this is Lemma 14 of Y. Shmalo, *Strict power decay of critical
Ising correlations in three dimensions* (preprint, Zenodo 25190341, 2026).

## Proof

As in the preprint, start from `χ_R ≤ 2^d ∑ G ∏ tent_{2R} = π^{-d} ∫ ∏ fejer_{2R} Ĝ` and show that
the strips `|q i| < δ / R` carry little of the integral. Here this follows from the pointwise bound
`shat_le` at scale `2^(d-1) R` and the singular Fejér moments, not from pointwise bounds on `G`.
Off the strips, monotonicity of `Ĝ` and of `(1 - cos (q i)) Ĝ` compares `Ĝ(q)` with
`Ĝ((1/R)(1, …, 1))` (`shat_le_diag`), which is at most `Ĝ(k)`.
-/

@[expose] public section

namespace StatMech.Ising.Infrared.SlidingScale

open Finset MeasureTheory Filter Topology
open StatMech.Lattice StatMech.Ising.Triviality StatMech.Ising.Scaling

variable {d D : ℕ} {β : ℝ}

/-! ### Off the strips -/

/-- Moving one coordinate of modulus at least `a` to `p ≥ a`. -/
lemma shat_update_le (hβ : 0 ≤ β) (hd : 0 < d) (hS : Summable (freePhysTwoPoint d β)) {a p t : ℝ}
    (ha : 0 < a) (hap : a ≤ p) (hp : p ≤ Real.pi) (hat : a ≤ |t|) (ht : |t| ≤ Real.pi)
    (q : Fin d → ℝ) (i : Fin d) :
    shat d β (Function.update q i t) ≤
      Real.pi ^ 2 / 4 * (p / a) ^ 2 * shat d β (Function.update q i p) := by
  set X := shat d β (Function.update q i t) with hX
  set Y := shat d β (Function.update q i p) with hY
  have hX0 : 0 ≤ X := shat_nonneg hβ hd hS _
  have hY0 : 0 ≤ Y := shat_nonneg hβ hd hS _
  have hpi := Real.pi_gt_three
  have hr : 1 ≤ (p / a) ^ 2 := one_le_pow₀ ((one_le_div ha).mpr hap)
  rcases le_or_gt p |t| with h | h
  · have h1 : X ≤ Y := by
      refine shat_update_mono hβ hS q i ?_
      rw [← Real.cos_abs t]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (ha.le.trans hap) ht h
    have h2 : 1 ≤ Real.pi ^ 2 / 4 * (p / a) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by nlinarith) hr
    exact h1.trans (le_mul_of_one_le_left hY0 h2)
  · have h1 := shat_mul_mono hβ hS q i (k := t) (k' := p) (by
      rw [← Real.cos_abs t]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) hp h.le)
    have h2 : 2 / Real.pi ^ 2 * a ^ 2 ≤ 1 - Real.cos t := by
      have h3 := Real.cos_le_one_sub_mul_cos_sq ht
      have h4 : a ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ ha.le hat 2
      have h5 : 2 / Real.pi ^ 2 * a ^ 2 ≤ 2 / Real.pi ^ 2 * t ^ 2 := by gcongr
      linarith
    have h3 : 1 - Real.cos p ≤ p ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := p)]
    have h4 : 2 / Real.pi ^ 2 * a ^ 2 * X ≤ p ^ 2 / 2 * Y :=
      (mul_le_mul_of_nonneg_right h2 hX0).trans (h1.trans (mul_le_mul_of_nonneg_right h3 hY0))
    have h5 : X = Real.pi ^ 2 / (2 * a ^ 2) * (2 / Real.pi ^ 2 * a ^ 2 * X) := by field_simp
    rw [h5]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    field_simp
    ring

/-- **Off the strips**: if every `|q i| ≥ a`, then `Ĝ(q)` is at most a constant times
`Ĝ(p (1, …, 1))`. -/
theorem shat_le_diag (hβ : 0 ≤ β) (hd : 0 < d) (hS : Summable (freePhysTwoPoint d β)) {a p : ℝ}
    (ha : 0 < a) (hap : a ≤ p) (hp : p ≤ Real.pi) {q : Fin d → ℝ}
    (hq : ∀ i, a ≤ |q i| ∧ |q i| ≤ Real.pi) :
    shat d β q ≤ (Real.pi ^ 2 / 4 * (p / a) ^ 2) ^ d * shat d β fun _ => p := by
  classical
  set Λ := Real.pi ^ 2 / 4 * (p / a) ^ 2 with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  let z : Finset (Fin d) → Fin d → ℝ := fun s k => if k ∈ s then p else q k
  have key : ∀ s : Finset (Fin d), shat d β q ≤ Λ ^ s.card * shat d β (z s) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | insert i s hi ih =>
      have h1 : z (insert i s) = Function.update (z s) i p := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [z]
        · simp [z, hk]
      have h2 : z s = Function.update (z s) i (q i) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [z, hi]
        · simp [hk]
      have h3 := shat_update_le hβ hd hS ha hap hp (hq i).1 (hq i).2 (z s) i
      rw [← h2, ← h1] at h3
      rw [card_insert_of_notMem hi, pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  simpa [z] using key univ

/-! ### Fejér moments with one more singular coordinate -/

/-- `∫ ∏ fejer M (q k) |q k| ^ (-s) · |q i| ^ (-ε) ≤ B M ^ (d s + ε)`. -/
lemma exists_integral_fejer_extra_le (d : ℕ) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (h1 : s + ε < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, 0 < M → ∀ i : Fin d,
      Integrable (fun q : Fin d → ℝ =>
        ∏ k, (fejer M (q k) * |q k| ^ (-(s + if k = i then ε else 0)))) (momCube d) ∧
      ∫ q : Fin d → ℝ, ∏ k, (fejer M (q k) * |q k| ^ (-(s + if k = i then ε else 0)))
        ∂(momCube d) ≤ B * (M : ℝ) ^ (d * s + ε) := by
  obtain ⟨C, hC, hF⟩ := exists_integral_fejer_rpow_le hs (by linarith : s < 1)
  obtain ⟨C', hC', hF'⟩ := exists_integral_fejer_rpow_le (add_nonneg hs hε) h1
  refine ⟨(C + C') ^ d, by positivity, fun M hM i => ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let e : Fin d → ℝ := fun k => s + if k = i then ε else 0
  have he : ∀ k, 0 ≤ e k ∧ e k < 1 := fun k => by
    simp only [e]; split_ifs <;> constructor <;> linarith
  have hbd : ∀ k, ∫ t, fejer M t * |t| ^ (-(e k)) ∂momMeasure ≤ (C + C') * (M : ℝ) ^ (e k) :=
    fun k => by
      have hp : 0 ≤ (M : ℝ) ^ (e k) := by positivity
      by_cases hk : k = i
      · have : e k = s + ε := by simp [e, hk]
        rw [this] at hp ⊢
        nlinarith [hF' M hM]
      · have : e k = s := by simp [e, hk]
        rw [this] at hp ⊢
        nlinarith [hF M hM]
  refine ⟨Integrable.fintype_prod (f := fun k t => fejer M t * |t| ^ (-(e k)))
    fun k => integrable_fejer_rpow hM (he k).1 (he k).2, ?_⟩
  rw [momCube, integral_fintype_prod_eq_prod (fun k t => fejer M t * |t| ^ (-(e k)))]
  refine (prod_le_prod₀ (fun k _ => integral_nonneg fun t =>
    mul_nonneg (fejer_nonneg _ _) (by positivity)) fun k _ => hbd k).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.rpow_sum_of_pos hM']
  congr 2
  simp [e, sum_add_distrib]

/-! ### The lower bound -/

/-- The pointwise bound behind the strip estimate: either `q` is off the strips, or some
`(a / |q i|) ^ ε ≥ 1`. -/
lemma shat_le_strips (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint (D + 1) β)) {R : ℕ}
    (hR : 1 ≤ R) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) {q : Fin (D + 1) → ℝ}
    (hq : ∀ i, |q i| ≤ Real.pi) (h0 : ∀ i, q i ≠ 0) :
    shat (D + 1) β q ≤
      (Real.pi ^ 2 / 4 * (1 / δ) ^ 2) ^ (D + 1) * shat (D + 1) β (fun _ => 1 / (R : ℝ)) +
      ∑ i, (δ / R) ^ ε * |q i| ^ (-ε) *
        (2 ^ D * ((8 * Real.pi) ^ (D + 1) *
            boxSum (freePhysTwoPoint (D + 1) β) (2 ^ D * R)) *
          (1 + Real.pi ^ 2 / (R : ℝ) ^ 2 * ∏ k, |q k| ^ (-(2 / ((D + 1 : ℕ) : ℝ))))) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hpi := Real.pi_gt_three
  have hbox : 0 ≤ boxSum (freePhysTwoPoint (D + 1) β) (2 ^ D * R) :=
    boxSum_nonneg (fun x => i4b_freePhys_nonneg hβ x) _
  set W := 2 ^ D * ((8 * Real.pi) ^ (D + 1) * boxSum (freePhysTwoPoint (D + 1) β) (2 ^ D * R)) *
    (1 + Real.pi ^ 2 / (R : ℝ) ^ 2 * ∏ k, |q k| ^ (-(2 / ((D + 1 : ℕ) : ℝ)))) with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ ∏ k, |q k| ^ (-(2 / ((D + 1 : ℕ) : ℝ))) := prod_nonneg fun k _ => by positivity
    positivity
  have hterm : ∀ i ∈ (univ : Finset (Fin (D + 1))), 0 ≤ (δ / R) ^ ε * |q i| ^ (-ε) * W :=
    fun i _ => by positivity
  have hdiag : 0 ≤ shat (D + 1) β (fun _ => 1 / (R : ℝ)) :=
    shat_nonneg hβ (Nat.succ_pos D) hS _
  by_cases h : ∀ i, δ / R ≤ |q i|
  · have h1 := shat_le_diag hβ (Nat.succ_pos D) hS (a := δ / R) (p := 1 / R) (by positivity)
      (by gcongr) (((div_le_one hR0).mpr hR').trans (by linarith)) fun i => ⟨h i, hq i⟩
    have h2 : 1 / (R : ℝ) / (δ / R) = 1 / δ := by field_simp
    rw [h2] at h1
    exact h1.trans (le_add_of_nonneg_right (sum_nonneg hterm))
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hqi : 0 < |q i| := abs_pos.mpr (h0 i)
    have h1 : shat (D + 1) β q ≤ W := by
      have := shat_le hβ hS (ℓ := 2 ^ D * R) (Nat.le_mul_of_pos_right _ hR) hq h0
      have e : (2 : ℝ) ^ D / ((2 ^ D * R : ℕ) : ℝ) = 1 / R := by push_cast; field_simp
      rw [e] at this
      refine this.trans_eq ?_
      rw [hW]; congr 3; ring
    have h2 : 1 ≤ (δ / R) ^ ε * |q i| ^ (-ε) := by
      rw [Real.rpow_neg hqi.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hqi.le hi.le hε
    have h3 : W ≤ ∑ i, (δ / R) ^ ε * |q i| ^ (-ε) * W :=
      (le_mul_of_one_le_left hW0 h2).trans (single_le_sum hterm (mem_univ i))
    have h4 : 0 ≤ (Real.pi ^ 2 / 4 * (1 / δ) ^ 2) ^ (D + 1) *
        shat (D + 1) β (fun _ => 1 / (R : ℝ)) := by positivity
    linarith

/-- The lower bound whenever `G` is summable. -/
theorem exists_shat_ge_boxSum (hD : 2 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ β, 0 ≤ β → Summable (freePhysTwoPoint (D + 1) β) →
      ∀ R : ℕ, 1 ≤ R → ∀ k : Fin (D + 1) → ℝ, (∀ i, |k i| ≤ 1 / R) →
        c * boxSum (freePhysTwoPoint (D + 1) β) R ≤ shat (D + 1) β k := by
  have hpi := Real.pi_gt_three
  set s : ℝ := 2 / ((D + 1 : ℕ) : ℝ) with hs
  have hD1 : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by
    rw [hs, div_lt_one hD1]
    exact_mod_cast (by omega : 2 < D + 1)
  set ε : ℝ := (1 - s) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨C0, hC0, hF0⟩ := exists_integral_fejer_rpow_le le_rfl one_pos
  obtain ⟨B0, hB0, hI0⟩ := exists_integral_fejer_extra_le (D + 1) le_rfl hε0.le
    (by rw [hε]; linarith : (0 : ℝ) + ε < 1)
  obtain ⟨B1, hB1, hI1⟩ := exists_integral_fejer_extra_le (D + 1) hs0 hε0.le
    (by rw [hε]; linarith : s + ε < 1)
  obtain ⟨C, hC, hsl⟩ := exists_boxSum_le_of_summable' hD
  -- the constant of the strips
  set A : ℝ := (D + 1 : ℕ) * (2 ^ D * ((8 * Real.pi) ^ (D + 1) * (C * (2 ^ D) ^ 2)) *
    (2 ^ ε * (B0 + 4 * Real.pi ^ 2 * B1))) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ^ ε * A ≤ Real.pi ^ (D + 1) / 2 := by
    have hlim : Tendsto (fun δ : ℝ => δ ^ ε * A) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ => δ ^ ε * A) (𝓝 0) (𝓝 ((0 : ℝ) ^ ε * A)) :=
        ((Real.continuous_rpow_const hε0.le).tendsto 0).mul_const A
      rw [Real.zero_rpow hε0.ne', zero_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have h2 := hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < Real.pi ^ (D + 1) / 2))
    obtain ⟨δ, h3, h4⟩ := (h2.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
    exact ⟨δ, h4.1, h4.2, h3⟩
  set Λ : ℝ := (Real.pi ^ 2 / 4 * (1 / δ) ^ 2) ^ (D + 1) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  refine ⟨Real.pi ^ (D + 1) / 2 / (Λ * C0 ^ (D + 1)), by positivity,
    fun β hβ hS R hR k hk => ?_⟩
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  set χ := boxSum (freePhysTwoPoint (D + 1) β) R with hχ
  have hχ0 : 0 ≤ χ := boxSum_nonneg (fun x => i4b_freePhys_nonneg hβ x) R
  set T := shat (D + 1) β (fun _ => 1 / (R : ℝ)) with hT
  have hT0 : 0 ≤ T := shat_nonneg hβ (Nat.succ_pos D) hS _
  have hTk : T ≤ shat (D + 1) β k := by
    refine shat_mono hβ hS fun i => ?_
    rw [← Real.cos_abs (k i)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (((div_le_one hR0).mpr hR').trans (by linarith)) (hk i)
  refine le_trans ?_ hTk
  have hM : 0 < 2 * R := by omega
  set K := 2 ^ D * ((8 * Real.pi) ^ (D + 1) *
    boxSum (freePhysTwoPoint (D + 1) β) (2 ^ D * R)) with hK
  have hK0 : 0 ≤ K := by
    have := boxSum_nonneg (fun x => i4b_freePhys_nonneg (d := D + 1) hβ x) (2 ^ D * R)
    positivity
  have hKχ : K ≤ 2 ^ D * ((8 * Real.pi) ^ (D + 1) * (C * (2 ^ D) ^ 2)) * χ := by
    have h1 := hsl β hβ hS R (2 ^ D * R) hR (Nat.le_mul_of_pos_left _ (by positivity))
    have e : ((2 ^ D * R : ℕ) : ℝ) / R = 2 ^ D := by push_cast; field_simp
    rw [e] at h1
    calc K ≤ 2 ^ D * ((8 * Real.pi) ^ (D + 1) * (C * (2 ^ D) ^ 2 * χ)) := by
          rw [hK]; gcongr
      _ = _ := by ring
  -- the two families of integrals
  set f0 : Fin (D + 1) → (Fin (D + 1) → ℝ) → ℝ := fun i q =>
    ∏ k, (fejer (2 * R) (q k) * |q k| ^ (-((0 : ℝ) + if k = i then ε else 0))) with hf0
  set f1 : Fin (D + 1) → (Fin (D + 1) → ℝ) → ℝ := fun i q =>
    ∏ k, (fejer (2 * R) (q k) * |q k| ^ (-(s + if k = i then ε else 0))) with hf1
  have hfF : Integrable (fun q : Fin (D + 1) → ℝ => ∏ k, fejer (2 * R) (q k)) (momCube _) :=
    Integrable.of_bound (C := ((2 * R : ℕ) : ℝ) ^ (D + 1))
      (continuous_prod_fejer _).aestronglyMeasurable (Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (prod_fejer_nonneg _ q)]; exact prod_fejer_le _ q)
  have hIF : ∫ q : Fin (D + 1) → ℝ, ∏ k, fejer (2 * R) (q k) ∂(momCube _) ≤ C0 ^ (D + 1) := by
    rw [momCube, integral_fintype_prod_eq_prod (fun _ t => fejer (2 * R) t), prod_const,
      card_univ, Fintype.card_fin]
    refine pow_le_pow_left₀ (integral_nonneg fun t => fejer_nonneg _ _) ?_ _
    simpa using hF0 (2 * R) hM
  have hsplit : ∀ (r : ℝ) (i : Fin (D + 1)) (q : Fin (D + 1) → ℝ), (∀ k, q k ≠ 0) →
      ∏ k, (fejer (2 * R) (q k) * |q k| ^ (-(r + if k = i then ε else 0))) =
        (∏ k, fejer (2 * R) (q k)) * (∏ k, |q k| ^ (-r)) * |q i| ^ (-ε) := fun r i q hq => by
    have h1 : ∀ k, fejer (2 * R) (q k) * |q k| ^ (-(r + if k = i then ε else 0)) =
        fejer (2 * R) (q k) * |q k| ^ (-r) * if k = i then |q k| ^ (-ε) else 1 := fun k => by
      split_ifs
      · rw [neg_add, Real.rpow_add (abs_pos.mpr (hq k)), mul_assoc]
      · rw [add_zero, mul_one]
    simp_rw [h1]
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ i fun k => |q k| ^ (-ε)]
    simp
  set a := (δ / R) ^ ε with ha
  have ha0 : 0 ≤ a := by positivity
  have hint : ∫ q, (∏ k, fejer (2 * R) (q k)) * shat (D + 1) β q ∂(momCube _) ≤
      Λ * T * C0 ^ (D + 1) + ∑ i : Fin (D + 1), a * K *
        (B0 * ((2 * R : ℕ) : ℝ) ^ ε +
          Real.pi ^ 2 / (R : ℝ) ^ 2 * (B1 * ((2 * R : ℕ) : ℝ) ^ (2 + ε))) := by
    have hg : ∀ i, Integrable (fun q => a * K * (f0 i q + Real.pi ^ 2 / (R : ℝ) ^ 2 * f1 i q))
        (momCube (D + 1)) := fun i =>
      ((hI0 (2 * R) hM i).1.add ((hI1 (2 * R) hM i).1.const_mul _)).const_mul _
    calc ∫ q, (∏ k, fejer (2 * R) (q k)) * shat (D + 1) β q ∂(momCube _)
        ≤ ∫ q : Fin (D + 1) → ℝ, (Λ * T * ∏ k, fejer (2 * R) (q k) +
            ∑ i, a * K * (f0 i q + Real.pi ^ 2 / (R : ℝ) ^ 2 * f1 i q)) ∂(momCube _) := by
          refine integral_mono_ae (integrable_fejer_shat hS _)
            ((hfF.const_mul _).add (integrable_finsetSum _ fun i _ => hg i)) ?_
          filter_upwards [ae_momCube] with q hq
          have h := mul_le_mul_of_nonneg_left
            (shat_le_strips hβ hS hR hδ0 hδ1 hε0.le (fun i => (hq i).1) fun i => (hq i).2)
            (prod_fejer_nonneg (2 * R) q)
          refine h.trans_eq ?_
          rw [mul_add, mul_sum]
          congr 1
          · ring
          · refine sum_congr rfl fun i _ => ?_
            simp only [hf0, hf1]
            rw [hsplit 0 i q fun k => (hq k).2, hsplit s i q fun k => (hq k).2]
            simp only [neg_zero, Real.rpow_zero, prod_const_one, mul_one]
            ring
      _ = Λ * T * ∫ q : Fin (D + 1) → ℝ, ∏ k, fejer (2 * R) (q k) ∂(momCube _) +
            ∑ i, a * K * (∫ q, f0 i q ∂(momCube _) +
              Real.pi ^ 2 / (R : ℝ) ^ 2 * ∫ q, f1 i q ∂(momCube _)) := by
          rw [integral_add (hfF.const_mul _) (integrable_finsetSum _ fun i _ => hg i),
            integral_const_mul, integral_finsetSum _ fun i _ => hg i]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [integral_const_mul, integral_add (hI0 (2 * R) hM i).1
            ((hI1 (2 * R) hM i).1.const_mul _), integral_const_mul]
      _ ≤ _ := by
          have h0 : ∀ i, ∫ q, f0 i q ∂(momCube _) ≤ B0 * ((2 * R : ℕ) : ℝ) ^ ε := fun i => by
            have := (hI0 (2 * R) hM i).2
            rwa [mul_zero, zero_add] at this
          have h1 : ∀ i, ∫ q, f1 i q ∂(momCube _) ≤ B1 * ((2 * R : ℕ) : ℝ) ^ (2 + ε) :=
            fun i => by
              have := (hI1 (2 * R) hM i).2
              rwa [hs, mul_div_cancel₀ _ hD1.ne'] at this
          gcongr with i
          · exact h0 i
          · exact h1 i
  -- evaluate the strip term
  have hstrip : ∑ _i : Fin (D + 1), a * K * (B0 * ((2 * R : ℕ) : ℝ) ^ ε +
      Real.pi ^ 2 / (R : ℝ) ^ 2 * (B1 * ((2 * R : ℕ) : ℝ) ^ (2 + ε))) ≤
        Real.pi ^ (D + 1) / 2 * χ := by
    have e1 : ((2 * R : ℕ) : ℝ) ^ (2 + ε) = 4 * (R : ℝ) ^ 2 * ((2 * R : ℕ) : ℝ) ^ ε := by
      rw [Real.rpow_add (by positivity), Real.rpow_two]; push_cast; ring
    have e2 : a * ((2 * R : ℕ) : ℝ) ^ ε = δ ^ ε * 2 ^ ε := by
      rw [ha, ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow hδ0.le
        (by norm_num)]
      congr 1; push_cast; field_simp
    have e3 : a * K * (B0 * ((2 * R : ℕ) : ℝ) ^ ε +
        Real.pi ^ 2 / (R : ℝ) ^ 2 * (B1 * ((2 * R : ℕ) : ℝ) ^ (2 + ε))) =
        a * ((2 * R : ℕ) : ℝ) ^ ε * (K * (B0 + 4 * Real.pi ^ 2 * B1)) := by
      rw [e1]; field_simp
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, e3, e2]
    calc ((D + 1 : ℕ) : ℝ) * (δ ^ ε * 2 ^ ε * (K * (B0 + 4 * Real.pi ^ 2 * B1)))
        ≤ ((D + 1 : ℕ) : ℝ) * (δ ^ ε * 2 ^ ε *
          (2 ^ D * ((8 * Real.pi) ^ (D + 1) * (C * (2 ^ D) ^ 2)) * χ *
            (B0 + 4 * Real.pi ^ 2 * B1))) := by gcongr
      _ = δ ^ ε * A * χ := by rw [hA]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ hχ0
  -- the lower bound of the integral
  have hlow : Real.pi ^ (D + 1) * χ ≤
      ∫ q, (∏ k, fejer (2 * R) (q k)) * shat (D + 1) β q ∂(momCube _) := by
    have h1 := integral_fejer_mul_fourierCos hS (2 * R)
    have h2 := boxSum_le_tsum_tent hβ hS (L := R) hR
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.pi ^ (D + 1))
    refine h3.trans_eq (Eq.trans ?_ h1.symm)
    rw [mul_pow]; ring
  have hfin : Real.pi ^ (D + 1) / 2 * χ ≤ Λ * C0 ^ (D + 1) * T := by
    have := hlow.trans (hint.trans (add_le_add_right hstrip _))
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Low-momentum lower bound** (for `d = 3`: Lemma 14 of Y. Shmalo, Zenodo 25190341). For `d ≥ 3`
there is `c = c(d) > 0` such that for every `0 ≤ β < β_c(d)`, every `R ≥ 1` and every `k` with
`|k i| ≤ 1 / R` for all `i`, `∑_x ⟨σ_0 σ_x⟩_β cos (k · x) ≥ c ∑_{‖x‖_∞ ≤ R} ⟨σ_0 σ_x⟩_β`. -/
theorem low_momentum_lower_bound (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ β, 0 ≤ β → β < Ising.betaC d → ∀ R : ℕ, 1 ≤ R →
      ∀ k : Fin d → ℝ, (∀ i, |k i| ≤ 1 / R) →
        c * boxSum (freePhysTwoPoint d β) R ≤ shat d β k := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  obtain ⟨c, hc, h⟩ := exists_shat_ge_boxSum (D := D) (by omega)
  exact ⟨c, hc, fun β hβ hβc =>
    h β hβ (isingSusc_summable_subcritical (by omega) hβ hβc).1⟩

end StatMech.Ising.Infrared.SlidingScale
