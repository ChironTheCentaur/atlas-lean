/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CubeCutoff

/-!
# The potential of a tent far from its support

`tau R t = (R - |t|)₊ / R²` is a tent on `ℤ` of width `R` and mass of order one, and
`tentProd R x = ∏ tau R (x i)`. For a kernel `G ≥ 0` on `ℤ^d` with `G z ≤ M` for `‖z‖_∞ ≥ R`, the
potential `pot G (tentProd R) x = ∑ tentProd R y G (y - x)` has, at every `x` with `‖x‖_∞ ≥ 2 R`,
size at most `3^d M`, first differences at most `3^d M / R` and second differences at most
`2 · 3^d M / R²`: the differences are moved to the tent. No regularity of `G` is used.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Field

open Finset
open StatMech.Ising.Scaling

variable {d : ℕ}

/-! ### The tent on `ℤ` -/

/-- The tent `(R - |t|)₊ / R²`. -/
noncomputable def tau (R : ℕ) (t : ℤ) : ℝ := max 0 ((R : ℝ) - |(t : ℝ)|) / (R : ℝ) ^ 2

lemma tau_nonneg (R : ℕ) (t : ℤ) : 0 ≤ tau R t := by unfold tau; positivity

lemma tau_eq_zero {R : ℕ} {t : ℤ} (h : (R : ℤ) ≤ |t|) : tau R t = 0 := by
  have : (R : ℝ) ≤ ((|t| : ℤ) : ℝ) := by exact_mod_cast h
  rw [Int.cast_abs] at this
  rw [tau, max_eq_left (by linarith), zero_div]

lemma tau_of_le {R : ℕ} {t : ℤ} (h : |t| ≤ R) : tau R t = ((R : ℝ) - |(t : ℝ)|) / (R : ℝ) ^ 2 := by
  have : ((|t| : ℤ) : ℝ) ≤ R := by exact_mod_cast h
  rw [Int.cast_abs] at this
  rw [tau, max_eq_right (by linarith)]

lemma card_Icc_real {R : ℕ} (hR : 1 ≤ R) : ((Icc (-(R : ℤ)) R).card : ℝ) ≤ 3 * R := by
  have : (Icc (-(R : ℤ)) R).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [this]; push_cast; linarith

lemma sum_tau_le {R : ℕ} (hR : 1 ≤ R) : ∑ t ∈ Icc (-(R : ℤ)) R, tau R t ≤ 3 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : ∀ t ∈ Icc (-(R : ℤ)) R, tau R t ≤ 1 / R := fun t ht => by
    rw [tau_of_le (abs_le.mpr (mem_Icc.mp ht)), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg (t : ℝ)]
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  calc _ ≤ 3 * (R : ℝ) * (1 / R) := by gcongr; exact card_Icc_real hR
    _ = 3 := by field_simp

lemma sum_range_sub (R : ℕ) (a : ℝ) :
    ∑ t ∈ range R, (a - (t : ℝ)) = R * a - (R : ℝ) * (R - 1) / 2 := by
  induction R with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma half_le_sum_tau {R : ℕ} (hR : 1 ≤ R) : 1 / 2 ≤ ∑ t ∈ Icc (-(R : ℤ)) R, tau R t := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hsub : (range R).map ⟨fun n : ℕ => (n : ℤ), Nat.cast_injective⟩ ⊆ Icc (-(R : ℤ)) R := by
    intro t ht
    simp only [mem_map, mem_range, Function.Embedding.coeFn_mk] at ht
    obtain ⟨n, hn, rfl⟩ := ht
    rw [mem_Icc]; omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => tau_nonneg R t)
  rw [sum_map]
  have h1 : ∀ n ∈ range R, tau R ((⟨fun n : ℕ => (n : ℤ), Nat.cast_injective⟩ : ℕ ↪ ℤ) n) =
      ((R : ℝ) - n) / (R : ℝ) ^ 2 := fun n hn => by
    have := mem_range.mp hn
    simp only [Function.Embedding.coeFn_mk]
    rw [tau_of_le (by rw [Nat.abs_cast]; omega), Int.cast_natCast, Nat.abs_cast]
  rw [sum_congr rfl h1, ← sum_div, sum_range_sub, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

lemma abs_tau_sub_le {R : ℕ} (hR : 1 ≤ R) (t : ℤ) {δ : ℤ} (hδ : |δ| ≤ 1) :
    |tau R (t + δ) - tau R t| ≤ 1 / (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [tau, tau, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (R : ℝ) ^ 2)]
  gcongr
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_sub_cancel_left]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  have : (t : ℝ) - ((t + δ : ℤ) : ℝ) = -((δ : ℤ) : ℝ) := by push_cast; ring
  rw [this, abs_neg, ← Int.cast_abs]
  exact_mod_cast hδ

lemma sum_abs_tau_sub_le {R : ℕ} (hR : 1 ≤ R) {δ : ℤ} (hδ : |δ| ≤ 1) :
    ∑ t ∈ Icc (-(R : ℤ)) R, |tau R (t + δ) - tau R t| ≤ 3 / R := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  refine (sum_le_card_nsmul _ _ _ fun t _ => abs_tau_sub_le hR t hδ).trans ?_
  rw [nsmul_eq_mul]
  calc _ ≤ 3 * (R : ℝ) * (1 / (R : ℝ) ^ 2) := by gcongr; exact card_Icc_real hR
    _ = _ := by field_simp

/-- The second difference of the tent vanishes except at `0` and `± R`. -/
lemma tau_second_diff_eq_zero {R : ℕ} {t : ℤ} (h0 : t ≠ 0) (h1 : t ≠ R) (h2 : t ≠ -R) :
    tau R (t + 1) + tau R (t - 1) - 2 * tau R t = 0 := by
  rcases le_or_gt |t| R with h | h
  · have hlt : |t| < R := lt_of_le_of_ne h fun e => by
      rcases abs_choice t with c | c <;> omega
    obtain ⟨ha, hb⟩ := abs_lt.mp hlt
    rw [tau_of_le (abs_le.mpr ⟨by omega, by omega⟩), tau_of_le (abs_le.mpr ⟨by omega, by omega⟩),
      tau_of_le h]
    rcases lt_or_gt_of_ne h0 with hn | hn
    · have hn' : (t : ℝ) + 1 ≤ 0 := by exact_mod_cast hn
      push_cast
      rw [abs_of_nonpos hn', abs_of_nonpos (by linarith : (t : ℝ) - 1 ≤ 0),
        abs_of_nonpos (by linarith : (t : ℝ) ≤ 0)]
      ring
    · have hn' : (1 : ℝ) ≤ t := by exact_mod_cast hn
      push_cast
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t + 1),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - 1),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
      ring
  · rw [lt_abs] at h
    rw [tau_eq_zero (le_abs.mpr (by omega)), tau_eq_zero (le_abs.mpr (by omega)),
      tau_eq_zero (le_abs.mpr (by omega))]
    ring

lemma sum_abs_tau_second_diff_le {R : ℕ} (hR : 1 ≤ R) :
    ∑ t ∈ Icc (-(R : ℤ)) R, |tau R (t + 1) + tau R (t - 1) - 2 * tau R t| ≤ 6 / (R : ℝ) ^ 2 := by
  have h1 : ∀ t : ℤ, |tau R (t + 1) + tau R (t - 1) - 2 * tau R t| ≤ 2 / (R : ℝ) ^ 2 := fun t => by
    have a := abs_tau_sub_le hR t (δ := 1) (by norm_num)
    have b := abs_tau_sub_le hR t (δ := -1) (by norm_num)
    calc _ = |(tau R (t + 1) - tau R t) + (tau R (t + -1) - tau R t)| := by
          congr 1; rw [← sub_eq_add_neg t]; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add a b)
      _ = _ := by ring
  have h2 : ∑ t ∈ Icc (-(R : ℤ)) R, |tau R (t + 1) + tau R (t - 1) - 2 * tau R t| ≤
      ∑ t ∈ ({0, (R : ℤ), -(R : ℤ)} : Finset ℤ),
        |tau R (t + 1) + tau R (t - 1) - 2 * tau R t| := by
    rw [← sum_subset (inter_subset_left (s₁ := Icc (-(R : ℤ)) R)
      (s₂ := {0, (R : ℤ), -(R : ℤ)})) fun t ht hc => ?_]
    · exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _
    · simp only [mem_inter, ht, true_and, mem_insert, mem_singleton, not_or] at hc
      rw [tau_second_diff_eq_zero hc.1 hc.2.1 hc.2.2, abs_zero]
  refine h2.trans ((sum_le_card_nsmul _ _ _ fun t _ => h1 t).trans ?_)
  rw [nsmul_eq_mul]
  have : (({0, (R : ℤ), -(R : ℤ)} : Finset ℤ).card : ℝ) ≤ 3 := by exact_mod_cast card_le_three
  calc _ ≤ 3 * (2 / (R : ℝ) ^ 2) := by gcongr
    _ = _ := by ring

/-! ### Products -/

/-- `∏ tau R (x i)`. -/
noncomputable def tentProd (R : ℕ) (x : Fin d → ℤ) : ℝ := ∏ i, tau R (x i)

lemma tentProd_nonneg (R : ℕ) (x : Fin d → ℤ) : 0 ≤ tentProd R x :=
  prod_nonneg fun _ _ => tau_nonneg R _

lemma tentProd_eq_zero {R : ℕ} {x : Fin d → ℤ} {i : Fin d} (h : (R : ℤ) ≤ |x i|) :
    tentProd R x = 0 := prod_eq_zero (mem_univ i) (tau_eq_zero h)

/-- Sums over the cube of a function of one coordinate times a tent in the others. -/
lemma sum_abs_mul_prod_erase_le {R : ℕ} (hR : 1 ≤ R) (i : Fin d) {k : ℤ → ℝ} {A : ℝ}
    (hA : ∑ t ∈ Icc (-(R : ℤ)) R, |k t| ≤ A) :
    ∑ x ∈ symBox d R, |k (x i) * ∏ j ∈ univ.erase i, tau R (x j)| ≤ A * 3 ^ (d - 1) := by
  let F : Fin d → ℤ → ℝ := fun j t => if j = i then |k t| else tau R t
  have h1 : ∀ x : Fin d → ℤ, |k (x i) * ∏ j ∈ univ.erase i, tau R (x j)| = ∏ j, F j (x j) :=
    fun x => by
      rw [abs_mul, abs_of_nonneg (prod_nonneg fun j _ => tau_nonneg R _),
        ← mul_prod_erase univ _ (mem_univ i)]
      congr 1
      · simp [F]
      · refine prod_congr rfl fun j hj => ?_
        simp [F, ne_of_mem_erase hj]
  have hk0 : 0 ≤ ∑ t ∈ Icc (-(R : ℤ)) R, |k t| := sum_nonneg fun _ _ => abs_nonneg _
  simp_rw [h1]
  rw [symBox, ← prod_univ_sum (fun _ => Icc (-(R : ℤ)) R) F, ← mul_prod_erase univ _ (mem_univ i)]
  refine mul_le_mul (by simpa [F] using hA) ?_ (prod_nonneg fun j hj => ?_) (hk0.trans hA)
  · calc _ ≤ ∏ j ∈ univ.erase i, (3 : ℝ) := by
          refine prod_le_prod₀ (fun j hj => ?_) fun j hj => ?_
          · simp only [F, ne_of_mem_erase hj, ite_false]
            exact sum_nonneg fun _ _ => tau_nonneg R _
          · simp only [F, ne_of_mem_erase hj, ite_false]
            exact sum_tau_le hR
      _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  · simp only [F, ne_of_mem_erase hj, ite_false]
    exact sum_nonneg fun _ _ => tau_nonneg R _

lemma sum_tentProd_eq (R : ℕ) :
    ∑ x ∈ symBox d R, tentProd R x = (∑ t ∈ Icc (-(R : ℤ)) R, tau R t) ^ d := by
  simp only [tentProd]
  rw [symBox, ← prod_univ_sum (fun _ => Icc (-(R : ℤ)) R) fun _ t => tau R t, prod_const,
    card_univ, Fintype.card_fin]

/-! ### Potentials -/

/-- `∑ K y G (y - x)`. -/
noncomputable def pot (G K : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ := ∑' y, K y * G (y - x)

lemma pot_eq_sum (G : (Fin d → ℤ) → ℝ) {K : (Fin d → ℤ) → ℝ} {S : Finset (Fin d → ℤ)}
    (hK : ∀ y ∉ S, K y = 0) (x : Fin d → ℤ) : pot G K x = ∑ y ∈ S, K y * G (y - x) :=
  tsum_eq_sum fun y hy => by rw [hK y hy, zero_mul]

lemma pot_add (G K : (Fin d → ℤ) → ℝ) (x e : Fin d → ℤ) :
    pot G K (x + e) = pot G (fun y => K (y + e)) x := by
  rw [pot, pot, ← (Equiv.addRight e).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]

lemma abs_sum_mul_le {G K : (Fin d → ℤ) → ℝ} {S : Finset (Fin d → ℤ)} {x : Fin d → ℤ} {M A : ℝ}
    (hG : ∀ y ∈ S, |G (y - x)| ≤ M) (hM : 0 ≤ M) (hA : ∑ y ∈ S, |K y| ≤ A) :
    |∑ y ∈ S, K y * G (y - x)| ≤ A * M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ y ∈ S, |K y| * M := sum_le_sum fun y hy => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG y hy) (abs_nonneg _)
    _ = (∑ y ∈ S, |K y|) * M := (sum_mul _ _ _).symm
    _ ≤ _ := by gcongr

section Bounds

variable {G : (Fin d → ℤ) → ℝ} {R : ℕ} {M : ℝ} {x : Fin d → ℤ}

lemma abs_kernel_le (hG : ∀ z : Fin d → ℤ, (∃ i, (R : ℤ) ≤ |z i|) → |G z| ≤ M)
    (hx : ∃ i, 2 * (R : ℤ) ≤ |x i|) : ∀ y ∈ symBox d R, |G (y - x)| ≤ M := fun y hy => by
  obtain ⟨i, hi⟩ := hx
  refine hG _ ⟨i, ?_⟩
  have h1 := mem_symBox.mp hy i
  have h2 := abs_sub_abs_le_abs_sub (x i) (y i)
  rw [Pi.sub_apply, abs_sub_comm]
  omega

lemma tentProd_eq_zero_of_notMem (y : Fin d → ℤ) (hy : y ∉ symBox d R) : tentProd R y = 0 := by
  simp only [mem_symBox, not_forall, not_le] at hy
  obtain ⟨i, hi⟩ := hy
  exact tentProd_eq_zero hi.le

lemma tentProd_shift_eq_zero (i : Fin d) {δ : ℤ} (hδ : |δ| ≤ 1) (y : Fin d → ℤ)
    (hy : y ∉ symBox d R) : tentProd R (y + Pi.single i δ) = 0 := by
  simp only [mem_symBox, not_forall, not_le] at hy
  obtain ⟨j, hj⟩ := hy
  refine tentProd_eq_zero (i := j) ?_
  have h1 : |(Pi.single i δ : Fin d → ℤ) j| ≤ 1 := by
    by_cases h : j = i
    · subst h; simpa using hδ
    · simp [h]
  have h2 := abs_sub_abs_le_abs_sub (y j) (-(Pi.single i δ : Fin d → ℤ) j)
  rw [abs_neg, sub_neg_eq_add] at h2
  rw [Pi.add_apply]
  omega

lemma pow_pred_mul_three (i : Fin d) : (3 : ℝ) ^ (d - 1) * 3 = 3 ^ d := by
  rw [← pow_succ, Nat.sub_add_cancel i.pos]

lemma abs_pot_le (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hG : ∀ z : Fin d → ℤ, (∃ i, (R : ℤ) ≤ |z i|) → |G z| ≤ M)
    (hx : ∃ i, 2 * (R : ℤ) ≤ |x i|) : |pot G (tentProd R) x| ≤ 3 ^ d * M := by
  rw [pot_eq_sum G tentProd_eq_zero_of_notMem]
  refine abs_sum_mul_le (abs_kernel_le hG hx) hM ?_
  simp_rw [abs_of_nonneg (tentProd_nonneg R _)]
  rw [sum_tentProd_eq]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => tau_nonneg R _) (sum_tau_le hR) d

lemma abs_pot_sub_le (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hG : ∀ z : Fin d → ℤ, (∃ i, (R : ℤ) ≤ |z i|) → |G z| ≤ M)
    (hx : ∃ i, 2 * (R : ℤ) ≤ |x i|) (i : Fin d) {δ : ℤ} (hδ : |δ| ≤ 1) :
    |pot G (tentProd R) (x + Pi.single i δ) - pot G (tentProd R) x| ≤ 3 ^ d * M / R := by
  rw [pot_add, pot_eq_sum G tentProd_eq_zero_of_notMem,
    pot_eq_sum G (tentProd_shift_eq_zero i hδ), ← sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (abs_sum_mul_le (abs_kernel_le hG hx) hM ?_).trans_eq (b := 3 / R * 3 ^ (d - 1) * M) ?_
  · refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_))
      (sum_abs_mul_prod_erase_le hR i (k := fun t => tau R (t + δ) - tau R t)
        (sum_abs_tau_sub_le hR hδ))
    rw [tentProd, tentProd, prod_add_single, prod_eq_mul_erase _ y i, ← sub_mul]
  · rw [← pow_pred_mul_three i]; ring

lemma abs_pot_second_diff_le (hR : 1 ≤ R) (hM : 0 ≤ M)
    (hG : ∀ z : Fin d → ℤ, (∃ i, (R : ℤ) ≤ |z i|) → |G z| ≤ M)
    (hx : ∃ i, 2 * (R : ℤ) ≤ |x i|) (i : Fin d) :
    |pot G (tentProd R) (x + Pi.single i 1) + pot G (tentProd R) (x + Pi.single i (-1)) -
      2 * pot G (tentProd R) x| ≤ 2 * (3 ^ d * M) / R ^ 2 := by
  rw [pot_add, pot_add, pot_eq_sum G tentProd_eq_zero_of_notMem,
    pot_eq_sum G (tentProd_shift_eq_zero i (by norm_num)),
    pot_eq_sum G (tentProd_shift_eq_zero i (by norm_num)), ← sum_add_distrib, mul_sum,
    ← sum_sub_distrib]
  simp_rw [← mul_assoc, ← add_mul, ← sub_mul]
  refine (abs_sum_mul_le (abs_kernel_le hG hx) hM ?_).trans_eq
    (b := 6 / (R : ℝ) ^ 2 * 3 ^ (d - 1) * M) ?_
  · refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_))
      (sum_abs_mul_prod_erase_le hR i
        (k := fun t => tau R (t + 1) + tau R (t - 1) - 2 * tau R t)
        (sum_abs_tau_second_diff_le hR))
    rw [tentProd, tentProd, tentProd, prod_add_single, prod_add_single, prod_eq_mul_erase _ y i,
      ← mul_assoc, ← add_mul, ← sub_mul, ← sub_eq_add_neg]
  · rw [← pow_pred_mul_three i]; ring

end Bounds

end StatMech.Ising.Scaling.Field
