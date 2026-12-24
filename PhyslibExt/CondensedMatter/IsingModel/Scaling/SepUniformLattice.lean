/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LatticeLimitIdentify
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingMMSMonotonicity

/-!
# Diameter-free lattice bounds on the normalized 3D Ising correlations at separation

Our own Ising-specific route to the order-`0` part of Qiu's `sec:regularity` bound (the
diameter-independent density bound at minimum separation `δ`). Everything here is on the lattice
and translation invariant, so the diameter never enters.

* `critG_mul_cube_le` (**R1**, two-point at separation): for `1 ≤ m ≤ n` and a coordinate with
  `m ≤ |z_i|`, `m³ G(z) ≤ 27 χ_n` in `d = 3`, where `G = critG 3` and `χ_n = boxSum G n`.
  Messager–Miracle-Solé: `G(z) ≤ G(m e_i) = G(m e₀)` (coordinatewise monotonicity) and
  `G(m e₀) ≤ G(y)` for `y` in the orthant with `|y|₁ ≤ m` (`freePhysTwoPoint_axis_le_orthant`);
  averaging over the `(⌊m/3⌋ + 1)³` such `y` in `Q_m ⊆ Q_n`. No infrared bound is used, only
  that `χ` grows with the box.
* `normCorr_two_le_of_sep`: hence `normCorr 3 n 2 (⌊n x⌋) ≤ 216 / min(δ,1)³` for every `x` with
  `δ ≤ dist (x a) (x b)` and `2 ≤ n δ`. This is the normalisation check: `normCorr 3 n 2 =
  n³ G / χ_n` is exactly the field's scaling at `β_c`, so the constant is uniform in `n`.
* `GaussianMomentBound d` (**R2**, a named input, proved elsewhere): odd correlations vanish and
  `|⟨σ_X⟩| ≤ (k-1)!! M^{k/2}` when every pair correlation is `≤ M` (Gaussian upper bound).
* `abs_normCorr_le_of_sep` (**R3**): under `GaussianMomentBound 3`,
  `|normCorr 3 n k (⌊n x⌋)| ≤ (k-1)!! (216 / min(δ,1)³)^{k/2}` for such `x, n`, every `k`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open MeasureTheory Finset
open StatMech.Lattice StatMech.Ising StatMech.Ising.Triviality StatMech.Ising.Scaling
open StatMech.Ising.Scaling.LatticeReflection

/-! ## R1: the two-point function at separation -/

section TwoPoint

lemma betaC_three_nonneg : 0 ≤ Ising.betaC 3 := (ising_betaC_pos (by norm_num : 2 ≤ 3)).le

lemma single_zero_eq_vec (a : ℤ) : (Pi.single (0 : Fin 3) a : Site 3) = ![a, 0, 0] := by
  funext k; fin_cases k <;> simp

/-- `G(z) ≤ G(m e₀)` once some coordinate of `z` has `m ≤ |z_i|`. -/
lemma critG_le_axis {z : Site 3} {m : ℕ} {i : Fin 3} (hi : (m : ℤ) ≤ |z i|) :
    critG 3 z ≤ critG 3 ![(m : ℤ), 0, 0] := by
  have hβ := betaC_three_nonneg
  have h1 : critG 3 z ≤ critG 3 (Pi.single i (m : ℤ)) := by
    refine freePhysTwoPoint_le_of_abs_le hβ fun k => ?_
    by_cases hk : k = i
    · subst hk; simpa using hi
    · simp [hk]
  have h2 : critG 3 (Pi.single i (m : ℤ)) = critG 3 (Pi.single (0 : Fin 3) (m : ℤ)) :=
    freePhysTwoPoint_single_eq hβ i 0 _
  rw [h2, single_zero_eq_vec] at h1
  exact h1

/-- The orthant points `(p₁, p₂, p₃)`, `p_i ≤ K`, used in the average. -/
def orthPoint (p : ℕ × ℕ × ℕ) : Site 3 := ![(p.1 : ℤ), (p.2.1 : ℤ), (p.2.2 : ℤ)]

lemma orthPoint_injective : Function.Injective orthPoint := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [orthPoint] at h0 h1 h2
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  simp only at h0 h1 h2
  ext <;> simp <;> omega

/-- **R1.** For `1 ≤ m ≤ n` and `m ≤ |z_i|` for some `i`: `m³ G(z) ≤ 27 χ_n`. -/
theorem critG_mul_cube_le {z : Site 3} {m n : ℕ} (hmn : m ≤ n) {i : Fin 3}
    (hi : (m : ℤ) ≤ |z i|) :
    (m : ℝ) ^ 3 * critG 3 z ≤ 27 * boxSum (critG 3) n := by
  have hβ := betaC_three_nonneg
  have hG : ∀ y, 0 ≤ critG 3 y := critG_nonneg (by norm_num)
  set g := critG 3 ![(m : ℤ), 0, 0]
  have hz : critG 3 z ≤ g := critG_le_axis hi
  set K := m / 3
  set T : Finset (ℕ × ℕ × ℕ) := range (K + 1) ×ˢ range (K + 1) ×ˢ range (K + 1)
  have hle : ∀ p ∈ T, g ≤ critG 3 (orthPoint p) := by
    intro p hp
    simp only [T, mem_product, mem_range] at hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    have hor := freePhysTwoPoint_axis_le_orthant hβ (p.1 : ℤ) (p.2.1 : ℤ) (p.2.2 : ℤ)
      (by positivity) (by positivity) (by positivity)
    have hax : g ≤ critG 3 ![(p.1 : ℤ) + p.2.1 + p.2.2, 0, 0] := by
      refine freePhysTwoPoint_le_of_abs_le hβ fun k => ?_
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have hK : K = m / 3 := rfl
        omega
      · simp
      · simp
    exact hax.trans hor
  have hsub : T.image orthPoint ⊆ symBox 3 n := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    simp only [T, mem_product, mem_range] at hp
    rw [mem_symBox]
    intro k
    have hK : K = m / 3 := rfl
    fin_cases k <;> simp [orthPoint] <;> omega
  have hsum : ((K + 1 : ℕ) : ℝ) ^ 3 * g ≤ boxSum (critG 3) n := by
    have hcard : T.card = (K + 1) ^ 3 := by
      simp only [T, card_product, card_range]; ring
    calc ((K + 1 : ℕ) : ℝ) ^ 3 * g = ∑ _p ∈ T, g := by
          rw [sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ p ∈ T, critG 3 (orthPoint p) := sum_le_sum hle
      _ = ∑ y ∈ T.image orthPoint, critG 3 y :=
          (sum_image fun p _ q _ h => orthPoint_injective h).symm
      _ ≤ ∑ y ∈ symBox 3 n, critG 3 y :=
          sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hG y
      _ = boxSum (critG 3) n := rfl
  have hm3 : (m : ℝ) ≤ 3 * ((K + 1 : ℕ) : ℝ) := by
    have : m ≤ 3 * (K + 1) := by have hK : K = m / 3 := rfl; omega
    exact_mod_cast this
  have hcube : (m : ℝ) ^ 3 ≤ 27 * ((K + 1 : ℕ) : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg m) hm3 3
    nlinarith [h]
  have hg0 : 0 ≤ g := hG _
  calc (m : ℝ) ^ 3 * critG 3 z ≤ (m : ℝ) ^ 3 * g :=
        mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ 27 * ((K + 1 : ℕ) : ℝ) ^ 3 * g := mul_le_mul_of_nonneg_right hcube hg0
    _ = 27 * (((K + 1 : ℕ) : ℝ) ^ 3 * g) := by ring
    _ ≤ 27 * boxSum (critG 3) n := by linarith

end TwoPoint

/-! ## The normalized two-point correlation -/

section NormTwo

lemma spinCorr_two (a b : Site 3) : spinCorr 3 2 ![a, b] = critG 3 (a - b) := by
  rw [criticalTwoPoint_eq_integral (by norm_num) a b, spinCorr]
  congr 1
  funext ω
  simp [Fin.prod_univ_two]

lemma fieldNorm_sq (n : ℕ) : fieldNorm 3 n ^ 2 = (n : ℝ) ^ 3 * boxSum (critG 3) n :=
  Real.sq_sqrt (mul_nonneg (by positivity) (critical_boxSum_pos (by norm_num) n).le)

lemma fieldNorm_pow_two_mul (n j : ℕ) :
    fieldNorm 3 n ^ (2 * j) = ((n : ℝ) ^ 3 * boxSum (critG 3) n) ^ j := by
  rw [pow_mul, fieldNorm_sq]

/-- `normCorr 3 n 2 (a, b) = n³ G(a - b) / χ_n`. -/
lemma normCorr_two_eq (n : ℕ) (a b : Site 3) :
    normCorr 3 n 2 ![a, b] = (n : ℝ) ^ 3 * critG 3 (a - b) / boxSum (critG 3) n := by
  have hχ := critical_boxSum_pos (d := 3) (by norm_num) n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normCorr]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [normCorr, spinCorr_two, fieldNorm_sq]
  field_simp

/-- `|u - v| ≤ |⌊u⌋ - ⌊v⌋| + 1`. -/
lemma abs_sub_le_abs_floor_sub (u v : ℝ) : |u - v| ≤ |((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ)| + 1 := by
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h3 := Int.floor_le v
  have h4 := Int.lt_floor_add_one v
  push_cast
  rw [abs_le]
  constructor <;>
  · cases abs_cases ((⌊u⌋ : ℝ) - ⌊v⌋) <;> linarith

/-- Rounding keeps a separated pair separated in some coordinate. -/
lemma exists_coord_round_sep {x y : Fin 3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hxy : δ ≤ dist x y)
    {n : ℕ} :
    ∃ j : Fin 3, (n : ℝ) * δ - 1 ≤ |((⌊(n : ℝ) * x j⌋ - ⌊(n : ℝ) * y j⌋ : ℤ) : ℝ)| := by
  have : ∃ j, δ ≤ dist (x j) (y j) := by
    by_contra h
    push Not at h
    exact absurd hxy (not_le.mpr ((dist_pi_lt_iff hδ).mpr h))
  obtain ⟨j, hj⟩ := this
  refine ⟨j, ?_⟩
  have h := abs_sub_le_abs_floor_sub ((n : ℝ) * x j) ((n : ℝ) * y j)
  rw [← mul_sub, abs_mul, Nat.abs_cast] at h
  rw [Real.dist_eq] at hj
  have : (n : ℝ) * δ ≤ (n : ℝ) * |x j - y j| :=
    mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg n)
  linarith

/-- **Normalised two-point bound at separation.** For `δ ≤ dist x y` and `2 ≤ n δ`,
`normCorr 3 n 2 (⌊n x⌋, ⌊n y⌋) ≤ 216 / min(δ,1)³`, uniformly in `n`. -/
theorem normCorr_two_le_of_sep {x y : Fin 3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hxy : δ ≤ dist x y)
    {n : ℕ} (hn : 2 ≤ (n : ℝ) * δ) :
    normCorr 3 n 2 ![fun j => ⌊(n : ℝ) * x j⌋, fun j => ⌊(n : ℝ) * y j⌋] ≤
      216 / min δ 1 ^ 3 := by
  obtain ⟨j, hj⟩ := exists_coord_round_sep hδ hxy (n := n)
  set z : Site 3 := (fun j => ⌊(n : ℝ) * x j⌋) - fun j => ⌊(n : ℝ) * y j⌋ with hz
  set N : ℕ := (z j).natAbs
  set m : ℕ := min N n
  have hzj : ((z j : ℤ) : ℝ) = ((⌊(n : ℝ) * x j⌋ - ⌊(n : ℝ) * y j⌋ : ℤ) : ℝ) := by simp [hz]
  have hNabs : (N : ℝ) = |((z j : ℤ) : ℝ)| := by
    simp only [N]; rw [Nat.cast_natAbs, Int.cast_abs]
  have hnpos : (0 : ℝ) < n := by
    by_contra h; push Not at h
    have : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg n)
    rw [this, zero_mul] at hn; linarith
  set η := min δ 1 with hη
  have hη0 : 0 < η := lt_min hδ one_pos
  have hηδ : η ≤ δ := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  -- `m ≥ n η / 2`
  have hNge : (n : ℝ) * η / 2 ≤ N := by
    rw [hNabs, hzj]
    have : (n : ℝ) * η ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_left hηδ hnpos.le
    linarith
  have hmge : (n : ℝ) * η / 2 ≤ m := by
    simp only [m]
    rcases le_total N n with h | h
    · rw [min_eq_left h]; exact hNge
    · rw [min_eq_right h]
      have : (n : ℝ) * η ≤ n := by nlinarith
      linarith
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmge
  have hmi : (m : ℤ) ≤ |z j| := by
    have : m ≤ N := min_le_left _ _
    have h2 : ((N : ℕ) : ℤ) = |z j| := Int.natCast_natAbs (z j)
    omega
  have hR1 := critG_mul_cube_le (min_le_right N n) hmi
  have hχ := critical_boxSum_pos (d := 3) (by norm_num) n
  rw [normCorr_two_eq]
  rw [div_le_div_iff₀ hχ (by positivity)]
  -- `n³ G ≤ 27 χ (n/m)³ ≤ 216 χ / η³`
  have hG0 : 0 ≤ critG 3 z := critG_nonneg (by norm_num) z
  have hratio : (n : ℝ) ^ 3 * η ^ 3 ≤ 8 * (m : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity) hmge 3
    have : ((n : ℝ) * η / 2) ^ 3 = (n : ℝ) ^ 3 * η ^ 3 / 8 := by ring
    rw [this] at h; linarith
  calc (n : ℝ) ^ 3 * critG 3 z * η ^ 3 = ((n : ℝ) ^ 3 * η ^ 3) * critG 3 z := by ring
    _ ≤ (8 * (m : ℝ) ^ 3) * critG 3 z := mul_le_mul_of_nonneg_right hratio hG0
    _ = 8 * ((m : ℝ) ^ 3 * critG 3 z) := by ring
    _ ≤ 8 * (27 * boxSum (critG 3) n) := by linarith
    _ = 216 * boxSum (critG 3) n := by ring

end NormTwo

/-! ## R2 (named input) and R3: every order -/

/-- **The Gaussian upper bound at every order** (Newman 1975; switching lemma), as a named input:
odd correlations vanish (spin flip), and `|⟨∏ σ_{X_i}⟩| ≤ (k-1)!! M^{k/2}` whenever every pair
correlation is at most `M`. Proved in a separate thread; carried as a hypothesis here. -/
def GaussianMomentBound (d : ℕ) : Prop :=
  (∀ (k : ℕ) (X : Fin k → Site d), Odd k → spinCorr d k X = 0) ∧
  ∀ (k : ℕ) (X : Fin k → Site d) (M : ℝ),
    (∀ a b, a ≠ b → spinCorr d 2 ![X a, X b] ≤ M) →
    |spinCorr d k X| ≤ ((k - 1).doubleFactorial : ℝ) * M ^ (k / 2)

lemma normalize_aux {a χ : ℝ} (ha : a ≠ 0) (hχ : χ ≠ 0) (c B : ℝ) (j : ℕ) :
    a ^ (3 * (2 * j)) / (a ^ 3 * χ) ^ j * (c * (B * χ / a ^ 3) ^ j) = c * B ^ j := by
  have h : a ^ (3 * (2 * j)) = (a ^ 3) ^ j * (a ^ 3) ^ j := by
    rw [← pow_add, ← pow_mul]; ring_nf
  rw [h, mul_pow, div_pow, mul_pow]
  have h3 : (a ^ 3) ^ j ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ha)
  have hc : χ ^ j ≠ 0 := pow_ne_zero _ hχ
  field_simp

/-- The constant of R3. -/
noncomputable def sepConst (k : ℕ) (δ : ℝ) : ℝ :=
  ((k - 1).doubleFactorial : ℝ) * (216 / min δ 1 ^ 3) ^ (k / 2)

/-- **R3.** Under the Gaussian upper bound, for `x` with every pair at sup distance `≥ δ` and
`2 ≤ n δ`: `|normCorr 3 n k (⌊n x⌋)| ≤ (k-1)!! (216 / min(δ,1)³)^{k/2}`. -/
theorem abs_normCorr_le_of_sep (hG : GaussianMomentBound 3) {k : ℕ}
    {x : Fin k → Fin 3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ a b, a ≠ b → δ ≤ dist (x a) (x b)) {n : ℕ} (hn : 2 ≤ (n : ℝ) * δ) :
    |normCorr 3 n k (roundSite n x)| ≤ sepConst k δ := by
  have hη0 : 0 < min δ 1 := lt_min hδ one_pos
  have hB0 : 0 ≤ 216 / min δ 1 ^ 3 := by positivity
  have hc0 : 0 ≤ sepConst k δ := by unfold sepConst; positivity
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | hodd
  · -- even order `k = 2 j`
    have hnpos : (0 : ℝ) < n := by
      by_contra h; push Not at h
      have : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg n)
      rw [this, zero_mul] at hn; linarith
    have hχ := critical_boxSum_pos (d := 3) (by norm_num) n
    set χ := boxSum (critG 3) n
    set B := 216 / min δ 1 ^ 3
    set M := B * χ / (n : ℝ) ^ 3
    have hpair : ∀ a b, a ≠ b → spinCorr 3 2 ![roundSite n x a, roundSite n x b] ≤ M := by
      intro a b hab
      have h := normCorr_two_le_of_sep hδ (hx a b hab) hn
      have hr : ∀ c, roundSite n x c = fun j => ⌊(n : ℝ) * x c j⌋ := fun _ => rfl
      rw [← hr a, ← hr b, normCorr_two_eq, div_le_iff₀ hχ] at h
      rw [spinCorr_two]
      simp only [M]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hbd := hG.2 k (roundSite n x) M hpair
    have hk2 : k / 2 = j := by omega
    rw [hk2] at hbd
    have hk : k = 2 * j := by omega
    have hF : 0 < fieldNorm 3 n := fieldNorm_pos (by norm_num) (by exact_mod_cast
      (Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hnpos)))
    unfold normCorr
    rw [abs_mul, abs_of_nonneg (div_nonneg (by positivity) (pow_nonneg hF.le k))]
    calc (n : ℝ) ^ (3 * k) / fieldNorm 3 n ^ k * |spinCorr 3 k (roundSite n x)|
        ≤ (n : ℝ) ^ (3 * k) / fieldNorm 3 n ^ k *
            (((k - 1).doubleFactorial : ℝ) * M ^ j) :=
          mul_le_mul_of_nonneg_left hbd (div_nonneg (by positivity) (pow_nonneg hF.le k))
      _ = sepConst k δ := by
          unfold sepConst
          rw [hk2, hk, fieldNorm_pow_two_mul]
          exact normalize_aux hnpos.ne' hχ.ne' _ _ j

  · unfold normCorr
    rw [hG.1 k _ hodd, mul_zero, abs_zero]
    exact hc0

end StatMech.Ising.Scaling.Transfer
