/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusScaleAmplification

/-!
# The 4D infinite-volume block Wick headline without a quadratic susceptibility input (P34-C)

`ADCInfiniteVolumeBoxCLT` proves that the normalised Wick deviation of the block spin
`T_R = Σ_{x ∈ B_{2R}} σ_x` in the critical infinite-volume free state tends to `0` under two
named Props: `InfVol4ImprovedTreeDiagram L M` and `InfVol4BallSusceptibilityLowerBound`
(`χ_R ≥ c R²`). This file removes the second one. The proof bounds the row power sums
`Σ_u row(u)^p` (`p = 3, 4`) by `r⁸ χ_R^{p-2}` instead of `r^{4+2p}`, where `r = 2R+1` and
`χ_R = Σ_{z ∈ B_R} G(z)`, so the denominator `m₂² ≥ r⁸ χ_R²` cancels them exactly.

## Proved without hypotheses

* **Uniform rows (A).** `row(u) = Σ_{x ∈ B_{2R}} G(u - x) ≤ 16 χ(4(R+1))` for every `u`
  (`ivRow_le_ivChi_shift`). Coordinatewise, `n ↦ |n| - s` with an even shift `s` depending on
  `u` maps the window `u_i - [-2R, 2R]` into `[0, 4R+1]`, does not increase `|n|`, keeps the
  parity, and is injective together with the sign of `n`; parity monotonicity of `G`
  (`freePhysTwoPoint4_le_of_parity_le`, from MMS reflection positivity) does the rest. With the
  infinite-volume doubling `ising4d_critical_ball_doubling`, `row(u) ≤ 16 · 32⁸ χ_R` for
  `R ≥ 2` (`ivRow_le_ivChi`).
* **Linear lower bound (B).** `χ_R ≥ (R+1) / (8 tanh β_c(4))` (`ivChi_ge_linear`), from the
  proved Simon–Lieb bound `critical_ising_ball_susceptibility_ge`.
* **Split power sums (C).** Splitting at the sup-norm `T = 4Rk` (`k ≥ 1`), with the uniform row
  bound inside and the far bound `row(u) ≤ A / |u|²` outside, and choosing `k ≈ √(K r² / χ_R)`
  (`K` the infrared constant of `ivChi_le`), gives `Σ_u row(u)⁴ ≤ K₄ r⁸ χ_R²` and
  `Σ_u row(u)³ ≤ K₃ r⁸ χ_R` (`ivRow_power_sums_le_chi`).

## Headlines

* `adc_4d_infinite_volume_block_wick_tendsto_zero_noChi`: under
  `InfVol4ImprovedTreeDiagram L M` with `(2L_R+1)² / (R+1) → 0` and `M_R → ∞`, the normalised
  Wick deviation tends to `0` and `m₂ → ∞`. `InfVol4BallSusceptibilityLowerBound` is not used.
* `adc_4d_infinite_volume_block_wick_tendsto_zero_of_singleAnnulus_noChi`: for `c > 0`, the same
  from `InfVol4SingleAnnulusIntersection c` alone, at `L_R = ⌊√⌊√R⌋⌋`.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235.
- A. Messager and S. Miracle-Solé, *Correlation functions and boundary conditions in the Ising
  ferromagnet*, J. Stat. Phys. 17 (1977), 245–262.
- B. Simon, *Correlation inequalities and the decay of correlations in ferromagnets*,
  Comm. Math. Phys. 77 (1980), 111–126.
-/

@[expose] public section

open Filter Finset

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-! ## A. Uniform row bound -/

section Rows

/-- One-coordinate fold `n ↦ |n| - s`. -/
def ncFold (s : ℕ) (n : ℤ) : ℤ := (n.natAbs : ℤ) - s

/-- The even shift used in coordinate `i` for the row centred at `u`:
`2 ⌊(|u_i| - 2R)₊ / 2⌋`. -/
def ncShift (R : ℕ) (u : Site 4) (i : Fin 4) : ℕ := 2 * (((u i).natAbs - 2 * R) / 2)

/-- The coordinatewise fold for the row centred at `u`. -/
def ncMap (R : ℕ) (u z : Site 4) : Site 4 := fun i => ncFold (ncShift R u i) (z i)

lemma ncFold_sign_injective {s : ℕ} {x y : ℤ} (h : ncFold s x = ncFold s y)
    (hs : decide (x < 0) = decide (y < 0)) : x = y := by
  unfold ncFold at h
  simp only [decide_eq_decide] at hs
  have hab : x.natAbs = y.natAbs := by omega
  rcases Int.natAbs_eq x with hx | hx <;> rcases Int.natAbs_eq y with hy | hy <;> omega

/-- The fold together with the signs is injective. -/
lemma ncEnc_injective (R : ℕ) (u : Site 4) :
    Function.Injective (fun z : Site 4 => (ncMap R u z, fun i => decide (z i < 0))) := by
  intro z w h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  funext i
  exact ncFold_sign_injective (congrFun h1 i) (congrFun h2 i)

lemma natAbs_le_add_of_sub (u x : Site 4) (i : Fin 4) :
    (u i).natAbs ≤ ((u - x) i).natAbs + (x i).natAbs := by
  have : u i = (u - x) i + x i := by simp
  rw [this]
  exact Int.natAbs_add_le _ _

lemma natAbs_sub_le_add (u x : Site 4) (i : Fin 4) :
    ((u - x) i).natAbs ≤ (u i).natAbs + (x i).natAbs := by
  simp only [Pi.sub_apply]
  exact Int.natAbs_sub_le _ _

lemma ncShift_le {R : ℕ} {u x : Site 4} (hx : x ∈ boxFinset 4 (2 * R)) (i : Fin 4) :
    ncShift R u i ≤ ((u - x) i).natAbs := by
  rw [mem_boxFinset] at hx
  have h1 := natAbs_le_add_of_sub u x i
  have h2 := hx i
  unfold ncShift
  omega

lemma ncMap_mem {R : ℕ} {u x : Site 4} (hx : x ∈ boxFinset 4 (2 * R)) :
    ncMap R u (u - x) ∈ boxFinset 4 (4 * (R + 1)) := by
  have hsh := ncShift_le (u := u) hx
  rw [mem_boxFinset] at hx ⊢
  intro i
  have h1 := natAbs_sub_le_add u x i
  have h2 := hx i
  have h3 := hsh i
  have h4 := natAbs_le_add_of_sub u x i
  unfold ncMap ncFold
  unfold ncShift at h3 ⊢
  omega

/-- `G(u - x) ≤ G(ψ_u(u - x))` for `x ∈ B_{2R}`, by parity monotonicity. -/
lemma Gc_le_ncMap {R : ℕ} {u x : Site 4} (hx : x ∈ boxFinset 4 (2 * R)) :
    Gc (u - x) ≤ Gc (ncMap R u (u - x)) := by
  have hβ := betaC_four_pos.le
  have hsh := ncShift_le (u := u) hx
  set z := u - x with hzdef
  have hz := site4_eq_vec z
  have hm : ncMap R u z = ![ncFold (ncShift R u 0) (z 0), ncFold (ncShift R u 1) (z 1),
      ncFold (ncShift R u 2) (z 2), ncFold (ncShift R u 3) (z 3)] := by
    funext i; fin_cases i <;> rfl
  rw [hm, show Gc z = Gc ![z 0, z 1, z 2, z 3] by rw [← hz], freePhysTwoPoint4_abs hβ]
  simp only [Int.abs_eq_natAbs]
  unfold ncFold
  have h0 := hsh 0; have h1 := hsh 1; have h2 := hsh 2; have h3 := hsh 3
  refine freePhysTwoPoint4_le_of_parity_le hβ (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ <;>
  · unfold ncShift; omega

/-- **Uniform row bound (unconditional):** `row(u) ≤ 16 χ(4(R+1))` for every vertex `u`. -/
theorem ivRow_le_ivChi_shift (R : ℕ) (u : Site 4) : ivRow R u ≤ 16 * ivChi (4 * (R + 1)) := by
  classical
  let enc : Site 4 → Site 4 × (Fin 4 → Bool) := fun z => (ncMap R u z, fun i => decide (z i < 0))
  have hinj : Set.InjOn enc ↑((boxFinset 4 (2 * R)).image (fun x => u - x)) :=
    fun z _ w _ h => ncEnc_injective R u h
  unfold ivRow ivChi
  calc ∑ x ∈ boxFinset 4 (2 * R), Gc (u - x)
      ≤ ∑ x ∈ boxFinset 4 (2 * R), Gc (enc (u - x)).1 :=
        Finset.sum_le_sum fun x hx => Gc_le_ncMap hx
    _ = ∑ z ∈ (boxFinset 4 (2 * R)).image (fun x => u - x), Gc (enc z).1 := by
        rw [Finset.sum_image]
        intro x₁ _ x₂ _ h
        exact sub_right_inj.mp h
    _ = ∑ p ∈ ((boxFinset 4 (2 * R)).image (fun x => u - x)).image enc, Gc p.1 :=
        (Finset.sum_image (f := fun p => Gc p.1) hinj).symm
    _ ≤ ∑ p ∈ boxFinset 4 (4 * (R + 1)) ×ˢ (Finset.univ : Finset (Fin 4 → Bool)), Gc p.1 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Gc_nonneg _
        intro p hp
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_product.mpr ⟨ncMap_mem hx, Finset.mem_univ _⟩
    _ = 16 * ∑ z ∈ boxFinset 4 (4 * (R + 1)), Gc z := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum]
        norm_num

/-- **Uniform row bound at scale `R` (unconditional):** `row(u) ≤ 16 · 32⁸ χ_R` for `R ≥ 2`. -/
theorem ivRow_le_ivChi {R : ℕ} (hR : 2 ≤ R) (u : Site 4) :
    ivRow R u ≤ 16 * 32 ^ 8 * ivChi R := by
  have h1 := ivRow_le_ivChi_shift R u
  have h2 : ivChi (4 * (R + 1)) ≤ 32 ^ 4 * ivChi (R + 1) :=
    ising4d_critical_ball_doubling (R := R + 1) (by omega)
  have h3 : ivChi (R + 1) ≤ ivChi (4 * R) := ivChi_mono (by omega)
  have h4 : ivChi (4 * R) ≤ 32 ^ 4 * ivChi R := ising4d_critical_ball_doubling hR
  calc ivRow R u ≤ 16 * ivChi (4 * (R + 1)) := h1
    _ ≤ 16 * (32 ^ 4 * (32 ^ 4 * ivChi R)) := by gcongr; exact h2.trans (by gcongr; linarith)
    _ = 16 * 32 ^ 8 * ivChi R := by ring

end Rows

/-! ## B. Linear lower bound for the ball susceptibility -/

section Linear

/-- **Simon–Lieb lower bound (unconditional):** `χ_R ≥ c (R+1)` with `c = 1/(8 tanh β_c(4))`. -/
theorem ivChi_ge_linear : ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, c * ((R : ℝ) + 1) ≤ ivChi R := by
  have hβ := betaC_four_pos
  have ht : 0 < Real.tanh (Ising.betaC 4) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos _)
  refine ⟨1 / ((2 * ((4 : ℕ) : ℝ)) * Real.tanh (Ising.betaC 4)), by positivity, fun R => ?_⟩
  obtain ⟨h1, h2⟩ := critical_ising_ball_susceptibility_ge (d := 4) (by norm_num) R
  calc 1 / ((2 * ((4 : ℕ) : ℝ)) * Real.tanh (Ising.betaC 4)) * ((R : ℝ) + 1)
      = ((R : ℝ) + 1) / ((2 * ((4 : ℕ) : ℝ)) * Real.tanh (Ising.betaC 4)) := by ring
    _ ≤ ivChi R := h1.trans h2

end Linear

/-! ## C. Split power sums -/

section PowerSums

/-- **Split power sums:** for `R ≥ 2`, `k ≥ 1`, `p ≥ 3` and `T = 4Rk`,
`Σ_S row^p ≤ (2T+1)⁴ (16 · 32⁸ χ_R)^p + (4/3) · 625 T⁴ (A_R / T²)^p` with
`A_R = (4R+1)⁴ · 4C`. -/
theorem ivRow_power_sum_split :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 2 ≤ R → ∀ k : ℕ, 1 ≤ k → ∀ (S : Finset (Site 4)) (p : ℕ),
      3 ≤ p →
      ∑ u ∈ S, ivRow R u ^ p ≤
        (2 * ((4 * R * k : ℕ) : ℝ) + 1) ^ 4 * (16 * 32 ^ 8 * ivChi R) ^ p +
          4 / 3 * (625 * ((4 * R * k : ℕ) : ℝ) ^ 4 *
            ((4 * R + 1 : ℝ) ^ 4 * (4 * C) / ((4 * R * k : ℕ) : ℝ) ^ 2) ^ p) := by
  classical
  obtain ⟨C, hC, hpt⟩ := ising4d_critical_pointwise_le
  refine ⟨C, hC.le, fun R hR k hk S p hp => ?_⟩
  have hT1 : 1 ≤ 4 * R * k := by
    have := Nat.mul_le_mul (by omega : 1 ≤ 4 * R) hk
    simpa using this
  have hT4 : 4 * R ≤ 4 * R * k := Nat.le_mul_of_pos_right _ hk
  rw [← Finset.sum_filter_add_sum_filter_not S (fun u => supNorm4 u < 4 * R * k)]
  have hfilt : S.filter (fun u => ¬ supNorm4 u < 4 * R * k) =
      S.filter (fun u => 4 * R * k ≤ supNorm4 u) :=
    Finset.filter_congr fun u _ => not_lt
  rw [hfilt]
  have hχ0 : 0 ≤ ivChi R := (zero_le_one).trans (one_le_ivChi R)
  refine add_le_add (near_power_sum_le S (4 * R * k) (by positivity) (ivRow_nonneg R)
    (fun u _ _ => ivRow_le_ivChi hR u) p) ?_
  exact far_power_sum_le S hT1 (by positivity) (ivRow_nonneg R)
    (fun u _ hu => ivRow_far hC.le hpt (by omega) u (hT4.trans hu)) hp

/-- A natural `k ≥ 1` with `X ≤ k² ≤ 4X`, for `X ≥ 1`. -/
lemma exists_nat_sq_between {X : ℝ} (hX : 1 ≤ X) :
    ∃ k : ℕ, 1 ≤ k ∧ X ≤ (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ 4 * X := by
  have hs1 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
  have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt (by linarith)
  refine ⟨⌈Real.sqrt X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ (⌈Real.sqrt X⌉₊ : ℝ) := hs1.trans (Nat.le_ceil _)
    exact_mod_cast this
  · calc X = Real.sqrt X ^ 2 := hsq.symm
      _ ≤ (⌈Real.sqrt X⌉₊ : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) 2
  · have hlt : (⌈Real.sqrt X⌉₊ : ℝ) < Real.sqrt X + 1 := Nat.ceil_lt_add_one (by linarith)
    have hle : (⌈Real.sqrt X⌉₊ : ℝ) ≤ 2 * Real.sqrt X := by linarith
    calc (⌈Real.sqrt X⌉₊ : ℝ) ^ 2 ≤ (2 * Real.sqrt X) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
      _ = 4 * X := by rw [mul_pow, hsq]; ring

/-- **Row power sums in terms of `χ_R` (unconditional):** for `R ≥ 2` and every finite set of
tree vertices, `Σ_u row(u)⁴ ≤ K₄ r⁸ χ_R²` and `Σ_u row(u)³ ≤ K₃ r⁸ χ_R`, `r = 2R+1`. -/
theorem ivRow_power_sums_le_chi :
    ∃ K4 K3 : ℝ, 0 ≤ K4 ∧ 0 ≤ K3 ∧ ∀ R : ℕ, 2 ≤ R → ∀ S : Finset (Site 4),
      ∑ u ∈ S, ivRow R u ^ 4 ≤ K4 * ((2 * R + 1 : ℝ) ^ 8 * ivChi R ^ 2) ∧
        ∑ u ∈ S, ivRow R u ^ 3 ≤ K3 * ((2 * R + 1 : ℝ) ^ 8 * ivChi R) := by
  obtain ⟨C, hC, hsplit⟩ := ivRow_power_sum_split
  obtain ⟨K, hK, hχle⟩ := ivChi_le
  set C1 : ℝ := 16 * 32 ^ 8 with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨20736 * C1 ^ 4 * K ^ 2 + 2500 / 3 * (64 * C) ^ 4 / K ^ 2,
    20736 * C1 ^ 3 * K ^ 2 + 2500 / 3 * (64 * C) ^ 3 / K, by positivity, by positivity,
    fun R hR S => ?_⟩
  set χ := ivChi R with hχdef
  set r : ℝ := 2 * R + 1 with hr
  have hR1 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : 0 < r := by positivity
  have hχ1 : 1 ≤ χ := one_le_ivChi R
  have hχ0 : 0 < χ := by linarith
  have hχK : χ ≤ K * r ^ 2 := hχle R
  have hX : 1 ≤ K * r ^ 2 / χ := by rw [le_div_iff₀ hχ0]; linarith
  obtain ⟨k, hk1, hkX, hk4X⟩ := exists_nat_sq_between hX
  -- `q = k²` with `K r² ≤ q χ ≤ 4 K r²`
  set q : ℝ := (k : ℝ) ^ 2 with hq
  have hq_lo : K * r ^ 2 ≤ q * χ := by rwa [div_le_iff₀ hχ0] at hkX
  have hq_hi : q * χ ≤ 4 * (K * r ^ 2) := by
    have := hk4X
    rw [mul_div_assoc', le_div_iff₀ hχ0] at this
    linarith
  set t : ℝ := ((4 * R * k : ℕ) : ℝ) with ht
  have htk : t = 4 * R * k := by rw [ht]; push_cast; ring
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have ht_hi : t ≤ 2 * r * k := by rw [htk, hr]; nlinarith
  have ht_lo : r * k ≤ t := by rw [htk, hr]; nlinarith
  have ht1 : 1 ≤ t := by nlinarith
  have ht0 : 0 < t := by linarith
  have hrk0 : 0 < r * k := by positivity
  set A : ℝ := (4 * R + 1 : ℝ) ^ 4 * (4 * C) with hA
  have hA0 : 0 ≤ A := by positivity
  have hA_le : A ≤ 64 * C * r ^ 4 := by
    have h : (4 * (R : ℝ) + 1) ≤ 2 * r := by rw [hr]; linarith
    calc A = (4 * (R : ℝ) + 1) ^ 4 * (4 * C) := rfl
      _ ≤ (2 * r) ^ 4 * (4 * C) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 4) (by positivity)
      _ = 64 * C * r ^ 4 := by ring
  -- inner term: `(2t+1)⁴ ≤ 81 t⁴ ≤ 1296 r⁴ q²`
  have hin : (2 * t + 1) ^ 4 ≤ 1296 * r ^ 4 * q ^ 2 := by
    have h1 : 2 * t + 1 ≤ 3 * t := by linarith
    have h2 : 3 * t ≤ 6 * (r * k) := by linarith
    calc (2 * t + 1) ^ 4 ≤ (6 * (r * k)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (h1.trans h2) 4
      _ = 1296 * r ^ 4 * q ^ 2 := by rw [hq]; ring
  have hqχ2 : q ^ 2 * χ ^ 2 ≤ 16 * K ^ 2 * r ^ 4 := by
    have h0 : 0 ≤ q * χ := by positivity
    calc q ^ 2 * χ ^ 2 = (q * χ) ^ 2 := by ring
      _ ≤ (4 * (K * r ^ 2)) ^ 2 := pow_le_pow_left₀ h0 hq_hi 2
      _ = 16 * K ^ 2 * r ^ 4 := by ring
  -- outer powers of `t`
  have ht2 : r ^ 2 * q ≤ t ^ 2 := by
    calc r ^ 2 * q = (r * k) ^ 2 := by rw [hq]; ring
      _ ≤ t ^ 2 := pow_le_pow_left₀ hrk0.le ht_lo 2
  have ht4 : r ^ 4 * q ^ 2 ≤ t ^ 4 := by
    calc r ^ 4 * q ^ 2 = (r ^ 2 * q) ^ 2 := by ring
      _ ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) ht2 2
      _ = t ^ 4 := by ring
  have hsp4 := hsplit R hR k hk1 S 4 (by norm_num)
  have hsp3 := hsplit R hR k hk1 S 3 (by norm_num)
  rw [← ht, ← hχdef, ← hA] at hsp4 hsp3
  constructor
  · refine hsp4.trans ?_
    have e1 : (2 * t + 1) ^ 4 * (C1 * χ) ^ 4 ≤ 20736 * C1 ^ 4 * K ^ 2 * (r ^ 8 * χ ^ 2) := by
      calc (2 * t + 1) ^ 4 * (C1 * χ) ^ 4 ≤ (1296 * r ^ 4 * q ^ 2) * (C1 * χ) ^ 4 :=
            mul_le_mul_of_nonneg_right hin (by positivity)
        _ = 1296 * r ^ 4 * C1 ^ 4 * χ ^ 2 * (q ^ 2 * χ ^ 2) := by ring
        _ ≤ 1296 * r ^ 4 * C1 ^ 4 * χ ^ 2 * (16 * K ^ 2 * r ^ 4) :=
            mul_le_mul_of_nonneg_left hqχ2 (by positivity)
        _ = _ := by ring
    have e2 : 4 / 3 * (625 * t ^ 4 * (A / t ^ 2) ^ 4) ≤
        2500 / 3 * (64 * C) ^ 4 / K ^ 2 * (r ^ 8 * χ ^ 2) := by
      have hpos : 0 < t ^ 4 := by positivity
      have hlhs : 4 / 3 * (625 * t ^ 4 * (A / t ^ 2) ^ 4) = 2500 / 3 * A ^ 4 / t ^ 4 := by
        field_simp; ring
      rw [hlhs, div_le_iff₀ hpos]
      have hA4 : A ^ 4 ≤ (64 * C * r ^ 4) ^ 4 := pow_le_pow_left₀ hA0 hA_le 4
      have hKq : K ^ 2 * r ^ 4 ≤ q ^ 2 * χ ^ 2 := by
        have h0 : 0 ≤ K * r ^ 2 := by positivity
        calc K ^ 2 * r ^ 4 = (K * r ^ 2) ^ 2 := by ring
          _ ≤ (q * χ) ^ 2 := pow_le_pow_left₀ h0 hq_lo 2
          _ = q ^ 2 * χ ^ 2 := by ring
      have hK2 : 0 < K ^ 2 := by positivity
      calc 2500 / 3 * A ^ 4 ≤ 2500 / 3 * (64 * C * r ^ 4) ^ 4 :=
            mul_le_mul_of_nonneg_left hA4 (by norm_num)
        _ = 2500 / 3 * (64 * C) ^ 4 / K ^ 2 * (r ^ 8 * (K ^ 2 * r ^ 4) * r ^ 4) := by
            field_simp
        _ ≤ 2500 / 3 * (64 * C) ^ 4 / K ^ 2 * (r ^ 8 * (q ^ 2 * χ ^ 2) * r ^ 4) := by
            gcongr
        _ = 2500 / 3 * (64 * C) ^ 4 / K ^ 2 * (r ^ 8 * χ ^ 2) * (r ^ 4 * q ^ 2) := by ring
        _ ≤ 2500 / 3 * (64 * C) ^ 4 / K ^ 2 * (r ^ 8 * χ ^ 2) * t ^ 4 :=
            mul_le_mul_of_nonneg_left ht4 (by positivity)
    calc _ ≤ 20736 * C1 ^ 4 * K ^ 2 * (r ^ 8 * χ ^ 2) +
          2500 / 3 * (64 * C) ^ 4 / K ^ 2 * (r ^ 8 * χ ^ 2) := add_le_add e1 e2
      _ = _ := by ring
  · refine hsp3.trans ?_
    have e1 : (2 * t + 1) ^ 4 * (C1 * χ) ^ 3 ≤ 20736 * C1 ^ 3 * K ^ 2 * (r ^ 8 * χ) := by
      calc (2 * t + 1) ^ 4 * (C1 * χ) ^ 3 ≤ (1296 * r ^ 4 * q ^ 2) * (C1 * χ) ^ 3 :=
            mul_le_mul_of_nonneg_right hin (by positivity)
        _ = 1296 * r ^ 4 * C1 ^ 3 * χ * (q ^ 2 * χ ^ 2) := by ring
        _ ≤ 1296 * r ^ 4 * C1 ^ 3 * χ * (16 * K ^ 2 * r ^ 4) :=
            mul_le_mul_of_nonneg_left hqχ2 (by positivity)
        _ = _ := by ring
    have e2 : 4 / 3 * (625 * t ^ 4 * (A / t ^ 2) ^ 3) ≤
        2500 / 3 * (64 * C) ^ 3 / K * (r ^ 8 * χ) := by
      have hpos : 0 < t ^ 2 := by positivity
      have hlhs : 4 / 3 * (625 * t ^ 4 * (A / t ^ 2) ^ 3) = 2500 / 3 * A ^ 3 / t ^ 2 := by
        field_simp; ring
      rw [hlhs, div_le_iff₀ hpos]
      have hA3 : A ^ 3 ≤ (64 * C * r ^ 4) ^ 3 := pow_le_pow_left₀ hA0 hA_le 3
      calc 2500 / 3 * A ^ 3 ≤ 2500 / 3 * (64 * C * r ^ 4) ^ 3 :=
            mul_le_mul_of_nonneg_left hA3 (by norm_num)
        _ = 2500 / 3 * (64 * C) ^ 3 / K * (r ^ 8 * (K * r ^ 2) * r ^ 2) := by
            field_simp
        _ ≤ 2500 / 3 * (64 * C) ^ 3 / K * (r ^ 8 * (q * χ) * r ^ 2) := by
            gcongr
        _ = 2500 / 3 * (64 * C) ^ 3 / K * (r ^ 8 * χ) * (r ^ 2 * q) := by ring
        _ ≤ 2500 / 3 * (64 * C) ^ 3 / K * (r ^ 8 * χ) * t ^ 2 :=
            mul_le_mul_of_nonneg_left ht2 (by positivity)
    calc _ ≤ 20736 * C1 ^ 3 * K ^ 2 * (r ^ 8 * χ) +
          2500 / 3 * (64 * C) ^ 3 / K * (r ^ 8 * χ) := add_le_add e1 e2
      _ = _ := by ring

end PowerSums

/-! ## D. Headlines -/

section Headline

/-- **Headline (no quadratic susceptibility input):** under `InfVol4ImprovedTreeDiagram L M`
with `(2L_R+1)² / (R+1) → 0` and `M_R → ∞`, the normalised Wick deviation of the block spin
`T_R = Σ_{x ∈ B_{2R}} σ_x` in the critical infinite-volume free state tends to `0`, and
`m₂ → ∞`. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_noChi (L : ℕ → ℕ) (M : ℕ → ℝ)
    (hT : InfVol4ImprovedTreeDiagram L M)
    (hL : Tendsto (fun R : ℕ => (2 * (L R : ℝ) + 1) ^ 2 / ((R : ℝ) + 1)) atTop (nhds 0))
    (hM : Tendsto M atTop atTop) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨Kb, hKb, hballG⟩ := Gc_ball_le
  obtain ⟨K4, K3, hK4, hK3, hK⟩ := ivRow_power_sums_le_chi
  obtain ⟨c, hc, hχc⟩ := ivChi_ge_linear
  have hm2 : ∀ R : ℕ, (2 * R + 1 : ℝ) ^ 4 * ivChi R ≤ ivBlockM2 R := fun R => ivBlockM2_ge R
  have hD : ∀ᶠ R in atTop, 0 ≤ 3 * ivBlockM2 R ^ 2 - ivBlockM4 R ∧
      3 * ivBlockM2 R ^ 2 - ivBlockM4 R ≤
        (2 / M R) * (K4 * ((2 * R + 1 : ℝ) ^ 8 * ivChi R ^ 2)) +
          12 * (Kb * (2 * L R + 1 : ℝ) ^ 2) * (K3 * ((2 * R + 1 : ℝ) ^ 8 * ivChi R)) := by
    filter_upwards [hT, eventually_ge_atTop 2, hM.eventually_ge_atTop 1] with R hTR hR hMR
    rw [ivBlock_cumulant_eq R]
    refine ⟨Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ =>
        (neg_ivUrsell4_bounds a.1 b.1 c.1 d.1).1, ?_⟩
    have hnn : ∀ p : ℕ, 0 ≤ fun u => ivRow R u ^ p := fun p u => pow_nonneg (ivRow_nonneg R u) p
    have hs4 := summable_of_sum_le (hnn 4) (fun S => (hK R hR S).1)
    have hs3 := summable_of_sum_le (hnn 3) (fun S => (hK R hR S).2)
    have ht4 := Real.tsum_le_of_sum_le (hnn 4) (fun S => (hK R hR S).1)
    have ht3 := Real.tsum_le_of_sum_le (hnn 3) (fun S => (hK R hR S).2)
    have hMpos : 0 < M R := by linarith
    refine (iv_block_cumulant_le R (L R) hMpos hTR (ivRow_ball hballG R (L R)) hs4 hs3).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left ht4 (by positivity))
      (mul_le_mul_of_nonneg_left ht3 (by positivity))
  have hΦ : Tendsto (fun R : ℕ => (2 / M R) * K4 +
      12 * Kb * K3 * ((2 * (L R : ℝ) + 1) ^ 2 / ((R : ℝ) + 1) / c)) atTop (nhds 0) := by
    have h1 : Tendsto (fun R => 2 / M R) atTop (nhds 0) := tendsto_const_nhds.div_atTop hM
    have := (h1.mul_const K4).add ((hL.div_const c).const_mul (12 * Kb * K3))
    simpa using this
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΦ ?_ ?_, ?_⟩
  · filter_upwards [hD] with R hDR
    exact div_nonneg hDR.1 (sq_nonneg _)
  · filter_upwards [hD, hM.eventually_ge_atTop 1] with R hDR hMR
    set χ := ivChi R
    set r : ℝ := 2 * R + 1 with hr
    set l : ℝ := (2 * (L R : ℝ) + 1) ^ 2 with hl
    have hr0 : 0 < r := by positivity
    have hχ1 : 1 ≤ χ := one_le_ivChi R
    have hχ0 : 0 < χ := by linarith
    have hMpos : 0 < M R := by linarith
    have hden : 0 < r ^ 4 * χ := by positivity
    have hcR : c * ((R : ℝ) + 1) ≤ χ := hχc R
    have hcR0 : 0 < c * ((R : ℝ) + 1) := by positivity
    have hsq : (r ^ 4 * χ) ^ 2 ≤ ivBlockM2 R ^ 2 := pow_le_pow_left₀ hden.le (hm2 R) 2
    calc (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2
        ≤ (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / (r ^ 4 * χ) ^ 2 :=
          div_le_div_of_nonneg_left hDR.1 (by positivity) hsq
      _ ≤ ((2 / M R) * (K4 * (r ^ 8 * χ ^ 2)) + 12 * (Kb * l) * (K3 * (r ^ 8 * χ))) /
            (r ^ 4 * χ) ^ 2 := div_le_div_of_nonneg_right hDR.2 (by positivity)
      _ = (2 / M R) * K4 + 12 * Kb * K3 * (l / χ) := by
          field_simp
      _ ≤ (2 / M R) * K4 + 12 * Kb * K3 * (l / ((R : ℝ) + 1) / c) := by
          have hlc : l / χ ≤ l / ((R : ℝ) + 1) / c := by
            rw [div_div, mul_comm ((R : ℝ) + 1) c]
            exact div_le_div_of_nonneg_left (by positivity) hcR0 hcR
          have hk0 : 0 ≤ 12 * Kb * K3 := by positivity
          linarith [mul_le_mul_of_nonneg_left hlc hk0]
  · have hle4 : ∀ R : ℕ, (2 * R + 1 : ℝ) ^ 4 ≤ ivBlockM2 R := fun R => by
      have h2 : 1 ≤ ivChi R := one_le_ivChi R
      have h3 : (0 : ℝ) ≤ (2 * R + 1 : ℝ) ^ 4 := by positivity
      calc (2 * R + 1 : ℝ) ^ 4 = (2 * R + 1 : ℝ) ^ 4 * 1 := by ring
        _ ≤ (2 * R + 1 : ℝ) ^ 4 * ivChi R := mul_le_mul_of_nonneg_left h2 h3
        _ ≤ ivBlockM2 R := hm2 R
    have hlin : Tendsto (fun R : ℕ => (2 * R + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact tendsto_atTop_mono hle4 ((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp hlin)

/-- `L_R = ⌊√⌊√R⌋⌋` satisfies `(2L_R+1)² / (R+1) → 0`. -/
lemma quarter_scale_rate :
    Tendsto (fun R : ℕ => (2 * (Nat.sqrt (Nat.sqrt R) : ℝ) + 1) ^ 2 / ((R : ℝ) + 1)) atTop
      (nhds 0) := by
  have hlim : Tendsto (fun R : ℕ => 9 * ((Nat.sqrt R : ℝ) / R)) atTop (nhds 0) := by
    simpa using sqrt_scale_full_rate.const_mul 9
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun R => by positivity
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
    have hs1 : 1 ≤ Nat.sqrt R := Nat.sqrt_pos.mpr hR
    have hℓ1 : 1 ≤ Nat.sqrt (Nat.sqrt R) := Nat.sqrt_pos.mpr hs1
    have hℓ2 : Nat.sqrt (Nat.sqrt R) ^ 2 ≤ Nat.sqrt R := Nat.sqrt_le' _
    have hℓ1' : (1 : ℝ) ≤ (Nat.sqrt (Nat.sqrt R) : ℝ) := by exact_mod_cast hℓ1
    have hℓ2' : (Nat.sqrt (Nat.sqrt R) : ℝ) ^ 2 ≤ (Nat.sqrt R : ℝ) := by exact_mod_cast hℓ2
    have hnum : (2 * (Nat.sqrt (Nat.sqrt R) : ℝ) + 1) ^ 2 ≤ 9 * (Nat.sqrt R : ℝ) := by
      nlinarith
    calc (2 * (Nat.sqrt (Nat.sqrt R) : ℝ) + 1) ^ 2 / ((R : ℝ) + 1)
        ≤ (2 * (Nat.sqrt (Nat.sqrt R) : ℝ) + 1) ^ 2 / R :=
          div_le_div_of_nonneg_left (by positivity) hRpos (by linarith)
      _ ≤ 9 * (Nat.sqrt R : ℝ) / R := div_le_div_of_nonneg_right hnum hRpos.le
      _ = 9 * ((Nat.sqrt R : ℝ) / R) := by ring

/-- **Headline (single-annulus input only):** for `c > 0`, under
`InfVol4SingleAnnulusIntersection c`, the normalised Wick deviation of the block spin
`T_R = Σ_{x ∈ B_{2R}} σ_x` in the critical infinite-volume free state tends to `0`, and
`m₂ → ∞`. `InfVol4BallSusceptibilityLowerBound` is not an input. -/
theorem adc_4d_infinite_volume_block_wick_tendsto_zero_of_singleAnnulus_noChi {c : ℝ}
    (hc : 0 < c) (h : InfVol4SingleAnnulusIntersection c) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (nhds 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_tendsto_zero_noChi (fun R => Nat.sqrt (Nat.sqrt R))
    (ivAmpMult c fun R => Nat.sqrt (Nat.sqrt R))
    (infVol4ImprovedTreeDiagram_of_singleAnnulus hc h _) quarter_scale_rate
    (tendsto_ivAmpMult hc (tendsto_nat_sqrt_atTop.comp tendsto_nat_sqrt_atTop))

end Headline

end Triviality
end Ising
end StatMech
