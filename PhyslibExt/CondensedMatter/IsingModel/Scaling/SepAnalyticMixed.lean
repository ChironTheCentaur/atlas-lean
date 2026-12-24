/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepAnalyticDecay
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.MixedDiff

/-!
# Factorial mixed differences on the lattice (rung A2 of the separated-density analyticity)

Lattice Fourier inversion for MIXED differences `Δ_{w_1} ⋯ Δ_{w_m} F(Y)`: when the cutoff `ψ`
is one on every subset sum `Σ_{l ∈ T} w_l`,
`∫_{[-πn,πn]^D} H_ψ(Y, ξ) ∏_l (e^{iξ·w_l/n} - 1) dξ = (2π)^D Δ_{w_1} ⋯ Δ_{w_m} F(Y)`
(`integral_Hcut_mul_prod`), hence `n^m |Δ_{w_1} ⋯ Δ_{w_m} F(Y)| ≤ (2π)^{-D} ∫ g` whenever
`∏_l |ξ·w_l| ‖H_ψ‖ ≤ g` (`pow_mul_norm_cmdiff_le`).

With the `q`-uniform decay of `SepAnalyticDecay` this gives, about every pairwise distinct `x₀`,
constants `A, B` fixed once such that for every order `m`
`n^m |Δ_{w_1} ⋯ Δ_{w_m} F_n(X)| ≤ A (B (m+1))^{m + E} ∏_l ‖w_l‖₁`
(`rawDiffMixed`), the factorial growth in `m` that real analyticity needs.
-/

@[expose] public section

open MeasureTheory Complex Metric Finset

namespace StatMech.Ising.Scaling.SepAnalytic

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling
open StatMech.Ising.Scaling.CutoffBinomial StatMech.Ising.Scaling.RawDiffInversion
open StatMech.Ising.Scaling.RawDiffOrder StatMech.Ising.Scaling.Transfer
open StatMech.Ising.Scaling.CutSuffix (zw_add)

/-- The complex mixed difference, peeling the last step first (as `mdiff`). -/
noncomputable def cmdiff {G : Type*} [AddCommGroup G] (F : G → ℂ) :
    {m : ℕ} → (Fin m → G) → G → ℂ
  | 0, _, x => F x
  | m + 1, h, x => cmdiff F (Fin.init h) (x + h (Fin.last m)) - cmdiff F (Fin.init h) x

/-- On the flat lattice the complex mixed difference of `flatCorr` is the real one of `normCorr`. -/
theorem cmdiff_flatCorr (n k : ℕ) :
    ∀ {m : ℕ} (w : Fin m → Fin k → Site 3) (X : Fin k → Site 3),
      cmdiff (flatCorr n k) (fun l => flatSite k (w l)) (flatSite k X) =
        ((mdiff (normCorr 3 n k) w X : ℝ) : ℂ)
  | 0, w, X => by simp [cmdiff, mdiff, flatCorr, unflat_flatSite]
  | m + 1, w, X => by
    have h1 := cmdiff_flatCorr n k (Fin.init w) (X + w (Fin.last m))
    have h2 := cmdiff_flatCorr n k (Fin.init w) X
    rw [flatSite_add] at h1
    simp only [cmdiff, mdiff_succ, ofReal_sub]
    rw [← h1, ← h2]
    rfl

variable {D : ℕ}

/-- **Lattice Fourier inversion for mixed differences**, with a free extra phase `v`. -/
theorem integral_Hcut_mul_zw_mul_prod (n : ℕ) (hn : 0 < n) (F : (Fin D → ℤ) → ℂ)
    (ψ : (Fin D → ℤ) →₀ ℂ) (Y : Fin D → ℤ) :
    ∀ {m : ℕ} (w : Fin m → Fin D → ℤ) (v : Fin D → ℤ),
      (∀ T : Finset (Fin m), ψ (v + ∑ l ∈ T, w l) = 1) →
      ∫ ξ in freqCube D n, Hcut n ξ F ψ Y * zw n ξ v * ∏ l, (zw n ξ (w l) - 1) =
        ((2 * Real.pi : ℝ) : ℂ) ^ D * cmdiff F w (Y + v)
  | 0, w, v, hψ => by
    have h0 := hψ ∅
    rw [Finset.sum_empty, add_zero] at h0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, cmdiff]
    rw [integral_Hcut_mul_zw n hn, h0, mul_one]
  | m + 1, w, v, hψ => by
    have h1 := integral_Hcut_mul_zw_mul_prod n hn F ψ Y (Fin.init w) (v + w (Fin.last m))
      fun T => by
        have h := hψ (insert (Fin.last m) (T.map Fin.castSuccEmb))
        rw [Finset.sum_insert (by simp), Finset.sum_map] at h
        rw [← h]
        congr 1
        simp only [Fin.init, Fin.coe_castSuccEmb]
        abel
    have h2 := integral_Hcut_mul_zw_mul_prod n hn F ψ Y (Fin.init w) v fun T => by
        have h := hψ (T.map Fin.castSuccEmb)
        rw [Finset.sum_map] at h
        simpa [Fin.init] using h
    have hsplit : ∀ ξ, Hcut n ξ F ψ Y * zw n ξ v * ∏ l, (zw n ξ (w l) - 1) =
        Hcut n ξ F ψ Y * zw n ξ (v + w (Fin.last m)) * ∏ l : Fin m, (zw n ξ (Fin.init w l) - 1) -
          Hcut n ξ F ψ Y * zw n ξ v * ∏ l : Fin m, (zw n ξ (Fin.init w l) - 1) := by
      intro ξ
      rw [Fin.prod_univ_castSucc, zw_add]
      simp only [Fin.init]
      ring
    have hc : ∀ u : Fin D → ℤ, Continuous fun ξ : Fin D → ℝ =>
        Hcut n ξ F ψ Y * zw n ξ u * ∏ l : Fin m, (zw n ξ (Fin.init w l) - 1) := fun u =>
      ((continuous_Hcut n F ψ Y).mul (continuous_zw n u)).mul
        (continuous_finsetProd _ fun l _ => (continuous_zw n _).sub continuous_const)
    simp_rw [hsplit]
    rw [integral_sub (integrableOn_freqCube (hc _) n) (integrableOn_freqCube (hc _) n), h1, h2]
    simp only [cmdiff, add_assoc]
    ring

/-- **Mixed differences from a frequency majorant**: if `ψ = 1` on every subset sum of the steps
and `∏_l |ξ·w_l| ‖H_ψ(Y, ξ)‖ ≤ g(ξ)` on the cube, then `n^m ‖Δ_{w_1} ⋯ Δ_{w_m} F(Y)‖ ≤
(2π)^{-D} ∫ g`. -/
theorem pow_mul_norm_cmdiff_le (n : ℕ) (hn : 0 < n) (F : (Fin D → ℤ) → ℂ)
    (ψ : (Fin D → ℤ) →₀ ℂ) (Y : Fin D → ℤ) {m : ℕ} (w : Fin m → Fin D → ℤ)
    (hψ : ∀ T : Finset (Fin m), ψ (∑ l ∈ T, w l) = 1)
    {g : (Fin D → ℝ) → ℝ} (hg : Integrable g) (hg0 : ∀ ξ, 0 ≤ g ξ)
    (hH : ∀ ξ ∈ freqCube D n,
      (∏ l, |∑ i, ξ i * (w l i : ℝ)|) * ‖Hcut n ξ F ψ Y‖ ≤ g ξ) :
    (n : ℝ) ^ m * ‖cmdiff F w Y‖ ≤ ((2 * Real.pi) ^ D)⁻¹ * ∫ ξ, g ξ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hnR m
  have hinv := integral_Hcut_mul_zw_mul_prod n hn F ψ Y w 0 (fun T => by simpa using hψ T)
  simp only [zw_zero, mul_one, add_zero] at hinv
  have hb : ‖∫ ξ in freqCube D n, Hcut n ξ F ψ Y * ∏ l, (zw n ξ (w l) - 1)‖ ≤
      ∫ ξ, g ξ / (n : ℝ) ^ m := by
    refine (norm_integral_le_of_norm_le (hg.div_const _).integrableOn
      (ae_restrict_of_forall_mem (measurableSet_freqCube D n) fun ξ hξ => ?_)).trans
      (setIntegral_le_integral (hg.div_const _)
        (Filter.Eventually.of_forall fun ξ => div_nonneg (hg0 ξ) hnm.le))
    rw [norm_mul, norm_prod, le_div_iff₀ hnm]
    calc ‖Hcut n ξ F ψ Y‖ * (∏ l, ‖zw n ξ (w l) - 1‖) * (n : ℝ) ^ m
        ≤ ‖Hcut n ξ F ψ Y‖ * (∏ l, (|∑ i, ξ i * (w l i : ℝ)| / n)) * (n : ℝ) ^ m := by
          gcongr with l
          exact norm_zw_sub_one_le n ξ (w l)
      _ = (∏ l, |∑ i, ξ i * (w l i : ℝ)|) * ‖Hcut n ξ F ψ Y‖ := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          field_simp
      _ ≤ g ξ := hH ξ hξ
  rw [hinv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.two_pi_pos, integral_div] at hb
  have hpos : 0 < (2 * Real.pi) ^ D := pow_pos Real.two_pi_pos D
  rw [le_div_iff₀ hnm] at hb
  rw [le_inv_mul_iff₀ hpos]
  linarith

/-- `(1 + ‖ξ‖)^m · C max(1, ‖ξ‖/(C₀q))^{-ηq}` integrates to at most
`C (1 + C₀q)^{ηq} ∫ (1 + ‖ξ‖)^{-(D+2)}` once `ηq ≥ D + m + 2`. -/
theorem integral_one_add_norm_pow_mul_decayMajorant_le {C C₀ η : ℝ} {q : ℕ} (hC : 0 ≤ C)
    (hC₀ : 0 < C₀) (hq : 1 ≤ q) (hη : 0 < η) (m : ℕ) (hηq : (D : ℝ) + m + 2 ≤ η * q) :
    ∫ ξ : Fin D → ℝ, (1 + ‖ξ‖) ^ m * decayMajorant C C₀ η q ξ ≤
      C * (1 + C₀ * q) ^ (η * q) * ∫ ξ : Fin D → ℝ, (1 + ‖ξ‖) ^ (-((D : ℝ) + 2)) := by
  have hint2 : Integrable fun ξ : Fin D → ℝ => (1 + ‖ξ‖) ^ (-((D : ℝ) + 2)) :=
    integrable_one_add_norm (by rw [Module.finrank_fin_fun]; linarith)
  have hint1 : Integrable fun ξ : Fin D → ℝ => (1 + ‖ξ‖) ^ (-(η * q - m)) :=
    integrable_one_add_norm (by rw [Module.finrank_fin_fun]; linarith)
  rw [← integral_const_mul]
  refine integral_mono (integrable_one_add_norm_pow_mul_decayMajorant hC hC₀ hq hη m
    (by linarith)) (hint2.const_mul _) fun ξ => ?_
  refine (one_add_norm_pow_mul_decayMajorant_le hC hC₀ hq hη m ξ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) (by linarith)

/-- `(1 + C₀ q)^{ηq} ≤ (B (m+1))^{m + E}` for `q = ⌈(D + m + 2)/η⌉`, with
`B = 1 + C₀ (D + 2)/η + C₀` and `E = D + 2 + η` independent of `m`. -/
theorem one_add_mul_rpow_le {C₀ η : ℝ} (hC₀ : 0 < C₀) (hη : 0 < η) (m : ℕ) :
    (1 + C₀ * ⌈((D : ℝ) + m + 2) / η⌉₊) ^ (η * ⌈((D : ℝ) + m + 2) / η⌉₊) ≤
      ((1 + C₀ * ((D : ℝ) + 2) / η + C₀) * (m + 1)) ^ ((m : ℝ) + ((D : ℝ) + 2 + η)) := by
  set x : ℝ := ((D : ℝ) + m + 2) / η
  set q : ℕ := ⌈x⌉₊
  have hx0 : 0 ≤ x := by positivity
  have hqx : (q : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hxq : x ≤ q := Nat.le_ceil x
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hxle : x ≤ (m + 1) * (((D : ℝ) + 2) / η) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hη]; nlinarith
  have hbase : 1 + C₀ * q ≤ (1 + C₀ * ((D : ℝ) + 2) / η + C₀) * (m + 1) := by
    have : C₀ * q ≤ C₀ * ((m + 1) * (((D : ℝ) + 2) / η) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₀.le
    have h3 : C₀ * ((D : ℝ) + 2) / η = C₀ * (((D : ℝ) + 2) / η) := by ring
    rw [h3]
    have h4 : 0 ≤ C₀ * (((D : ℝ) + 2) / η) * m := by positivity
    nlinarith
  have hb1 : 1 ≤ 1 + C₀ * q := by have : 0 ≤ C₀ * q := by positivity
                                  linarith
  have hexp : η * q ≤ (m : ℝ) + ((D : ℝ) + 2 + η) := by
    have : η * q ≤ η * (x + 1) := mul_le_mul_of_nonneg_left hqx.le hη.le
    have hx : η * x = (D : ℝ) + m + 2 := by simp only [x]; field_simp
    nlinarith
  calc (1 + C₀ * q) ^ (η * q)
      ≤ ((1 + C₀ * ((D : ℝ) + 2) / η + C₀) * (m + 1)) ^ (η * q) :=
        Real.rpow_le_rpow (by linarith) hbase (by positivity)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (hb1.trans hbase) hexp

/-- **Factorial mixed differences on the lattice** (`eq:rawdiff` for mixed steps, all orders,
constants uniform in the order): about every pairwise distinct `x₀` there are `r₀, ρ > 0` and
`A, B, E` such that for every order `m`, from some `N₀` on, `X/n` in the ball and steps with
`m |w_{l,ij}| ≤ ρ n`, `n^m |Δ_{w_1} ⋯ Δ_{w_m} F_n(X)| ≤ A (B (m+1))^{m+E} ∏_l ‖w_l‖₁`. -/
theorem rawDiffMixed (k : ℕ) (x₀ : Fin k → Fin 3 → ℝ)
    (hx₀ : Pairwise fun i i' => x₀ i ≠ x₀ i') :
    ∃ r₀ > 0, ∃ ρ > 0, ∃ A B E : ℝ, 0 ≤ A ∧ 1 ≤ B ∧ 0 ≤ E ∧ ∀ m : ℕ, ∃ N₀ : ℕ,
      ∀ n ≥ N₀, ∀ X : Fin k → Site 3, (fun i => scalePt n (X i)) ∈ closedBall x₀ (2 * r₀) →
        ∀ w : Fin m → Fin k → Site 3, (∀ l i j, (m : ℝ) * |(w l i j : ℝ)| ≤ ρ * n) →
          (n : ℝ) ^ m * |mdiff (normCorr 3 n k) w X| ≤
            A * (B * (m + 1)) ^ ((m : ℝ) + E) * ∏ l, latNorm1 (w l) := by
  obtain ⟨r₀, hr₀, C, C₀, η, ρ, hρ, hC, hC₀, hη, hdec⟩ := hcutDecayUnif k x₀ hx₀
  set D := k * 3
  set I : ℝ := ∫ ξ : Fin D → ℝ, (1 + ‖ξ‖) ^ (-((D : ℝ) + 2))
  have hI : 0 ≤ I := integral_nonneg fun ξ => Real.rpow_nonneg (by positivity) _
  set A : ℝ := ((2 * Real.pi) ^ D)⁻¹ * (C * I)
  set B : ℝ := 1 + (C₀ * ((D : ℝ) + 2) / η + C₀)
  have hC₀p : 0 < C₀ := by linarith
  have hB : 1 ≤ B := by have : 0 ≤ C₀ * ((D : ℝ) + 2) / η + C₀ := by positivity
                        linarith
  refine ⟨r₀, hr₀, ρ, hρ, A, B, (D : ℝ) + 2 + η, by positivity, hB, by positivity, fun m => ?_⟩
  set q : ℕ := ⌈((D : ℝ) + m + 2) / η⌉₊
  have hηq : (D : ℝ) + m + 2 ≤ η * q := by
    have := Nat.le_ceil (((D : ℝ) + m + 2) / η)
    rw [div_le_iff₀ hη] at this; linarith
  have hq1 : 1 ≤ q := by
    have : (0 : ℝ) < q := by
      by_contra h; push Not at h
      have : η * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη.le h
      have : (0 : ℝ) ≤ (D : ℝ) + m := by positivity
      linarith
    exact_mod_cast this
  obtain ⟨N₀, hN⟩ := hdec q hq1
  refine ⟨max N₀ 1, fun n hn X hX w hw => ?_⟩
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one (le_of_max_le_right hn)
  obtain ⟨ψ, hψ, hH⟩ := hN n (le_of_max_le_left hn) X hX
  set L : ℝ := ∏ l, latNorm1 (w l)
  have hL0 : 0 ≤ L := Finset.prod_nonneg fun l _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  set G : (Fin D → ℝ) → ℝ := fun ξ => (1 + ‖ξ‖) ^ m * decayMajorant C C₀ η q ξ
  have hG : Integrable G :=
    integrable_one_add_norm_pow_mul_decayMajorant (by linarith) hC₀p hq1 hη m (by linarith)
  have hG0 : ∀ ξ, 0 ≤ G ξ := fun ξ =>
    mul_nonneg (by positivity) (decayMajorant_nonneg (by linarith) C₀ η q ξ)
  -- the cutoff is one on every subset sum of the flat steps
  have hst : ∀ T : Finset (Fin m), ψ (∑ l ∈ T, flatSite k (w l)) = 1 := by
    intro T
    refine hψ _ fun a => ?_
    set i := (finProdFinEquiv.symm a).1
    set j := (finProdFinEquiv.symm a).2
    have happ : (∑ l ∈ T, flatSite k (w l)) a = ∑ l ∈ T, w l i j := by
      rw [Finset.sum_apply]; rfl
    rw [happ]
    push_cast
    have hsum : ∑ l ∈ T, |(w l i j : ℝ)| ≤ ∑ l, |(w l i j : ℝ)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
    have htot : (m : ℝ) * ∑ l, |(w l i j : ℝ)| ≤ m * (ρ * n) := by
      rw [Finset.mul_sum]
      calc ∑ l, (m : ℝ) * |(w l i j : ℝ)| ≤ ∑ _l : Fin m, ρ * n :=
            Finset.sum_le_sum fun l _ => hw l i j
        _ = m * (ρ * n) := by simp
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [Finset.eq_empty_of_isEmpty T, Finset.sum_empty, abs_zero]; positivity
    · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have := le_of_mul_le_mul_left htot hmR
      exact (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans this)
  have hmain := pow_mul_norm_cmdiff_le n hn0 (flatCorr n k) ψ (flatSite k X)
    (fun l => flatSite k (w l)) hst (hG.const_mul L)
    (fun ξ => mul_nonneg hL0 (hG0 ξ)) fun ξ hξ => by
      have hdm := decayMajorant_nonneg (by linarith : (0 : ℝ) ≤ C) C₀ η q ξ
      have hprod : (∏ l, |∑ a, ξ a * ((flatSite k (w l) a : ℤ) : ℝ)|) ≤ ‖ξ‖ ^ m * L := by
        rw [show ‖ξ‖ ^ m * L = ∏ l, (‖ξ‖ * latNorm1 (w l)) by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
        refine Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l _ => ?_
        have := abs_sum_mul_le_norm_mul ξ (flatSite k (w l))
        rwa [sum_abs_flatSite] at this
      have hξ1 : ‖ξ‖ ^ m ≤ (1 + ‖ξ‖) ^ m :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg ξ]) m
      calc (∏ l, |∑ a, ξ a * ((flatSite k (w l) a : ℤ) : ℝ)|) *
            ‖Hcut n ξ (flatCorr n k) ψ (flatSite k X)‖
          ≤ (‖ξ‖ ^ m * L) * decayMajorant C C₀ η q ξ :=
            mul_le_mul hprod (hH ξ hξ) (norm_nonneg _) (by positivity)
        _ ≤ ((1 + ‖ξ‖) ^ m * L) * decayMajorant C C₀ η q ξ := by gcongr
        _ = L * G ξ := by simp only [G]; ring
  rw [cmdiff_flatCorr, Complex.norm_real, Real.norm_eq_abs, integral_const_mul] at hmain
  have hint := integral_one_add_norm_pow_mul_decayMajorant_le (D := D) (C := C) (C₀ := C₀) (η := η)
    (q := q) (by linarith) hC₀p hq1 hη
    m hηq
  have hpow := one_add_mul_rpow_le (D := D) hC₀p hη m
  have hpow' : (1 + C₀ * q) ^ (η * q) ≤ (B * (m + 1)) ^ ((m : ℝ) + ((D : ℝ) + 2 + η)) := by
    have e : B = 1 + C₀ * ((D : ℝ) + 2) / η + C₀ := by simp only [B]; ring
    rw [e]; exact hpow
  have hpi : 0 ≤ ((2 * Real.pi) ^ D)⁻¹ := inv_nonneg.2 (pow_nonneg Real.two_pi_pos.le _)
  calc (n : ℝ) ^ m * |mdiff (normCorr 3 n k) w X|
      ≤ ((2 * Real.pi) ^ D)⁻¹ * (L * ∫ ξ, G ξ) := hmain
    _ ≤ ((2 * Real.pi) ^ D)⁻¹ * (L * (C * (B * (m + 1)) ^ ((m : ℝ) + ((D : ℝ) + 2 + η)) * I)) := by
        gcongr
        refine hint.trans ?_
        gcongr
    _ = A * (B * (m + 1)) ^ ((m : ℝ) + ((D : ℝ) + 2 + η)) * L := by simp only [A]; ring

end StatMech.Ising.Scaling.SepAnalytic
