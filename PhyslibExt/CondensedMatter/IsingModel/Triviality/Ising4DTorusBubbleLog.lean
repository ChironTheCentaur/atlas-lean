/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.BubbleTriviality

/-!
# 4D Torus Bubble with a Susceptibility Cutoff

`isingTorus_bubble_log_bound_dim_four` (in `BubbleTriviality`) bounds the 4D dyadic torus bubble
by `χ_T² / |T| + (27 / 32) β⁻² (1 + log 2^(k + 1))`: the logarithm grows with the torus size.
This file replaces the system size in the logarithm by the torus susceptibility
`χ_T(β) = ∑_z G_T(0, z)`.

Each Fourier coefficient of `G = G_T(0, ·)` obeys two bounds: `‖Ĝ(χ)‖ ≤ χ_T` (since `G ≥ 0`
and `|χ(z)| = 1`), and the Gaussian-domination bound `‖Ĝ(χ)‖ ≤ 1 / (β δ(χ))` for `χ ≠ 0`.
Using `min(u, v) ≤ 2 / (1 / u + 1 / v)` and the shell decomposition of the momentum box, the
nonzero modes contribute at most a telescoping sum of logarithms.

## Main results

* `isingTorus_fourierCoeff_norm_le_susc`: `‖Ĝ(χ)‖ ≤ χ_T` for every character.
* `isingTorus_susc_ge_one`: `1 ≤ χ_T`.
* `isingTorus_bubble_ge_zeroMode`: `χ_T² / |T| ≤ B_T` (the zero mode can never be dropped).
* `isingTorus_bubble_cutoff_log_dim_four`: unconditional, for every `0 < β` and every `k`,
  `B_T(β) ≤ χ_T² / |T| + (27 / 16) β⁻² log(1 + 16 β² χ_T²)`.
* `isingTorus_bubble_cutoff_log_one_add_susc_dim_four`: the same in the form
  `B_T ≤ χ_T² / |T| + A + K log(1 + χ_T)` with `A = (27 / 8) β⁻² log(1 + 4β)`, `K = (27 / 8) β⁻²`.
* `isingTorus_bubble_le_of_zeroMode_le`: if `χ_T² ≤ L |T|` then `B_T ≤ L + A + K log(1 + χ_T)`.

The zero-mode term `χ_T² / |T|` is part of the statement on purpose: by
`isingTorus_bubble_ge_zeroMode` it is a lower bound for `B_T`, so a bound of the form
`B_T ≤ A + K log(1 + χ_T)` with `A, K` independent of the torus can only hold where
`χ_T² / |T|` is itself `O(log χ_T)`.
-/

@[expose] public section

open Filter Finset

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality
open StatMech.Lattice

section TorusBubbleLog

/-! ### Elementary inequalities -/

/-- If `0 ≤ x ≤ A`, `0 ≤ e` and `x e ≤ 1`, then `x² ≤ 2 / (A⁻² + e²)`: a smooth form of
`x² ≤ min(A², e⁻²)`. -/
lemma itb_sq_le_two_div {x A e : ℝ} (hx : 0 ≤ x) (hA : 0 < A) (he : 0 ≤ e) (hxA : x ≤ A)
    (hxe : x * e ≤ 1) :
    x ^ 2 ≤ 2 / (1 / A ^ 2 + e ^ 2) := by
  have hden : 0 < 1 / A ^ 2 + e ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have h1 : x ^ 2 * (1 / A ^ 2) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    exact pow_le_pow_left₀ hx hxA 2
  have h2 : x ^ 2 * e ^ 2 ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hx he) hxe
  nlinarith [h1, h2]

/-- `ρ³ ≤ ρ⁴ - (ρ - 1)⁴` for `1 ≤ ρ`. -/
lemma itb_cube_le_fourth_sub {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ρ ^ 3 ≤ ρ ^ 4 - (ρ - 1) ^ 4 := by
  nlinarith [sq_nonneg (3 * ρ - 2), mul_nonneg (sub_nonneg.mpr hρ) (sq_nonneg (ρ - 1)),
    mul_nonneg (sub_nonneg.mpr hρ) (sq_nonneg (3 * ρ - 2)), sq_nonneg (ρ - 1)]

/-- One telescoping step: for `c, b > 0` and `1 ≤ ρ`,
`ρ³ / (c + b ρ⁴) ≤ (log(c + b ρ⁴) - log(c + b (ρ - 1)⁴)) / b`. -/
lemma itb_step_le_log_sub {b c ρ : ℝ} (hb : 0 < b) (hc : 0 < c) (hρ : 1 ≤ ρ) :
    ρ ^ 3 / (c + b * ρ ^ 4) ≤
      (Real.log (c + b * ρ ^ 4) - Real.log (c + b * (ρ - 1) ^ 4)) / b := by
  have hnum : 0 < c + b * ρ ^ 4 := by positivity
  have hden : 0 < c + b * (ρ - 1) ^ 4 := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hnum hden)
  rw [Real.log_div hnum.ne' hden.ne', inv_div] at hlog
  rw [le_div_iff₀ hb]
  have hcube := itb_cube_le_fourth_sub hρ
  have hkey : ρ ^ 3 / (c + b * ρ ^ 4) * b ≤
      1 - (c + b * (ρ - 1) ^ 4) / (c + b * ρ ^ 4) := by
    rw [one_sub_div hnum.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hnum]
    nlinarith [hcube, hb]
  linarith

/-- Telescoped sum: for `c, b > 0`,
`∑_{r < M} (r + 1)³ / (c + b (r + 1)⁴) ≤ log(1 + b M⁴ / c) / b`. -/
lemma itb_sum_le_log (M : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∑ r ∈ Finset.range M, ((r : ℝ) + 1) ^ 3 / (c + b * ((r : ℝ) + 1) ^ 4) ≤
      Real.log (1 + b * (M : ℝ) ^ 4 / c) / b := by
  have htel : ∀ M : ℕ,
      ∑ r ∈ Finset.range M, ((r : ℝ) + 1) ^ 3 / (c + b * ((r : ℝ) + 1) ^ 4) ≤
        (Real.log (c + b * (M : ℝ) ^ 4) - Real.log c) / b := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ]
        have hstep := itb_step_le_log_sub hb hc (ρ := (m : ℝ) + 1) (by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith)
        have hsub : (m : ℝ) + 1 - 1 = m := by ring
        rw [hsub] at hstep
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hsplit : (Real.log (c + b * ((m : ℝ) + 1) ^ 4) - Real.log c) / b =
            (Real.log (c + b * (m : ℝ) ^ 4) - Real.log c) / b +
              (Real.log (c + b * ((m : ℝ) + 1) ^ 4) - Real.log (c + b * (m : ℝ) ^ 4)) / b := by
          ring
        rw [hsplit]
        exact add_le_add ih hstep
  refine (htel M).trans_eq ?_
  have hpos : 0 < c + b * (M : ℝ) ^ 4 := by positivity
  rw [← Real.log_div hpos.ne' hc.ne']
  congr 2
  field_simp

/-! ### Shell decomposition for an arbitrary summand -/

/-- Shell-by-shell decomposition of a sum over `integerMomentumBoxWithoutZero d M`. -/
lemma itb_box_sum_eq_sum_shells (d M : ℕ) (f : Site d → ℝ) :
    ∑ m ∈ integerMomentumBoxWithoutZero d M, f m =
      ∑ r ∈ Finset.range M, ∑ m ∈ boxSV_vbF d (r + 1), f m := by
  induction M with
  | zero =>
      have hzero : integerMomentumBoxWithoutZero d 0 = ∅ := by
        classical
        ext m
        simp only [integerMomentumBoxWithoutZero, Finset.mem_sdiff,
          Finset.mem_singleton, Finset.notMem_empty, iff_false]
        intro hm
        apply hm.2
        funext i
        have hi := (boxSV_mem_boxF.mp hm.1) i
        simp only [Finset.mem_Icc] at hi
        change m i = 0
        omega
      simp [hzero]
  | succ M ih =>
      rw [integerMomentumBoxWithoutZero_succ,
        Finset.sum_union (disjoint_integerMomentumBoxWithoutZero_shell_succ d M),
        ih, Finset.sum_range_succ]

/-! ### Fourier coefficients and the susceptibility -/

/-- **Susceptibility cutoff for every Fourier coefficient:** for `0 ≤ β` and every character `χ`
of `IsingDyadicTorus d k`, `‖Ĝ(χ)‖ ≤ χ_T(β) = ∑_z G_T(0, z)`. -/
theorem isingTorus_fourierCoeff_norm_le_susc {d k : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta)
    (chi : AddChar (IsingDyadicTorus d k) ℂ) :
    ‖finiteTorusFourierCoeff
        (fun z : IsingDyadicTorus d k => isingTorusTwoPoint (d := d) (k := k) beta 0 z) chi‖ ≤
      ∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) beta 0 z := by
  unfold finiteTorusFourierCoeff
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
  rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (isingTorusTwoPoint_nonneg hbeta 0 z)]

/-- The torus susceptibility is at least `1`: the diagonal term is `1`, the others are
nonnegative. -/
theorem isingTorus_susc_ge_one {d k : ℕ} {beta : ℝ} (hbeta : 0 ≤ beta) :
    1 ≤ ∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) beta 0 z := by
  have h := Finset.single_le_sum (f := fun z : IsingDyadicTorus d k =>
      isingTorusTwoPoint (d := d) (k := k) beta 0 z)
    (fun z _ => isingTorusTwoPoint_nonneg hbeta 0 z) (Finset.mem_univ 0)
  rwa [isingTorusTwoPoint_zero_zero] at h

/-- **The zero mode is a lower bound for the bubble:** `χ_T² / |T| ≤ ∑_z G_T(0, z)²`
(Cauchy–Schwarz, or the `χ = 0` term of Parseval). -/
theorem isingTorus_bubble_ge_zeroMode {d k : ℕ} (beta : ℝ) :
    (∑ z : IsingDyadicTorus d k, isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2 /
        (Fintype.card (IsingDyadicTorus d k) : ℝ) ≤
      ∑ z : IsingDyadicTorus d k, (isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2 := by
  have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (IsingDyadicTorus d k)))
    (f := fun z => isingTorusTwoPoint (d := d) (k := k) beta 0 z)
  have hcard : (0 : ℝ) < Fintype.card (IsingDyadicTorus d k) := by positivity
  rw [div_le_iff₀ hcard]
  simpa [Finset.card_univ, mul_comm] using hsq

/-! ### The cutoff bound -/

/-- Per-mode smooth cutoff: for `0 < β` and `χ ≠ 0`,
`‖Ĝ(χ)‖² ≤ 2 / (χ_T⁻² + β² δ(χ)²)`. -/
lemma isingTorus_fourierCoeff_sq_le_cutoff {d k : ℕ} {beta : ℝ} (hbeta : 0 < beta)
    (chi : AddChar (IsingDyadicTorus d k) ℂ) (hchi : chi ≠ 0) :
    ‖finiteTorusFourierCoeff
        (fun z : IsingDyadicTorus d k => isingTorusTwoPoint (d := d) (k := k) beta 0 z) chi‖ ^ 2
      ≤ 2 / (1 / (∑ z : IsingDyadicTorus d k,
              isingTorusTwoPoint (d := d) (k := k) beta 0 z) ^ 2 +
            (beta * isingTorusCharacterDispersion chi) ^ 2) := by
  set G : IsingDyadicTorus d k → ℝ := fun z => isingTorusTwoPoint (d := d) (k := k) beta 0 z
  have hGeq : G = isingTorusAveragedTwoPoint (d := d) (k := k) beta := by
    funext z
    exact (isingTorusAveragedTwoPoint_eq_twoPoint beta z).symm
  have hdisp := isingTorusCharacterDispersion_pos_of_ne_zero chi hchi
  have hgd := isingTorusAveragedTwoPoint_fourierCoeff_norm_le (d := d) (k := k) beta hbeta chi hchi
  rw [← hGeq] at hgd
  have hA := isingTorus_fourierCoeff_norm_le_susc (d := d) (k := k) hbeta.le chi
  have hχ := isingTorus_susc_ge_one (d := d) (k := k) (beta := beta) hbeta.le
  have hbd : 0 < beta * isingTorusCharacterDispersion chi := mul_pos hbeta hdisp
  refine itb_sq_le_two_div (norm_nonneg _) (by linarith) hbd.le hA ?_
  calc ‖finiteTorusFourierCoeff G chi‖ * (beta * isingTorusCharacterDispersion chi)
      ≤ (1 / beta) / isingTorusCharacterDispersion chi *
          (beta * isingTorusCharacterDispersion chi) :=
        mul_le_mul_of_nonneg_right hgd hbd.le
    _ = 1 := by field_simp

/-- **Unconditional 4D torus bubble bound with a susceptibility cutoff:** for every `0 < β` and
every dyadic scale `k`,
`∑_z G_T(0, z)² ≤ χ_T² / |T| + (27 / 16) β⁻² log(1 + 16 β² χ_T²)`,
where `χ_T = ∑_z G_T(0, z)`. -/
theorem isingTorus_bubble_cutoff_log_dim_four {k : ℕ} {beta : ℝ} (hbeta : 0 < beta) :
    ∑ z : IsingDyadicTorus 4 k, (isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 ≤
      (∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 /
          (Fintype.card (IsingDyadicTorus 4 k) : ℝ) +
        (27 / 16) / beta ^ 2 *
          Real.log (1 + 16 * beta ^ 2 *
            (∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2) := by
  classical
  set G : IsingDyadicTorus 4 k → ℝ := fun z => isingTorusTwoPoint (d := 4) (k := k) beta 0 z
    with hGdef
  set S : ℝ := ∑ z : IsingDyadicTorus 4 k, G z with hSdef
  set N : ℝ := (isingDyadicSide k : ℝ) with hNdef
  have hS1 : 1 ≤ S := isingTorus_susc_ge_one (d := 4) (k := k) hbeta.le
  have hSpos : 0 < S := by linarith
  have hNpos : 0 < N := by
    rw [hNdef]; exact_mod_cast isingDyadicSide_pos k
  have hcard : (Fintype.card (IsingDyadicTorus 4 k) : ℝ) = N ^ 4 := by
    rw [isingDyadicTorus_card, Nat.cast_pow]
  set c : ℝ := 1 / S ^ 2 with hcdef
  set b : ℝ := 256 * beta ^ 2 / N ^ 4 with hbdef
  have hc : 0 < c := by positivity
  have hb : 0 < b := by positivity
  -- Parseval split into the zero mode and the nonzero modes.
  have hpars := finiteTorus_parseval G
  have hsplit : (∑ chi : AddChar (IsingDyadicTorus 4 k) ℂ, ‖finiteTorusFourierCoeff G chi‖ ^ 2) =
      ‖finiteTorusFourierCoeff G 0‖ ^ 2 +
        ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus 4 k) ℂ),
          ‖finiteTorusFourierCoeff G chi‖ ^ 2 :=
    (Finset.add_sum_erase Finset.univ
      (fun chi => ‖finiteTorusFourierCoeff G chi‖ ^ 2) (Finset.mem_univ 0)).symm
  have hzero : ‖finiteTorusFourierCoeff G 0‖ ^ 2 = S ^ 2 := by
    have hcoeff : finiteTorusFourierCoeff G 0 = ((S : ℝ) : ℂ) := by
      unfold finiteTorusFourierCoeff
      simp [hSdef]
    rw [hcoeff, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- Nonzero modes: smooth cutoff, then pass to centered integer momenta.
  let F : Site 4 → ℝ := fun m => 2 / (c + b * integerMomentumNormSq m ^ 2)
  have hFnn : ∀ m, 0 ≤ F m := fun m => by
    have := integerMomentumNormSq_nonneg m
    positivity
  have hmode : ∀ p : IsingDyadicTorus 4 k, p ≠ 0 →
      ‖finiteTorusFourierCoeff G (isingTorusMomentumChar p)‖ ^ 2 ≤
        F (isingTorusCenteredIntMomentum p) := by
    intro p hp
    have hchi : isingTorusMomentumChar p ≠ 0 :=
      fun h => hp ((isingTorusMomentumChar_eq_zero_iff p).mp h)
    have h1 := isingTorus_fourierCoeff_sq_le_cutoff (d := 4) (k := k) hbeta _ hchi
    refine h1.trans ?_
    have hlow := isingTorusCharacterDispersion_ge_integerMomentumNormSq (d := 4) (k := k) p
    have hs0 := integerMomentumNormSq_nonneg (isingTorusCenteredIntMomentum p)
    have hlow0 : 0 ≤ (16 / N ^ 2) * integerMomentumNormSq (isingTorusCenteredIntMomentum p) := by
      positivity
    have hsq : b * integerMomentumNormSq (isingTorusCenteredIntMomentum p) ^ 2 ≤
        (beta * isingTorusCharacterDispersion (isingTorusMomentumChar p)) ^ 2 := by
      have h2 := pow_le_pow_left₀ hlow0 hlow 2
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg beta)
      calc b * integerMomentumNormSq (isingTorusCenteredIntMomentum p) ^ 2
          = beta ^ 2 * ((16 / N ^ 2) *
              integerMomentumNormSq (isingTorusCenteredIntMomentum p)) ^ 2 := by
            rw [hbdef]; field_simp; ring
        _ ≤ beta ^ 2 * isingTorusCharacterDispersion (isingTorusMomentumChar p) ^ 2 := h3
        _ = (beta * isingTorusCharacterDispersion (isingTorusMomentumChar p)) ^ 2 := by ring
    change 2 / (1 / S ^ 2 + _) ≤ 2 / (c + _)
    rw [← hcdef]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hreindex :
      (∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus 4 k) ℂ),
          ‖finiteTorusFourierCoeff G chi‖ ^ 2) =
        ∑ p ∈ Finset.univ.erase (0 : IsingDyadicTorus 4 k),
          ‖finiteTorusFourierCoeff G (isingTorusMomentumChar p)‖ ^ 2 := by
    refine Finset.sum_bij (fun chi _ => isingTorusMomentumEquiv.symm chi) ?_ ?_ ?_ ?_
    · intro chi hchi
      rw [Finset.mem_erase] at hchi ⊢
      refine ⟨fun h0 => hchi.1 ?_, Finset.mem_univ _⟩
      have h1 := congrArg isingTorusMomentumEquiv h0
      simp only [Equiv.apply_symm_apply, isingTorusMomentumEquiv_apply] at h1
      exact h1.trans ((isingTorusMomentumChar_eq_zero_iff (0 : IsingDyadicTorus 4 k)).mpr rfl)
    · intro a _ b' _ hab
      exact isingTorusMomentumEquiv.symm.injective hab
    · intro p hp
      rw [Finset.mem_erase] at hp
      refine ⟨isingTorusMomentumChar p, ?_, ?_⟩
      · rw [Finset.mem_erase]
        exact ⟨fun h => hp.1 ((isingTorusMomentumChar_eq_zero_iff p).mp h), Finset.mem_univ _⟩
      · exact isingTorusMomentumEquiv.symm_apply_apply p
    · intro chi _
      have h : isingTorusMomentumChar (isingTorusMomentumEquiv.symm chi) = chi :=
        isingTorusMomentumEquiv.apply_symm_apply chi
      rw [h]
  have hM1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hbox : (∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus 4 k) ℂ),
          ‖finiteTorusFourierCoeff G chi‖ ^ 2) ≤
        ∑ m ∈ integerMomentumBoxWithoutZero 4 (2 ^ (k + 1)), F m := by
    rw [hreindex]
    calc (∑ p ∈ Finset.univ.erase (0 : IsingDyadicTorus 4 k),
            ‖finiteTorusFourierCoeff G (isingTorusMomentumChar p)‖ ^ 2)
        ≤ ∑ p ∈ Finset.univ.erase (0 : IsingDyadicTorus 4 k),
            F (isingTorusCenteredIntMomentum p) :=
          Finset.sum_le_sum fun p hp => hmode p (Finset.ne_of_mem_erase hp)
      _ = ∑ m ∈ (Finset.univ.erase (0 : IsingDyadicTorus 4 k)).image
            isingTorusCenteredIntMomentum, F m :=
          (Finset.sum_image (f := F)
            (fun a _ b' _ h => isingTorusCenteredIntMomentum_injective h)).symm
      _ ≤ ∑ m ∈ integerMomentumBoxWithoutZero 4 (2 ^ (k + 1)), F m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => hFnn m)
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
          exact isingTorusCenteredIntMomentum_mem_boxWithoutZero (Finset.ne_of_mem_erase hp)
  -- Shells: `‖m‖² ≥ ρ²` and at most `216 ρ³` points on shell `ρ`.
  have hshell : ∀ r ∈ Finset.range (2 ^ (k + 1)),
      ∑ m ∈ boxSV_vbF 4 (r + 1), F m ≤
        432 * (((r : ℝ) + 1) ^ 3 / (c + b * ((r : ℝ) + 1) ^ 4)) := by
    intro r _
    have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
    have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    have hρ : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hpt : ∀ m ∈ boxSV_vbF 4 (r + 1), F m ≤ 2 / (c + b * ((r : ℝ) + 1) ^ 4) := by
      intro m hm
      have hlow := natCast_sq_le_integerMomentumNormSq_of_mem_shell hr1 hm
      rw [hcast] at hlow
      have hsq := pow_le_pow_left₀ (sq_nonneg _) hlow 2
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have : ((r : ℝ) + 1) ^ 4 = (((r : ℝ) + 1) ^ 2) ^ 2 := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hsq hb.le]
    have hcardS := integerMomentumShell_card_le 4 (r + 1) hr1
    rw [hcast] at hcardS
    have hcard216 : ((boxSV_vbF 4 (r + 1)).card : ℝ) ≤ 216 * ((r : ℝ) + 1) ^ 3 := by
      refine hcardS.trans ?_
      norm_num
      nlinarith [hρ, pow_pos hρ 2, pow_pos hρ 3]
    calc ∑ m ∈ boxSV_vbF 4 (r + 1), F m
        ≤ ∑ _m ∈ boxSV_vbF 4 (r + 1), 2 / (c + b * ((r : ℝ) + 1) ^ 4) :=
          Finset.sum_le_sum hpt
      _ = ((boxSV_vbF 4 (r + 1)).card : ℝ) * (2 / (c + b * ((r : ℝ) + 1) ^ 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (216 * ((r : ℝ) + 1) ^ 3) * (2 / (c + b * ((r : ℝ) + 1) ^ 4)) :=
          mul_le_mul_of_nonneg_right hcard216 (by positivity)
      _ = 432 * (((r : ℝ) + 1) ^ 3 / (c + b * ((r : ℝ) + 1) ^ 4)) := by ring
  have hsum : ∑ m ∈ integerMomentumBoxWithoutZero 4 (2 ^ (k + 1)), F m ≤
      432 * (Real.log (1 + b * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 4 / c) / b) := by
    rw [itb_box_sum_eq_sum_shells]
    refine (Finset.sum_le_sum hshell).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (itb_sum_le_log _ hb hc) (by norm_num)
  -- Evaluate the constants: `N = 2 · 2^(k+1)`.
  have hN : N = 2 * ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [hNdef, isingDyadicSide]; push_cast; ring
  have harg : b * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 4 / c = 16 * beta ^ 2 * S ^ 2 := by
    have hM0 : ((2 ^ (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hbdef, hcdef, hN]
    field_simp
    ring
  have hconst : 432 * (Real.log (1 + 16 * beta ^ 2 * S ^ 2) / b) / N ^ 4 =
      (27 / 16) / beta ^ 2 * Real.log (1 + 16 * beta ^ 2 * S ^ 2) := by
    rw [hbdef]
    field_simp
    ring
  have hN4 : (0 : ℝ) < N ^ 4 := by positivity
  rw [harg] at hsum
  calc ∑ z : IsingDyadicTorus 4 k, (G z) ^ 2
      = (1 / N ^ 4) * (S ^ 2 + ∑ chi ∈ Finset.univ.erase (0 : AddChar (IsingDyadicTorus 4 k) ℂ),
          ‖finiteTorusFourierCoeff G chi‖ ^ 2) := by
        rw [hpars, hsplit, hzero, hcard]
    _ ≤ (1 / N ^ 4) * (S ^ 2 + 432 * (Real.log (1 + 16 * beta ^ 2 * S ^ 2) / b)) := by
        gcongr
        exact hbox.trans hsum
    _ = S ^ 2 / N ^ 4 + 432 * (Real.log (1 + 16 * beta ^ 2 * S ^ 2) / b) / N ^ 4 := by ring
    _ = S ^ 2 / (Fintype.card (IsingDyadicTorus 4 k) : ℝ) +
          (27 / 16) / beta ^ 2 * Real.log (1 + 16 * beta ^ 2 * S ^ 2) := by
        rw [hconst, hcard]

/-- `log(1 + 16 β² χ²) ≤ 2 (log(1 + 4β) + log(1 + χ))` for `0 ≤ β`, `0 ≤ χ`. -/
lemma itb_log_le_two_log_add {beta S : ℝ} (hbeta : 0 ≤ beta) (hS : 0 ≤ S) :
    Real.log (1 + 16 * beta ^ 2 * S ^ 2) ≤
      2 * (Real.log (1 + 4 * beta) + Real.log (1 + S)) := by
  have h1 : 0 < 1 + 16 * beta ^ 2 * S ^ 2 := by positivity
  have hle : 1 + 16 * beta ^ 2 * S ^ 2 ≤ ((1 + 4 * beta) * (1 + S)) ^ 2 := by
    nlinarith [mul_nonneg hbeta hS, mul_nonneg (mul_nonneg hbeta hS) hS,
      mul_nonneg (mul_nonneg hbeta hbeta) hS, mul_nonneg (mul_nonneg hbeta hS) hbeta]
  calc Real.log (1 + 16 * beta ^ 2 * S ^ 2)
      ≤ Real.log (((1 + 4 * beta) * (1 + S)) ^ 2) := Real.log_le_log h1 hle
    _ = 2 * (Real.log (1 + 4 * beta) + Real.log (1 + S)) := by
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)]
        push_cast; ring

/-- **The `A + K log(1 + χ_T)` form:** for every `0 < β` and every `k`,
`B_T ≤ χ_T² / |T| + (27 / 8) β⁻² log(1 + 4β) + (27 / 8) β⁻² log(1 + χ_T)`. -/
theorem isingTorus_bubble_cutoff_log_one_add_susc_dim_four {k : ℕ} {beta : ℝ}
    (hbeta : 0 < beta) :
    ∑ z : IsingDyadicTorus 4 k, (isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 ≤
      (∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 /
          (Fintype.card (IsingDyadicTorus 4 k) : ℝ) +
        (27 / 8) / beta ^ 2 * Real.log (1 + 4 * beta) +
        (27 / 8) / beta ^ 2 *
          Real.log (1 + ∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z)
    := by
  have hmain := isingTorus_bubble_cutoff_log_dim_four (k := k) hbeta
  have hS := isingTorus_susc_ge_one (d := 4) (k := k) hbeta.le
  have hlog := itb_log_le_two_log_add hbeta.le (by linarith : (0 : ℝ) ≤
    ∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z)
  have hK : (0 : ℝ) ≤ (27 / 16) / beta ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hlog hK
  have hc : ∀ u v : ℝ, (27 / 16) / beta ^ 2 * (2 * (u + v)) =
      (27 / 8) / beta ^ 2 * u + (27 / 8) / beta ^ 2 * v := fun u v => by ring
  rw [hc] at this
  linarith

/-- **Bounded zero mode:** if `χ_T² ≤ L |T|`, then
`B_T ≤ L + (27 / 8) β⁻² log(1 + 4β) + (27 / 8) β⁻² log(1 + χ_T)`. -/
theorem isingTorus_bubble_le_of_zeroMode_le {k : ℕ} {beta L : ℝ} (hbeta : 0 < beta)
    (hL : (∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 ≤
      L * (Fintype.card (IsingDyadicTorus 4 k) : ℝ)) :
    ∑ z : IsingDyadicTorus 4 k, (isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 ≤
      L + (27 / 8) / beta ^ 2 * Real.log (1 + 4 * beta) +
        (27 / 8) / beta ^ 2 *
          Real.log (1 + ∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z)
    := by
  have h := isingTorus_bubble_cutoff_log_one_add_susc_dim_four (k := k) hbeta
  have hcard : (0 : ℝ) < Fintype.card (IsingDyadicTorus 4 k) := by positivity
  have hz : (∑ z : IsingDyadicTorus 4 k, isingTorusTwoPoint (d := 4) (k := k) beta 0 z) ^ 2 /
      (Fintype.card (IsingDyadicTorus 4 k) : ℝ) ≤ L := by
    rwa [div_le_iff₀ hcard]
  linarith

end TorusBubbleLog

end Triviality
end Ising
end StatMech
