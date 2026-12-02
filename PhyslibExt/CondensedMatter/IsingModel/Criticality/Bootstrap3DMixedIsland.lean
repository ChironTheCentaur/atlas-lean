/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCorrelator

/-!
# 3D Mixed-Correlator Bootstrap: a Further Excluded Point `(Δ_σ, Δ_ε) = (3/5, 1)`

This module extends the five-equation `⟨σσσσ⟩`, `⟨σεσε⟩`, `⟨εεεε⟩` framework of
`Bootstrap3DMixedCorrelator` (derivative order `Λ = 3`) with a third exact rational dual
functional, `mixedIslAlpha`, and proves that no unitary mixed-correlator crossing solution with
gaps `Δ_{σ'}, Δ_{ε'} ≥ 3` exists at `(Δ_σ, Δ_ε) = (3/5, 1)` (`mixedIsl_excludes`).

## Contents

1. **Section A (`MixedOddSpinBothPairings`):** a second odd-block positivity criterion for odd
   spin. The functional of this module is negative on the lowest `Ψ₋` term of an odd-spin
   `ℤ₂`-odd block near the unitarity bound, so besides the `k = 1, 3` pairing of
   `MixedOddBlockData.pair_nonneg` the `k = 0, 2` terms (both `Ψ₋`) are paired as well, through
   the same block hypothesis `c₀ ≤ c₂` (`MixedOddBlockData.pair_nonneg_oddSpin`). The family
   reduction `mixedOdd_nonneg_of_families_both` uses it for the two odd-spin families and the
   criterion of `Bootstrap3DMixedCorrelator` for the three even-spin families.
2. **Section B (`MixedIslFunctional`):** the packet-P8 functional `mixedIslAlpha`, its exact
   identity value `2209 / 6250`, and the one-sided normalization ratio
   `(4 ρ(1/2))^{-2/5} ≥ 29/25`.
3. **Section C (`MixedIslContinuum`):** the 23 family conditions (exact `ℚ(√2)` polynomial
   identities, every coefficient of the twelve-digit lower bound nonnegative), and
   `mixedIsl_odd_nonneg`, `mixedIsl_even_nonneg`.
4. **Section D (`MixedIslIsolated`):** the isolated `σ`, `ε` step through
   `mixed_isolated_nonneg` with `κ = 29/25`, and the exclusion `mixedIsl_excludes`.

## Scope note

Everything here is conditional on the block-data hypotheses of `Bootstrap3DMixedCorrelator`:
the Casimir relations are derived from Casimir equations stated as hypotheses, and the odd-block
pairing inequalities `c₀ ≤ c₂`, `c₁ ≤ c₃` are fields of `MixedOddBlockData` (checked numerically,
not proved). This module uses `c₀ ≤ c₂` for odd spins as well as even ones; the numerical check
quoted in `MixedOddBlockData` covers all spins `ℓ ≤ 24`. Nothing here derives conformal
invariance or the scaling limit of the lattice `ℤ³` Ising model.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. Odd Spin: Pairing Both `k = 0, 2` and `k = 1, 3` -/

section MixedOddSpinBothPairings

/-- Radial conditions for an odd-spin `ℤ₂`-odd block at Casimir `C` and dimension `D`: every
`Ψ₋(D + 2 + t)` and `Ψ₊(D + 2 + t)` is nonnegative, and both lowest pairs
`Ψ₊(D + 1) + ρ(1/2)² Ψ₊(D + 3)` and `Ψ₋(D) + ρ(1/2)² Ψ₋(D + 2)` are nonnegative. -/
def MixedOddRadialCondBoth (α : MixedVec) (ds de C D : ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi α ds de C (-1) (D + 2 + t)) ∧
  (∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi α ds de C 1 (D + 2 + t)) ∧
  0 ≤ oddPsi α ds de C 1 (D + 1) + rhoCoord (1 / 2) ^ 2 * oddPsi α ds de C 1 (D + 1 + 2) ∧
  0 ≤ oddPsi α ds de C (-1) D + rhoCoord (1 / 2) ^ 2 * oddPsi α ds de C (-1) (D + 2)

theorem MixedOddRadialCondBoth.of_endpoints {α : MixedVec} {ds de Clo Chi C D : ℝ}
    (hlo : Clo ≤ C) (hhi : C ≤ Chi) (h1 : MixedOddRadialCondBoth α ds de Clo D)
    (h2 : MixedOddRadialCondBoth α ds de Chi D) : MixedOddRadialCondBoth α ds de C D := by
  have aff := oddPsi_affine α ds de
  refine ⟨fun t ht => nonneg_of_affine (f := fun C' => oddPsi α ds de C' (-1) (D + 2 + t))
      (fun C' => aff _ _ C') hlo hhi (h1.1 t ht) (h2.1 t ht),
    fun t ht => nonneg_of_affine (f := fun C' => oddPsi α ds de C' 1 (D + 2 + t))
      (fun C' => aff _ _ C') hlo hhi (h1.2.1 t ht) (h2.2.1 t ht), ?_, ?_⟩
  · refine nonneg_of_affine (f := fun C' => oddPsi α ds de C' 1 (D + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi α ds de C' 1 (D + 1 + 2)) (fun C' => ?_) hlo hhi
      h1.2.2.1 h2.2.2.1
    rw [aff 1 (D + 1) C', aff 1 (D + 1 + 2) C']
    ring
  · refine nonneg_of_affine (f := fun C' => oddPsi α ds de C' (-1) D +
      rhoCoord (1 / 2) ^ 2 * oddPsi α ds de C' (-1) (D + 2)) (fun C' => ?_) hlo hhi
      h1.2.2.2 h2.2.2.2
    rw [aff (-1) D C', aff (-1) (D + 2) C']
    ring

/-- **Odd-spin positivity criterion with both pairings.** For odd `ℓ`, the `k = 0, 2` terms (sign
`-1`) are paired through `c₀ ≤ c₂` and the `k = 1, 3` terms (sign `+1`) through `c₁ ≤ c₃`; every
term with `k ≥ 4` is termwise nonnegative. -/
theorem MixedOddBlockData.pair_nonneg_oddSpin {ds de Δ : ℝ} {ℓ : ℕ}
    (B : MixedOddBlockData ds de Δ ℓ) (α : MixedVec) (hℓ : Odd ℓ)
    (h : MixedOddRadialCondBoth α ds de (casimir3d Δ ℓ) Δ) : 0 ≤ mixedPair α B.vec := by
  obtain ⟨hminus, hplus, hpairP, hpairM⟩ := h
  set C := casimir3d Δ ℓ
  set f : ℕ → ℝ := fun k => B.c k * radialPow (Δ + k) 0 *
    oddPsi α ds de C ((-1) ^ (ℓ + k)) (Δ + k) with hf
  obtain ⟨hsf, heq⟩ := mixedPair_tsum α (fun k => B.c k * radialPow (Δ + k) 0)
    (fun k => oddTermVec ds de C ((-1) ^ (ℓ + k)) (Δ + k)) B.hsumm
  have hvec : mixedPair α B.vec = ∑' k, f k := heq
  rw [hvec]
  have hsplit := (show Summable f from hsf).sum_add_tsum_nat_add 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplit
  -- every term with `k ≥ 2` is nonnegative
  have hterm : ∀ k : ℕ, 2 ≤ k → 0 ≤ f k := by
    intro k hk
    have hr := radialPow_zero_pos (Δ + k)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rcases neg_one_pow_eq_or ℝ (ℓ + k) with hs | hs
    · have := hplus (k - 2) (by linarith)
      rw [show Δ + 2 + ((k : ℝ) - 2) = Δ + k by ring] at this
      simp only [hf, hs]
      exact mul_nonneg (mul_nonneg (B.hc_nonneg k) hr.le) this
    · have := hminus (k - 2) (by linarith)
      rw [show Δ + 2 + ((k : ℝ) - 2) = Δ + k by ring] at this
      simp only [hf, hs]
      exact mul_nonneg (mul_nonneg (B.hc_nonneg k) hr.le) this
  have htail : 0 ≤ ∑' k, f (k + 4) := tsum_nonneg fun k => hterm (k + 4) (by omega)
  have hr2 : ∀ q : ℝ, radialPow (q + 2) 0 = radialPow q 0 * rhoCoord (1 / 2) ^ 2 :=
    radialPow_add_two_zero
  have hs0 : (-1 : ℝ) ^ ℓ = -1 := hℓ.neg_one_pow
  have hs2 : (-1 : ℝ) ^ (ℓ + 2) = -1 := (hℓ.add_even (by decide : Even 2)).neg_one_pow
  have hs1 : (-1 : ℝ) ^ (ℓ + 1) = 1 := (hℓ.add_odd odd_one).neg_one_pow
  have hs3 : (-1 : ℝ) ^ (ℓ + 3) = 1 := (hℓ.add_odd (by decide : Odd 3)).neg_one_pow
  have h02 : 0 ≤ f 0 + f 2 := by
    simp only [hf, add_zero, hs0, hs2, Nat.cast_zero, Nat.cast_ofNat]
    rw [hr2 Δ]
    have hr := radialPow_zero_pos Δ
    have hp2 : 0 ≤ oddPsi α ds de C (-1) (Δ + 2) := by simpa using hminus 0 le_rfl
    have e1 : 0 ≤ B.c 0 * radialPow Δ 0 * (oddPsi α ds de C (-1) Δ +
        rhoCoord (1 / 2) ^ 2 * oddPsi α ds de C (-1) (Δ + 2)) :=
      mul_nonneg (mul_nonneg B.hc0_pos.le hr.le) hpairM
    have e2 : 0 ≤ (B.c 2 - B.c 0) * (radialPow Δ 0 * rhoCoord (1 / 2) ^ 2) *
        oddPsi α ds de C (-1) (Δ + 2) :=
      mul_nonneg (mul_nonneg (by linarith [B.hc02]) (mul_nonneg hr.le (sq_nonneg _))) hp2
    nlinarith [e1, e2]
  have h13 : 0 ≤ f 1 + f 3 := by
    simp only [hf, hs1, hs3, Nat.cast_one, Nat.cast_ofNat]
    rw [show Δ + 3 = (Δ + 1) + 2 by ring, hr2 (Δ + 1)]
    have hr := radialPow_zero_pos (Δ + 1)
    have hp3 : 0 ≤ oddPsi α ds de C 1 (Δ + 1 + 2) := by
      have := hplus 1 zero_le_one
      rwa [show Δ + 2 + 1 = Δ + 1 + 2 by ring] at this
    have e1 : 0 ≤ B.c 1 * radialPow (Δ + 1) 0 * (oddPsi α ds de C 1 (Δ + 1) +
        rhoCoord (1 / 2) ^ 2 * oddPsi α ds de C 1 (Δ + 1 + 2)) :=
      mul_nonneg (mul_nonneg (B.hc_nonneg 1) hr.le) hpairP
    have e2 : 0 ≤ (B.c 3 - B.c 1) * (radialPow (Δ + 1) 0 * rhoCoord (1 / 2) ^ 2) *
        oddPsi α ds de C 1 (Δ + 1 + 2) :=
      mul_nonneg (mul_nonneg (by linarith [B.hc13]) (mul_nonneg hr.le (sq_nonneg _))) hp3
    nlinarith [e1, e2]
  linarith

/-- **Odd continuum reduction, both odd-spin pairings.** As `mixedOdd_nonneg_of_families`, but
the two odd-spin families (`Δ = 2 + x` at the Casimir endpoints) carry the conditions
`MixedOddRadialCondBoth`. -/
theorem mixedOdd_nonneg_of_families_both (α : MixedVec) (ds de : ℝ)
    (hS : ∀ x : ℝ, 0 ≤ x → MixedOddRadialCond α ds de ((3 + x) * x) (3 + x) 0)
    (hElo : ∀ x : ℝ, 0 ≤ x → MixedOddRadialCond α ds de (6 + 3 * x + x ^ 2) (3 + x) 0)
    (hEhi : ∀ x : ℝ, 0 ≤ x → MixedOddRadialCond α ds de (6 + 8 * x + 2 * x ^ 2) (3 + x) 0)
    (hOlo : ∀ x : ℝ, 0 ≤ x → MixedOddRadialCondBoth α ds de (x + x ^ 2) (2 + x))
    (hOhi : ∀ x : ℝ, 0 ≤ x → MixedOddRadialCondBoth α ds de (4 * x + 2 * x ^ 2) (2 + x))
    {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData ds de Δ ℓ) (hgap : ℓ = 0 → 3 ≤ Δ) :
    0 ≤ mixedPair α B.vec := by
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  rcases Nat.even_or_odd ℓ with hℓ | hℓ
  · refine B.pair_nonneg_of_radial α ⟨fun _ => rfl, fun h => absurd hℓ h⟩ ?_
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · subst h0
      have hΔ := hgap rfl
      obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ Δ = 3 + x := ⟨Δ - 3, by linarith, by ring⟩
      have hC : casimir3d (3 + x) 0 = (3 + x) * x := by unfold casimir3d; push_cast; ring
      rw [hC]; exact hS x hx
    · have hl2 : (2 : ℝ) ≤ ℓ := by
        obtain ⟨m, hm⟩ := hℓ
        have : 2 ≤ ℓ := by omega
        exact_mod_cast this
      have hΔ : (ℓ : ℝ) + 1 < Δ := by
        rcases B.hunit with ⟨h, _⟩ | ⟨_, h⟩
        · omega
        · exact h
      obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ Δ = 3 + x := ⟨Δ - 3, by linarith, by ring⟩
      have hC : casimir3d (3 + x) ℓ = (3 + x) * x + (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
        unfold casimir3d; ring
      refine MixedOddRadialCond.of_endpoints ?_ ?_ (hElo x hx) (hEhi x hx)
      · rw [hC]; nlinarith
      · rw [hC]; nlinarith
  · refine B.pair_nonneg_oddSpin α hℓ ?_
    have hl1 : (1 : ℝ) ≤ ℓ := by
      obtain ⟨m, hm⟩ := hℓ
      have : 1 ≤ ℓ := by omega
      exact_mod_cast this
    have hΔ : (ℓ : ℝ) + 1 < Δ := by
      rcases B.hunit with ⟨h, _⟩ | ⟨_, h⟩
      · subst h; norm_num at hl1
      · exact h
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ Δ = 2 + x := ⟨Δ - 2, by linarith, by ring⟩
    have hC : casimir3d (2 + x) ℓ = x ^ 2 + x - 2 + (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
      unfold casimir3d; ring
    refine MixedOddRadialCondBoth.of_endpoints ?_ ?_ (hOlo x hx) (hOhi x hx)
    · rw [hC]; nlinarith
    · rw [hC]; nlinarith

end MixedOddSpinBothPairings

/-! ## B. The Packet-P8 Functional at `(Δ_σ, Δ_ε) = (3/5, 1)` -/

section MixedIslFunctional

/-- Packet-P8 certificate (`Δ_σ = 3/5`, `Δ_ε = 1`). -/
def mixedIslAlpha : MixedVec
  | ⟨0, _⟩ => ![-10, 59 / 50, 1 / 25]
  | ⟨1, _⟩ => ![74 / 25, 3 / 20, 1 / 100]
  | ⟨2, _⟩ => ![4, 7 / 10, 0]
  | ⟨3, _⟩ => ![109 / 25, 73 / 100, 1 / 50]
  | ⟨4, _⟩ => ![-43 / 50, -1 / 20, 7 / 100]

/-- Exact identity value: `α · V_id = 2209 / 6250 > 0`. -/
theorem mixedIslAlpha_identity :
    mixedPair mixedIslAlpha (mixedIdentityVec (3 / 5) 1) = 2209 / 6250 := by
  simp only [mixedPair, Fin.sum_univ_five, Fin.sum_univ_three, mixedIslAlpha,
    mixedIdentityVec, identity3dCrossingVec_0, identity3dCrossingVec_1,
    identity3dCrossingVec_2, identityEvenVec_0, identityEvenVec_1, identityEvenVec_2]
  norm_num

theorem mixedIslAlpha_identity_pos : 0 < mixedPair mixedIslAlpha (mixedIdentityVec (3 / 5) 1) := by
  rw [mixedIslAlpha_identity]; norm_num

/-- One-sided isolated-block ratio at `Δ_ε - Δ_σ = 2/5`: `(4 ρ(1/2))^{-2/5} ≥ 29/25`, via
`(6863/10000)² < (25/29)⁵`. -/
theorem four_rhoCoord_half_rpow_neg_two_fifths_ge :
    (29 : ℝ) / 25 ≤ (4 * rhoCoord (1 / 2)) ^ (-(2 / 5 : ℝ)) := by
  set q := 4 * rhoCoord (1 / 2) with hq
  have hq0 : 0 < q := four_rhoCoord_half_pos
  have hq1 : q < 6863 / 10000 := four_rhoCoord_half_lt
  have hpow_pos : 0 < q ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have h5 : (q ^ (2 / 5 : ℝ)) ^ (5 : ℕ) = q ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hq2 : q ^ (2 : ℕ) < ((25 : ℝ) / 29) ^ (5 : ℕ) := by
    calc q ^ (2 : ℕ) < ((6863 : ℝ) / 10000) ^ (2 : ℕ) := by gcongr
      _ < ((25 : ℝ) / 29) ^ (5 : ℕ) := by norm_num
  have hle : q ^ (2 / 5 : ℝ) ≤ 25 / 29 := by
    by_contra hcon
    push Not at hcon
    have : ((25 : ℝ) / 29) ^ (5 : ℕ) < (q ^ (2 / 5 : ℝ)) ^ (5 : ℕ) := by gcongr
    linarith
  rw [Real.rpow_neg hq0.le, le_inv_comm₀ (by norm_num) hpow_pos]
  calc q ^ (2 / 5 : ℝ) ≤ 25 / 29 := hle
    _ = (29 / 25 : ℝ)⁻¹ := by norm_num

end MixedIslFunctional

/-! ## C. Continuum Positivity at `(Δ_σ, Δ_ε) = (3/5, 1)`

Each condition is an exact identity `Ψ = A + √2 (B⁺ - B⁻)` in `ℚ(√2)[x, t]` (checked by `ring`
after `√2² = 2`), followed by the twelve-digit `√2` lower bound, whose polynomial has only
nonnegative coefficients. -/

section MixedIslContinuum

theorem mixedIsl_OS_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 ((3 + x) * x) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 ((3 + x) * x) (-1) (3 + x + t) =
      ((-15043 / 1250 : ℝ) + (-1287 / 125 : ℝ) * x + (-1026 / 125 : ℝ) * t +
      (-258 / 125 : ℝ) * x ^ 2 + (-342 / 125 : ℝ) * x * t + (-171 / 125 : ℝ) * t ^ 2) +
      √2 * (((25191 / 2500 : ℝ) + (26397 / 2500 : ℝ) * x + (22797 / 2500 : ℝ) * t +
        (96 / 25 : ℝ) * x ^ 2 + (156 / 25 : ℝ) * x * t + (72 / 25 : ℝ) * t ^ 2 +
        (12 / 25 : ℝ) * x ^ 3 + (28 / 25 : ℝ) * x ^ 2 * t + (24 / 25 : ℝ) * x * t ^ 2 +
        (8 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((553945384966267 / 250000000000000 : ℝ) + (1159099540588089 / 250000000000000 : ℝ) * x +
      (1171982658134889 / 250000000000000 : ℝ) * t + (263014068711 / 78125000000 : ℝ) * x ^ 2 +
      (3805432893243 / 625000000000 : ℝ) * x * t + (845292206133 / 312500000000 : ℝ) * t ^ 2 +
      (424264068711 / 625000000000 : ℝ) * x ^ 3 + (989949493659 / 625000000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 312500000000 : ℝ) * x * t ^ 2 + (141421356237 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OS_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 ((3 + x) * x) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 ((3 + x) * x) 1 (3 + x + 2 + t) =
      ((-4479027 / 1250 : ℝ) + (-178371 / 125 : ℝ) * x + (-35622 / 25 : ℝ) * t +
      (-17898 / 125 : ℝ) * x ^ 2 + (-35622 / 125 : ℝ) * x * t + (-17811 / 125 : ℝ) * t ^ 2) +
      √2 * (((1658037 / 500 : ℝ) + (4504037 / 2500 : ℝ) * x + (4498037 / 2500 : ℝ) * t +
        (8552 / 25 : ℝ) * x ^ 2 + (17052 / 25 : ℝ) * x * t + (1704 / 5 : ℝ) * t ^ 2 +
        (572 / 25 : ℝ) * x ^ 3 + (1708 / 25 : ℝ) * x ^ 2 * t + (1704 / 25 : ℝ) * x * t ^ 2 +
        (568 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((55320761231126769 / 50000000000000 : ℝ) +
      (280225021081628769 / 250000000000000 : ℝ) * x +
      (279898492944206769 / 250000000000000 : ℝ) * t +
      (106434429817353 / 312500000000 : ℝ) * x ^ 2 +
      (424769241638331 / 625000000000 : ℝ) * x * t + (21217248878481 / 62500000000 : ℝ) * t ^ 2 +
      (20223253941891 / 625000000000 : ℝ) * x ^ 3 +
      (60386919113199 / 625000000000 : ℝ) * x ^ 2 * t +
      (30122748878481 / 312500000000 : ℝ) * x * t ^ 2 +
      (10040916292827 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OS_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 ((3 + x) * x) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedIslAlpha (3 / 5) 1 ((3 + x) * x) 1 (3 + x + 0 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedIslAlpha (3 / 5) 1 ((3 + x) * x) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 ((3 + x) * x) 1 (3 + x + 0 + 2) =
      ((-88627473 / 625 : ℝ) + (-42721392 / 625 : ℝ) * x + (-1348404 / 125 : ℝ) * x ^ 2 +
      (-13728 / 25 : ℝ) * x ^ 3) +
      √2 * (((62669376 / 625 : ℝ) + (60576453 / 1250 : ℝ) * x + (967376 / 125 : ℝ) * x ^ 2 +
        (10296 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4974111 / 125 : ℝ) + (-13512111 / 625 : ℝ) * x + (-102624 / 25 : ℝ) *
        x ^ 2 +
      (-6864 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((638256976533 / 976562500000 : ℝ) + (22525739286887361 / 125000000000000 : ℝ) * x +
      (122951619445257 / 781250000000 : ℝ) * x ^ 2 + (10409285477019 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OElo_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) (-1) (3 + x + t) =
      ((-20263 / 1250 : ℝ) + (-1287 / 125 : ℝ) * x + (-1026 / 125 : ℝ) * t +
      (-258 / 125 : ℝ) * x ^ 2 + (-342 / 125 : ℝ) * x * t + (-171 / 125 : ℝ) * t ^ 2) +
      √2 * (((32391 / 2500 : ℝ) + (28797 / 2500 : ℝ) * x + (25197 / 2500 : ℝ) * t +
        (96 / 25 : ℝ) * x ^ 2 + (156 / 25 : ℝ) * x * t + (72 / 25 : ℝ) * t ^ 2 +
        (12 / 25 : ℝ) * x ^ 3 + (28 / 25 : ℝ) * x ^ 2 * t + (24 / 25 : ℝ) * x * t ^ 2 +
        (8 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((528179149872667 / 250000000000000 : ℝ) + (1498510795556889 / 250000000000000 : ℝ) * x +
      (1511393913103689 / 250000000000000 : ℝ) * t + (263014068711 / 78125000000 : ℝ) * x ^ 2 +
      (3805432893243 / 625000000000 : ℝ) * x * t + (845292206133 / 312500000000 : ℝ) * t ^ 2 +
      (424264068711 / 625000000000 : ℝ) * x ^ 3 + (989949493659 / 625000000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 312500000000 : ℝ) * x * t ^ 2 + (141421356237 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OElo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 2 + t) =
      ((-4484247 / 1250 : ℝ) + (-178371 / 125 : ℝ) * x + (-35622 / 25 : ℝ) * t +
      (-17898 / 125 : ℝ) * x ^ 2 + (-35622 / 125 : ℝ) * x * t + (-17811 / 125 : ℝ) * t ^ 2) +
      √2 * (((1660437 / 500 : ℝ) + (4506437 / 2500 : ℝ) * x + (4500437 / 2500 : ℝ) * t +
        (8552 / 25 : ℝ) * x ^ 2 + (17052 / 25 : ℝ) * x * t + (1704 / 5 : ℝ) * t ^ 2 +
        (572 / 25 : ℝ) * x ^ 3 + (1708 / 25 : ℝ) * x ^ 2 * t + (1704 / 25 : ℝ) * x * t ^ 2 +
        (568 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((55451372486095569 / 50000000000000 : ℝ) +
      (280564432336597569 / 250000000000000 : ℝ) * x +
      (280237904199175569 / 250000000000000 : ℝ) * t +
      (106434429817353 / 312500000000 : ℝ) * x ^ 2 +
      (424769241638331 / 625000000000 : ℝ) * x * t + (21217248878481 / 62500000000 : ℝ) * t ^ 2 +
      (20223253941891 / 625000000000 : ℝ) * x ^ 3 +
      (60386919113199 / 625000000000 : ℝ) * x ^ 2 * t +
      (30122748878481 / 312500000000 : ℝ) * x * t ^ 2 +
      (10040916292827 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OElo_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0 + 2)
          := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) 1 (3 + x + 0 + 2) =
      ((-88746453 / 625 : ℝ) + (-42735792 / 625 : ℝ) * x + (-1348404 / 125 : ℝ) * x ^ 2 +
      (-13728 / 25 : ℝ) * x ^ 3) +
      √2 * (((62753496 / 625 : ℝ) + (60598053 / 1250 : ℝ) * x + (967376 / 125 : ℝ) * x ^ 2 +
        (10296 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4981311 / 125 : ℝ) + (-13519311 / 625 : ℝ) * x + (-102624 / 25 : ℝ) *
        x ^ 2 +
      (-6864 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4901616644319 / 7812500000000 : ℝ) + (22700440581606561 / 125000000000000 : ℝ) * x +
      (122951619445257 / 781250000000 : ℝ) * x ^ 2 + (10409285477019 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OEhi_O1 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) (-1) (3 + x + t) =
      ((-20263 / 1250 : ℝ) + (-1722 / 125 : ℝ) * x + (-1026 / 125 : ℝ) * t +
      (-69 / 25 : ℝ) * x ^ 2 + (-342 / 125 : ℝ) * x * t + (-171 / 125 : ℝ) * t ^ 2) +
      √2 * (((32391 / 2500 : ℝ) + (34797 / 2500 : ℝ) * x + (25197 / 2500 : ℝ) * t +
        (128 / 25 : ℝ) * x ^ 2 + (176 / 25 : ℝ) * x * t + (72 / 25 : ℝ) * t ^ 2 +
        (16 / 25 : ℝ) * x ^ 3 + (32 / 25 : ℝ) * x ^ 2 * t + (24 / 25 : ℝ) * x * t ^ 2 +
        (8 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((528179149872667 / 250000000000000 : ℝ) + (1477038932978889 / 250000000000000 : ℝ) * x +
      (1511393913103689 / 250000000000000 : ℝ) * t + (87515106237 / 19531250000 : ℝ) * x ^ 2 +
      (1128134918607 / 156250000000 : ℝ) * x * t + (845292206133 / 312500000000 : ℝ) * t ^ 2 +
      (141421356237 / 156250000000 : ℝ) * x ^ 3 + (141421356237 / 78125000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 312500000000 : ℝ) * x * t ^ 2 + (141421356237 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OEhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 2 + t) =
      ((-4484247 / 1250 : ℝ) + (-178806 / 125 : ℝ) * x + (-35622 / 25 : ℝ) * t +
      (-3597 / 25 : ℝ) * x ^ 2 + (-35622 / 125 : ℝ) * x * t + (-17811 / 125 : ℝ) * t ^ 2) +
      √2 * (((1660437 / 500 : ℝ) + (4516437 / 2500 : ℝ) * x + (4500437 / 2500 : ℝ) * t +
        (8592 / 25 : ℝ) * x ^ 2 + (17072 / 25 : ℝ) * x * t + (1704 / 5 : ℝ) * t ^ 2 +
        (576 / 25 : ℝ) * x ^ 3 + (1712 / 25 : ℝ) * x ^ 2 * t + (1704 / 25 : ℝ) * x * t ^ 2 +
        (568 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((55451372486095569 / 50000000000000 : ℝ) +
      (281108645898967569 / 250000000000000 : ℝ) * x +
      (280237904199175569 / 250000000000000 : ℝ) * t +
      (53462018299269 / 156250000000 : ℝ) * x ^ 2 +
      (106369087104879 / 156250000000 : ℝ) * x * t + (21217248878481 / 62500000000 : ℝ) * t ^ 2 +
      (1272792206133 / 39062500000 : ℝ) * x ^ 3 +
      (15132085117359 / 156250000000 : ℝ) * x ^ 2 * t +
      (30122748878481 / 312500000000 : ℝ) * x * t ^ 2 +
      (10040916292827 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OEhi_O2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0
          + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0) +
      (17 - 12 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) 1 (3 + x + 0 + 2) =
      ((-88746453 / 625 : ℝ) + (-42834942 / 625 : ℝ) * x + (-270954 / 25 : ℝ) * x ^ 2 +
      (-13824 / 25 : ℝ) * x ^ 3) +
      √2 * (((62753496 / 625 : ℝ) + (60738253 / 1250 : ℝ) * x + (194396 / 25 : ℝ) * x ^ 2 +
        (10368 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4981311 / 125 : ℝ) + (-13549311 / 625 : ℝ) * x + (-103104 / 25 : ℝ) *
        x ^ 2 +
      (-6912 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((4901616644319 / 7812500000000 : ℝ) + (22697714726033961 / 125000000000000 : ℝ) * x +
      (99086491761963 / 625000000000 : ℝ) * x ^ 2 + (655129855197 / 19531250000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OOlo_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (x + x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (x + x ^ 2) (-1) (2 + x + 2 + t) =
      ((-27013 / 1250 : ℝ) + (-291 / 25 : ℝ) * x + (-1368 / 125 : ℝ) * t +
      (-258 / 125 : ℝ) * x ^ 2 + (-342 / 125 : ℝ) * x * t + (-171 / 125 : ℝ) * t ^ 2) +
      √2 * (((13997 / 625 : ℝ) + (41197 / 2500 : ℝ) * x + (39597 / 2500 : ℝ) * t +
        (116 / 25 : ℝ) * x ^ 2 + (196 / 25 : ℝ) * x * t + (96 / 25 : ℝ) * t ^ 2 +
        (12 / 25 : ℝ) * x ^ 3 + (28 / 25 : ℝ) * x ^ 2 * t + (24 / 25 : ℝ) * x * t ^ 2 +
        (8 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((628824723249289 / 62500000000000 : ℝ) + (2916135612895689 / 250000000000000 : ℝ) * x +
      (2863861442916489 / 250000000000000 : ℝ) * t + (2811219330873 / 625000000000 : ℝ) * x ^ 2 +
      (5219646455613 / 625000000000 : ℝ) * x * t + (317389068711 / 78125000000 : ℝ) * t ^ 2 +
      (424264068711 / 625000000000 : ℝ) * x ^ 3 + (989949493659 / 625000000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 312500000000 : ℝ) * x * t ^ 2 + (141421356237 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OOlo_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (x + x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (x + x ^ 2) 1 (2 + x + 2 + t) =
      ((-2876037 / 1250 : ℝ) + (-5703 / 5 : ℝ) * x + (-142488 / 125 : ℝ) * t +
      (-17898 / 125 : ℝ) * x ^ 2 + (-35622 / 125 : ℝ) * x * t + (-17811 / 125 : ℝ) * t ^ 2) +
      √2 * (((1146837 / 625 : ℝ) + (2966037 / 2500 : ℝ) * x + (2964437 / 2500 : ℝ) * t +
        (6836 / 25 : ℝ) * x ^ 2 + (13636 / 25 : ℝ) * x * t + (6816 / 25 : ℝ) * t ^ 2 +
        (572 / 25 : ℝ) * x ^ 3 + (1708 / 25 : ℝ) * x ^ 2 * t + (1704 / 25 : ℝ) * x * t ^ 2 +
        (568 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((18385393922772369 / 62500000000000 : ℝ) +
      (134310975189122769 / 250000000000000 : ℝ) * x +
      (134258701019143569 / 250000000000000 : ℝ) * t +
      (152199097809033 / 625000000000 : ℝ) * x ^ 2 +
      (303995403411933 / 625000000000 : ℝ) * x * t + (18990873878481 / 78125000000 : ℝ) * t ^ 2 +
      (20223253941891 / 625000000000 : ℝ) * x ^ 3 +
      (60386919113199 / 625000000000 : ℝ) * x ^ 2 * t +
      (30122748878481 / 312500000000 : ℝ) * x * t ^ 2 +
      (10040916292827 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OOlo_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (x + x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedIslAlpha (3 / 5) 1 (x + x ^ 2) 1 (2 + x + 1 + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (x + x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (x + x ^ 2) 1 (2 + x + 1 + 2) =
      ((-88627473 / 625 : ℝ) + (-42681732 / 625 : ℝ) * x + (-1347444 / 125 : ℝ) * x ^ 2 +
      (-13728 / 25 : ℝ) * x ^ 3) +
      √2 * (((62669376 / 625 : ℝ) + (60520373 / 1250 : ℝ) * x + (966656 / 125 : ℝ) * x ^ 2 +
        (10296 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4974111 / 125 : ℝ) + (-13500111 / 625 : ℝ) * x + (-102528 / 25 : ℝ) *
        x ^ 2 +
      (-6864 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((638256976533 / 976562500000 : ℝ) + (22526829629116401 / 125000000000000 : ℝ) * x +
      (957716081364 / 6103515625 : ℝ) * x ^ 2 + (10409285477019 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OOlo_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (x + x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedIslAlpha (3 / 5) 1 (x + x ^ 2) (-1) (2 + x + 2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (x + x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (x + x ^ 2) (-1) (2 + x + 2) =
      ((-113757 / 125 : ℝ) + (-374712 / 625 : ℝ) * x + (-18564 / 125 : ℝ) * x ^ 2 +
      (-288 / 25 : ℝ) * x ^ 3) +
      √2 * (((804451 / 1250 : ℝ) + (530573 / 1250 : ℝ) * x + (13256 / 125 : ℝ) * x ^ 2 +
        (216 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-167964 / 625 : ℝ) + (-123591 / 625 : ℝ) * x + (-1392 / 25 : ℝ) * x ^ 2 +
      (-144 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((9551446210887 / 125000000000000 : ℝ) + (91953242733801 / 125000000000000 : ℝ) * x +
      (2285187284709 / 1562500000000 : ℝ) * x ^ 2 + (218376618399 / 312500000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OOhi_O6 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x + 2 + t) =
      ((-27013 / 1250 : ℝ) + (-1716 / 125 : ℝ) * x + (-1368 / 125 : ℝ) * t +
      (-69 / 25 : ℝ) * x ^ 2 + (-342 / 125 : ℝ) * x * t + (-171 / 125 : ℝ) * t ^ 2) +
      √2 * (((13997 / 625 : ℝ) + (45997 / 2500 : ℝ) * x + (39597 / 2500 : ℝ) * t +
        (144 / 25 : ℝ) * x ^ 2 + (208 / 25 : ℝ) * x * t + (96 / 25 : ℝ) * t ^ 2 +
        (16 / 25 : ℝ) * x ^ 3 + (32 / 25 : ℝ) * x ^ 2 * t + (24 / 25 : ℝ) * x * t ^ 2 +
        (8 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((628824723249289 / 62500000000000 : ℝ) + (3072958122833289 / 250000000000000 : ℝ) * x +
      (2863861442916489 / 250000000000000 : ℝ) * t + (841542206133 / 156250000000 : ℝ) * x ^ 2 +
      (1410977631081 / 156250000000 : ℝ) * x * t + (317389068711 / 78125000000 : ℝ) * t ^ 2 +
      (141421356237 / 156250000000 : ℝ) * x ^ 3 + (141421356237 / 78125000000 : ℝ) * x ^ 2 * t +
      (424264068711 / 312500000000 : ℝ) * x * t ^ 2 + (141421356237 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OOhi_O4 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 2 + t) =
      ((-2876037 / 1250 : ℝ) + (-142836 / 125 : ℝ) * x + (-142488 / 125 : ℝ) * t +
      (-3597 / 25 : ℝ) * x ^ 2 + (-35622 / 125 : ℝ) * x * t + (-17811 / 125 : ℝ) * t ^ 2) +
      √2 * (((1146837 / 625 : ℝ) + (2970837 / 2500 : ℝ) * x + (2964437 / 2500 : ℝ) * t +
        (6864 / 25 : ℝ) * x ^ 2 + (13648 / 25 : ℝ) * x * t + (6816 / 25 : ℝ) * t ^ 2 +
        (576 / 25 : ℝ) * x ^ 3 + (1712 / 25 : ℝ) * x ^ 2 * t + (1704 / 25 : ℝ) * x * t ^ 2 +
        (568 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((18385393922772369 / 62500000000000 : ℝ) +
      (134467797699060369 / 250000000000000 : ℝ) * x +
      (134258701019143569 / 250000000000000 : ℝ) * t +
      (38188511825673 / 156250000000 : ℝ) * x ^ 2 + (76104916870161 / 156250000000 : ℝ) * x * t +
      (18990873878481 / 78125000000 : ℝ) * t ^ 2 + (1272792206133 / 39062500000 : ℝ) * x ^ 3 +
      (15132085117359 / 156250000000 : ℝ) * x ^ 2 * t +
      (30122748878481 / 312500000000 : ℝ) * x * t ^ 2 +
      (10040916292827 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OOhi_O3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedIslAlpha (3 / 5) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1 + 2)
          := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1) +
      (17 - 12 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (4 * x + 2 * x ^ 2) 1 (2 + x + 1 + 2) =
      ((-88627473 / 625 : ℝ) + (-42741222 / 625 : ℝ) * x + (-54114 / 5 : ℝ) * x ^ 2 +
      (-13824 / 25 : ℝ) * x ^ 3) +
      √2 * (((62669376 / 625 : ℝ) + (60604493 / 1250 : ℝ) * x + (194108 / 25 : ℝ) * x ^ 2 +
        (10368 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-4974111 / 125 : ℝ) + (-13518111 / 625 : ℝ) * x + (-102912 / 25 : ℝ) *
        x ^ 2 +
      (-6912 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((638256976533 / 976562500000 : ℝ) + (22525194115772841 / 125000000000000 : ℝ) * x +
      (98504154112899 / 625000000000 : ℝ) * x ^ 2 + (655129855197 / 19531250000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_OOhi_O5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      rhoCoord (1 / 2) ^ 2 * oddPsi mixedIslAlpha (3 / 5) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x + 2)
          := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [rhoCoord_half_sq_eq]
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x) +
      (17 - 12 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (4 * x + 2 * x ^ 2) (-1) (2 + x + 2) =
      ((-113757 / 125 : ℝ) + (-427002 / 625 : ℝ) * x + (-4698 / 25 : ℝ) * x ^ 2 +
      (-384 / 25 : ℝ) * x ^ 3) +
      √2 * (((804451 / 1250 : ℝ) + (603893 / 1250 : ℝ) * x + (3356 / 25 : ℝ) * x ^ 2 +
        (288 / 25 : ℝ) * x ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-167964 / 625 : ℝ) + (-137991 / 625 : ℝ) * x + (-1728 / 25 : ℝ) * x ^ 2 +
      (-192 / 25 : ℝ) * x ^ 3)) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((9551446210887 / 125000000000000 : ℝ) + (2967082030641 / 125000000000000 : ℝ) * x +
      (1202517882843 / 625000000000 : ℝ) * x ^ 2 + (72792206133 / 78125000000 : ℝ) * x ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_ES_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedIslAlpha (3 / 5) 1 ((3 + x) * x) (3 + x) X Y +
      6 / 5 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedIslAlpha (3 / 5) 1 ((3 + x) * x) (3 + x + 2) X
          Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-1844744472 / 15625 : ℝ) + (-189574392 / 3125 : ℝ) * x + (-6330152 / 625 : ℝ)
      * x ^ 2 +
        (-67968 / 125 : ℝ) * x ^ 3) +
        √2 * (((1304472312 / 15625 : ℝ) + (134509696 / 3125 : ℝ) * x + (4544352 / 625 : ℝ) * x ^ 2 +
          (50504 / 125 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-2540347 / 125 : ℝ) + (-1157628 / 125 : ℝ) * x + (-34997 / 25 : ℝ) * x ^ 2 +
        (-1728 / 25 : ℝ) * x ^ 3) +
        √2 * (((7185393 / 500 : ℝ) + (3279023 / 500 : ℝ) * x + (124938 / 125 : ℝ) * x ^ 2 +
          (1284 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-2719807443 / 62500 : ℝ) + (-130623843 / 6250 : ℝ) * x + (-2057743 / 625 : ℝ)
      * x ^ 2 +
        (-21024 / 125 : ℝ) * x ^ 3) +
        √2 * (((3846371031 / 125000 : ℝ) + (370280061 / 25000 : ℝ) * x +
          (1472868 / 625 : ℝ) * x ^ 2 + (15622 / 125 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((724542081876243 / 195312500000000 : ℝ) + (508628401145109 / 2441406250000 : ℝ) * x +
        (301663220572607 / 1953125000000 : ℝ) * x ^ 2 +
        (43193021924181 / 1562500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((29223155846141 / 50000000000000 : ℝ) + (672679792316451 / 50000000000000 : ℝ) * x +
        (85200702769153 / 6250000000000 : ℝ) * x ^ 2 +
        (2196255352077 / 625000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((7902181617411968541 / 7812500000 : ℝ) + (794043286607810913 / 781250000 : ℝ) * x +
      (26324421882005459 / 62500000 : ℝ) * x ^ 2 + (36043763172912 / 390625 : ℝ) * x ^ 3 +
      (881333384956 / 78125 : ℝ) * x ^ 4 + (57047029632 / 78125 : ℝ) * x ^ 5 +
      (305612536 / 15625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((2793843098039892267 / 3906250000 : ℝ) + (561473287508033711 / 781250000 : ℝ) * x +
        (4653535380852411 / 15625000 : ℝ) * x ^ 2 + (101945821933949 / 1562500 : ℝ) * x ^ 3 +
        (124630638798 / 15625 : ℝ) * x ^ 4 + (40325643284 / 78125 : ℝ) * x ^ 5 +
        (215835264 / 15625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((3951722330561229039 / 15625000000 : ℝ) + (397749470865450309 /
          1562500000 : ℝ) * x +
      (66132604115650871 / 625000000 : ℝ) * x ^ 2 + (18203189002929 / 781250 : ℝ) * x ^ 3 +
      (2243836370981 / 781250 : ℝ) * x ^ 4 + (14705795808 / 78125 : ℝ) * x ^ 5 +
      (80188796 / 15625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((414810631611725794227 / 195312500000000000000 : ℝ) +
          (7424993230284877930391 / 39062500000000000000 : ℝ) * x +
          (631094235327433905091 / 781250000000000000 : ℝ) * x ^ 2 +
          (94434234042182438069 / 78125000000000000 : ℝ) * x ^ 3 +
          (308432874634469519 / 390625000000000 : ℝ) * x ^ 4 +
          (224474850865474301 / 976562500000000 : ℝ) * x ^ 5 +
          (146632191926653 / 6103515625000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedIslAlpha (3 / 5) 1 ((3 + x) * x) (3 + x) X Y +
      6 / 5 * (17 - 12 * √2) * evenQuad mixedIslAlpha (3 / 5) 1 ((3 + x) * x) (3 + x + 2) X Y = X
          ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-21744576 / 625 : ℝ) * X ^ 2 + (-15222654 / 625 : ℝ) * X * Y +
      (-137466 / 25 : ℝ) * Y ^ 2 + (-63720576 / 3125 : ℝ) * x * X ^ 2 +
      (-41250654 / 3125 : ℝ) * x * X * Y + (-348426 / 125 : ℝ) * x * Y ^ 2 +
      (-505728 / 125 : ℝ) * x ^ 2 * X ^ 2 + (-313344 / 125 : ℝ) * x ^ 2 * X * Y +
      (-63792 / 125 : ℝ) * x ^ 2 * Y ^ 2 + (-33984 / 125 : ℝ) * x ^ 3 * X ^ 2 +
      (-21024 / 125 : ℝ) * x ^ 3 * X * Y + (-864 / 25 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedIsl_ES_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedIslAlpha (3 / 5) 1 ((3 + x) * x) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-7300296 / 3125 : ℝ) + (-118344 / 125 : ℝ) * x + (-23616 / 25 : ℝ) * t +
        (-11896 / 125 : ℝ) * x ^ 2 + (-23616 / 125 : ℝ) * x * t + (-11808 / 125 : ℝ) * t ^ 2) +
        √2 * (((302008 / 125 : ℝ) + (885008 / 625 : ℝ) * x + (882008 / 625 : ℝ) * t +
          (7024 / 25 : ℝ) * x ^ 2 + (13944 / 25 : ℝ) * x * t + (1392 / 5 : ℝ) * t ^ 2 +
          (472 / 25 : ℝ) * x ^ 3 + (56 : ℝ) * x ^ 2 * t + (1392 / 25 : ℝ) * x * t ^ 2 +
          (464 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-11221 / 25 : ℝ) + (-4388 / 25 : ℝ) * x + (-874 / 5 : ℝ) * t +
        (-443 / 25 : ℝ) * x ^ 2 + (-874 / 25 : ℝ) * x * t + (-437 / 25 : ℝ) * t ^ 2) +
        √2 * (((7637 / 20 : ℝ) + (19357 / 100 : ℝ) * x + (19237 / 100 : ℝ) * t +
          (886 / 25 : ℝ) * x ^ 2 + (1746 / 25 : ℝ) * x * t + (174 / 5 : ℝ) * t ^ 2 +
          (12 / 5 : ℝ) * x ^ 3 + (176 / 25 : ℝ) * x ^ 2 * t + (174 / 25 : ℝ) * x * t ^ 2 +
          (58 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-11534449 / 12500 : ℝ) + (-91661 / 250 : ℝ) * x + (-9161 / 25 : ℝ) * t +
        (-4589 / 125 : ℝ) * x ^ 2 + (-9161 / 125 : ℝ) * x * t + (-9161 / 250 : ℝ) * t ^ 2) +
        √2 * (((845703 / 1000 : ℝ) + (2291703 / 5000 : ℝ) * x + (2285703 / 5000 : ℝ) * t +
          (2176 / 25 : ℝ) * x ^ 2 + (4326 / 25 : ℝ) * x * t + (432 / 5 : ℝ) * t ^ 2 +
          (146 / 25 : ℝ) * x ^ 3 + (434 / 25 : ℝ) * x ^ 2 * t + (432 / 25 : ℝ) * x * t ^ 2 +
          (144 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1688649619302987 / 1562500000000 : ℝ) + (4124189477537181 / 3906250000000 : ℝ) * x +
        (8211845946485487 / 7812500000000 : ℝ) * t +
        (47213975388043 / 156250000000 : ℝ) * x ^ 2 +
        (187457423921091 / 312500000000 : ℝ) * x * t +
        (9351657992619 / 31250000000 : ℝ) * t ^ 2 + (8343860017983 / 312500000000 : ℝ) * x ^ 3 +
        (989949493659 / 12500000000 : ℝ) * x ^ 2 * t +
        (12303657992619 / 156250000000 : ℝ) * x * t ^ 2 +
        (4101219330873 / 156250000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((182354897581969 / 2000000000000 : ℝ) + (982293192679609 / 10000000000000 : ℝ) * x +
        (972522629931169 / 10000000000000 : ℝ) * t +
        (40499660812991 / 1250000000000 : ℝ) * x ^ 2 +
        (79760843994901 / 1250000000000 : ℝ) * x * t +
        (7933657992619 / 250000000000 : ℝ) * t ^ 2 + (424264068711 / 125000000000 : ℝ) * x ^ 3 +
        (1555634918607 / 156250000000 : ℝ) * x ^ 2 * t +
        (12303657992619 / 1250000000000 : ℝ) * x * t ^ 2 +
        (4101219330873 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((191179754566173 / 312500000 : ℝ) + (3903809877639 / 6250000 : ℝ) * x +
      (771188984199 / 1250000 : ℝ) * t + (668818143019 / 2500000 : ℝ) * x ^ 2 +
      (3280678090199 / 6250000 : ℝ) * x * t + (3249301924199 / 12500000 : ℝ) * t ^ 2 +
      (974718488 / 15625 : ℝ) * x ^ 3 + (2851353593 / 15625 : ℝ) * x ^ 2 * t +
      (5610137493 / 31250 : ℝ) * x * t ^ 2 + (185665647 / 3125 : ℝ) * t ^ 3 +
      (26563612 / 3125 : ℝ) * x ^ 4 + (515245808 / 15625 : ℝ) * x ^ 3 * t +
      (755742551 / 15625 : ℝ) * x ^ 2 * t ^ 2 + (496913647 / 15625 : ℝ) * x * t ^ 3 +
      (494465647 / 62500 : ℝ) * t ^ 4 + (81696 / 125 : ℝ) * x ^ 5 +
      (1970832 / 625 : ℝ) * x ^ 4 * t + (766608 / 125 : ℝ) * x ^ 3 * t ^ 2 +
      (3757824 / 625 : ℝ) * x ^ 2 * t ^ 3 + (1857696 / 625 : ℝ) * x * t ^ 4 +
      (74112 / 125 : ℝ) * t ^ 5 + (14008 / 625 : ℝ) * x ^ 6 + (80688 / 625 : ℝ) * x ^ 5 * t +
      (195096 / 625 : ℝ) * x ^ 4 * t ^ 2 + (253568 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (186912 / 625 : ℝ) * x ^ 2 * t ^ 4 + (74112 / 625 : ℝ) * x * t ^ 5 +
      (12352 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((2598181468553 / 6250000 : ℝ) + (12729030595803 / 31250000 : ℝ) * x +
        (12574526911053 / 31250000 : ℝ) * t + (100642049959 / 625000 : ℝ) * x ^ 2 +
        (197418660049 / 625000 : ℝ) * x * t + (19562014531 / 125000 : ℝ) * t ^ 2 +
        (2012797269 / 62500 : ℝ) * x ^ 3 + (14705626761 / 156250 : ℝ) * x ^ 2 * t +
        (57868164531 / 625000 : ℝ) * x * t ^ 2 + (19171338177 / 625000 : ℝ) * t ^ 3 +
        (10200502 / 3125 : ℝ) * x ^ 4 + (39488942 / 3125 : ℝ) * x ^ 3 * t +
        (2314896 / 125 : ℝ) * x ^ 2 * t ^ 2 + (1522802 / 125 : ℝ) * x * t ^ 3 +
        (75904 / 25 : ℝ) * t ^ 4 + (419252 / 3125 : ℝ) * x ^ 5 +
        (2016032 / 3125 : ℝ) * x ^ 4 * t + (31306 / 25 : ℝ) * x ^ 3 * t ^ 2 +
        (153382 / 125 : ℝ) * x ^ 2 * t ^ 3 + (75904 / 125 : ℝ) * x * t ^ 4 +
        (75904 / 625 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((207360474191 / 1000000 : ℝ) + (582854888191 / 2500000 : ℝ) * x +
      (576098714191 / 2500000 : ℝ) * t + (2742784950191 / 25000000 : ℝ) * x ^ 2 +
      (2694404022191 / 12500000 : ℝ) * x * t + (2668651674191 / 25000000 : ℝ) * t ^ 2 +
      (872220617 / 31250 : ℝ) * x ^ 3 + (1277342592 / 15625 : ℝ) * x ^ 2 * t +
      (2514492807 / 31250 : ℝ) * x * t ^ 2 + (83193824 / 3125 : ℝ) * t ^ 3 +
      (127527341 / 31250 : ℝ) * x ^ 4 + (247515253 / 15625 : ℝ) * x ^ 3 * t +
      (726356901 / 31250 : ℝ) * x ^ 2 * t ^ 2 + (238817824 / 15625 : ℝ) * x * t ^ 3 +
      (59398456 / 15625 : ℝ) * t ^ 4 + (40848 / 125 : ℝ) * x ^ 5 +
      (985416 / 625 : ℝ) * x ^ 4 * t + (383304 / 125 : ℝ) * x ^ 3 * t ^ 2 +
      (1878912 / 625 : ℝ) * x ^ 2 * t ^ 3 + (928848 / 625 : ℝ) * x * t ^ 4 +
      (37056 / 125 : ℝ) * t ^ 5 + (7004 / 625 : ℝ) * x ^ 6 + (40344 / 625 : ℝ) * x ^ 5 * t +
      (97548 / 625 : ℝ) * x ^ 4 * t ^ 2 + (126784 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (93456 / 625 : ℝ) * x ^ 2 * t ^ 4 + (37056 / 625 : ℝ) * x * t ^ 5 +
      (6176 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((7460581048571096308193 / 312500000000000000 : ℝ) +
          (75874084183021274665443 / 1562500000000000000 : ℝ) * x +
          (74832905342577973650693 / 1562500000000000000 : ℝ) * t +
          (1243759187850333852879 / 31250000000000000 : ℝ) * x ^ 2 +
          (2443783125585876232169 / 31250000000000000 : ℝ) * x * t +
          (241407649238758252811 / 6250000000000000 : ℝ) * t ^ 2 +
          (52617437792938742989 / 3125000000000000 : ℝ) * x ^ 3 +
          (385831956064776457441 / 7812500000000000 : ℝ) * x ^ 2 * t +
          (1518240337511126402811 / 31250000000000000 : ℝ) * x * t ^ 2 +
          (501038147055656750937 / 31250000000000000 : ℝ) * t ^ 3 +
          (303448093212892131 / 78125000000000 : ℝ) * x ^ 4 +
          (1180084106489069951 / 78125000000000 : ℝ) * x ^ 3 * t +
          (8663072154064961 / 390625000000 : ℝ) * x ^ 2 * t ^ 2 +
          (45543548369515281 / 3125000000000 : ℝ) * x * t ^ 3 +
          (35328825219183 / 9765625000 : ℝ) * t ^ 4 +
          (18118601694313253 / 39062500000000 : ℝ) * x ^ 5 +
          (10942281567824881 / 4882812500000 : ℝ) * x ^ 4 * t +
          (2726205755403293 / 625000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (13366247384375771 / 3125000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (103201067875433 / 48828125000 : ℝ) * x * t ^ 4 +
          (102818567875433 / 244140625000 : ℝ) * t ^ 5 + (14008 / 625 : ℝ) * x ^ 6 +
          (80688 / 625 : ℝ) * x ^ 5 * t + (195096 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (253568 / 625 : ℝ) * x ^ 3 * t ^ 3 + (186912 / 625 : ℝ) * x ^ 2 * t ^ 4 +
          (74112 / 625 : ℝ) * x * t ^ 5 + (12352 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedIslAlpha (3 / 5) 1 ((3 + x) * x) (3 + x + 2 + t) X Y = X ^ 2 * M11 + 2
      * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedIsl_EElo_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) (3 + x + 2)
          X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-308844528 / 3125 : ℝ) + (-31683792 / 625 : ℝ) * x + (-1057008 / 125 : ℝ) * x
      ^ 2 +
        (-11328 / 25 : ℝ) * x ^ 3) +
        √2 * (((218389472 / 3125 : ℝ) + (22494384 / 625 : ℝ) * x + (760912 / 125 : ℝ) * x ^ 2 +
          (8496 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-426184 / 25 : ℝ) + (-193666 / 25 : ℝ) * x + (-29238 / 25 : ℝ) * x ^ 2 +
        (-288 / 5 : ℝ) * x ^ 3) +
        √2 * (((60274 / 5 : ℝ) + (54873 / 10 : ℝ) * x + (20912 / 25 : ℝ) * x ^ 2 +
          (216 / 5 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-227406991 / 6250 : ℝ) + (-10915444 / 625 : ℝ) * x + (-343722 / 125 : ℝ) * x ^
      2 +
        (-3504 / 25 : ℝ) * x ^ 3) +
        √2 * (((80400312 / 3125 : ℝ) + (30953847 / 2500 : ℝ) * x + (246568 / 125 : ℝ) * x ^ 2 +
          (2628 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((15078691323027 / 9765625000000 : ℝ) + (800443312242063 / 3906250000000 : ℝ) * x +
        (119275438563009 / 781250000000 : ℝ) * x ^ 2 +
        (4294740161847 / 156250000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((175412914469 / 250000000000 : ℝ) + (13574080792901 / 1000000000000 : ℝ) * x +
        (2100212601759 / 156250000000 : ℝ) * x ^ 2 + (218376618399 / 62500000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((28200712423963167 / 39062500 : ℝ) + (1405004341989932 / 1953125 : ℝ) * x +
      (185242160257331 / 625000 : ℝ) * x ^ 2 + (1010957887032 / 15625 : ℝ) * x ^ 3 +
      (24680254416 / 3125 : ℝ) * x ^ 4 + (1597658688 / 3125 : ℝ) * x ^ 5 +
      (8572896 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((4985228739894808 / 9765625 : ℝ) + (3973951435626599 / 7812500 : ℝ) * x +
        (16373201350802 / 78125 : ℝ) * x ^ 2 + (714841535941 / 15625 : ℝ) * x ^ 3 +
        (17449845336 / 3125 : ℝ) * x ^ 4 + (1129216464 / 3125 : ℝ) * x ^ 5 +
        (6051456 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1762794227382656 / 9765625 : ℝ) + (352022428625868 / 1953125 : ℝ) * x +
      (465810026954799 / 6250000 : ℝ) * x ^ 2 + (255765101676 / 15625 : ℝ) * x ^ 3 +
      (31523322858 / 15625 : ℝ) * x ^ 4 + (414165312 / 3125 : ℝ) * x ^ 5 +
      (2269296 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((65406230636586731 / 61035156250000000 : ℝ) +
          (67572856009036312719 / 390625000000000000 : ℝ) * x +
          (1665557091262749281 / 1953125000000000 : ℝ) * x ^ 2 +
          (964597584379225021 / 781250000000000 : ℝ) * x ^ 3 +
          (15290502471324627 / 19531250000000 : ℝ) * x ^ 4 +
          (2204530463790549 / 9765625000000 : ℝ) * x ^ 5 +
          (5798770568037 / 244140625000 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) (3 + x + 2) X Y =
          X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-3638496 / 125 : ℝ) * X ^ 2 + (-2544309 / 125 : ℝ) * X * Y + (-4611 :
        ℝ) * Y ^ 2 +
      (-10634496 / 625 : ℝ) * x * X ^ 2 + (-6882309 / 625 : ℝ) * x * X * Y +
      (-11643 / 5 : ℝ) * x * Y ^ 2 + (-84288 / 25 : ℝ) * x ^ 2 * X ^ 2 +
      (-52224 / 25 : ℝ) * x ^ 2 * X * Y + (-10632 / 25 : ℝ) * x ^ 2 * Y ^ 2 +
      (-5664 / 25 : ℝ) * x ^ 3 * X ^ 2 + (-3504 / 25 : ℝ) * x ^ 3 * X * Y +
      (-144 / 5 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedIsl_EElo_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-7313496 / 3125 : ℝ) + (-118344 / 125 : ℝ) * x + (-23616 / 25 : ℝ) * t +
        (-11896 / 125 : ℝ) * x ^ 2 + (-23616 / 125 : ℝ) * x * t + (-11808 / 125 : ℝ) * t ^ 2) +
        √2 * (((303208 / 125 : ℝ) + (886208 / 625 : ℝ) * x + (883208 / 625 : ℝ) * t +
          (7024 / 25 : ℝ) * x ^ 2 + (13944 / 25 : ℝ) * x * t + (1392 / 5 : ℝ) * t ^ 2 +
          (472 / 25 : ℝ) * x ^ 3 + (56 : ℝ) * x ^ 2 * t + (1392 / 25 : ℝ) * x * t ^ 2 +
          (464 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-11257 / 25 : ℝ) + (-4388 / 25 : ℝ) * x + (-874 / 5 : ℝ) * t +
        (-443 / 25 : ℝ) * x ^ 2 + (-874 / 25 : ℝ) * x * t + (-437 / 25 : ℝ) * t ^ 2) +
        √2 * (((1537 / 4 : ℝ) + (3881 / 20 : ℝ) * x + (3857 / 20 : ℝ) * t + (886 / 25 : ℝ) * x ^ 2 +
          (1746 / 25 : ℝ) * x * t + (174 / 5 : ℝ) * t ^ 2 + (12 / 5 : ℝ) * x ^ 3 +
          (176 / 25 : ℝ) * x ^ 2 * t + (174 / 25 : ℝ) * x * t ^ 2 + (58 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-11539549 / 12500 : ℝ) + (-91661 / 250 : ℝ) * x + (-9161 / 25 : ℝ) * t +
        (-4589 / 125 : ℝ) * x ^ 2 + (-9161 / 125 : ℝ) * x * t + (-9161 / 250 : ℝ) * t ^ 2) +
        √2 * (((848103 / 1000 : ℝ) + (2294103 / 5000 : ℝ) * x + (2288103 / 5000 : ℝ) * t +
          (2176 / 25 : ℝ) * x ^ 2 + (4326 / 25 : ℝ) * x * t + (432 / 5 : ℝ) * t ^ 2 +
          (146 / 25 : ℝ) * x ^ 3 + (434 / 25 : ℝ) * x ^ 2 * t + (432 / 25 : ℝ) * x * t ^ 2 +
          (144 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1703262822738537 / 1562500000000 : ℝ) + (1033699019813739 / 976562500000 : ℝ) * x +
        (8233059149921037 / 7812500000000 : ℝ) * t +
        (47213975388043 / 156250000000 : ℝ) * x ^ 2 +
        (187457423921091 / 312500000000 : ℝ) * x * t +
        (9351657992619 / 31250000000 : ℝ) * t ^ 2 + (8343860017983 / 312500000000 : ℝ) * x ^ 3 +
        (989949493659 / 12500000000 : ℝ) * x ^ 2 * t +
        (12303657992619 / 156250000000 : ℝ) * x * t ^ 2 +
        (4101219330873 / 156250000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((37252624536269 / 400000000000 : ℝ) + (197816283555797 / 2000000000000 : ℝ) * x +
        (195862171006109 / 2000000000000 : ℝ) * t +
        (40499660812991 / 1250000000000 : ℝ) * x ^ 2 +
        (79760843994901 / 1250000000000 : ℝ) * x * t +
        (7933657992619 / 250000000000 : ℝ) * t ^ 2 + (424264068711 / 125000000000 : ℝ) * x ^ 3 +
        (1555634918607 / 156250000000 : ℝ) * x ^ 2 * t +
        (12303657992619 / 1250000000000 : ℝ) * x * t ^ 2 +
        (4101219330873 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((195978899010573 / 312500000 : ℝ) + (3966901585239 / 6250000 : ℝ) * x +
      (783756730599 / 1250000 : ℝ) * t + (675316782379 / 2500000 : ℝ) * x ^ 2 +
      (3312916236599 / 6250000 : ℝ) * x * t + (3281453670599 / 12500000 : ℝ) * t ^ 2 +
      (979708088 / 15625 : ℝ) * x ^ 3 + (2866156793 / 15625 : ℝ) * x ^ 2 * t +
      (5639556693 / 31250 : ℝ) * x * t ^ 2 + (186644847 / 3125 : ℝ) * t ^ 3 +
      (26614012 / 3125 : ℝ) * x ^ 4 + (516239408 / 15625 : ℝ) * x ^ 3 * t +
      (757218551 / 15625 : ℝ) * x ^ 2 * t ^ 2 + (497892847 / 15625 : ℝ) * x * t ^ 3 +
      (495444847 / 62500 : ℝ) * t ^ 4 + (81696 / 125 : ℝ) * x ^ 5 +
      (1970832 / 625 : ℝ) * x ^ 4 * t + (766608 / 125 : ℝ) * x ^ 3 * t ^ 2 +
      (3757824 / 625 : ℝ) * x ^ 2 * t ^ 3 + (1857696 / 625 : ℝ) * x * t ^ 4 +
      (74112 / 125 : ℝ) * t ^ 5 + (14008 / 625 : ℝ) * x ^ 6 + (80688 / 625 : ℝ) * x ^ 5 * t +
      (195096 / 625 : ℝ) * x ^ 4 * t ^ 2 + (253568 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (186912 / 625 : ℝ) * x ^ 2 * t ^ 4 + (74112 / 625 : ℝ) * x * t ^ 5 +
      (12352 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((2660120462453 / 6250000 : ℝ) + (12909707189703 / 31250000 : ℝ) * x +
        (12754515904953 / 31250000 : ℝ) * t + (101357684359 / 625000 : ℝ) * x ^ 2 +
        (198838010449 / 625000 : ℝ) * x * t + (19703674531 / 125000 : ℝ) * t ^ 2 +
        (2017610949 / 62500 : ℝ) * x ^ 3 + (14741270961 / 156250 : ℝ) * x ^ 2 * t +
        (58009824531 / 625000 : ℝ) * x * t ^ 2 + (19218558177 / 625000 : ℝ) * t ^ 3 +
        (10200502 / 3125 : ℝ) * x ^ 4 + (39488942 / 3125 : ℝ) * x ^ 3 * t +
        (2314896 / 125 : ℝ) * x ^ 2 * t ^ 2 + (1522802 / 125 : ℝ) * x * t ^ 3 +
        (75904 / 25 : ℝ) * t ^ 4 + (419252 / 3125 : ℝ) * x ^ 5 +
        (2016032 / 3125 : ℝ) * x ^ 4 * t + (31306 / 25 : ℝ) * x ^ 3 * t ^ 2 +
        (153382 / 125 : ℝ) * x ^ 2 * t ^ 3 + (75904 / 125 : ℝ) * x * t ^ 4 +
        (75904 / 625 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((212782693391 / 1000000 : ℝ) + (593216307391 / 2500000 : ℝ) * x +
      (586416933391 / 2500000 : ℝ) * t + (2773003969391 / 25000000 : ℝ) * x ^ 2 +
      (2724392641391 / 12500000 : ℝ) * x * t + (2698553893391 / 25000000 : ℝ) * t ^ 2 +
      (877210217 / 31250 : ℝ) * x ^ 3 + (1284744192 / 15625 : ℝ) * x ^ 2 * t +
      (2529202407 / 31250 : ℝ) * x * t ^ 2 + (83683424 / 3125 : ℝ) * t ^ 3 +
      (127779341 / 31250 : ℝ) * x ^ 4 + (248012053 / 15625 : ℝ) * x ^ 3 * t +
      (727832901 / 31250 : ℝ) * x ^ 2 * t ^ 2 + (239307424 / 15625 : ℝ) * x * t ^ 3 +
      (59520856 / 15625 : ℝ) * t ^ 4 + (40848 / 125 : ℝ) * x ^ 5 +
      (985416 / 625 : ℝ) * x ^ 4 * t + (383304 / 125 : ℝ) * x ^ 3 * t ^ 2 +
      (1878912 / 625 : ℝ) * x ^ 2 * t ^ 3 + (928848 / 625 : ℝ) * x * t ^ 4 +
      (37056 / 125 : ℝ) * t ^ 5 + (7004 / 625 : ℝ) * x ^ 6 + (40344 / 625 : ℝ) * x ^ 5 * t +
      (97548 / 625 : ℝ) * x ^ 4 * t ^ 2 + (126784 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (93456 / 625 : ℝ) * x ^ 2 * t ^ 4 + (37056 / 625 : ℝ) * x * t ^ 5 +
      (6176 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((7879977232293491834093 / 312500000000000000 : ℝ) +
          (78871246608121095791343 / 1562500000000000000 : ℝ) * x +
          (77815444529952419176593 / 1562500000000000000 : ℝ) * t +
          (1274389186141050159279 / 31250000000000000 : ℝ) * x ^ 2 +
          (2504610628313402334569 / 31250000000000000 : ℝ) * x * t +
          (247466647776420712811 / 6250000000000000 : ℝ) * t ^ 2 +
          (53274979215890875069 / 3125000000000000 : ℝ) * x ^ 3 +
          (390713130511767197641 / 7812500000000000 : ℝ) * x ^ 2 * t +
          (1537642662848788862811 / 31250000000000000 : ℝ) * x * t ^ 2 +
          (507491188834877570937 / 31250000000000000 : ℝ) * t ^ 3 +
          (304708093212892131 / 78125000000000 : ℝ) * x ^ 4 +
          (1185052106489069951 / 78125000000000 : ℝ) * x ^ 3 * t +
          (8699972154064961 / 390625000000 : ℝ) * x ^ 2 * t ^ 2 +
          (45739388369515281 / 3125000000000 : ℝ) * x * t ^ 3 +
          (35481825219183 / 9765625000 : ℝ) * t ^ 4 +
          (18118601694313253 / 39062500000000 : ℝ) * x ^ 5 +
          (10942281567824881 / 4882812500000 : ℝ) * x ^ 4 * t +
          (2726205755403293 / 625000000000 : ℝ) * x ^ 3 * t ^ 2 +
          (13366247384375771 / 3125000000000 : ℝ) * x ^ 2 * t ^ 3 +
          (103201067875433 / 48828125000 : ℝ) * x * t ^ 4 +
          (102818567875433 / 244140625000 : ℝ) * t ^ 5 + (14008 / 625 : ℝ) * x ^ 6 +
          (80688 / 625 : ℝ) * x ^ 5 * t + (195096 / 625 : ℝ) * x ^ 4 * t ^ 2 +
          (253568 / 625 : ℝ) * x ^ 3 * t ^ 3 + (186912 / 625 : ℝ) * x ^ 2 * t ^ 4 +
          (74112 / 625 : ℝ) * x * t ^ 5 + (12352 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedIslAlpha (3 / 5) 1 (6 + 3 * x + x ^ 2) (3 + x + 2 + t) X Y = X ^ 2 *
      M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedIsl_EEhi_E1 {x : ℝ} (hx : 0 ≤ x) (X Y : ℝ) :
    0 ≤ evenQuad mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * rhoCoord (1 / 2) ^ 2 * evenQuad mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x
          + 2) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-308844528 / 3125 : ℝ) + (-31843392 / 625 : ℝ) * x + (-1068192 / 125 : ℝ) * x
      ^ 2 +
        (-2304 / 5 : ℝ) * x ^ 3) +
        √2 * (((218389472 / 3125 : ℝ) + (22608784 / 625 : ℝ) * x + (769088 / 125 : ℝ) * x ^ 2 +
          (1728 / 5 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-426184 / 25 : ℝ) + (-195406 / 25 : ℝ) * x + (-29826 / 25 : ℝ) * x ^ 2 +
        (-1488 / 25 : ℝ) * x ^ 3) +
        √2 * (((60274 / 5 : ℝ) + (55369 / 10 : ℝ) * x + (4268 / 5 : ℝ) * x ^ 2 +
          (1116 / 25 : ℝ) * x ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-227406991 / 6250 : ℝ) + (-10949269 / 625 : ℝ) * x + (-13851 / 5 : ℝ) * x ^ 2 +
        (-3552 / 25 : ℝ) * x ^ 3) +
        √2 * (((80400312 / 3125 : ℝ) + (31052047 / 2500 : ℝ) * x + (9938 / 5 : ℝ) * x ^ 2 +
          (2664 / 25 : ℝ) * x ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((15078691323027 / 9765625000000 : ℝ) + (814106009336613 / 3906250000000 : ℝ) * x +
        (30410437900029 / 195312500000 : ℝ) * x ^ 2 + (218376618399 / 7812500000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((175412914469 / 250000000000 : ℝ) + (14119073486453 / 1000000000000 : ℝ) * x +
        (1766587104879 / 125000000000 : ℝ) * x ^ 2 + (2256558390123 / 625000000000 : ℝ) * x ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((28200712423963167 / 39062500 : ℝ) + (1433513426912957 / 1953125 : ℝ) * x +
      (963909512499823 / 3125000 : ℝ) * x ^ 2 + (5364129326724 / 78125 : ℝ) * x ^ 3 +
      (26695326507 / 3125 : ℝ) * x ^ 4 + (1760406912 / 3125 : ℝ) * x ^ 5 +
      (9615744 / 625 : ℝ) * x ^ 6) +
      √2 * ((0 : ℝ) -
        ((4985228739894808 / 9765625 : ℝ) + (4054587285083199 / 7812500 : ℝ) * x +
        (170396249190377 / 781250 : ℝ) * x ^ 2 + (7585874518139 / 156250 : ℝ) * x ^ 3 +
        (3774898548 / 625 : ℝ) * x ^ 4 + (1244230416 / 3125 : ℝ) * x ^ 5 +
        (6787584 / 625 : ℝ) * x ^ 6)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((1762794227382656 / 9765625 : ℝ) + (359154437938668 / 1953125 : ℝ) * x +
      (484776105599391 / 6250000 : ℝ) * x ^ 2 + (1357223194641 / 78125 : ℝ) * x ^ 3 +
      (6820724688 / 3125 : ℝ) * x ^ 4 + (456448608 / 3125 : ℝ) * x ^ 5 +
      (2545344 / 625 : ℝ) * x ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((65406230636586731 / 61035156250000000 : ℝ) +
          (68961683225376177319 / 390625000000000000 : ℝ) * x +
          (34577062125100739137 / 39062500000000000 : ℝ) * x ^ 2 +
          (10601369148944099459 / 7812500000000000 : ℝ) * x ^ 3 +
          (6907227622882197 / 7812500000000 : ℝ) * x ^ 4 +
          (2498071772158281 / 9765625000000 : ℝ) * x ^ 5 +
          (1626040176417 / 61035156250 : ℝ) * x ^ 6))
        (by ring) (by positivity)
    linarith
  rw [rhoCoord_half_sq_eq]
  have key : evenQuad mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x) X Y +
      1 * (17 - 12 * √2) * evenQuad mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x + 2) X
          Y = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (((-3638496 / 125 : ℝ) * X ^ 2 + (-2544309 / 125 : ℝ) * X * Y + (-4611 :
        ℝ) * Y ^ 2 +
      (-10694496 / 625 : ℝ) * x * X ^ 2 + (-6912309 / 625 : ℝ) * x * X * Y +
      (-11763 / 5 : ℝ) * x * Y ^ 2 + (-85248 / 25 : ℝ) * x ^ 2 * X ^ 2 +
      (-52704 / 25 : ℝ) * x ^ 2 * X * Y + (-10872 / 25 : ℝ) * x ^ 2 * Y ^ 2 +
      (-1152 / 5 : ℝ) * x ^ 3 * X ^ 2 + (-3552 / 25 : ℝ) * x ^ 3 * X * Y +
      (-744 / 25 : ℝ) * x ^ 3 * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedIsl_EEhi_E2 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-7313496 / 3125 : ℝ) + (-118784 / 125 : ℝ) * x + (-23616 / 25 : ℝ) * t +
        (-11984 / 125 : ℝ) * x ^ 2 + (-23616 / 125 : ℝ) * x * t + (-11808 / 125 : ℝ) * t ^ 2) +
        √2 * (((303208 / 125 : ℝ) + (891208 / 625 : ℝ) * x + (883208 / 625 : ℝ) * t +
          (7104 / 25 : ℝ) * x ^ 2 + (13984 / 25 : ℝ) * x * t + (1392 / 5 : ℝ) * t ^ 2 +
          (96 / 5 : ℝ) * x ^ 3 + (1408 / 25 : ℝ) * x ^ 2 * t + (1392 / 25 : ℝ) * x * t ^ 2 +
          (464 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-11257 / 25 : ℝ) + (-4418 / 25 : ℝ) * x + (-874 / 5 : ℝ) * t +
        (-449 / 25 : ℝ) * x ^ 2 + (-874 / 25 : ℝ) * x * t + (-437 / 25 : ℝ) * t ^ 2) +
        √2 * (((1537 / 4 : ℝ) + (3921 / 20 : ℝ) * x + (3857 / 20 : ℝ) * t + (906 / 25 : ℝ) * x ^ 2 +
          (1756 / 25 : ℝ) * x * t + (174 / 5 : ℝ) * t ^ 2 + (62 / 25 : ℝ) * x ^ 3 +
          (178 / 25 : ℝ) * x ^ 2 * t + (174 / 25 : ℝ) * x * t ^ 2 + (58 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-11539549 / 12500 : ℝ) + (-45873 / 125 : ℝ) * x + (-9161 / 25 : ℝ) * t +
        (-1839 / 50 : ℝ) * x ^ 2 + (-9161 / 125 : ℝ) * x * t + (-9161 / 250 : ℝ) * t ^ 2) +
        √2 * (((848103 / 1000 : ℝ) + (2304103 / 5000 : ℝ) * x + (2288103 / 5000 : ℝ) * t +
          (2196 / 25 : ℝ) * x ^ 2 + (4336 / 25 : ℝ) * x * t + (432 / 5 : ℝ) * t ^ 2 +
          (148 / 25 : ℝ) * x ^ 3 + (436 / 25 : ℝ) * x ^ 2 * t + (432 / 25 : ℝ) * x * t ^ 2 +
          (144 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1703262822738537 / 1562500000000 : ℝ) + (8330480506158037 / 7812500000000 : ℝ) * x +
        (8233059149921037 / 7812500000000 : ℝ) * t + (11952770542307 / 39062500000 : ℝ) * x ^ 2 +
        (47041132675569 / 78125000000 : ℝ) * x * t + (9351657992619 / 31250000000 : ℝ) * t ^ 2 +
        (424264068711 / 15625000000 : ℝ) * x ^ 3 +
        (1555634918607 / 19531250000 : ℝ) * x ^ 2 * t +
        (12303657992619 / 156250000000 : ℝ) * x * t ^ 2 +
        (4101219330873 / 156250000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((37252624536269 / 400000000000 : ℝ) + (201073137805277 / 2000000000000 : ℝ) * x +
        (195862171006109 / 2000000000000 : ℝ) * t +
        (41613874375361 / 1250000000000 : ℝ) * x ^ 2 +
        (40233975388043 / 625000000000 : ℝ) * x * t +
        (7933657992619 / 250000000000 : ℝ) * t ^ 2 +
        (4384062043347 / 1250000000000 : ℝ) * x ^ 3 +
        (12586500705093 / 1250000000000 : ℝ) * x ^ 2 * t +
        (12303657992619 / 1250000000000 : ℝ) * x * t ^ 2 +
        (4101219330873 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((195978899010573 / 312500000 : ℝ) + (4047098138979 / 6250000 : ℝ) * x +
      (783756730599 / 1250000 : ℝ) * t + (3514310734391 / 12500000 : ℝ) * x ^ 2 +
      (3365353846599 / 6250000 : ℝ) * x * t + (3281453670599 / 12500000 : ℝ) * t ^ 2 +
      (1040223057 / 15625 : ℝ) * x ^ 3 + (2959724403 / 15625 : ℝ) * x ^ 2 * t +
      (2853287749 / 15625 : ℝ) * x * t ^ 2 + (186644847 / 3125 : ℝ) * t ^ 3 +
      (23054983 / 2500 : ℝ) * x ^ 4 + (542105169 / 15625 : ℝ) * x ^ 3 * t +
      (1552386863 / 31250 : ℝ) * x ^ 2 * t ^ 2 + (501972847 / 15625 : ℝ) * x * t ^ 3 +
      (495444847 / 62500 : ℝ) * t ^ 4 + (450624 / 625 : ℝ) * x ^ 5 +
      (420672 / 125 : ℝ) * x ^ 4 * t + (3980544 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (3823104 / 625 : ℝ) * x ^ 2 * t ^ 3 + (1865856 / 625 : ℝ) * x * t ^ 4 +
      (74112 / 125 : ℝ) * t ^ 5 + (15712 / 625 : ℝ) * x ^ 6 + (17472 / 125 : ℝ) * x ^ 5 * t +
      (40992 / 125 : ℝ) * x ^ 4 * t ^ 2 + (260096 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (188544 / 625 : ℝ) * x ^ 2 * t ^ 4 + (74112 / 625 : ℝ) * x * t ^ 5 +
      (12352 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((2660120462453 / 6250000 : ℝ) + (13168359330953 / 31250000 : ℝ) * x +
        (12754515904953 / 31250000 : ℝ) * t + (105415411489 / 625000 : ℝ) * x ^ 2 +
        (100920059507 / 312500 : ℝ) * x * t + (19703674531 / 125000 : ℝ) * t ^ 2 +
        (21380915203 / 625000 : ℝ) * x ^ 3 + (60750207557 / 625000 : ℝ) * x ^ 2 * t +
        (58600074531 / 625000 : ℝ) * x * t ^ 2 + (19218558177 / 625000 : ℝ) * t ^ 3 +
        (11003164 / 3125 : ℝ) * x ^ 4 + (41269624 / 3125 : ℝ) * x ^ 3 * t +
        (2362116 / 125 : ℝ) * x ^ 2 * t ^ 2 + (1530672 / 125 : ℝ) * x * t ^ 3 +
        (75904 / 25 : ℝ) * t ^ 4 + (459748 / 3125 : ℝ) * x ^ 5 +
        (2135228 / 3125 : ℝ) * x ^ 4 * t + (161252 / 125 : ℝ) * x ^ 3 * t ^ 2 +
        (154956 / 125 : ℝ) * x ^ 2 * t ^ 3 + (75904 / 125 : ℝ) * x * t ^ 4 +
        (75904 / 625 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((212782693391 / 1000000 : ℝ) + (604548597391 / 2500000 : ℝ) * x +
      (586416933391 / 2500000 : ℝ) * t + (2882457709391 / 25000000 : ℝ) * x ^ 2 +
      (2767457221391 / 12500000 : ℝ) * x * t + (2698553893391 / 25000000 : ℝ) * t ^ 2 +
      (465314326 / 15625 : ℝ) * x ^ 3 + (1326841482 / 15625 : ℝ) * x ^ 2 * t +
      (1280184276 / 15625 : ℝ) * x * t ^ 2 + (83683424 / 3125 : ℝ) * t ^ 3 +
      (13832657 / 3125 : ℝ) * x ^ 4 + (260476282 / 15625 : ℝ) * x ^ 3 * t +
      (74633913 / 3125 : ℝ) * x ^ 2 * t ^ 2 + (241347424 / 15625 : ℝ) * x * t ^ 3 +
      (59520856 / 15625 : ℝ) * t ^ 4 + (225312 / 625 : ℝ) * x ^ 5 +
      (210336 / 125 : ℝ) * x ^ 4 * t + (1990272 / 625 : ℝ) * x ^ 3 * t ^ 2 +
      (1911552 / 625 : ℝ) * x ^ 2 * t ^ 3 + (932928 / 625 : ℝ) * x * t ^ 4 +
      (37056 / 125 : ℝ) * t ^ 5 + (7856 / 625 : ℝ) * x ^ 6 + (8736 / 125 : ℝ) * x ^ 5 * t +
      (20496 / 125 : ℝ) * x ^ 4 * t ^ 2 + (130048 / 625 : ℝ) * x ^ 3 * t ^ 3 +
      (94272 / 625 : ℝ) * x ^ 2 * t ^ 4 + (37056 / 625 : ℝ) * x * t ^ 5 +
      (6176 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((7879977232293491834093 / 312500000000000000 : ℝ) +
          (80630916738402223482593 / 1562500000000000000 : ℝ) * x +
          (77815444529952419176593 / 1562500000000000000 : ℝ) * t +
          (1331781605396886490809 / 31250000000000000 : ℝ) * x ^ 2 +
          (1277258772947697172667 / 15625000000000000 : ℝ) * x * t +
          (247466647776420712811 / 6250000000000000 : ℝ) * t ^ 2 +
          (568587101191033456843 / 31250000000000000 : ℝ) * x ^ 3 +
          (1623760433774531654717 / 31250000000000000 : ℝ) * x ^ 2 * t +
          (1562924490089049112811 / 31250000000000000 : ℝ) * x * t ^ 2 +
          (507491188834877570937 / 31250000000000000 : ℝ) * t ^ 3 +
          (165723812401357871 / 39062500000000 : ℝ) * x ^ 4 +
          (312856073905480343 / 19531250000000 : ℝ) * x ^ 3 * t +
          (35862637111065049 / 1562500000000 : ℝ) * x ^ 2 * t ^ 2 +
          (5784642731389627 / 390625000000 : ℝ) * x * t ^ 3 +
          (35481825219183 / 9765625000 : ℝ) * t ^ 4 +
          (20036726789036497 / 39062500000000 : ℝ) * x ^ 5 +
          (93714145045330967 / 39062500000000 : ℝ) * x ^ 4 * t +
          (7100800432988753 / 1562500000000 : ℝ) * x ^ 3 * t ^ 2 +
          (6818499040348059 / 1562500000000 : ℝ) * x ^ 2 * t ^ 3 +
          (103838567875433 / 48828125000 : ℝ) * x * t ^ 4 +
          (102818567875433 / 244140625000 : ℝ) * t ^ 5 + (15712 / 625 : ℝ) * x ^ 6 +
          (17472 / 125 : ℝ) * x ^ 5 * t + (40992 / 125 : ℝ) * x ^ 4 * t ^ 2 +
          (260096 / 625 : ℝ) * x ^ 3 * t ^ 3 + (188544 / 625 : ℝ) * x ^ 2 * t ^ 4 +
          (74112 / 625 : ℝ) * x * t ^ 5 + (12352 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedIslAlpha (3 / 5) 1 (6 + 8 * x + 2 * x ^ 2) (3 + x + 2 + t) X Y = X ^ 2
      * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y


/-- Every unitary `ℤ₂`-odd block above the gap pairs nonnegatively with `mixedIslAlpha`. -/
theorem mixedIsl_odd_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData (3 / 5) 1 Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) : 0 ≤ mixedPair mixedIslAlpha B.vec :=
  mixedOdd_nonneg_of_families_both _ _ _
    (fun _ hx => ⟨fun _ ht => mixedIsl_OS_O1 hx ht,
      fun _ ht => mixedIsl_OS_O4 hx ht, mixedIsl_OS_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedIsl_OElo_O1 hx ht,
      fun _ ht => mixedIsl_OElo_O4 hx ht, mixedIsl_OElo_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedIsl_OEhi_O1 hx ht,
      fun _ ht => mixedIsl_OEhi_O4 hx ht, mixedIsl_OEhi_O2 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedIsl_OOlo_O6 hx ht,
      fun _ ht => mixedIsl_OOlo_O4 hx ht, mixedIsl_OOlo_O3 hx, mixedIsl_OOlo_O5 hx⟩)
    (fun _ hx => ⟨fun _ ht => mixedIsl_OOhi_O6 hx ht,
      fun _ ht => mixedIsl_OOhi_O4 hx ht, mixedIsl_OOhi_O3 hx, mixedIsl_OOhi_O5 hx⟩)
    B hgap

/-- Every unitary `ℤ₂`-even block above the gap pairs nonnegatively with `mixedIslAlpha`. -/
theorem mixedIsl_even_nonneg {Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData (3 / 5) 1 Δ ℓ)
    (hgap : ℓ = 0 → 3 ≤ Δ) (x y : ℝ) : 0 ≤ mixedPair mixedIslAlpha (B.vec x y) :=
  mixedEven_nonneg_of_families _ _ _
    (fun _ hx => ⟨fun X Y => mixedIsl_ES_E1 hx X Y,
      fun _ ht X Y => mixedIsl_ES_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedIsl_EElo_E1 hx X Y,
      fun _ ht X Y => mixedIsl_EElo_E2 hx ht X Y⟩)
    (fun _ hx => ⟨fun X Y => mixedIsl_EEhi_E1 hx X Y,
      fun _ ht X Y => mixedIsl_EEhi_E2 hx ht X Y⟩)
    B hgap x y

end MixedIslContinuum

/-! ## D. Isolated `σ`, `ε` and the Exclusion of `(3/5, 1)`

The isolated `σ` block has exact `c₁ = (2 δ² / Δ_σ) c₀` and `c₂ = b₂^{RP}(Δ_σ, 0; δ) c₀` with
`δ = 2/5`, the isolated `ε` block exact `c₁ = b₂(1, 0) c₀`, and the normalization ratio enters
through the one-sided bound `κ = 29/25 ≤ (4 ρ(1/2))^{-2/5}`. -/

section MixedIslIsolated

theorem mixedIsl_iso_sig :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) 1 (3 / 5) +
      (8 / 15 : ℝ) * (3 - 2 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) (-1) ((3 / 5) +
          1) +
      (51 / 50 : ℝ) * (17 - 12 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) 1 ((3 / 5) +
          2) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) 1 (3 / 5) +
      (8 / 15 : ℝ) * (3 - 2 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) (-1) ((3 / 5) +
          1) +
      (51 / 50 : ℝ) * (17 - 12 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) 1 ((3 / 5) +
          2) =
      ((-30889641541 / 937500 : ℝ)) +
      √2 * (((8740664879 / 375000 : ℝ)) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination (((-3708920923 / 468750 : ℝ))) * hs2
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((531019961293500323 / 37500000000000000 : ℝ)))
    (by ring) (by positivity)

theorem mixedIsl_iso_sm {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) (-1) ((3 / 5) + 3 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) (-1) ((3 / 5) + 3 + t) =
      ((-102809 / 6250 : ℝ) + (-6156 / 625 : ℝ) * t + (-171 / 125 : ℝ) * t ^ 2) +
      √2 * (((98901 / 6250 : ℝ) + (1269 / 100 : ℝ) * t + (432 / 125 : ℝ) * t ^ 2 +
        (8 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((3705813553195537 / 625000000000000 : ℝ) + (80967701064753 / 10000000000000 : ℝ) * t +
      (2749626618399 / 781250000000 : ℝ) * t ^ 2 + (141421356237 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_iso_sp {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) 1 ((3 / 5) + 4 + t) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) 1 ((3 / 5) + 4 + t) =
      ((-18969159 / 6250 : ℝ) + (-819306 / 625 : ℝ) * t + (-17811 / 125 : ℝ) * t ^ 2) +
      √2 * (((33105027 / 12500 : ℝ) + (6149 / 4 : ℝ) * t + (39192 / 125 : ℝ) * t ^ 2 +
        (568 / 25 : ℝ) * t ^ 3) -
        (0 : ℝ)) := by
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [key]
  exact sqrt2_lower_bound (by positivity) (by positivity)
    (L := ((887926016602503399 / 1250000000000000 : ℝ) + (345244079501313 / 400000000000 : ℝ) * t +
      (470185724205063 / 1562500000000 : ℝ) * t ^ 2 +
      (10040916292827 / 312500000000 : ℝ) * t ^ 3))
    (by ring) (by positivity)

theorem mixedIsl_iso_etail {t : ℝ} (ht : 0 ≤ t) (X Y : ℝ) :
    0 ≤ evenQuad mixedIslAlpha (3 / 5) 1 (-2 : ℝ) (1 + 4 + t) X Y := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-7295896 / 3125 : ℝ) + (-23616 / 25 : ℝ) * t + (-11808 / 125 : ℝ) * t ^ 2) +
        √2 * (((301608 / 125 : ℝ) + (881608 / 625 : ℝ) * t + (1392 / 5 : ℝ) * t ^ 2 +
          (464 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-11209 / 25 : ℝ) + (-874 / 5 : ℝ) * t + (-437 / 25 : ℝ) * t ^ 2) +
        √2 * (((7621 / 20 : ℝ) + (19221 / 100 : ℝ) * t + (174 / 5 : ℝ) * t ^ 2 +
          (58 / 25 : ℝ) * t ^ 3) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-11532749 / 12500 : ℝ) + (-9161 / 25 : ℝ) * t + (-9161 / 250 : ℝ) * t ^ 2) +
        √2 * (((844903 / 1000 : ℝ) + (2284903 / 5000 : ℝ) * t + (432 / 5 : ℝ) * t ^ 2 +
          (144 / 25 : ℝ) * t ^ 3)) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((1683778551491137 / 1562500000000 : ℝ) + (8204774878673637 / 7812500000000 : ℝ) * t +
        (9351657992619 / 31250000000 : ℝ) * t ^ 2 + (4101219330873 / 156250000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((181052155882177 / 2000000000000 : ℝ) + (970259888231377 / 10000000000000 : ℝ) * t +
        (7933657992619 / 250000000000 : ℝ) * t ^ 2 + (4101219330873 / 1250000000000 : ℝ) * t ^ 3))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((189585661431373 / 312500000 : ℝ) + (767007415399 / 1250000 : ℝ) * t +
      (3238592355399 / 12500000 : ℝ) * t ^ 2 + (185339247 / 3125 : ℝ) * t ^ 3 +
      (494139247 / 62500 : ℝ) * t ^ 4 + (74112 / 125 : ℝ) * t ^ 5 + (12352 / 625 : ℝ) * t ^ 6) +
      √2 * ((0 : ℝ) -
        ((2577596257253 / 6250000 : ℝ) + (12514591699753 / 31250000 : ℝ) * t +
        (19514794531 / 125000 : ℝ) * t ^ 2 + (19155598177 / 625000 : ℝ) * t ^ 3 +
        (75904 / 25 : ℝ) * t ^ 4 + (75904 / 625 : ℝ) * t ^ 5)) := by
      rw [hM11, hM22, hM12]
      linear_combination (((205560747791 / 1000000 : ℝ) + (572666987791 / 2500000 : ℝ) * t +
      (2658691947791 / 25000000 : ℝ) * t ^ 2 + (83030624 / 3125 : ℝ) * t ^ 3 +
      (59357656 / 15625 : ℝ) * t ^ 4 + (37056 / 125 : ℝ) * t ^ 5 + (6176 / 625 : ℝ) * t ^ 6)) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((7322082164016997852893 / 312500000000000000 : ℝ) +
          (73844003776806525195393 / 1562500000000000000 : ℝ) * t +
          (239391823059537432811 / 6250000000000000 : ℝ) * t ^ 2 +
          (498887133129249810937 / 31250000000000000 : ℝ) * t ^ 3 +
          (35277825219183 / 9765625000 : ℝ) * t ^ 4 +
          (102818567875433 / 244140625000 : ℝ) * t ^ 5 + (12352 / 625 : ℝ) * t ^ 6))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedIslAlpha (3 / 5) 1 (-2 : ℝ) (1 + 4 + t) X Y = X ^ 2 * M11 + 2 * X * Y
      * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [evenQuad, mixedPair, evenTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, eqEvenBasis, radialBasisVec3D, crossing3dVec, mixedEvenVec, eqTransverse02,
      radialD1, radialD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedIsl_iso_core (X Y : ℝ) :
    0 ≤ evenQuad mixedIslAlpha (3 / 5) 1 (-2 : ℝ) 1 X Y +
      (1 : ℝ) * (17 - 12 * √2) * evenQuad mixedIslAlpha (3 / 5) 1 (-2 : ℝ) (1 + 2) X Y +
      X ^ 2 * ((29 / 25 : ℝ) * (oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) 1 (3 / 5) +
      (8 / 15 : ℝ) * (3 - 2 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) (-1) ((3 / 5) +
          1) +
      (51 / 50 : ℝ) * (17 - 12 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) 1 ((3 / 5) +
          2))) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set M11 : ℝ := ((-1538623164689 / 23437500 : ℝ)) +
        √2 * (((435190577491 / 9375000 : ℝ)) -
          (0 : ℝ)) with hM11
  set M22 : ℝ := ((-142772 / 25 : ℝ)) +
        √2 * (((100957 / 25 : ℝ)) -
          (0 : ℝ)) with hM22
  set M12 : ℝ := ((-70572611 / 6250 : ℝ)) +
        √2 * (((49902389 / 6250 : ℝ))) with hM12
  have h11 : 0 ≤ M11 := by
    rw [hM11]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((315102780464661367 / 937500000000000000 : ℝ)))
      (by ring) (by positivity)
  have h22 : 0 ≤ M22 := by
    rw [hM22]
    exact sqrt2_lower_bound (by positivity) (by positivity)
      (L := ((275861618809 / 2500000000000 : ℝ)))
      (by ring) (by positivity)
  have hdet : M12 ^ 2 ≤ M11 * M22 := by
    have hD : M11 * M22 - M12 ^ 2 =
        ((48322521323365483 / 97656250 : ℝ)) +
      √2 * ((0 : ℝ) -
        ((205015095055339633 / 585937500 : ℝ))) := by
      rw [hM11, hM22, hM12]
      linear_combination (((28994044564314961 / 234375000 : ℝ))) * hs2
    have : 0 ≤ M11 * M22 - M12 ^ 2 := by
      rw [hD]
      exact sqrt2_lower_bound (by positivity) (by positivity)
        (L := ((1015335618713409673 / 29296875000000000000 : ℝ)))
        (by ring) (by positivity)
    linarith
  have key : evenQuad mixedIslAlpha (3 / 5) 1 (-2 : ℝ) 1 X Y +
      (1 : ℝ) * (17 - 12 * √2) * evenQuad mixedIslAlpha (3 / 5) 1 (-2 : ℝ) (1 + 2) X Y +
      X ^ 2 * ((29 / 25 : ℝ) * (oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) 1 (3 / 5) +
      (8 / 15 : ℝ) * (3 - 2 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) (-1) ((3 / 5) +
          1) +
      (51 / 50 : ℝ) * (17 - 12 * √2) * oddPsi mixedIslAlpha (3 / 5) 1 (-36 / 25 : ℝ) 1 ((3 / 5) +
          2))) = X ^ 2 * M11 + 2 * X * Y * M12 + Y ^ 2 * M22 := by
    rw [hM11, hM22, hM12]
    simp only [oddPsi, mixedPair, oddTermVec, Fin.sum_univ_five, Fin.sum_univ_three,
      mixedIslAlpha, pmOddBasis, rpOddBasis, rpEvenBasis, mixedOddVec, mixedEvenVec, pmTransverse02,
      pmTransverse12, rpTransverse02, rpTransverse12, radialD1, radialD2, radialD3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, evenQuad, evenTermVec, eqEvenBasis,
      radialBasisVec3D, crossing3dVec, eqTransverse02]
    linear_combination (((-185864106767 / 11718750 : ℝ) * X ^ 2 + (-3456927 / 625 : ℝ) * X * Y +
      (-35181 / 25 : ℝ) * Y ^ 2)) * hs2
  rw [key]
  exact quadForm_nonneg_of_psd h11 h22 hdet X Y

theorem mixedIsl_casimir_sigma : casimir3d (3 / 5) 0 = (-36 / 25 : ℝ) := by
  unfold casimir3d; norm_num

theorem mixedIsl_casimir_eps : casimir3d 1 0 = (-2 : ℝ) := by unfold casimir3d; norm_num

theorem mixedIsl_b2_eps : casimir3d_b2 1 0 = (1 : ℝ) := by
  rw [casimir3d_b2_scalar_exact (by norm_num)]; norm_num

theorem mixedIsl_b1_sigma : rpB1 (3 / 5) 0 (1 - (3 / 5)) = (8 / 15 : ℝ) := by
  rw [rpB1_scalar]; norm_num

theorem mixedIsl_b2_sigma : rpB2Scalar (3 / 5) (1 - (3 / 5)) = (51 / 50 : ℝ) := by
  unfold rpB2Scalar; norm_num

theorem mixedIsl_sigmaLead_nonneg : 0 ≤ mixedSigmaLead mixedIslAlpha (3 / 5) 1 := by
  unfold mixedSigmaLead
  rw [mixedIsl_casimir_sigma, mixedIsl_b1_sigma, mixedIsl_b2_sigma, rhoCoord_half_sq_eq,
      rhoCoord_half_eq]
  exact mixedIsl_iso_sig

theorem mixedIsl_kappa_le : (29 / 25 : ℝ) ≤ (4 * rhoCoord (1 / 2)) ^ (((3 / 5) : ℝ) - 1) := by
  rw [show ((3 / 5) : ℝ) - 1 = -(2 / 5 : ℝ) by norm_num]
  exact four_rhoCoord_half_rpow_neg_two_fifths_ge

/-- The isolated `σ`, `ε` contribution is nonnegative against `mixedIslAlpha`. -/
theorem mixedIsl_isolated_nonneg (S : MixedCorrelator3DSolution (3 / 5) 1) (x y : ℝ) :
    0 ≤ mixedPair mixedIslAlpha (S.epsBlock.vec x y) + x ^ 2 * mixedPair mixedIslAlpha
        S.sigBlock.vec := by
  refine mixed_isolated_nonneg mixedIslAlpha S.epsBlock S.heps_norm S.sigBlock S.hsig_norm
    mixedIsl_kappa_le mixedIsl_sigmaLead_nonneg (fun X Y => ?_) (fun t ht X Y => ?_) (fun t ht =>
        ?_)
    (fun t ht => ?_) x y
  · unfold mixedSigmaLead
    rw [mixedIsl_casimir_sigma, mixedIsl_casimir_eps, mixedIsl_b2_eps, mixedIsl_b1_sigma,
        mixedIsl_b2_sigma,
      rhoCoord_half_sq_eq, rhoCoord_half_eq]
    exact mixedIsl_iso_core X Y
  · rw [mixedIsl_casimir_eps]; exact mixedIsl_iso_etail ht X Y
  · rw [mixedIsl_casimir_sigma]; exact mixedIsl_iso_sm ht
  · rw [mixedIsl_casimir_sigma]; exact mixedIsl_iso_sp ht

/-- **Packet P8 exclusion.** No unitary 3D mixed-correlator crossing solution with gaps
`Δ_{σ'}, Δ_{ε'} ≥ 3` exists at `(Δ_σ, Δ_ε) = (3/5, 1)`. -/
theorem mixedIsl_excludes (S : MixedCorrelator3DSolution (3 / 5) 1) : False :=
  S.exclusion mixedIslAlpha mixedIslAlpha_identity_pos (mixedIsl_isolated_nonneg S)
    (fun i x y => mixedIsl_even_nonneg _ (S.gapE i) x y) (fun k => mixedIsl_odd_nonneg _ (S.gapO k))


end MixedIslIsolated

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
