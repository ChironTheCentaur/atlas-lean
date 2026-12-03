/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DCasimirPDE

/-!
# Radial positivity `c_k ≥ 0` of 3D blocks from Gegenbauer (reflection) positivity

`Bootstrap3DHighOrder` takes `hck_nonneg : ∀ k ≥ 2, 0 ≤ c_k` as a structure field of every block,
and `Bootstrap3DCasimirPDE` keeps it. Hogervorst–Rychkov (2013, §4) prove it from reflection
positivity in radial quantization: in `ρ = r e^{iθ}` a unitary block is
`g = ∑_n r^{Δ + n} ∑_j B_{n,j} P_j(cos θ)` (`d = 3`, so the Gegenbauer polynomials are Legendre),
where `B_{n,j}` is the squared norm of the level-`n`, spin-`j` part of a state, so `B_{n,j} ≥ 0`.
This module turns that statement, written on the formal `(ρ, ρ̄)` series of
`Bootstrap3DCasimirPDE`, into `c_k ≥ 0`, and proves the first nontrivial case outright.

* `legCoeff j m`: the coefficient of `e^{imθ}` in `P_j(cos θ)`,
  `α_{(j+m)/2} α_{(j-m)/2}` with `α_k = binom(2k, k) / 4^k`; `legCoeff_nonneg`.
* `CasimirFormalBlock.GegenbauerPositive F`: every level of `F` is a nonnegative combination of
  the Legendre rows `legCoeff j ·`, `j ≤ ℓ + n` (the Hogervorst–Rychkov form).
  `levelSum_nonneg_of_gegenbauerPositive`: then every diagonal level sum is `≥ 0`, so every
  `c_k = levelSum (2k)` is `≥ 0`.
* `casimirResonant Δ ℓ`: some level-`n ≥ 1` Gegenbauer degree `j ≤ ℓ + n` has the same quadratic
  Casimir eigenvalue. Off these points a formal spin-`ℓ` solution is unique up to scale, so the
  named Prop `RadialGegenbauerPositivity ℓ` (every formal solution with `levelSum 0 > 0` at a
  non-resonant unitary point is Gegenbauer positive) is exactly the Hogervorst–Rychkov theorem.
  At resonances uniqueness fails (`casimirResonant_unitarity`: the bound `Δ = ℓ + 1` itself is
  resonant for `ℓ ≥ 1`), so there positivity stays a hypothesis on the individual block.
* Proved with no hypothesis: `one_le_casimir3d_b4` (`b_4 ≥ 1` on the whole unitarity region,
  every spin), hence `levelSum_zero_le_levelSum_four` for spins `0, 2, 4` (off the spin-`4`
  resonance `Δ = 11/2`): `0 < c_0 ≤ c_2` from the Casimir equation alone.
* `bootstrap3d_ising_lambda7_rp_gap_and_nu_bound`: the `Δ_ε < 73/50`, `ν < 50/77` bound of
  `Bootstrap3DCasimirPDE` for blocks with no `hck_nonneg` field; `c_k ≥ 0` is derived from
  `RadialGegenbauerPositivity` and assumed only for blocks at a Casimir resonance.

## What is and is not proved

The reflection-positivity argument itself (the Hilbert space of radial quantization, the
`SO(4,1)` Gram matrices of descendants, and the identification of the block with the formal
series) is not formalised: it is the named Prop. The quadratic Casimir equation alone cannot give
`c_k ≥ 0`: the equations are linear (so `-F` is a solution), and at resonances they admit extra
solutions. Below unitarity the conclusion is false (outside Lean, the exact solution has
`c_3 < 0` at the scalar `Δ = 1/4`, and negative `B_{2,0}` at `Δ = 2.5, ℓ = 2`), so the unitarity
hypothesis in the Prop is used. What Lean proves unconditionally is `c_2 ≥ c_0 > 0` for spins
`0, 2, 4`.
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. Legendre rows and the Gegenbauer-positive form of a formal block -/

section Legendre

/-- `α_k = binom(2k, k) / 4^k`, the coefficients of `(1 - x)^{-1/2}`. -/
def legAlpha (k : ℕ) : ℝ := ((2 * k).choose k : ℝ) / 4 ^ k

theorem legAlpha_nonneg (k : ℕ) : 0 ≤ legAlpha k := by
  unfold legAlpha
  positivity

/-- Coefficient of `e^{imθ}` in the Legendre polynomial `P_j(cos θ)`:
`P_j(cos θ) = ∑_{k=0}^{j} α_k α_{j-k} e^{i(j - 2k)θ}`. With `ρ = r e^{iθ}`, the monomial
`ρ^{(Δ+n+m)/2} ρ̄^{(Δ+n-m)/2}` is `r^{Δ+n} e^{imθ}`, so a level-`n` row `a n ·` of a formal block
is a combination of these rows. -/
def legCoeff (j : ℕ) (m : ℤ) : ℝ :=
  if |m| ≤ (j : ℤ) ∧ Even ((j : ℤ) + m) then
    legAlpha (((j : ℤ) + m) / 2).toNat * legAlpha (((j : ℤ) - m) / 2).toNat
  else 0

theorem legCoeff_nonneg (j : ℕ) (m : ℤ) : 0 ≤ legCoeff j m := by
  unfold legCoeff
  split_ifs
  · exact mul_nonneg (legAlpha_nonneg _) (legAlpha_nonneg _)
  · exact le_rfl

/-- **Gegenbauer positivity** (Hogervorst–Rychkov form) of a formal spin-`ℓ` block: at every
level `n` the row `m ↦ a n m` is `∑_{j ≤ ℓ + n} B_{n,j} · legCoeff j m` with all `B_{n,j} ≥ 0`.
Reflection positivity gives `B_{n,j}` as a squared norm. -/
def CasimirFormalBlock.GegenbauerPositive {Δ : ℝ} {ℓ : ℕ} (F : CasimirFormalBlock Δ ℓ) : Prop :=
  ∀ n : ℕ, ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧
    ∀ m : ℤ, F.a n m = ∑ j ∈ Finset.range (ℓ + n + 1), B j * legCoeff j m

/-- Gegenbauer positivity makes every diagonal level sum nonnegative. -/
theorem CasimirFormalBlock.levelSum_nonneg_of_gegenbauerPositive {Δ : ℝ} {ℓ : ℕ}
    (F : CasimirFormalBlock Δ ℓ) (hF : F.GegenbauerPositive) (n : ℕ) : 0 ≤ F.levelSum n := by
  obtain ⟨B, hB, ha⟩ := hF n
  unfold CasimirFormalBlock.levelSum
  refine Finset.sum_nonneg fun k _ => ?_
  rw [ha]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hB j) (legCoeff_nonneg j _)

end Legendre

/-! ## B. Resonances and the named Prop -/

section Resonance

/-- A quadratic-Casimir resonance: for some level `n ≥ 1` and Gegenbauer degree `j ≤ ℓ + n`,
`casimir3d (Δ + n) j = casimir3d Δ ℓ`. Off these points the level-by-level Casimir recursion
determines a formal spin-`ℓ` solution from its level-`0` row, which is a multiple of the
Legendre row of degree `ℓ`; so the solution is unique up to scale. (Parity of `j` is not
imposed, which only enlarges the excluded set.) -/
def casimirResonant (Δ : ℝ) (ℓ : ℕ) : Prop :=
  ∃ n j : ℕ, 1 ≤ n ∧ j ≤ ℓ + n ∧ casimir3d (Δ + n) j = casimir3d Δ ℓ

/-- Level-2 resonances of `Bootstrap3DCasimirPDE` are resonances. -/
theorem casimirResonant_of_b2Resonant {Δ : ℝ} {ℓ : ℕ} (h : casimirB2Resonant Δ ℓ) :
    casimirResonant Δ ℓ := by
  obtain ⟨j, hj, _, h4⟩ := h
  refine ⟨2, j, by norm_num, by omega, ?_⟩
  push_cast
  exact casimirB2Resonant_casimir_eq h4

/-- The unitarity bound `Δ = ℓ + 1` is resonant for `ℓ ≥ 1` (the conserved-current null state
at level `1`, degree `ℓ - 1`). -/
theorem casimirResonant_unitarity {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    casimirResonant ((ℓ : ℝ) + 1) ℓ := by
  refine ⟨1, ℓ - 1, le_rfl, by omega, ?_⟩
  have hc : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub hℓ]; norm_num
  unfold casimir3d
  rw [hc]
  push_cast
  ring

/-- Spin `4` at `Δ = 11/2` is resonant. -/
theorem casimirResonant_spin4 : casimirResonant (11 / 2) 4 :=
  casimirResonant_of_b2Resonant casimirB2Resonant_spin4

/-- **Named Prop (Hogervorst–Rychkov 2013, reflection positivity in radial quantization).** At
every non-resonant unitary point, a formal spin-`ℓ` Casimir solution normalised by
`levelSum 0 > 0` is Gegenbauer positive. Off resonances such a solution is the true block times
`levelSum 0`, and the true block has `B_{n,j} ≥ 0` because `B_{n,j}` is a squared norm of a
level-`n`, spin-`j` descendant component. Not proved here. -/
def RadialGegenbauerPositivity (ℓ : ℕ) : Prop :=
  ∀ Δ : ℝ, ((ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) →
    ¬ casimirResonant Δ ℓ → ∀ F : CasimirFormalBlock Δ ℓ, 0 < F.levelSum 0 → F.GegenbauerPositive

/-- From the named Prop: every diagonal level sum of a non-resonant unitary formal block is
nonnegative. -/
theorem CasimirFormalBlock.levelSum_nonneg {Δ : ℝ} {ℓ : ℕ} (hRP : RadialGegenbauerPositivity ℓ)
    (hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ))
    (hres : ¬ casimirResonant Δ ℓ) (F : CasimirFormalBlock Δ ℓ) (h0 : 0 < F.levelSum 0)
    (n : ℕ) : 0 ≤ F.levelSum n :=
  F.levelSum_nonneg_of_gegenbauerPositive (hRP Δ hunit hres F h0) n

end Resonance

/-! ## C. `c_2 ≥ c_0` with no hypothesis: `b_4 ≥ 1` on the unitarity region -/

section B4

/-- The spin part of `b_4`'s numerator is nonnegative above the unitarity bound: with
`t = Δ - ℓ - 1`, every coefficient of `(Δ + 2)²(7Δ + 3) - (7Δ + 2) ℓ(ℓ + 1)` in `(t, ℓ)` is
nonnegative. -/
theorem casimir3d_b4_spinFactor_nonneg {Δ L : ℝ} (hL : 0 ≤ L) (hΔ : L + 1 ≤ Δ) :
    0 ≤ (Δ + 2) ^ 2 * (7 * Δ + 3) - (7 * Δ + 2) * L * (L + 1) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ Δ = L + 1 + t := ⟨Δ - L - 1, by linarith, by ring⟩
  have h : (L + 1 + t + 2) ^ 2 * (7 * (L + 1 + t) + 3) - (7 * (L + 1 + t) + 2) * L * (L + 1) =
      14 * L ^ 2 * t + 36 * L ^ 2 + 21 * L * t ^ 2 + 97 * L * t + 114 * L + 7 * t ^ 3 +
        52 * t ^ 2 + 123 * t + 90 := by ring
  rw [h]
  positivity

/-- **`b_4 ≥ 1` on the whole 3D unitarity region**, every spin. -/
theorem one_le_casimir3d_b4 {Δ : ℝ} {ℓ : ℕ}
    (hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) :
    1 ≤ casimir3d_b4 Δ ℓ := by
  rcases hunit with ⟨rfl, hΔ⟩ | ⟨hl, _, hΔ⟩
  · rw [casimir3d_b4_scalar_exact hΔ]
    have h1 : 0 < Δ + 1 := by linarith
    have h2 : 0 < Δ + 2 := by linarith
    have h3 : 0 < Δ + 3 := by linarith
    have h4 : 0 < 2 * Δ - 1 := by linarith
    have h5 : 0 < 2 * Δ + 1 := by linarith
    have h7 : 0 < 7 * Δ + 3 := by linarith
    have : 0 ≤ (Δ - 1) ^ 2 * (Δ + 2) * (7 * Δ + 3) /
        (2 * (Δ + 1) * (Δ + 3) * (2 * Δ - 1) * (2 * Δ + 1)) := by positivity
    linarith
  · unfold casimir3d_b4
    have hL : (2 : ℝ) ≤ ℓ := by exact_mod_cast hl
    have hQ := casimir3d_b4_spinFactor_nonneg (by linarith : (0 : ℝ) ≤ ℓ) hΔ
    have ha : 0 ≤ Δ - 1 := by linarith
    have hb : 0 ≤ Δ + (ℓ : ℝ) := by linarith
    have hc : 0 ≤ Δ - (ℓ : ℝ) - 1 := by linarith
    have hd1 : 0 < Δ + (ℓ : ℝ) + 1 := by linarith
    have hd2 : 0 < Δ + (ℓ : ℝ) + 3 := by linarith
    have hd3 : 0 < 2 * Δ - 1 := by linarith
    have hd4 : 0 < 2 * Δ + 1 := by linarith
    have hd5 : 0 < Δ - (ℓ : ℝ) := by linarith
    have hd6 : 0 < Δ - (ℓ : ℝ) + 2 := by linarith
    have : 0 ≤ (Δ - 1) * (Δ + (ℓ : ℝ)) * (Δ - (ℓ : ℝ) - 1) *
        ((Δ + 2) ^ 2 * (7 * Δ + 3) - (7 * Δ + 2) * (ℓ : ℝ) * ((ℓ : ℝ) + 1)) /
      (2 * (Δ + (ℓ : ℝ) + 1) * (Δ + (ℓ : ℝ) + 3) * (2 * Δ - 1) * (2 * Δ + 1) *
        (Δ - (ℓ : ℝ)) * (Δ - (ℓ : ℝ) + 2)) := by
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hQ
      · positivity
    linarith

/-- **`c_0 ≤ c_2` from the Casimir equation alone**, spins `0, 2, 4`, every non-resonant
unitary `Δ` (only the spin-`4` resonance `Δ = 11/2` is excluded; resonances where `b_4` is still
forced, such as `Δ = ℓ + 1`, are allowed): a formal
solution with `levelSum 0 ≥ 0` has `levelSum 0 ≤ levelSum 4`. -/
theorem CasimirFormalBlock.levelSum_zero_le_levelSum_four {Δ : ℝ} {ℓ : ℕ}
    (hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)) (hℓ : ℓ ≤ 4)
    (hres : ℓ = 4 → Δ ≠ 11 / 2) (F : CasimirFormalBlock Δ ℓ) (h0 : 0 ≤ F.levelSum 0) :
    F.levelSum 0 ≤ F.levelSum 4 := by
  have hb := one_le_casimir3d_b4 hunit
  have h4 : F.levelSum 4 = casimir3d_b4 Δ ℓ * F.levelSum 0 := by
    rcases hunit with ⟨rfl, hΔ⟩ | ⟨hl, ⟨k, hk⟩, hΔ⟩
    · exact F.levelSum_four_eq_spin0 hΔ
    · rcases (by omega : ℓ = 2 ∨ ℓ = 4) with rfl | rfl
      · exact F.levelSum_four_eq_spin2 (by norm_num at hΔ; linarith)
      · exact F.levelSum_four_eq_spin4 (by norm_num at hΔ; linarith) (hres rfl)
  rw [h4]
  nlinarith

end B4

/-! ## D. Blocks without `hck_nonneg`, and the `Λ = 7` bound -/

section RadialPositivityBootstrap

/-- A `Λ = 7` unitary 3D block carrying a formal Casimir series, with **no** positivity field
for `c_k`, `k ≥ 2` (compare `Unitary3DBlockData7PDE.hck_nonneg`). -/
structure Unitary3DBlockData7RP (a Δ : ℝ) (ℓ : ℕ) where
  /-- Radial coefficients `c_k` in `g(x, 0) = ∑' k, c_k ρ(1/2 + x)^{Δ + 2k}`. -/
  c : ℕ → ℝ
  /-- 3D unitarity bound. -/
  hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)
  /-- `c_0 > 0`. -/
  hc0_pos : 0 < c 0
  /-- Summability of the radial-derivative series at `x = 0`. -/
  hsumm : ∀ r : Fin 8, Summable (fun k : ℕ => c k * iteratedDeriv r (radialPow (Δ + 2 * (k : ℝ))) 0)
  /-- The formal `(ρ, ρ̄)` Casimir solution. -/
  formal : CasimirFormalBlock Δ ℓ
  /-- On `z = z̄`, `c_k` is the coefficient of `ρ^{Δ + 2k}`. -/
  hc_diag : ∀ k : ℕ, c k = formal.levelSum (2 * k)

/-- `c_k ≥ 0` for every `k` off resonances, from the named Prop. -/
theorem Unitary3DBlockData7RP.ck_nonneg {a Δ : ℝ} {ℓ : ℕ} (B : Unitary3DBlockData7RP a Δ ℓ)
    (hRP : RadialGegenbauerPositivity ℓ) (hres : ¬ casimirResonant Δ ℓ) (k : ℕ) : 0 ≤ B.c k := by
  rw [B.hc_diag k]
  refine B.formal.levelSum_nonneg hRP B.hunit hres ?_ (2 * k)
  have h0 := B.hc_diag 0
  rw [mul_zero] at h0
  rw [← h0]
  exact B.hc0_pos

/-- `c_0 ≤ c_2` for spins `0, 2, 4` off resonances, with no hypothesis. -/
theorem Unitary3DBlockData7RP.c0_le_c2 {a Δ : ℝ} {ℓ : ℕ} (B : Unitary3DBlockData7RP a Δ ℓ)
    (hℓ : ℓ ≤ 4) (hres : ¬ casimirResonant Δ ℓ) : B.c 0 ≤ B.c 2 := by
  have h0 := B.hc_diag 0
  have h2 := B.hc_diag 2
  rw [mul_zero] at h0
  rw [h0, h2]
  refine B.formal.levelSum_zero_le_levelSum_four B.hunit hℓ ?_ (h0 ▸ B.hc0_pos.le)
  rintro rfl rfl
  exact hres casimirResonant_spin4

/-- Attach a positivity proof to get a `Bootstrap3DCasimirPDE` block. -/
def Unitary3DBlockData7RP.toPDE {a Δ : ℝ} {ℓ : ℕ} (B : Unitary3DBlockData7RP a Δ ℓ)
    (hck : ∀ k : ℕ, 2 ≤ k → 0 ≤ B.c k) : Unitary3DBlockData7PDE a Δ ℓ where
  c := B.c
  hunit := B.hunit
  hc0_pos := B.hc0_pos
  hck_nonneg := hck
  hsumm := B.hsumm
  formal := B.formal
  hc_diag := B.hc_diag

/-- A unitary `Λ = 7` crossing solution whose blocks carry formal Casimir series and no `c_k`
positivity field. Positivity (`hck_resonant`) and `c_1 = b_2 c_0` (`hc1_resonant`) are assumed
only for blocks at a Casimir resonance. -/
structure Unitary3DCrossingSolution7RP (a : ℝ) where
  /-- Index type of non-identity primaries. -/
  ι : Type*
  /-- Scaling dimensions. -/
  dim : ι → ℝ
  /-- Spins. -/
  spin : ι → ℕ
  /-- Squared OPE coefficients. -/
  weight : ι → ℝ
  /-- `λ² ≥ 0`. -/
  hweight_nonneg : ∀ i, 0 ≤ weight i
  /-- Block data with a formal Casimir series. -/
  block : ∀ i, Unitary3DBlockData7RP a (dim i) (spin i)
  /-- `c_k ≥ 0` (`k ≥ 2`) at Casimir resonances only. -/
  hck_resonant : ∀ i, casimirResonant (dim i) (spin i) → ∀ k : ℕ, 2 ≤ k → 0 ≤ (block i).c k
  /-- `c_1 = b_2 c_0` at level-2 resonances only. -/
  hc1_resonant : ∀ i, casimirB2Resonant (dim i) (spin i) →
    (block i).c 1 = casimir3d_b2 (dim i) (spin i) * (block i).c 0
  /-- Summability of the weighted crossing sum. -/
  hsumm : ∀ j : Fin 10, Summable (fun i => weight i *
    crossing3dVec7 a (casimir3d (dim i) (spin i))
      (fun r => ∑' k : ℕ, (block i).c k * iteratedDeriv r (radialPow (dim i + 2 * (k : ℝ))) 0) j)
  /-- The `Λ = 7` crossing equation. -/
  hcrossing : ∀ j : Fin 10, identity3dCrossingVec7 a j + ∑' i, weight i *
    crossing3dVec7 a (casimir3d (dim i) (spin i))
      (fun r => ∑' k : ℕ, (block i).c k * iteratedDeriv r (radialPow (dim i + 2 * (k : ℝ))) 0) j = 0

/-- Every block of the solution has `c_k ≥ 0` for `k ≥ 2`, given the named Prop. -/
theorem Unitary3DCrossingSolution7RP.ck_nonneg {a : ℝ} (S : Unitary3DCrossingSolution7RP a)
    (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ) (i : S.ι) (k : ℕ) (hk : 2 ≤ k) :
    0 ≤ (S.block i).c k := by
  by_cases hres : casimirResonant (S.dim i) (S.spin i)
  · exact S.hck_resonant i hres k hk
  · exact (S.block i).ck_nonneg (hRP _) hres k

/-- The solution as a `Bootstrap3DCasimirPDE` solution, with `hck_nonneg` derived. -/
def Unitary3DCrossingSolution7RP.toPDE {a : ℝ} (S : Unitary3DCrossingSolution7RP a)
    (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ) : Unitary3DCrossingSolution7PDE a where
  ι := S.ι
  dim := S.dim
  spin := S.spin
  weight := S.weight
  hweight_nonneg := S.hweight_nonneg
  block i := (S.block i).toPDE (S.ck_nonneg hRP i)
  hsumm := S.hsumm
  hcrossing := S.hcrossing
  hc1_resonant := S.hc1_resonant

/-- **Headline (`Δ_ε < 1.46`, `ν < 0.6494`) without `hck_nonneg`:** every unitary `Λ = 7`
formal-series crossing solution at `Δ_σ = 51815 / 100000` has a scalar with `Δ_ε < 73 / 50` and
`1 / (3 - Δ_ε) < 50 / 77`, given the named Props `CasimirFormalB2Exact ℓ` (even `ℓ ≥ 6`) and
`RadialGegenbauerPositivity ℓ`. Compared with `bootstrap3d_ising_lambda7_pde_gap_and_nu_bound`,
the blocks have no `c_k ≥ 0` field; it is derived off resonances and assumed only at them. -/
theorem bootstrap3d_ising_lambda7_rp_gap_and_nu_bound
    (hP : ∀ ℓ : ℕ, 6 ≤ ℓ → Even ℓ → CasimirFormalB2Exact ℓ)
    (hRP : ∀ ℓ : ℕ, RadialGegenbauerPositivity ℓ)
    (S : Unitary3DCrossingSolution7RP ising3dDeltaSigma) :
    ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (73 : ℝ) / 50 ∧
      1 / (3 - S.dim i) < (50 : ℝ) / 77 :=
  bootstrap3d_ising_lambda7_pde_gap_and_nu_bound hP (S.toPDE hRP)

end RadialPositivityBootstrap

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
