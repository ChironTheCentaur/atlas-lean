/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

/-!
# 3D Limiting Carleman Weights, necessity direction: coordinate Ricci identity (AH83, rung N2)

Second file of AH83. The first (`LimitingCarlemanWeightObstruction3D`) proves CTA ⇒ LCW and
computes the Cotton–York tensor of Nil and of a product metric; the theorem "Nil has no LCW"
there still takes the necessity direction "LCW ⇒ `det CY = 0`" ([AFGR] Thm 1.6) as the
hypothesis `DetCYNecessary`. This file starts discharging it, rung by rung.

## Rung N2 (this file): the coordinate Ricci identity

Everything is stated for an **abstract** torsion-free connection `Γ` (2× scaled, symmetric in its
lower indices) over commuting derivations `d`, then specialized to the Levi-Civita connection
`chr2 M` of a `Metric3` with symmetric `g`. Scale conventions as in the first file:

* `cov2 d Γ ω j k = 2 ∇_j ω_k = 2 ∂_j ω_k - (2Γ)^p_jk ω_p`;
* `cov4 d Γ ω i j k = 4 ∇_i ∇_j ω_k`;
* `riem4 d Γ l k i j = 4 R^l_{kij}`, with
  `R^l_{kij} = ∂_i Γ^l_jk - ∂_j Γ^l_ik + Γ^l_ip Γ^p_jk - Γ^l_jp Γ^p_ik`.

Main results:

* `ricci_identity` (abstract) / `ricci_identity_chr2` (Levi-Civita):
  `∇_i∇_j ω_k - ∇_j∇_i ω_k = -R^l_{kij} ω_l` for every covector `ω`.
* `ric4_eq_sum_riem4`: the file-1 Ricci tensor `ric4` is the contraction `R_jk = R^p_{jpk}`.
* `riem4_contract_of_parallel`: if `∇ω = 0` then `R^l_{kij} ω_l = 0` (input of rung N3).
* `Metric3.DCommute` holds for every `MvPolynomial`/`pderiv` instance, so for `nilM`, `prodM`.

New hypotheses introduced (both true for the polynomial and the smooth models): the coordinate
derivations commute (`Metric3.DCommute`), and `g` is symmetric (`Metric3.GSymm`).

## Not proved here (rungs N1, N3, N4, N5 of the handoff)

The necessity direction itself is still open: `DetCYNecessary` remains a hypothesis.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-! ### Abstract connection -/

/-- `2 ∇_j ω_k = 2 ∂_j ω_k - (2Γ)^p_jk ω_p`. -/
def cov2 (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R) (ω : Fin 3 → R)
    (j k : Fin 3) : R :=
  2 * d j (ω k) - ∑ p, Γ p j k * ω p

/-- `4 ∇_i ∇_j ω_k = 2 ∂_i (2∇ω)_jk - (2Γ)^p_ij (2∇ω)_pk - (2Γ)^p_ik (2∇ω)_jp`. -/
def cov4 (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R) (ω : Fin 3 → R)
    (i j k : Fin 3) : R :=
  2 * d i (cov2 d Γ ω j k) - ∑ p, (Γ p i j * cov2 d Γ ω p k + Γ p i k * cov2 d Γ ω j p)

/-- `4 R^l_{kij}`, `R^l_{kij} = ∂_i Γ^l_jk - ∂_j Γ^l_ik + Γ^l_ip Γ^p_jk - Γ^l_jp Γ^p_ik`. -/
def riem4 (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R) (l k i j : Fin 3) : R :=
  2 * (d i (Γ l j k) - d j (Γ l i k)) + ∑ p, (Γ l i p * Γ p j k - Γ l j p * Γ p i k)

lemma derivation_two (D : Derivation ℝ R R) : D (2 : R) = 0 := by
  simpa using D.map_natCast 2

lemma derivation_two_mul (D : Derivation ℝ R R) (x : R) : D (2 * x) = 2 * D x := by
  rw [Derivation.leibniz, derivation_two, smul_zero, add_zero, smul_eq_mul]

/-- **Coordinate Ricci identity** (abstract torsion-free connection over commuting derivations):
`4(∇_i∇_j ω_k - ∇_j∇_i ω_k) = -(4R^l_{kij}) ω_l`. -/
theorem ricci_identity (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (hd : ∀ i j x, d i (d j x) = d j (d i x)) (hΓ : ∀ p i j, Γ p i j = Γ p j i)
    (ω : Fin 3 → R) (i j k : Fin 3) :
    cov4 d Γ ω i j k - cov4 d Γ ω j i k = -∑ l, riem4 d Γ l k i j * ω l := by
  simp only [cov4, cov2, riem4, map_sub, map_add, derivation_two, Derivation.leibniz,
    smul_eq_mul, Fin.sum_univ_three, hd j i, hΓ 0 j i, hΓ 1 j i, hΓ 2 j i]
  ring

/-- If `ω` is parallel (`∇ω = 0`), the curvature annihilates it: `R^l_{kij} ω_l = 0`. -/
theorem riem4_contract_of_parallel (d : Fin 3 → Derivation ℝ R R)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (hd : ∀ i j x, d i (d j x) = d j (d i x)) (hΓ : ∀ p i j, Γ p i j = Γ p j i)
    (ω : Fin 3 → R) (hω : ∀ j k, cov2 d Γ ω j k = 0) (k i j : Fin 3) :
    ∑ l, riem4 d Γ l k i j * ω l = 0 := by
  have h := ricci_identity d Γ hd hΓ ω i j k
  simp only [cov4, hω, mul_zero, map_zero, zero_add, Finset.sum_const_zero,
    sub_self] at h
  exact neg_eq_zero.mp h.symm

/-! ### The Levi-Civita connection of a `Metric3` -/

/-- The coordinate derivations commute (true for `pderiv` and for partials of smooth functions). -/
def Metric3.DCommute (M : Metric3 R) : Prop := ∀ i j x, M.d i (M.d j x) = M.d j (M.d i x)

/-- The metric matrix is symmetric. -/
def Metric3.GSymm (M : Metric3 R) : Prop := ∀ i j, M.g i j = M.g j i

/-- The Levi-Civita Christoffel symbols are symmetric in the lower indices. -/
theorem chr2_symm (M : Metric3 R) (hg : M.GSymm) (k i j : Fin 3) :
    chr2 M k i j = chr2 M k j i := by
  simp only [chr2, hg i j]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- **Ricci identity for the Levi-Civita connection** of `M`. -/
theorem ricci_identity_chr2 (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (ω : Fin 3 → R)
    (i j k : Fin 3) :
    cov4 M.d (chr2 M) ω i j k - cov4 M.d (chr2 M) ω j i k =
      -∑ l, riem4 M.d (chr2 M) l k i j * ω l :=
  ricci_identity M.d (chr2 M) hd (chr2_symm M hg) ω i j k

/-- The Ricci tensor `ric4` of the first file is the contraction `R_jk = R^p_{jpk}`. -/
theorem ric4_eq_sum_riem4 (M : Metric3 R) (hg : M.GSymm) (j k : Fin 3) :
    ric4 M j k = ∑ p, riem4 M.d (chr2 M) p j p k := by
  have hs := chr2_symm M hg
  simp only [ric4, riem4, Fin.sum_univ_three, hs 0 k j, hs 1 k j, hs 2 k j, hs 0 0 j, hs 1 1 j,
    hs 2 2 j, hs 0 1 j, hs 0 2 j, hs 1 0 j, hs 1 2 j, hs 2 0 j, hs 2 1 j]
  ring

/-- Parallel covector of a `Metric3`: `R^l_{kij} ω_l = 0`. -/
theorem riem4_chr2_contract_of_parallel (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm)
    (ω : Fin 3 → R) (hω : ∀ j k, cov2 M.d (chr2 M) ω j k = 0) (k i j : Fin 3) :
    ∑ l, riem4 M.d (chr2 M) l k i j * ω l = 0 :=
  riem4_contract_of_parallel M.d (chr2 M) hd (chr2_symm M hg) ω hω k i j

/-! ### The polynomial models satisfy the new hypotheses -/

theorem nilM_dCommute : nilM.DCommute := fun i j x => pderiv_comm i j x

theorem prodM_dCommute : prodM.DCommute := fun i j x => pderiv_comm i j x

theorem nilM_gSymm : nilM.GSymm := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

theorem prodM_gSymm : prodM.GSymm := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

end MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D
