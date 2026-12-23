/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Real.Sqrt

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

## Rung N1 (this file): conformal invariance, and unit gradient ⇒ `Hess φ = 0`

* `d_ginv`: `∂_k g^{-1} = -g^{-1} (∂_k g) g^{-1}`; `ginv_symm`.
* `pbracket_hess`: `{a, b} = 4 [Hess φ(ξ♯, ξ♯) + Hess φ(∇φ, ∇φ)]` identically
  (`hess2 = 2 Hess φ = cov2` applied to `dφ`); `hess2_vecN`: `2 Hess φ(∂_k, ∇φ) = ∂_k |dφ|²`.
* `pbracket_conformal`, `isLCW_conformal_iff`: for `g'^{-1} = u g^{-1}` with `u ≠ 0` at every
  point, `a' = u a`, `b' = u b`, `{a', b'} = u²{a, b} + (…) a + (…) b`, so `φ` is an LCW for `g'`
  iff it is one for `g` ([DKSU] §2).
* `hess2_eq_zero_of_isLCW`: if `g^{-1}` is positive definite at every point (`Metric3.PosDef`),
  `|dφ|_g = 1` and `φ` is an LCW, then `Hess_g φ = 0` at every point. The pointwise linear
  algebra is `real_core`.

## Not proved here (rungs N3, N4, N5 of the handoff)

The necessity direction itself is still open: `DetCYNecessary` remains a hypothesis.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MvPolynomial Matrix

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

/-! ### Rung N1: conformal invariance of the LCW condition, and unit gradient ⇒ `Hess = 0` -/

/-- Real core of N1: a symmetric form `K` with `K n = 0` that vanishes on the unit `G`-sphere of
`n^⊥` (with `G` positive definite) is zero. -/
theorem real_core (G K : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) (hKs : Kᵀ = K)
    (hpos : ∀ ξ, ξ ≠ 0 → 0 < ξ ⬝ᵥ G *ᵥ ξ) (hn : n ⬝ᵥ G *ᵥ n = 1) (hKn : K *ᵥ n = 0)
    (hC : ∀ ξ, ξ ⬝ᵥ G *ᵥ ξ = 1 → ξ ⬝ᵥ G *ᵥ n = 0 → ξ ⬝ᵥ K *ᵥ ξ = 0) : K = 0 := by
  -- step 1: K vanishes on the whole `G`-orthogonal plane of `n`
  have hP : ∀ η, η ⬝ᵥ G *ᵥ n = 0 → η ⬝ᵥ K *ᵥ η = 0 := by
    intro η hη
    by_cases h0 : η = 0
    · simp [h0]
    have hc := hpos η h0
    set c := η ⬝ᵥ G *ᵥ η
    have hs : (Real.sqrt c)⁻¹ ^ 2 * c = 1 := by
      rw [inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']
    have h1 := hC ((Real.sqrt c)⁻¹ • η)
      (by simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; rw [← hs]; ring)
      (by simp only [smul_dotProduct, hη, smul_zero])
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
    have hne : (Real.sqrt c)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hc).ne'
    have := mul_eq_zero.mp h1
    rcases this with h | h
    · exact absurd h hne
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hne
      · exact h
  -- step 2: K vanishes as a quadratic form
  have hsymm : ∀ v w, v ⬝ᵥ K *ᵥ w = w ⬝ᵥ K *ᵥ v := by
    intro v w
    rw [dotProduct_mulVec, ← mulVec_transpose, hKs, dotProduct_comm]
  have hQ : ∀ ξ, ξ ⬝ᵥ K *ᵥ ξ = 0 := by
    intro ξ
    set t := ξ ⬝ᵥ G *ᵥ n
    have hη : (ξ - t • n) ⬝ᵥ G *ᵥ n = 0 := by
      rw [sub_dotProduct, smul_dotProduct, hn, smul_eq_mul, mul_one, sub_self]
    have h := hP _ hη
    have e : ξ = (ξ - t • n) + t • n := by abel
    rw [e, mulVec_add, mulVec_smul, hKn, smul_zero, add_zero, add_dotProduct, smul_dotProduct,
      hsymm n, h, zero_add, smul_eq_mul]
    simp [hKn]
  -- step 3: polarization
  have hB : ∀ a b, Pi.single a 1 ⬝ᵥ K *ᵥ Pi.single b 1 = K a b := by
    intro a b; simp [mulVec_single]
  ext i j
  have hij := hQ (Pi.single i 1 + Pi.single j 1)
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hB, hB, hB, hB] at hij
  have hii := hQ (Pi.single i 1); rw [hB] at hii
  have hjj := hQ (Pi.single j 1); rw [hB] at hjj
  have hs := congrFun (congrFun hKs i) j
  simp only [transpose_apply] at hs
  simp only [Matrix.zero_apply]
  linarith
theorem ginv_mul_g (M : Metric3 R) : M.ginv * M.g = 1 := mul_eq_one_comm.mp M.mul_ginv

theorem ginv_symm (M : Metric3 R) (hg : M.GSymm) (i j : Fin 3) : M.ginv i j = M.ginv j i := by
  have hT : M.gᵀ = M.g := Matrix.ext fun i j => hg j i
  have h1 : M.ginvᵀ * M.g = 1 := by
    rw [← hT, ← Matrix.transpose_mul, M.mul_ginv, Matrix.transpose_one]
  have h2 : M.ginvᵀ = M.ginv := by
    calc M.ginvᵀ = M.ginvᵀ * (M.g * M.ginv) := by rw [M.mul_ginv, Matrix.mul_one]
      _ = M.ginv := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  simpa using congrFun (congrFun h2 j) i

/-- Entrywise derivative of a matrix. -/
def dMat (D : Derivation ℝ R R) (A : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => D (A i j)

lemma dMat_mul (D : Derivation ℝ R R) (A B : Matrix (Fin 3) (Fin 3) R) :
    dMat D (A * B) = dMat D A * B + A * dMat D B := by
  ext i j
  simp only [dMat, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

lemma dMat_one (D : Derivation ℝ R R) : dMat D (1 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  ext i j
  simp only [dMat, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
  split_ifs <;> simp

theorem dMat_ginv (M : Metric3 R) (k : Fin 3) :
    dMat (M.d k) M.ginv = -(M.ginv * dMat (M.d k) M.g * M.ginv) := by
  have h := dMat_mul (M.d k) M.g M.ginv
  rw [M.mul_ginv, dMat_one] at h
  have h' : M.g * dMat (M.d k) M.ginv = -(dMat (M.d k) M.g * M.ginv) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h.symm
  calc dMat (M.d k) M.ginv = M.ginv * M.g * dMat (M.d k) M.ginv := by
        rw [ginv_mul_g, Matrix.one_mul]
    _ = -(M.ginv * dMat (M.d k) M.g * M.ginv) := by
        rw [Matrix.mul_assoc, h', Matrix.mul_neg, Matrix.mul_assoc]

theorem d_ginv (M : Metric3 R) (k i j : Fin 3) :
    M.d k (M.ginv i j) = -∑ q, (∑ p, M.ginv i p * M.d k (M.g p q)) * M.ginv q j := by
  have h := congrFun (congrFun (dMat_ginv M k) i) j
  simpa [dMat, Matrix.mul_apply] using h

/-- `2 Hess f = 2 ∇ df`. -/
def hess2 (M : Metric3 R) (f : R) (i j : Fin 3) : R := cov2 M.d (chr2 M) (fun k => M.d k f) i j

def vecX (M : Metric3 R) (ξ : Fin 3 → ℝ) (i : Fin 3) : R := ∑ j, M.ginv i j * cst ξ j
def vecN (M : Metric3 R) (f : R) (i : Fin 3) : R := ∑ j, M.ginv i j * M.d j f

set_option maxHeartbeats 4000000 in
-- The brute-force `ring` normal form of this coordinate identity is large.
theorem pbracket_hess (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (f : R) (ξ : Fin 3 → ℝ) :
    pbracket M f ξ =
      2 * ∑ i, ∑ j, hess2 M f i j * (vecX M ξ i * vecX M ξ j + vecN M f i * vecN M f j) := by
  have hs := ginv_symm M hg
  simp only [pbracket, dξA, dxB, dxA, dξB, hess2, cov2, chr2, vecX, vecN, Fin.sum_univ_three,
    map_add, Derivation.leibniz, smul_eq_mul, d_ginv,
    hs 1 0, hs 2 0, hs 2 1, hg 1 0, hg 2 0, hg 2 1, hd 1 0, hd 2 0, hd 2 1]
  ring

theorem hess2_symm (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (f : R) (i j : Fin 3) :
    hess2 M f i j = hess2 M f j i := by
  simp only [hess2, cov2, hd i j, chr2_symm M hg _ i j]

set_option maxHeartbeats 4000000 in
-- The brute-force `ring` normal form of this coordinate identity is large.
theorem hess2_vecN (M : Metric3 R) (hg : M.GSymm) (f : R) (k : Fin 3) :
    ∑ j, hess2 M f k j * vecN M f j =
      M.d k (∑ i, ∑ j, M.ginv i j * M.d i f * M.d j f) := by
  have hs := ginv_symm M hg
  simp only [hess2, cov2, chr2, vecN, Fin.sum_univ_three, map_add, Derivation.leibniz,
    smul_eq_mul, d_ginv, hs 1 0, hs 2 0, hs 2 1, hg 1 0, hg 2 0, hg 2 1]
  ring

/-- **Conformal change of the LCW bracket.** If `g'^{-1} = u g^{-1}` (same coordinates), then
`a' = u a`, `b' = u b`, and `{a', b'} = u² {a, b} + (u {u, b}) a + (u {a, u}) b`. -/
theorem symA_conformal (M M' : Metric3 R) (u : R) (hd : M'.d = M.d)
    (hginv : ∀ i j, M'.ginv i j = u * M.ginv i j) (f : R) (ξ : Fin 3 → ℝ) :
    symA M' f ξ = u * symA M f ξ := by
  simp only [symA, hd, hginv, Fin.sum_univ_three]; ring

theorem symB_conformal (M M' : Metric3 R) (u : R) (hd : M'.d = M.d)
    (hginv : ∀ i j, M'.ginv i j = u * M.ginv i j) (f : R) (ξ : Fin 3 → ℝ) :
    symB M' f ξ = u * symB M f ξ := by
  simp only [symB, hd, hginv, Fin.sum_univ_three]; ring

set_option maxHeartbeats 4000000 in
-- The brute-force `ring` normal form of this coordinate identity is large.
theorem pbracket_conformal (M M' : Metric3 R) (u : R) (hd : M'.d = M.d)
    (hginv : ∀ i j, M'.ginv i j = u * M.ginv i j) (f : R) (ξ : Fin 3 → ℝ) :
    pbracket M' f ξ = u ^ 2 * pbracket M f ξ -
      u * (∑ k, M.d k u * dξB M f k) * symA M f ξ +
      u * (∑ k, dξA M ξ k * M.d k u) * symB M f ξ := by
  simp only [pbracket, dξA, dxB, dxA, dξB, symA, symB, hd, hginv, Fin.sum_univ_three, map_add,
    Derivation.leibniz, smul_eq_mul]
  ring

/-- **The LCW condition is conformally invariant** (for a conformal factor nonzero at every
point). -/
theorem isLCW_conformal_iff (M M' : Metric3 R) (u : R) (hd : M'.d = M.d)
    (hginv : ∀ i j, M'.ginv i j = u * M.ginv i j) (hu : ∀ ev : R →ₐ[ℝ] ℝ, ev u ≠ 0) (f : R) :
    IsLCW M' f ↔ IsLCW M f := by
  have hA := symA_conformal M M' u hd hginv f
  have hB := symB_conformal M M' u hd hginv f
  have hP := pbracket_conformal M M' u hd hginv f
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun ev => by simpa [hd] using h1 ev, fun ev ξ ha hb => ?_⟩
    have := h2 ev ξ (by rw [hA, map_mul, ha, mul_zero]) (by rw [hB, map_mul, hb, mul_zero])
    simp only [hP, map_add, map_sub, map_mul, map_pow, ha, hb, mul_zero, sub_zero,
      add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 (hu ev))
  · rintro ⟨h1, h2⟩
    refine ⟨fun ev => by simpa [hd] using h1 ev, fun ev ξ ha hb => ?_⟩
    rw [hA, map_mul] at ha; rw [hB, map_mul] at hb
    have ha' := (mul_eq_zero.mp ha).resolve_left (hu ev)
    have hb' := (mul_eq_zero.mp hb).resolve_left (hu ev)
    simp only [hP, map_add, map_sub, map_mul, map_pow, h2 ev ξ ha' hb', ha', hb', mul_zero,
      sub_zero, add_zero]

/-- `g^{-1}` is positive definite at every point. -/
def Metric3.PosDef (M : Metric3 R) : Prop :=
  ∀ (ev : R →ₐ[ℝ] ℝ) (ξ : Fin 3 → ℝ), ξ ≠ 0 → 0 < ∑ i, ∑ j, ev (M.ginv i j) * ξ i * ξ j

/-- **N1, unit-gradient case.** If `|df|_g = 1` and `f` is an LCW, then `Hess_g f = 0` at every
point. -/
theorem hess2_eq_zero_of_isLCW (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm)
    (hpos : M.PosDef) (f : R) (hunit : ∑ i, ∑ j, M.ginv i j * M.d i f * M.d j f = 1)
    (hL : IsLCW M f) (ev : R →ₐ[ℝ] ℝ) (i j : Fin 3) : ev (hess2 M f i j) = 0 := by
  have hs := ginv_symm M hg
  -- R-level facts
  have hHN : ∀ k, ∑ j, hess2 M f k j * vecN M f j = 0 := fun k => by
    rw [hess2_vecN M hg f k, hunit, Derivation.map_one_eq_zero]
  have hNN : ∑ i, ∑ j, hess2 M f i j * (vecN M f i * vecN M f j) = 0 := by
    have : ∀ i, ∑ j, hess2 M f i j * (vecN M f i * vecN M f j) = vecN M f i * 0 := fun i => by
      rw [← hHN i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp [this]
  have hPB : ∀ ξ, pbracket M f ξ = 2 * ∑ i, ∑ j, hess2 M f i j * (vecX M ξ i * vecX M ξ j) := by
    intro ξ
    rw [pbracket_hess M hd hg f ξ]
    simp only [mul_add, Finset.sum_add_distrib, hNN, add_zero]
  have hSA : ∀ ξ, symA M f ξ = ∑ i, ∑ j, M.ginv i j * (cst ξ i * cst ξ j) - 1 := by
    intro ξ; rw [← hunit]; simp only [symA, Fin.sum_univ_three]; ring
  -- real data at the point
  set Gm : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ev (M.ginv i j) with hGm
  set Hm : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ev (hess2 M f i j) with hHm
  set n : Fin 3 → ℝ := fun i => ev (M.d i f) with hn
  have ecst : ∀ (ξ : Fin 3 → ℝ) i, ev (cst ξ i) = ξ i := fun ξ i => ev.commutes _
  have hGs : Gmᵀ = Gm := Matrix.ext fun i j => by simp [hGm, hs j i]
  have hHs : Hmᵀ = Hm := Matrix.ext fun i j => by simp [hHm, hess2_symm M hd hg f j i]
  have hKs : (Gm * Hm * Gm)ᵀ = Gm * Hm * Gm := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hGs, hHs, Matrix.mul_assoc]
  have hposR : ∀ ξ : Fin 3 → ℝ, ξ ≠ 0 → 0 < ξ ⬝ᵥ Gm *ᵥ ξ := by
    intro ξ hξ
    have := hpos ev ξ hξ
    convert this using 1
    simp only [hGm, dotProduct, mulVec, Matrix.of_apply, Fin.sum_univ_three]; ring
  have hnn : n ⬝ᵥ Gm *ᵥ n = 1 := by
    have := congrArg ev hunit
    simp only [map_add, map_mul, map_one, Fin.sum_univ_three] at this
    rw [← this]
    simp only [hn, hGm, dotProduct, mulVec, Matrix.of_apply, Fin.sum_univ_three]; ring
  have hKn : (Gm * Hm * Gm) *ᵥ n = 0 := by
    have hv : Hm *ᵥ (Gm *ᵥ n) = 0 := by
      funext k
      have := congrArg ev (hHN k)
      simp only [vecN, map_add, map_mul, map_zero, Fin.sum_univ_three] at this
      simp only [Pi.zero_apply, ← this, hn, hGm, hHm, mulVec, dotProduct, Matrix.of_apply,
        Fin.sum_univ_three]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hC : ∀ ξ : Fin 3 → ℝ, ξ ⬝ᵥ Gm *ᵥ ξ = 1 → ξ ⬝ᵥ Gm *ᵥ n = 0 →
      ξ ⬝ᵥ (Gm * Hm * Gm) *ᵥ ξ = 0 := by
    intro ξ h1 h2
    have ha : ev (symA M f ξ) = 0 := by
      rw [hSA, map_sub, map_one, ← h1]
      simp only [map_add, map_mul, ecst, hGm, dotProduct, mulVec, Matrix.of_apply,
        Fin.sum_univ_three]; ring
    have hb : ev (symB M f ξ) = 0 := by
      have : ev (symB M f ξ) = 2 * (ξ ⬝ᵥ Gm *ᵥ n) := by
        simp only [symB, map_add, map_mul, map_ofNat, ecst, hn, hGm, dotProduct, mulVec,
          Matrix.of_apply, Fin.sum_univ_three]; ring
      rw [this, h2, mul_zero]
    have hp := hL.2 ev ξ ha hb
    rw [hPB, map_mul, map_ofNat] at hp
    have hp' : ev (∑ i, ∑ j, hess2 M f i j * (vecX M ξ i * vecX M ξ j)) = 0 :=
      (mul_eq_zero.mp hp).resolve_left two_ne_zero
    rw [← hp']
    simp only [vecX, map_add, map_mul, ecst, hGm, hHm, dotProduct, mulVec, Matrix.mul_apply,
      Matrix.of_apply, Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1]
    ring
  have hK := real_core Gm (Gm * Hm * Gm) n hKs hposR hnn hKn hC
  -- invert `Gm`
  set Gi : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ev (M.g i j) with hGi
  have hGiGm : Gi * Gm = 1 := by
    ext a b
    have := congrArg ev (congrFun (congrFun M.mul_ginv a) b)
    simp only [Matrix.mul_apply, map_sum, map_mul] at this
    simp only [hGi, hGm, Matrix.mul_apply, Matrix.of_apply, this]
    simp only [Matrix.one_apply]; split_ifs <;> simp
  have hGmGi : Gm * Gi = 1 := mul_eq_one_comm.mp hGiGm
  have hH0 : Hm = 0 := by
    calc Hm = (Gi * Gm) * Hm * (Gm * Gi) := by rw [hGiGm, hGmGi, Matrix.one_mul, Matrix.mul_one]
      _ = Gi * (Gm * Hm * Gm) * Gi := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hK, Matrix.mul_zero, Matrix.zero_mul]
  simpa [hHm] using congrFun (congrFun hH0 i) j
end MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D
