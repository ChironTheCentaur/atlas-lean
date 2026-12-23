/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.MvPolynomial.Funext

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

## Rung N3 (this file): a parallel unit covector forces `det CY = 0`

Hypotheses: `∇n = 0`, `|n|_g = 1`, and that points separate elements of `R`
(`Metric3.PointsSeparate`; proved for `R3` in `r3_pointsSeparate`).

* `covT2_g` (`∇g = 0`), `ricci_identity_two`, `bianchi_first`, `rlow_antisymm`: the lowered
  Riemann tensor `rlow` has the first-pair antisymmetry.
* `rlow_contract_parallel`: `N = n♯` is null in slots 1, 2 and 3 of `rlow`
  (slot 3 via first Bianchi: a tensor antisymmetric in one pair and symmetric in another is 0).
* `ric_shape` (pointwise; `decomp`, `cross_kernel`, `q_rank_one`, `adj_cross`) and
  `ric4_of_parallel`: `Ric = (scal/2)(g - n⊗n)`.
* `cotton32_of_parallel`: `32 C_kli = 2 s_k (g_li - 2 n_l n_i) - 2 s_l (g_ki - 2 n_k n_i)` with
  `s = ∂(4 scal)`; `cy64_mul_raise`: `g^{-1} s` is in the kernel of the Cotton–York matrix
  (`ε` kills `s ⊗ s`), so `det_cyAt_eq_zero_of_parallel`: `det CY = 0` at every point.
  The route does not need the contracted Bianchi identity.
* `prod_det_cyAt_eq_zero_via_parallel`: the hypotheses are met by the product metric (non-vacuity).
* `det_cyAt_eq_zero_of_isLCW_unit` (N1 + N3): an LCW with `|dφ|_g = 1` forces `det CY = 0`.

## Rung N5, part 1 (this file): assembly and Nil over any coordinate algebra

* `det_cyAt_eq_zero_of_isLCW`: an LCW whose `|dφ|²` is a unit forces `det CY = 0`, by passing to
  `g̃ = |dφ|² g` (`Metric3.rescale`; N1 conformal invariance; N1 + N3 for `g̃`) and back with the
  hypothesis `CottonDetConformal` (rung N4, proved in a separate file).
* `detCYNecessary_of_cottonDetConformal`: `DetCYNecessary M` (the hypothesis of
  `nil_not_isLCW_of_necessity`) holds when, in addition, nonvanishing functions are units
  (`UnitsOfNonvanishing R`).
* `nilOn C`: Nil over any algebra with a coordinate function (`Coord3`); `nilOn_det_cyAt`
  (`det CY = -65536`), `nilOn_posDef`, `nilOn_gSymm`.
* `nilOn_not_isLCW`: **Nil has no LCW** over any such algebra with commuting derivations,
  point separation and `UnitsOfNonvanishing`, conditional only on `CottonDetConformal` (N4).

## Not proved here

* `CottonDetConformal` (N4): proved in the Cotton thread's file, which removes it.
* A concrete algebra meeting the hypotheses of `nilOn_not_isLCW` (smooth functions on `ℝ³`:
  commuting partials, point separation, `1/u` smooth for nonvanishing `u`). `MvPolynomial` does
  NOT satisfy `UnitsOfNonvanishing`, so `nilM` itself is not covered.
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
/-! ### Rung N3, part 1: curvature of a metric with a parallel unit covector -/

/-- Lowered Christoffel symbols: `g_kp (2Γ)^p_ij = ∂_i g_jk + ∂_j g_ik - ∂_k g_ij`. -/
theorem chr2_lower (M : Metric3 R) (k i j : Fin 3) :
    ∑ p, M.g k p * chr2 M p i j =
      M.d i (M.g j k) + M.d j (M.g i k) - M.d k (M.g i j) := by
  have hX : ∀ l, (1 : Matrix (Fin 3) (Fin 3) R) k l = ∑ p, M.g k p * M.ginv p l := fun l => by
    rw [← M.mul_ginv, Matrix.mul_apply]
  simp only [chr2, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← hX, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `2 ∇_i T_jk` for a 2-tensor `T`. -/
def covT2 (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (T : Fin 3 → Fin 3 → R) (i j k : Fin 3) : R :=
  2 * d i (T j k) - ∑ p, (Γ p i j * T p k + Γ p i k * T j p)

/-- `4 ∇_i ∇_a T_jk`. -/
def covT4 (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (T : Fin 3 → Fin 3 → R) (i a j k : Fin 3) : R :=
  2 * d i (covT2 d Γ T a j k) - ∑ p, (Γ p i a * covT2 d Γ T p j k +
    Γ p i j * covT2 d Γ T a p k + Γ p i k * covT2 d Γ T a j p)

/-- **Metric compatibility**: `∇g = 0` for the Levi-Civita connection. -/
theorem covT2_g (M : Metric3 R) (hg : M.GSymm) (i j k : Fin 3) :
    covT2 M.d (chr2 M) M.g i j k = 0 := by
  have h1 := chr2_lower M k i j
  have h2 := chr2_lower M j i k
  simp only [covT2, Finset.sum_add_distrib]
  have e1 : ∑ p, chr2 M p i j * M.g p k = ∑ p, M.g k p * chr2 M p i j :=
    Finset.sum_congr rfl fun p _ => by rw [hg p k, mul_comm]
  have e2 : ∑ p, chr2 M p i k * M.g j p = ∑ p, M.g j p * chr2 M p i k :=
    Finset.sum_congr rfl fun p _ => by rw [mul_comm]
  rw [e1, e2, h1, h2, hg k j]
  ring

set_option maxHeartbeats 4000000 in
-- The brute-force `ring` normal form of this coordinate identity is large.
/-- **Ricci identity for 2-tensors.** -/
theorem ricci_identity_two (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (hd : ∀ i j x, d i (d j x) = d j (d i x)) (hΓ : ∀ p i j, Γ p i j = Γ p j i)
    (T : Fin 3 → Fin 3 → R) (i a j k : Fin 3) :
    covT4 d Γ T i a j k - covT4 d Γ T a i j k =
      -∑ p, (riem4 d Γ p j i a * T p k + riem4 d Γ p k i a * T j p) := by
  simp only [covT4, covT2, riem4, map_sub, map_add, derivation_two, Derivation.leibniz,
    smul_eq_mul, Fin.sum_univ_three, hd a i, hΓ 0 a i, hΓ 1 a i, hΓ 2 a i]
  ring

/-- **First Bianchi identity** (torsion-free). -/
theorem bianchi_first (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (hΓ : ∀ p i j, Γ p i j = Γ p j i) (l k i j : Fin 3) :
    riem4 d Γ l k i j + riem4 d Γ l i j k + riem4 d Γ l j k i = 0 := by
  simp only [riem4, Fin.sum_univ_three, hΓ l k i, hΓ l k j, hΓ l j i, hΓ 0 k i, hΓ 1 k i,
    hΓ 2 k i, hΓ 0 k j, hΓ 1 k j, hΓ 2 k j, hΓ 0 j i, hΓ 1 j i, hΓ 2 j i]
  ring

/-- Lowered Riemann tensor `4 R_{lkij} = g_lp (4 R^p_{kij})`. -/
def rlow (M : Metric3 R) (l k i j : Fin 3) : R := ∑ p, M.g l p * riem4 M.d (chr2 M) p k i j

/-- `R_{lkij} = -R_{klij}` (from `∇g = 0` and the 2-tensor Ricci identity). -/
theorem rlow_antisymm (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm) (l k i j : Fin 3) :
    rlow M l k i j = -rlow M k l i j := by
  have h := ricci_identity_two M.d (chr2 M) hd (chr2_symm M hg) M.g i j l k
  simp only [covT4, covT2_g M hg, mul_zero, map_zero, Finset.sum_const_zero,
    sub_self, add_zero] at h
  simp only [rlow]
  have e1 : ∑ p, riem4 M.d (chr2 M) p l i j * M.g p k = ∑ p, M.g k p * riem4 M.d (chr2 M) p l i j :=
    Finset.sum_congr rfl fun p _ => by rw [hg p k, mul_comm]
  have e2 : ∑ p, riem4 M.d (chr2 M) p k i j * M.g l p = ∑ p, M.g l p * riem4 M.d (chr2 M) p k i j :=
    Finset.sum_congr rfl fun p _ => by rw [mul_comm]
  rw [Finset.sum_add_distrib, e1, e2] at h
  linear_combination h

theorem riem4_antisymm (d : Fin 3 → Derivation ℝ R R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (l k i j : Fin 3) : riem4 d Γ l k i j = -riem4 d Γ l k j i := by
  simp only [riem4, Fin.sum_univ_three]; ring

theorem rlow_antisymm' (M : Metric3 R) (l k i j : Fin 3) :
    rlow M l k i j = -rlow M l k j i := by
  simp only [rlow, riem4_antisymm M.d (chr2 M) _ k i j, mul_neg, Finset.sum_neg_distrib]

theorem rlow_bianchi (M : Metric3 R) (hg : M.GSymm) (l k i j : Fin 3) :
    rlow M l k i j + rlow M l i j k + rlow M l j k i = 0 := by
  simp only [rlow, ← Finset.sum_add_distrib, ← mul_add]
  simp [bianchi_first M.d (chr2 M) (chr2_symm M hg)]

/-- The raised covector `N^p = g^{pq} n_q`. -/
def raise (M : Metric3 R) (n : Fin 3 → R) (p : Fin 3) : R := ∑ q, M.ginv p q * n q

theorem sum_g_raise (M : Metric3 R) (hg : M.GSymm) (n : Fin 3 → R) (p : Fin 3) :
    ∑ l, M.g l p * raise M n l = n p := by
  calc ∑ l, M.g l p * raise M n l = ∑ q, (∑ l, M.g p l * M.ginv l q) * n q := by
        simp only [raise, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ => by
          rw [hg l p]; ring
    _ = ∑ q, (1 : Matrix (Fin 3) (Fin 3) R) p q * n q := by
        simp only [← Matrix.mul_apply, M.mul_ginv]
    _ = n p := by simp [Matrix.one_apply]

lemma eq_zero_of_two_mul {x : R} (h : 2 * x = 0) : x = 0 := by
  have h2 : (2 : R) = algebraMap ℝ R 2 := (map_ofNat (algebraMap ℝ R) 2).symm
  have : x = algebraMap ℝ R (1 / 2) * (2 * x) := by
    rw [h2, ← mul_assoc, ← map_mul]; norm_num
  rw [this, h, mul_zero]

/-- **Parallel covector ⇒ it is null in every slot of the curvature.** -/
theorem rlow_contract_parallel (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm)
    (n : Fin 3 → R) (hn : ∀ j k, cov2 M.d (chr2 M) n j k = 0) :
    (∀ k i j, ∑ l, raise M n l * rlow M l k i j = 0) ∧
    (∀ l i j, ∑ k, raise M n k * rlow M l k i j = 0) ∧
    (∀ l k j, ∑ i, raise M n i * rlow M l k i j = 0) := by
  have e1 : ∀ k i j, ∑ l, raise M n l * rlow M l k i j = 0 := by
    intro k i j
    have h := riem4_chr2_contract_of_parallel M hd hg n hn k i j
    simp only [rlow, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← sum_g_raise M hg n p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∀ l i j, ∑ k, raise M n k * rlow M l k i j = 0 := by
    intro l i j
    simp_rw [rlow_antisymm M hd hg l, mul_neg, Finset.sum_neg_distrib, e1, neg_zero]
  -- `A l i j = Σ_k N^k R_{lijk}` is antisymmetric in `(l,i)` and symmetric in `(i,j)`
  set A : Fin 3 → Fin 3 → Fin 3 → R := fun l i j => ∑ k, raise M n k * rlow M l i j k with hA
  have hanti : ∀ l i j, A l i j = -A i l j := by
    intro l i j; simp only [hA, rlow_antisymm M hd hg l i, mul_neg, Finset.sum_neg_distrib]
  have hsym : ∀ l i j, A l i j = A l j i := by
    intro l i j
    have hb : ∑ k, raise M n k * (rlow M l k i j + rlow M l i j k + rlow M l j k i) = 0 := by
      simp [rlow_bianchi M hg]
    simp only [mul_add, Finset.sum_add_distrib, e2, zero_add] at hb
    have : ∑ k, raise M n k * rlow M l j k i = -A l j i := by
      simp only [hA, rlow_antisymm' M l j _ i, mul_neg, Finset.sum_neg_distrib]
    rw [this] at hb
    simp only [hA]; linear_combination hb
  have hA0 : ∀ l i j, A l i j = 0 := by
    intro l i j
    apply eq_zero_of_two_mul
    have := hanti l i j; have := hsym i l j; have := hanti i j l; have := hsym j i l
    have := hanti j l i; have := hsym l j i
    linear_combination (hanti l i j) - (hsym i l j) - (hanti i j l) + (hsym j i l) +
      (hanti j l i) - (hsym l j i)
  refine ⟨e1, e2, fun l k j => ?_⟩
  have := hA0 l k j
  simp only [hA] at this
  simp_rw [rlow_antisymm' M l k _ j, mul_neg, Finset.sum_neg_distrib, this, neg_zero]

/-- `ric4 k j = g^{pq} R_{qkpj}`. -/
theorem ric4_eq_rlow (M : Metric3 R) (hg : M.GSymm) (k j : Fin 3) :
    ric4 M k j = ∑ p, ∑ q, M.ginv p q * rlow M q k p j := by
  rw [ric4_eq_sum_riem4 M hg]
  have hX : ∀ p l, (1 : Matrix (Fin 3) (Fin 3) R) p l = ∑ q, M.ginv p q * M.g q l :=
    fun p l => by rw [← ginv_mul_g M, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [rlow, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← hX, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
/-! ### Rung N3, part 2: pointwise linear algebra of the curvature shape -/

/-- Canonical components `Q_ab = T_{(a+1)(a+2)(b+1)(b+2)}` of a doubly antisymmetric tensor. -/
def qOf (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  T (a + 1) (a + 2) (b + 1) (b + 2)

/-- A tensor antisymmetric in both index pairs is `ε_{qka} ε_{pjb} Q_ab` (3D). -/
theorem decomp (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h12 : ∀ q k p j, T q k p j = -T k q p j) (h34 : ∀ q k p j, T q k p j = -T q k j p)
    (q k p j : Fin 3) :
    T q k p j = ∑ a, ∑ b, (levi q k a : ℝ) * (levi p j b : ℝ) * qOf T a b := by
  have z12 : ∀ q p j, T q q p j = 0 := fun q p j => by linarith [h12 q q p j]
  have z34 : ∀ q k p, T q k p p = 0 := fun q k p => by linarith [h34 q k p p]
  have a12 : ∀ p j, T 1 0 p j = -T 0 1 p j ∧ T 2 0 p j = -T 0 2 p j ∧ T 2 1 p j = -T 1 2 p j :=
    fun p j => ⟨h12 1 0 p j, h12 2 0 p j, h12 2 1 p j⟩
  have a34 : ∀ q k, T q k 1 0 = -T q k 0 1 ∧ T q k 2 0 = -T q k 0 2 ∧ T q k 2 1 = -T q k 1 2 :=
    fun q k => ⟨h34 q k 1 0, h34 q k 2 0, h34 q k 2 1⟩
  fin_cases q <;> fin_cases k <;> fin_cases p <;> fin_cases j <;>
    simp [qOf, levi, Fin.sum_univ_three, z12, z34, (a12 _ _).1, (a12 _ _).2.1, (a12 _ _).2.2,
      (a34 _ _).1, (a34 _ _).2.1, (a34 _ _).2.2]

/-- The cross-product matrix `v ↦ N × v` (up to sign). -/
def crossJ (N : Fin 3 → ℝ) (k a : Fin 3) : ℝ := ∑ q, N q * (levi q k a : ℝ)

theorem col_cond (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h12 : ∀ q k p j, T q k p j = -T k q p j) (h34 : ∀ q k p j, T q k p j = -T q k j p)
    (N : Fin 3 → ℝ) (h1 : ∀ k p j, ∑ q, N q * T q k p j = 0) (k b : Fin 3) :
    ∑ a, crossJ N k a * qOf T a b = 0 := by
  have h := h1 k (b + 1) (b + 2)
  simp_rw [decomp T h12 h34 _ k (b + 1) (b + 2)] at h
  rw [← h]
  fin_cases b <;> simp [crossJ, levi, qOf, Fin.sum_univ_three] <;> ring

theorem row_cond (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h12 : ∀ q k p j, T q k p j = -T k q p j) (h34 : ∀ q k p j, T q k p j = -T q k j p)
    (N : Fin 3 → ℝ) (h3 : ∀ q k j, ∑ p, N p * T q k p j = 0) (a j : Fin 3) :
    ∑ b, qOf T a b * crossJ N j b = 0 := by
  have h := h3 (a + 1) (a + 2) j
  simp_rw [decomp T h12 h34 (a + 1) (a + 2) _ j] at h
  rw [← h]
  fin_cases a <;> simp [crossJ, levi, qOf, Fin.sum_univ_three] <;> ring

theorem exists_ne_zero_coord (N : Fin 3 → ℝ) (hN : N ≠ 0) : ∃ i, N i ≠ 0 := by
  by_contra h
  exact hN (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)

/-- The kernel of `v ↦ N × v` is `ℝ N`. -/
theorem cross_kernel (N : Fin 3 → ℝ) (hN : N ≠ 0) (v : Fin 3 → ℝ)
    (hv : ∀ k, ∑ a, crossJ N k a * v a = 0) : ∃ t, ∀ a, v a = t * N a := by
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
  simp [crossJ, levi, Fin.sum_univ_three] at h0 h1 h2
  obtain ⟨i, hi⟩ := exists_ne_zero_coord N hN
  refine ⟨v i / N i, fun a => ?_⟩
  fin_cases i <;> fin_cases a <;> simp at hi ⊢ <;> field_simp <;> linarith

theorem q_rank_one (Q : Fin 3 → Fin 3 → ℝ) (N : Fin 3 → ℝ) (hN : N ≠ 0)
    (hc : ∀ k b, ∑ a, crossJ N k a * Q a b = 0) (hr : ∀ a j, ∑ b, Q a b * crossJ N j b = 0) :
    ∃ c, ∀ a b, Q a b = c * N a * N b := by
  choose t ht using fun b => cross_kernel N hN (fun a => Q a b) (fun k => hc k b)
  choose r hr' using fun a => cross_kernel N hN (fun b => Q a b)
    (fun k => by simpa [mul_comm] using hr a k)
  obtain ⟨i, hi⟩ := exists_ne_zero_coord N hN
  refine ⟨r i / N i, fun a b => ?_⟩
  have e1 := ht b a; have e2 := ht b i; have e3 := hr' i b
  rw [e1]
  have : t b = r i / N i * N b := by
    field_simp
    nlinarith [e2, e3]
  rw [this]; ring

/-- Cofactor identity:
`det G · Σ G_pq ε_qka ε_pjb N_a N_b = (Nᵀ adj N) adj_kj - (adj N)_k (adj N)_j`. -/
theorem adj_cross (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) (N : Fin 3 → ℝ) (k j : Fin 3) :
    G.det * ∑ p, ∑ q, G p q * ∑ a, ∑ b, (levi q k a : ℝ) * (levi p j b : ℝ) * (N a * N b) =
      (N ⬝ᵥ G.adjugate *ᵥ N) * G.adjugate k j - (G.adjugate *ᵥ N) k * (G.adjugate *ᵥ N) j := by
  have s10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hGs 0) 1
  have s20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hGs 0) 2
  have s21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hGs 1) 2
  fin_cases k <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_three, Matrix.det_fin_three, levi, Fin.sum_univ_three, dotProduct,
      mulVec, s10, s20, s21] <;> ring

/-- **Pointwise curvature shape.** If a tensor with the antisymmetries of the lowered Riemann
tensor kills the unit vector `N = G n` in its first and third slots, its contraction (the Ricci
tensor) is `(scal/2)(g - n⊗n)`. -/
theorem ric_shape (G Gi : Matrix (Fin 3) (Fin 3) ℝ) (hGiG : Gi * G = 1) (hGs : Gᵀ = G)
    (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h12 : ∀ q k p j, T q k p j = -T k q p j) (h34 : ∀ q k p j, T q k p j = -T q k j p)
    (n : Fin 3 → ℝ) (hn : n ⬝ᵥ G *ᵥ n = 1)
    (h1 : ∀ k p j, ∑ q, (G *ᵥ n) q * T q k p j = 0)
    (h3 : ∀ q k j, ∑ p, (G *ᵥ n) p * T q k p j = 0) (k j : Fin 3) :
    2 * (∑ p, ∑ q, G p q * T q k p j) =
      (∑ a, ∑ b, G a b * ∑ p, ∑ q, G p q * T q a p b) * (Gi k j - n k * n j) := by
  set N := G *ᵥ n with hNdef
  have hN : N ≠ 0 := by
    intro h; rw [h, dotProduct_zero] at hn; exact zero_ne_one hn
  obtain ⟨c, hc⟩ := q_rank_one (qOf T) N hN (col_cond T h12 h34 N h1) (row_cond T h12 h34 N h3)
  have hGG : G * Gi = 1 := mul_eq_one_comm.mp hGiG
  have hdet : G.det ≠ 0 := by
    intro h; have := congrArg Matrix.det hGiG
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this; exact zero_ne_one this
  have hadj : G.adjugate = G.det • Gi := by
    calc G.adjugate = (Gi * G) * G.adjugate := by rw [hGiG, Matrix.one_mul]
      _ = G.det • Gi := by rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
          Matrix.mul_one]
  have hGiN : Gi *ᵥ N = n := by rw [hNdef, Matrix.mulVec_mulVec, hGiG, Matrix.one_mulVec]
  have hNGiN : N ⬝ᵥ Gi *ᵥ N = 1 := by
    rw [hGiN, hNdef, dotProduct_comm, hn]
  have hGis : Giᵀ = Gi := by
    have : Giᵀ * G = 1 := by rw [← hGs, ← Matrix.transpose_mul, hGG, Matrix.transpose_one]
    calc Giᵀ = Giᵀ * (G * Gi) := by rw [hGG, Matrix.mul_one]
      _ = Gi := by rw [← Matrix.mul_assoc, this, Matrix.one_mul]
  -- every Ricci entry is `c · X`
  have hX : ∀ k j, ∑ p, ∑ q, G p q * T q k p j =
      c * ∑ p, ∑ q, G p q * ∑ a, ∑ b, (levi q k a : ℝ) * (levi p j b : ℝ) * (N a * N b) := by
    intro k j
    simp_rw [decomp T h12 h34 _ k _ j, hc]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hshape : ∀ k j, ∑ p, ∑ q, G p q * T q k p j = c * G.det * (Gi k j - n k * n j) := by
    intro k j
    have h := adj_cross G hGs N k j
    rw [hadj, Matrix.smul_mulVec, dotProduct_smul, hNGiN, hGiN] at h
    simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [hX k j]
    have h' : ∑ p, ∑ q, G p q * ∑ a, ∑ b, (levi q k a : ℝ) * (levi p j b : ℝ) * (N a * N b) =
        G.det * (Gi k j - n k * n j) := by
      apply mul_left_cancel₀ hdet; rw [h]; ring
    rw [h']; ring
  have htr : ∑ a, ∑ b, G a b * Gi a b = 3 := by
    have hd : ∀ a, ∑ b, Gi a b * G b a = 1 := fun a => by
      have := congrFun (congrFun hGiG a) a; simpa [Matrix.mul_apply] using this
    have hs' : ∀ a b, G b a = G a b := fun a b => by
      simpa using congrFun (congrFun hGs a) b
    calc ∑ a, ∑ b, G a b * Gi a b = ∑ a, ∑ b, Gi a b * G b a :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hs', mul_comm]
      _ = 3 := by simp only [hd]; norm_num
  have hnn : ∑ a, ∑ b, G a b * (n a * n b) = 1 := by
    rw [← hn, hNdef]; simp only [dotProduct, mulVec, Fin.sum_univ_three]; ring
  simp_rw [hshape]
  have : ∑ a, ∑ b, G a b * (c * G.det * (Gi a b - n a * n b)) =
      c * G.det * (∑ a, ∑ b, G a b * Gi a b - ∑ a, ∑ b, G a b * (n a * n b)) := by
    simp only [Fin.sum_univ_three]; ring
  rw [this, htr, hnn]; ring
/-! ### Rung N3, part 3: Ricci and Cotton tensors, and `det CY = 0` -/

/-- Points separate elements of `R` (true for polynomial and smooth functions). -/
def Metric3.PointsSeparate (_M : Metric3 R) : Prop :=
  ∀ x : R, (∀ ev : R →ₐ[ℝ] ℝ, ev x = 0) → x = 0

/-- **Ricci tensor of a metric with a parallel unit covector**: `Ric = (scal/2)(g - n⊗n)`. -/
theorem ric4_of_parallel (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm)
    (hsep : M.PointsSeparate) (n : Fin 3 → R) (hn : ∀ j k, cov2 M.d (chr2 M) n j k = 0)
    (hunit : ∑ i, ∑ j, M.ginv i j * n i * n j = 1) (k j : Fin 3) :
    2 * ric4 M k j = scal4 M * (M.g k j - n k * n j) := by
  obtain ⟨c1, c2, c3⟩ := rlow_contract_parallel M hd hg n hn
  rw [← sub_eq_zero]
  apply hsep
  intro ev
  have hs := ginv_symm M hg
  set G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ev (M.ginv i j) with hG
  set Gi : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ev (M.g i j) with hGi
  set T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun q k p j => ev (rlow M q k p j) with hT
  set nr : Fin 3 → ℝ := fun i => ev (n i) with hnr
  have hGiG : Gi * G = 1 := by
    ext a b
    have := congrArg ev (congrFun (congrFun M.mul_ginv a) b)
    simp only [Matrix.mul_apply, map_sum, map_mul] at this
    simp only [hGi, hG, Matrix.mul_apply, Matrix.of_apply, this]
    simp only [Matrix.one_apply]; split_ifs <;> simp
  have hGs : Gᵀ = G := Matrix.ext fun i j => by simp [hG, hs j i]
  have hraise : ∀ q, (G *ᵥ nr) q = ev (raise M n q) := fun q => by
    simp [hG, hnr, mulVec, dotProduct, raise, map_sum]
  have hnn : nr ⬝ᵥ G *ᵥ nr = 1 := by
    have := congrArg ev hunit
    simp only [map_sum, map_mul, map_one] at this
    rw [← this]
    simp only [hnr, hG, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h := ric_shape G Gi hGiG hGs T
    (fun q k p j => by simp [hT, rlow_antisymm M hd hg q k])
    (fun q k p j => by simp [hT, rlow_antisymm' M q k p j]) nr hnn
    (fun k p j => by
      simp only [hraise, hT, ← map_mul, ← map_sum]; rw [c1 k p j, map_zero])
    (fun q k j => by
      simp only [hraise, hT, ← map_mul, ← map_sum]; rw [c3 q k j, map_zero]) k j
  have hric : ∀ k j, ev (ric4 M k j) = ∑ p, ∑ q, G p q * T q k p j := fun k j => by
    simp [ric4_eq_rlow M hg, hG, hT, map_sum]
  have hscal : ev (scal4 M) = ∑ a, ∑ b, G a b * ∑ p, ∑ q, G p q * T q a p b := by
    simp only [scal4, map_sum, map_mul, hric]; rfl
  simp only [map_sub, map_mul, map_ofNat, hric, hscal]
  rw [h]
  simp [hGi, hnr]

/-- `2∇_i (σ(g - 2n⊗n))_jk`, expanded. -/
theorem covT2_sigma (M : Metric3 R) (σ : R) (n : Fin 3 → R) (i j k : Fin 3) :
    covT2 M.d (chr2 M) (fun j k => σ * (M.g j k - 2 * (n j * n k))) i j k =
      2 * M.d i σ * (M.g j k - 2 * (n j * n k)) + σ * covT2 M.d (chr2 M) M.g i j k -
        2 * σ * (cov2 M.d (chr2 M) n i j * n k + n j * cov2 M.d (chr2 M) n i k) := by
  simp only [covT2, cov2, map_sub, Derivation.leibniz, smul_eq_mul, derivation_two,
    Fin.sum_univ_three]
  ring

/-- **Cotton tensor of a metric with a parallel unit covector.** With `s = ∂ scal4`:
`32 C_kli = 2 s_k (g_li - 2 n_l n_i) - 2 s_l (g_ki - 2 n_k n_i)`. -/
theorem cotton32_of_parallel (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm)
    (hsep : M.PointsSeparate) (n : Fin 3 → R) (hn : ∀ j k, cov2 M.d (chr2 M) n j k = 0)
    (hunit : ∑ i, ∑ j, M.ginv i j * n i * n j = 1) (k l i : Fin 3) :
    cotton32 M k l i = 2 * M.d k (scal4 M) * (M.g l i - 2 * (n l * n i)) -
      2 * M.d l (scal4 M) * (M.g k i - 2 * (n k * n i)) := by
  have hsch : sch16 M = fun j k => scal4 M * (M.g j k - 2 * (n j * n k)) := by
    funext j k
    have := ric4_of_parallel M hd hg hsep n hn hunit j k
    simp only [sch16]; linear_combination 2 * this
  have hcov : ∀ i j k, covSch32 M i j k =
      2 * M.d i (scal4 M) * (M.g j k - 2 * (n j * n k)) := fun i j k => by
    have e : covSch32 M i j k = covT2 M.d (chr2 M) (sch16 M) i j k := rfl
    rw [e, hsch, covT2_sigma, covT2_g M hg, hn, hn]; ring
  simp only [cotton32, hcov]

/-- **`g^{-1} d(scal)` is in the kernel of the Cotton–York matrix.** -/
theorem cy64_mul_raise (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm)
    (hsep : M.PointsSeparate) (n : Fin 3 → R) (hn : ∀ j k, cov2 M.d (chr2 M) n j k = 0)
    (hunit : ∑ i, ∑ j, M.ginv i j * n i * n j = 1) (i : Fin 3) :
    ∑ j, cy64 M i j * raise M (fun m => M.d m (scal4 M)) j = 0 := by
  have hgr := sum_g_raise M hg (fun m => M.d m (scal4 M))
  have e : ∑ j, cy64 M i j * raise M (fun m => M.d m (scal4 M)) j =
      ∑ k, ∑ l, ∑ m, (levi k l m : R) * cotton32 M k l i * M.d m (scal4 M) := by
    simp only [cy64, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hgr m, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  simp only [cotton32_of_parallel M hd hg hsep n hn hunit, Fin.sum_univ_three, levi]
  simp
  ring

/-- **N3: a parallel unit covector forces `det CY = 0` at every point.** -/
theorem det_cyAt_eq_zero_of_parallel (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm)
    (hsep : M.PointsSeparate) (n : Fin 3 → R) (hn : ∀ j k, cov2 M.d (chr2 M) n j k = 0)
    (hunit : ∑ i, ∑ j, M.ginv i j * n i * n j = 1) (ev : R →ₐ[ℝ] ℝ) :
    (cyAt M ev).det = 0 := by
  set v : Fin 3 → ℝ := fun j => ev (raise M (fun m => M.d m (scal4 M)) j) with hv
  have hker : cyAt M ev *ᵥ v = 0 := by
    funext i
    have := congrArg ev (cy64_mul_raise M hd hg hsep n hn hunit i)
    simp only [map_sum, map_mul, map_zero] at this
    simpa [cyAt, mulVec, dotProduct, hv] using this
  by_cases h0 : v = 0
  · -- then `d scal = 0` at the point, so the Cotton tensor vanishes there
    have hs : ∀ m, ev (M.d m (scal4 M)) = 0 := fun m => by
      have := congrArg ev (sum_g_raise M hg (fun m => M.d m (scal4 M)) m)
      simp only [map_sum, map_mul] at this
      rw [← this]
      simp [show ∀ l, ev (raise M (fun m => M.d m (scal4 M)) l) = 0 from
        fun l => congrFun h0 l]
    have hz : cyAt M ev = 0 := by
      ext i j
      simp [cyAt, cy64, map_sum, cotton32_of_parallel M hd hg hsep n hn hunit, hs]
    rw [hz]; exact Matrix.det_zero
  · exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, h0, hker⟩
/-! ### The polynomial model separates points; non-vacuity of N3 -/

theorem r3_pointsSeparate (M : Metric3 R3) : M.PointsSeparate := by
  intro x hx
  apply MvPolynomial.funext
  intro v
  simpa using hx (MvPolynomial.aeval v)

/-- Non-vacuity of N3: the product metric has the parallel unit covector `dx₀`. -/
theorem prod_parallel_dx0 : ∀ j k, cov2 prodM.d (chr2 prodM) ![1, 0, 0] j k = 0 := by
  intro j k
  rw [prod_chr2]
  fin_cases j <;> fin_cases k <;> simp [cov2, prodChr2, prodM, Fin.sum_univ_three]

theorem prod_det_cyAt_eq_zero_via_parallel (ev : R3 →ₐ[ℝ] ℝ) : (cyAt prodM ev).det = 0 :=
  det_cyAt_eq_zero_of_parallel prodM prodM_dCommute prodM_gSymm (r3_pointsSeparate prodM)
    ![1, 0, 0] prod_parallel_dx0 (by simp [prodM, Fin.sum_univ_three]) ev
/-- **N1 + N3: an LCW with unit gradient forces `det CY = 0` at every point.** -/
theorem det_cyAt_eq_zero_of_isLCW_unit (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm)
    (hpos : M.PosDef) (hsep : M.PointsSeparate) (f : R)
    (hunit : ∑ i, ∑ j, M.ginv i j * M.d i f * M.d j f = 1) (hL : IsLCW M f)
    (ev : R →ₐ[ℝ] ℝ) : (cyAt M ev).det = 0 :=
  det_cyAt_eq_zero_of_parallel M hd hg hsep (fun k => M.d k f)
    (fun i j => hsep _ fun ev' => hess2_eq_zero_of_isLCW M hd hg hpos f hunit hL ev' i j)
    hunit ev

/-! ### Rung N5, part 1: assembly (N4 as the hypothesis `CottonDetConformal`) and Nil over any
coordinate algebra -/

/-- The rescaled metric `g' = u g`, `g'^{-1} = v g^{-1}` (`u v = 1`), same coordinates. -/
def Metric3.rescale (M : Metric3 R) (u v : R) (huv : u * v = 1) : Metric3 R where
  d := M.d
  g := u • M.g
  ginv := v • M.ginv
  mul_ginv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, M.mul_ginv, smul_smul, huv, one_smul]

/-- **The N4 statement consumed here** (conformal invariance of `det CY = 0` in 3D): if the
rescaled metric has `det CY = 0` at a point, so does the original. Proved in the Cotton thread
(`CottonConformal3D`); here it is an explicit hypothesis. -/
def CottonDetConformal (M : Metric3 R) : Prop :=
  ∀ (M' : Metric3 R) (u v : R), u * v = 1 → M'.d = M.d → (∀ i j, M'.g i j = u * M.g i j) →
    (∀ i j, M'.ginv i j = v * M.ginv i j) →
    ∀ ev : R →ₐ[ℝ] ℝ, (cyAt M' ev).det = 0 → (cyAt M ev).det = 0

/-- `|dφ|²_g`. -/
def gradSq (M : Metric3 R) (f : R) : R := ∑ i, ∑ j, M.ginv i j * M.d i f * M.d j f

/-- **N5 assembly (DKSU/AFGR necessity).** If `φ` is an LCW for `g` and `|dφ|²_g` is a unit of
`R`, then `det CY(g) = 0` at every point, given the conformal invariance `CottonDetConformal`. -/
theorem det_cyAt_eq_zero_of_isLCW (M : Metric3 R) (hd : M.DCommute) (hg : M.GSymm)
    (hpos : M.PosDef) (hsep : M.PointsSeparate) (hN4 : CottonDetConformal M) (f : R)
    (hL : IsLCW M f) (v : R) (hv : gradSq M f * v = 1) (ev : R →ₐ[ℝ] ℝ) :
    (cyAt M ev).det = 0 := by
  set M' := M.rescale (gradSq M f) v hv with hM'
  have hginv' : ∀ i j, M'.ginv i j = v * M.ginv i j := fun i j => rfl
  have hg' : ∀ i j, M'.g i j = gradSq M f * M.g i j := fun i j => rfl
  have hvne : ∀ e : R →ₐ[ℝ] ℝ, e v ≠ 0 := fun e h => by
    have := congrArg e hv; rw [map_mul, h, mul_zero, map_one] at this; exact zero_ne_one this
  have hupos : ∀ e : R →ₐ[ℝ] ℝ, 0 < e (gradSq M f) := fun e => by
    obtain ⟨j, hj⟩ := hL.1 e
    have hne : (fun i => e (M.d i f)) ≠ 0 := fun h => hj (congrFun h j)
    have := hpos e _ hne
    simpa [gradSq, map_sum, map_mul, mul_assoc] using this
  have hvpos : ∀ e : R →ₐ[ℝ] ℝ, 0 < e v := fun e => by
    have h1 := congrArg e hv; rw [map_mul, map_one] at h1
    have := hupos e
    by_contra h; push Not at h; nlinarith
  have hL' : IsLCW M' f := (isLCW_conformal_iff M M' v rfl hginv' hvne f).mpr hL
  have hdc' : M'.DCommute := hd
  have hgs' : M'.GSymm := fun i j => by rw [hg', hg', hg i j]
  have hpos' : M'.PosDef := fun e ξ hξ => by
    have h := mul_pos (hvpos e) (hpos e ξ hξ)
    have eq : ∑ i, ∑ j, e (M'.ginv i j) * ξ i * ξ j =
        e v * ∑ i, ∑ j, e (M.ginv i j) * ξ i * ξ j := by
      simp only [hginv', map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [eq]; exact h
  have hsep' : M'.PointsSeparate := hsep
  have hunit' : ∑ i, ∑ j, M'.ginv i j * M'.d i f * M'.d j f = 1 := by
    rw [← hv, mul_comm]
    simp only [hginv', gradSq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [hM', Metric3.rescale]; ring
  exact hN4 M' _ v hv rfl hg' hginv' ev
    (det_cyAt_eq_zero_of_isLCW_unit M' hdc' hgs' hpos' hsep' f hunit' hL' ev)
/-- Commuting coordinate derivations on `R` with a coordinate function `x = x₀`
(`∂₀ x = 1`, `∂₁ x = ∂₂ x = 0`). -/
structure Coord3 (R : Type*) [CommRing R] [Algebra ℝ R] where
  /-- The coordinate derivations. -/
  d : Fin 3 → Derivation ℝ R R
  /-- The first coordinate function. -/
  x : R
  hx0 : d 0 x = 1
  hx1 : d 1 x = 0
  hx2 : d 2 x = 0

@[simp] lemma derivation_ofNat (D : Derivation ℝ R R) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n) : R) = 0 := by
  simpa using D.map_natCast (OfNat.ofNat n : ℕ)

/-- The Nil metric `dx₀² + dx₁² + (dx₂ - x₀ dx₁)²` over any `Coord3`. -/
def nilOn (C : Coord3 R) : Metric3 R where
  d := C.d
  g := !![1, 0, 0; 0, 1 + C.x ^ 2, -C.x; 0, -C.x, 1]
  ginv := !![1, 0, 0; 0, 1, C.x; 0, C.x, 1 + C.x ^ 2]
  mul_ginv := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `chr2` table for `nilOn C` (generated, checked by `nil_chr2`). -/
def nilChr2' (C : Coord3 R) : Fin 3 → Fin 3 → Fin 3 → R :=
  ![![![0, 0, 0], ![0, (-(2 : R) * C.x), ((1 : R))], ![0, ((1 : R)), 0]], ![![0, (C.x),
    (-(1 : R))], ![(C.x), 0, 0], ![(-(1 : R)), 0, 0]], ![![0, (C.x ^ 2 - (1 : R)), (-C.x)],
    ![(C.x ^ 2 - (1 : R)), 0, 0], ![(-C.x), 0, 0]]]
/-- `ric4` table for `nilOn C` (generated, checked by `nil_ric4`). -/
def nilRic4' (C : Coord3 R) : Fin 3 → Fin 3 → R :=
  ![![(-(2 : R)), 0, 0], ![0, ((2 : R) * C.x ^ 2 - (2 : R)), (-(2 : R) * C.x)], ![0,
    (-(2 : R) * C.x), ((2 : R))]]
/-- `scal4` table for `nilOn C` (generated, checked by `nil_scal4`). -/
def nilScal4' (_C : Coord3 R) : R := (-(2 : R))
/-- `sch16` table for `nilOn C` (generated, checked by `nil_sch16`). -/
def nilSch16' (C : Coord3 R) : Fin 3 → Fin 3 → R :=
  ![![(-(6 : R)), 0, 0], ![0, ((10 : R) * C.x ^ 2 - (6 : R)), (-(10 : R) * C.x)], ![0,
    (-(10 : R) * C.x), ((10 : R))]]
/-- `cotton32` table for `nilOn C` (generated, checked by `nil_cotton32`). -/
def nilCotton32' (C : Coord3 R) : Fin 3 → Fin 3 → Fin 3 → R :=
  ![![![0, 0, 0], ![0, ((48 : R) * C.x), (-(32 : R))], ![0, (-(16 : R)), 0]], ![![0,
    (-(48 : R) * C.x), ((32 : R))], ![0, 0, 0], ![((16 : R)), 0, 0]], ![![0, ((16 : R)), 0],
    ![(-(16 : R)), 0, 0], ![0, 0, 0]]]
/-- `cy64` table for `nilOn C` (generated, checked by `nil_cy64`). -/
def nilCY64' (C : Coord3 R) : Fin 3 → Fin 3 → R :=
  ![![((32 : R)), 0, 0], ![0, (-(64 : R) * C.x ^ 2 + (32 : R)), ((64 : R) * C.x)], ![0,
    ((64 : R) * C.x), (-(64 : R))]]

lemma nilOn_chr2 (C : Coord3 R) : chr2 (nilOn C) = nilChr2' C := by
  funext k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [chr2, nilOn, nilChr2', Fin.sum_univ_three, Derivation.leibniz_pow, C.hx0, C.hx1,
      C.hx2] <;> ring

lemma nilOn_ric4 (C : Coord3 R) : ric4 (nilOn C) = nilRic4' C := by
  funext j k
  simp only [ric4, nilOn_chr2]
  fin_cases j <;> fin_cases k <;>
    simp [nilOn, nilChr2', nilRic4', Fin.sum_univ_three, Derivation.leibniz_pow, C.hx0, C.hx1,
      C.hx2] <;> ring

lemma nilOn_scal4 (C : Coord3 R) : scal4 (nilOn C) = nilScal4' C := by
  simp only [scal4, nilOn_ric4]
  simp [nilOn, nilRic4', nilScal4', Fin.sum_univ_three]
  ring

lemma nilOn_sch16 (C : Coord3 R) : sch16 (nilOn C) = nilSch16' C := by
  funext j k
  simp only [sch16, nilOn_ric4, nilOn_scal4]
  fin_cases j <;> fin_cases k <;> simp [nilOn, nilRic4', nilScal4', nilSch16'] <;> ring

lemma nilOn_cotton32 (C : Coord3 R) : cotton32 (nilOn C) = nilCotton32' C := by
  funext i j k
  simp only [cotton32, covSch32, nilOn_sch16, nilOn_chr2]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [nilOn, nilChr2', nilSch16', nilCotton32', Fin.sum_univ_three, Derivation.leibniz_pow,
      C.hx0, C.hx1, C.hx2] <;> ring

lemma nilOn_cy64 (C : Coord3 R) : cy64 (nilOn C) = nilCY64' C := by
  funext i j
  simp only [cy64, nilOn_cotton32]
  fin_cases i <;> fin_cases j <;>
    simp [nilOn, nilCotton32', nilCY64', levi, Fin.sum_univ_three] <;> ring

/-- Nil over any `Coord3`: `det CY = -65536 ≠ 0` at every point. -/
theorem nilOn_det_cyAt (C : Coord3 R) (ev : R →ₐ[ℝ] ℝ) : (cyAt (nilOn C) ev).det = -65536 := by
  have h : cyAt (nilOn C) ev = (64 : ℝ) • !![1 / 2, 0, 0; 0, -ev C.x ^ 2 + 1 / 2, ev C.x;
      0, ev C.x, -1] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [cyAt, nilOn_cy64, nilCY64', map_ofNat] <;> ring
  rw [h, Matrix.det_fin_three]
  simp
  ring

theorem nilOn_gSymm (C : Coord3 R) : (nilOn C).GSymm := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

theorem nilOn_posDef (C : Coord3 R) : (nilOn C).PosDef := by
  intro ev ξ hξ
  have h : ∃ i, ξ i ≠ 0 := by
    by_contra h; exact hξ (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
  simp only [nilOn, Fin.sum_univ_three]
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, map_one, one_mul,
    cons_val_one, map_zero, zero_mul, add_zero, cons_val, zero_add, map_add, map_pow, gt_iff_lt]
  obtain ⟨i, hi⟩ := h
  have hq : 0 < ξ 0 ^ 2 + (ξ 1 + ev C.x * ξ 2) ^ 2 + ξ 2 ^ 2 := by
    fin_cases i
    · have := pow_pos (abs_pos.mpr hi) 2; simp at this; positivity
    · by_cases h2 : ξ 2 = 0
      · simp at hi; have : 0 < ξ 1 ^ 2 := by positivity
        simp [h2]; nlinarith [sq_nonneg (ξ 0)]
      · have : 0 < ξ 2 ^ 2 := by positivity
        nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1 + ev C.x * ξ 2)]
    · simp at hi; have : 0 < ξ 2 ^ 2 := by positivity
      nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1 + ev C.x * ξ 2)]
  nlinarith [hq]

/-- Functions that vanish at no point are invertible (true for smooth functions; false for
polynomials). -/
def UnitsOfNonvanishing (R : Type*) [CommRing R] [Algebra ℝ R] : Prop :=
  ∀ x : R, (∀ ev : R →ₐ[ℝ] ℝ, ev x ≠ 0) → IsUnit x

/-- For an LCW, `|dφ|²` vanishes at no point (positive definiteness + `dφ ≠ 0`). -/
theorem gradSq_ne_zero_of_isLCW (M : Metric3 R) (hpos : M.PosDef) (f : R) (hL : IsLCW M f)
    (ev : R →ₐ[ℝ] ℝ) : ev (gradSq M f) ≠ 0 := by
  obtain ⟨j, hj⟩ := hL.1 ev
  have hne : (fun i => ev (M.d i f)) ≠ 0 := fun h => hj (congrFun h j)
  have := hpos ev _ hne
  have e : ev (gradSq M f) = ∑ i, ∑ j, ev (M.ginv i j) * ev (M.d i f) * ev (M.d j f) := by
    simp [gradSq, map_sum, map_mul]
  rw [e]; exact this.ne'

/-- **DKSU/AFGR necessity, assembled**: over a function algebra in which nonvanishing functions
are invertible, an LCW forces `det CY = 0` at every point (given `CottonDetConformal`, N4). -/
theorem detCYNecessary_of_cottonDetConformal (M : Metric3 R) (hd : M.DCommute)
    (hg : M.GSymm) (hpos : M.PosDef) (hsep : M.PointsSeparate) (hunits : UnitsOfNonvanishing R)
    (hN4 : CottonDetConformal M) : DetCYNecessary M := by
  intro f hL ev
  obtain ⟨⟨u, v, huv, -⟩, rfl⟩ := hunits _ (gradSq_ne_zero_of_isLCW M hpos f hL)
  exact det_cyAt_eq_zero_of_isLCW M hd hg hpos hsep hN4 f hL v huv ev

/-- **Nil has no LCW** over any algebra with commuting coordinate derivations in which points
separate functions and nonvanishing functions are invertible, conditional only on the 3D
conformal invariance of `det CY = 0` (`CottonDetConformal`, rung N4). -/
theorem nilOn_not_isLCW (C : Coord3 R) [Nontrivial R]
    (hcomm : ∀ i j x, C.d i (C.d j x) = C.d j (C.d i x)) (hsep : (nilOn C).PointsSeparate)
    (hunits : UnitsOfNonvanishing R) (hN4 : CottonDetConformal (nilOn C)) (f : R) :
    ¬ IsLCW (nilOn C) f := by
  intro hL
  have hev : ∃ ev : R →ₐ[ℝ] ℝ, True := by
    by_contra h
    exact one_ne_zero (hsep 1 fun ev => absurd ⟨ev, trivial⟩ h)
  obtain ⟨ev, -⟩ := hev
  have h := detCYNecessary_of_cottonDetConformal (nilOn C) hcomm (nilOn_gSymm C)
    (nilOn_posDef C) hsep hunits hN4 f hL ev
  rw [nilOn_det_cyAt] at h
  norm_num at h

end MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D
