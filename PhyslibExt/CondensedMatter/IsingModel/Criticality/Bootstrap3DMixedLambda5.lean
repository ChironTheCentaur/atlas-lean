/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DMixedCorrelator

/-!
# 3D Mixed-Correlator Bootstrap at `Λ = 5`: `⟨σσσσ⟩`, `⟨σεσε⟩`, `⟨εεεε⟩` with Thirty Components

CONTENTS_PLACEHOLDER
-/

@[expose] public section

open Set Filter Topology BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open StatMech.Ising.Criticality.Bootstrap

noncomputable section

/-! ## A. Radial Jets and Unequal-External Transverse Data at Order `y⁴` -/

section MixedJets5

/-- Fourth normalized radial derivative `r_p^{(4)}(0) / r_p(0)`. -/
def radialD4 (p : ℝ) : ℝ :=
  64 * p ^ 4 - 96 * Real.sqrt 2 * p ^ 3 + 248 * p ^ 2 - 54 * Real.sqrt 2 * p

/-- Fifth normalized radial derivative `r_p^{(5)}(0) / r_p(0)`. -/
def radialD5 (p : ℝ) : ℝ :=
  128 * Real.sqrt 2 * p ^ 5 - 640 * p ^ 4 + 1360 * Real.sqrt 2 * p ^ 3 - 1640 * p ^ 2 +
    642 * Real.sqrt 2 * p

/-- The diagonal jet `(r_p^{(k)}(0) / r_p(0))_{k ≤ 5}` of the radial power `r_p = ρ(1/2 + x)^p`. -/
def radialJet5 (p : ℝ) : Fin 6 → ℝ :=
  ![1, radialD1 p, radialD2 p, radialD3 p, radialD4 p, radialD5 p]

/-- The jet entries are the exact derivatives computed in `Bootstrap3DHighOrder`. -/
theorem radialJet5_eq (p : ℝ) (k : Fin 6) :
    radialJet5 p k = radialPowDerivCoeff (Fin.castLE (by norm_num) k) p := by
  fin_cases k <;> rfl

/-- **Exact jet of every radial power:** `∂_x^k r_p(0) = radialJet5 p k · r_p(0)` for `k ≤ 5`. -/
theorem iteratedDeriv_radialPow_zero_jet5 (p : ℝ) (k : Fin 6) :
    iteratedDeriv k (radialPow p) 0 = radialJet5 p k * radialPow p 0 := by
  rw [radialJet5_eq]
  exact iteratedDeriv_radialPow_zero p (Fin.castLE (by norm_num) k)

/-- Transverse Taylor data of a `⟨σεσε⟩` (`g^{pm}`) block at `(0, 0)` from its diagonal
data `g k = ∂_x^k g(0, 0)` (`k ≤ 5`), solved from the `y⁰` and `y²` Taylor coefficients of the
Casimir equation: entries `g_{0,2}, g_{1,2}, g_{2,2}, g_{3,2}, g_{0,4}, g_{1,4}`. -/
def pmTr5 (C δ : ℝ) (g : Fin 6 → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => 4 * C * g 0 - 2 * δ ^ 2 * g 0 + 3 * g 1 - (1 / 2) * g 2
  | ⟨1, _⟩ => -8 * C * g 0 + 4 * C * g 1 - 2 * δ ^ 2 * g 1 + 6 * g 1 + 3 * g 2 - (1 / 2) * g 3
  | ⟨2, _⟩ => 64 * C * g 0 - 16 * C * g 1 + 4 * C * g 2 - 16 * δ ^ 2 * g 0 - 2 * δ ^ 2 * g 2 +
    24 * g 1 + 12 * g 2 + 3 * g 3 - (1 / 2) * g 4
  | ⟨3, _⟩ => -384 * C * g 0 + 192 * C * g 1 - 24 * C * g 2 + 4 * C * g 3 - 48 * δ ^ 2 * g 1 -
    2 * δ ^ 2 * g 3 + 144 * g 1 + 72 * g 2 + 18 * g 3 + 3 * g 4 - (1 / 2) * g 5
  | ⟨4, _⟩ => 24 * C ^ 2 * g 0 - 24 * C * δ ^ 2 * g 0 + 108 * C * g 0 + 24 * C * g 1 - 6 * C * g 2 +
    6 * δ ^ 4 * g 0 - 60 * δ ^ 2 * g 0 - 6 * δ ^ 2 * g 1 + 3 * δ ^ 2 * g 2 + 93 * g 1 -
    (51 / 2) * g 2 - (3 / 2) * g 3 + (3 / 8) * g 4
  | ⟨5, _⟩ => -96 * C ^ 2 * g 0 + 24 * C ^ 2 * g 1 + 48 * C * δ ^ 2 * g 0 - 24 * C * δ ^ 2 * g 1 -
    456 * C * g 0 + 204 * C * g 1 + 36 * C * g 2 - 6 * C * g 3 + 6 * δ ^ 4 * g 1 +
    24 * δ ^ 2 * g 0 - 144 * δ ^ 2 * g 1 - 6 * δ ^ 2 * g 2 + 3 * δ ^ 2 * g 3 + 318 * g 1 +
    207 * g 2 - (105 / 2) * g 3 - (3 / 2) * g 4 + (3 / 8) * g 5

/-- Transverse Taylor data of a reflection-positive `G^{RP}` block at `(0, 0)` from its diagonal
data `g k = ∂_x^k g(0, 0)` (`k ≤ 5`), solved from the `y⁰` and `y²` Taylor coefficients of the
Casimir equation: entries `g_{0,2}, g_{1,2}, g_{2,2}, g_{3,2}, g_{0,4}, g_{1,4}`. -/
def rpTr5 (C δ : ℝ) (g : Fin 6 → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => 4 * C * g 0 + 4 * δ ^ 2 * g 0 + 3 * g 1 - (1 / 2) * g 2
  | ⟨1, _⟩ => -8 * C * g 0 + 4 * C * g 1 + 8 * δ ^ 2 * g 0 + 4 * δ ^ 2 * g 1 + 6 * g 1 + 3 * g 2 -
    (1 / 2) * g 3
  | ⟨2, _⟩ => 64 * C * g 0 - 16 * C * g 1 + 4 * C * g 2 + 64 * δ ^ 2 * g 0 + 16 * δ ^ 2 * g 1 +
    4 * δ ^ 2 * g 2 + 24 * g 1 + 12 * g 2 + 3 * g 3 - (1 / 2) * g 4
  | ⟨3, _⟩ => -384 * C * g 0 + 192 * C * g 1 - 24 * C * g 2 + 4 * C * g 3 + 384 * δ ^ 2 * g 0 +
    192 * δ ^ 2 * g 1 + 24 * δ ^ 2 * g 2 + 4 * δ ^ 2 * g 3 + 144 * g 1 + 72 * g 2 + 18 * g 3 +
    3 * g 4 - (1 / 2) * g 5
  | ⟨4, _⟩ => 24 * C ^ 2 * g 0 + 48 * C * δ ^ 2 * g 0 + 108 * C * g 0 + 24 * C * g 1 - 6 * C * g 2 +
    24 * δ ^ 4 * g 0 + 180 * δ ^ 2 * g 0 - 6 * δ ^ 2 * g 2 + 93 * g 1 - (51 / 2) * g 2 -
    (3 / 2) * g 3 + (3 / 8) * g 4
  | ⟨5, _⟩ => -96 * C ^ 2 * g 0 + 24 * C ^ 2 * g 1 + 48 * C * δ ^ 2 * g 1 - 456 * C * g 0 +
    204 * C * g 1 + 36 * C * g 2 - 6 * C * g 3 + 96 * δ ^ 4 * g 0 + 24 * δ ^ 4 * g 1 +
    648 * δ ^ 2 * g 0 + 324 * δ ^ 2 * g 1 - 12 * δ ^ 2 * g 2 - 6 * δ ^ 2 * g 3 + 318 * g 1 +
    207 * g 2 - (105 / 2) * g 3 - (3 / 2) * g 4 + (3 / 8) * g 5

/-- Normalized odd (`F_-`) derivatives `(1,0), (3,0), (1,2), (5,0), (3,2), (1,4)` of
`v^a g(u, v) ∓ u^a g(v, u)`, divided by `2 · 4^{-a}`, from the diagonal data `g` and transverse
data `h` of `g` at `(0, 0)`. -/
def mixedOddVec5 (a : ℝ) (g h : Fin 6 → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => -4 * a * g 0 + g 1
  | ⟨1, _⟩ => -64 * a ^ 3 * g 0 + 96 * a ^ 2 * g 0 + 48 * a ^ 2 * g 1 - 32 * a * g 0 -
    24 * a * g 1 - 12 * a * g 2 + g 3
  | ⟨2, _⟩ => 32 * a ^ 2 * g 0 - 32 * a * g 0 - 8 * a * g 1 - 4 * a * h 0 + h 1
  | ⟨3, _⟩ => -1024 * a ^ 5 * g 0 + 5120 * a ^ 4 * g 0 + 1280 * a ^ 4 * g 1 - 8960 * a ^ 3 * g 0 -
    3840 * a ^ 3 * g 1 - 640 * a ^ 3 * g 2 + 6400 * a ^ 2 * g 0 + 3520 * a ^ 2 * g 1 +
    960 * a ^ 2 * g 2 + 160 * a ^ 2 * g 3 - 1536 * a * g 0 - 960 * a * g 1 - 320 * a * g 2 -
    80 * a * g 3 - 20 * a * g 4 + g 5
  | ⟨4, _⟩ => 512 * a ^ 4 * g 0 - 2304 * a ^ 3 * g 0 - 384 * a ^ 3 * g 1 - 64 * a ^ 3 * h 0 +
    3328 * a ^ 2 * g 0 + 960 * a ^ 2 * g 1 + 96 * a ^ 2 * g 2 + 96 * a ^ 2 * h 0 +
    48 * a ^ 2 * h 1 - 1536 * a * g 0 - 576 * a * g 1 - 96 * a * g 2 - 8 * a * g 3 - 32 * a * h 0 -
    24 * a * h 1 - 12 * a * h 2 + h 3
  | ⟨5, _⟩ => -768 * a ^ 3 * g 0 + 2304 * a ^ 2 * g 0 + 192 * a ^ 2 * g 1 + 192 * a ^ 2 * h 0 -
    1536 * a * g 0 - 192 * a * g 1 - 192 * a * h 0 - 48 * a * h 1 - 4 * a * h 4 + h 5

/-- Normalized even (`F_+`) derivatives `(0,0), (2,0), (0,2), (4,0), (2,2), (0,4)` of
`v^a g(u, v) ∓ u^a g(v, u)`, divided by `2 · 4^{-a}`, from the diagonal data `g` and transverse
data `h` of `g` at `(0, 0)`. -/
def mixedEvenVec5 (a : ℝ) (g h : Fin 6 → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => g 0
  | ⟨1, _⟩ => 16 * a ^ 2 * g 0 - 8 * a * g 0 - 8 * a * g 1 + g 2
  | ⟨2, _⟩ => -8 * a * g 0 + h 0
  | ⟨3, _⟩ => 256 * a ^ 4 * g 0 - 768 * a ^ 3 * g 0 - 256 * a ^ 3 * g 1 + 704 * a ^ 2 * g 0 +
    384 * a ^ 2 * g 1 + 96 * a ^ 2 * g 2 - 192 * a * g 0 - 128 * a * g 1 - 48 * a * g 2 -
    16 * a * g 3 + g 4
  | ⟨4, _⟩ => -128 * a ^ 3 * g 0 + 320 * a ^ 2 * g 0 + 64 * a ^ 2 * g 1 + 16 * a ^ 2 * h 0 -
    192 * a * g 0 - 64 * a * g 1 - 8 * a * g 2 - 8 * a * h 0 - 8 * a * h 1 + h 2
  | ⟨5, _⟩ => 192 * a ^ 2 * g 0 - 192 * a * g 0 - 48 * a * h 0 + h 4
/-- The `g^{pm}` relations at order `y²` and `x ≤ 1` are those of `Bootstrap3DMixedCorrelator`
(proved there from the diagonal Casimir equation). -/
theorem pmTr5_low (C δ : ℝ) (g : Fin 6 → ℝ) :
    pmTr5 C δ g 0 = pmTransverse02 C δ (g 0) (g 1) (g 2) ∧
    pmTr5 C δ g 1 = pmTransverse12 C δ (g 0) (g 1) (g 2) (g 3) := by
  constructor <;> simp only [pmTr5, pmTransverse02, pmTransverse12] <;> ring

/-- The `G^{RP}` relations at order `y²` and `x ≤ 1` are those of `Bootstrap3DMixedCorrelator`. -/
theorem rpTr5_low (C δ : ℝ) (g : Fin 6 → ℝ) :
    rpTr5 C δ g 0 = rpTransverse02 C δ (g 0) (g 1) (g 2) ∧
    rpTr5 C δ g 1 = rpTransverse12 C δ (g 0) (g 1) (g 2) (g 3) := by
  constructor <;> simp only [rpTr5, rpTransverse02, rpTransverse12] <;> ring

/-- At `δ = 0` both unequal-external jets reduce to the same equal-external jet. -/
theorem rpTr5_zero (C : ℝ) (g : Fin 6 → ℝ) : rpTr5 C 0 g = pmTr5 C 0 g := by
  funext i; fin_cases i <;> simp only [rpTr5, pmTr5] <;> ring

/-- Extension of a six-term diagonal jet by zeros, as input for `Bootstrap3DHighOrder`. -/
def jet8 (g : Fin 6 → ℝ) : Fin 8 → ℝ := fun r => if h : r.val < 6 then g ⟨r.val, h⟩ else 0

/-- **Consistency with the `2D` Casimir PDE.** At `δ = 0` the order-`y²` entries are
`2 G₂^{(i)}(0)` and the order-`y⁴` entries are `24 G₄^{(i)}(0)`, where `casimir3d_G2` and
`casimir3d_G4` are the transverse derivatives proved in `Bootstrap3DHighOrder` from the `2D`
Casimir PDE (`casimir3d_pde7_derivs_at_zero`). -/
theorem pmTr5_zero_eq_highOrder (C : ℝ) (g : Fin 6 → ℝ) :
    (∀ i : Fin 4, pmTr5 C 0 g (Fin.castLE (by norm_num) i) =
      2 * casimir3d_G2 C (jet8 g) (Fin.castLE (by norm_num) i)) ∧
    pmTr5 C 0 g 4 = 24 * casimir3d_G4 C (jet8 g) 0 ∧
    pmTr5 C 0 g 5 = 24 * casimir3d_G4 C (jet8 g) 1 := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;>
      simp [pmTr5, casimir3d_G2, casimir3d_G2_0, casimir3d_G2_1, casimir3d_G2_2,
        casimir3d_G2_3, jet8] <;> ring
  · simp [pmTr5, casimir3d_G4, casimir3d_G4_0, casimir3d_G2_0, casimir3d_G2_1, casimir3d_G2_2,
      jet8]
    ring
  · simp [pmTr5, casimir3d_G4, casimir3d_G4_1, casimir3d_G4_0, casimir3d_G2_0, casimir3d_G2_1,
      casimir3d_G2_2, casimir3d_G2_3, jet8]
    ring

/-- The first three odd components are the `Λ = 3` vector `mixedOddVec`. -/
theorem mixedOddVec5_low (a : ℝ) (g h : Fin 6 → ℝ) (j : Fin 3) :
    mixedOddVec5 a g h (Fin.castLE (by norm_num) j) =
      mixedOddVec a (g 0) (g 1) (g 2) (g 3) (h 0) (h 1) j := by
  fin_cases j <;> simp [mixedOddVec5, mixedOddVec] <;> ring

/-- The first three even components are the `Λ = 3` vector `mixedEvenVec`. -/
theorem mixedEvenVec5_low (a : ℝ) (g h : Fin 6 → ℝ) (j : Fin 3) :
    mixedEvenVec5 a g h (Fin.castLE (by norm_num) j) =
      mixedEvenVec a (g 0) (g 1) (g 2) (h 0) j := by
  fin_cases j <;> simp [mixedEvenVec5, mixedEvenVec] <;> ring

end MixedJets5

/-! ## B. Radial-Basis Crossing Vectors at `Λ = 5` -/

section MixedBasis5

/-- Odd crossing vector of `ρ^p` for an equal-external block. -/
def eqOdd5 (a C p : ℝ) : Fin 6 → ℝ := mixedOddVec5 a (radialJet5 p) (pmTr5 C 0 (radialJet5 p))

/-- Even crossing vector of `ρ^p` for an equal-external block. -/
def eqEven5 (a C p : ℝ) : Fin 6 → ℝ := mixedEvenVec5 a (radialJet5 p) (pmTr5 C 0 (radialJet5 p))

/-- Odd crossing vector of `ρ^p` for a `⟨σεσε⟩` (`g^{pm}`) block. -/
def pmOdd5 (a C δ p : ℝ) : Fin 6 → ℝ := mixedOddVec5 a (radialJet5 p) (pmTr5 C δ (radialJet5 p))

/-- Odd crossing vector of `ρ^p` for a reflection-positive `G^{RP}` block. -/
def rpOdd5 (a C δ p : ℝ) : Fin 6 → ℝ := mixedOddVec5 a (radialJet5 p) (rpTr5 C δ (radialJet5 p))

/-- Even crossing vector of `ρ^p` for a reflection-positive `G^{RP}` block. -/
def rpEven5 (a C δ p : ℝ) : Fin 6 → ℝ :=
  mixedEvenVec5 a (radialJet5 p) (rpTr5 C δ (radialJet5 p))

/-- The `Λ = 5` basis vectors extend the `Λ = 3` ones of `Bootstrap3DMixedCorrelator`. -/
theorem basis5_low (a C δ p : ℝ) (j : Fin 3) :
    eqOdd5 a C p (Fin.castLE (by norm_num) j) = radialBasisVec3D a C p j ∧
    eqEven5 a C p (Fin.castLE (by norm_num) j) = eqEvenBasis a C p j ∧
    pmOdd5 a C δ p (Fin.castLE (by norm_num) j) = pmOddBasis a C δ p j ∧
    rpOdd5 a C δ p (Fin.castLE (by norm_num) j) = rpOddBasis a C δ p j ∧
    rpEven5 a C δ p (Fin.castLE (by norm_num) j) = rpEvenBasis a C δ p j := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [radialBasisVec3D_eq_mixedOddVec]
    fin_cases j <;> simp [eqOdd5, mixedOddVec5, mixedOddVec, pmTr5, eqTransverse02,
      eqTransverse12, radialJet5] <;> ring
  · fin_cases j <;> simp [eqEven5, eqEvenBasis, mixedEvenVec5, mixedEvenVec, pmTr5,
      eqTransverse02, radialJet5] <;> ring
  · fin_cases j <;> simp [pmOdd5, pmOddBasis, mixedOddVec5, mixedOddVec, pmTr5, pmTransverse02,
      pmTransverse12, radialJet5] <;> ring
  · fin_cases j <;> simp [rpOdd5, rpOddBasis, mixedOddVec5, mixedOddVec, rpTr5, rpTransverse02,
      rpTransverse12, radialJet5] <;> ring
  · fin_cases j <;> simp [rpEven5, rpEvenBasis, mixedEvenVec5, mixedEvenVec, rpTr5,
      rpTransverse02, radialJet5] <;> ring

end MixedBasis5

/-! ## C. Thirty-Component Mixed Vectors, Identity, and the Exclusion Principle -/

section MixedVec5Sec

/-- A thirty-component crossing vector, indexed by equation (`Fin 5`) and derivative (`Fin 6`).
Equations 1–4 use the odd derivatives `(1,0), (3,0), (1,2), (5,0), (3,2), (1,4)`; equation 5 uses
the even derivatives `(0,0), (2,0), (0,2), (4,0), (2,2), (0,4)`. -/
abbrev MixedVec5 := Fin 5 → Fin 6 → ℝ

/-- Pairing `α · V = ∑_e ∑_j α_{e,j} V_{e,j}`. -/
def mixedPair5 (α V : MixedVec5) : ℝ := ∑ e : Fin 5, ∑ j : Fin 6, α e j * V e j

/-- Diagonal jet of the identity block `g ≡ 1`. -/
def unitJet5 : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]

/-- Odd identity vector `F_-` of `g ≡ 1`. -/
def identityOdd5 (a : ℝ) : Fin 6 → ℝ := mixedOddVec5 a unitJet5 0

/-- Even identity vector `F_+` of `g ≡ 1`. -/
def identityEven5 (a : ℝ) : Fin 6 → ℝ := mixedEvenVec5 a unitJet5 0

/-- The identity contribution: `F_-^{Δ_σ}` in `⟨σσσσ⟩`, `F_-^{Δ_ε}` in `⟨εεεε⟩`, nothing in
`⟨σεσε⟩`, and `F_∓^{Σ}` in the two `⟨σσεε⟩` equations, `Σ = (Δ_σ + Δ_ε) / 2`. -/
def mixedIdentityVec5 (ds de : ℝ) : MixedVec5
  | ⟨0, _⟩ => identityOdd5 ds
  | ⟨1, _⟩ => identityOdd5 de
  | ⟨2, _⟩ => fun _ => 0
  | ⟨3, _⟩ => identityOdd5 ((ds + de) / 2)
  | ⟨4, _⟩ => identityEven5 ((ds + de) / 2)

/-- The `Λ = 5` identity vector extends the `Λ = 3` one. -/
theorem mixedIdentityVec5_low (ds de : ℝ) (e : Fin 5) (j : Fin 3) :
    mixedIdentityVec5 ds de e (Fin.castLE (by norm_num) j) = mixedIdentityVec ds de e j := by
  fin_cases e <;> fin_cases j <;>
    simp [mixedIdentityVec5, mixedIdentityVec, identityOdd5, identityEven5, mixedOddVec5,
      mixedEvenVec5, unitJet5, identity3dCrossingVec, crossing3dVec, identityEvenVec,
      mixedEvenVec] <;> ring

/-- Interchange of a summable `tsum` with the finite double sum over `Fin 5 × Fin 6`. -/
theorem tsum_mixed5_swap {ι : Type*} (g : Fin 5 → Fin 6 → ι → ℝ)
    (hg : ∀ e j, Summable (g e j)) :
    ∑' i, ∑ e : Fin 5, ∑ j : Fin 6, g e j i = ∑ e : Fin 5, ∑ j : Fin 6, ∑' i, g e j i := by
  rw [Summable.tsum_finsetSum fun e _ => summable_sum fun j _ => hg e j]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact Summable.tsum_finsetSum fun j _ => hg e j

/-- **Mixed-system exclusion principle.** Suppose a thirty-component crossing system
`V_id + W + ∑' i, U i + ∑' k, p k • V k = 0` holds componentwise (with summable families),
where `W` is the isolated contribution, `U i` the contribution of a `ℤ₂`-even operator, and
`p k ≥ 0` the weight of a `ℤ₂`-odd operator. A dual functional `α` with `α · V_id > 0`,
`α · W ≥ 0`, `α · U i ≥ 0` and `α · V k ≥ 0` is a contradiction. -/
theorem mixed5_bootstrap_exclusion {ι κ : Type*}
    (Vid W : MixedVec5) (U : ι → MixedVec5) (p : κ → ℝ) (V : κ → MixedVec5) (α : MixedVec5)
    (hp : ∀ k, 0 ≤ p k)
    (hsummU : ∀ e j, Summable (fun i => U i e j))
    (hsummV : ∀ e j, Summable (fun k => p k * V k e j))
    (hcross : ∀ e j, Vid e j + W e j + ∑' i, U i e j + ∑' k, p k * V k e j = 0)
    (hid : 0 < mixedPair5 α Vid) (hW : 0 ≤ mixedPair5 α W)
    (hU : ∀ i, 0 ≤ mixedPair5 α (U i)) (hV : ∀ k, 0 ≤ mixedPair5 α (V k)) : False := by
  have hsU : ∀ e j, Summable (fun i => α e j * U i e j) := fun e j => (hsummU e j).mul_left _
  have hsV : ∀ e j, Summable (fun k => α e j * (p k * V k e j)) :=
    fun e j => (hsummV e j).mul_left _
  have hU' : (∑ e : Fin 5, ∑ j : Fin 6, α e j * ∑' i, U i e j) = ∑' i, mixedPair5 α (U i) := by
    simp_rw [← tsum_mul_left]
    rw [← tsum_mixed5_swap (fun e j i => α e j * U i e j) hsU]
    rfl
  have hV' : (∑ e : Fin 5, ∑ j : Fin 6, α e j * ∑' k, p k * V k e j) =
      ∑' k, p k * mixedPair5 α (V k) := by
    simp_rw [← tsum_mul_left]
    rw [← tsum_mixed5_swap (fun e j k => α e j * (p k * V k e j)) hsV]
    congr 1; ext k
    simp only [mixedPair5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hzero : (∑ e : Fin 5, ∑ j : Fin 6,
      α e j * (Vid e j + W e j + ∑' i, U i e j + ∑' k, p k * V k e j)) = 0 := by
    simp [hcross]
  have hsplit : (∑ e : Fin 5, ∑ j : Fin 6,
      α e j * (Vid e j + W e j + ∑' i, U i e j + ∑' k, p k * V k e j)) =
      mixedPair5 α Vid + mixedPair5 α W + (∑ e : Fin 5, ∑ j : Fin 6, α e j * ∑' i, U i e j) +
        (∑ e : Fin 5, ∑ j : Fin 6, α e j * ∑' k, p k * V k e j) := by
    simp only [mixedPair5, mul_add, Finset.sum_add_distrib]
  rw [hsplit, hU', hV'] at hzero
  have hUn : 0 ≤ ∑' i, mixedPair5 α (U i) := tsum_nonneg hU
  have hVn : 0 ≤ ∑' k, p k * mixedPair5 α (V k) := tsum_nonneg fun k => mul_nonneg (hp k) (hV k)
  linarith

end MixedVec5Sec

/-! ## D. Block Data, Radial-Series Reductions, and the Mixed Crossing Solution -/

section MixedBlocks5

/-- Radial term of a `ℤ₂`-odd operator `O ∈ σ × ε`: the crossing vector of `ρ(1/2 + x)^p` in the
five equations, where `s = (-1)^{ℓ + k}` combines the `(-1)^ℓ` of `⟨σεσε⟩` with the alternating
sign of the `k`-th radial coefficient of `g^{pm}`. Equations 1, 2 get nothing, equation 3 gets
`s · F_-[g^{pm}]`, equation 4 gets `F_-[G^{RP}]` and equation 5 gets `-F_+[G^{RP}]`. -/
def oddTermVec5 (ds de C s p : ℝ) : MixedVec5
  | ⟨0, _⟩ => fun _ => 0
  | ⟨1, _⟩ => fun _ => 0
  | ⟨2, _⟩ => fun j => s * pmOdd5 ((ds + de) / 2) C (de - ds) p j
  | ⟨3, _⟩ => rpOdd5 ((ds + de) / 2) C (de - ds) p
  | ⟨4, _⟩ => fun j => -rpEven5 ((ds + de) / 2) C (de - ds) p j

/-- Radial term of a `ℤ₂`-even operator `O ∈ σ × σ, ε × ε` with OPE coefficients
`x = λ_{σσO}`, `y = λ_{εεO}`: `x² F_-^{Δ_σ}`, `y² F_-^{Δ_ε}`, nothing in `⟨σεσε⟩`, and
`x y F_∓^{Σ}` in the two `⟨σσεε⟩` equations. -/
def evenTermVec5 (ds de C p x y : ℝ) : MixedVec5
  | ⟨0, _⟩ => fun j => x ^ 2 * eqOdd5 ds C p j
  | ⟨1, _⟩ => fun j => y ^ 2 * eqOdd5 de C p j
  | ⟨2, _⟩ => fun _ => 0
  | ⟨3, _⟩ => fun j => x * y * eqOdd5 ((ds + de) / 2) C p j
  | ⟨4, _⟩ => fun j => x * y * eqEven5 ((ds + de) / 2) C p j

/-- Unitary `ℤ₂`-odd block of an operator `O ∈ σ × ε` of dimension `Δ` and spin `ℓ` (any parity),
through its reflection-positive radial expansion `G^{RP}(x, 0) = ∑ c_k ρ(1/2 + x)^{Δ + k}`
(so `g^{pm}(x, 0) = ∑ (-1)^k c_k ρ^{Δ + k}`).

The fields `hc02 : c 0 ≤ c 2` and `hc13 : c 1 ≤ c 3` are not consequences of the Casimir
recursion proved here: they were checked numerically on blocks for `ℓ ≤ 24` (minimum ratios
`1.27` and `1.30`). For `ℓ = 0`, `hc02` follows from `hc2_scalar` and `one_le_rpB2Scalar`. -/
structure MixedOddBlockData5 (ds de Δ : ℝ) (ℓ : ℕ) where
  /-- Radial coefficients `c_k` of `G^{RP}`. -/
  c : ℕ → ℝ
  /-- Unitarity: `Δ > 1/2` for scalars, `Δ > ℓ + 1` for spinning operators (`Δ_σ ≠ Δ_ε`). -/
  hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (1 ≤ ℓ ∧ (ℓ : ℝ) + 1 < Δ)
  /-- Positive leading coefficient. -/
  hc0_pos : 0 < c 0
  /-- Reflection positivity of every radial coefficient. -/
  hc_nonneg : ∀ k, 0 ≤ c k
  /-- Pairing inequality for the even-`k` coefficients. -/
  hc02 : c 0 ≤ c 2
  /-- Pairing inequality for the odd-`k` coefficients. -/
  hc13 : c 1 ≤ c 3
  /-- Exact scalar first coefficient `c₁ = (2 δ² / Δ) c₀`. -/
  hc1_scalar : ℓ = 0 → c 1 = rpB1 Δ 0 (de - ds) * c 0
  /-- Exact scalar second coefficient `c₂ = b₂^{RP}(Δ, 0; δ) c₀`. -/
  hc2_scalar : ℓ = 0 → c 2 = rpB2Scalar Δ (de - ds) * c 0
  /-- Summability of the termwise crossing series. -/
  hsumm : ∀ e j, Summable (fun k : ℕ => c k * radialPow (Δ + k) 0 *
    oddTermVec5 ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j)

/-- The thirty-component crossing vector of a `ℤ₂`-odd block (without its `λ²` weight). -/
def MixedOddBlockData5.vec {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData5 ds de Δ ℓ) : MixedVec5 :=
  fun e j => ∑' k : ℕ, B.c k * radialPow (Δ + k) 0 *
    oddTermVec5 ds de (casimir3d Δ ℓ) ((-1) ^ (ℓ + k)) (Δ + k) e j

/-- Unitary `ℤ₂`-even block (`σ × σ` and `ε × ε`), radial expansion
`g(x, 0) = ∑ c_k ρ(1/2 + x)^{Δ + 2k}` with the exact Casimir ratio `c₁ = b₂(Δ, ℓ) c₀`. -/
structure MixedEvenBlockData5 (ds de Δ : ℝ) (ℓ : ℕ) where
  /-- Radial coefficients. -/
  c : ℕ → ℝ
  /-- Unitarity: scalars `Δ > 1/2`, even spins `ℓ ≥ 2` with `Δ ≥ ℓ + 1`. -/
  hunit : (ℓ = 0 ∧ 1 / 2 < Δ) ∨ (2 ≤ ℓ ∧ Even ℓ ∧ (ℓ : ℝ) + 1 ≤ Δ)
  /-- Positive leading coefficient. -/
  hc0_pos : 0 < c 0
  /-- Exact Casimir recursion `c₁ = b₂(Δ, ℓ) c₀`. -/
  hc1_eq : c 1 = casimir3d_b2 Δ ℓ * c 0
  /-- Positivity of the higher coefficients. -/
  hck_nonneg : ∀ k, 2 ≤ k → 0 ≤ c k
  /-- Summability of the termwise crossing series, for all OPE coefficients. -/
  hsumm : ∀ x y : ℝ, ∀ e j, Summable (fun k : ℕ => c k * radialPow (Δ + 2 * k) 0 *
    evenTermVec5 ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y e j)

/-- Crossing vector of a `ℤ₂`-even block with OPE coefficients `(x, y) = (λ_{σσO}, λ_{εεO})`. -/
def MixedEvenBlockData5.vec {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData5 ds de Δ ℓ)
    (x y : ℝ) : MixedVec5 :=
  fun e j => ∑' k : ℕ, B.c k * radialPow (Δ + 2 * k) 0 *
    evenTermVec5 ds de (casimir3d Δ ℓ) (Δ + 2 * k) x y e j

/-- Pairing with a functional commutes with a summable radial series of mixed vectors. -/
theorem mixedPair5_tsum (α : MixedVec5) (w : ℕ → ℝ) (T : ℕ → MixedVec5)
    (h : ∀ e j, Summable (fun k => w k * T k e j)) :
    Summable (fun k => w k * mixedPair5 α (T k)) ∧
    mixedPair5 α (fun e j => ∑' k, w k * T k e j) = ∑' k, w k * mixedPair5 α (T k) := by
  have hs : ∀ e j, Summable (fun k => α e j * (w k * T k e j)) := fun e j => (h e j).mul_left _
  have heq : ∀ k, w k * mixedPair5 α (T k) = ∑ e : Fin 5, ∑ j : Fin 6, α e j * (w k * T k e j) := by
    intro k; simp only [mixedPair5, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_; ring
  refine ⟨?_, ?_⟩
  · simp_rw [heq]
    exact summable_sum fun e _ => summable_sum fun j _ => hs e j
  · simp_rw [heq]
    rw [tsum_mixed5_swap (fun e j k => α e j * (w k * T k e j)) hs]
    simp only [mixedPair5, tsum_mul_left]

/-- Radial-term functional `Ψ_s(p) = α · oddTermVec5`. -/
def oddPsi5 (α : MixedVec5) (ds de C s p : ℝ) : ℝ := mixedPair5 α (oddTermVec5 ds de C s p)

/-- Radial-term quadratic form `E(p; x, y) = α · evenTermVec5`. -/
def evenQuad5 (α : MixedVec5) (ds de C p x y : ℝ) : ℝ := mixedPair5 α (evenTermVec5 ds de C p x y)


/-- **Odd-block positivity criterion, both pairings.** Write `s₀ = (-1)^ℓ`, the sign of the
`k = 0` radial term. If the `k = 0, 2` terms pair nonnegatively (`c₀ ≤ c₂`), the `k = 1, 3` terms
pair nonnegatively (`c₁ ≤ c₃`), and every later term of either parity is nonnegative, then
`α · B.vec ≥ 0`. -/
theorem MixedOddBlockData5.pair_nonneg {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedOddBlockData5 ds de Δ ℓ)
    (α : MixedVec5)
    (hpair0 : 0 ≤ oddPsi5 α ds de (casimir3d Δ ℓ) ((-1) ^ ℓ) Δ +
      rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de (casimir3d Δ ℓ) ((-1) ^ ℓ) (Δ + 2))
    (htail0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi5 α ds de (casimir3d Δ ℓ) ((-1) ^ ℓ) (Δ + 2 + t))
    (hpair1 : 0 ≤ oddPsi5 α ds de (casimir3d Δ ℓ) (-(-1) ^ ℓ) (Δ + 1) +
      rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de (casimir3d Δ ℓ) (-(-1) ^ ℓ) (Δ + 3))
    (htail1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ oddPsi5 α ds de (casimir3d Δ ℓ) (-(-1) ^ ℓ) (Δ + 3 + t)) :
    0 ≤ mixedPair5 α B.vec := by
  set C := casimir3d Δ ℓ
  set s0 : ℝ := (-1) ^ ℓ with hs0
  set f : ℕ → ℝ := fun k => B.c k * radialPow (Δ + k) 0 *
    oddPsi5 α ds de C ((-1) ^ (ℓ + k)) (Δ + k) with hf
  obtain ⟨hsf, heq⟩ := mixedPair5_tsum α (fun k => B.c k * radialPow (Δ + k) 0)
    (fun k => oddTermVec5 ds de C ((-1) ^ (ℓ + k)) (Δ + k)) B.hsumm
  have hvec : mixedPair5 α B.vec = ∑' k, f k := heq
  rw [hvec]
  have hsplit := (show Summable f from hsf).sum_add_tsum_nat_add 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplit
  have hsgn : ∀ k : ℕ, (-1 : ℝ) ^ (ℓ + k) = s0 * (-1) ^ k := fun k => by rw [pow_add]
  have hev : ∀ k : ℕ, Even k → (-1 : ℝ) ^ (ℓ + k) = s0 := fun k hk => by
    rw [hsgn, hk.neg_one_pow, mul_one]
  have hod : ∀ k : ℕ, Odd k → (-1 : ℝ) ^ (ℓ + k) = -s0 := fun k hk => by
    rw [hsgn, hk.neg_one_pow]; ring
  have hterm : ∀ k : ℕ, 2 ≤ k → 0 ≤ f k := by
    intro k hk
    have hr := radialPow_zero_pos (Δ + k)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rcases Nat.even_or_odd k with he | ho
    · have := htail0 (k - 2) (by linarith)
      rw [show Δ + 2 + ((k : ℝ) - 2) = Δ + k by ring] at this
      simp only [hf, hev k he]
      exact mul_nonneg (mul_nonneg (B.hc_nonneg k) hr.le) this
    · have hk3 : (3 : ℝ) ≤ k := by
        obtain ⟨m, rfl⟩ := ho
        have : 1 ≤ m := by omega
        push_cast; have : (1 : ℝ) ≤ m := by exact_mod_cast this
        linarith
      have := htail1 (k - 3) (by linarith)
      rw [show Δ + 3 + ((k : ℝ) - 3) = Δ + k by ring] at this
      simp only [hf, hod k ho]
      exact mul_nonneg (mul_nonneg (B.hc_nonneg k) hr.le) this
  have htail : 0 ≤ ∑' k, f (k + 4) := tsum_nonneg fun k => hterm (k + 4) (by omega)
  have hr2 : ∀ q : ℝ, radialPow (q + 2) 0 = radialPow q 0 * rhoCoord (1 / 2) ^ 2 :=
    radialPow_add_two_zero
  have h02 : 0 ≤ f 0 + f 2 := by
    simp only [hf, add_zero, Nat.cast_zero, Nat.cast_ofNat,
      hev 2 (by decide)]
    rw [hr2 Δ]
    have hr := radialPow_zero_pos Δ
    have hp2 : 0 ≤ oddPsi5 α ds de C s0 (Δ + 2) := by simpa using htail0 0 le_rfl
    have e1 : 0 ≤ B.c 0 * radialPow Δ 0 * (oddPsi5 α ds de C s0 Δ +
        rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de C s0 (Δ + 2)) :=
      mul_nonneg (mul_nonneg B.hc0_pos.le hr.le) hpair0
    have e2 : 0 ≤ (B.c 2 - B.c 0) * (radialPow Δ 0 * rhoCoord (1 / 2) ^ 2) *
        oddPsi5 α ds de C s0 (Δ + 2) :=
      mul_nonneg (mul_nonneg (by linarith [B.hc02]) (mul_nonneg hr.le (sq_nonneg _))) hp2
    nlinarith [e1, e2]
  have h13 : 0 ≤ f 1 + f 3 := by
    simp only [hf, Nat.cast_one, Nat.cast_ofNat, hod 1 odd_one, hod 3 (by decide)]
    rw [show Δ + 3 = (Δ + 1) + 2 by ring, hr2 (Δ + 1)]
    have hr := radialPow_zero_pos (Δ + 1)
    have hp3 : 0 ≤ oddPsi5 α ds de C (-s0) (Δ + 1 + 2) := by
      have := htail1 0 le_rfl
      rwa [show Δ + 3 + 0 = Δ + 1 + 2 by ring] at this
    have hpair1' : 0 ≤ oddPsi5 α ds de C (-s0) (Δ + 1) +
        rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de C (-s0) (Δ + 1 + 2) := by
      rwa [show Δ + 1 + 2 = Δ + 3 by ring]
    have e1 : 0 ≤ B.c 1 * radialPow (Δ + 1) 0 * (oddPsi5 α ds de C (-s0) (Δ + 1) +
        rhoCoord (1 / 2) ^ 2 * oddPsi5 α ds de C (-s0) (Δ + 1 + 2)) :=
      mul_nonneg (mul_nonneg (B.hc_nonneg 1) hr.le) hpair1'
    have e2 : 0 ≤ (B.c 3 - B.c 1) * (radialPow (Δ + 1) 0 * rhoCoord (1 / 2) ^ 2) *
        oddPsi5 α ds de C (-s0) (Δ + 1 + 2) :=
      mul_nonneg (mul_nonneg (by linarith [B.hc13]) (mul_nonneg hr.le (sq_nonneg _))) hp3
    nlinarith [e1, e2]
  linarith


/-- **Even-block positivity criterion.** If `b_lo ≤ b₂(Δ, ℓ)`, the paired form
`E(Δ) + b_lo ρ(1/2)² E(Δ + 2)` and every `E(Δ + 2 + t)` are nonnegative quadratic forms, then
`α · B.vec x y ≥ 0` for all OPE coefficients `x, y`. -/
theorem MixedEvenBlockData5.pair_nonneg {ds de Δ : ℝ} {ℓ : ℕ} (B : MixedEvenBlockData5 ds de Δ ℓ)
    (α : MixedVec5) {b_lo : ℝ} (hb : b_lo ≤ casimir3d_b2 Δ ℓ)
    (hpair : ∀ x y : ℝ, 0 ≤ evenQuad5 α ds de (casimir3d Δ ℓ) Δ x y +
      b_lo * rhoCoord (1 / 2) ^ 2 * evenQuad5 α ds de (casimir3d Δ ℓ) (Δ + 2) x y)
    (htail : ∀ t : ℝ, 0 ≤ t → ∀ x y : ℝ, 0 ≤ evenQuad5 α ds de (casimir3d Δ ℓ) (Δ + 2 + t) x y)
    (x y : ℝ) : 0 ≤ mixedPair5 α (B.vec x y) := by
  set C := casimir3d Δ ℓ
  set f : ℕ → ℝ := fun k => B.c k * radialPow (Δ + 2 * k) 0 *
    evenQuad5 α ds de C (Δ + 2 * k) x y with hf
  obtain ⟨hsf, heq⟩ := mixedPair5_tsum α (fun k => B.c k * radialPow (Δ + 2 * k) 0)
    (fun k => evenTermVec5 ds de C (Δ + 2 * k) x y) (B.hsumm x y)
  have hvec : mixedPair5 α (B.vec x y) = ∑' k, f k := heq
  rw [hvec]
  have hsplit := (show Summable f from hsf).sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsplit
  have htail_nn : 0 ≤ ∑' k, f (k + 2) := by
    refine tsum_nonneg fun k => ?_
    have hr := radialPow_zero_pos (Δ + 2 * ((k + 2 : ℕ) : ℝ))
    have := htail (2 * (k : ℝ) + 2) (by positivity) x y
    rw [show Δ + 2 + (2 * (k : ℝ) + 2) = Δ + 2 * ((k + 2 : ℕ) : ℝ) by push_cast; ring] at this
    exact mul_nonneg (mul_nonneg (B.hck_nonneg (k + 2) (by omega)) hr.le) this
  have h01 : 0 ≤ f 0 + f 1 := by
    simp only [hf, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one, B.hc1_eq]
    rw [radialPow_add_two_zero Δ]
    have hr := radialPow_zero_pos Δ
    have hp2 : 0 ≤ evenQuad5 α ds de C (Δ + 2) x y := by simpa using htail 0 le_rfl x y
    have e1 : 0 ≤ B.c 0 * radialPow Δ 0 * (evenQuad5 α ds de C Δ x y +
        b_lo * rhoCoord (1 / 2) ^ 2 * evenQuad5 α ds de C (Δ + 2) x y) :=
      mul_nonneg (mul_nonneg B.hc0_pos.le hr.le) (hpair x y)
    have e2 : 0 ≤ (casimir3d_b2 Δ ℓ - b_lo) * B.c 0 * (radialPow Δ 0 * rhoCoord (1 / 2) ^ 2) *
        evenQuad5 α ds de C (Δ + 2) x y :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) B.hc0_pos.le)
        (mul_nonneg hr.le (sq_nonneg _))) hp2
    nlinarith [e1, e2]
  linarith

end MixedBlocks5

/-! ## E. Mixed Crossing Solutions at `Λ = 5` -/

section MixedSolution5

section MixedSolution

/-- A unitary 3D `σ`/`ε` mixed-correlator crossing solution at `(Δ_σ, Δ_ε) = (ds, de)` with gaps
`Δ_{σ'} ≥ 3`, `Δ_{ε'} ≥ 3`: isolated `ε` (in `σ × σ`, `ε × ε`) and `σ` (in `σ × ε`) with the
canonical normalizations `c₀ = 4^{Δ}`, a continuum of `ℤ₂`-even operators with real OPE
coefficients `(λ_{σσO}, λ_{εεO})`, a continuum of `ℤ₂`-odd operators with weights
`λ_{σεO}² ≥ 0`, and the thirty crossing equations. -/
structure MixedCorrelator3DSolution5 (ds de : ℝ) where
  /-- Index type of the `ℤ₂`-even continuum. -/
  ιE : Type*
  /-- Index type of the `ℤ₂`-odd continuum. -/
  ιO : Type*
  /-- `ℤ₂`-even dimensions, spins, blocks and OPE coefficients. -/
  ΔE : ιE → ℝ
  ℓE : ιE → ℕ
  blockE : ∀ i, MixedEvenBlockData5 ds de (ΔE i) (ℓE i)
  lamSS : ιE → ℝ
  lamEE : ιE → ℝ
  /-- `ℤ₂`-even scalar gap `Δ_{ε'} ≥ 3`. -/
  gapE : ∀ i, ℓE i = 0 → 3 ≤ ΔE i
  /-- `ℤ₂`-odd dimensions, spins, blocks and squared OPE coefficients. -/
  ΔO : ιO → ℝ
  ℓO : ιO → ℕ
  blockO : ∀ k, MixedOddBlockData5 ds de (ΔO k) (ℓO k)
  pO : ιO → ℝ
  hpO : ∀ k, 0 ≤ pO k
  /-- `ℤ₂`-odd scalar gap `Δ_{σ'} ≥ 3`. -/
  gapO : ∀ k, ℓO k = 0 → 3 ≤ ΔO k
  /-- Isolated `ε` (scalar of dimension `Δ_ε`) and its OPE coefficients. -/
  epsBlock : MixedEvenBlockData5 ds de de 0
  heps_norm : epsBlock.c 0 = (4 : ℝ) ^ de
  lamSSE : ℝ
  lamEEE : ℝ
  /-- Isolated `σ` in `σ × ε` (scalar of dimension `Δ_σ`), with `λ_{σεσ} = λ_{σσε}`. -/
  sigBlock : MixedOddBlockData5 ds de ds 0
  hsig_norm : sigBlock.c 0 = (4 : ℝ) ^ ds
  /-- Summability of the operator sums. -/
  hsummE : ∀ e j, Summable (fun i => (blockE i).vec (lamSS i) (lamEE i) e j)
  hsummO : ∀ e j, Summable (fun k => pO k * (blockO k).vec e j)
  /-- The thirty crossing equations. -/
  hcross : ∀ e j, mixedIdentityVec5 ds de e j +
      (epsBlock.vec lamSSE lamEEE e j + lamSSE ^ 2 * sigBlock.vec e j) +
      ∑' i, (blockE i).vec (lamSS i) (lamEE i) e j + ∑' k, pO k * (blockO k).vec e j = 0

/-- **General mixed exclusion.** A functional that is positive on the identity, nonnegative on
the isolated `σ`, `ε` contribution for every value of their OPE coefficients, and nonnegative on
every continuum block, rules the solution out. -/
theorem MixedCorrelator3DSolution5.exclusion {ds de : ℝ} (S : MixedCorrelator3DSolution5 ds de)
    (α : MixedVec5) (hid : 0 < mixedPair5 α (mixedIdentityVec5 ds de))
    (hiso : ∀ x y : ℝ, 0 ≤ mixedPair5 α (S.epsBlock.vec x y) + x ^ 2 * mixedPair5 α S.sigBlock.vec)
    (hE : ∀ i, ∀ x y : ℝ, 0 ≤ mixedPair5 α ((S.blockE i).vec x y))
    (hO : ∀ k, 0 ≤ mixedPair5 α (S.blockO k).vec) : False := by
  refine mixed5_bootstrap_exclusion (mixedIdentityVec5 ds de)
    (fun e j => S.epsBlock.vec S.lamSSE S.lamEEE e j + S.lamSSE ^ 2 * S.sigBlock.vec e j)
    (fun i => (S.blockE i).vec (S.lamSS i) (S.lamEE i)) S.pO (fun k => (S.blockO k).vec) α
    S.hpO S.hsummE S.hsummO S.hcross hid ?_ (fun i => hE i _ _) hO
  have hlin : mixedPair5 α (fun e j => S.epsBlock.vec S.lamSSE S.lamEEE e j +
      S.lamSSE ^ 2 * S.sigBlock.vec e j) =
      mixedPair5 α (S.epsBlock.vec S.lamSSE S.lamEEE) +
        S.lamSSE ^ 2 * mixedPair5 α S.sigBlock.vec := by
    simp only [mixedPair5, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_; ring
  rw [hlin]
  exact hiso _ _

end MixedSolution

end MixedSolution5

/-! ## F. Quadratic Dependence on the Casimir and Reduction to Univariate Conditions -/

section MixedContinuum5

/-- `f` is a quadratic polynomial in the Casimir `C`. -/
def QuadC (f : ℝ → ℝ) : Prop := ∃ A B D : ℝ, ∀ C, f C = A + B * C + D * C ^ 2

/-- **Degree-2 Bernstein criterion.** A quadratic `f` is nonnegative on `[lo, hi]` when its three
Bernstein coefficients `f(lo)`, `2 f((lo + hi) / 2) - (f(lo) + f(hi)) / 2`, `f(hi)` are. -/
theorem QuadC.nonneg_of_bern {f : ℝ → ℝ} (hf : QuadC f) {lo hi C : ℝ} (hlo : lo ≤ C)
    (hhi : C ≤ hi) (h0 : 0 ≤ f lo) (h1 : 0 ≤ 2 * f ((lo + hi) / 2) - (f lo + f hi) / 2)
    (h2 : 0 ≤ f hi) : 0 ≤ f C := by
  obtain ⟨A, B, D, hABD⟩ := hf
  have key : (hi - lo) ^ 2 * f C = f lo * (hi - C) ^ 2 +
      2 * (2 * f ((lo + hi) / 2) - (f lo + f hi) / 2) * ((C - lo) * (hi - C)) +
      f hi * (C - lo) ^ 2 := by
    rw [hABD C, hABD lo, hABD hi, hABD ((lo + hi) / 2)]; ring
  have hR : 0 ≤ f lo * (hi - C) ^ 2 +
      2 * (2 * f ((lo + hi) / 2) - (f lo + f hi) / 2) * ((C - lo) * (hi - C)) +
      f hi * (C - lo) ^ 2 := by
    have : 0 ≤ (C - lo) * (hi - C) := mul_nonneg (by linarith) (by linarith)
    positivity
  rcases eq_or_lt_of_le (le_trans hlo hhi) with heq | hlt
  · have : C = lo := le_antisymm (heq ▸ hhi) hlo
    rw [this]; exact h0
  · have hpos : 0 < (hi - lo) ^ 2 := by
      have : 0 < hi - lo := by linarith
      positivity
    rw [← key] at hR
    exact (mul_nonneg_iff_of_pos_left hpos).mp hR

/-- Each transverse entry is quadratic in `C`. -/
theorem pmTr5_quadC (δ : ℝ) (g : Fin 6 → ℝ) (i : Fin 6) : QuadC fun C => pmTr5 C δ g i :=
  ⟨pmTr5 0 δ g i, (pmTr5 1 δ g i - pmTr5 (-1) δ g i) / 2,
    (pmTr5 1 δ g i + pmTr5 (-1) δ g i) / 2 - pmTr5 0 δ g i, fun C => by
      fin_cases i <;> simp only [pmTr5] <;> ring⟩

theorem rpTr5_quadC (δ : ℝ) (g : Fin 6 → ℝ) (i : Fin 6) : QuadC fun C => rpTr5 C δ g i :=
  ⟨rpTr5 0 δ g i, (rpTr5 1 δ g i - rpTr5 (-1) δ g i) / 2,
    (rpTr5 1 δ g i + rpTr5 (-1) δ g i) / 2 - rpTr5 0 δ g i, fun C => by
      fin_cases i <;> simp only [rpTr5] <;> ring⟩

theorem mixedOddVec5_quadC (a : ℝ) (g : Fin 6 → ℝ) (h : ℝ → Fin 6 → ℝ)
    (hh : ∀ i, QuadC fun C => h C i) (j : Fin 6) : QuadC fun C => mixedOddVec5 a g (h C) j := by
  choose A B D hABD using hh
  refine ⟨mixedOddVec5 a g A j, mixedOddVec5 a 0 B j, mixedOddVec5 a 0 D j, fun C => ?_⟩
  have : h C = fun i => A i + B i * C + D i * C ^ 2 := funext fun i => hABD i C
  beta_reduce
  rw [this]
  fin_cases j <;> simp only [mixedOddVec5, Pi.zero_apply] <;> ring

theorem mixedEvenVec5_quadC (a : ℝ) (g : Fin 6 → ℝ) (h : ℝ → Fin 6 → ℝ)
    (hh : ∀ i, QuadC fun C => h C i) (j : Fin 6) : QuadC fun C => mixedEvenVec5 a g (h C) j := by
  choose A B D hABD using hh
  refine ⟨mixedEvenVec5 a g A j, mixedEvenVec5 a 0 B j, mixedEvenVec5 a 0 D j, fun C => ?_⟩
  have : h C = fun i => A i + B i * C + D i * C ^ 2 := funext fun i => hABD i C
  beta_reduce
  rw [this]
  fin_cases j <;> simp only [mixedEvenVec5, Pi.zero_apply] <;> ring

theorem QuadC.const (c : ℝ) : QuadC fun _ => c := ⟨c, 0, 0, fun _ => by ring⟩

theorem QuadC.mul_left {f : ℝ → ℝ} (hf : QuadC f) (c : ℝ) : QuadC fun C => c * f C := by
  obtain ⟨A, B, D, h⟩ := hf
  exact ⟨c * A, c * B, c * D, fun C => by beta_reduce; rw [h C]; ring⟩

theorem QuadC.neg {f : ℝ → ℝ} (hf : QuadC f) : QuadC fun C => -f C := by
  simpa using hf.mul_left (-1)

theorem QuadC.add {f g : ℝ → ℝ} (hf : QuadC f) (hg : QuadC g) : QuadC fun C => f C + g C := by
  obtain ⟨A, B, D, h⟩ := hf
  obtain ⟨A', B', D', h'⟩ := hg
  exact ⟨A + A', B + B', D + D', fun C => by beta_reduce; rw [h C, h' C]; ring⟩

/-- A functional pairing of a componentwise-quadratic family of vectors is quadratic. -/
theorem mixedPair5_quadC (α : MixedVec5) (V : ℝ → MixedVec5)
    (hV : ∀ e j, QuadC fun C => V C e j) : QuadC fun C => mixedPair5 α (V C) := by
  have h : ∀ e j, QuadC fun C => α e j * V C e j := fun e j => (hV e j).mul_left _
  have ht : ∀ (e : Fin 5) (t : Finset (Fin 6)), QuadC fun C => ∑ j ∈ t, α e j * V C e j := by
    intro e t
    induction t using Finset.induction_on with
    | empty => simpa using QuadC.const 0
    | insert j t hj ih =>
      simp only [Finset.sum_insert hj]
      exact (h e j).add ih
  have hs : ∀ s : Finset (Fin 5),
      QuadC fun C => ∑ e ∈ s, ∑ j ∈ (Finset.univ : Finset (Fin 6)), α e j * V C e j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using QuadC.const 0
    | insert e s he ih =>
      simp only [Finset.sum_insert he]
      exact (ht e _).add ih
  exact hs Finset.univ

theorem oddPsi5_quadC (α : MixedVec5) (ds de s p : ℝ) :
    QuadC fun C => oddPsi5 α ds de C s p := by
  refine mixedPair5_quadC α _ fun e j => ?_
  have hpm := mixedOddVec5_quadC ((ds + de) / 2) (radialJet5 p)
    (fun C => pmTr5 C (de - ds) (radialJet5 p)) (fun i => pmTr5_quadC _ _ i) j
  have hrp := mixedOddVec5_quadC ((ds + de) / 2) (radialJet5 p)
    (fun C => rpTr5 C (de - ds) (radialJet5 p)) (fun i => rpTr5_quadC _ _ i) j
  have hre := mixedEvenVec5_quadC ((ds + de) / 2) (radialJet5 p)
    (fun C => rpTr5 C (de - ds) (radialJet5 p)) (fun i => rpTr5_quadC _ _ i) j
  fin_cases e
  · exact QuadC.const 0
  · exact QuadC.const 0
  · exact hpm.mul_left s
  · exact hrp
  · exact hre.neg

theorem evenQuad5_quadC (α : MixedVec5) (ds de p x y : ℝ) :
    QuadC fun C => evenQuad5 α ds de C p x y := by
  refine mixedPair5_quadC α _ fun e j => ?_
  have hq : ∀ a : ℝ, QuadC fun C => eqOdd5 a C p j := fun a =>
    mixedOddVec5_quadC a (radialJet5 p) (fun C => pmTr5 C 0 (radialJet5 p))
      (fun i => pmTr5_quadC _ _ i) j
  have he := mixedEvenVec5_quadC ((ds + de) / 2) (radialJet5 p)
    (fun C => pmTr5 C 0 (radialJet5 p)) (fun i => pmTr5_quadC _ _ i) j
  fin_cases e
  · exact (hq ds).mul_left _
  · exact (hq de).mul_left _
  · exact QuadC.const 0
  · exact (hq _).mul_left _
  · exact he.mul_left _

end MixedContinuum5

end

end Bootstrap3D
end Criticality
end Ising
end StatMech
