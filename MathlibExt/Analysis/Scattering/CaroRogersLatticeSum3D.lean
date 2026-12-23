/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# Caro–Rogers lattice transfer, rung R2: uniform sums over shifted rotated lattices

For the lattice transfer of the `ℝ³` Caro–Rogers estimate (AH78) we sample Fourier transforms at
the points of the `τ`-shifted, rotated `2L`-lattice. In Mathlib frequency (`k = 2πξ`) these are

`crLatPt b L t n = Σⱼ (nⱼ / (2L) + tⱼ) bⱼ`,  `n ∈ ℤ³`,

for an orthonormal basis `b` of `ℝ³` and a shift `t ∈ ℝ³` (AH60's `tauFreqVec3D b L τ n` is
`2π • crLatPt b L (τ / 2π) n`). This module proves the uniform lattice-sum bound

`Σₙ (1 + ‖η - crLatPt b L t n‖)⁻⁴ ≤ M(L)`  for all `η`, `b`, `t`

(`summable_crLatDecay`, `tsum_crLatDecay_le`) and its corollary for any function with fourth-order
decay, in particular for every Schwartz function (`tsum_norm_schwartz_crLatPt_le`).

## Route

Write `η` in the basis `b`; with `x = 2L(b.repr η - t) ∈ ℝ³`, every coordinate of
`b.repr (η - crLatPt b L t n)` is `(xⱼ - nⱼ) / 2L`, so `1 + ‖x - n‖_∞ ≤ max 1 (2L) (1 + ‖η - pₙ‖)`.
Reindexing `n = k + ⌊x⌋` gives `x - n = fract x - k` with `‖fract x‖_∞ ≤ 1`, hence
`1 + ‖k‖_∞ ≤ 2 (1 + ‖x - n‖_∞)`, and `Σₖ (1 + ‖k‖_∞)⁻⁴ < ∞`
(Mathlib's `ZLattice.summable_norm_pow_inv`).

The `ℤᵈ` summability lemmas (§1) follow the private lemmas of
`MathlibExt.Analysis.Fourier.PoissonSummation` (`summable_norm_intVec_inv_pow`,
`summable_one_add_norm_intVec_inv_pow`), restated here because those are private.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersLatticeSum3D

open Submodule
open scoped SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Summability over `ℤ³` (sup norm) -/

/-- The integer vector `n` as a point of `Fin 3 → ℝ` (sup norm). -/
def intVec3 (n : Fin 3 → ℤ) : Fin 3 → ℝ := fun i => (n i : ℝ)

private theorem finrank_span_basisFun3 :
    Module.finrank ℤ (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) : Submodule ℤ (Fin 3 → ℝ))
      = 3 := by
  rw [Module.finrank_eq_card_basis ((Pi.basisFun ℝ (Fin 3)).restrictScalars ℤ)]
  simp

private theorem coe_basisFun_equivFun_symm3 (n : Fin 3 → ℤ) :
    ((((Pi.basisFun ℝ (Fin 3)).restrictScalars ℤ).equivFun.symm n :
        span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))) : Fin 3 → ℝ) = intVec3 n := by
  classical
  rw [Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, SetLike.val_smul, Module.Basis.restrictScalars_apply,
    Pi.basisFun_apply]
  ext i
  simp [intVec3, Finset.sum_apply, Pi.single_apply]

theorem summable_norm_intVec3_inv_pow {N : ℕ} (hN : 3 < N) :
    Summable fun n : Fin 3 → ℤ => ‖intVec3 n‖⁻¹ ^ N := by
  have hfin : Module.finrank ℤ
      (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) : Submodule ℤ (Fin 3 → ℝ)) < N := by
    rw [finrank_span_basisFun3]; exact hN
  have hL : Summable fun z : span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) =>
      ‖(z : Fin 3 → ℝ)‖⁻¹ ^ N :=
    ZLattice.summable_norm_pow_inv (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))) N hfin
  have := ((((Pi.basisFun ℝ (Fin 3)).restrictScalars ℤ).equivFun.toEquiv.symm.summable_iff
    (f := fun z : span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) =>
      ‖(z : Fin 3 → ℝ)‖⁻¹ ^ N))).mpr hL
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv_symm]
  congr 2
  exact congrArg norm (coe_basisFun_equivFun_symm3 n)

theorem summable_one_add_norm_intVec3_inv_pow {N : ℕ} (hN : 3 < N) :
    Summable fun n : Fin 3 → ℤ => (1 + ‖intVec3 n‖)⁻¹ ^ N := by
  have hsum := summable_norm_intVec3_inv_pow hN
  refine Summable.of_norm_bounded_eventually (g := fun n => ‖intVec3 n‖⁻¹ ^ N) hsum ?_
  rw [Filter.eventually_cofinite]
  refine Set.Finite.subset (s := {(0 : Fin 3 → ℤ)}) (Set.finite_singleton _) ?_
  intro n hn
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
  by_contra hne
  apply hn
  have hne0 : intVec3 n ≠ 0 := by
    intro h; apply hne; ext i
    have := congrFun h i
    simpa [intVec3] using this
  have h1 : (1 + ‖intVec3 n‖)⁻¹ ^ N ≤ ‖intVec3 n‖⁻¹ ^ N := by
    apply pow_le_pow_left₀ (by positivity)
    exact inv_anti₀ (norm_pos_iff.mpr hne0) (by linarith [norm_nonneg (intVec3 n)])
  rw [Real.norm_of_nonneg (by positivity)]
  exact h1

/-! ## 2. Uniform shifted sums over `ℤ³` -/

/-- Componentwise floor of a point of `ℝ³`. -/
def floorVec3 (x : Fin 3 → ℝ) : Fin 3 → ℤ := fun j => ⌊x j⌋

/-- `1 + ‖k‖ ≤ 2 (1 + ‖x - (k + ⌊x⌋)‖)` (sup norm). -/
theorem one_add_norm_le_shift (x : Fin 3 → ℝ) (k : Fin 3 → ℤ) :
    1 + ‖intVec3 k‖ ≤ 2 * (1 + ‖x - intVec3 (k + floorVec3 x)‖) := by
  have hf : ‖x - intVec3 (floorVec3 x)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    simp only [Pi.sub_apply, intVec3, floorVec3, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith [Int.floor_le (x j)])]
    linarith [Int.lt_floor_add_one (x j)]
  have hsplit : intVec3 k = (x - intVec3 (floorVec3 x)) - (x - intVec3 (k + floorVec3 x)) := by
    ext j; simp [intVec3]
  have : ‖intVec3 k‖ ≤ 1 + ‖x - intVec3 (k + floorVec3 x)‖ := by
    rw [hsplit]; exact (norm_sub_le _ _).trans (by linarith)
  linarith [norm_nonneg (x - intVec3 (k + floorVec3 x))]

/-- `a ≤ c b`, `0 < a` ⟹ `b⁻¹⁴ ≤ c⁴ a⁻¹⁴`. -/
theorem inv_pow_le_of_le_mul {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (h : a ≤ c * b) (N : ℕ) :
    b⁻¹ ^ N ≤ c ^ N * a⁻¹ ^ N := by
  have hb : 0 < b := by
    by_contra hb; push Not at hb; nlinarith
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ N
  rw [← div_eq_mul_inv, le_div_iff₀ ha, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hb]
  linarith

theorem inv_pow_le_of_le_two_mul {a b : ℝ} (ha : 0 < a) (h : a ≤ 2 * b) :
    b⁻¹ ^ 4 ≤ 2 ^ 4 * a⁻¹ ^ 4 :=
  inv_pow_le_of_le_mul ha two_pos h 4

/-- The shifted sum `Σₙ (1 + ‖x - n‖)⁻⁴` is summable for every `x ∈ ℝ³` (sup norm). -/
theorem summable_shift (x : Fin 3 → ℝ) :
    Summable fun n : Fin 3 → ℤ => (1 + ‖x - intVec3 n‖)⁻¹ ^ 4 := by
  have hs := (summable_one_add_norm_intVec3_inv_pow (N := 4) (by norm_num)).mul_left (2 ^ 4)
  have hs' : Summable fun k : Fin 3 → ℤ => (1 + ‖x - intVec3 (k + floorVec3 x)‖)⁻¹ ^ 4 := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
    exact inv_pow_le_of_le_two_mul (by positivity) (one_add_norm_le_shift x k)
  exact (Equiv.addRight (floorVec3 x)).summable_iff.mp hs'

/-- **Uniform shifted sum.** `Σₙ (1 + ‖x - n‖)⁻⁴ ≤ 2⁴ Σₖ (1 + ‖k‖)⁻⁴` for every `x ∈ ℝ³`. -/
theorem tsum_shift_le (x : Fin 3 → ℝ) :
    ∑' n : Fin 3 → ℤ, (1 + ‖x - intVec3 n‖)⁻¹ ^ 4 ≤
      2 ^ 4 * ∑' k : Fin 3 → ℤ, (1 + ‖intVec3 k‖)⁻¹ ^ 4 := by
  have hs := summable_one_add_norm_intVec3_inv_pow (N := 4) (by norm_num)
  rw [← (Equiv.addRight (floorVec3 x)).tsum_eq, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_)
    ((Equiv.addRight (floorVec3 x)).summable_iff.mpr (summable_shift x)) (hs.mul_left _)
  simp only [Equiv.coe_addRight]
  exact inv_pow_le_of_le_two_mul (by positivity) (one_add_norm_le_shift x k)

/-! ## 3. The shifted rotated `2L`-lattice -/

/-- The point `Σⱼ (nⱼ / (2L) + tⱼ) bⱼ` of the shifted rotated `2L`-lattice (Mathlib frequency). -/
def crLatPt (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (t : Fin 3 → ℝ) (n : Fin 3 → ℤ) : R3 :=
  b.repr.symm (WithLp.toLp 2 (fun j => (n j : ℝ) / (2 * L) + t j))

/-- The rescaled `b`-coordinates `x = 2L (b.repr η - t)` of a frequency `η`. -/
def crLatCoord (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (t : Fin 3 → ℝ) (η : R3) :
    Fin 3 → ℝ :=
  fun j => 2 * L * (b.repr η j - t j)

theorem norm_crLatCoord_sub_le (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (t : Fin 3 → ℝ) (η : R3) (n : Fin 3 → ℤ) :
    ‖crLatCoord b L t η - intVec3 n‖ ≤ 2 * L * ‖η - crLatPt b L t n‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have hj : b.repr (η - crLatPt b L t n) j = b.repr η j - ((n j : ℝ) / (2 * L) + t j) := by
    simp [crLatPt]
  have hle : ‖b.repr (η - crLatPt b L t n) j‖ ≤ ‖η - crLatPt b L t n‖ := by
    rw [← b.repr.norm_map (η - crLatPt b L t n)]
    exact PiLp.norm_apply_le _ j
  have heq : crLatCoord b L t η j - intVec3 n j =
      2 * L * (b.repr η j - ((n j : ℝ) / (2 * L) + t j)) := by
    simp only [crLatCoord, intVec3]; field_simp; ring
  rw [Pi.sub_apply, heq, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * L), ← hj]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

theorem one_add_norm_crLatCoord_sub_le (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (t : Fin 3 → ℝ) (η : R3) (n : Fin 3 → ℤ) :
    1 + ‖crLatCoord b L t η - intVec3 n‖ ≤ max 1 (2 * L) * (1 + ‖η - crLatPt b L t n‖) := by
  have h := norm_crLatCoord_sub_le b hL t η n
  have h1 : (1 : ℝ) ≤ max 1 (2 * L) := le_max_left _ _
  have h2 : 2 * L ≤ max 1 (2 * L) := le_max_right _ _
  have hn := norm_nonneg (η - crLatPt b L t n)
  nlinarith

/-- The `ℤ³` constant `Σₖ (1 + ‖k‖_∞)⁻⁴`. -/
def crIntSum : ℝ := ∑' k : Fin 3 → ℤ, (1 + ‖intVec3 k‖)⁻¹ ^ 4

/-- The uniform bound `M(L) = max(1, 2L)⁴ · 2⁴ · Σₖ (1 + ‖k‖_∞)⁻⁴`. -/
def crLatM (L : ℝ) : ℝ := max 1 (2 * L) ^ 4 * (2 ^ 4 * crIntSum)

theorem crIntSum_nonneg : 0 ≤ crIntSum := tsum_nonneg fun _ => by positivity

theorem crLatM_nonneg (L : ℝ) : 0 ≤ crLatM L := by
  unfold crLatM; have := crIntSum_nonneg; positivity

private theorem crLatDecay_le (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (t : Fin 3 → ℝ) (η : R3) (n : Fin 3 → ℤ) :
    (1 + ‖η - crLatPt b L t n‖)⁻¹ ^ 4 ≤
      max 1 (2 * L) ^ 4 * (1 + ‖crLatCoord b L t η - intVec3 n‖)⁻¹ ^ 4 :=
  inv_pow_le_of_le_mul (by positivity) (lt_of_lt_of_le one_pos (le_max_left _ _))
    (one_add_norm_crLatCoord_sub_le b hL t η n) 4

/-- **R2, summability.** `n ↦ (1 + ‖η - pₙ‖)⁻⁴` is summable over the shifted rotated lattice. -/
theorem summable_crLatDecay (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (t : Fin 3 → ℝ) (η : R3) :
    Summable fun n : Fin 3 → ℤ => (1 + ‖η - crLatPt b L t n‖)⁻¹ ^ 4 :=
  Summable.of_nonneg_of_le (fun n => by positivity) (crLatDecay_le b hL t η)
    ((summable_shift (crLatCoord b L t η)).mul_left _)

/-- **R2, uniform bound.** `Σₙ (1 + ‖η - pₙ‖)⁻⁴ ≤ M(L)`, uniformly in the frequency `η`, the
basis `b` and the shift `t`. -/
theorem tsum_crLatDecay_le (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (t : Fin 3 → ℝ) (η : R3) :
    ∑' n : Fin 3 → ℤ, (1 + ‖η - crLatPt b L t n‖)⁻¹ ^ 4 ≤ crLatM L := by
  calc ∑' n : Fin 3 → ℤ, (1 + ‖η - crLatPt b L t n‖)⁻¹ ^ 4
      ≤ ∑' n : Fin 3 → ℤ, max 1 (2 * L) ^ 4 * (1 + ‖crLatCoord b L t η - intVec3 n‖)⁻¹ ^ 4 :=
        Summable.tsum_le_tsum (crLatDecay_le b hL t η) (summable_crLatDecay b hL t η)
          ((summable_shift _).mul_left _)
    _ = max 1 (2 * L) ^ 4 * ∑' n : Fin 3 → ℤ, (1 + ‖crLatCoord b L t η - intVec3 n‖)⁻¹ ^ 4 :=
        tsum_mul_left
    _ ≤ crLatM L :=
        mul_le_mul_of_nonneg_left (tsum_shift_le _) (by positivity)

/-! ## 4. Functions with fourth-order decay, and Schwartz functions -/

/-- **R2 for decaying functions.** If `‖g y‖ ≤ C (1 + ‖y‖)⁻⁴` then `n ↦ ‖g (η - pₙ)‖` is summable
and `Σₙ ‖g (η - pₙ)‖ ≤ C M(L)`, uniformly in `η`, `b`, `t`. -/
theorem summable_tsum_decay_crLatPt_le {E : Type*} [SeminormedAddCommGroup E] {g : R3 → E}
    {C : ℝ} (hg : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖)⁻¹ ^ 4)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (t : Fin 3 → ℝ) (η : R3) :
    Summable (fun n : Fin 3 → ℤ => ‖g (η - crLatPt b L t n)‖) ∧
      ∑' n : Fin 3 → ℤ, ‖g (η - crLatPt b L t n)‖ ≤ C * crLatM L := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hg 0)
    simpa using this
  have hs : Summable (fun n : Fin 3 → ℤ => ‖g (η - crLatPt b L t n)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hg _)
      ((summable_crLatDecay b hL t η).mul_left C)
  refine ⟨hs, ?_⟩
  calc ∑' n : Fin 3 → ℤ, ‖g (η - crLatPt b L t n)‖
      ≤ ∑' n : Fin 3 → ℤ, C * (1 + ‖η - crLatPt b L t n‖)⁻¹ ^ 4 :=
        Summable.tsum_le_tsum (fun n => hg _) hs ((summable_crLatDecay b hL t η).mul_left C)
    _ = C * ∑' n : Fin 3 → ℤ, (1 + ‖η - crLatPt b L t n‖)⁻¹ ^ 4 := tsum_mul_left
    _ ≤ C * crLatM L := mul_le_mul_of_nonneg_left (tsum_crLatDecay_le b hL t η) hC

/-- Schwartz functions decay to fourth order: `‖Ψ y‖ ≤ C_Ψ (1 + ‖y‖)⁻⁴` with
`C_Ψ = 2⁴ · sup_{m ≤ (4,0)} ‖Ψ‖_m`. -/
def schwartzDecayConst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ψ : 𝓢(R3, F)) :
    ℝ :=
  2 ^ 4 * (Finset.Iic ((4 : ℕ), (0 : ℕ))).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) Ψ

theorem norm_schwartz_le_decay {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : 𝓢(R3, F)) (y : R3) :
    ‖Ψ y‖ ≤ schwartzDecayConst Ψ * (1 + ‖y‖)⁻¹ ^ 4 := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((4 : ℕ), (0 : ℕ)))
    (k := 4) (n := 0) le_rfl le_rfl Ψ y
  rw [norm_iteratedFDeriv_zero] at h
  have hpos : 0 < (1 + ‖y‖) ^ 4 := by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact h

/-- **R2 for Schwartz functions.** For `Ψ ∈ 𝓢(ℝ³)`, `Σₙ ‖Ψ (η - pₙ)‖ ≤ C_Ψ M(L)` uniformly in the
frequency `η`, the basis `b` and the shift `t` (and the sum converges). -/
theorem summable_tsum_norm_schwartz_crLatPt_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Ψ : 𝓢(R3, F)) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (t : Fin 3 → ℝ) (η : R3) :
    Summable (fun n : Fin 3 → ℤ => ‖Ψ (η - crLatPt b L t n)‖) ∧
      ∑' n : Fin 3 → ℤ, ‖Ψ (η - crLatPt b L t n)‖ ≤ schwartzDecayConst Ψ * crLatM L :=
  summable_tsum_decay_crLatPt_le (norm_schwartz_le_decay Ψ) b hL t η

end MathlibExt.Analysis.Scattering.CaroRogersLatticeSum3D
