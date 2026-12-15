/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Super-resolution of point scatterers: Prony recovery from `2K` Fourier samples

A cloud of `K` point scatterers at positions `x j ∈ ℝᵈ` with complex amplitudes `a j` has (Born)
Fourier data `F ξ = ∑ⱼ a j · exp (-i ⟪x j, ξ⟫)`. This file proves, with explicit closed forms:

1. **Identifiability from `2K` samples, and its sharpness.** For spike measures `μ : ℂ →₀ ℂ`
   with power moments `moment μ n = ∑_z μ z · zⁿ`, two measures with at most `K` atoms each and
   equal moments for `n < 2K` are equal (`eq_of_moment_eq`); `2K - 1` moments do not suffice
   (`exists_ne_of_moment_eq`).
2. **Closed-form Prony recovery.** For distinct nodes `z` and nonzero amplitudes `a`, the Hankel
   matrix of the samples factors as `Vᵀ · diag a · V` (`hankel_powSum`) and is invertible; solving
   it gives the coefficients of `∏ⱼ (X - z j)` (`pronyPoly_eq`), whose roots are exactly the
   nodes (`recoveredNodes_eq`). Amplitudes are read off by the Lagrange functional (`ampAt_eq`).
   Everything depends only on the samples `n < 2K` (`recoveredNodes_congr`).
3. **`ℝᵈ` recovery.** Sampling `F` at `n • ξ` (`n < 2K`) and at `n • ξ + h • eᵢ` (`n < K`) gives the
   projections, the amplitudes and every coordinate of every scatterer
   (`scatterers_recovered`), from `2K + d·K` samples, when the projections `⟪x j, ξ⟫` are distinct
   and lie in `(-π, π)` and `|h · x j i| < π`.
4. **Stability with a minimum-separation constant.** With nodes known, the amplitude read-off is
   Lipschitz in the data with constant `∏_{u ≠ w} (1 + ‖u‖) / ‖w - u‖` (`norm_ampAt_sub_le`);
   on the unit circle with node separation `s` it is `(2 / s)^(K-1)`, and for projections in
   `[-π/2, π/2]` with separation `Δ` it is `(π / Δ)^(K-1)` (`norm_amp_noisy_sub_le`).

## Scope

"Beurling–Malliavin" in the module name is the name of the board rung: no Beurling–Malliavin
multiplier or density theorem is stated or proved here. The noisy-stability statement is for the
amplitudes with the nodes known; stability of the recovered node *locations* under noise (root
perturbation of the Prony polynomial) is not attacked.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND

open Polynomial Finset Complex Matrix

/-! ## 1. Spike measures, moments, identifiability -/

/-- Power moment `∑_z μ z · zⁿ` of the spike measure `∑_z μ z · δ_z`. -/
noncomputable def moment (μ : ℂ →₀ ℂ) (n : ℕ) : ℂ := μ.sum fun z c => c * z ^ n

theorem moment_sub (μ ν : ℂ →₀ ℂ) (n : ℕ) : moment (μ - ν) n = moment μ n - moment ν n :=
  Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _

/-- A spike measure with at most `m` atoms whose first `m` moments vanish is zero
(Vandermonde injectivity). -/
theorem eq_zero_of_moment_eq_zero (μ : ℂ →₀ ℂ) (m : ℕ) (hm : μ.support.card ≤ m)
    (h : ∀ n < m, moment μ n = 0) : μ = 0 := by
  classical
  set s := μ.support
  let e : Fin s.card ≃ s := s.equivFin.symm
  let v : Fin s.card → ℂ := fun i => (e i : ℂ)
  have hv : Function.Injective v := fun i j hij => e.injective (Subtype.ext hij)
  have hc : (fun i => μ (v i)) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero
      (by rw [det_transpose]; exact det_vandermonde_ne_zero_iff.2 hv) (funext fun j => ?_)
    have hj := h j (lt_of_lt_of_le j.isLt hm)
    rw [moment, Finsupp.sum, ← Finset.sum_coe_sort] at hj
    rw [Pi.zero_apply, ← hj, ← Equiv.sum_comp e (fun z : s => μ z * (z : ℂ) ^ (j : ℕ))]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, vandermonde_apply, v]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← Finsupp.support_eq_empty]
  by_contra hne
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have := congrFun hc (e.symm ⟨z, hz⟩)
  simp only [v, Equiv.apply_symm_apply, Pi.zero_apply] at this
  exact (Finsupp.mem_support_iff.1 hz) this

/-- **Identifiability from `2K` samples.** Two spike measures with at most `K` atoms each and the
same moments `n < 2K` coincide. -/
theorem eq_of_moment_eq (K : ℕ) (μ ν : ℂ →₀ ℂ) (hμ : μ.support.card ≤ K)
    (hν : ν.support.card ≤ K) (h : ∀ n < 2 * K, moment μ n = moment ν n) : μ = ν := by
  classical
  refine sub_eq_zero.1 (eq_zero_of_moment_eq_zero (μ - ν) (2 * K) ?_ fun n hn => ?_)
  · calc (μ - ν).support.card ≤ (μ.support ∪ ν.support).card :=
          Finset.card_le_card Finsupp.support_sub
      _ ≤ μ.support.card + ν.support.card := Finset.card_union_le _ _
      _ ≤ 2 * K := by omega
  · rw [moment_sub, h n hn, sub_self]

theorem moment_sum_single {ι : Type*} (s : Finset ι) (w : ι → ℂ) (c : ι → ℂ) (n : ℕ) :
    moment (∑ i ∈ s, Finsupp.single (w i) (c i)) n = ∑ i ∈ s, c i * w i ^ n := by
  rw [moment, ← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  exact Finset.sum_congr rfl fun i _ => Finsupp.sum_single_index (zero_mul _)

theorem card_support_sum_single_le {ι : Type*} (s : Finset ι) (w : ι → ℂ) (c : ι → ℂ) :
    (∑ i ∈ s, Finsupp.single (w i) (c i)).support.card ≤ s.card := by
  classical
  calc _ ≤ (s.biUnion fun i => (Finsupp.single (w i) (c i)).support).card :=
        Finset.card_le_card Finsupp.support_finsetSum
    _ ≤ ∑ i ∈ s, (Finsupp.single (w i) (c i)).support.card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i _ => by
        simpa using Finset.card_le_card Finsupp.support_single_subset
    _ = s.card := by simp

/-- **Sharpness: `2K - 1` samples do not suffice.** For every `K ≥ 1` there are two different
spike measures with at most `K` atoms each and equal moments `n < 2K - 1`. -/
theorem exists_ne_of_moment_eq (K : ℕ) (hK : 1 ≤ K) :
    ∃ μ ν : ℂ →₀ ℂ, μ.support.card ≤ K ∧ ν.support.card ≤ K ∧ μ ≠ ν ∧
      ∀ n < 2 * K - 1, moment μ n = moment ν n := by
  classical
  let w : Fin (K + K) → ℂ := fun i => ((i : ℕ) : ℂ)
  have hw : Function.Injective w := fun i j hij => Fin.ext (Nat.cast_injective hij)
  let M : Matrix (Fin (2 * K - 1)) (Fin (K + K)) ℂ := Matrix.of fun n i => w i ^ (n : ℕ)
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨c, hcmem, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hMc : ∀ n < 2 * K - 1, ∑ i, c i * w i ^ n = 0 := by
    intro n hn
    have := congrFun (LinearMap.mem_ker.1 hcmem) ⟨n, hn⟩
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  refine ⟨∑ i : Fin K, Finsupp.single (w (Fin.castAdd K i)) (c (Fin.castAdd K i)),
    ∑ i : Fin K, Finsupp.single (w (Fin.natAdd K i)) (-c (Fin.natAdd K i)),
    (card_support_sum_single_le _ _ _).trans (by simp),
    (card_support_sum_single_le _ _ _).trans (by simp), ?_, fun n hn => ?_⟩
  · intro hEq
    apply hc0
    funext i
    have key : ∀ j : Fin (K + K),
        (∑ i : Fin K, Finsupp.single (w (Fin.castAdd K i)) (c (Fin.castAdd K i)) -
          ∑ i : Fin K, Finsupp.single (w (Fin.natAdd K i)) (-c (Fin.natAdd K i))) (w j) = c j := by
      intro j
      have hsplit : (∑ i : Fin K, Finsupp.single (w (Fin.castAdd K i)) (c (Fin.castAdd K i)) -
          ∑ i : Fin K, Finsupp.single (w (Fin.natAdd K i)) (-c (Fin.natAdd K i))) =
          ∑ i : Fin (K + K), Finsupp.single (w i) (c i) := by
        rw [Fin.sum_univ_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        simp [Finsupp.single_neg]
      rw [hsplit, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        exact Finsupp.single_eq_of_ne (fun h => hb (hw h.symm))
      · simp
    rw [← key i, hEq, sub_self, Finsupp.zero_apply, Pi.zero_apply]
  · rw [moment_sum_single, moment_sum_single, ← sub_eq_zero, ← hMc n hn, Fin.sum_univ_add]
    simp [neg_mul, Finset.sum_neg_distrib]

/-! ## 2. Closed-form Prony recovery -/

variable {K : ℕ}

/-- Samples `yₙ = ∑ⱼ a j · (z j)ⁿ` of the indexed spike train. -/
noncomputable def powSum (z a : Fin K → ℂ) (n : ℕ) : ℂ := ∑ j, a j * z j ^ n

theorem moment_eq_powSum (z a : Fin K → ℂ) (n : ℕ) :
    moment (∑ j, Finsupp.single (z j) (a j)) n = powSum z a n :=
  moment_sum_single _ _ _ _

/-- The `K × K` Hankel matrix `(y (n + l))_{n,l}` of the samples. -/
noncomputable def hankel (y : ℕ → ℂ) (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun n l => y ((n : ℕ) + l)

theorem hankel_powSum (z a : Fin K → ℂ) :
    hankel (powSum z a) K = (vandermonde z)ᵀ * diagonal a * vandermonde z := by
  ext n l
  rw [Matrix.mul_apply]
  simp only [hankel, powSum, Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
    vandermonde_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem det_hankel_ne_zero (z a : Fin K → ℂ) (hz : Function.Injective z) (ha : ∀ j, a j ≠ 0) :
    (hankel (powSum z a) K).det ≠ 0 := by
  rw [hankel_powSum, det_mul, det_mul, det_transpose, det_diagonal]
  have hV := det_vandermonde_ne_zero_iff.2 hz
  exact mul_ne_zero (mul_ne_zero hV (Finset.prod_ne_zero_iff.2 fun j _ => ha j)) hV

/-- The node polynomial `∏ⱼ (X - z j)`. -/
noncomputable def nodePoly (z : Fin K → ℂ) : ℂ[X] := ∏ j, (X - C (z j))

theorem nodePoly_monic (z : Fin K → ℂ) : (nodePoly z).Monic := monic_prod_X_sub_C _ _

theorem natDegree_nodePoly (z : Fin K → ℂ) : (nodePoly z).natDegree = K := by
  rw [nodePoly, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (z j)]
  simp

theorem nodePoly_eq_sum (z : Fin K → ℂ) :
    nodePoly z = X ^ K + ∑ l : Fin K, C ((nodePoly z).coeff l) * X ^ (l : ℕ) := by
  conv_lhs => rw [(nodePoly_monic z).as_sum, natDegree_nodePoly]
  rw [Fin.sum_univ_eq_sum_range (fun l => C ((nodePoly z).coeff l) * X ^ l)]

theorem nodeCoeff_relation (z : Fin K → ℂ) (j : Fin K) :
    ∑ l : Fin K, (nodePoly z).coeff l * z j ^ (l : ℕ) = -z j ^ K := by
  have h0 : (nodePoly z).eval (z j) = 0 := by
    rw [nodePoly, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [nodePoly_eq_sum, eval_add, eval_finsetSum] at h0
  simp only [eval_pow, eval_X, eval_mul, eval_C] at h0
  linear_combination h0

/-- The node-polynomial coefficients solve the Hankel (Prony) system. -/
theorem hankel_mulVec_nodeCoeff (z a : Fin K → ℂ) :
    hankel (powSum z a) K *ᵥ (fun l : Fin K => (nodePoly z).coeff (l : ℕ)) =
      fun n : Fin K => -powSum z a ((n : ℕ) + K) := by
  funext n
  simp only [Matrix.mulVec, dotProduct, hankel, Matrix.of_apply, powSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := nodeCoeff_relation z j
  calc ∑ l : Fin K, a j * z j ^ ((n : ℕ) + l) * (nodePoly z).coeff l
      = a j * z j ^ (n : ℕ) * ∑ l : Fin K, (nodePoly z).coeff l * z j ^ (l : ℕ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = -(a j * z j ^ ((n : ℕ) + K)) := by rw [this]; ring

/-- Prony coefficients computed from the data alone: solve the Hankel system. -/
noncomputable def pronyCoeffs (y : ℕ → ℂ) (K : ℕ) : Fin K → ℂ :=
  (hankel y K)⁻¹ *ᵥ fun n => -y ((n : ℕ) + K)

/-- The Prony polynomial `X^K + ∑ₗ cₗ Xˡ` built from the data alone. -/
noncomputable def pronyPoly (y : ℕ → ℂ) (K : ℕ) : ℂ[X] :=
  X ^ K + ∑ l : Fin K, C (pronyCoeffs y K l) * X ^ (l : ℕ)

/-- The recovered node set: the roots of the Prony polynomial. -/
noncomputable def recoveredNodes (y : ℕ → ℂ) (K : ℕ) : Finset ℂ := (pronyPoly y K).roots.toFinset

theorem pronyCoeffs_eq (z a : Fin K → ℂ) (hz : Function.Injective z) (ha : ∀ j, a j ≠ 0) :
    pronyCoeffs (powSum z a) K = fun l : Fin K => (nodePoly z).coeff (l : ℕ) := by
  have hu : IsUnit (hankel (powSum z a) K).det :=
    isUnit_iff_ne_zero.2 (det_hankel_ne_zero z a hz ha)
  rw [pronyCoeffs, ← hankel_mulVec_nodeCoeff, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
    Matrix.one_mulVec]

/-- **Prony.** The data-built polynomial is the node polynomial. -/
theorem pronyPoly_eq (z a : Fin K → ℂ) (hz : Function.Injective z) (ha : ∀ j, a j ≠ 0) :
    pronyPoly (powSum z a) K = ∏ j, (X - C (z j)) := by
  rw [pronyPoly, pronyCoeffs_eq z a hz ha]
  exact (nodePoly_eq_sum z).symm

/-- **Prony.** The roots of the data-built polynomial are exactly the nodes. -/
theorem recoveredNodes_eq (z a : Fin K → ℂ) (hz : Function.Injective z) (ha : ∀ j, a j ≠ 0) :
    recoveredNodes (powSum z a) K = Finset.univ.image z := by
  classical
  rw [recoveredNodes, pronyPoly_eq z a hz ha,
    ← Finset.prod_image (f := fun w => X - C w) (fun i _ j _ h => hz h), roots_prod_X_sub_C]
  exact Finset.val_toFinset _

theorem pronyCoeffs_congr (y y' : ℕ → ℂ) (h : ∀ n < 2 * K, y n = y' n) :
    pronyCoeffs y K = pronyCoeffs y' K := by
  have hH : hankel y K = hankel y' K := by
    ext n l; simp only [hankel, Matrix.of_apply]; exact h _ (by omega)
  have hb : (fun n : Fin K => -y ((n : ℕ) + K)) = fun n : Fin K => -y' ((n : ℕ) + K) := by
    funext n; rw [h _ (by omega)]
  rw [pronyCoeffs, pronyCoeffs, hH, hb]

/-- The recovered nodes depend only on the samples `n < 2K`. -/
theorem recoveredNodes_congr (y y' : ℕ → ℂ) (h : ∀ n < 2 * K, y n = y' n) :
    recoveredNodes y K = recoveredNodes y' K := by
  rw [recoveredNodes, recoveredNodes, pronyPoly, pronyPoly, pronyCoeffs_congr y y' h]

/-- Amplitude read-off at a node `w` of the node set `Z`: the Lagrange functional
`∑_{n < #Z} (coeff of Xⁿ in Lagrange basis at w) · yₙ`. -/
noncomputable def ampAt (y : ℕ → ℂ) (Z : Finset ℂ) (w : ℂ) : ℂ :=
  ∑ n ∈ range Z.card, (Lagrange.basis Z id w).coeff n * y n

theorem ampAt_powSum (z a : Fin K → ℂ) (Z : Finset ℂ) (w : ℂ) (hw : w ∈ Z) :
    ampAt (powSum z a) Z w = ∑ j, a j * (Lagrange.basis Z id w).eval (z j) := by
  have hdeg : (Lagrange.basis Z id w).natDegree < Z.card := by
    rw [Lagrange.natDegree_basis (Set.injOn_id _) hw]
    have := Finset.card_pos.2 ⟨w, hw⟩
    omega
  simp only [ampAt, powSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- **Amplitude read-off.** With the recovered node set, the Lagrange functional returns the
amplitude of each node. -/
theorem ampAt_eq (z a : Fin K → ℂ) (hz : Function.Injective z) (j : Fin K) :
    ampAt (powSum z a) (Finset.univ.image z) (z j) = a j := by
  classical
  have hZ : ∀ i, z i ∈ Finset.univ.image z := fun i => Finset.mem_image_of_mem z (mem_univ i)
  rw [ampAt_powSum z a _ _ (hZ j), Finset.sum_eq_single j]
  · have h1 : (Lagrange.basis (Finset.univ.image z) id (z j)).eval (z j) = 1 :=
      Lagrange.eval_basis_self (Set.injOn_id _) (hZ j)
    rw [h1, mul_one]
  · intro i _ hij
    have h0 : (Lagrange.basis (Finset.univ.image z) id (z j)).eval (z i) = 0 :=
      Lagrange.eval_basis_of_ne (v := id) (fun h => hij (hz h).symm) (hZ i)
    rw [h0, mul_zero]
  · simp

/-! ## 3. Stability of the amplitude read-off -/

/-- `ℓ¹` norm of the first `N` coefficients of a polynomial. -/
noncomputable def coeffL1 (N : ℕ) (p : ℂ[X]) : ℝ := ∑ n ∈ range N, ‖p.coeff n‖

theorem coeffL1_C_mul (N : ℕ) (c : ℂ) (p : ℂ[X]) : coeffL1 N (C c * p) = ‖c‖ * coeffL1 N p := by
  simp [coeffL1, coeff_C_mul, Finset.mul_sum]

theorem coeffL1_X_sub_C_mul_le (N : ℕ) (u : ℂ) (p : ℂ[X]) (hp : p.natDegree < N) :
    coeffL1 (N + 1) ((X - C u) * p) ≤ (1 + ‖u‖) * coeffL1 N p := by
  have hsplit : ∀ n, ((X - C u) * p).coeff n = (X * p).coeff n - u * p.coeff n := by
    intro n; rw [sub_mul, coeff_sub, coeff_C_mul]
  have hX : ∑ n ∈ range (N + 1), ‖(X * p).coeff n‖ = coeffL1 N p := by
    rw [Finset.sum_range_succ']; simp [coeffL1, coeff_X_mul]
  have hN : ∑ n ∈ range (N + 1), ‖u * p.coeff n‖ = ‖u‖ * coeffL1 N p := by
    rw [Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt hp]
    simp [coeffL1, Finset.mul_sum]
  calc coeffL1 (N + 1) ((X - C u) * p)
      ≤ ∑ n ∈ range (N + 1), (‖(X * p).coeff n‖ + ‖u * p.coeff n‖) :=
        Finset.sum_le_sum fun n _ => by rw [hsplit]; exact norm_sub_le _ _
    _ = (1 + ‖u‖) * coeffL1 N p := by rw [Finset.sum_add_distrib, hX, hN]; ring

theorem coeffL1_prod_le (s : Finset ℂ) (c : ℂ → ℂ) :
    coeffL1 (s.card + 1) (∏ u ∈ s, C (c u) * (X - C u)) ≤ ∏ u ∈ s, ‖c u‖ * (1 + ‖u‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_assoc,
      coeffL1_C_mul]
    have hdeg : (∏ u ∈ s, C (c u) * (X - C u)).natDegree < s.card + 1 := by
      have := natDegree_prod_le (s := s) (f := fun u => C (c u) * (X - C u))
      have h1 : ∀ u ∈ s, (C (c u) * (X - C u)).natDegree ≤ 1 := fun u _ =>
        (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
      have := this.trans (Finset.sum_le_sum h1)
      simp at this
      omega
    calc ‖c a‖ * coeffL1 (s.card + 1 + 1) ((X - C a) * ∏ u ∈ s, C (c u) * (X - C u))
        ≤ ‖c a‖ * ((1 + ‖a‖) * coeffL1 (s.card + 1) (∏ u ∈ s, C (c u) * (X - C u))) :=
          mul_le_mul_of_nonneg_left (coeffL1_X_sub_C_mul_le _ _ _ hdeg) (norm_nonneg _)
      _ ≤ ‖c a‖ * ((1 + ‖a‖) * ∏ u ∈ s, ‖c u‖ * (1 + ‖u‖)) := by gcongr
      _ = ‖c a‖ * (1 + ‖a‖) * ∏ u ∈ s, ‖c u‖ * (1 + ‖u‖) := by ring

/-- `ℓ¹` bound on the Lagrange basis polynomial (Gautschi-type constant). -/
theorem coeffL1_basis_le (Z : Finset ℂ) (w : ℂ) (hw : w ∈ Z) :
    coeffL1 Z.card (Lagrange.basis Z id w) ≤ ∏ u ∈ Z.erase w, (1 + ‖u‖) / ‖w - u‖ := by
  have hcard : Z.card = (Z.erase w).card + 1 := (Finset.card_erase_add_one hw).symm
  rw [hcard]
  have := coeffL1_prod_le (Z.erase w) fun u => (w - u)⁻¹
  refine le_of_eq_of_le ?_ (this.trans (le_of_eq ?_))
  · rfl
  · refine Finset.prod_congr rfl fun u _ => ?_
    rw [norm_inv]; ring

/-- **Amplitude stability.** The read-off is Lipschitz in the first `#Z` samples, with the
Lagrange constant `∏_{u ≠ w} (1 + ‖u‖) / ‖w - u‖`. -/
theorem norm_ampAt_sub_le (y y' : ℕ → ℂ) (Z : Finset ℂ) (w : ℂ) (hw : w ∈ Z) (δ : ℝ)
    (hδ : ∀ n < Z.card, ‖y n - y' n‖ ≤ δ) :
    ‖ampAt y Z w - ampAt y' Z w‖ ≤ (∏ u ∈ Z.erase w, (1 + ‖u‖) / ‖w - u‖) * δ := by
  have h0 : 0 ≤ δ := by
    have := hδ 0 (Finset.card_pos.2 ⟨w, hw⟩); exact (norm_nonneg _).trans this
  rw [ampAt, ampAt, ← Finset.sum_sub_distrib]
  calc ‖∑ n ∈ range Z.card, ((Lagrange.basis Z id w).coeff n * y n -
        (Lagrange.basis Z id w).coeff n * y' n)‖
      ≤ ∑ n ∈ range Z.card, ‖(Lagrange.basis Z id w).coeff n‖ * δ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hδ n (Finset.mem_range.1 hn)) (norm_nonneg _)
    _ = coeffL1 Z.card (Lagrange.basis Z id w) * δ := by rw [coeffL1, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (coeffL1_basis_le Z w hw) h0

/-- Unit-circle nodes with minimum separation `s`: the Lagrange constant is `(2 / s)^(#Z - 1)`. -/
theorem lagrangeConst_le_of_sep (Z : Finset ℂ) (w : ℂ) (hw : w ∈ Z) (s : ℝ) (hs : 0 < s)
    (hunit : ∀ u ∈ Z, ‖u‖ = 1) (hsep : ∀ u ∈ Z, u ≠ w → s ≤ ‖w - u‖) :
    ∏ u ∈ Z.erase w, (1 + ‖u‖) / ‖w - u‖ ≤ (2 / s) ^ (Z.card - 1) := by
  rw [← Finset.card_erase_of_mem hw, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun u _ => by positivity) fun u hu => ?_
  obtain ⟨hne, huZ⟩ := Finset.mem_erase.1 hu
  rw [hunit u huZ, one_add_one_eq_two]
  exact div_le_div_of_nonneg_left (by norm_num) hs (hsep u huZ hne)

/-! ## 4. Point scatterers in `ℝᵈ` -/

variable {d : ℕ}

/-- The unimodular phase `exp (-i t)`. -/
noncomputable def phase (t : ℝ) : ℂ := Complex.exp (-((t : ℂ) * I))

theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  rw [phase, ← neg_mul, ← ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem arg_phase (t : ℝ) (ht : |t| < Real.pi) : arg (phase t) = -t := by
  rw [phase, ← neg_mul, ← ofReal_neg, Complex.exp_mul_I]
  exact arg_cos_add_sin_mul_I ⟨by linarith [abs_lt.1 ht], by linarith [abs_lt.1 ht]⟩

theorem phase_injOn {s t : ℝ} (hs : |s| < Real.pi) (ht : |t| < Real.pi) (h : phase s = phase t) :
    s = t := by
  have := congrArg arg h
  rw [arg_phase s hs, arg_phase t ht] at this
  linarith

/-- `‖e^{-is} - e^{-it}‖ = 2 |sin ((s - t) / 2)|`, bounded below by `(2/π) |s - t|` for
`|s - t| ≤ π` (Jordan). -/
theorem norm_phase_sub_ge (s t : ℝ) (h : |s - t| ≤ Real.pi) :
    2 / Real.pi * |s - t| ≤ ‖phase s - phase t‖ := by
  have hfac : phase s - phase t = phase t * (Complex.exp (I * ((t - s : ℝ) : ℂ)) - 1) := by
    simp only [phase, mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring_nf
  rw [hfac, norm_mul, norm_phase, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have hpi := Real.pi_pos
  have key : 2 / Real.pi * (|s - t| / 2) ≤ |Real.sin ((t - s) / 2)| := by
    rw [show (t - s) / 2 = -((s - t) / 2) by ring, Real.sin_neg, abs_neg]
    rcases le_total 0 (s - t) with hst | hst
    · rw [abs_of_nonneg hst]
      refine (Real.mul_le_sin (by linarith) ?_).trans (le_abs_self _)
      rw [abs_of_nonneg hst] at h; linarith
    · rw [abs_of_nonpos hst]
      have := Real.mul_le_sin (x := -((s - t) / 2)) (by linarith) (by
        rw [abs_of_nonpos hst] at h; linarith)
      rw [Real.sin_neg] at this
      refine le_trans (le_of_eq (by ring)) (this.trans (neg_le_abs _))
  nlinarith [abs_nonneg (s - t)]

/-- Born Fourier data of `K` point scatterers at `x j ∈ ℝᵈ` with amplitudes `a j`. -/
noncomputable def fourierData (x : Fin K → Fin d → ℝ) (a : Fin K → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  ∑ j, a j * phase (x j ⬝ᵥ ξ)

/-- The node of scatterer `j` along the probing direction `ξ`. -/
noncomputable def node (x : Fin K → Fin d → ℝ) (ξ : Fin d → ℝ) (j : Fin K) : ℂ :=
  phase (x j ⬝ᵥ ξ)

theorem fourierData_line (x : Fin K → Fin d → ℝ) (a : Fin K → ℂ) (ξ η : Fin d → ℝ) (n : ℕ) :
    fourierData x a ((n : ℝ) • ξ + η) =
      powSum (node x ξ) (fun j => a j * phase (x j ⬝ᵥ η)) n := by
  simp only [fourierData, powSum, node]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, phase, phase, phase, ← Complex.exp_nat_mul,
    mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Stage-1 samples `F (n • ξ)`. -/
noncomputable def lineSamples (F : (Fin d → ℝ) → ℂ) (ξ η : Fin d → ℝ) (n : ℕ) : ℂ :=
  F ((n : ℝ) • ξ + η)

/-- Recovered node set from `F (n • ξ)`, `n < 2K`. -/
noncomputable def recNodes (F : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) (K : ℕ) : Finset ℂ :=
  recoveredNodes (lineSamples F ξ 0) K

/-- Recovered amplitude at node `w`. -/
noncomputable def recAmp (F : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) (K : ℕ) (w : ℂ) : ℂ :=
  ampAt (lineSamples F ξ 0) (recNodes F ξ K) w

/-- Recovered projection `⟪x, η⟫` of the scatterer at node `w`, from `F (n • ξ + η)`, `n < K`. -/
noncomputable def recProj (F : (Fin d → ℝ) → ℂ) (ξ η : Fin d → ℝ) (K : ℕ) (w : ℂ) : ℝ :=
  -arg (ampAt (lineSamples F ξ η) (recNodes F ξ K) w / recAmp F ξ K w)

/-- Recovered position of the scatterer at node `w`, coordinate `i` probed by `h • eᵢ`. -/
noncomputable def recPoint (F : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) (h : ℝ) (K : ℕ) (w : ℂ) :
    Fin d → ℝ :=
  fun i => recProj F ξ (h • Pi.single i 1) K w / h

theorem node_injective (x : Fin K → Fin d → ℝ) (ξ : Fin d → ℝ)
    (hπ : ∀ j, |x j ⬝ᵥ ξ| < Real.pi) (hinj : Function.Injective fun j => x j ⬝ᵥ ξ) :
    Function.Injective (node x ξ) :=
  fun i j hij => hinj (phase_injOn (hπ i) (hπ j) hij)

theorem lineSamples_fourierData (x : Fin K → Fin d → ℝ) (a : Fin K → ℂ) (ξ η : Fin d → ℝ) :
    lineSamples (fourierData x a) ξ η = powSum (node x ξ) (fun j => a j * phase (x j ⬝ᵥ η)) :=
  funext fun n => fourierData_line x a ξ η n

theorem recNodes_fourierData (x : Fin K → Fin d → ℝ) (a : Fin K → ℂ) (ξ : Fin d → ℝ)
    (hπ : ∀ j, |x j ⬝ᵥ ξ| < Real.pi) (hinj : Function.Injective fun j => x j ⬝ᵥ ξ)
    (ha : ∀ j, a j ≠ 0) :
    recNodes (fourierData x a) ξ K = Finset.univ.image (node x ξ) := by
  rw [recNodes, lineSamples_fourierData]
  refine recoveredNodes_eq _ _ (node_injective x ξ hπ hinj) fun j => ?_
  simpa [phase] using ha j

theorem ampAt_line (x : Fin K → Fin d → ℝ) (a : Fin K → ℂ) (ξ η : Fin d → ℝ)
    (hπ : ∀ j, |x j ⬝ᵥ ξ| < Real.pi) (hinj : Function.Injective fun j => x j ⬝ᵥ ξ)
    (ha : ∀ j, a j ≠ 0) (j : Fin K) :
    ampAt (lineSamples (fourierData x a) ξ η) (recNodes (fourierData x a) ξ K) (node x ξ j) =
      a j * phase (x j ⬝ᵥ η) := by
  rw [recNodes_fourierData x a ξ hπ hinj ha, lineSamples_fourierData]
  exact ampAt_eq _ _ (node_injective x ξ hπ hinj) j

/-- **Closed-form `ℝᵈ` super-resolution.** From `F (n • ξ)` (`n < 2K`) and `F (n • ξ + h • eᵢ)`
(`n < K`, each coordinate `i`): the recovered node set is the set of scatterer nodes, and at the
node of scatterer `j` the recovered amplitude is `a j`, the recovered projection is `⟪x j, ξ⟫`,
and the recovered position is `x j`. -/
theorem scatterers_recovered (x : Fin K → Fin d → ℝ) (a : Fin K → ℂ) (ξ : Fin d → ℝ) (h : ℝ)
    (hh : h ≠ 0) (hπ : ∀ j, |x j ⬝ᵥ ξ| < Real.pi) (hinj : Function.Injective fun j => x j ⬝ᵥ ξ)
    (ha : ∀ j, a j ≠ 0) (hcoord : ∀ j i, |h * x j i| < Real.pi) :
    recNodes (fourierData x a) ξ K = Finset.univ.image (node x ξ) ∧
      ∀ j, recAmp (fourierData x a) ξ K (node x ξ j) = a j ∧
        -arg (node x ξ j) = x j ⬝ᵥ ξ ∧
        recPoint (fourierData x a) ξ h K (node x ξ j) = x j := by
  refine ⟨recNodes_fourierData x a ξ hπ hinj ha, fun j => ⟨?_, ?_, ?_⟩⟩
  · have := ampAt_line x a ξ 0 hπ hinj ha j
    simpa [recAmp, phase] using this
  · rw [node, arg_phase _ (hπ j), neg_neg]
  · funext i
    have h1 := ampAt_line x a ξ 0 hπ hinj ha j
    have h2 := ampAt_line x a ξ (h • Pi.single i 1) hπ hinj ha j
    simp only [dotProduct_zero, phase, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
      mul_one] at h1
    have hdot : x j ⬝ᵥ (h • Pi.single i 1) = h * x j i := by
      rw [dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    rw [recPoint, recProj, recAmp, h1, h2, hdot, mul_div_cancel_left₀ _ (ha j),
      arg_phase _ (hcoord j i), neg_neg, mul_div_cancel_left₀ _ hh]

/-- **Noisy amplitude stability with a minimum-separation constant.** If the projections
`⟪x j, ξ⟫` lie in `[-π/2, π/2]` and are pairwise `Δ`-separated, and the measured samples
`G (n • ξ)` are within `δ` of the true ones for `n < K`, then reading off amplitudes at the true
nodes loses at most `(π / Δ)^(K-1) · δ`. -/
theorem norm_amp_noisy_sub_le (x : Fin K → Fin d → ℝ) (a : Fin K → ℂ) (ξ : Fin d → ℝ)
    (Δ : ℝ) (hΔ : 0 < Δ) (hhalf : ∀ j, |x j ⬝ᵥ ξ| ≤ Real.pi / 2)
    (hsep : ∀ i j, i ≠ j → Δ ≤ |x i ⬝ᵥ ξ - x j ⬝ᵥ ξ|) (G : (Fin d → ℝ) → ℂ) (δ : ℝ)
    (hδ : ∀ n < K, ‖G ((n : ℝ) • ξ) - fourierData x a ((n : ℝ) • ξ)‖ ≤ δ) (j : Fin K) :
    ‖ampAt (lineSamples G ξ 0) (Finset.univ.image (node x ξ)) (node x ξ j) - a j‖ ≤
      (Real.pi / Δ) ^ (K - 1) * δ := by
  classical
  have hpi := Real.pi_pos
  have hinj : Function.Injective fun j => x j ⬝ᵥ ξ := fun i j hij => by
    by_contra hne
    have := hsep i j hne
    simp only at hij
    rw [hij, sub_self, abs_zero] at this
    linarith
  have hπ : ∀ j, |x j ⬝ᵥ ξ| < Real.pi := fun j => by linarith [hhalf j]
  have hz := node_injective x ξ hπ hinj
  set Z := Finset.univ.image (node x ξ)
  have hZc : Z.card = K := by
    rw [Finset.card_image_of_injective _ hz, Finset.card_univ, Fintype.card_fin]
  have hwZ : node x ξ j ∈ Z := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have htrue : ampAt (lineSamples (fourierData x a) ξ 0) Z (node x ξ j) = a j := by
    rw [lineSamples_fourierData]
    have := ampAt_eq (node x ξ) (fun j => a j * phase (x j ⬝ᵥ 0)) hz j
    simpa [phase] using this
  rw [← htrue]
  refine (norm_ampAt_sub_le _ _ Z _ hwZ δ fun n hn => ?_).trans ?_
  · rw [hZc] at hn
    simpa [lineSamples] using hδ n hn
  · have hδ0 : 0 ≤ δ := by
      rcases Nat.eq_zero_or_pos K with hK | hK
      · exact absurd j.isLt (by omega)
      · exact (norm_nonneg _).trans (hδ 0 hK)
    refine mul_le_mul_of_nonneg_right ?_ hδ0
    have hs : 0 < 2 * Δ / Real.pi := by positivity
    have := lagrangeConst_le_of_sep Z _ hwZ (2 * Δ / Real.pi) hs ?_ ?_
    · rw [hZc] at this
      refine this.trans (le_of_eq ?_)
      congr 1; field_simp
    · intro u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu
      exact norm_phase _
    · intro u hu hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hu
      have hij : i ≠ j := fun h => hne (h ▸ rfl)
      have hle : |x j ⬝ᵥ ξ - x i ⬝ᵥ ξ| ≤ Real.pi := by
        have := abs_sub (x j ⬝ᵥ ξ) (x i ⬝ᵥ ξ)
        linarith [hhalf i, hhalf j]
      have hge := norm_phase_sub_ge (x j ⬝ᵥ ξ) (x i ⬝ᵥ ξ) hle
      have hΔji := hsep j i (Ne.symm hij)
      calc 2 * Δ / Real.pi = 2 / Real.pi * Δ := by ring
        _ ≤ 2 / Real.pi * |x j ⬝ᵥ ξ - x i ⬝ᵥ ξ| := by gcongr
        _ ≤ _ := hge

end MathlibExt.Analysis.Scattering.BeurlingMalliavinSuperResolutionTomographyND
