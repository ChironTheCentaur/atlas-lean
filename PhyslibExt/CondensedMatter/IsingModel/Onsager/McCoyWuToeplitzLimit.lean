/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.TorusRowCorrelationPfaffian
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.MetricSpace.Sequences

/-!

# The McCoy–Wu Toeplitz limit: sector reduction without signs

PR #68 (`TorusRowCorrelationPfaffian`) writes the torus row correlation as
`⟨σ_{0,0} σ_{N,0}⟩_{T_L} = x^N Σ(w_γ) / Σ(x)`, `Σ = S₁₁ + S₁₀ + S₀₁ - S₀₀`, with
`S_{ab}(w)² = det (1 - Λ_{ab}(w))`, and leaves `TorusPfaffianToeplitzLimit β` (the `L → ∞` limit of
that ratio is the Toeplitz determinant `D_N(φ_β)`) as a named `Prop`. This file removes the two
obstacles that sit between determinant asymptotics and that `Prop`: the **sign** of each Pfaffian
(determinants only see `S_{ab}²`) and the **four spin sectors**.

## i. Overview

Let `x = tanh β`, `0 < β ≠ β_c`, and let `w_s` be the edge weight equal to `s` on the row path `γ_N`
and `x` elsewhere (so `w_x ≡ x` and `w_{x⁻¹} = w_γ`).

* **Sector polynomials.** `s ↦ x^N S_{ab}(w_s) / S_{ab}(x)` is a polynomial `P^{ab}_L` of degree
  `≤ N` with `P^{ab}_L(x) = x^N` (`torusSectorRatioPoly`). Its square is the determinant ratio
  `x^{2N} det (1 - Λ_{ab}(w_s)) / det (1 - Λ_{ab}(x))` (`sq_eval_torusSectorRatioPoly`), and
  `S_{ab}(x) ≠ 0` off `β_c` (`torusSector_const_ne_zero`, from `ons_spinDet_pos`).
* **Square roots of limits.** If polynomials of bounded degree, normalised to a fixed nonzero value
  at one point, have pointwise convergent squares, they converge, and the limit is the unique
  normalised polynomial square root (`mwt_tendsto_eval_of_sq_tendsto`): coefficients are bounded by
  Lagrange interpolation, cluster points are square roots, and `p² = p'²`, `p(z₀) = p'(z₀) ≠ 0`
  forces `p = p'` in the domain `ℂ[X]`. So **no sign has to be chosen**.
* **Sectors.** If the four determinant ratios have one common limit `q(s)`
  (`TorusSectorSquareLimit β N q`), all four sector polynomials converge to the same `p`, and since
  `|S_{ab}(x)| ≤ X_L(x) = Σ(x)/2`, the signed sector average converges too:
  `⟨σ_{0,0} σ_{N,0}⟩_{T_L} → p(x⁻¹)` (`tendsto_torusPfaffianRatioSeq_of_sectorSquare`).

What remains of `TorusPfaffianToeplitzLimit β` is therefore split into two named `Prop`s:

* `TorusSectorSquareLimit β N q` — determinant asymptotics only, no Pfaffians and no signs: the
  ratio is `x^{2N} det ((1 - R Δ_s)|_{defect darts})` (PR #68, `det_torusKW_defect`), a fixed-size
  determinant whose entries are Riemann sums of the inverse `4 × 4` Kac–Ward symbol, nonsingular for
  `β ≠ β_c`;
* `McCoyWuSquareRootValue β N q` — the algebra of Montroll–Potts–Ward: the normalised square root
  of the infinite-volume defect determinant, evaluated at `s = x⁻¹`, is `D_N(φ_β)`.

From these and PR #68 (`mcCoyWuToeplitzIdentity_of_torus`) the McCoy–Wu identity and, above `β_c`
with PR #63 and PR #50, the lattice magnetization `= Yang` follow.

## ii. Table of contents

- A. Polynomial square roots and their limits
- B. The row path has `N` edges
- C. Sector polynomials
- D. The sector reduction
- E. Back to McCoy–Wu

## iii. References

- E. W. Montroll, R. B. Potts and J. C. Ward, *Correlations and spontaneous magnetization of the
  two-dimensional Ising model*, J. Math. Phys. 4 (1963) 308-322
- B. M. McCoy and T. T. Wu, *The Two-Dimensional Ising Model*, Harvard (1973), Ch. X-XI

-/

@[expose] public section

namespace StatMech.Onsager

open Finset Filter Topology Polynomial StatMech.Ising
open scoped symmDiff

/-! ## A. Polynomial square roots and their limits -/

section PolySqrt

/-- Square roots of a polynomial square, normalised at one point, are unique. -/
theorem mwt_poly_eq_of_sq_eval_eq {p p' : ℂ[X]} {z₀ : ℂ}
    (hsq : ∀ s : ℝ, p.eval (s : ℂ) ^ 2 = p'.eval (s : ℂ) ^ 2)
    (h₀ : p.eval z₀ = p'.eval z₀) (hne : p.eval z₀ ≠ 0) : p = p' := by
  have hP : p ^ 2 = p' ^ 2 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := Set.range (fun s : ℝ => (s : ℂ)))
    · rintro _ ⟨s, rfl⟩
      simpa [eval_pow] using hsq s
    · exact Set.infinite_range_of_injective Complex.ofReal_injective
  have hmul : (p - p') * (p + p') = 0 := by
    have : (p - p') * (p + p') = p ^ 2 - p' ^ 2 := by ring
    rw [this, hP, sub_self]
  rcases mul_eq_zero.mp hmul with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg (eval z₀) h
    rw [eval_add, eval_zero, ← h₀] at this
    exact hne (by linear_combination this / 2)

/-- The polynomial with coefficient vector `c`. -/
noncomputable def mwtPolyOfCoeffs (N : ℕ) (c : Fin (N + 1) → ℂ) : ℂ[X] :=
  ∑ i : Fin (N + 1), C (c i) * X ^ (i : ℕ)

lemma mwt_natDegree_polyOfCoeffs_le (N : ℕ) (c : Fin (N + 1) → ℂ) :
    (mwtPolyOfCoeffs N c).natDegree ≤ N := by
  unfold mwtPolyOfCoeffs
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)

lemma mwt_coeff_polyOfCoeffs (N : ℕ) (c : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    (mwtPolyOfCoeffs N c).coeff i = c i := by
  unfold mwtPolyOfCoeffs
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [coeff_C_mul_X_pow, ite_eq_right]
    intro h
    exact hji (Fin.ext h.symm)
  · simp

lemma mwt_polyOfCoeffs_coeff {N : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ N) :
    mwtPolyOfCoeffs N (fun i => p.coeff i) = p := by
  ext n
  unfold mwtPolyOfCoeffs
  rw [finsetSum_coeff]
  by_cases hn : n ≤ N
  · rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_of_le hn⟩]
    · simp
    · intro j _ hj
      rw [coeff_C_mul_X_pow, ite_eq_right]
      intro h
      exact hj (Fin.ext h.symm)
    · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_C_mul_X_pow, ite_eq_right]
    have := j.isLt
    omega

lemma mwt_continuous_eval_polyOfCoeffs (N : ℕ) (z : ℂ) :
    Continuous fun c : Fin (N + 1) → ℂ => (mwtPolyOfCoeffs N c).eval z := by
  unfold mwtPolyOfCoeffs
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  fun_prop

/-- Coefficients of a polynomial of degree `≤ N` are bounded by its values at `0, 1, …, N`. -/
lemma mwt_exists_coeff_bound (N : ℕ) : ∃ K : ℝ, ∀ p : ℂ[X], p.natDegree ≤ N →
    ∀ k : ℕ, ‖p.coeff k‖ ≤ K * ∑ i ∈ range (N + 1), ‖p.eval (i : ℂ)‖ := by
  classical
  let s : Finset ℕ := range (N + 1)
  let v : ℕ → ℂ := fun i => (i : ℂ)
  have hinj : Set.InjOn v s := fun a _ b _ h => by simpa [v] using h
  let K : ℝ := ∑ i ∈ s, ∑ k ∈ range (N + 1), ‖(Lagrange.basis s v i).coeff k‖
  refine ⟨K, fun p hp k => ?_⟩
  have hdeg : p.degree < s.card := by
    rw [card_range]
    refine degree_le_natDegree.trans_lt ?_
    exact_mod_cast Nat.lt_succ_of_le hp
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  by_cases hk : k ≤ N
  · have hint := Lagrange.eq_interpolate hinj hdeg
    conv_lhs => rw [hint, Lagrange.interpolate_apply, finsetSum_coeff]
    calc ‖∑ i ∈ s, (C (p.eval (v i)) * Lagrange.basis s v i).coeff k‖
        ≤ ∑ i ∈ s, ‖p.eval (v i)‖ * ‖(Lagrange.basis s v i).coeff k‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
          rw [coeff_C_mul, norm_mul]
      _ ≤ ∑ i ∈ s, ‖p.eval (v i)‖ * K := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (single_le_sum (f := fun k => ‖(Lagrange.basis s v i).coeff k‖)
            (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hk))).trans ?_
          exact single_le_sum (f := fun i => ∑ k ∈ range (N + 1),
            ‖(Lagrange.basis s v i).coeff k‖) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hi
      _ = K * ∑ i ∈ range (N + 1), ‖p.eval (i : ℂ)‖ := by
          rw [← sum_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    exact mul_nonneg hK0 (sum_nonneg fun _ _ => norm_nonneg _)

/-- A convergent sequence of squares has bounded square roots. -/
lemma mwt_exists_norm_le_of_tendsto_sq {u : ℕ → ℂ} {l : ℂ}
    (h : Tendsto (fun n => u n ^ 2) atTop (𝓝 l)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖u n‖ ≤ B := by
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp (Metric.isBounded_range_of_tendsto _ h)
  refine ⟨max 1 C, le_max_of_le_left zero_le_one, fun n => ?_⟩
  have h2 : ‖u n‖ ^ 2 ≤ C := by rw [← norm_pow]; exact hC _ ⟨n, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : 1 < ‖u n‖ := lt_of_le_of_lt (le_max_left _ _) hlt
  have hC' : C < ‖u n‖ := lt_of_le_of_lt (le_max_right _ _) hlt
  nlinarith

/-- **Limits of polynomial square roots.** Let `P_L` be polynomials of degree `≤ N` with a fixed
nonzero value `c` at `z₀`, whose squares converge pointwise on `ℝ` to `q`. Then `P_L` converges
pointwise on `ℂ` to the unique polynomial square root `p` of `q` (degree `≤ N`, `p z₀ = c`). -/
theorem mwt_tendsto_eval_of_sq_tendsto {N : ℕ} (P : ℕ → ℂ[X]) (hdeg : ∀ L, (P L).natDegree ≤ N)
    {z₀ c : ℂ} (hc : c ≠ 0) (h₀ : ∀ L, (P L).eval z₀ = c) (q : ℝ → ℂ)
    (hq : ∀ s : ℝ, Tendsto (fun L => (P L).eval (s : ℂ) ^ 2) atTop (𝓝 (q s))) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧ p.eval z₀ = c ∧ (∀ s : ℝ, p.eval (s : ℂ) ^ 2 = q s) ∧
      ∀ z : ℂ, Tendsto (fun L => (P L).eval z) atTop (𝓝 (p.eval z)) := by
  classical
  set v : ℕ → (Fin (N + 1) → ℂ) := fun L i => (P L).coeff i with hv
  have hPv : ∀ L, mwtPolyOfCoeffs N (v L) = P L := fun L => mwt_polyOfCoeffs_coeff (hdeg L)
  -- bounded values at `0, …, N`
  choose B hB0 hB using fun i : ℕ => mwt_exists_norm_le_of_tendsto_sq (hq (i : ℝ))
  obtain ⟨K, hK⟩ := mwt_exists_coeff_bound N
  have hbd : Bornology.IsBounded (Set.range v) := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨max 0 K * ∑ i ∈ range (N + 1), B i, ?_⟩
    rintro _ ⟨L, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_left _ _)
      (sum_nonneg fun i _ => hB0 i))).mpr fun i => ?_
    refine (hK (P L) (hdeg L) i).trans ?_
    refine mul_le_mul (le_max_right _ _) (sum_le_sum fun j _ => ?_)
      (sum_nonneg fun _ _ => norm_nonneg _) (le_max_left _ _)
    simpa using hB j L
  -- every subsequential limit of the coefficients is a square root of `q`
  have hcl : ∀ (φ : ℕ → ℕ) (a : Fin (N + 1) → ℂ), Tendsto φ atTop atTop →
      Tendsto (v ∘ φ) atTop (𝓝 a) →
        (mwtPolyOfCoeffs N a).eval z₀ = c ∧
          ∀ s : ℝ, (mwtPolyOfCoeffs N a).eval (s : ℂ) ^ 2 = q s := by
    intro φ a hφ ha
    have hev : ∀ z, Tendsto (fun n => (P (φ n)).eval z) atTop
        (𝓝 ((mwtPolyOfCoeffs N a).eval z)) := by
      intro z
      have := ((mwt_continuous_eval_polyOfCoeffs N z).tendsto a).comp ha
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, hPv]
    refine ⟨?_, fun s => ?_⟩
    · have h := hev z₀
      simp only [h₀] at h
      exact (tendsto_nhds_unique tendsto_const_nhds h).symm
    · exact tendsto_nhds_unique ((hev (s : ℂ)).pow 2) ((hq s).comp hφ)
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded hbd (fun L => Set.mem_range_self L)
  obtain ⟨ha0, has⟩ := hcl φ a hφ.tendsto_atTop ha
  have hva : Tendsto v atTop (𝓝 a) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨b, -, ψ, hψ, hb⟩ := tendsto_subseq_of_bounded hbd
      (x := v ∘ ns) (fun L => Set.mem_range_self _)
    obtain ⟨hb0, hbs⟩ := hcl (ns ∘ ψ) b (hns.comp hψ.tendsto_atTop) hb
    have hpq : mwtPolyOfCoeffs N b = mwtPolyOfCoeffs N a :=
      mwt_poly_eq_of_sq_eval_eq (fun s => by rw [hbs, has]) (hb0.trans ha0.symm)
        (hb0 ▸ hc)
    have hab : b = a := funext fun i => by
      rw [← mwt_coeff_polyOfCoeffs N b i, hpq, mwt_coeff_polyOfCoeffs]
    exact ⟨ψ, hab ▸ hb⟩
  refine ⟨mwtPolyOfCoeffs N a, mwt_natDegree_polyOfCoeffs_le N a, ha0, has, fun z => ?_⟩
  refine (((mwt_continuous_eval_polyOfCoeffs N z).tendsto a).comp hva).congr fun L => ?_
  simp only [Function.comp_apply, hPv]

end PolySqrt

/-! ## B. The row path has `N` edges -/

section RowPathCard

variable (L : ℕ) [Fact (2 < L)]

lemma torusRowEdge_ne_of_lt {j k : ℕ} (hjk : j < k) (hk : k < L) :
    torusRowEdge L j ≠ torusRowEdge L k := by
  have hL : 2 < L := Fact.out
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · have h1' : ((j : ℕ) : ZMod L) = ((k : ℕ) : ZMod L) := congrArg Prod.fst h1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hjk.trans hk),
      Nat.mod_eq_of_lt hk] at h1'
    omega
  · have h1' : ((j : ℕ) : ZMod L) = ((k + 1 : ℕ) : ZMod L) := congrArg Prod.fst h1
    have h2' : ((j + 1 : ℕ) : ZMod L) = ((k : ℕ) : ZMod L) := congrArg Prod.fst h2
    push_cast at h1' h2'
    have h20 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; linear_combination h2' - h1'
    rw [ZMod.natCast_eq_zero_iff] at h20
    have := Nat.le_of_dvd two_pos h20
    omega

/-- For `N ≤ L` the row path has exactly `N` edges. -/
lemma card_torusRowPath {N : ℕ} (hN : N ≤ L) : (torusRowPath L N).card = N := by
  induction N with
  | zero => simp [torusRowPath]
  | succ N ih =>
    have hnot : torusRowEdge L N ∉ torusRowPath L N := by
      intro hmem
      obtain ⟨j, hj, hje⟩ := mem_image.mp (torusRowPath_subset_image L N hmem)
      exact torusRowEdge_ne_of_lt L (mem_range.mp hj) (by omega) hje
    have hins : torusRowPath L (N + 1) = insert (torusRowEdge L N) (torusRowPath L N) := by
      ext e
      simp only [torusRowPath, mem_symmDiff, mem_singleton, mem_insert]
      constructor
      · rintro (⟨h, -⟩ | ⟨rfl, -⟩) <;> tauto
      · rintro (rfl | h)
        · exact Or.inr ⟨rfl, hnot⟩
        · exact Or.inl ⟨h, fun he => hnot (he ▸ h)⟩
    rw [hins, card_insert_of_notMem hnot, ih (by omega)]

omit [Fact (2 < L)] in
lemma card_torusRowPath_le (N : ℕ) : (torusRowPath L N).card ≤ N :=
  (card_le_card (torusRowPath_subset_image L N)).trans (card_image_le.trans (card_range N).le)

end RowPathCard

/-! ## C. Sector polynomials -/

section SectorPoly

variable (L : ℕ) [Fact (2 < L)]

/-- The edge weight `w_s`: `s` on the row path `γ_N`, `x` on every other edge. -/
noncomputable def torusPathWeight (x s : ℝ) (N : ℕ) (e : Sym2 (ZMod L × ZMod L)) : ℝ :=
  if e ∈ torusRowPath L N then s else x

omit [Fact (2 < L)] in
lemma torusPathWeight_self (x : ℝ) (N : ℕ) : torusPathWeight L x x N = fun _ => x := by
  funext e; simp [torusPathWeight]

omit [Fact (2 < L)] in
lemma torusPathWeight_inv (x : ℝ) (N : ℕ) :
    torusPathWeight L x x⁻¹ N = torusDefectWeight L x N := rfl

/-- The sector sum `S_{ab}(w_s)` as a polynomial in the path weight `s`. -/
noncomputable def torusSectorPoly (x : ℝ) (N : ℕ) (a b : Fin 2) : ℂ[X] :=
  ∑ F ∈ evenSubgraphs (onsTorusGraph L),
    C ((ons_spinCharacter a b (ons_evenHomology L F) : ℂ) *
        (x : ℂ) ^ (F.filter (· ∉ torusRowPath L N)).card) *
      X ^ (F.filter (· ∈ torusRowPath L N)).card

lemma eval_torusSectorPoly (x s : ℝ) (N : ℕ) (a b : Fin 2) :
    (torusSectorPoly L x N a b).eval (s : ℂ) =
      ons_weightedSpinCharacterSum L (fun e => (torusPathWeight L x s N e : ℂ)) a b := by
  unfold torusSectorPoly ons_weightedSpinCharacterSum
  rw [eval_finsetSum]
  refine sum_congr rfl fun F _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, torusPathWeight, apply_ite (fun r : ℝ => (r : ℂ))]
  rw [prod_ite, prod_const, prod_const]
  ring

lemma natDegree_torusSectorPoly_le (x : ℝ) (N : ℕ) (a b : Fin 2) :
    (torusSectorPoly L x N a b).natDegree ≤ N := by
  unfold torusSectorPoly
  refine natDegree_sum_le_of_forall_le _ _ fun F _ => ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  exact (card_le_card (fun e he => (mem_filter.mp he).2)).trans (card_torusRowPath_le L N)

/-- Off `β_c` the four torus Pfaffians at the uniform weight do not vanish: `S_{ab}(x)² =
det (1 - Λ_{ab}(x)) = ∏ (Onsager dispersion) > 0`. -/
lemma torusSector_const_ne_zero {β : ℝ} (hβ : 0 ≤ β) (hc : β ≠ ons_betaC) (a b : Fin 2) :
    ons_weightedSpinCharacterSum L (fun _ => (Real.tanh β : ℂ)) a b ≠ 0 := by
  intro h
  have h2 := weightedSpinCharacterSum_sq L (fun _ => (Real.tanh β : ℂ)) a b
  have : NeZero L := ⟨by have := (Fact.out : 2 < L); omega⟩
  have : Fact (1 < L) := ⟨by have := (Fact.out : 2 < L); omega⟩
  rw [h, zero_pow two_ne_zero, torusKW, ons_KWmatWeightedPhase_const,
    ons_KWmatPhase_det_eq_spinDet] at h2
  exact (ons_spinDet_pos L β hβ hc a b).ne' (by exact_mod_cast h2.symm)

/-- `|S_{ab}(x)| ≤ X_L(x)` for `x ≥ 0`. -/
lemma norm_torusSector_const_le {x : ℝ} (hx : 0 ≤ x) (a b : Fin 2) :
    ‖ons_weightedSpinCharacterSum L (fun _ => (x : ℂ)) a b‖ ≤ torusWeightedX L (fun _ => x) := by
  unfold ons_weightedSpinCharacterSum torusWeightedX
  refine (norm_sum_le _ _).trans (sum_le_sum fun F _ => ?_)
  have hχ : ‖(ons_spinCharacter a b (ons_evenHomology L F) : ℂ)‖ = 1 := by
    rw [Complex.norm_real, ons_spinCharacter, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
      one_pow]
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  rw [norm_mul, prod_const, prod_const, norm_pow, hχ, hxn, one_mul]

lemma torusWeightedX_const_pos {x : ℝ} (hx : 0 ≤ x) : 0 < torusWeightedX L (fun _ => x) := by
  have h := ons_X_pos (onsTorusGraph L) x hx
  rw [ons_X_eq_sum_evenSubgraphs] at h
  simpa [torusWeightedX, prod_const] using h

/-- The sector polynomial `P^{ab}_L(s) = x^N S_{ab}(w_s) / S_{ab}(x)`, `x = tanh β`. -/
noncomputable def torusSectorRatioPoly (β : ℝ) (N : ℕ) (a b : Fin 2) : ℂ[X] :=
  C ((Real.tanh β : ℂ) ^ N / ons_weightedSpinCharacterSum L (fun _ => (Real.tanh β : ℂ)) a b) *
    torusSectorPoly L (Real.tanh β) N a b

lemma eval_torusSectorRatioPoly (β s : ℝ) (N : ℕ) (a b : Fin 2) :
    (torusSectorRatioPoly L β N a b).eval (s : ℂ) =
      (Real.tanh β : ℂ) ^ N *
        ons_weightedSpinCharacterSum L (fun e => (torusPathWeight L (Real.tanh β) s N e : ℂ)) a b /
          ons_weightedSpinCharacterSum L (fun _ => (Real.tanh β : ℂ)) a b := by
  rw [torusSectorRatioPoly, eval_mul, eval_C, eval_torusSectorPoly]
  ring

lemma natDegree_torusSectorRatioPoly_le (β : ℝ) (N : ℕ) (a b : Fin 2) :
    (torusSectorRatioPoly L β N a b).natDegree ≤ N :=
  (natDegree_C_mul_le _ _).trans (natDegree_torusSectorPoly_le L _ N a b)

lemma eval_torusSectorRatioPoly_tanh {β : ℝ} (hβ : 0 ≤ β) (hc : β ≠ ons_betaC) (N : ℕ)
    (a b : Fin 2) :
    (torusSectorRatioPoly L β N a b).eval (Real.tanh β : ℂ) = (Real.tanh β : ℂ) ^ N := by
  rw [eval_torusSectorRatioPoly, torusPathWeight_self, mul_div_assoc,
    div_self (torusSector_const_ne_zero L hβ hc a b), mul_one]

/-- The twisted Kac–Ward determinant ratio `x^{2N} det (1 - Λ_{ab}(w_s)) / det (1 - Λ_{ab}(x))`, as
a sequence in the side `L` (zero for `L ≤ 2`). The column-support argument of PR #68
(`det_torusKW_defect`, stated there at `s = x⁻¹`) writes it as `x^{2N} det ((1 - R Δ_s)|_{defect})`,
a determinant of fixed size `2N`. -/
noncomputable def torusSectorDetRatio (β : ℝ) (N : ℕ) (a b : Fin 2) (s : ℝ) (L : ℕ) : ℂ :=
  if h : 2 < L then
    have : Fact (2 < L) := ⟨h⟩
    (Real.tanh β : ℂ) ^ (2 * N) *
      (1 - torusKW L (fun e => (torusPathWeight L (Real.tanh β) s N e : ℂ)) a b).det /
        (1 - torusKW L (fun _ => (Real.tanh β : ℂ)) a b).det
  else 0

/-- The square of the sector polynomial is the determinant ratio: no Pfaffian sign survives. -/
lemma sq_eval_torusSectorRatioPoly (β s : ℝ) (N : ℕ) (a b : Fin 2) :
    (torusSectorRatioPoly L β N a b).eval (s : ℂ) ^ 2 = torusSectorDetRatio β N a b s L := by
  have hL : 2 < L := Fact.out
  simp only [torusSectorDetRatio, hL, dite_true]
  rw [eval_torusSectorRatioPoly, div_pow, mul_pow,
    weightedSpinCharacterSum_sq, weightedSpinCharacterSum_sq, ← pow_mul, mul_comm N 2]

end SectorPoly

/-! ## D. The sector reduction -/

section Reduction

/-- **Determinant asymptotics** (named `Prop`, not proved here): for every path weight `s`, the four
twisted determinant ratios `x^{2N} det (1 - Λ_{ab}(w_s)) / det (1 - Λ_{ab}(x))` converge, as
`L → ∞`, to one common limit `q s`. (They are `x^{2N} det ((1 - R_{ab} Δ_s)|_{defect})` of fixed
size; the resolvent entries are Riemann sums, over the four shifted frequency grids, of the inverse
Kac–Ward symbol, which is nonsingular for `β ≠ β_c`, so all four sectors share the limit.) -/
def TorusSectorSquareLimit (β : ℝ) (N : ℕ) (q : ℝ → ℂ) : Prop :=
  ∀ (a b : Fin 2) (s : ℝ), Tendsto (torusSectorDetRatio β N a b s) atTop (𝓝 (q s))

/-- **The Montroll–Potts–Ward value** (named `Prop`, not proved here): every polynomial square root
`p` of `q` of degree `≤ N`, normalised by `p(x) = x^N`, takes the value `D_N(φ_β)` at `s = x⁻¹`.
(Under `TorusSectorSquareLimit β N q` exactly one such `p` exists,
`exists_sqrt_of_torusSectorSquareLimit`.) -/
def McCoyWuSquareRootValue (β : ℝ) (N : ℕ) (q : ℝ → ℂ) : Prop :=
  ∀ p : ℂ[X], p.natDegree ≤ N → p.eval (Real.tanh β : ℂ) = (Real.tanh β : ℂ) ^ N →
    (∀ s : ℝ, p.eval (s : ℂ) ^ 2 = q s) →
      p.eval (((Real.tanh β)⁻¹ : ℝ) : ℂ) = toeplitzDet (yangSymbol β) N

/-- The sector polynomial as a sequence in `L` (the constant `x^N` for `L ≤ 2`). -/
noncomputable def torusSectorRatioPolySeq (β : ℝ) (N : ℕ) (a b : Fin 2) (L : ℕ) : ℂ[X] :=
  if h : 2 < L then
    have : Fact (2 < L) := ⟨h⟩
    torusSectorRatioPoly L β N a b
  else C ((Real.tanh β : ℂ) ^ N)

variable {β : ℝ} {N : ℕ} {q : ℝ → ℂ}

lemma tanh_pos_of_pos (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)

/-- One sector: the sector polynomials converge to a normalised square root of `q`. -/
lemma exists_sector_tendsto (hβ : 0 < β) (hc : β ≠ ons_betaC) (hq : TorusSectorSquareLimit β N q)
    (a b : Fin 2) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧ p.eval (Real.tanh β : ℂ) = (Real.tanh β : ℂ) ^ N ∧
      (∀ s : ℝ, p.eval (s : ℂ) ^ 2 = q s) ∧
        ∀ z : ℂ, Tendsto (fun L => (torusSectorRatioPolySeq β N a b L).eval z) atTop
          (𝓝 (p.eval z)) := by
  have hx : (Real.tanh β : ℂ) ^ N ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (tanh_pos_of_pos hβ).ne')
  refine mwt_tendsto_eval_of_sq_tendsto _ (fun L => ?_) hx (fun L => ?_) q (fun s => ?_)
  · unfold torusSectorRatioPolySeq
    split_ifs with h
    · have : Fact (2 < L) := ⟨h⟩
      exact natDegree_torusSectorRatioPoly_le L β N a b
    · simp
  · unfold torusSectorRatioPolySeq
    split_ifs with h
    · have : Fact (2 < L) := ⟨h⟩
      exact eval_torusSectorRatioPoly_tanh L hβ.le hc N a b
    · simp
  · refine (hq a b s).congr' ?_
    filter_upwards [eventually_gt_atTop 2] with L hL
    have : Fact (2 < L) := ⟨hL⟩
    simp only [torusSectorRatioPolySeq, hL, dite_true]
    exact (sq_eval_torusSectorRatioPoly L β s N a b).symm

/-- **Existence of the square root.** Under `TorusSectorSquareLimit β N q` there is a polynomial
square root of `q`, normalised by `p(x) = x^N`, and all four sector polynomials converge to it. -/
theorem exists_sqrt_of_torusSectorSquareLimit (hβ : 0 < β) (hc : β ≠ ons_betaC)
    (hq : TorusSectorSquareLimit β N q) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧ p.eval (Real.tanh β : ℂ) = (Real.tanh β : ℂ) ^ N ∧
      (∀ s : ℝ, p.eval (s : ℂ) ^ 2 = q s) ∧
        ∀ (a b : Fin 2) (z : ℂ), Tendsto (fun L => (torusSectorRatioPolySeq β N a b L).eval z)
          atTop (𝓝 (p.eval z)) := by
  have hx : (Real.tanh β : ℂ) ^ N ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (tanh_pos_of_pos hβ).ne')
  obtain ⟨p, hpd, hp0, hps, -⟩ := exists_sector_tendsto hβ hc hq 0 0
  refine ⟨p, hpd, hp0, hps, fun a b z => ?_⟩
  obtain ⟨p', -, hp0', hps', hlim⟩ := exists_sector_tendsto hβ hc hq a b
  have : p' = p := mwt_poly_eq_of_sq_eval_eq (fun s => by rw [hps, hps'])
    (hp0'.trans hp0.symm) (hp0' ▸ hx)
  exact this ▸ hlim z

/-- The torus Pfaffian ratio as a signed average of the sector polynomials at `s = x⁻¹`:
`x^N Σ(w_γ) = ∑_{ab} ε_{ab} S_{ab}(x) P^{ab}_L(x⁻¹)` for `N ≤ L`. -/
lemma torusPfaffianRatio_eq_sectorAverage (L : ℕ) [Fact (2 < L)] (hβ : 0 < β)
    (hc : β ≠ ons_betaC) (hNL : N ≤ L) :
    let S : Fin 2 → Fin 2 → ℂ := fun a b =>
      ons_weightedSpinCharacterSum L (fun _ => (Real.tanh β : ℂ)) a b
    let r : Fin 2 → Fin 2 → ℂ := fun a b =>
      (torusSectorRatioPoly L β N a b).eval (((Real.tanh β)⁻¹ : ℝ) : ℂ)
    torusPfaffianRatioSeq β N L =
      (S 1 1 * r 1 1 + S 1 0 * r 1 0 + S 0 1 * r 0 1 - S 0 0 * r 0 0) /
        (S 1 1 + S 1 0 + S 0 1 - S 0 0) := by
  intro S r
  have hL : 2 < L := Fact.out
  have hS : ∀ a b, S a b * r a b = (Real.tanh β : ℂ) ^ N *
      ons_weightedSpinCharacterSum L
        (fun e => (torusDefectWeight L (Real.tanh β) N e : ℂ)) a b := by
    intro a b
    have h0 := torusSector_const_ne_zero L hβ.le hc a b
    simp only [S, r, eval_torusSectorRatioPoly, torusPathWeight_inv]
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self h0, mul_one]
  simp only [torusPfaffianRatioSeq, hL, dite_true, card_torusRowPath L hNL, torusSectorCombo]
  rw [hS, hS, hS, hS]
  ring

/-- **The sector reduction.** Under `TorusSectorSquareLimit β N q`, the torus Pfaffian ratio (and so
the torus row two-point function) converges to `p(x⁻¹)`, `p` the normalised square root of `q`. -/
theorem tendsto_torusPfaffianRatioSeq_of_sectorSquare (hβ : 0 < β) (hc : β ≠ ons_betaC)
    (hq : TorusSectorSquareLimit β N q) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧ p.eval (Real.tanh β : ℂ) = (Real.tanh β : ℂ) ^ N ∧
      (∀ s : ℝ, p.eval (s : ℂ) ^ 2 = q s) ∧
        Tendsto (fun L => torusPfaffianRatioSeq β N L) atTop
          (𝓝 (p.eval (((Real.tanh β)⁻¹ : ℝ) : ℂ))) := by
  obtain ⟨p, hpd, hp0, hps, hlim⟩ := exists_sqrt_of_torusSectorSquareLimit hβ hc hq
  refine ⟨p, hpd, hp0, hps, ?_⟩
  set z : ℂ := (((Real.tanh β)⁻¹ : ℝ) : ℂ)
  set ℓ := p.eval z
  have hx0 : 0 ≤ Real.tanh β := (tanh_pos_of_pos hβ).le
  -- the error is bounded by half the sum of the sector errors
  set E : ℕ → ℝ := fun L => (‖(torusSectorRatioPolySeq β N 1 1 L).eval z - ℓ‖
    + ‖(torusSectorRatioPolySeq β N 1 0 L).eval z - ℓ‖
    + ‖(torusSectorRatioPolySeq β N 0 1 L).eval z - ℓ‖
    + ‖(torusSectorRatioPolySeq β N 0 0 L).eval z - ℓ‖) / 2 with hE
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have h : ∀ a b, Tendsto (fun L => ‖(torusSectorRatioPolySeq β N a b L).eval z - ℓ‖) atTop
        (𝓝 0) := fun a b => by
      simpa [ℓ] using ((hlim a b z).sub_const ℓ).norm
    simpa using ((((h 1 1).add (h 1 0)).add (h 0 1)).add (h 0 0)).div_const 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hE0
  filter_upwards [eventually_gt_atTop (max 2 N)] with L hL
  have hL2 : 2 < L := lt_of_le_of_lt (le_max_left _ _) hL
  have hNL : N ≤ L := (le_max_right _ _).trans hL.le
  have : Fact (2 < L) := ⟨hL2⟩
  have hrep := torusPfaffianRatio_eq_sectorAverage L hβ hc hNL (N := N)
  simp only at hrep
  rw [hrep]
  set S : Fin 2 → Fin 2 → ℂ := fun a b =>
    ons_weightedSpinCharacterSum L (fun _ => (Real.tanh β : ℂ)) a b with hSdef
  have hseq : ∀ a b, (torusSectorRatioPolySeq β N a b L).eval z =
      (torusSectorRatioPoly L β N a b).eval z := fun a b => by
    simp [torusSectorRatioPolySeq, hL2]
  simp only [hE, hseq]
  set r : Fin 2 → Fin 2 → ℂ := fun a b => (torusSectorRatioPoly L β N a b).eval z with hrdef
  -- the denominator is `2 X_L(x)`, and `|S_{ab}(x)| ≤ X_L(x)`
  set X := torusWeightedX L (fun _ => Real.tanh β)
  have hXpos : 0 < X := torusWeightedX_const_pos L hx0
  have hden : S 1 1 + S 1 0 + S 0 1 - S 0 0 = 2 * (X : ℂ) := by
    rw [two_mul_torusWeightedX]
  have hSle : ∀ a b, ‖S a b‖ ≤ X := fun a b => norm_torusSector_const_le L hx0 a b
  have hden0 : (2 * (X : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hXpos.ne')
  have hid : (S 1 1 * r 1 1 + S 1 0 * r 1 0 + S 0 1 * r 0 1 - S 0 0 * r 0 0) /
      (S 1 1 + S 1 0 + S 0 1 - S 0 0) - ℓ =
      (S 1 1 * (r 1 1 - ℓ) + S 1 0 * (r 1 0 - ℓ) + S 0 1 * (r 0 1 - ℓ)
        - S 0 0 * (r 0 0 - ℓ)) / (2 * (X : ℂ)) := by
    have hD0 : S 1 1 + S 1 0 + S 0 1 - S 0 0 ≠ 0 := hden ▸ hden0
    rw [← hden, eq_div_iff hD0, sub_mul, div_mul_cancel₀ _ hD0]
    ring
  rw [hid, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hXpos,
    Complex.norm_two, div_le_iff₀ (by positivity)]
  have hterm : ∀ a b, ‖S a b * (r a b - ℓ)‖ ≤ X * ‖r a b - ℓ‖ := fun a b => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hSle a b) (norm_nonneg _)
  calc ‖S 1 1 * (r 1 1 - ℓ) + S 1 0 * (r 1 0 - ℓ) + S 0 1 * (r 0 1 - ℓ) - S 0 0 * (r 0 0 - ℓ)‖
      ≤ ‖S 1 1 * (r 1 1 - ℓ)‖ + ‖S 1 0 * (r 1 0 - ℓ)‖ + ‖S 0 1 * (r 0 1 - ℓ)‖
          + ‖S 0 0 * (r 0 0 - ℓ)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact (norm_add₃_le).trans le_rfl
    _ ≤ X * ‖r 1 1 - ℓ‖ + X * ‖r 1 0 - ℓ‖ + X * ‖r 0 1 - ℓ‖ + X * ‖r 0 0 - ℓ‖ := by
        gcongr <;> exact hterm _ _
    _ = (‖r 1 1 - ℓ‖ + ‖r 1 0 - ℓ‖ + ‖r 0 1 - ℓ‖ + ‖r 0 0 - ℓ‖) / 2 * (2 * X) := by ring

end Reduction

/-! ## E. Back to McCoy–Wu -/

section McCoyWu

variable {β : ℝ}

/-- **`TorusPfaffianToeplitzLimit` from determinant asymptotics and the MPW value.** -/
theorem torusPfaffianToeplitzLimit_of_sectorSquare (hβ : 0 < β) (hc : β ≠ ons_betaC)
    (h : ∀ N, ∃ q, TorusSectorSquareLimit β N q ∧ McCoyWuSquareRootValue β N q) :
    TorusPfaffianToeplitzLimit β := by
  intro N
  obtain ⟨q, hq, hv⟩ := h N
  obtain ⟨p, hpd, hp0, hps, hlim⟩ := tendsto_torusPfaffianRatioSeq_of_sectorSquare hβ hc hq
  rwa [hv p hpd hp0 hps] at hlim

/-- **The torus row two-point function converges** under determinant asymptotics alone (no MPW
algebra and no plus-state input). -/
theorem tendsto_torusRowTwoPointSeq_of_sectorSquare (hβ : 0 < β) (hc : β ≠ ons_betaC) {N : ℕ}
    {q : ℝ → ℂ} (hq : TorusSectorSquareLimit β N q) :
    ∃ ℓ : ℂ, Tendsto (fun L => ((torusRowTwoPointSeq β N L : ℝ) : ℂ)) atTop (𝓝 ℓ) := by
  obtain ⟨p, -, -, -, hlim⟩ := tendsto_torusPfaffianRatioSeq_of_sectorSquare hβ hc hq
  refine ⟨_, hlim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 2] with L hL
  simp only [torusRowTwoPointSeq, torusPfaffianRatioSeq, hL, dite_true]
  have : Fact (2 < L) := ⟨hL⟩
  exact (torusRowTwoPoint_eq_pfaffian_ratio L β hβ.ne' N).symm

/-- **The McCoy–Wu identity** from the torus thermodynamic limit, determinant asymptotics and the
MPW value. -/
theorem mcCoyWuToeplitzIdentity_of_sectorSquare (hβ : 0 < β) (hc : β ≠ ons_betaC)
    (h1 : TorusRowThermodynamicLimit β)
    (h : ∀ N, ∃ q, TorusSectorSquareLimit β N q ∧ McCoyWuSquareRootValue β N q) :
    McCoyWuToeplitzIdentity β :=
  mcCoyWuToeplitzIdentity_of_torus hβ.ne' h1 (torusPfaffianToeplitzLimit_of_sectorSquare hβ hc h)

/-- **The lattice magnetization** above `β_c`, with PR #63 and PR #50. -/
theorem ising2D_magnetization_eq_yang_of_sectorSquare (hβ : ons_betaC < β)
    (h1 : TorusRowThermodynamicLimit β)
    (h : ∀ N, ∃ q, TorusSectorSquareLimit β N q ∧ McCoyWuSquareRootValue β N q) :
    Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_torus hβ h1
    (torusPfaffianToeplitzLimit_of_sectorSquare (ons_betaC_pos.trans hβ) hβ.ne' h)

/-! The two `Prop`s are not vacuous: at `N = 0` both hold, with `q ≡ 1`. -/

lemma det_one_sub_torusKW_const_ne_zero (L : ℕ) [Fact (2 < L)] (hβ : 0 ≤ β) (hc : β ≠ ons_betaC)
    (a b : Fin 2) : (1 - torusKW L (fun _ => (Real.tanh β : ℂ)) a b).det ≠ 0 := by
  rw [← weightedSpinCharacterSum_sq]
  exact pow_ne_zero _ (torusSector_const_ne_zero L hβ hc a b)

theorem torusSectorSquareLimit_zero (hβ : 0 ≤ β) (hc : β ≠ ons_betaC) :
    TorusSectorSquareLimit β 0 (fun _ => 1) := by
  intro a b s
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with L hL
  have : Fact (2 < L) := ⟨hL⟩
  have hw : (fun e => (torusPathWeight L (Real.tanh β) s 0 e : ℂ)) =
      fun _ => (Real.tanh β : ℂ) := by
    funext e; simp [torusPathWeight, torusRowPath]
  simp only [torusSectorDetRatio, hL, dite_true, hw, mul_zero, pow_zero, one_mul]
  exact (div_self (det_one_sub_torusKW_const_ne_zero L hβ hc a b)).symm

theorem mcCoyWuSquareRootValue_zero : McCoyWuSquareRootValue β 0 (fun _ => 1) := by
  intro p hp hx _
  rw [eq_C_of_natDegree_le_zero hp] at hx ⊢
  simp only [eval_C, pow_zero] at hx ⊢
  rw [hx, toeplitzDet, Matrix.det_isEmpty]

end McCoyWu

end StatMech.Onsager
