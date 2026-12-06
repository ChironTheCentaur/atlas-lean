/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The injectivity criterion for reaction networks in a stirred-tank reactor

This file proves Theorems 3.1 and 3.3 of Craciun and Feinberg (2005) for chemical reaction
networks with natural-number complexes operated in a continuous-flow stirred-tank reactor:

1. `isInjective_iff_jacobianDet_ne_zero` (Theorem 3.1): `N` is injective on the positive orthant
   for all positive rate constants if and only if `det (∂p_N / ∂c (c, k)) ≠ 0` for all positive
   concentrations `c` and rate constants `k`.
2. `isInjective_iff_coeff_jacobianDet_nonneg` (Theorem 3.3): `N` is injective if and only if
   every coefficient of `det (∂p_N / ∂c)` as an integer polynomial in `(c, k)` is nonnegative.

## Proof outline

* **Theorem 3.1.** Using the strictly positive function `φ(a) = (e^a - 1) / a` (`φ(0) = 1`),
  any difference `p_N(c', k) - p_N(c, k)` with `μ_s = log(c'_s / c_s)` equals the log-Jacobian
  action `J(c, k') · (c * μ)` for rescaled positive rate constants `k'`, and conversely any
  nonzero kernel vector `v` of `J(c₀, k₀)` produces two distinct positive states `1` and `exp(μ)`
  with identical `p_N(·, k)` for rescaled positive rates `k`.
* **Theorem 3.3.** Expanding `det J_poly` by column multilinearity over `τ : S → ρ ⊕ S` and
  factoring each column via `Matrix.mul_diagonal` shows that every non-injective `τ` gives a
  zero determinant, while every valid `τ` yields a single monomial whose `k`-part is squarefree
  of degree `|S|` and uniquely determines its `c`-part. The outflow monomial has coefficient `1`.
  If any monomial `m₀` has a negative coefficient, scaling the `|S|` rate variables in `m₀` to
  large `t` makes `det < 0`, while scaling the outflow rates makes `det > 0`; the 1D intermediate
  value theorem along the positive segment joining them produces a zero of `det`, contradicting
  Theorem 3.1.

## References

* G. Craciun and M. Feinberg, *Multiple equilibria in complex chemical reaction networks: I. The
  injectivity property*, SIAM J. Appl. Math. 65 (2005), 1526–1546, Theorems 3.1 and 3.3.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.InjectivityCriterionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced MvPolynomial
open scoped Matrix

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

/-- For finite species `S` (`[Fintype S]`) and finite reactions `ρ` (`[Fintype ρ]`), the
species-formation function of the network in a stirred-tank reactor, with rate constants
`k (Sum.inl r)` for the true reactions `r` and `k (Sum.inr s)` for the outflow reactions
`s → 0`: `p_N(c, k)_s = ∑_{r : ρ} k_r c^{src r} (src r s - prod r s) + k_{s→0} c_s`, where
`c^{src r} = ∏_{s' : S} c_{s'} ^ (src r s')`. -/
noncomputable def formationRate [Fintype S] [Fintype ρ] (k : ρ ⊕ S → ℝ) (c : S → ℝ) :
    S → ℝ :=
  fun s => (∑ r, k (.inl r) * (∏ s', c s' ^ N.src r s') * ((N.src r s : ℝ) - N.prod r s)) +
    k (.inr s) * c s

/-- The network is injective: for every choice of positive rate constants on the true and outflow
reactions, the species-formation function is injective on positive concentrations. -/
def IsInjective [Fintype S] [Fintype ρ] : Prop :=
  ∀ k : ρ ⊕ S → ℝ, (∀ i, 0 < k i) → Set.InjOn (formationRate N k) {c | ∀ s, 0 < c s}

/-- For finite species (`[Fintype S]`) and finite reactions (`[Fintype ρ]`), the
species-formation function as an integer polynomial in the concentrations `X (inl s)` and the
rate constants `X (inr i)`. -/
noncomputable def formationPoly [Fintype S] [Fintype ρ] (s : S) :
    MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ :=
  (∑ r, X (.inr (.inl r)) * (∏ s', X (.inl s') ^ N.src r s') *
      C ((N.src r s : ℤ) - N.prod r s)) +
    X (.inr (.inr s)) * X (.inl s)

/-- For finite species (`[Fintype S]`) and finite reactions (`[Fintype ρ]`), the determinant of
the Jacobian matrix `∂p_N/∂c`, as an integer polynomial in the concentrations and the rate
constants. -/
noncomputable def jacobianDetPoly [Fintype S] [DecidableEq S] [Fintype ρ] :
    MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ :=
  (Matrix.of fun s s' => pderiv (.inl s') (formationPoly N s)).det

section Proofs

/-! ### Part 1: Explicit partial derivatives and Theorem 3.1 -/

private noncomputable def expRatio (a : ℝ) : ℝ :=
  if a = 0 then 1 else (Real.exp a - 1) / a

private lemma expRatio_pos (a : ℝ) : 0 < expRatio a := by
  unfold expRatio
  split_ifs with h
  · exact one_pos
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have hexp : Real.exp a < 1 := Real.exp_lt_one_iff.mpr hlt
      exact div_pos_of_neg_of_neg (by linarith) hlt
    · have hexp : 1 < Real.exp a := Real.one_lt_exp_iff.mpr hgt
      exact div_pos (by linarith) hgt

private lemma exp_sub_one_eq (a : ℝ) : Real.exp a - 1 = expRatio a * a := by
  unfold expRatio
  split_ifs with h
  · simp [h]
  · exact (div_mul_cancel₀ _ h).symm

private lemma pderiv_prod_of_notMem {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (i : σ)
    (h0 : ∀ j ∈ s, pderiv i (f j) = 0) :
    pderiv i (∏ j ∈ s, f j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, h0 a (Finset.mem_insert_self a t),
      ih (fun j hj => h0 j (Finset.mem_insert_of_mem hj))]
    simp

private lemma pderiv_srcMonomial [Fintype S] [DecidableEq S] (e : S → ℕ) (s' : S) :
    pderiv (.inl s') (∏ t : S, (X (.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ e t) =
      C (e s' : ℤ) * (X (.inl s') ^ (e s' - 1) *
        ∏ t ∈ Finset.univ.erase s', X (.inl t) ^ e t) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun t => (X (.inl t) :
    MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ e t) (Finset.mem_univ s')]
  rw [Derivation.leibniz]
  have hrest : pderiv (.inl s')
      (∏ t ∈ Finset.univ.erase s', (X (.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ e t) = 0 := by
    refine pderiv_prod_of_notMem _ _ _ fun t ht => ?_
    have hne : t ≠ s' := (Finset.mem_erase.mp ht).1
    rw [pderiv_pow, pderiv_X_of_ne (by simp [hne]), mul_zero]
  rw [hrest, smul_zero, zero_add, pderiv_pow, pderiv_X_self, mul_one, smul_eq_mul]
  rw [C_eq_natCast]
  ring

private lemma pderiv_formationPoly [Fintype S] [DecidableEq S] [Fintype ρ] (s s' : S) :
    pderiv (.inl s') (formationPoly N s) =
      (∑ r : ρ, X (.inr (.inl r)) *
        pderiv (.inl s') (∏ t : S, (X (.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ N.src r t) *
        C ((N.src r s : ℤ) - N.prod r s)) +
      if s = s' then X (.inr (.inr s)) else 0 := by
  classical
  unfold formationPoly
  rw [map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : pderiv (.inl s') (X (.inr (.inl r)) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) = 0 :=
      pderiv_X_of_ne (by simp)
    have h2 : pderiv (.inl s') (C ((N.src r s : ℤ) - N.prod r s) :
        MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) = 0 := pderiv_C
    rw [Derivation.leibniz, h2, smul_zero, zero_add, Derivation.leibniz, h1, smul_zero, add_zero,
      smul_eq_mul, smul_eq_mul]
    ring
  · have h1 : pderiv (.inl s') (X (.inr (.inr s)) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) = 0 :=
      pderiv_X_of_ne (by simp)
    rw [Derivation.leibniz, h1, smul_zero, add_zero, smul_eq_mul, pderiv_X]
    by_cases hss : s = s'
    · subst hss; simp
    · simp [hss]

private lemma aeval_pderiv_srcMonomial_mul [Fintype S]
    (c : S → ℝ) (k : ρ ⊕ S → ℝ) (e : S → ℕ) (s' : S) :
    aeval (Sum.elim c k)
        (pderiv (.inl s') (∏ t : S, (X (.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ e t)) * c s' =
      (e s' : ℝ) * ∏ t : S, c t ^ e t := by
  classical
  rw [pderiv_srcMonomial]
  simp only [map_mul, map_pow, map_prod, map_natCast, aeval_X, Sum.elim_inl]
  rcases Nat.eq_zero_or_pos (e s') with h0 | hpos
  · simp [h0]
  · rw [← Finset.mul_prod_erase Finset.univ (fun t => c t ^ e t) (Finset.mem_univ s')]
    have hpow : c s' ^ (e s' - 1) * c s' = c s' ^ e s' := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    calc
      (e s' : ℝ) * (c s' ^ (e s' - 1) * ∏ t ∈ Finset.univ.erase s', c t ^ e t) * c s'
          = (e s' : ℝ) * ((c s' ^ (e s' - 1) * c s') *
              ∏ t ∈ Finset.univ.erase s', c t ^ e t) := by ring
      _ = (e s' : ℝ) * (c s' ^ e s' * ∏ t ∈ Finset.univ.erase s', c t ^ e t) := by rw [hpow]

private lemma aeval_jacobian_mulVec [Fintype S] [Fintype ρ]
    (c : S → ℝ) (k : ρ ⊕ S → ℝ) (μ : S → ℝ) :
    let J : Matrix S S ℝ := Matrix.of fun s s' =>
      aeval (Sum.elim c k) (pderiv (.inl s') (formationPoly N s))
    J *ᵥ (fun s' => c s' * μ s') = fun s =>
      (∑ r : ρ, k (.inl r) * (∏ t : S, c t ^ N.src r t) *
        (∑ s' : S, (N.src r s' : ℝ) * μ s') * ((N.src r s : ℝ) - N.prod r s)) +
      k (.inr s) * c s * μ s := by
  classical
  intro J
  funext s
  simp only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, pderiv_formationPoly, map_add,
    map_sum, map_mul, map_sub, map_natCast, aeval_X, Sum.elim_inr,
    add_mul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hterm : ∀ s' : S,
        k (.inl r) *
            aeval (Sum.elim c k)
              (pderiv (.inl s')
                (∏ t : S, (X (.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ N.src r t)) *
            ((N.src r s : ℝ) - N.prod r s) * (c s' * μ s') =
          k (.inl r) * (∏ t : S, c t ^ N.src r t) * ((N.src r s' : ℝ) * μ s') *
            ((N.src r s : ℝ) - N.prod r s) := by
      intro s'
      have hpd := aeval_pderiv_srcMonomial_mul c k (N.src r) s'
      calc
        k (.inl r) *
            aeval (Sum.elim c k)
              (pderiv (.inl s')
                (∏ t : S, (X (.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ N.src r t)) *
            ((N.src r s : ℝ) - N.prod r s) * (c s' * μ s')
            = k (.inl r) *
                (aeval (Sum.elim c k)
                  (pderiv (.inl s')
                    (∏ t : S, (X (.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ N.src r t)) * c s') *
                μ s' * ((N.src r s : ℝ) - N.prod r s) := by ring
        _ = k (.inl r) * ((N.src r s' : ℝ) * ∏ t : S, c t ^ N.src r t) * μ s' *
              ((N.src r s : ℝ) - N.prod r s) := by rw [hpd]
        _ = k (.inl r) * (∏ t : S, c t ^ N.src r t) * ((N.src r s' : ℝ) * μ s') *
              ((N.src r s : ℝ) - N.prod r s) := by ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  · rw [Finset.sum_eq_single s]
    · simp only [↓reduceIte, aeval_X, Sum.elim_inr]
      ring
    · intro s' _ hs'
      have hne : s ≠ s' := hs'.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ s) h

private lemma aeval_jacobianDetPoly [Fintype S] [DecidableEq S] [Fintype ρ]
    (c : S → ℝ) (k : ρ ⊕ S → ℝ) :
    aeval (Sum.elim c k) (jacobianDetPoly N) =
      (Matrix.of fun s s' => aeval (Sum.elim c k) (pderiv (.inl s') (formationPoly N s))).det := by
  unfold jacobianDetPoly
  rw [← AlgHom.coe_toRingHom, RingHom.map_det]
  rfl

/-- **Injectivity criterion for natural-number coefficients** (the case of natural-number
coefficients of Craciun–Feinberg 2005, Theorem 3.1). Let `N` be a network whose complexes have
natural-number coefficients, with finitely many species and reactions, with no reaction from a
complex to itself and at most one reaction between two complexes, operated with an outflow
reaction for every species. Then `N` is injective if and only if the Jacobian determinant
`det (∂p_N/∂c (c, k))` is nonzero for all positive concentrations `c` and all positive rate
constants `k`.

Source: G. Craciun, M. Feinberg, SIAM J. Appl. Math. 65 (2005) 1526–1546, Theorem 3.1. -/
theorem isInjective_iff_jacobianDet_ne_zero [Fintype S] [DecidableEq S] [Fintype ρ]
    (hloop : ∀ r, N.src r ≠ N.prod r)
    (hsimple : Function.Injective fun r => (N.src r, N.prod r)) :
    IsInjective N ↔ ∀ (c : S → ℝ) (k : ρ ⊕ S → ℝ), (∀ s, 0 < c s) → (∀ i, 0 < k i) →
      aeval (Sum.elim c k) (jacobianDetPoly N) ≠ 0 := by
  have _ := hloop
  have _ := hsimple
  constructor
  · intro hinj c₀ k₀ hc₀ hk₀ hdet
    rw [aeval_jacobianDetPoly] at hdet
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let μ : S → ℝ := fun s => v s / c₀ s
    have hμ_ne : μ ≠ 0 := by
      intro h0
      apply hv_ne
      funext s
      have hs := congrFun h0 s
      dsimp [μ] at hs
      exact (div_eq_zero_iff.mp hs).resolve_right (hc₀ s).ne'
    have hv_eq : v = fun s => c₀ s * μ s := by
      funext s
      dsimp [μ]
      field_simp [(hc₀ s).ne']
    rw [hv_eq, aeval_jacobian_mulVec N c₀ k₀ μ] at hv_ker
    let c : S → ℝ := fun _ => 1
    let c' : S → ℝ := fun s => Real.exp (μ s)
    let a (r : ρ) : ℝ := ∑ s' : S, (N.src r s' : ℝ) * μ s'
    let k : ρ ⊕ S → ℝ := Sum.elim
      (fun r => k₀ (.inl r) * (∏ t : S, c₀ t ^ N.src r t) / expRatio (a r))
      (fun s => k₀ (.inr s) * c₀ s / expRatio (μ s))
    have hk_pos : ∀ i : ρ ⊕ S, 0 < k i := by
      rintro (r | s)
      · exact div_pos (mul_pos (hk₀ (.inl r))
          (Finset.prod_pos fun t _ => pow_pos (hc₀ t) _)) (expRatio_pos _)
      · exact div_pos (mul_pos (hk₀ (.inr s)) (hc₀ s)) (expRatio_pos _)
    have hrate_eq : formationRate N k c' = formationRate N k c := by
      funext s
      apply sub_eq_zero.mp
      have hker_s := congrFun hv_ker s
      simp only [Pi.zero_apply] at hker_s
      rw [← hker_s]
      unfold formationRate
      have hdiff_sum :
          (∑ r : ρ, k (.inl r) * (∏ t : S, c' t ^ N.src r t) * ((N.src r s : ℝ) - N.prod r s)) -
          (∑ r : ρ, k (.inl r) * (∏ t : S, c t ^ N.src r t) * ((N.src r s : ℝ) - N.prod r s)) =
          ∑ r : ρ, k₀ (.inl r) * (∏ t : S, c₀ t ^ N.src r t) * a r *
            ((N.src r s : ℝ) - N.prod r s) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hprod_c : (∏ t : S, c t ^ N.src r t) = 1 := by simp [c]
        have hprod_c' : (∏ t : S, c' t ^ N.src r t) = Real.exp (a r) := by
          dsimp [c', a]
          simp_rw [← Real.exp_nat_mul, Real.exp_sum]
        rw [hprod_c, hprod_c']
        have hsub : Real.exp (a r) - 1 = expRatio (a r) * a r := exp_sub_one_eq (a r)
        have hne : expRatio (a r) ≠ 0 := (expRatio_pos (a r)).ne'
        dsimp [k]
        calc
          k₀ (.inl r) * (∏ t, c₀ t ^ N.src r t) / expRatio (a r) * Real.exp (a r) *
              ((N.src r s : ℝ) - N.prod r s) -
            k₀ (.inl r) * (∏ t, c₀ t ^ N.src r t) / expRatio (a r) * 1 *
              ((N.src r s : ℝ) - N.prod r s)
              = k₀ (.inl r) * (∏ t, c₀ t ^ N.src r t) / expRatio (a r) * (Real.exp (a r) - 1) *
                  ((N.src r s : ℝ) - N.prod r s) := by ring
          _ = k₀ (.inl r) * (∏ t, c₀ t ^ N.src r t) / expRatio (a r) *
                (expRatio (a r) * a r) * ((N.src r s : ℝ) - N.prod r s) := by rw [hsub]
          _ = k₀ (.inl r) * (∏ t, c₀ t ^ N.src r t) * a r * ((N.src r s : ℝ) - N.prod r s) := by
              field_simp [hne]
      have hdiff_out : k (.inr s) * c' s - k (.inr s) * c s = k₀ (.inr s) * c₀ s * μ s := by
        dsimp [k, c, c']
        have hsub : Real.exp (μ s) - 1 = expRatio (μ s) * μ s := exp_sub_one_eq (μ s)
        have hne : expRatio (μ s) ≠ 0 := (expRatio_pos (μ s)).ne'
        calc
          k₀ (.inr s) * c₀ s / expRatio (μ s) * Real.exp (μ s) -
              k₀ (.inr s) * c₀ s / expRatio (μ s) * 1
              = k₀ (.inr s) * c₀ s / expRatio (μ s) * (Real.exp (μ s) - 1) := by ring
          _ = k₀ (.inr s) * c₀ s / expRatio (μ s) * (expRatio (μ s) * μ s) := by rw [hsub]
          _ = k₀ (.inr s) * c₀ s * μ s := by field_simp [hne]
      linarith
    have hc_eq : c' = c := hinj k hk_pos (fun s => Real.exp_pos _) (fun _ => one_pos) hrate_eq
    apply hμ_ne
    funext s
    have hs := congrFun hc_eq s
    dsimp [c, c'] at hs
    exact Real.exp_injective (hs.trans Real.exp_zero.symm)
  · intro hdet k hk c hc c' hc' hrate
    by_contra hne
    let μ : S → ℝ := fun s => Real.log (c' s / c s)
    have hμ_ne : μ ≠ 0 := by
      intro h0
      apply hne
      funext s
      have hs := congrFun h0 s
      dsimp [μ] at hs
      have hdiv : c' s / c s = 1 :=
        (Real.log_eq_zero.mp hs).resolve_left (div_pos (hc' s) (hc s)).ne' |>.resolve_right
          (by linarith [div_pos (hc' s) (hc s)])
      exact ((div_eq_one_iff_eq (hc s).ne').mp hdiv).symm
    let a (r : ρ) : ℝ := ∑ s' : S, (N.src r s' : ℝ) * μ s'
    let k' : ρ ⊕ S → ℝ := Sum.elim
      (fun r => k (.inl r) * expRatio (a r))
      (fun s => k (.inr s) * expRatio (μ s))
    have hk'_pos : ∀ i : ρ ⊕ S, 0 < k' i := by
      rintro (r | s)
      · exact mul_pos (hk (.inl r)) (expRatio_pos _)
      · exact mul_pos (hk (.inr s)) (expRatio_pos _)
    have hJmul : (Matrix.of fun s s' => aeval (Sum.elim c k')
        (pderiv (.inl s') (formationPoly N s))) *ᵥ (fun s' => c s' * μ s') = 0 := by
      rw [aeval_jacobian_mulVec N c k' μ]
      funext s
      simp only [Pi.zero_apply]
      have hrate_s : formationRate N k c' s - formationRate N k c s = 0 := by
        rw [hrate, sub_self]
      rw [← hrate_s]
      unfold formationRate
      have hdiff_sum :
          (∑ r : ρ, k (.inl r) * (∏ t : S, c' t ^ N.src r t) * ((N.src r s : ℝ) - N.prod r s)) -
          (∑ r : ρ, k (.inl r) * (∏ t : S, c t ^ N.src r t) * ((N.src r s : ℝ) - N.prod r s)) =
          ∑ r : ρ, k' (.inl r) * (∏ t : S, c t ^ N.src r t) * a r *
            ((N.src r s : ℝ) - N.prod r s) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hprod_c' : (∏ t : S, c' t ^ N.src r t) =
            (∏ t : S, c t ^ N.src r t) * Real.exp (a r) := by
          have hstep : ∀ t : S, c' t = c t * Real.exp (μ t) := fun t => by
            dsimp [μ]
            rw [Real.exp_log (div_pos (hc' t) (hc t)), mul_div_cancel₀ _ (hc t).ne']
          simp_rw [hstep, mul_pow, Finset.prod_mul_distrib, ← Real.exp_nat_mul, ← Real.exp_sum]
          rfl
        rw [hprod_c']
        have hsub : Real.exp (a r) - 1 = expRatio (a r) * a r := exp_sub_one_eq (a r)
        dsimp [k']
        calc
          k (.inl r) * ((∏ t, c t ^ N.src r t) * Real.exp (a r)) * ((N.src r s : ℝ) - N.prod r s) -
            k (.inl r) * (∏ t, c t ^ N.src r t) * ((N.src r s : ℝ) - N.prod r s)
              = k (.inl r) * (∏ t, c t ^ N.src r t) * (Real.exp (a r) - 1) *
                  ((N.src r s : ℝ) - N.prod r s) := by ring
          _ = k (.inl r) * (∏ t, c t ^ N.src r t) * (expRatio (a r) * a r) *
                ((N.src r s : ℝ) - N.prod r s) := by rw [hsub]
          _ = k (.inl r) * expRatio (a r) * (∏ t, c t ^ N.src r t) * a r *
                ((N.src r s : ℝ) - N.prod r s) := by ring
      have hdiff_out : k (.inr s) * c' s - k (.inr s) * c s = k' (.inr s) * c s * μ s := by
        have hcs' : c' s = c s * Real.exp (μ s) := by
          dsimp [μ]
          rw [Real.exp_log (div_pos (hc' s) (hc s)), mul_div_cancel₀ _ (hc s).ne']
        rw [hcs']
        have hsub : Real.exp (μ s) - 1 = expRatio (μ s) * μ s := exp_sub_one_eq (μ s)
        dsimp [k']
        calc
          k (.inr s) * (c s * Real.exp (μ s)) - k (.inr s) * c s
              = k (.inr s) * c s * (Real.exp (μ s) - 1) := by ring
          _ = k (.inr s) * c s * (expRatio (μ s) * μ s) := by rw [hsub]
          _ = k (.inr s) * expRatio (μ s) * c s * μ s := by ring
      linarith
    have hv_ne : (fun s' => c s' * μ s') ≠ 0 := by
      intro h0
      apply hμ_ne
      funext s
      have hs := congrFun h0 s
      exact (mul_eq_zero.mp hs).resolve_left (hc s).ne'
    have hzero : (Matrix.of fun s s' => aeval (Sum.elim c k')
        (pderiv (.inl s') (formationPoly N s))).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv_ne, hJmul⟩
    rw [← aeval_jacobianDetPoly] at hzero
    exact hdet c k' hc hk'_pos hzero

/-! ### Part 2: Monomial structure of `jacobianDetPoly` and Theorem 3.3 -/

private lemma finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

private lemma prod_monomial_one {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → σ →₀ ℕ) :
    (∏ i ∈ s, (monomial (f i) (1 : R))) = monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]

private noncomputable def expOfImage [Fintype S] [DecidableEq S] [Fintype ρ] [DecidableEq ρ]
    (K : Finset (ρ ⊕ S)) : (S ⊕ (ρ ⊕ S)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm <| Sum.elim
    (fun t => (∑ r ∈ Finset.univ.filter (fun r : ρ => Sum.inl r ∈ K), N.src r t) -
      if Sum.inr t ∈ K then 0 else 1)
    (fun i => if i ∈ K then 1 else 0)

private lemma support_jacobianDetPoly_subset [Fintype S] [DecidableEq S] [Fintype ρ]
    [DecidableEq ρ] :
    ∀ m ∈ (jacobianDetPoly N).support,
      ∃ K : Finset (ρ ⊕ S), K.card = Fintype.card S ∧ m = expOfImage N K := by
  intro m hm
  -- Columnwise decomposition `pderiv (.inl s') (formationPoly N s) = ∑ i, entry s s' i`.
  let entry (s s' : S) : (ρ ⊕ S) → MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ
    | .inl r => X (.inr (.inl r)) *
        pderiv (.inl s') (∏ t : S, (X (.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ N.src r t) *
        C ((N.src r s : ℤ) - N.prod r s)
    | .inr t => if s = t ∧ s' = t then X (.inr (.inr t)) else 0
  have hJ_eq : (Matrix.of fun s s' => pderiv (.inl s') (formationPoly N s)) =
      Matrix.of fun s s' => ∑ i : ρ ⊕ S, entry s s' i := by
    ext s s'
    simp only [Matrix.of_apply, pderiv_formationPoly, Fintype.sum_sum_type, entry]
    congr 1
    rw [Finset.sum_eq_single s]
    · by_cases hss : s = s'
      · subst hss; simp
      · have hne : s' ≠ s := Ne.symm hss
        simp [hss, hne]
    · intro t _ hts
      have hne : s ≠ t := hts.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ s) h
  -- Expand `det` by column multilinearity over `τ : S → ρ ⊕ S`.
  have hdet_sum : jacobianDetPoly N =
      ∑ τ : S → ρ ⊕ S, (Matrix.of fun s s' => entry s s' (τ s')).det := by
    unfold jacobianDetPoly
    rw [hJ_eq]
    simp only [Matrix.det_apply, Matrix.of_apply, Fintype.prod_sum]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
  -- If `m` is in the support of the sum, some `τ` has `m` in the support of its determinant.
  rw [hdet_sum] at hm
  obtain ⟨τ, -, hmτ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  -- Factor `Matrix.of (fun s s' => entry s s' (τ s')) = colVec τ * diagonal (colScalar τ)`.
  let colVec (s s' : S) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ :=
    match τ s' with
    | .inl r => C ((N.src r s : ℤ) - N.prod r s)
    | .inr t => if s = t ∧ s' = t then 1 else 0
  let colScalar (s' : S) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ :=
    match τ s' with
    | .inl r => X (.inr (.inl r)) *
        pderiv (.inl s') (∏ t : S, (X (.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ N.src r t)
    | .inr t => X (.inr (.inr t))
  have hfac : (Matrix.of fun s s' => entry s s' (τ s')) =
      Matrix.of colVec * Matrix.diagonal colScalar := by
    refine Matrix.ext fun s s' => ?_
    simp only [Matrix.mul_diagonal, Matrix.of_apply]
    cases hτ : τ s' with
    | inl r =>
      simp only [entry, colVec, colScalar, hτ]
      exact mul_comm _ _
    | inr t =>
      simp only [entry, colVec, colScalar, hτ]
      split_ifs <;> simp
  have hdetτ : (Matrix.of fun s s' => entry s s' (τ s')).det =
      (Matrix.of colVec).det * ∏ s' : S, colScalar s' := by
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
  have hdetτ_ne : (Matrix.of fun s s' => entry s s' (τ s')).det ≠ 0 := by
    intro h0
    rw [h0, MvPolynomial.support_zero] at hmτ
    exact Finset.notMem_empty m hmτ
  -- `τ` must be injective.
  have hτ_inj : Function.Injective τ := by
    intro s₁ s₂ heq
    by_contra hne
    apply hdetτ_ne
    rw [hdetτ]
    have hzero : (Matrix.of colVec).det = 0 := by
      cases hτ₁ : τ s₁ with
      | inl r =>
        have hτ₂ : τ s₂ = .inl r := heq.symm.trans hτ₁
        exact Matrix.det_zero_of_column_eq hne fun s => by simp [colVec, hτ₁, hτ₂]
      | inr t =>
        have hτ₂ : τ s₂ = .inr t := heq.symm.trans hτ₁
        by_cases h1 : s₁ = t
        · have h2 : s₂ ≠ t := fun h => hne (h1.trans h.symm)
          exact Matrix.det_eq_zero_of_column_eq_zero s₂ fun s => by simp [colVec, hτ₂, h2]
        · exact Matrix.det_eq_zero_of_column_eq_zero s₁ fun s => by simp [colVec, hτ₁, h1]
    rw [hzero, zero_mul]
  -- Any outflow column `τ s' = .inr t` must satisfy `s' = t`.
  have hτ_out : ∀ s' t, τ s' = .inr t → s' = t := by
    intro s' t hτ
    by_contra hne
    apply hdetτ_ne
    rw [hdetτ, Matrix.det_eq_zero_of_column_eq_zero s' (fun s => by simp [colVec, hτ, hne]),
      zero_mul]
  -- Any reaction column `τ s' = .inl r` must satisfy `1 ≤ N.src r s'`.
  have hτ_src : ∀ s' r, τ s' = .inl r → 1 ≤ N.src r s' := by
    intro s' r hτ
    by_contra hlt
    have h0 : N.src r s' = 0 := by omega
    apply hdetτ_ne
    rw [hdetτ]
    have hsc : colScalar s' = 0 := by
      simp [colScalar, hτ, pderiv_srcMonomial, h0]
    rw [Finset.prod_eq_zero (Finset.mem_univ s') hsc, mul_zero]
  -- Write `(Matrix.of colVec).det` as a constant `C d₀`.
  let intMat (s s' : S) : ℤ :=
    match τ s' with
    | .inl r => (N.src r s : ℤ) - N.prod r s
    | .inr t => if s = t ∧ s' = t then 1 else 0
  have hcolVec_C : Matrix.of colVec = (Matrix.of intMat).map C := by
    ext s s'
    simp only [Matrix.of_apply, Matrix.map_apply]
    cases hτ : τ s' with
    | inl r => simp [colVec, intMat, hτ]
    | inr t =>
      simp only [colVec, intMat, hτ]
      split_ifs <;> simp
  have hdet_C : (Matrix.of colVec).det = C (Matrix.of intMat).det := by
    rw [hcolVec_C]
    exact (RingHom.map_det C (Matrix.of intMat)).symm
  -- Write each `colScalar s'` as `C (c_s') * monomial (e_s') 1`.
  let eCol (s' : S) : (S ⊕ (ρ ⊕ S)) →₀ ℕ :=
    match τ s' with
    | .inl r =>
        Finsupp.single (.inr (.inl r)) 1 +
          (Finsupp.single (.inl s') (N.src r s' - 1) +
            ∑ t ∈ Finset.univ.erase s', Finsupp.single (.inl t) (N.src r t))
    | .inr t => Finsupp.single (.inr (.inr t)) 1
  let cCol (s' : S) : ℤ :=
    match τ s' with
    | .inl r => (N.src r s' : ℤ)
    | .inr _ => 1
  have hcolScalar_eq : ∀ s' : S, colScalar s' = C (cCol s') * monomial (eCol s') 1 := by
    intro s'
    cases hτ : τ s' with
    | inl r =>
      simp only [colScalar, cCol, eCol, hτ, pderiv_srcMonomial]
      have hprod_mon : (∏ t ∈ Finset.univ.erase s',
          (X (.inl t) : MvPolynomial (S ⊕ (ρ ⊕ S)) ℤ) ^ N.src r t) =
          monomial (∑ t ∈ Finset.univ.erase s', Finsupp.single (.inl t) (N.src r t)) 1 := by
        simp only [MvPolynomial.X_pow_eq_monomial]
        rw [prod_monomial_one]
      rw [hprod_mon, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
        monomial_mul_monomial, one_mul, mul_left_comm, monomial_mul_monomial, one_mul]
    | inr t =>
      simp [colScalar, cCol, eCol, hτ, MvPolynomial.X]
  -- Combine into a single monomial.
  have hD_mon : (Matrix.of fun s s' => entry s s' (τ s')).det =
      monomial (∑ s' : S, eCol s') ((Matrix.of intMat).det * ∏ s' : S, cCol s') := by
    rw [hdetτ, hdet_C]
    simp_rw [hcolScalar_eq, Finset.prod_mul_distrib, prod_monomial_one, ← map_prod]
    rw [← mul_assoc, ← map_mul, C_mul_monomial, mul_one]
  rw [hD_mon] at hmτ
  have hm_eq : m = ∑ s' : S, eCol s' :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmτ)
  -- Identify `∑ s', eCol s'` with `expOfImage N (Finset.image τ Finset.univ)`.
  let K : Finset (ρ ⊕ S) := Finset.image τ Finset.univ
  refine ⟨K, Finset.card_image_of_injective Finset.univ hτ_inj, ?_⟩
  rw [hm_eq]
  ext x
  rw [finsupp_sum_apply]
  cases x with
  | inr i =>
    simp only [expOfImage, Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inr]
    have hterm : ∀ s' : S, eCol s' (.inr i) = if τ s' = i then 1 else 0 := by
      intro s'
      cases hτ : τ s' with
      | inl r =>
        simp only [eCol, hτ, Finsupp.add_apply, finsupp_sum_apply, Finsupp.single_apply,
          reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, add_zero]
        by_cases hri : Sum.inl r = i <;> simp [hri]
      | inr t =>
        simp only [eCol, hτ, Finsupp.single_apply]
        by_cases hti : Sum.inr t = i <;> simp [hti]
    simp_rw [hterm]
    by_cases hi : i ∈ K
    · simp only [hi, ↓reduceIte]
      obtain ⟨s₀, -, hs₀⟩ := Finset.mem_image.mp hi
      rw [Finset.sum_eq_single s₀]
      · simp [hs₀]
      · intro s' _ hne
        have hneq : τ s' ≠ i := fun h => hne (hτ_inj (h.trans hs₀.symm))
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ s₀) h
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun s' _ => ?_
      have hneq : τ s' ≠ i := fun h => hi (Finset.mem_image.mpr ⟨s', Finset.mem_univ s', h⟩)
      simp [hneq]
  | inl t =>
    simp only [expOfImage, Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl]
    have hterm : ∀ s' : S, eCol s' (.inl t) =
        match τ s' with
        | .inl r => if s' = t then N.src r t - 1 else N.src r t
        | .inr _ => 0 := by
      intro s'
      cases hτ : τ s' with
      | inl r =>
        simp only [eCol, hτ, Finsupp.add_apply, finsupp_sum_apply, Finsupp.single_apply,
          reduceCtorEq, ↓reduceIte, zero_add]
        by_cases hst : s' = t
        · subst hst
          simp
        · have hne : (Sum.inl s' : S ⊕ (ρ ⊕ S)) ≠ Sum.inl t := by
            intro h; exact hst (Sum.inl.inj h)
          simp only [hne, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single t]
          · simp [hst]
          · intro u _ hut
            have hneq : (Sum.inl u : S ⊕ (ρ ⊕ S)) ≠ Sum.inl t := by
              intro h; exact hut (Sum.inl.inj h)
            simp [hneq]
          · intro h
            exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hst, Finset.mem_univ t⟩) h
      | inr u =>
        simp [eCol, hτ]
    simp_rw [hterm]
    have hfull : (∑ s' : S, match τ s' with | .inl r => N.src r t | .inr _ => 0) =
        ∑ r ∈ Finset.univ.filter (fun r : ρ => Sum.inl r ∈ K), N.src r t := by
      let S_rxn : Finset S := Finset.univ.filter (fun s' : S => ∃ r : ρ, τ s' = .inl r)
      have h1 : (∑ s' : S, match τ s' with | .inl r => N.src r t | .inr _ => 0) =
          ∑ s' ∈ S_rxn, match τ s' with | .inl r => N.src r t | .inr _ => 0 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun s' _ hs' => ?_
        cases hτ : τ s' with
        | inl r => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s', ⟨r, hτ⟩⟩) hs'
        | inr _ => rfl
      rw [h1]
      refine Finset.sum_bij (fun s' hs' => (Finset.mem_filter.mp hs').2.choose) ?_ ?_ ?_ ?_
      · intro s' hs'
        have hτ := (Finset.mem_filter.mp hs').2.choose_spec
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨s', Finset.mem_univ _, hτ⟩⟩
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 := (Finset.mem_filter.mp hs₁).2.choose_spec
        have h2 := (Finset.mem_filter.mp hs₂).2.choose_spec
        exact hτ_inj (h1.trans (by rw [heq, ← h2]))
      · intro r hr
        obtain ⟨s', -, hs'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).2
        have hmem : s' ∈ S_rxn := Finset.mem_filter.mpr ⟨Finset.mem_univ s', ⟨r, hs'⟩⟩
        refine ⟨s', hmem, ?_⟩
        have hch := (Finset.mem_filter.mp hmem).2.choose_spec
        exact Sum.inl.inj (hch.symm.trans hs')
      · intro s' hs'
        have hch := (Finset.mem_filter.mp hs').2.choose_spec
        conv_lhs => rw [hch]
    rw [← hfull]
    cases hτt : τ t with
    | inr u =>
      have htu : t = u := hτ_out t u hτt
      have hinK : Sum.inr t ∈ K := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, htu ▸ hτt⟩
      simp only [hinK, ↓reduceIte, Nat.sub_zero]
      refine Finset.sum_congr rfl fun s' _ => ?_
      cases hτs : τ s' with
      | inl r =>
        have hne : s' ≠ t := by
          intro heq
          subst heq
          rw [hτt] at hτs
          exact Sum.inr_ne_inl hτs
        simp [hne]
      | inr _ => rfl
    | inl r₀ =>
      have hnotK : Sum.inr t ∉ K := by
        intro hin
        obtain ⟨s', -, hs'⟩ := Finset.mem_image.mp hin
        have hst : s' = t := hτ_out s' t hs'
        subst hst
        rw [hτt] at hs'
        exact Sum.inl_ne_inr hs'
      have hpos : 1 ≤ N.src r₀ t := hτ_src t r₀ hτt
      simp only [hnotK, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
      have hrest :
          (∑ s' ∈ Finset.univ.erase t,
            match τ s' with
            | .inl r => if s' = t then N.src r t - 1 else N.src r t
            | .inr _ => 0) =
          ∑ s' ∈ Finset.univ.erase t,
            match τ s' with
            | .inl r => N.src r t
            | .inr _ => 0 := by
        refine Finset.sum_congr rfl fun s' hs' => ?_
        have hne : s' ≠ t := (Finset.mem_erase.mp hs').1
        cases τ s' <;> simp [hne]
      rw [hτt, hrest]
      simp only [↓reduceIte]
      omega

private lemma eval_expOfImage_one_rate [Fintype S] [DecidableEq S] [Fintype ρ] [DecidableEq ρ]
    (K : Finset (ρ ⊕ S)) (k : ρ ⊕ S → ℝ) :
    (expOfImage N K).prod (fun x e => (Sum.elim (fun _ : S => (1 : ℝ)) k x) ^ e) =
      ∏ i ∈ K, k i := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fintype.prod_sum_type]
  have h1 : (∏ t : S, (Sum.elim (fun _ : S => (1 : ℝ)) k (.inl t)) ^
      expOfImage N K (.inl t)) = 1 := by
    simp
  rw [h1, one_mul]
  have h2 : (∏ i : ρ ⊕ S, (Sum.elim (fun _ : S => (1 : ℝ)) k (.inr i)) ^
      expOfImage N K (.inr i)) =
      ∏ i : ρ ⊕ S, if i ∈ K then k i else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [expOfImage, Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inr]
    split_ifs <;> simp
  rw [h2, Finset.prod_ite_mem, Finset.univ_inter]

private lemma aeval_jacobianDetPoly_eq_sum [Fintype S] [DecidableEq S] [Fintype ρ]
    (k : ρ ⊕ S → ℝ) :
    aeval (Sum.elim (fun _ : S => (1 : ℝ)) k) (jacobianDetPoly N) =
      ∑ m ∈ (jacobianDetPoly N).support,
        ((jacobianDetPoly N).coeff m : ℝ) *
          m.prod (fun x e => (Sum.elim (fun _ : S => (1 : ℝ)) k x) ^ e) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eq_intCast, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private lemma coeff_outflow_eq_one [Fintype S] [DecidableEq S] [Fintype ρ] [DecidableEq ρ] :
    (jacobianDetPoly N).coeff (expOfImage N (Finset.image Sum.inr Finset.univ)) = 1 := by
  let Kout : Finset (ρ ⊕ S) := Finset.image Sum.inr Finset.univ
  let mout := expOfImage N Kout
  let k0 : ρ ⊕ S → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hdet1 : aeval (Sum.elim (fun _ : S => (1 : ℝ)) k0) (jacobianDetPoly N) = 1 := by
    rw [aeval_jacobianDetPoly]
    have hmat : (Matrix.of fun s s' =>
        aeval (Sum.elim (fun _ : S => (1 : ℝ)) k0) (pderiv (.inl s') (formationPoly N s))) =
        (1 : Matrix S S ℝ) := by
      ext s s'
      simp only [Matrix.of_apply, pderiv_formationPoly, map_add, map_sum, map_mul, aeval_X,
        Sum.elim_inr, k0, Sum.elim_inl, zero_mul, Finset.sum_const_zero, zero_add,
        Matrix.one_apply]
      by_cases hss : s = s' <;> simp [hss]
    rw [hmat, Matrix.det_one]
  rw [aeval_jacobianDetPoly_eq_sum] at hdet1
  have hsum_eq :
      (∑ m ∈ (jacobianDetPoly N).support,
        ((jacobianDetPoly N).coeff m : ℝ) *
          m.prod (fun x e => (Sum.elim (fun _ : S => (1 : ℝ)) k0 x) ^ e)) =
      ((jacobianDetPoly N).coeff mout : ℝ) := by
    by_cases hmem : mout ∈ (jacobianDetPoly N).support
    · rw [Finset.sum_eq_single mout]
      · have hev := eval_expOfImage_one_rate N Kout k0
        have hprod1 : (∏ i ∈ Kout, k0 i) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hi
          rfl
        rw [show mout = expOfImage N Kout from rfl, hev, hprod1, mul_one]
      · intro m hm hne
        obtain ⟨K, hKcard, rfl⟩ := support_jacobianDetPoly_subset N m hm
        have hKne : K ≠ Kout := fun h => hne (by rw [h])
        have hKout_card : Kout.card = Fintype.card S :=
          Finset.card_image_of_injective Finset.univ Sum.inr_injective
        have hnot_sub : ¬ K ⊆ Kout := fun hsub =>
          hKne (Finset.eq_of_subset_of_card_le hsub (by omega))
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨i, hiK, hiNot⟩ := hnot_sub
        have hk0 : k0 i = 0 := by
          cases i with
          | inl r => rfl
          | inr s => exact absurd (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩) hiNot
        rw [eval_expOfImage_one_rate N K k0, Finset.prod_eq_zero hiK hk0, mul_zero]
      · intro h; exact absurd hmem h
    · have hcoeff0 : (jacobianDetPoly N).coeff mout = 0 :=
        MvPolynomial.notMem_support_iff.mp hmem
      rw [hcoeff0, Int.cast_zero]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hne : m ≠ mout := fun h => hmem (h ▸ hm)
      obtain ⟨K, hKcard, rfl⟩ := support_jacobianDetPoly_subset N m hm
      have hKne : K ≠ Kout := fun h => hne (by rw [h])
      have hKout_card : Kout.card = Fintype.card S :=
        Finset.card_image_of_injective Finset.univ Sum.inr_injective
      have hnot_sub : ¬ K ⊆ Kout := fun hsub =>
        hKne (Finset.eq_of_subset_of_card_le hsub (by omega))
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨i, hiK, hiNot⟩ := hnot_sub
      have hk0 : k0 i = 0 := by
        cases i with
        | inl r => rfl
        | inr s => exact absurd (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩) hiNot
      rw [eval_expOfImage_one_rate N K k0, Finset.prod_eq_zero hiK hk0, mul_zero]
  rw [hsum_eq] at hdet1
  exact_mod_cast hdet1

/-- **Coefficient criterion for natural-number coefficients** (the case of natural-number
coefficients of Craciun–Feinberg 2005, Theorem 3.3). Let `N` be a network whose complexes have
natural-number coefficients, with finitely many species and reactions, with no reaction from a
complex to itself and at most one reaction between two complexes, operated with an outflow
reaction for every species. Then `N` is injective if and only if every coefficient of the
Jacobian determinant `det (∂p_N/∂c)`, expanded as a polynomial in the concentrations and the rate
constants, is nonnegative.

Source: G. Craciun, M. Feinberg, SIAM J. Appl. Math. 65 (2005) 1526–1546, Theorem 3.3. -/
theorem isInjective_iff_coeff_jacobianDet_nonneg [Fintype S] [DecidableEq S]
    [Fintype ρ] (hloop : ∀ r, N.src r ≠ N.prod r)
    (hsimple : Function.Injective fun r => (N.src r, N.prod r)) :
    IsInjective N ↔ ∀ m, 0 ≤ (jacobianDetPoly N).coeff m := by
  classical
  rw [isInjective_iff_jacobianDet_ne_zero N hloop hsimple]
  let Kout : Finset (ρ ⊕ S) := Finset.image Sum.inr Finset.univ
  let mout := expOfImage N Kout
  have hmout_coeff : (jacobianDetPoly N).coeff mout = 1 := coeff_outflow_eq_one N
  have hmout_mem : mout ∈ (jacobianDetPoly N).support := by
    rw [MvPolynomial.mem_support_iff, hmout_coeff]
    exact one_ne_zero
  constructor
  · intro hne m₀
    by_contra hlt
    push Not at hlt
    have hm₀_mem : m₀ ∈ (jacobianDetPoly N).support := by
      rw [MvPolynomial.mem_support_iff]
      exact hlt.ne
    obtain ⟨K₀, hK₀_card, hm₀_eq⟩ := support_jacobianDetPoly_subset N m₀ hm₀_mem
    have hKout_card : Kout.card = Fintype.card S :=
      Finset.card_image_of_injective Finset.univ Sum.inr_injective
    have hcard_pos : 1 ≤ Fintype.card S := by
      by_contra h0
      have hS0 : Fintype.card S = 0 := by omega
      have hK₀_empty : K₀ = ∅ := Finset.card_eq_zero.mp (by omega)
      have hKout_empty : Kout = ∅ := Finset.card_eq_zero.mp (by omega)
      have hm_eq : m₀ = mout := by rw [hm₀_eq, hK₀_empty, ← hKout_empty]
      rw [hm_eq, hmout_coeff] at hlt
      omega
    -- Scaling helper: for `K*` of size `|S|` and `k_t i = if i ∈ K* then t else 1` (`t ≥ 1`),
    -- `∏ i ∈ K, k_t i = t ^ (K ∩ K*).card`.
    have hscale_eval : ∀ (Kstar : Finset (ρ ⊕ S)) (t : ℝ) (K : Finset (ρ ⊕ S)),
        (∏ i ∈ K, (if i ∈ Kstar then t else (1 : ℝ))) = t ^ (K ∩ Kstar).card := by
      intro Kstar t K
      simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        Finset.filter_mem_eq_inter]
    -- Find `kNeg > 0` with `aeval (Sum.elim 1 kNeg) (jacobianDetPoly N) < 0`.
    let B₁ : ℝ := ∑ m ∈ (jacobianDetPoly N).support.erase m₀,
      |((jacobianDetPoly N).coeff m : ℝ)|
    let t₁ : ℝ := max 1 (B₁ + 1)
    have ht₁_ge1 : 1 ≤ t₁ := le_max_left _ _
    have ht₁_gtB : B₁ < t₁ := by
      have : B₁ + 1 ≤ t₁ := le_max_right _ _
      linarith
    have ht₁_pos : 0 < t₁ := by linarith
    let kNeg : ρ ⊕ S → ℝ := fun i => if i ∈ K₀ then t₁ else 1
    have hkNeg_pos : ∀ i, 0 < kNeg i := fun i => by dsimp [kNeg]; split_ifs <;> positivity
    have hval_neg : aeval (Sum.elim (fun _ : S => (1 : ℝ)) kNeg) (jacobianDetPoly N) < 0 := by
      rw [aeval_jacobianDetPoly_eq_sum, ← Finset.add_sum_erase _ _ hm₀_mem]
      have hlead : ((jacobianDetPoly N).coeff m₀ : ℝ) *
          m₀.prod (fun x e => (Sum.elim (fun _ : S => (1 : ℝ)) kNeg x) ^ e) ≤
          -(t₁ ^ Fintype.card S) := by
        have hc_le : ((jacobianDetPoly N).coeff (expOfImage N K₀) : ℝ) ≤ -1 := by
          have : (jacobianDetPoly N).coeff m₀ ≤ -1 := by omega
          rw [hm₀_eq] at this
          exact_mod_cast this
        rw [hm₀_eq, eval_expOfImage_one_rate N K₀ kNeg]
        have h1 : (∏ i ∈ K₀, kNeg i) = t₁ ^ Fintype.card S := by
          simp [kNeg, hK₀_card]
        rw [h1]
        nlinarith [pow_pos ht₁_pos (Fintype.card S)]
      have hrest :
          (∑ m ∈ (jacobianDetPoly N).support.erase m₀,
            ((jacobianDetPoly N).coeff m : ℝ) *
              m.prod (fun x e => (Sum.elim (fun _ : S => (1 : ℝ)) kNeg x) ^ e)) ≤
          B₁ * t₁ ^ (Fintype.card S - 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_supp : m ∈ (jacobianDetPoly N).support := Finset.mem_of_mem_erase hm
        have hm_ne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
        obtain ⟨K, hKcard, rfl⟩ := support_jacobianDetPoly_subset N m hm_supp
        rw [eval_expOfImage_one_rate N K kNeg]
        have hpow_eq : (∏ i ∈ K, kNeg i) = t₁ ^ (K ∩ K₀).card := hscale_eval K₀ t₁ K
        rw [hpow_eq]
        have hKne : K ≠ K₀ := fun h => hm_ne (by rw [hm₀_eq, h])
        have hinter_lt : (K ∩ K₀).card < Fintype.card S := by
          have hle : (K ∩ K₀).card ≤ K.card := Finset.card_le_card Finset.inter_subset_left
          refine lt_of_le_of_ne (by omega) fun heq => hKne ?_
          have hsub1 : K ∩ K₀ = K :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have hsub2 : K ∩ K₀ = K₀ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hsub1.symm.trans hsub2
        have hpow_le : t₁ ^ (K ∩ K₀).card ≤ t₁ ^ (Fintype.card S - 1) :=
          pow_le_pow_right₀ ht₁_ge1 (by omega)
        calc
          ((jacobianDetPoly N).coeff (expOfImage N K) : ℝ) * t₁ ^ (K ∩ K₀).card
              ≤ |((jacobianDetPoly N).coeff (expOfImage N K) : ℝ)| * t₁ ^ (K ∩ K₀).card :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg ht₁_pos.le _)
          _ ≤ |((jacobianDetPoly N).coeff (expOfImage N K) : ℝ)| * t₁ ^ (Fintype.card S - 1) :=
                mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
      have hpow_split : t₁ ^ Fintype.card S = t₁ * t₁ ^ (Fintype.card S - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hcard_pos]
      have hpow_pos : 0 < t₁ ^ (Fintype.card S - 1) := pow_pos ht₁_pos _
      nlinarith [hlead, hrest, hpow_split, hpow_pos]
    -- Find `kPos > 0` with `0 < aeval (Sum.elim 1 kPos) (jacobianDetPoly N)`.
    let B₂ : ℝ := ∑ m ∈ (jacobianDetPoly N).support.erase mout,
      |((jacobianDetPoly N).coeff m : ℝ)|
    let t₂ : ℝ := max 1 (B₂ + 1)
    have ht₂_ge1 : 1 ≤ t₂ := le_max_left _ _
    have ht₂_gtB : B₂ < t₂ := by
      have : B₂ + 1 ≤ t₂ := le_max_right _ _
      linarith
    have ht₂_pos : 0 < t₂ := by linarith
    let kPos : ρ ⊕ S → ℝ := fun i => if i ∈ Kout then t₂ else 1
    have hkPos_pos : ∀ i, 0 < kPos i := fun i => by dsimp [kPos]; split_ifs <;> positivity
    have hval_pos : 0 < aeval (Sum.elim (fun _ : S => (1 : ℝ)) kPos) (jacobianDetPoly N) := by
      rw [aeval_jacobianDetPoly_eq_sum, ← Finset.add_sum_erase _ _ hmout_mem]
      have hlead : ((jacobianDetPoly N).coeff mout : ℝ) *
          mout.prod (fun x e => (Sum.elim (fun _ : S => (1 : ℝ)) kPos x) ^ e) =
          t₂ ^ Fintype.card S := by
        rw [hmout_coeff, Int.cast_one, one_mul, show mout = expOfImage N Kout from rfl,
          eval_expOfImage_one_rate N Kout kPos]
        simp [kPos, hKout_card]
      have hrest :
          -(B₂ * t₂ ^ (Fintype.card S - 1)) ≤
          ∑ m ∈ (jacobianDetPoly N).support.erase mout,
            ((jacobianDetPoly N).coeff m : ℝ) *
              m.prod (fun x e => (Sum.elim (fun _ : S => (1 : ℝ)) kPos x) ^ e) := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_supp : m ∈ (jacobianDetPoly N).support := Finset.mem_of_mem_erase hm
        have hm_ne : m ≠ mout := (Finset.mem_erase.mp hm).1
        obtain ⟨K, hKcard, rfl⟩ := support_jacobianDetPoly_subset N m hm_supp
        rw [eval_expOfImage_one_rate N K kPos]
        have hpow_eq : (∏ i ∈ K, kPos i) = t₂ ^ (K ∩ Kout).card := hscale_eval Kout t₂ K
        rw [hpow_eq]
        have hKne : K ≠ Kout := fun h => hm_ne (by rw [h])
        have hinter_lt : (K ∩ Kout).card < Fintype.card S := by
          have hle : (K ∩ Kout).card ≤ K.card := Finset.card_le_card Finset.inter_subset_left
          refine lt_of_le_of_ne (by omega) fun heq => hKne ?_
          have hsub1 : K ∩ Kout = K :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have hsub2 : K ∩ Kout = Kout :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact hsub1.symm.trans hsub2
        have hpow_le : t₂ ^ (K ∩ Kout).card ≤ t₂ ^ (Fintype.card S - 1) :=
          pow_le_pow_right₀ ht₂_ge1 (by omega)
        have habs_le :
            -(|((jacobianDetPoly N).coeff (expOfImage N K) : ℝ)| * t₂ ^ (Fintype.card S - 1)) ≤
            -(|((jacobianDetPoly N).coeff (expOfImage N K) : ℝ)| * t₂ ^ (K ∩ Kout).card) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))
        have hneg_abs :
            -(|((jacobianDetPoly N).coeff (expOfImage N K) : ℝ)| * t₂ ^ (K ∩ Kout).card) ≤
            ((jacobianDetPoly N).coeff (expOfImage N K) : ℝ) * t₂ ^ (K ∩ Kout).card := by
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg ht₂_pos.le _)
        exact le_trans habs_le hneg_abs
      have hpow_split : t₂ ^ Fintype.card S = t₂ * t₂ ^ (Fintype.card S - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hcard_pos]
      have hpow_pos : 0 < t₂ ^ (Fintype.card S - 1) := pow_pos ht₂_pos _
      nlinarith [hlead, hrest, hpow_split, hpow_pos]
    -- Apply IVT along the positive segment `λ ↦ (1 - λ) kNeg + λ kPos`.
    let kSeg (lam : ℝ) (i : ρ ⊕ S) : ℝ := (1 - lam) * kNeg i + lam * kPos i
    let g (lam : ℝ) : ℝ := aeval (Sum.elim (fun _ : S => (1 : ℝ)) (kSeg lam)) (jacobianDetPoly N)
    have hg_cont : Continuous g := by
      have heq : g = fun lam => ∑ m ∈ (jacobianDetPoly N).support,
          ((jacobianDetPoly N).coeff m : ℝ) *
            ∏ x : S ⊕ (ρ ⊕ S), (Sum.elim (fun _ : S => (1 : ℝ)) (kSeg lam) x) ^ m x := by
        funext lam
        dsimp [g]
        rw [aeval_jacobianDetPoly_eq_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
      rw [heq]
      have hprod_cont : ∀ (m : (S ⊕ (ρ ⊕ S)) →₀ ℕ) (U : Finset (S ⊕ (ρ ⊕ S))),
          Continuous fun lam =>
            ∏ x ∈ U, (Sum.elim (fun _ : S => (1 : ℝ)) (kSeg lam) x) ^ m x := by
        intro m U
        induction U using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          refine Continuous.mul (Continuous.pow ?_ (m a)) ih
          cases a with
          | inl _ => exact continuous_const
          | inr i => dsimp [kSeg]; fun_prop
      have hsum_cont : ∀ (V : Finset ((S ⊕ (ρ ⊕ S)) →₀ ℕ)),
          Continuous fun lam => ∑ m ∈ V, ((jacobianDetPoly N).coeff m : ℝ) *
            ∏ x : S ⊕ (ρ ⊕ S), (Sum.elim (fun _ : S => (1 : ℝ)) (kSeg lam) x) ^ m x := by
        intro V
        induction V using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_const.mul (hprod_cont a Finset.univ)).add ih
      exact hsum_cont _
    have hg0 : g 0 < 0 := by
      have : kSeg 0 = kNeg := by funext i; simp [kSeg]
      simpa [g, this] using hval_neg
    have hg1 : 0 < g 1 := by
      have : kSeg 1 = kPos := by funext i; simp [kSeg]
      simpa [g, this] using hval_pos
    obtain ⟨lam, hlam, hglam⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hg_cont.continuousOn ⟨hg0.le, hg1.le⟩
    have hk_pos : ∀ i : ρ ⊕ S, 0 < kSeg lam i := by
      intro i
      dsimp [kSeg]
      have h1 := hkNeg_pos i
      have h2 := hkPos_pos i
      rcases eq_or_lt_of_le hlam.1 with rfl | hpos
      · linarith
      · have h0 : 0 ≤ (1 - lam) * kNeg i := mul_nonneg (by linarith [hlam.2]) h1.le
        have hp : 0 < lam * kPos i := mul_pos hpos h2
        linarith
    exact hne (fun _ => 1) (kSeg lam) (fun _ => one_pos) hk_pos hglam
  · intro hnn c k hc hk
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    have hpos : 0 < ∑ d ∈ (jacobianDetPoly N).support,
        (algebraMap ℤ ℝ) ((jacobianDetPoly N).coeff d) *
          ∏ i : S ⊕ (ρ ⊕ S), (Sum.elim c k i) ^ d i := by
      refine Finset.sum_pos' (fun d _ => ?_) ⟨mout, hmout_mem, ?_⟩
      · have hcm : (0 : ℝ) ≤ (algebraMap ℤ ℝ) ((jacobianDetPoly N).coeff d) := by
          rw [eq_intCast]
          exact_mod_cast hnn d
        have hprod : 0 ≤ ∏ i : S ⊕ (ρ ⊕ S), (Sum.elim c k i) ^ d i := by
          refine Finset.prod_nonneg fun x _ => pow_nonneg ?_ _
          cases x with
          | inl s => exact (hc s).le
          | inr i => exact (hk i).le
        exact mul_nonneg hcm hprod
      · rw [hmout_coeff, map_one, one_mul]
        refine Finset.prod_pos fun x _ => pow_pos ?_ _
        cases x with
        | inl s => exact hc s
        | inr i => exact hk i
    exact hpos.ne'

end Proofs

end WantedExt.Biology.Biophysics.InjectivityCriterionWanted
