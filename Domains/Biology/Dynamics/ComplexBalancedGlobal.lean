/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalancedStability
public import Domains.Biology.Dynamics.SiphonPersistence
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Dynamics.PolynomialNetworks.MassAction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Global behaviour of complex-balanced mass-action systems

A reaction network has finite species `S` and reactions `ρ`, positive rate constants `k`, and a
positive complex-balanced point `c*`. The pseudo-Helmholtz function
`G(c) = ∑_s c_s (log c_s - log c*_s - 1)` does not increase along positive solutions
(`ComplexBalanced.antitoneOn_pseudoHelmholtz`), and `ComplexBalancedStability` gives local
stability. This file supplies the global steps of the global attractor argument.

## Main results

* `continuous_pseudoHelmholtz`, `continuousOn_pseudoHelmholtz_nonneg`: `G` is continuous on
  `S → ℝ`, in particular on the closed orthant, boundary included.
* `isCompact_pseudoHelmholtz_sublevel`: the sublevel sets `{c ≥ 0 | G(c) ≤ M}` are compact.
* `pos_of_nonneg_solution`: nonnegative mass-action solutions from positive states stay
  positive.
* `exists_global_pos_solution`: every positive initial state has a positive solution defined for
  all `t ≥ 0`.
* `tendsto_equilibrium_of_omega_pos`: if a positive solution has a positive `ω`-limit point
  `p`, then `p` is an equilibrium in the stoichiometric compatibility class of the initial
  state and the solution converges to `p`. The proof avoids invariance of `ω`-limit sets
  (and so continuous dependence on initial data): bounded speed on the compact sublevel set
  makes `G` drop by a fixed amount at each of infinitely many visits near a non-equilibrium.
* `isAdmissibleRate_rate`: mass-action rates are admissible in the sense of
  `SiphonPersistence`.
* `gac_of_conservative_siphon_psemiflow`: for conservative networks in which every siphon
  contains the support of a P-semiflow, every solution from a positive state converges to the
  positive equilibrium of its compatibility class (Angeli–De Leenheer–Sontag persistence plus
  the step above).

The general global attractor conjecture (no siphon hypothesis) is not claimed.

## References

* F. Horn and R. Jackson, "General mass action kinetics", Arch. Rational Mech. Anal. 47 (1972)
  81–116.
* E. D. Sontag, "Structure and stability of certain chemical networks and applications to the
  kinetic proofreading model of T-cell receptor signal transduction", IEEE Trans. Automat.
  Control 46 (2001) 1028–1047.
* D. Angeli, P. De Leenheer, E. D. Sontag, "A Petri net approach to the study of persistence in
  chemical reaction networks", Math. Biosci. 210 (2007) 598–618.
* D. F. Anderson, "A proof of the global attractor conjecture in the single linkage class
  case", SIAM J. Appl. Math. 71 (2011) 1487–1508.
-/

public section

open MathlibExt.Biology.Dynamics.ComplexBalanced
open ReactionNetwork
open Finset Set Filter
open scoped Topology NNReal

namespace Domains.Biology.Dynamics.ComplexBalancedGlobal

variable {S ρ : Type*}

/-! ### The pseudo-Helmholtz function on the closed orthant -/

/-- Each summand of the pseudo-Helmholtz function is at least `-a` on `[0, ∞)`. -/
private theorem term_ge_neg {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) :
    -a ≤ z * (Real.log z - Real.log a - 1) := by
  rcases hz.eq_or_lt with rfl | hz
  · simp only [zero_mul, neg_nonpos]; exact ha.le
  · have h := Real.self_sub_one_le_mul_log (x := z / a) (by positivity)
    rw [Real.log_div hz.ne' ha.ne'] at h
    have hm := mul_le_mul_of_nonneg_left h ha.le
    field_simp at hm
    nlinarith

/-- A summand of the pseudo-Helmholtz function bounded above by `M` bounds its argument. -/
private theorem le_of_term_le {a z M : ℝ} (ha : 0 < a) (hz : 0 ≤ z)
    (hM : z * (Real.log z - Real.log a - 1) ≤ M) : z ≤ max (a * Real.exp 2) M := by
  by_contra! h
  have hz' : a * Real.exp 2 < z := (le_max_left _ _).trans_lt h
  have hzpos : 0 < z := (mul_pos ha (Real.exp_pos 2)).trans hz'
  have hlog : Real.log a + 2 < Real.log z := by
    have := Real.log_lt_log (mul_pos ha (Real.exp_pos 2)) hz'
    rwa [Real.log_mul ha.ne' (Real.exp_pos 2).ne', Real.log_exp] at this
  have h1 : z ≤ z * (Real.log z - Real.log a - 1) := by
    nlinarith
  linarith [(le_max_right (a * Real.exp 2) M).trans_lt h]

/-- **The pseudo-Helmholtz function is continuous** on all of `S → ℝ` (with `Real.log 0 = 0`,
`z ↦ z log z` is continuous), in particular on the closed nonnegative orthant. -/
theorem continuous_pseudoHelmholtz [Fintype S] (cstar : S → ℝ) :
    Continuous (pseudoHelmholtz cstar) := by
  have h : pseudoHelmholtz cstar = fun c : S → ℝ =>
      ∑ s, (c s * Real.log (c s) - c s * (Real.log (cstar s) + 1)) := by
    funext c
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h]
  exact continuous_finsetSum _ fun s _ =>
    (Real.continuous_mul_log.comp (continuous_apply s)).sub
      ((continuous_apply s).mul continuous_const)

/-- **Continuity on the closed orthant** (Horn–Jackson; Anderson 2011, §2). The
pseudo-Helmholtz function relative to `c*` is continuous on `ℝ_{≥0}^S`, boundary included. -/
theorem continuousOn_pseudoHelmholtz_nonneg [Fintype S] (cstar : S → ℝ) :
    ContinuousOn (pseudoHelmholtz cstar) {c | ∀ s, 0 ≤ c s} :=
  (continuous_pseudoHelmholtz cstar).continuousOn

/-- The pseudo-Helmholtz function relative to a positive `c*` is at least `-∑ c*` on the closed
nonnegative orthant. -/
theorem neg_sum_le_pseudoHelmholtz [Fintype S] {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    {c : S → ℝ} (hc : ∀ s, 0 ≤ c s) : -∑ s, cstar s ≤ pseudoHelmholtz cstar c := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun s _ => term_ge_neg (hcstar s) (hc s)

/-- **Compact sublevel sets** (Horn–Jackson). For positive `c*`, every sublevel set
`{c ≥ 0 | G(c) ≤ M}` of the pseudo-Helmholtz function `G` on the closed nonnegative orthant is
compact. -/
theorem isCompact_pseudoHelmholtz_sublevel [Fintype S] {cstar : S → ℝ}
    (hcstar : ∀ s, 0 < cstar s) (M : ℝ) :
    IsCompact {c : S → ℝ | (∀ s, 0 ≤ c s) ∧ pseudoHelmholtz cstar c ≤ M} := by
  have hclosed : IsClosed {c : S → ℝ | (∀ s, 0 ≤ c s) ∧ pseudoHelmholtz cstar c ≤ M} := by
    have h1 : IsClosed {c : S → ℝ | ∀ s, 0 ≤ c s} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
    exact h1.inter (isClosed_le (continuous_pseudoHelmholtz cstar) continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  set M' : ℝ := M + ∑ s, cstar s
  set B : ℝ := ∑ s, max (cstar s * Real.exp 2) M'
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨B, fun c ⟨hc, hG⟩ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hmax0 : ∀ s, 0 ≤ max (cstar s * Real.exp 2) M' := fun s =>
    (mul_pos (hcstar s) (Real.exp_pos 2)).le.trans (le_max_left _ _)
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun s _ => hmax0 s)).2 fun s => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hc s)]
  have hterm : c s * (Real.log (c s) - Real.log (cstar s) - 1) ≤ M' := by
    have hnn : ∀ t ∈ (univ : Finset S),
        0 ≤ c t * (Real.log (c t) - Real.log (cstar t) - 1) + cstar t := fun t _ => by
      linarith [term_ge_neg (hcstar t) (hc t)]
    have h1 := Finset.single_le_sum hnn (Finset.mem_univ s)
    have h2 : ∑ t, (c t * (Real.log (c t) - Real.log (cstar t) - 1) + cstar t) =
        pseudoHelmholtz cstar c + ∑ t, cstar t := by
      rw [Finset.sum_add_distrib]; rfl
    rw [h2] at h1
    have := (hcstar s).le
    simp only [M']
    linarith
  exact (le_of_term_le (hcstar s) (hc s) hterm).trans
    (Finset.single_le_sum (fun t _ => hmax0 t) (Finset.mem_univ s))

/-! ### Positivity of solutions -/

/-- A scalar function on `[0, T]` that starts positive and whose derivative is at least
`-C y` wherever `y > 0` stays positive up to time `T`. -/
private theorem pos_of_deriv_ge {y d : ℝ → ℝ} {C T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (d t) (Ici 0) t) (h0 : 0 < y 0)
    (hlow : ∀ t ∈ Icc 0 T, 0 < y t → -C * y t ≤ d t) : 0 < y T := by
  by_contra hbad
  have hcont : ContinuousOn y (Icc 0 T) := fun t ht =>
    ((hd t ht).continuousWithinAt).mono Icc_subset_Ici_self
  let K := Icc 0 T ∩ y ⁻¹' Iic 0
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨τ, hτ, hmin⟩ := hK.exists_isMinOn ⟨T, ⟨⟨hT, le_rfl⟩, not_lt.1 hbad⟩⟩ continuousOn_id
  have hτ0 : 0 ≤ τ := hτ.1.1
  have hτT : τ ≤ T := hτ.1.2
  have hbefore : ∀ t ∈ Ico 0 τ, 0 < y t := by
    intro t ht
    by_contra hneg
    have := hmin ⟨⟨ht.1, ht.2.le.trans hτT⟩, not_lt.1 hneg⟩
    exact absurd ht.2 (not_lt.2 this)
  let h : ℝ → ℝ := fun t => y t * Real.exp (C * t)
  have hmono : MonotoneOn h (Icc 0 τ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
    · exact (hcont.mono (Icc_subset_Icc le_rfl hτT)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      have hyd : HasDerivAt y (d t) t :=
        (hd t ⟨ht.1.le, ht.2.le.trans hτT⟩).hasDerivAt (Ici_mem_nhds ht.1)
      exact (hyd.mul ((hasDerivAt_id t).const_mul C).exp).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hyd : HasDerivAt y (d t) t :=
        (hd t ⟨ht.1.le, ht.2.le.trans hτT⟩).hasDerivAt (Ici_mem_nhds ht.1)
      have hh : HasDerivAt (fun t => y t * Real.exp (C * t))
          (d t * Real.exp (C * t) + y t * (Real.exp (C * t) * (C * 1))) t :=
        hyd.mul ((hasDerivAt_id' t).const_mul C).exp
      change 0 ≤ deriv (fun t => y t * Real.exp (C * t)) t
      rw [hh.deriv]
      have hl := hlow t ⟨ht.1.le, ht.2.le.trans hτT⟩ (hbefore t ⟨ht.1.le, ht.2⟩)
      have he := Real.exp_pos (C * t)
      nlinarith
  have := hmono ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
  simp only [h, mul_zero, Real.exp_zero, mul_one] at this
  have hτy : y τ ≤ 0 := hτ.2
  nlinarith [Real.exp_pos (C * τ)]

/-- On a box `[0, B]^S`, the mass-action field in direction `j` is at least `-C z_j`: every
reaction consuming `j` has a factor `z_j` in its rate. -/
private theorem massActionField_ge [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 ≤ k r) {B : ℝ} (hB : 0 ≤ B) (j : S) :
    ∃ C, 0 ≤ C ∧ ∀ z : S → ℝ, (∀ s, 0 ≤ z s ∧ z s ≤ B) →
      -C * z j ≤ N.massActionField k z j := by
  classical
  let Q : ρ → ℝ := fun r => B ^ (N.src r j - 1) * ∏ s ∈ univ.erase j, B ^ N.src r s
  have hQ : ∀ r, 0 ≤ Q r := fun r =>
    mul_nonneg (pow_nonneg hB _) (Finset.prod_nonneg fun s _ => pow_nonneg hB _)
  refine ⟨∑ r, k r * N.src r j * Q r,
    Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (hk r) (Nat.cast_nonneg _)) (hQ r),
    fun z hz => ?_⟩
  simp only [massActionField]
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have hP0 : 0 ≤ ∏ s', z s' ^ N.src r s' :=
    Finset.prod_nonneg fun s _ => pow_nonneg (hz s).1 _
  have hkP : 0 ≤ k r * ∏ s', z s' ^ N.src r s' := mul_nonneg (hk r) hP0
  have hprod : (0 : ℝ) ≤ N.prod r j := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (N.src r j) with h0 | hpos
  · simp only [h0, Nat.cast_zero, mul_zero, zero_mul, neg_zero, sub_zero]
    exact mul_nonneg hkP hprod
  · have hPle : ∏ s', z s' ^ N.src r s' ≤ z j * Q r := by
      rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ j)]
      have hpow : z j ^ N.src r j = z j * z j ^ (N.src r j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [hpow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hz j).1
      exact mul_le_mul (pow_le_pow_left₀ (hz j).1 (hz j).2 _)
        (Finset.prod_le_prod₀ (fun s _ => pow_nonneg (hz s).1 _)
          fun s _ => pow_le_pow_left₀ (hz s).1 (hz s).2 _)
        (Finset.prod_nonneg fun s _ => pow_nonneg (hz s).1 _) (pow_nonneg hB _)
    have hsrc : (0 : ℝ) ≤ N.src r j := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hPle (mul_nonneg (hk r) hsrc)
    nlinarith

/-- **Positivity of mass-action solutions.** A nonnegative solution of a mass-action system
with nonnegative rate constants, starting in the open positive orthant, stays there. -/
theorem pos_of_nonneg_solution [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 ≤ k r) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (N.massActionField k (x t)) (Ici 0) t)
    (hnn : ∀ t, 0 ≤ t → ∀ s, 0 ≤ x t s) (h0 : ∀ s, 0 < x 0 s) :
    ∀ t, 0 ≤ t → ∀ s, 0 < x t s := by
  intro T hT j
  have hcont : ContinuousOn x (Icc 0 T) := fun t ht =>
    ((hx t ht.1).continuousWithinAt).mono Icc_subset_Ici_self
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
  obtain ⟨C, -, hC⟩ := massActionField_ge N hk hB0 j
  refine pos_of_deriv_ge (C := C) hT (fun t ht => hasDerivWithinAt_pi.1 (hx t ht.1) j) (h0 j)
    fun t ht _ => hC (x t) fun s => ⟨hnn t ht.1 s, ?_⟩
  exact (le_abs_self _).trans ((norm_le_pi_norm (x t) s).trans (hB t ht))

/-- A solution of the mass-action system stays in its stoichiometric compatibility class. -/
theorem sub_mem_stoichiometricSubspace [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (k : ρ → ℝ) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (N.massActionField k (x t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : x t - x 0 ∈ N.stoichiometricSubspace := by
  let W := N.stoichiometricSubspace
  let : NormedAddCommGroup ((S → ℝ) ⧸ W) :=
    Submodule.Quotient.normedAddCommGroup (S := W) (hS := W.isClosed_of_finiteDimensional)
  let q := W.mkQ.toContinuousLinearMap
  have hz (u : ℝ) : q (N.massActionField k (x u)) = 0 := by
    change W.mkQ (N.massActionField k (x u)) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact N.massActionField_mem k (x u)
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt (fun v => q (x v)) 0 (Ici u) u := by
    have h' : HasDerivWithinAt (fun v => q (x v)) (q (N.massActionField k (x u))) (Ici u) u :=
      q.hasFDerivAt.comp_hasDerivWithinAt u ((hx u hu).mono (Ici_subset_Ici.2 hu))
    exact h'.congr_deriv (hz u)
  have he : q (x t) = q (x 0) :=
    eq_of_has_deriv_right_eq (fun u hu => hd u hu.1)
      (fun u _ => (hasDerivAt_const u (q (x 0))).hasDerivWithinAt)
      (fun u hu => ((q.continuous.continuousAt).comp_continuousWithinAt
        (hx u hu.1).continuousWithinAt).mono Icc_subset_Ici_self)
      continuousOn_const rfl t ⟨ht, le_rfl⟩
  have hz' : W.mkQ (x t - x 0) = 0 := by
    change q (x t - x 0) = 0
    rw [map_sub, he, sub_self]
  rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at hz'

/-- **The pseudo-Helmholtz function decreases along positive solutions** whose derivative on
`[0, ∞)` is one-sided at `0`. -/
theorem antitoneOn_pseudoHelmholtz_within [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (N.massActionField k (x t)) (Ici 0) t)
    (hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s) :
    AntitoneOn (fun t => pseudoHelmholtz cstar (x t)) (Ici 0) := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun τ => pseudoHelmholtz cstar (x τ))
      (N.helmholtzRate k cstar (x t)) t := fun t ht =>
    N.hasDerivAt_pseudoHelmholtz cstar ((hx t ht.le).hasDerivAt (Ici_mem_nhds ht))
      (hpos t ht.le)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    ((continuous_pseudoHelmholtz cstar).comp_continuousOn fun t ht => (hx t ht).continuousWithinAt)
    (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Ici] at ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at ht
    rw [(hd t ht).deriv]
    exact N.helmholtzRate_nonpos hk hcstar hcb (hpos t ht.le)

/-! ### Convergence from a positive `ω`-limit point -/

private theorem helmholtzRate_continuousAt [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (a : S → ℝ) {z : S → ℝ}
    (hz : ∀ s, 0 < z s) : ContinuousAt (N.helmholtzRate k a) z := by
  have hc (s : S) : ContinuousAt (fun w : S → ℝ => w s) z :=
    (continuous_apply s).continuousAt
  have hf (s : S) : ContinuousAt (fun w : S → ℝ => N.massActionField k w s) z :=
    (continuous_apply s).continuousAt.comp (N.massActionField_contDiff k).continuous.continuousAt
  exact tendsto_finsetSum Finset.univ fun s _ =>
    (((hc s).log (hz s).ne').sub continuousAt_const).mul (hf s)

/-- **Convergence from a positive `ω`-limit point** (Horn–Jackson; the LaSalle step of
Anderson 2011, Theorem 3.2 and Siegel–MacLean 2000). Let a mass-action system with positive
rate constants have a positive complex-balanced point `c*`. If a positive solution on `[0, ∞)`
(one-sided derivative at `0`) has a positive `ω`-limit point `p`, then `p` is an equilibrium in
the stoichiometric compatibility class of `x 0`, hence the unique positive one there, and
`x t → p`.

The proof needs no invariance of the `ω`-limit set: the solution is bounded (it stays in a
sublevel set of the pseudo-Helmholtz function `G`), so its speed is bounded; if `p` were not an
equilibrium, `G` would drop by a fixed amount at each of infinitely many separated visits near
`p`, against `G ≥ -∑ c*`. Local stability of `p` (`stable_all_classes`) then gives convergence.
-/
theorem tendsto_equilibrium_of_omega_pos [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (N.massActionField k (x t)) (Ici 0) t)
    (hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s) {p : S → ℝ} (hp : ∀ s, 0 < p s)
    (hω : MapClusterPt p atTop x) :
    N.massActionField k p = 0 ∧ p - x 0 ∈ N.stoichiometricSubspace ∧
      Tendsto x atTop (𝓝 p) := by
  set G := pseudoHelmholtz cstar with hGdef
  have hanti := antitoneOn_pseudoHelmholtz_within N hk hcstar hcb hx hpos
  -- The trajectory stays in a compact sublevel set, so its speed is bounded.
  set K := {c : S → ℝ | (∀ s, 0 ≤ c s) ∧ G c ≤ G (x 0)}
  have hK : IsCompact K := isCompact_pseudoHelmholtz_sublevel hcstar _
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht =>
    ⟨fun s => (hpos t ht s).le, hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (N.massActionField_contDiff k).continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hxK 0 le_rfl))
  have hspeed : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ Set.Icc t (t + 1), ‖x u - x t‖ ≤ M * (u - t) := by
    intro t ht
    refine norm_image_sub_le_of_norm_deriv_le_segment'
      (f' := fun u => N.massActionField k (x u))
      (fun u hu => (hx u (ht.trans hu.1)).mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.2 ht))) fun u hu => hM _ (hxK u (ht.trans hu.1))
  -- the trajectory frequently comes close to `p`
  have hfreq : ∀ ε > 0, ∀ T : ℝ, ∃ t, T ≤ t ∧ dist (x t) p < ε := by
    intro ε hε T
    have := (mapClusterPt_iff_frequently.1 hω) _ (Metric.ball_mem_nhds p hε)
    obtain ⟨t, ht, htT⟩ := (this.and_eventually (eventually_ge_atTop T)).exists
    exact ⟨t, htT, ht⟩
  -- Step 1: `p` is an equilibrium.
  have heq : N.massActionField k p = 0 := by
    by_contra hne
    have hrate : N.helmholtzRate k cstar p < 0 := lt_of_le_of_ne
      (N.helmholtzRate_nonpos hk hcstar hcb hp)
      fun h => hne ((N.helmholtzRate_eq_zero_iff hk hcstar hcb hp).1 h)
    set d := -N.helmholtzRate k cstar p / 2 with hd
    have hd0 : 0 < d := by rw [hd]; linarith
    have hev : ∀ᶠ z in 𝓝 p, (∀ s, 0 < z s) ∧ N.helmholtzRate k cstar z < -d := by
      refine Filter.Eventually.and ?_ ?_
      · exact Filter.eventually_all.2 fun s =>
          continuousAt_const.eventually_lt (continuous_apply s).continuousAt (hp s)
      · exact (helmholtzRate_continuousAt N k cstar hp).eventually_lt continuousAt_const
          (by rw [hd]; linarith)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set δ := min 1 (r / (2 * (M + 1))) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hMδ : M * δ < r / 2 := by
      have h1 : δ ≤ r / (2 * (M + 1)) := min_le_right _ _
      have h2 : M * δ ≤ M * (r / (2 * (M + 1))) := mul_le_mul_of_nonneg_left h1 hM0
      have h3 : M * (r / (2 * (M + 1))) < r / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    -- a visit within `r / 2` of `p` lowers `G` by `d δ`
    have hdrop : ∀ t, 0 ≤ t → dist (x t) p < r / 2 →
        G (x (t + δ)) ≤ G (x t) - d * δ := by
      intro t ht hnear
      have hin : ∀ u ∈ Icc t (t + δ), (∀ s, 0 < x u s) ∧
          N.helmholtzRate k cstar (x u) < -d := by
        intro u hu
        apply hball
        have h1 := hspeed t ht u ⟨hu.1, hu.2.trans (by linarith)⟩
        have h2 : M * (u - t) ≤ M * δ :=
          mul_le_mul_of_nonneg_left (by linarith [hu.2]) hM0
        rw [dist_eq_norm] at hnear ⊢
        calc ‖x u - p‖ = ‖(x u - x t) + (x t - p)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖x u - x t‖ + ‖x t - p‖ := norm_add_le _ _
          _ < r := by linarith
      have hder : ∀ u ∈ Ioo t (t + δ), HasDerivAt (fun v => G (x v) + d * v)
          (N.helmholtzRate k cstar (x u) + d) u := fun u hu =>
        (N.hasDerivAt_pseudoHelmholtz cstar
          ((hx u (ht.trans hu.1.le)).hasDerivAt (Ici_mem_nhds (ht.trans_lt hu.1)))
          (hin u ⟨hu.1.le, hu.2.le⟩).1).add (hasDerivAt_const_mul d)
      have hmono : AntitoneOn (fun v => G (x v) + d * v) (Icc t (t + δ)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t (t + δ))
        · exact (((continuous_pseudoHelmholtz cstar).comp_continuousOn fun u hu =>
            (hx u hu).continuousWithinAt).mono (Icc_subset_Ici_self.trans
              (Ici_subset_Ici.2 ht))).add (continuous_const.mul continuous_id).continuousOn
        · intro u hu
          rw [interior_Icc] at hu
          exact (hder u hu).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hder u hu).deriv]
          linarith [(hin u ⟨hu.1.le, hu.2.le⟩).2]
      have := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      simp only at this
      linarith
    -- iterating, `G` along the solution is unbounded below
    have hiter : ∀ n : ℕ, ∃ t, 0 ≤ t ∧ G (x t) ≤ G (x 0) - n * (d * δ) := by
      intro n
      induction n with
      | zero => exact ⟨0, le_rfl, by simp⟩
      | succ n ih =>
        obtain ⟨t, ht, hGt⟩ := ih
        obtain ⟨t', htt', hnear⟩ := hfreq (r / 2) (by positivity) t
        refine ⟨t' + δ, by linarith, ?_⟩
        have h1 := hdrop t' (ht.trans htt') hnear
        have h2 := hanti (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (ht.trans htt')) htt'
        push_cast
        simp only at h2
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((G (x 0) + ∑ s, cstar s) / (d * δ))
    obtain ⟨t, ht, hGt⟩ := hiter n
    have hlow := neg_sum_le_pseudoHelmholtz hcstar fun s => (hpos t ht s).le
    rw [div_lt_iff₀ (by positivity)] at hn
    rw [← hGdef] at hlow
    linarith
  -- Step 2: `p` lies in the compatibility class of `x 0`.
  have hclass : p - x 0 ∈ N.stoichiometricSubspace := by
    have hclosed : IsClosed {c : S → ℝ | c - x 0 ∈ N.stoichiometricSubspace} :=
      N.stoichiometricSubspace.isClosed_of_finiteDimensional.preimage
        (continuous_id.sub continuous_const)
    exact hclosed.mem_of_mapClusterPt hω ((eventually_ge_atTop 0).mono fun t ht =>
      sub_mem_stoichiometricSubspace N k hx ht)
  -- Step 3: local stability of `p` gives convergence.
  refine ⟨heq, hclass, ?_⟩
  have hcbp := N.isComplexBalanced_of_massActionField_eq_zero hk hcstar hcb hp heq
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨η, hη, hstable⟩ :=
    ComplexBalancedStability.stable_all_classes N hk hp hcbp hε
  obtain ⟨u, hu1, hnear⟩ := hfreq η hη 1
  let y : ℝ → S → ℝ := fun t => x (t + u)
  have hy : ∀ t, 0 ≤ t → HasDerivAt y (N.massActionField k (y t)) t := by
    intro t ht
    have h := ((hx (t + u) (by linarith)).hasDerivAt (Ici_mem_nhds (by linarith))).scomp t
      ((hasDerivAt_id t).add_const u)
    simpa [y, Function.comp_def] using h
  refine ⟨u, fun t ht => ?_⟩
  have h := hstable y hy (by simpa [y, dist_eq_norm] using hnear) (t - u) (by linarith)
  simpa [y, sub_add_cancel, dist_eq_norm] using h

/-! ### Global existence of positive solutions -/

/-- The clamp of `z` to the box `[0, B]^S`. -/
private noncomputable def boxClip (B : ℝ) (z : S → ℝ) : S → ℝ :=
  fun s => max 0 (min B (z s))

private theorem boxClip_mem {B : ℝ} (hB : 0 ≤ B) (z : S → ℝ) :
    boxClip B z ∈ Set.Icc (0 : S → ℝ) (fun _ => B) :=
  ⟨fun _ => le_max_left _ _, fun _ => max_le hB (min_le_left _ _)⟩

private theorem boxClip_lipschitz [Fintype S] (B : ℝ) : LipschitzWith 1 (boxClip (S := S) B) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (z - w))).mpr
  intro s
  have heval : LipschitzWith 1 (fun z : S → ℝ => z s) := LipschitzWith.eval s
  have h := (heval.const_min B).const_max 0
  simpa [boxClip] using h.norm_sub_le z w

private theorem boxClip_eq {B : ℝ} {z : S → ℝ} (hz : ∀ s, 0 ≤ z s ∧ z s ≤ B) :
    boxClip B z = z := by
  funext s
  simp only [boxClip, min_eq_right (hz s).2, max_eq_right (hz s).1]

/-- **Global existence of positive solutions** (Horn–Jackson; Sontag 2001, Lemma 3.2). For a
mass-action system with positive rate constants and a positive complex-balanced point `c*`,
every positive initial state is the initial value of a solution defined for all `t ≥ 0`,
positive for all `t ≥ 0`, with two-sided derivatives at every `t ≥ 0`, including `0`.

The field is clamped to a box `[0, B]^S` containing the sublevel set
`{c ≥ 0 | G(c) ≤ G(x₀)}`, which makes it globally Lipschitz; the clamped solution stays
positive (each consuming reaction has a factor of the consumed species) and, since `G` does
not increase while the clamp is inactive, never reaches the top of the box. -/
theorem exists_global_pos_solution [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s)
    (hcb : N.IsComplexBalanced k cstar) {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃ x : ℝ → S → ℝ, x 0 = x₀ ∧
      (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t) ∧
      ∀ t, 0 ≤ t → ∀ s, 0 < x t s := by
  set G := pseudoHelmholtz cstar
  set K := {c : S → ℝ | (∀ s, 0 ≤ c s) ∧ G c ≤ G x₀}
  have hK : IsCompact K := isCompact_pseudoHelmholtz_sublevel hcstar _
  obtain ⟨B₀, hB₀⟩ := hK.isBounded.exists_norm_le
  have hx₀K : x₀ ∈ K := ⟨fun s => (hx₀ s).le, le_rfl⟩
  have hB₀0 : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ _ hx₀K)
  set B := B₀ + 1
  have hB : 0 ≤ B := by positivity
  have hKB : ∀ c ∈ K, ∀ s, c s < B := fun c hc s =>
    ((le_abs_self _).trans ((norm_le_pi_norm c s).trans (hB₀ c hc))).trans_lt (by linarith)
  -- the clamped field and its global solution
  set f := N.massActionField k
  obtain ⟨L, hL⟩ := (N.massActionField_contDiff k).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_Icc (0 : S → ℝ) fun _ => B) isCompact_Icc
  set g : (S → ℝ) → S → ℝ := f ∘ boxClip B
  have hg : LipschitzWith L g := by
    have h := hL.comp (boxClip_lipschitz B).lipschitzOnWith (s := Set.univ)
      (fun z _ => boxClip_mem hB z)
    simpa only [mul_one, lipschitzOnWith_univ] using h
  obtain ⟨y, ⟨hy0, hy⟩, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => g) 0 x₀ L (hg.continuous.comp continuous_snd) fun _ => hg
  -- positivity of the clamped solution
  have hypos : ∀ t, 0 ≤ t → ∀ s, 0 < y t s := by
    intro T hT j
    obtain ⟨C, hC0, hC⟩ := massActionField_ge N (fun r => (hk r).le) hB j
    refine pos_of_deriv_ge (C := C) hT
      (fun t _ => (hasDerivAt_pi.1 (hy t) j).hasDerivWithinAt) (by rw [hy0]; exact hx₀ j)
      fun t _ hyt => ?_
    have h1 := hC (boxClip B (y t)) fun s => ⟨(boxClip_mem hB _).1 s, (boxClip_mem hB _).2 s⟩
    have h2 : boxClip B (y t) j ≤ y t j := max_le hyt.le (min_le_right _ _)
    have h3 : -C * y t j ≤ -C * boxClip B (y t) j := by nlinarith
    exact h3.trans h1
  -- the clamp is never active
  have hybox : ∀ t, 0 ≤ t → ∀ s, y t s < B := by
    intro T hT
    by_contra hbad
    simp only [not_forall, not_lt] at hbad
    have hcont : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
    let Kt := Set.Icc 0 T ∩ {t | ∃ s, B ≤ y t s}
    have hKt : IsCompact Kt := by
      refine isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter ?_) inter_subset_left
      simp only [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun s =>
        isClosed_le continuous_const ((continuous_apply s).comp hcont)
    obtain ⟨τ, hτ, hmin⟩ := hKt.exists_isMinOn ⟨T, ⟨hT, le_rfl⟩, hbad⟩ continuousOn_id
    have hτ0 : 0 ≤ τ := hτ.1.1
    have hbefore : ∀ t ∈ Set.Ico 0 τ, ∀ s, y t s < B := by
      intro t ht s
      by_contra hs
      have := hmin ⟨⟨ht.1, ht.2.le.trans hτ.1.2⟩, s, not_lt.1 hs⟩
      exact absurd ht.2 (not_lt.2 this)
    have hderiv : ∀ t ∈ Set.Ioo 0 τ, HasDerivAt y (f (y t)) t := by
      intro t ht
      have := hy t
      simp only [g, Function.comp_apply] at this
      rwa [boxClip_eq fun s => ⟨(hypos t ht.1.le s).le, (hbefore t ⟨ht.1.le, ht.2⟩ s).le⟩]
        at this
    have hanti : AntitoneOn (fun t => G (y t)) (Set.Icc 0 τ) := by
      have hd : ∀ t ∈ Set.Ioo 0 τ, HasDerivAt (fun u => G (y u))
          (N.helmholtzRate k cstar (y t)) t := fun t ht =>
        N.hasDerivAt_pseudoHelmholtz cstar (hderiv t ht) (hypos t ht.1.le)
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
        ((continuous_pseudoHelmholtz cstar).comp hcont).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (hd t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact ((hd t ht).deriv).trans_le (N.helmholtzRate_nonpos hk hcstar hcb (hypos t ht.1.le))
    have hGτ : G (y τ) ≤ G x₀ := by
      have := hanti ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
      simpa [hy0] using this
    obtain ⟨s, hs⟩ := hτ.2
    exact absurd hs (not_le.2 (hKB _ ⟨fun s => (hypos τ hτ0 s).le, hGτ⟩ s))
  refine ⟨y, hy0, fun t ht => ?_, hypos⟩
  have := hy t
  simp only [g, Function.comp_apply] at this
  rwa [boxClip_eq fun s => ⟨(hypos t ht s).le, (hybox t ht s).le⟩] at this

/-! ### Global asymptotic stability under the siphon condition -/

open WantedExt.Biology.Biophysics.SiphonPersistenceWanted
open WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted

/-- The reaction field of `SiphonPersistence` with mass-action rates is the mass-action
field. -/
theorem field_rate_eq [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) (k : ρ → ℝ) :
    field N (fun c r => N.rate k c r) = N.massActionField k := by
  funext c j
  simp only [field, stoich, rate, massActionField]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- **Mass-action rates are admissible** in the sense of Angeli–De Leenheer–Sontag (2007):
for positive rate constants, `c ↦ k_r c^{src r}` is analytic, depends only on the reactants of
`r`, is nondecreasing in each reactant on the closed orthant, and vanishes there exactly when a
reactant is absent. -/
theorem isAdmissibleRate_rate [Fintype S] [DecidableEq S]
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) :
    IsAdmissibleRate N (fun c r => N.rate k c r) where
  analytic := ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun r => by
    simp only [rate]
    exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod univ fun s _ =>
      ((ContinuousLinearMap.proj s : (S → ℝ) →L[ℝ] ℝ).analyticOnNhd _).pow _)⟩
  reactants := fun r x y hxy => by
    simp only [rate]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    rcases Nat.eq_zero_or_pos (N.src r s) with h0 | hpos
    · simp [h0]
    · rw [hxy s hpos]
  monotone := fun r x hx j hj => by
    have hx' : ∀ s, 0 ≤ x s := fun s => hx s
    set A : ℝ := k r * ∏ s ∈ univ.erase j, x s ^ N.src r s
    have hA : 0 ≤ A := mul_nonneg (hk r).le (Finset.prod_nonneg fun s _ => pow_nonneg (hx' s) _)
    have hline : (fun t : ℝ => N.rate k (x + t • Pi.single j 1) r) =
        fun t => A * (x j + t) ^ N.src r j := by
      funext t
      simp only [rate, A]
      rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ j)]
      have hrest : ∏ s ∈ univ.erase j, (x + t • (Pi.single j (1 : ℝ) : S → ℝ)) s ^ N.src r s =
          ∏ s ∈ univ.erase j, x s ^ N.src r s :=
        Finset.prod_congr rfl fun s hs => by
          simp [Finset.ne_of_mem_erase hs]
      rw [hrest]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    have hdiff : DifferentiableAt ℝ (fun z : S → ℝ => N.rate k z r) x := by
      simp only [rate]
      fun_prop
    have hcomp : HasDerivAt (fun t : ℝ => N.rate k (x + t • Pi.single j 1) r)
        (fderiv ℝ (fun z => N.rate k z r) x (Pi.single j 1)) 0 := by
      have hl : HasDerivAt (fun t : ℝ => x + t • (Pi.single j 1 : S → ℝ))
          (Pi.single j 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
      have hF : HasFDerivAt (fun z => N.rate k z r) (fderiv ℝ (fun z => N.rate k z r) x)
          (x + (0 : ℝ) • (Pi.single j 1 : S → ℝ)) := by
        rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
      exact hF.comp_hasDerivAt (0 : ℝ) hl
    have hexp : HasDerivAt (fun t : ℝ => A * (x j + t) ^ N.src r j)
        (A * (N.src r j * (x j + 0) ^ (N.src r j - 1) * 1)) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_add (x j)).pow (N.src r j)).const_mul A
    rw [hline] at hcomp
    rw [hcomp.unique hexp]
    have := hx' j
    positivity
  zero_of_reactant_zero := fun r x _ ⟨j, hj, hxj⟩ => by
    simp only [rate]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hxj]; exact zero_pow hj.ne'), mul_zero]
  pos_of_reactants_pos := fun r x hx hpos => by
    simp only [rate]
    refine mul_pos (hk r) (Finset.prod_pos fun s _ => ?_)
    rcases Nat.eq_zero_or_pos (N.src r s) with h0 | h
    · simp [h0]
    · exact pow_pos (hpos s h) _

/-- **Global asymptotic stability under the siphon condition** (Anderson 2008/2011; Angeli,
De Leenheer, Sontag 2007, with Horn–Jackson). Let a mass-action system with positive rate
constants have a positive complex-balanced point `c*`. If the network is conservative and every
siphon contains the support of a P-semiflow, then every global nonnegative solution from a
positive initial state `x₀` (in the sense of `SiphonPersistence.IsSolution`) converges to a
positive equilibrium `x*` in the stoichiometric compatibility class of `x₀`; by Horn–Jackson
(`existsUnique_equilibrium_of_isComplexBalanced`) it is the only positive equilibrium there. -/
theorem gac_of_conservative_siphon_psemiflow [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {cstar : S → ℝ}
    (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    (hcons : IsConservative N)
    (hsiph : ∀ Z : Finset S, IsSiphon N Z → ∃ c : S → ℝ, IsPSemiflow N c ∧ ∀ j, 0 < c j → j ∈ Z)
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) {φ : ℝ → S → ℝ}
    (hφ : IsSolution N (fun c r => N.rate k c r) x₀ φ) :
    ∃ xstar : S → ℝ, (∀ s, 0 < xstar s) ∧ N.massActionField k xstar = 0 ∧
      xstar - x₀ ∈ N.stoichiometricSubspace ∧ Tendsto φ atTop (𝓝 xstar) := by
  classical
  have hx : ∀ t, 0 ≤ t → HasDerivWithinAt φ (N.massActionField k (φ t)) (Ici 0) t :=
    fun t ht => by simpa only [field_rate_eq] using (hφ.2 t ht).2
  have hnn : ∀ t, 0 ≤ t → ∀ s, 0 ≤ φ t s := fun t ht s => (hφ.2 t ht).1 s
  have h0 : ∀ s, 0 < φ 0 s := by rw [hφ.1]; exact hx₀
  have hpos := pos_of_nonneg_solution N (fun r => (hk r).le) hx hnn h0
  have hanti := antitoneOn_pseudoHelmholtz_within N hk hcstar hcb hx hpos
  have hK := isCompact_pseudoHelmholtz_sublevel hcstar (pseudoHelmholtz cstar (φ 0))
  obtain ⟨p, -, hp⟩ := hK.exists_mapClusterPt (f := atTop) (u := φ) <|
    tendsto_principal.2 <| (eventually_ge_atTop 0).mono fun t ht =>
      ⟨hnn t ht, hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht⟩
  have hppos : ∀ s, 0 < p s :=
    isPersistent_of_siphon N (isAdmissibleRate_rate N hk) hcons hsiph x₀ hx₀ φ hφ p hp
  obtain ⟨heq, hclass, htend⟩ :=
    tendsto_equilibrium_of_omega_pos N hk hcstar hcb hx hpos hppos hp
  exact ⟨p, hppos, heq, by simpa [hφ.1] using hclass, htend⟩

end Domains.Biology.Dynamics.ComplexBalancedGlobal
