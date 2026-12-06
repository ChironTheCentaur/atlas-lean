/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.EReal.Operations
public import MathlibExt.Probability.LegendreTransform
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius

/-!
# The fluctuation theorem for currents along Schnakenberg cycles

This file proves equation (39) of Andrieux and Gaspard (2007) for a finite irreducible Markov
jump process decomposed via a Schnakenberg spanning tree `T` and oriented chords `l ∈ ι`:

* `Q_symm`: the scaled cumulant generating function
  `Q(λ) = lim_{t → ∞} -(1/t) ln ∑_{ω'} (exp(t L_λ))(ω', ω₀)` exists for every `λ : ι → ℝ`, is
  independent of the initial state `ω₀`, and satisfies the Gallavotti–Cohen symmetry
  `Q(λ) = Q(𝒜 - λ)`, where `𝒜_l` is the affinity of the fundamental cycle of chord `l`.

## Proof outline

1. **Shifted irreducibility and Perron–Frobenius.** Adding `c • 1` (with `c > ∑ W`) makes
   `A = L_λ + c • 1` entrywise nonnegative with strictly positive diagonal and positive entries
   along every edge of the spanning tree `T`, hence irreducible (`Matrix.IsIrreducible`).
   Applying `Matrix.IsIrreducible.perron_frobenius` to `A` and `Aᵀ` yields strictly positive right
   and left eigenvectors `v, u` with the same real eigenvalue `μ = r - c` (by `⟨u, L_λ v⟩ =
   ⟨L_λᵀ u, v⟩`).
2. **Sandwich for the generating function.** Since `exp(t L_λ) = e^{-ct} exp(t A)` has nonnegative
   entries for `t ≥ 0` and `(exp(t L_λ))ᵀ *ᵥ u = e^{t μ} • u`, the column sum `genFun lam t ω₀`
   is sandwiched between `(u ω₀ / u_max) e^{t μ}` and `(u ω₀ / u_min) e^{t μ}`, so
   `-(1/t) ln (genFun lam t ω₀) → -μ` independently of `ω₀`.
3. **Tree-potential similarity.** Defining the potential `φ(ω)` by summing
   `ln(W(u → v) / W(v → u))` along the unique tree path from a fixed root `r₀` to `ω`, uniqueness
   of simple paths in `T` gives `φ(v) - φ(u) = ln(W(u → v) / W(v → u))` on every tree edge and
   `𝒜_l = ln(W(a_l → b_l) / W(b_l → a_l)) + φ(a_l) - φ(b_l)` on every chord `l = (a_l, b_l)`.
   Consequently `(L_{𝒜 - λ})ᵀ = D⁻¹ L_λ D` with `D = diag(exp ∘ φ)`, so `u' = D⁻¹ v > 0` is a
   strictly positive left eigenvector of `L_{𝒜 - λ}` with the exact same eigenvalue `μ`, yielding
   `Q(𝒜 - λ) = -μ = Q(λ)`.

## References

* D. Andrieux and P. Gaspard, *Fluctuation theorem for currents and Schnakenberg network theory*,
  J. Stat. Phys. 127 (2007), 107–131 (arXiv:cond-mat/0512254, eqs. (39), (72), (73)).
* J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Rev. Mod. Phys. 48 (1976), 571–585.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted

open Filter Topology MathlibExt.Probability.LegendreTransform
open scoped InnerProductSpace Matrix

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]

/-- A **Schnakenberg network** for a jump process on `Ω`: rates `W ω ω'` of the jumps `ω → ω'`,
a spanning tree `T` of the graph of allowed transitions, and the oriented chords `chord l`. -/
structure SchnakenbergNetwork (Ω ι : Type*) where
  /-- The rate `W(ω → ω')`. -/
  W : Ω → Ω → ℝ
  /-- The spanning tree. -/
  T : SimpleGraph Ω
  /-- The oriented chord `a_l → b_l`. -/
  chord : ι → Ω × Ω

/-- The **standing assumptions**: rates are nonnegative, a jump is allowed iff its reverse is,
`T` is a tree all of whose edges are allowed jumps, and the chords list every allowed edge
outside `T` exactly once, with one orientation. (A tree on all of `Ω` makes the allowed graph
connected, so the process is irreducible.) -/
structure SchnakenbergNetwork.Valid (M : SchnakenbergNetwork Ω ι) : Prop where
  /-- Rates are nonnegative. -/
  nonneg : ∀ ω ω', 0 ≤ M.W ω ω'
  /-- A jump is allowed iff its reverse is. -/
  pos_iff : ∀ ω ω', ω ≠ ω' → (0 < M.W ω ω' ↔ 0 < M.W ω' ω)
  /-- `T` is a tree. -/
  isTree : M.T.IsTree
  /-- Tree edges are allowed jumps. -/
  tree_pos : ∀ ω ω', M.T.Adj ω ω' → 0 < M.W ω ω'
  /-- Chords are allowed jumps outside the tree. -/
  chord_pos : ∀ l, (M.chord l).1 ≠ (M.chord l).2 ∧ 0 < M.W (M.chord l).1 (M.chord l).2 ∧
    ¬ M.T.Adj (M.chord l).1 (M.chord l).2
  /-- Every allowed edge outside the tree is exactly one chord, in one orientation. -/
  chord_unique : ∀ ω ω', ω ≠ ω' → 0 < M.W ω ω' → ¬ M.T.Adj ω ω' →
    ∃! p : ι × Bool, M.chord p.1 = (if p.2 then (ω, ω') else (ω', ω))

/-- Given `hT : M.T.IsTree`, the unique simple path (walk) in the spanning tree `M.T` from `v` to
`w`. -/
noncomputable def SchnakenbergNetwork.treePath (M : SchnakenbergNetwork Ω ι) (hT : M.T.IsTree)
    (v w : Ω) : M.T.Walk v w :=
  (hT.existsUnique_path v w).choose

/-- The **affinity** of the fundamental cycle of chord `l = (a, b)`:
`ln (W(a → b) / W(b → a)) + ∑ ln (W(u → v) / W(v → u))` over the steps `u → v` of the tree path
from `b` back to `a`. -/
noncomputable def SchnakenbergNetwork.affinity (M : SchnakenbergNetwork Ω ι) (hT : M.T.IsTree)
    (l : ι) : ℝ :=
  Real.log (M.W (M.chord l).1 (M.chord l).2 / M.W (M.chord l).2 (M.chord l).1) +
    ((M.treePath hT (M.chord l).2 (M.chord l).1).darts.map fun d =>
      Real.log (M.W d.fst d.snd / M.W d.snd d.fst)).sum

/-- The **current increment** `s_l(ω, ω')` of chord `l` for the jump `ω → ω'`. -/
def SchnakenbergNetwork.increment (M : SchnakenbergNetwork Ω ι) (l : ι) (ω ω' : Ω) : ℝ :=
  if M.chord l = (ω, ω') then 1 else if M.chord l = (ω', ω) then -1 else 0

/-- The **tilted generator** `L_λ`, acting on column vectors indexed by states:
`L_λ(ω', ω) = W(ω → ω') exp(-∑_l λ_l s_l(ω, ω'))` for `ω' ≠ ω`, and
`L_λ(ω, ω) = -∑_{ω' ≠ ω} W(ω → ω')`. -/
noncomputable def SchnakenbergNetwork.tilted (M : SchnakenbergNetwork Ω ι) (lam : ι → ℝ) :
    Matrix Ω Ω ℝ :=
  fun ω' ω => if ω' = ω then -∑ ω'' ∈ Finset.univ.erase ω, M.W ω ω''
    else M.W ω ω' * Real.exp (-∑ l, lam l * M.increment l ω ω')

/-- The **current generating function** `E_{ω₀}[exp(-∑_l λ_l G_l(t))] = ∑_{ω'} (exp(t L_λ))(ω', ω₀)`
from the initial state `ω₀`. -/
noncomputable def SchnakenbergNetwork.genFun (M : SchnakenbergNetwork Ω ι) (lam : ι → ℝ)
    (t : ℝ) (ω₀ : Ω) : ℝ :=
  ∑ ω', NormedSpace.exp (t • M.tilted lam) ω' ω₀

/-- `Q(λ) = lim_{t → ∞} -(1/t) ln E_{ω₀}[exp(-∑_l λ_l G_l(t))]` (from any fixed initial state; its
existence and independence of the state are part of `Q_symm`). -/
noncomputable def SchnakenbergNetwork.Q (M : SchnakenbergNetwork Ω ι) (ω₀ : Ω) (lam : ι → ℝ) :
    ℝ :=
  limUnder atTop fun t : ℝ => -(1 / t) * Real.log (M.genFun lam t ω₀)

/-- **Legendre transform of `Q`.** `H(α) = Λ^*(-α)` for `Λ = -Q`, where
`Λ^*(x) = sup_y (⟨y, x⟩ - Λ(y))` is the extended-real Legendre transform on `ℝ^d`, `d = |ι|`, with
the chords numbered `0, …, d - 1`; equivalently `H(α) = sup_λ [Q(λ) - λ·α]`, in `[-∞, ∞]`. -/
noncomputable def SchnakenbergNetwork.H (M : SchnakenbergNetwork Ω ι) (ω₀ : Ω) (α : ι → ℝ) :
    EReal :=
  legendreTransform
    (fun y : EuclideanSpace ℝ (Fin (Fintype.card ι)) =>
      -((M.Q ω₀ fun l => y (Fintype.equivFin ι l) : ℝ) : EReal))
    (WithLp.toLp 2 fun i => -α ((Fintype.equivFin ι).symm i))

/-- **`H` as a supremum.** For every initial state `ω₀` and every `α`,
`H(α) = sup_λ [Q(λ) - λ·α]` in `[-∞, ∞]`, the supremum taken over all real `λ`. -/
theorem SchnakenbergNetwork.H_eq_iSup (M : SchnakenbergNetwork Ω ι) (ω₀ : Ω) (α : ι → ℝ) :
    M.H ω₀ α = ⨆ lam : ι → ℝ, ((M.Q ω₀ lam - ∑ l, lam l * α l : ℝ) : EReal) := by
  rw [SchnakenbergNetwork.H, legendreTransform_eq_iSup]
  set e := Fintype.equivFin ι
  let φ : (ι → ℝ) ≃ EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    { toFun := fun lam => WithLp.toLp 2 fun i => lam (e.symm i)
      invFun := fun y l => y (e l)
      left_inv := fun lam => by funext l; simp only [Equiv.symm_apply_apply]
      right_inv := fun y => by ext i; simp only [Equiv.apply_symm_apply] }
  rw [← φ.iSup_comp]
  congr 1
  funext lam
  have hQ : (fun l => (φ lam) (e l)) = lam := by
    funext l
    simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply, φ]
  have hinner : ⟪φ lam, WithLp.toLp 2 fun i => -α (e.symm i)⟫_ℝ = -∑ l, lam l * α l := by
    rw [PiLp.inner_apply]
    simp only [Equiv.coe_fn_mk, RCLike.inner_apply, conj_trivial, neg_mul,
      Finset.sum_neg_distrib, neg_inj, φ]
    exact (Equiv.sum_comp e.symm (fun l => α l * lam l)).trans
      (Finset.sum_congr rfl fun l _ => mul_comm _ _)
  rw [hQ, hinner, ← EReal.coe_neg, ← EReal.coe_sub]
  congr 1
  ring

section Proofs

/-! ### Part 1: Matrix exponential positivity and eigenvector action -/

open scoped Matrix.Norms.Operator in
private lemma exp_apply_nonneg_of_nonneg (B : Matrix Ω Ω ℝ) (hB : ∀ i j, 0 ≤ B i j) (i j : Ω) :
    0 ≤ NormedSpace.exp B i j := by
  have hsum : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) • B ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) B
  let ev : Matrix Ω Ω ℝ →+ ℝ :=
    { toFun := fun X => X i j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hev_cont : Continuous ev := (continuous_apply j).comp (continuous_apply i)
  have heq : NormedSpace.exp B i j = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * (B ^ n) i j := by
    have hexp : NormedSpace.exp B = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • B ^ n := by
      rw [NormedSpace.exp_eq_tsum ℝ]
    have hmap := (hsum.hasSum.map ev hev_cont).tsum_eq
    rw [hexp]
    change ev (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • B ^ n) = _
    rw [← hmap]
    exact tsum_congr fun _ => rfl
  rw [heq]
  refine tsum_nonneg fun n => mul_nonneg (by positivity) ?_
  exact Matrix.pow_apply_nonneg hB n i j

private lemma exp_smul_one_eq (a : ℝ) :
    NormedSpace.exp (a • (1 : Matrix Ω Ω ℝ)) = Real.exp a • (1 : Matrix Ω Ω ℝ) := by
  have hdiag : a • (1 : Matrix Ω Ω ℝ) = Matrix.diagonal (fun _ : Ω => a) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Pi.exp_def, Real.exp_eq_exp_ℝ]
  · simp [h]

private lemma exp_apply_nonneg_of_offdiag_nonneg (L : Matrix Ω Ω ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ L i j) {t : ℝ} (ht : 0 ≤ t) (i j : Ω) :
    0 ≤ NormedSpace.exp (t • L) i j := by
  let c : ℝ := 1 + ∑ ω : Ω, |L ω ω|
  let A : Matrix Ω Ω ℝ := L + c • (1 : Matrix Ω Ω ℝ)
  have hA_nonneg : ∀ a b, 0 ≤ A a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hle : |L a a| ≤ ∑ ω : Ω, |L ω ω| :=
        Finset.single_le_sum (f := fun ω => |L ω ω|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      have hneg : -|L a a| ≤ L a a := neg_abs_le _
      simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, c]
      linarith
    · simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero,
        add_zero]
      exact hoff a b hab
  have hsplit : t • L = (t • A) + (-(t * c)) • (1 : Matrix Ω Ω ℝ) := by
    ext a b
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute (t • A) ((-(t * c)) • (1 : Matrix Ω Ω ℝ)) := by
    simp [Commute, SemiconjBy, smul_smul, mul_comm]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_eq, Matrix.mul_smul, mul_one,
    Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  refine exp_apply_nonneg_of_nonneg (t • A) (fun a b => ?_) i j
  exact mul_nonneg ht (hA_nonneg a b)

open scoped Matrix.Norms.Operator in
private lemma exp_mulVec_of_eigen (B : Matrix Ω Ω ℝ) (μ : ℝ) (u : Ω → ℝ)
    (heig : B *ᵥ u = μ • u) :
    (NormedSpace.exp B) *ᵥ u = Real.exp μ • u := by
  have hpow : ∀ n : ℕ, (B ^ n) *ᵥ u = (μ ^ n) • u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]
  have hsum : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) • B ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) B
  funext ω
  let ev : Matrix Ω Ω ℝ →+ ℝ :=
    { toFun := fun X => (X *ᵥ u) ω
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.add_mulVec] }
  have hev_cont : Continuous ev := by
    have hfun : (ev : Matrix Ω Ω ℝ → ℝ) = fun X => ∑ ω', X ω ω' * u ω' := by
      funext X; simp [ev, Matrix.mulVec, dotProduct]
    rw [hfun]
    have hcoord : ∀ ω' : Ω, Continuous fun X : Matrix Ω Ω ℝ => X ω ω' := fun ω' =>
      (continuous_apply ω').comp (continuous_apply ω)
    have hsum_cont : ∀ s : Finset Ω,
        Continuous fun X : Matrix Ω Ω ℝ => ∑ ω' ∈ s, X ω ω' * u ω' := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hcoord a).mul continuous_const).add ih
    exact hsum_cont Finset.univ
  have hexp : NormedSpace.exp B = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • B ^ n := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  have hmap := (hsum.hasSum.map ev hev_cont).tsum_eq
  have hstep : ((NormedSpace.exp B) *ᵥ u) ω =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ * μ ^ n) * u ω := by
    rw [hexp]
    change ev (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • B ^ n) = _
    rw [← hmap]
    refine tsum_congr fun n => ?_
    simp only [Function.comp_apply, ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.smul_mulVec,
      hpow n, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hstep, tsum_mul_right, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simp only [smul_eq_mul]

private lemma tendsto_genFun_of_left_eigen [Nonempty Ω] (L : Matrix Ω Ω ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ L i j) (μ : ℝ) (u : Ω → ℝ)
    (hu_pos : ∀ ω, 0 < u ω) (heig : Lᵀ *ᵥ u = μ • u) (ω₀ : Ω) :
    Tendsto (fun t : ℝ => -(1 / t) * Real.log (∑ ω', NormedSpace.exp (t • L) ω' ω₀))
      atTop (𝓝 (-μ)) := by
  let uMin : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  let uMax : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  have huMin_pos : 0 < uMin := by
    rw [Finset.lt_inf'_iff]; intro ω _; exact hu_pos ω
  have huMax_pos : 0 < uMax :=
    lt_of_lt_of_le (hu_pos ω₀) (Finset.le_sup' u (Finset.mem_univ ω₀))
  have hbound : ∀ t : ℝ, 0 < t →
      -μ - (1 / t) * Real.log (u ω₀ / uMin) ≤
        -(1 / t) * Real.log (∑ ω', NormedSpace.exp (t • L) ω' ω₀) ∧
      -(1 / t) * Real.log (∑ ω', NormedSpace.exp (t • L) ω' ω₀) ≤
        -μ - (1 / t) * Real.log (u ω₀ / uMax) := by
    intro t ht
    have hnn : ∀ ω', 0 ≤ NormedSpace.exp (t • L) ω' ω₀ := fun ω' =>
      exp_apply_nonneg_of_offdiag_nonneg L hoff ht.le ω' ω₀
    have heig_t : (t • Lᵀ) *ᵥ u = (t * μ) • u := by
      rw [Matrix.smul_mulVec, heig, smul_smul]
    have hexp_u : ∑ ω', u ω' * NormedSpace.exp (t • L) ω' ω₀ = Real.exp (t * μ) * u ω₀ := by
      have h := congrFun (exp_mulVec_of_eigen (t • Lᵀ) (t * μ) u heig_t) ω₀
      have htr : NormedSpace.exp (t • Lᵀ) = (NormedSpace.exp (t • L))ᵀ := by
        rw [← Matrix.transpose_smul, Matrix.exp_transpose]
      rw [htr] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] at h
      simpa [mul_comm] using h
    let S : ℝ := ∑ ω', NormedSpace.exp (t • L) ω' ω₀
    have hlo : uMin * S ≤ Real.exp (t * μ) * u ω₀ := by
      rw [← hexp_u, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω' _ =>
        mul_le_mul_of_nonneg_right (Finset.inf'_le u (Finset.mem_univ ω')) (hnn ω')
    have hhi : Real.exp (t * μ) * u ω₀ ≤ uMax * S := by
      rw [← hexp_u, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω' _ =>
        mul_le_mul_of_nonneg_right (Finset.le_sup' u (Finset.mem_univ ω')) (hnn ω')
    have hS_pos : 0 < S := by
      have hpos : 0 < Real.exp (t * μ) * u ω₀ := mul_pos (Real.exp_pos _) (hu_pos ω₀)
      nlinarith
    have hS_le : S ≤ Real.exp (t * μ) * (u ω₀ / uMin) := by
      rw [← mul_div_assoc, le_div_iff₀' huMin_pos]
      exact hlo
    have hS_ge : Real.exp (t * μ) * (u ω₀ / uMax) ≤ S := by
      have h1 : Real.exp (t * μ) * u ω₀ / uMax ≤ S := (div_le_iff₀' huMax_pos).mpr hhi
      simpa [mul_div_assoc] using h1
    have hlog_le : Real.log S ≤ t * μ + Real.log (u ω₀ / uMin) := by
      calc
        Real.log S ≤ Real.log (Real.exp (t * μ) * (u ω₀ / uMin)) :=
          Real.log_le_log hS_pos hS_le
        _ = t * μ + Real.log (u ω₀ / uMin) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (div_pos (hu_pos ω₀) huMin_pos).ne', Real.log_exp]
    have hlog_ge : t * μ + Real.log (u ω₀ / uMax) ≤ Real.log S := by
      calc
        t * μ + Real.log (u ω₀ / uMax) = Real.log (Real.exp (t * μ) * (u ω₀ / uMax)) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (div_pos (hu_pos ω₀) huMax_pos).ne', Real.log_exp]
        _ ≤ Real.log S :=
          Real.log_le_log (mul_pos (Real.exp_pos _) (div_pos (hu_pos ω₀) huMax_pos)) hS_ge
    have hinv_pos : 0 < 1 / t := one_div_pos.mpr ht
    have htne : t ≠ 0 := ht.ne'
    have hcancel : -(1 / t) * (t * μ) = -μ := by field_simp [htne]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hlog_le hinv_pos.le]
    · nlinarith [mul_le_mul_of_nonneg_left hlog_ge hinv_pos.le]
  have hlim_lo : Tendsto (fun t : ℝ => -μ - (1 / t) * Real.log (u ω₀ / uMin)) atTop (𝓝 (-μ)) := by
    have h0 : Tendsto (fun t : ℝ => (1 / t) * Real.log (u ω₀ / uMin)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).mul_const
        (Real.log (u ω₀ / uMin))
    simpa using tendsto_const_nhds.sub h0
  have hlim_hi : Tendsto (fun t : ℝ => -μ - (1 / t) * Real.log (u ω₀ / uMax)) atTop (𝓝 (-μ)) := by
    have h0 : Tendsto (fun t : ℝ => (1 / t) * Real.log (u ω₀ / uMax)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).mul_const
        (Real.log (u ω₀ / uMax))
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using (hbound t ht).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using (hbound t ht).2

/-! ### Part 2: Irreducibility of the shifted tilted generator -/

private lemma tilted_offdiag_nonneg (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (lam : ι → ℝ)
    (i j : Ω) (hij : i ≠ j) : 0 ≤ M.tilted lam i j := by
  simp only [SchnakenbergNetwork.tilted, hij, ↓reduceIte]
  exact mul_nonneg (hM.nonneg j i) (Real.exp_pos _).le

private lemma tilted_shifted_isIrreducible (M : SchnakenbergNetwork Ω ι) (hM : M.Valid)
    (lam : ι → ℝ) :
    let c : ℝ := 1 + ∑ ω : Ω, ∑ ω' : Ω, M.W ω ω'
    (M.tilted lam + c • (1 : Matrix Ω Ω ℝ)).IsIrreducible := by
  intro c
  let A : Matrix Ω Ω ℝ := M.tilted lam + c • (1 : Matrix Ω Ω ℝ)
  have hdiag : ∀ ω : Ω, 0 < A ω ω := by
    intro ω
    have hsum_le : ∑ ω'' ∈ Finset.univ.erase ω, M.W ω ω'' ≤ ∑ ω : Ω, ∑ ω' : Ω, M.W ω ω' := by
      calc
        ∑ ω'' ∈ Finset.univ.erase ω, M.W ω ω'' ≤ ∑ ω' : Ω, M.W ω ω' :=
          Finset.sum_le_univ_sum_of_nonneg (fun ω' => hM.nonneg ω ω')
        _ ≤ ∑ ω : Ω, ∑ ω' : Ω, M.W ω ω' :=
          Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hM.nonneg u v)
            (Finset.mem_univ ω)
    simp only [A, Matrix.add_apply, SchnakenbergNetwork.tilted, ↓reduceIte, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, c]
    linarith
  have hnn : ∀ i j, 0 ≤ A i j := by
    intro i j
    by_cases h : i = j
    · subst h; exact (hdiag i).le
    · simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, add_zero]
      exact tilted_offdiag_nonneg M hM lam i j h
  have hedge : ∀ {u v : Ω}, M.T.Adj u v → 0 < A u v := by
    intro u v hadj
    have hne : u ≠ v := hadj.ne
    simp only [A, Matrix.add_apply, SchnakenbergNetwork.tilted, hne, ↓reduceIte,
      Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero, add_zero]
    exact mul_pos (hM.tree_pos v u hadj.symm) (Real.exp_pos _)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  have hwalk : ∀ {a b : Ω}, M.T.Walk a b → ∃ k : ℕ, 0 < (A ^ k) a b := by
    intro a b w
    induction w with
    | nil => exact ⟨0, by simp⟩
    | @cons u v w hadj _ ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [pow_succ', Matrix.mul_apply]
      have hpos_uv : 0 < A u v * (A ^ k) v w := mul_pos (hedge hadj) hk
      exact lt_of_lt_of_le hpos_uv (Finset.single_le_sum
        (fun x _ => mul_nonneg (hnn u x) (Matrix.pow_apply_nonneg hnn k x w)) (Finset.mem_univ v))
  obtain ⟨k, hk⟩ := hwalk (M.treePath hM.isTree i j)
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  rw [pow_succ, Matrix.mul_apply]
  have hpos_j : 0 < (A ^ k) i j * A j j := mul_pos hk (hdiag j)
  exact lt_of_lt_of_le hpos_j (Finset.single_le_sum
    (fun x _ => mul_nonneg (Matrix.pow_apply_nonneg hnn k i x) (hnn x j)) (Finset.mem_univ j))

/-! ### Part 3: Tree potential and Gallavotti–Cohen matrix similarity -/

private noncomputable def walkPot (M : SchnakenbergNetwork Ω ι) {u v : Ω} (w : M.T.Walk u v) : ℝ :=
  (w.darts.map fun d => Real.log (M.W d.fst d.snd / M.W d.snd d.fst)).sum

omit [Fintype Ω] [DecidableEq Ω] [Fintype ι] in
private lemma walkPot_nil (M : SchnakenbergNetwork Ω ι) (u : Ω) :
    walkPot M (SimpleGraph.Walk.nil : M.T.Walk u u) = 0 := rfl

omit [Fintype Ω] [DecidableEq Ω] [Fintype ι] in
private lemma walkPot_cons (M : SchnakenbergNetwork Ω ι) {u v w : Ω} (h : M.T.Adj u v)
    (p : M.T.Walk v w) :
    walkPot M (.cons h p) = Real.log (M.W u v / M.W v u) + walkPot M p := rfl

omit [Fintype Ω] [DecidableEq Ω] [Fintype ι] in
private lemma walkPot_append (M : SchnakenbergNetwork Ω ι) {u v w : Ω}
    (p : M.T.Walk u v) (q : M.T.Walk v w) :
    walkPot M (p.append q) = walkPot M p + walkPot M q := by
  simp [walkPot, SimpleGraph.Walk.darts_append]

private noncomputable def treePot (M : SchnakenbergNetwork Ω ι) (hT : M.T.IsTree) (r₀ ω : Ω) : ℝ :=
  walkPot M (M.treePath hT r₀ ω)

omit [Fintype Ω] [DecidableEq Ω] [Fintype ι] in
private lemma treePot_step (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (r₀ : Ω) {u v : Ω}
    (h : M.T.Adj u v) :
    treePot M hM.isTree r₀ v - treePot M hM.isTree r₀ u = Real.log (M.W u v / M.W v u) := by
  classical
  let hT := hM.isTree
  let pu : M.T.Walk r₀ u := M.treePath hT r₀ u
  let pv : M.T.Walk r₀ v := M.treePath hT r₀ v
  have hpu : pu.IsPath := (hT.existsUnique_path r₀ u).choose_spec.1
  have hpv : pv.IsPath := (hT.existsUnique_path r₀ v).choose_spec.1
  by_cases hv : v ∈ pu.support
  · -- `v` lies on the path from `r₀` to `u`, so `pu = pv.append (.cons h.symm .nil)`.
    have htake_eq : pu.takeUntil v hv = pv :=
      (hT.existsUnique_path r₀ v).unique (hpu.takeUntil hv) hpv
    have hu_not_pv : u ∉ pv.support := by
      intro hu
      have hdrop_eq : pu = (pu.takeUntil v hv).append (pu.dropUntil v hv) :=
        (SimpleGraph.Walk.take_spec pu hv).symm
      have hpu_nodup : pu.support.Nodup := hpu.support_nodup
      rw [hdrop_eq, htake_eq, SimpleGraph.Walk.support_append] at hpu_nodup
      have htail_mem : u ∈ (pu.dropUntil v hv).support.tail := by
        have hend : u ∈ (pu.dropUntil v hv).support := SimpleGraph.Walk.end_mem_support _
        cases hs : (pu.dropUntil v hv).support with
        | nil => simp [hs] at hend
        | cons x xs =>
          have hx : x = v := by
            have hhead := SimpleGraph.Walk.head_support (pu.dropUntil v hv)
            simp only [hs, List.head_cons] at hhead
            exact hhead
          subst hx
          simp only [hs, List.mem_cons] at hend
          exact hend.resolve_left h.ne
      exact (List.nodup_append.mp hpu_nodup).2.2 u hu u htail_mem rfl
    have hcat_path : (pv.append (.cons h.symm .nil)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      rw [List.nodup_append]
      refine ⟨hpv.support_nodup, List.nodup_singleton u, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton.mp hy] at hxy
      exact hu_not_pv (hxy ▸ hx)
    have hpu_eq : pu = pv.append (.cons h.symm .nil) :=
      (hT.existsUnique_path r₀ u).unique hpu hcat_path
    have hpot_u : treePot M hT r₀ u = treePot M hT r₀ v + Real.log (M.W v u / M.W u v) := by
      change walkPot M pu = walkPot M pv + Real.log (M.W v u / M.W u v)
      rw [hpu_eq, walkPot_append, walkPot_cons, walkPot_nil, add_zero]
    have hlog_neg : Real.log (M.W v u / M.W u v) = -Real.log (M.W u v / M.W v u) := by
      rw [← Real.log_inv, inv_div]
    linarith
  · -- `v` does not lie on `pu`, so `pv = pu.append (.cons h .nil)`.
    have hcat_path : (pu.append (.cons h .nil)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      rw [List.nodup_append]
      refine ⟨hpu.support_nodup, List.nodup_singleton v, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton.mp hy] at hxy
      exact hv (hxy ▸ hx)
    have hpv_eq : pv = pu.append (.cons h .nil) :=
      (hT.existsUnique_path r₀ v).unique hpv hcat_path
    have hpot_v : treePot M hT r₀ v = treePot M hT r₀ u + Real.log (M.W u v / M.W v u) := by
      change walkPot M pv = walkPot M pu + Real.log (M.W u v / M.W v u)
      rw [hpv_eq, walkPot_append, walkPot_cons, walkPot_nil, add_zero]
    linarith

omit [Fintype Ω] [DecidableEq Ω] [Fintype ι] in
private lemma walkPot_eq_sub_treePot (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (r₀ : Ω)
    {u v : Ω} (w : M.T.Walk u v) :
    walkPot M w = treePot M hM.isTree r₀ v - treePot M hM.isTree r₀ u := by
  induction w with
  | nil => simp [walkPot_nil]
  | @cons a b c hadj _ ih =>
    rw [walkPot_cons, ih, ← treePot_step M hM r₀ hadj]
    ring

omit [Fintype Ω] [DecidableEq Ω] [Fintype ι] in
private lemma affinity_eq_log_add_sub_treePot (M : SchnakenbergNetwork Ω ι) (hM : M.Valid)
    (r₀ : Ω) (l : ι) :
    M.affinity hM.isTree l =
      Real.log (M.W (M.chord l).1 (M.chord l).2 / M.W (M.chord l).2 (M.chord l).1) +
        treePot M hM.isTree r₀ (M.chord l).1 - treePot M hM.isTree r₀ (M.chord l).2 := by
  unfold SchnakenbergNetwork.affinity
  have hwalk := walkPot_eq_sub_treePot M hM r₀ (M.treePath hM.isTree (M.chord l).2 (M.chord l).1)
  change Real.log _ + walkPot M (M.treePath hM.isTree (M.chord l).2 (M.chord l).1) = _
  rw [hwalk]
  ring

omit [Fintype Ω] [Fintype ι] in
private lemma increment_swap (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (l : ι) (ω ω' : Ω) :
    M.increment l ω' ω = -M.increment l ω ω' := by
  unfold SchnakenbergNetwork.increment
  by_cases h1 : M.chord l = (ω', ω)
  · have hne : ω' ≠ ω := by
      have hc := (hM.chord_pos l).1
      rw [h1] at hc
      exact hc
    simp [h1, hne]
  · by_cases h2 : M.chord l = (ω, ω')
    · have hne : ω ≠ ω' := by
        have hc := (hM.chord_pos l).1
        rw [h2] at hc
        exact hc
      simp [h2, hne]
    · simp [h1, h2]

private lemma tilted_dual_transpose_apply (M : SchnakenbergNetwork Ω ι) (hM : M.Valid)
    (r₀ : Ω) (lam : ι → ℝ) (ω ω' : Ω) :
    (M.tilted (fun l => M.affinity hM.isTree l - lam l))ᵀ ω ω' =
      Real.exp (treePot M hM.isTree r₀ ω' - treePot M hM.isTree r₀ ω) * M.tilted lam ω ω' := by
  simp only [Matrix.transpose_apply, SchnakenbergNetwork.tilted]
  by_cases heq : ω' = ω
  · subst heq
    simp
  · have hne : ω ≠ ω' := Ne.symm heq
    simp only [heq, hne, ↓reduceIte]
    -- Match the `lam` exponent first using `M.increment l ω' ω = -M.increment l ω ω'`.
    have hsplit_exp :
        Real.exp (-∑ l, (M.affinity hM.isTree l - lam l) * M.increment l ω ω') =
        Real.exp (-∑ l, M.affinity hM.isTree l * M.increment l ω ω') *
          Real.exp (-∑ l, lam l * M.increment l ω' ω) := by
      rw [← Real.exp_add]
      congr 1
      have hswap : (-∑ l, lam l * M.increment l ω' ω) = ∑ l, lam l * M.increment l ω ω' := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [increment_swap M hM l ω ω']
        ring
      rw [hswap, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsplit_exp, ← mul_assoc]
    -- Now match the rate-ratio prefactor across the three cases: zero rate, tree edge, or chord.
    suffices hpref :
        M.W ω ω' * Real.exp (-∑ l, M.affinity hM.isTree l * M.increment l ω ω') =
          Real.exp (treePot M hM.isTree r₀ ω' - treePot M hM.isTree r₀ ω) * M.W ω' ω by
      calc
        M.W ω ω' * Real.exp (-∑ l, M.affinity hM.isTree l * M.increment l ω ω') *
            Real.exp (-∑ l, lam l * M.increment l ω' ω)
            = Real.exp (treePot M hM.isTree r₀ ω' - treePot M hM.isTree r₀ ω) * M.W ω' ω *
                Real.exp (-∑ l, lam l * M.increment l ω' ω) := by rw [hpref]
        _ = Real.exp (treePot M hM.isTree r₀ ω' - treePot M hM.isTree r₀ ω) *
              (M.W ω' ω * Real.exp (-∑ l, lam l * M.increment l ω' ω)) := by ring
    by_cases hw : 0 < M.W ω ω'
    · have hw' : 0 < M.W ω' ω := (hM.pos_iff ω ω' hne).mp hw
      by_cases hadj : M.T.Adj ω ω'
      · -- Tree edge: every chord increment vanishes.
        have hinc0 : ∀ l : ι, M.increment l ω ω' = 0 := by
          intro l
          have hnot := (hM.chord_pos l).2.2
          have h1 : M.chord l ≠ (ω, ω') := fun h => hnot (by rwa [h])
          have h2 : M.chord l ≠ (ω', ω) := fun h => hnot (by rw [h]; exact hadj.symm)
          simp [SchnakenbergNetwork.increment, h1, h2]
        simp_rw [hinc0, mul_zero, Finset.sum_const_zero, neg_zero, Real.exp_zero, mul_one]
        rw [treePot_step M hM r₀ hadj, Real.exp_log (div_pos hw hw'), div_mul_cancel₀ _ hw'.ne']
      · -- Chord edge: exactly one chord matches `(ω, ω')` or `(ω', ω)`.
        obtain ⟨⟨l₀, b₀⟩, hch, huniq⟩ := hM.chord_unique ω ω' hne hw hadj
        have hother : ∀ l : ι, l ≠ l₀ → M.increment l ω ω' = 0 := by
          intro l hl
          have h1 : M.chord l ≠ (ω, ω') := fun h => by
            have := huniq (l, true) (by simpa using h)
            exact hl (congrArg Prod.fst this)
          have h2 : M.chord l ≠ (ω', ω) := fun h => by
            have := huniq (l, false) (by simpa using h)
            exact hl (congrArg Prod.fst this)
          simp [SchnakenbergNetwork.increment, h1, h2]
        have hsum_single : ∑ l : ι, M.affinity hM.isTree l * M.increment l ω ω' =
            M.affinity hM.isTree l₀ * M.increment l₀ ω ω' := by
          rw [Finset.sum_eq_single l₀]
          · intro l _ hl; simp [hother l hl]
          · intro h; exact absurd (Finset.mem_univ l₀) h
        rw [hsum_single]
        cases b₀ with
        | true =>
          simp only [↓reduceIte] at hch
          have hinc1 : M.increment l₀ ω ω' = 1 := by simp [SchnakenbergNetwork.increment, hch]
          rw [hinc1, mul_one, affinity_eq_log_add_sub_treePot M hM r₀ l₀, hch]
          simp only
          have hexp_split :
              Real.exp (-(Real.log (M.W ω ω' / M.W ω' ω) +
                treePot M hM.isTree r₀ ω - treePot M hM.isTree r₀ ω')) =
              Real.exp (-Real.log (M.W ω ω' / M.W ω' ω)) *
                Real.exp (treePot M hM.isTree r₀ ω' - treePot M hM.isTree r₀ ω) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split, Real.exp_neg, Real.exp_log (div_pos hw hw'), inv_div]
          field_simp [hw.ne', hw'.ne']
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hch
          have hincm1 : M.increment l₀ ω ω' = -1 := by
            simp [SchnakenbergNetwork.increment, hch, heq]
          rw [hincm1, mul_neg_one, neg_neg, affinity_eq_log_add_sub_treePot M hM r₀ l₀, hch]
          simp only
          have hexp_split :
              Real.exp (Real.log (M.W ω' ω / M.W ω ω') +
                treePot M hM.isTree r₀ ω' - treePot M hM.isTree r₀ ω) =
              Real.exp (Real.log (M.W ω' ω / M.W ω ω')) *
                Real.exp (treePot M hM.isTree r₀ ω' - treePot M hM.isTree r₀ ω) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split, Real.exp_log (div_pos hw' hw)]
          field_simp [hw.ne', hw'.ne']
    · have hw0 : M.W ω ω' = 0 := le_antisymm (le_of_not_gt hw) (hM.nonneg ω ω')
      have hw'0 : M.W ω' ω = 0 := by
        have hnot' : ¬ 0 < M.W ω' ω := fun h => hw ((hM.pos_iff ω ω' hne).mpr h)
        exact le_antisymm (le_of_not_gt hnot') (hM.nonneg ω' ω)
      rw [hw0, hw'0, zero_mul, mul_zero]

/-- **Existence and symmetry of the current generating function** (Andrieux and Gaspard 2007,
equation (39) of arXiv:cond-mat/0512254): for a valid Schnakenberg network on a finite nonempty
state space with tree `T` (rates nonnegative, a jump allowed iff its reverse is, `T` a spanning tree
of allowed jumps, chords listing the remaining allowed edges once each) and every real `λ`, there is
`q` such that `-(1/t) ln E_{ω₀}[exp(-∑_l λ_l G_l(t))] → q` as `t → ∞` for every initial state `ω₀`;
and `Q(λ) = Q(𝒜 - λ)`, where `𝒜_l` is the affinity of the fundamental cycle of chord `l`.

Source: Andrieux and Gaspard (2007), arXiv:cond-mat/0512254, equation (39). -/
public theorem Q_symm [Nonempty Ω] (M : SchnakenbergNetwork Ω ι) (hM : M.Valid)
    (lam : ι → ℝ) :
    (∃ q : ℝ, ∀ ω₀, Tendsto (fun t : ℝ => -(1 / t) * Real.log (M.genFun lam t ω₀)) atTop
        (𝓝 q)) ∧
      ∀ ω₀, M.Q ω₀ lam = M.Q ω₀ (fun l => M.affinity hM.isTree l - lam l) := by
  let c : ℝ := 1 + ∑ ω : Ω, ∑ ω' : Ω, M.W ω ω'
  let A : Matrix Ω Ω ℝ := M.tilted lam + c • (1 : Matrix Ω Ω ℝ)
  have hA_irr : A.IsIrreducible := tilted_shifted_isIrreducible M hM lam
  have hAT_irr : Aᵀ.IsIrreducible := hA_irr.transpose
  obtain ⟨r₁, v, _, hv_pos, hv_eig, _⟩ := hA_irr.perron_frobenius
  obtain ⟨r₂, u, _, hu_pos, hu_eig, _⟩ := hAT_irr.perron_frobenius
  -- Both Perron eigenvalues coincide via `⟨u, A v⟩ = ⟨Aᵀ u, v⟩`.
  have hr_eq : r₁ = r₂ := by
    have hdot_pos : 0 < u ⬝ᵥ v :=
      Finset.sum_pos (fun ω _ => mul_pos (hu_pos ω) (hv_pos ω)) Finset.univ_nonempty
    have h1 : u ⬝ᵥ (A *ᵥ v) = r₁ * (u ⬝ᵥ v) := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul]
    have h2 : (Aᵀ *ᵥ u) ⬝ᵥ v = r₂ * (u ⬝ᵥ v) := by
      rw [hu_eig, smul_dotProduct, smul_eq_mul]
    have h12 : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    nlinarith
  let μ : ℝ := r₁ - c
  have hLv : (M.tilted lam) *ᵥ v = μ • v := by
    funext ω
    have h := congrFun hv_eig ω
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h
    simp only [Pi.smul_apply, smul_eq_mul, μ]
    linarith
  have hLTu : (M.tilted lam)ᵀ *ᵥ u = μ • u := by
    funext ω
    have h := congrFun hu_eig ω
    simp only [A, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at h
    simp only [Pi.smul_apply, smul_eq_mul, μ, hr_eq]
    linarith
  -- Convergence of `genFun lam` to `-μ` independently of `ω₀`.
  have hlim_lam : ∀ ω₀,
      Tendsto (fun t : ℝ => -(1 / t) * Real.log (M.genFun lam t ω₀)) atTop (𝓝 (-μ)) :=
    fun ω₀ => tendsto_genFun_of_left_eigen (M.tilted lam)
      (tilted_offdiag_nonneg M hM lam) μ u hu_pos hLTu ω₀
  -- Positive left eigenvector `u' = D⁻¹ v` of `L_{𝒜 - λ}` with the exact same eigenvalue `μ`.
  let r₀ : Ω := Classical.arbitrary Ω
  let lam' : ι → ℝ := fun l => M.affinity hM.isTree l - lam l
  let u' : Ω → ℝ := fun ω => Real.exp (-treePot M hM.isTree r₀ ω) * v ω
  have hu'_pos : ∀ ω, 0 < u' ω := fun ω => mul_pos (Real.exp_pos _) (hv_pos ω)
  have hLT'u' : (M.tilted lam')ᵀ *ᵥ u' = μ • u' := by
    funext ω
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ ω' : Ω, (M.tilted lam')ᵀ ω ω' * u' ω' =
        Real.exp (-treePot M hM.isTree r₀ ω) * (M.tilted lam ω ω' * v ω') := by
      intro ω'
      rw [tilted_dual_transpose_apply M hM r₀ lam ω ω']
      dsimp only [u']
      have hexp_cancel :
          Real.exp (treePot M hM.isTree r₀ ω' - treePot M hM.isTree r₀ ω) *
            Real.exp (-treePot M hM.isTree r₀ ω') =
          Real.exp (-treePot M hM.isTree r₀ ω) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        Real.exp (treePot M hM.isTree r₀ ω' - treePot M hM.isTree r₀ ω) * M.tilted lam ω ω' *
            (Real.exp (-treePot M hM.isTree r₀ ω') * v ω')
            = (Real.exp (treePot M hM.isTree r₀ ω' - treePot M hM.isTree r₀ ω) *
                Real.exp (-treePot M hM.isTree r₀ ω')) * (M.tilted lam ω ω' * v ω') := by ring
        _ = Real.exp (-treePot M hM.isTree r₀ ω) * (M.tilted lam ω ω' * v ω') := by
              rw [hexp_cancel]
    simp_rw [hterm, ← Finset.mul_sum]
    have hLv_ω := congrFun hLv ω
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hLv_ω
    rw [hLv_ω]
    dsimp only [u']
    ring
  have hlim_lam' : ∀ ω₀,
      Tendsto (fun t : ℝ => -(1 / t) * Real.log (M.genFun lam' t ω₀)) atTop (𝓝 (-μ)) :=
    fun ω₀ => tendsto_genFun_of_left_eigen (M.tilted lam')
      (tilted_offdiag_nonneg M hM lam') μ u' hu'_pos hLT'u' ω₀
  refine ⟨⟨-μ, hlim_lam⟩, fun ω₀ => ?_⟩
  unfold SchnakenbergNetwork.Q
  rw [(hlim_lam ω₀).limUnder_eq, (hlim_lam' ω₀).limUnder_eq]

end Proofs

end WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted
