/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive toric steady states of mass-action systems

For finitely many complexes and species, nonnegative reaction rates, and a basis of the
complex-to-species rate matrix's kernel whose supports partition the complexes (Condition 3.1),
`exists_pos_steadyState_iff` characterizes existence of a positive steady state. Each support
block must have a common sign (Condition 3.4), and the linear system for the logarithms of the
concentrations must have a real solution (Condition 3.6). Zero rates encode absent reactions;
self-pairs contribute zero. The proof uses the disjoint supports to compute kernel membership
directly, the pointwise counterpart of the binomial description in Theorem 3.3.

## References

* Mercedes Pérez Millán, Alicia Dickenstein, Anne Shiu, and Carsten Conradi,
  *Chemical Reaction Systems with Toric Steady States*, Bulletin of Mathematical Biology
  74 (2012), 1027–1065, Section 2, Conditions 3.1, 3.4 and 3.6, and Theorems 3.3 and 3.8.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.ToricSteadyStatesWanted

variable {C S : Type*} [Fintype C] [Fintype S]

/-- For finitely many complexes (`[Fintype C]`) and species (`[Fintype S]`), the mass-action
vector field `f(x) = ∑_{c, c' : C} κ_{cc'} x^{y_c} (y_{c'} - y_c)`, with
`x^{y_c} = ∏_{s : S} x_s ^ (y_c s)`, of complexes `y : C → S → ℕ` and rate constants `κ`, equal
to `Σ Ψ(x)` with `Σ = Yᵗ A_κᵗ`. -/
noncomputable def massActionField (y : C → S → ℕ) (κ : C → C → ℝ) (x : S → ℝ) : S → ℝ :=
  fun s => ∑ c, ∑ c', κ c c' * (∏ s', x s' ^ y c s') * ((y c' s : ℝ) - y c s)

/-- For finitely many complexes (`[Fintype C]`), the matrix `Σ = Yᵗ A_κᵗ`, with entries
`Σ_{sc} = ∑_{c' : C} κ_{cc'} (y_{c'} s - y_c s)`; the vector field is `Σ Ψ(x)`. -/
def sigmaMatrix (y : C → S → ℕ) (κ : C → C → ℝ) : Matrix S C ℝ :=
  fun s c => ∑ c', κ c c' * ((y c' s : ℝ) - y c s)

/-- For finitely many complexes (`[Fintype C]`), the linear map `Σ : ℝ^C → ℝ^S`,
`v ↦ (∑_{c : C} Σ_{sc} v_c)_s`. -/
noncomputable def sigmaMap (y : C → S → ℕ) (κ : C → C → ℝ) : (C → ℝ) →ₗ[ℝ] (S → ℝ) :=
  (sigmaMatrix y κ).mulVecLin

/-- **Condition 3.1**: `b` is a basis of `ker Σ` and the support of `b i` is the block
`{c | part c = i}` of the partition `part` of the complexes. -/
def Condition31 (y : C → S → ℕ) (κ : C → C → ℝ) {ι : Type*}
    (b : Module.Basis ι ℝ (LinearMap.ker (sigmaMap y κ))) (part : C → ι) : Prop :=
  ∀ i c, (b i : C → ℝ) c ≠ 0 ↔ part c = i

/-- **Condition 3.4**: the nonzero entries of each basis vector `b i` (the entries on its block)
have the same sign. -/
def Condition34 {M : Submodule ℝ (C → ℝ)} {ι : Type*} (b : Module.Basis ι ℝ M)
    (part : C → ι) : Prop :=
  ∀ i c c', part c = i → part c' = i → 0 < (b i : C → ℝ) c * (b i : C → ℝ) c'

/-- **Condition 3.6**: for finitely many species (`[Fintype S]`), the linear system
`(ln x) · (y_c - y_{c'}) = ln (b^i_c / b^i_{c'})`, with `(ln x) · y = ∑_{s : S} (ln x)_s y_s`,
for `c, c'` in the block of `i`, has a real solution `ln x = v`. -/
def Condition36 (y : C → S → ℕ) {M : Submodule ℝ (C → ℝ)} {ι : Type*}
    (b : Module.Basis ι ℝ M) (part : C → ι) : Prop :=
  ∃ v : S → ℝ, ∀ i c c', part c = i → part c' = i →
    ∑ s, v s * ((y c s : ℝ) - y c' s) = Real.log ((b i : C → ℝ) c / (b i : C → ℝ) c')

omit [Fintype S] in
/-- **Reaction-sum formula for the rate map.** On weights `w` for finitely many complexes,
`Σ w` is the sum of all reaction vectors weighted by their rates and source weights. -/
theorem sigmaMap_apply (y : C → S → ℕ) (κ : C → C → ℝ) (w : C → ℝ) (s : S) :
    sigmaMap y κ w s = ∑ c, ∑ c', κ c c' * w c * ((y c' s : ℝ) - y c s) := by
  simp only [sigmaMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, sigmaMatrix,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ =>
    mul_right_comm _ _ _

/-- **Mass action as a linear map on monomials.** For finitely many complexes and species,
the rate map takes the vector of concentration monomials to the mass-action vector field. -/
theorem massActionField_eq_sigmaMap (y : C → S → ℕ) (κ : C → C → ℝ) (x : S → ℝ) :
    massActionField y κ x = sigmaMap y κ (fun c => ∏ s, x s ^ y c s) :=
  funext fun s => (sigmaMap_apply y κ _ s).symm

omit [Fintype S] in
private theorem mem_ker_iff_ratios {y : C → S → ℕ} {κ : C → C → ℝ} {ι : Type*}
    (b : Module.Basis ι ℝ (LinearMap.ker (sigmaMap y κ))) {part : C → ι}
    (h31 : Condition31 y κ b part) (w : C → ℝ) :
    w ∈ LinearMap.ker (sigmaMap y κ) ↔
      ∀ i c c', part c = i → part c' = i →
        w c / (b i : C → ℝ) c = w c' / (b i : C → ℝ) c' := by
  classical
  have hsurj : Function.Surjective part := by
    intro i
    by_contra hi
    apply b.ne_zero i
    apply Subtype.ext
    funext c
    exact not_ne_iff.mp (fun hc => hi ⟨c, (h31 i c).mp hc⟩)
  let : Finite ι := Finite.of_surjective part hsurj
  let := Fintype.ofFinite ι
  have hsum (a : ι → ℝ) (c : C) :
      (↑(∑ i, a i • b i) : C → ℝ) c = a (part c) * (b (part c) : C → ℝ) c := by
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_single (part c)
    · intro i _ hi
      rw [not_ne_iff.mp (fun h => hi ((h31 i c).mp h).symm), mul_zero]
    · simp
  constructor
  · intro hw i c c' hc hc'
    let z : LinearMap.ker (sigmaMap y κ) := ⟨w, hw⟩
    have hw' (d : C) (hd : part d = i) : w d = b.repr z i * (b i : C → ℝ) d := by
      simpa only [b.sum_repr, hd, z] using hsum (b.repr z) d
    rw [hw' c hc, hw' c' hc', mul_div_cancel_right₀ _ ((h31 i c).mpr hc),
      mul_div_cancel_right₀ _ ((h31 i c').mpr hc')]
  · intro hrat
    let r := Function.surjInv hsurj
    have hr (i : ι) : part (r i) = i := Function.rightInverse_surjInv hsurj i
    let a : ι → ℝ := fun i => w (r i) / (b i : C → ℝ) (r i)
    have heq : (↑(∑ i, a i • b i) : C → ℝ) = w := by
      funext c
      rw [hsum]
      dsimp only [a]
      rw [← hrat (part c) c (r (part c)) rfl (hr (part c))]
      exact div_mul_cancel₀ _ ((h31 (part c) c).mpr rfl)
    rw [← heq]
    exact (∑ i, a i • b i).property

private theorem log_monomial_div {x : S → ℝ} (hx : ∀ s, 0 < x s) (p q : S → ℕ) :
    Real.log ((∏ s, x s ^ p s) / (∏ s, x s ^ q s)) =
      ∑ s, Real.log (x s) * ((p s : ℝ) - q s) := by
  have hp (u : S → ℕ) (s : S) : x s ^ u s ≠ 0 := (pow_pos (hx s) _).ne'
  rw [Real.log_div (Finset.prod_ne_zero_iff.mpr fun s _ => hp p s)
    (Finset.prod_ne_zero_iff.mpr fun s _ => hp q s),
    Real.log_prod (fun s _ => hp p s), Real.log_prod (fun s _ => hp q s)]
  simp only [Real.log_pow, mul_comm (Real.log _), sub_mul, Finset.sum_sub_distrib]

/-- **Existence of positive toric steady states** (Pérez Millán–Dickenstein–Shiu–Conradi 2012,
Theorem 3.8). For finitely many complexes (`[Fintype C]`) and species (`[Fintype S]`), complexes
`y`, nonnegative rate constants `κ`, and a partition `part` with a basis `b` of `ker Σ` satisfying
Condition 3.1, the mass-action system has a positive steady state if and only if Conditions 3.4
and 3.6 hold.

Source: M. Pérez Millán, A. Dickenstein, A. Shiu, C. Conradi, Bull. Math. Biol. 74 (2012)
1027–1065, Theorem 3.8. -/
theorem exists_pos_steadyState_iff (y : C → S → ℕ) {κ : C → C → ℝ}
    (hκ : ∀ c c', 0 ≤ κ c c') {ι : Type*} (b : Module.Basis ι ℝ (LinearMap.ker (sigmaMap y κ)))
    (part : C → ι) (h31 : Condition31 y κ b part) :
    (∃ x : S → ℝ, (∀ s, 0 < x s) ∧ massActionField y κ x = 0) ↔
      Condition34 b part ∧ Condition36 y b part := by
  -- The rate-sign hypothesis specifies the mass-action setting; the kernel argument is algebraic.
  have _ := hκ
  let w (x : S → ℝ) (c : C) : ℝ := ∏ s, x s ^ y c s
  have hwPos {x : S → ℝ} (hx : ∀ s, 0 < x s) (c : C) : 0 < w x c :=
    Finset.prod_pos fun s _ => pow_pos (hx s) _
  have hwLog {x : S → ℝ} (hx : ∀ s, 0 < x s) (c c' : C) :
      Real.log (w x c / w x c') = ∑ s, Real.log (x s) * ((y c s : ℝ) - y c' s) :=
    log_monomial_div hx (y c) (y c')
  have hrat {x : S → ℝ} (hx : ∀ s, 0 < x s) {i : ι} {c c' : C}
      (hc : part c = i) (hc' : part c' = i) :
      w x c / (b i : C → ℝ) c = w x c' / (b i : C → ℝ) c' ↔
        w x c / w x c' = (b i : C → ℝ) c / (b i : C → ℝ) c' := by
    rw [div_eq_div_iff ((h31 i c).mpr hc) ((h31 i c').mpr hc'),
      div_eq_div_iff (hwPos hx c').ne' ((h31 i c').mpr hc'), mul_comm (w x c')]
  constructor
  · rintro ⟨x, hx, hs⟩
    rw [massActionField_eq_sigmaMap, ← LinearMap.mem_ker] at hs
    have heq (i : ι) (c c' : C) (hc : part c = i) (hc' : part c' = i) :
        w x c / w x c' = (b i : C → ℝ) c / (b i : C → ℝ) c' :=
      (hrat hx hc hc').mp ((mem_ker_iff_ratios b h31 (w x)).mp hs i c c' hc hc')
    refine ⟨?_, ⟨fun s => Real.log (x s), ?_⟩⟩
    · intro i c c' hc hc'
      have hp := div_pos (hwPos hx c) (hwPos hx c')
      rw [heq i c c' hc hc'] at hp
      exact mul_pos_iff.mpr (div_pos_iff.mp hp)
    · intro i c c' hc hc'
      rw [← hwLog hx c c', heq i c c' hc hc']
  · rintro ⟨h34, v, hv⟩
    let x (s : S) := Real.exp (v s)
    have hx (s : S) : 0 < x s := Real.exp_pos _
    refine ⟨x, hx, ?_⟩
    rw [massActionField_eq_sigmaMap, ← LinearMap.mem_ker]
    apply (mem_ker_iff_ratios b h31 (w x)).mpr
    intro i c c' hc hc'
    apply (hrat hx hc hc').mpr
    apply Real.log_injOn_pos (div_pos (hwPos hx c) (hwPos hx c'))
      (div_pos_iff.mpr (mul_pos_iff.mp (h34 i c c' hc hc')))
    simpa only [hwLog hx, x, Real.log_exp] using hv i c c' hc hc'

/-- For finitely many species (`[Fintype S]`), `x` solves the binomial system (3.1):
`b^i_c x^{y_{c'}} = b^i_{c'} x^{y_c}` for all `c, c'` in the block of `i`, where
`x^{y_c} = ∏_{s : S} x_s ^ (y_c s)`. -/
def SolvesBinomials (y : C → S → ℕ) {M : Submodule ℝ (C → ℝ)} {ι : Type*}
    (b : Module.Basis ι ℝ M) (part : C → ι) (x : S → ℝ) : Prop :=
  ∀ i c c', part c = i → part c' = i →
    (b i : C → ℝ) c * ∏ s, x s ^ y c' s = (b i : C → ℝ) c' * ∏ s, x s ^ y c s

/-- **Monomial parametrization of the positive steady states** (Pérez Millán–Dickenstein–Shiu–
Conradi 2012, Theorem 3.11). For finitely many complexes (`[Fintype C]`) and species
(`[Fintype S]`), assume Conditions 3.1, 3.4 and 3.6, let `A : W → S → ℤ`, for a finite index set
`W` (`[Fintype W]`), have linearly independent rows (rank `w = card W`) and kernel equal to the
span of the differences `y_{c'} - y_c` for `c, c'` in a common block, and let `x̃` be a positive
steady state. Then a positive `x` solves the binomial system (3.1) if and only if
`x = (x̃_s ∏_{w : W} t_w ^ A_{ws})_s` for some positive `t : W → ℝ`, and this monomial map is
injective on positive `t`.

Source: M. Pérez Millán, A. Dickenstein, A. Shiu, C. Conradi, Bull. Math. Biol. 74 (2012)
1027–1065, Theorem 3.11. -/
theorem pos_solutions_eq_monomial_image (y : C → S → ℕ) {κ : C → C → ℝ}
    (hκ : ∀ c c', 0 ≤ κ c c') {ι : Type*} (b : Module.Basis ι ℝ (LinearMap.ker (sigmaMap y κ)))
    (part : C → ι) (h31 : Condition31 y κ b part) (h34 : Condition34 b part)
    (h36 : Condition36 y b part) {W : Type*} [Fintype W] (A : W → S → ℤ)
    (hA : LinearIndependent ℝ fun w s => (A w s : ℝ))
    (hker : ∀ v : S → ℝ, (∀ w, ∑ s, (A w s : ℝ) * v s = 0) ↔
      v ∈ Submodule.span ℝ {u | ∃ c c', part c = part c' ∧ u = fun s => (y c' s : ℝ) - y c s})
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) (hss : massActionField y κ x₀ = 0) :
    (∀ x : S → ℝ, (∀ s, 0 < x s) →
      (SolvesBinomials y b part x ↔
        ∃ t : W → ℝ, (∀ w, 0 < t w) ∧ x = fun s => x₀ s * ∏ w, t w ^ A w s)) ∧
    ∀ t t' : W → ℝ, (∀ w, 0 < t w) → (∀ w, 0 < t' w) →
      (fun s => x₀ s * ∏ w, t w ^ A w s) = (fun s => x₀ s * ∏ w, t' w ^ A w s) → t = t' := by
  classical
  have _ := hκ
  have _ := h34
  have _ := h36
  let mon (x : S → ℝ) (c : C) : ℝ := ∏ s, x s ^ y c s
  have hmonPos {x : S → ℝ} (hx : ∀ s, 0 < x s) (c : C) : 0 < mon x c :=
    Finset.prod_pos fun s _ => pow_pos (hx s) _
  -- Step 1: `x₀` solves the binomial system.
  have hss_ker : mon x₀ ∈ LinearMap.ker (sigmaMap y κ) := by
    rw [LinearMap.mem_ker, ← massActionField_eq_sigmaMap]
    exact hss
  have hbin_x₀ : ∀ i c c', part c = i → part c' = i →
      (b i : C → ℝ) c * mon x₀ c' = (b i : C → ℝ) c' * mon x₀ c := by
    intro i c c' hc hc'
    have hrat := (mem_ker_iff_ratios b h31 (mon x₀)).mp hss_ker i c c' hc hc'
    have hbc : (b i : C → ℝ) c ≠ 0 := (h31 i c).mpr hc
    have hbc' : (b i : C → ℝ) c' ≠ 0 := (h31 i c').mpr hc'
    have hmul := (div_eq_div_iff hbc hbc').mp hrat
    linarith
  -- Step 2: linear map `f : ℝ^S → ℝ^W` given by matrix `A`.
  let f : (S → ℝ) →ₗ[ℝ] (W → ℝ) :=
    { toFun := fun v w => ∑ s, (A w s : ℝ) * v s
      map_add' := fun v₁ v₂ => funext fun w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => funext fun w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring }
  have hmem_ker_f : ∀ v : S → ℝ, v ∈ LinearMap.ker f ↔
      v ∈ Submodule.span ℝ {u | ∃ c c', part c = part c' ∧ u = fun s => (y c' s : ℝ) - y c s} := by
    intro v
    rw [LinearMap.mem_ker, funext_iff]
    exact hker v
  -- Step 3: log of `∏ w, t w ^ A w s`.
  have hlog_param : ∀ {t : W → ℝ}, (∀ w, 0 < t w) → ∀ s : S,
      Real.log (∏ w, t w ^ A w s) = ∑ w, Real.log (t w) * (A w s : ℝ) := by
    intro t ht s
    have hne : ∀ w : W, t w ^ A w s ≠ 0 := fun w => (zpow_pos (ht w) _).ne'
    rw [Real.log_prod (fun w _ => hne w)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_zpow, mul_comm]
  constructor
  · intro x hx
    let z : S → ℝ := fun s => Real.log (x s / x₀ s)
    -- `SolvesBinomials y b part x` iff `z` annihilates all difference vectors `y c' - y c`.
    have hbin_iff_ortho : SolvesBinomials y b part x ↔
        ∀ c c', part c = part c' → ∑ s, z s * ((y c' s : ℝ) - y c s) = 0 := by
      constructor
      · intro hbin c c' hcc'
        set i := part c
        have hc : part c = i := rfl
        have hc' : part c' = i := hcc'.symm
        have hbc : (b i : C → ℝ) c ≠ 0 := (h31 i c).mpr hc
        have hbc' : (b i : C → ℝ) c' ≠ 0 := (h31 i c').mpr hc'
        have hx_eq : (b i : C → ℝ) c * mon x c' = (b i : C → ℝ) c' * mon x c :=
          hbin i c c' hc hc'
        have hx0_eq : (b i : C → ℝ) c * mon x₀ c' = (b i : C → ℝ) c' * mon x₀ c :=
          hbin_x₀ i c c' hc hc'
        have hratio : mon x c' / mon x c = mon x₀ c' / mon x₀ c := by
          have h1 : mon x c' / mon x c = (b i : C → ℝ) c' / (b i : C → ℝ) c :=
            (div_eq_div_iff (hmonPos hx c).ne' hbc).mpr (by linarith)
          have h2 : mon x₀ c' / mon x₀ c = (b i : C → ℝ) c' / (b i : C → ℝ) c :=
            (div_eq_div_iff (hmonPos hx₀ c).ne' hbc).mpr (by linarith)
          rw [h1, h2]
        have hlog_eq : Real.log (mon x c' / mon x c) = Real.log (mon x₀ c' / mon x₀ c) :=
          congrArg Real.log hratio
        rw [log_monomial_div hx, log_monomial_div hx₀] at hlog_eq
        have hsub : ∑ s, (Real.log (x s) - Real.log (x₀ s)) * ((y c' s : ℝ) - y c s) = 0 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          linarith
        refine Eq.trans ?_ hsub
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp [z]
        rw [Real.log_div (hx s).ne' (hx₀ s).ne']
      · intro hortho i c c' hc hc'
        have hbc : (b i : C → ℝ) c ≠ 0 := (h31 i c).mpr hc
        have hcc' : part c = part c' := by rw [hc, hc']
        have hsum0 := hortho c c' hcc'
        have hlog_eq : Real.log (mon x c' / mon x c) = Real.log (mon x₀ c' / mon x₀ c) := by
          rw [log_monomial_div hx, log_monomial_div hx₀]
          have hrew : ∑ s, z s * ((y c' s : ℝ) - y c s) =
              (∑ s, Real.log (x s) * ((y c' s : ℝ) - y c s)) -
                ∑ s, Real.log (x₀ s) * ((y c' s : ℝ) - y c s) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ => ?_
            dsimp [z]
            rw [Real.log_div (hx s).ne' (hx₀ s).ne']
            ring
          linarith
        have hratio : mon x c' / mon x c = mon x₀ c' / mon x₀ c :=
          Real.log_injOn_pos (div_pos (hmonPos hx c') (hmonPos hx c))
            (div_pos (hmonPos hx₀ c') (hmonPos hx₀ c)) hlog_eq
        have hx0_eq : (b i : C → ℝ) c * mon x₀ c' = (b i : C → ℝ) c' * mon x₀ c :=
          hbin_x₀ i c c' hc hc'
        have hratio_b : mon x c' / mon x c = (b i : C → ℝ) c' / (b i : C → ℝ) c := by
          rw [hratio]
          exact (div_eq_div_iff (hmonPos hx₀ c).ne' hbc).mpr (by linarith)
        have hcross := (div_eq_div_iff (hmonPos hx c).ne' hbc).mp hratio_b
        change (b i : C → ℝ) c * mon x c' = (b i : C → ℝ) c' * mon x c
        linarith
    rw [hbin_iff_ortho]
    constructor
    · intro hortho
      let φz : Module.Dual ℝ (S → ℝ) :=
        { toFun := fun v => ∑ s, z s * v s
          map_add' := fun v₁ v₂ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring }
      have hφ_ann : φz ∈ (LinearMap.ker f).dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        intro v hv
        rw [hmem_ker_f] at hv
        refine Submodule.span_induction ?_ (map_zero φz)
          (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
          (fun r _ _ h1 => by rw [map_smul, h1, smul_zero]) hv
        rintro _ ⟨c, c', hcc', rfl⟩
        exact hortho c c' hcc'
      rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker f] at hφ_ann
      obtain ⟨ψ, hψ⟩ := hφ_ann
      let u : W → ℝ := fun w => ψ (Pi.single w 1)
      let t : W → ℝ := fun w => Real.exp (u w)
      refine ⟨t, fun w => Real.exp_pos (u w), funext fun s => ?_⟩
      have hzs : z s = ∑ w, u w * (A w s : ℝ) := by
        have h1 : φz (Pi.single s 1) = z s := by
          simp [φz, Pi.single_apply]
        have h2 : f.dualMap ψ (Pi.single s 1) = ∑ w, u w * (A w s : ℝ) := by
          change ψ (f (Pi.single s 1)) = _
          have hfv : f (Pi.single s (1 : ℝ)) = ∑ w : W, (A w s : ℝ) • Pi.single w (1 : ℝ) := by
            ext w
            simp [f, Pi.single_apply]
          rw [hfv, map_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        rw [← h1, ← hψ, h2]
      have hprod_pos : 0 < ∏ w, t w ^ A w s :=
        Finset.prod_pos fun w _ => zpow_pos (Real.exp_pos _) _
      have hlog_eq : Real.log (x s / x₀ s) = Real.log (∏ w, t w ^ A w s) := by
        rw [hlog_param (fun w => Real.exp_pos (u w)) s]
        simpa only [z, t, Real.log_exp] using hzs
      have hdiv_eq : x s / x₀ s = ∏ w, t w ^ A w s :=
        Real.log_injOn_pos (div_pos (hx s) (hx₀ s)) hprod_pos hlog_eq
      rw [mul_comm]
      exact (div_eq_iff (hx₀ s).ne').mp hdiv_eq
    · rintro ⟨t, ht, rfl⟩ c c' hcc'
      have hdiff_mem : (fun s => (y c' s : ℝ) - y c s) ∈ LinearMap.ker f := by
        rw [hmem_ker_f]
        exact Submodule.subset_span ⟨c, c', hcc', rfl⟩
      have hAv : ∀ w, ∑ s, (A w s : ℝ) * ((y c' s : ℝ) - y c s) = 0 := by
        intro w
        exact congrFun (LinearMap.mem_ker.mp hdiff_mem) w
      have hzs : ∀ s, z s = ∑ w, Real.log (t w) * (A w s : ℝ) := by
        intro s
        dsimp [z]
        rw [mul_div_cancel_left₀ _ (hx₀ s).ne']
        exact hlog_param ht s
      simp_rw [hzs, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun w _ => ?_
      have : ∑ s, Real.log (t w) * (A w s : ℝ) * ((y c' s : ℝ) - y c s) =
          Real.log (t w) * ∑ s, (A w s : ℝ) * ((y c' s : ℝ) - y c s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [this, hAv w, mul_zero]
  · intro t t' ht ht' heq
    let d : W → ℝ := fun w => Real.log (t w) - Real.log (t' w)
    have hlin : ∑ w : W, d w • (fun s => (A w s : ℝ)) = 0 := by
      funext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hs := congrFun heq s
      have hprod_eq : ∏ w, t w ^ A w s = ∏ w, t' w ^ A w s :=
        mul_left_cancel₀ (hx₀ s).ne' hs
      have hlog_eq := congrArg Real.log hprod_eq
      rw [hlog_param ht s, hlog_param ht' s] at hlog_eq
      simp only [d, sub_mul, Finset.sum_sub_distrib]
      linarith
    have hd0 : ∀ w : W, d w = 0 := Fintype.linearIndependent_iff.mp hA d hlin
    funext w
    have hlog_w : Real.log (t w) = Real.log (t' w) := sub_eq_zero.mp (hd0 w)
    exact Real.log_injOn_pos (ht w) (ht' w) hlog_w

end WantedExt.Biology.Biophysics.ToricSteadyStatesWanted
