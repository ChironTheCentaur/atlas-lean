/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# At most `2n - 1` positive steady states in the `n`-site futile cycle

This file proves **Theorem 3** of L. Wang and E. D. Sontag, *"On the number of steady states in a
multiple futile cycle"*, J. Math. Biol. 57 (2008) 29–52: for every `n ≥ 1`, every choice of `6n`
positive mass-action rate constants, and every triple of positive conserved totals
`(Etot, Ftot, Stot)`, the `n`-site sequential distributive phosphorylation–dephosphorylation
cycle has at most `2n - 1` positive steady states.

## Proof outline

At any positive steady state `(s, c, d, e, f)`, setting `u = e / f > 0` and using steady-state
flux balance `kcat_j c_j = lcat_j d_j` expresses every concentration in terms of `(u, s₀, f)`:
`s_i = Γ_i s₀ u^i`, `c_j = q_j (s₀ e) u^j`, `d_j = r_j (s₀ e) u^j`. Eliminating `s₀` and `f`
from the three conservation laws yields a univariate polynomial `Φ(u)` of exact degree `2n + 1`
with positive leading coefficient and `Φ(0) > 0`, where `D(u) = u R(u) - Q(u)` and
`Nf(u) = Etot R(u) - Ftot Q(u)` satisfy `w D(u) = Ftot u - Etot` and `f D(u) = Nf(u)`.

At `u_* = Etot / Ftot`, `Nf(u_*) = Ftot D(u_*)`, and at every positive root of `D` (resp. `Nf`),
`Φ ≤ 0` (resp. `Φ ≥ 0`):
- When `D(u_*) ≠ 0`, `Φ` has a negative root `r_- < 0` (since `2n + 1` is odd) and a positive root
  `r_bad > 0` in the forbidden region `D(r_bad) Nf(r_bad) < 0` (by IVT between an extremal root of
  `D` and the adjacent root of `Nf` or `0`/`+∞`), leaving at most `(2n + 1) - 2 = 2n - 1` valid
  positive steady states.
- When `D(u_*) = 0`, `(X - C u_*)^2` divides `Φ`, leaving a quotient `Ψ` of odd degree `2n - 1`
  with at least one negative root (at most `2n - 2` steady states with `u ≠ u_*`), plus at most
  one steady state at `u = u_*` by strict monotonicity in `s₀`, for a total of at most `2n - 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Biophysics.FutileCycleSteadyStates

open Polynomial

/-- A state of the `n`-site futile cycle: substrate forms `s i = [S_i]` (`i ≤ n`), complexes
`c j = [ES_j]` and `d j = [FS_{j+1}]` (`j < n`), and free enzymes `e = [E]`, `f = [F]`. -/
@[ext]
structure State (n : ℕ) where
  /-- The substrate forms `S_0, …, S_n`. -/
  s : Fin (n + 1) → ℝ
  /-- The kinase–substrate complexes `ES_0, …, ES_{n-1}`. -/
  c : Fin n → ℝ
  /-- The phosphatase–substrate complexes `FS_1, …, FS_n` (index `j` holds `FS_{j+1}`). -/
  d : Fin n → ℝ
  /-- The free kinase `E`. -/
  e : ℝ
  /-- The free phosphatase `F`. -/
  f : ℝ

/-- The `6n` rate constants, indexed by `j < n`: `kon_j`, `koff_j` and `kcat_j` for
`S_j + E → ES_j`, `ES_j → S_j + E` and `ES_j → S_{j+1} + E`, and `lon_j`, `loff_j` and `lcat_j`
for `S_{j+1} + F → FS_{j+1}`, `FS_{j+1} → S_{j+1} + F` and `FS_{j+1} → S_j + F`. -/
structure Rates (n : ℕ) where
  /-- Binding `S_j + E → ES_j`. -/
  kon : Fin n → ℝ
  /-- Unbinding `ES_j → S_j + E`. -/
  koff : Fin n → ℝ
  /-- Catalysis `ES_j → S_{j+1} + E`. -/
  kcat : Fin n → ℝ
  /-- Binding `S_{j+1} + F → FS_{j+1}`. -/
  lon : Fin n → ℝ
  /-- Unbinding `FS_{j+1} → S_{j+1} + F`. -/
  loff : Fin n → ℝ
  /-- Catalysis `FS_{j+1} → S_j + F`. -/
  lcat : Fin n → ℝ

namespace State

variable {n : ℕ} (κ : Rates n) (x : State n)

/-- The mass-action rate of change of `S_i`. -/
noncomputable def ds (i : Fin (n + 1)) : ℝ :=
  (∑ j : Fin n, if j.castSucc = i then
      -(κ.kon j * x.s i * x.e) + κ.koff j * x.c j + κ.lcat j * x.d j else 0) +
    ∑ j : Fin n, if j.succ = i then
      κ.kcat j * x.c j - κ.lon j * x.s i * x.f + κ.loff j * x.d j else 0

/-- The mass-action rate of change of `ES_j`: `kon_j s_j e - (koff_j + kcat_j) c_j`. -/
noncomputable def dc (j : Fin n) : ℝ :=
  κ.kon j * x.s j.castSucc * x.e - (κ.koff j + κ.kcat j) * x.c j

/-- The mass-action rate of change of `FS_{j+1}`: `lon_j s_{j+1} f - (loff_j + lcat_j) d_j`. -/
noncomputable def dd (j : Fin n) : ℝ :=
  κ.lon j * x.s j.succ * x.f - (κ.loff j + κ.lcat j) * x.d j

/-- The mass-action rate of change of `E`. -/
noncomputable def de : ℝ :=
  ∑ j, (-(κ.kon j * x.s j.castSucc * x.e) + (κ.koff j + κ.kcat j) * x.c j)

/-- The mass-action rate of change of `F`. -/
noncomputable def df : ℝ :=
  ∑ j, (-(κ.lon j * x.s j.succ * x.f) + (κ.loff j + κ.lcat j) * x.d j)

/-- All concentrations are positive. -/
def IsPositive : Prop :=
  (∀ i, 0 < x.s i) ∧ (∀ j, 0 < x.c j) ∧ (∀ j, 0 < x.d j) ∧ 0 < x.e ∧ 0 < x.f

/-- The mass-action vector field vanishes. -/
def IsSteady : Prop :=
  (∀ i, x.ds κ i = 0) ∧ (∀ j, x.dc κ j = 0) ∧ (∀ j, x.dd κ j = 0) ∧ x.de κ = 0 ∧ x.df κ = 0

/-- The conserved totals equal `(Etot, Ftot, Stot)`. -/
def HasTotals (Etot Ftot Stot : ℝ) : Prop :=
  x.e + ∑ j, x.c j = Etot ∧ x.f + ∑ j, x.d j = Ftot ∧
    ∑ i, x.s i + ∑ j, x.c j + ∑ j, x.d j = Stot

end State

/-- The positive steady states with totals `(Etot, Ftot, Stot)`. -/
def positiveSteadyStates {n : ℕ} (κ : Rates n) (Etot Ftot Stot : ℝ) : Set (State n) :=
  {x | x.IsPositive ∧ x.IsSteady κ ∧ x.HasTotals Etot Ftot Stot}

section ProofHelpers

variable {n : ℕ} (κ : Rates n)

private noncomputable def alphaC (j : Fin n) : ℝ :=
  κ.kon j / (κ.koff j + κ.kcat j)

private noncomputable def betaC (j : Fin n) : ℝ :=
  κ.lon j / (κ.loff j + κ.lcat j)

private noncomputable def gammaStep (j : Fin n) : ℝ :=
  (κ.kcat j * alphaC κ j) / (κ.lcat j * betaC κ j)

private noncomputable def gammaNat : ℕ → ℝ
  | 0 => 1
  | k + 1 => if hk : k < n then gammaNat k * gammaStep κ ⟨k, hk⟩ else 1

private noncomputable def gammaC (i : Fin (n + 1)) : ℝ :=
  gammaNat κ i.1

private noncomputable def qCoeff (j : Fin n) : ℝ :=
  alphaC κ j * gammaC κ j.castSucc

private noncomputable def rCoeff (j : Fin n) : ℝ :=
  betaC κ j * gammaC κ j.succ

private noncomputable def polyP : ℝ[X] :=
  ∑ i : Fin (n + 1), C (gammaC κ i) * X ^ i.1

private noncomputable def polyQ : ℝ[X] :=
  ∑ j : Fin n, C (qCoeff κ j) * X ^ j.1

private noncomputable def polyR : ℝ[X] :=
  ∑ j : Fin n, C (rCoeff κ j) * X ^ j.1

private noncomputable def polyD : ℝ[X] :=
  X * polyR κ - polyQ κ

private noncomputable def polyNf (Etot Ftot : ℝ) : ℝ[X] :=
  C Etot * polyR κ - C Ftot * polyQ κ

private noncomputable def polyPhi (Etot Ftot Stot : ℝ) : ℝ[X] :=
  (C Ftot * X - C Etot) * polyP κ * polyD κ +
    X * (C Ftot * X - C Etot) * (polyQ κ + polyR κ) * polyNf κ Etot Ftot -
    C Stot * X * polyNf κ Etot Ftot * polyD κ

private lemma alphaC_pos (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j)
    (hkcat : ∀ j, 0 < κ.kcat j) (j : Fin n) : 0 < alphaC κ j :=
  div_pos (hkon j) (add_pos (hkoff j) (hkcat j))

private lemma betaC_pos (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j)
    (hlcat : ∀ j, 0 < κ.lcat j) (j : Fin n) : 0 < betaC κ j :=
  div_pos (hlon j) (add_pos (hloff j) (hlcat j))

private lemma gammaStep_pos (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j)
    (hkcat : ∀ j, 0 < κ.kcat j) (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j)
    (hlcat : ∀ j, 0 < κ.lcat j) (j : Fin n) : 0 < gammaStep κ j :=
  div_pos (mul_pos (hkcat j) (alphaC_pos κ hkon hkoff hkcat j))
    (mul_pos (hlcat j) (betaC_pos κ hlon hloff hlcat j))

private lemma gammaC_zero : gammaC κ 0 = 1 := rfl

private lemma gammaC_succ (j : Fin n) :
    gammaC κ j.succ = gammaC κ j.castSucc * gammaStep κ j := by
  simp [gammaC, gammaNat, j.2]

private lemma gammaC_pos (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j)
    (hkcat : ∀ j, 0 < κ.kcat j) (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j)
    (hlcat : ∀ j, 0 < κ.lcat j) (i : Fin (n + 1)) : 0 < gammaC κ i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact zero_lt_one
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_lt_succ hk
    have hprev := ih (Nat.lt_succ_of_lt hkn)
    have hstep := gammaStep_pos κ hkon hkoff hkcat hlon hloff hlcat ⟨k, hkn⟩
    have heq : gammaC κ ⟨k + 1, hk⟩ = gammaC κ ⟨k, Nat.lt_succ_of_lt hkn⟩ *
        gammaStep κ ⟨k, hkn⟩ := gammaC_succ κ ⟨k, hkn⟩
    rw [heq]
    exact mul_pos hprev hstep

private lemma qCoeff_pos (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j)
    (hkcat : ∀ j, 0 < κ.kcat j) (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j)
    (hlcat : ∀ j, 0 < κ.lcat j) (j : Fin n) : 0 < qCoeff κ j :=
  mul_pos (alphaC_pos κ hkon hkoff hkcat j)
    (gammaC_pos κ hkon hkoff hkcat hlon hloff hlcat j.castSucc)

private lemma rCoeff_pos (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j)
    (hkcat : ∀ j, 0 < κ.kcat j) (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j)
    (hlcat : ∀ j, 0 < κ.lcat j) (j : Fin n) : 0 < rCoeff κ j :=
  mul_pos (betaC_pos κ hlon hloff hlcat j)
    (gammaC_pos κ hkon hkoff hkcat hlon hloff hlcat j.succ)

-- Coefficient, degree, and positivity lemmas for `polyP`, `polyQ`, `polyR`, `polyD`, `polyPhi`.

private lemma eval_sum_fin {m : ℕ} (p : Fin m → ℝ[X]) (u : ℝ) :
    (∑ i : Fin m, p i).eval u = ∑ i : Fin m, (p i).eval u :=
  map_sum (evalRingHom u) p Finset.univ

private lemma coeff_fin_poly {m : ℕ} (a : Fin m → ℝ) (k : ℕ) :
    (∑ i : Fin m, C (a i) * X ^ i.1).coeff k = if hk : k < m then a ⟨k, hk⟩ else 0 := by
  have hsum : (∑ i : Fin m, C (a i) * X ^ i.1).coeff k =
      ∑ i : Fin m, (C (a i) * X ^ i.1).coeff k := by
    simp
  rw [hsum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi
      have hne : k ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : k ≠ i.1 := fun h ↦ hk (h ▸ i.2)
    simp [hne]

private lemma natDegree_fin_poly_of_pos {m : ℕ} (hm : 1 ≤ m) {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) :
    (∑ i : Fin m, C (a i) * X ^ i.1).natDegree = m - 1 := by
  set p := ∑ i : Fin m, C (a i) * X ^ i.1
  have hle : p.natDegree ≤ m - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_fin_poly]
    have hnot : ¬ k < m := by omega
    simp [hnot]
  have hge : m - 1 ≤ p.natDegree := by
    refine le_natDegree_of_ne_zero ?_
    rw [coeff_fin_poly]
    have hlt : m - 1 < m := by omega
    simp [hlt, (ha ⟨m - 1, hlt⟩).ne']
  omega

private lemma leadingCoeff_fin_poly_of_pos {m : ℕ} (hm : 1 ≤ m) {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) :
    (∑ i : Fin m, C (a i) * X ^ i.1).leadingCoeff = a ⟨m - 1, by omega⟩ := by
  rw [leadingCoeff, natDegree_fin_poly_of_pos hm ha, coeff_fin_poly]
  have hlt : m - 1 < m := by omega
  simp [hlt]

private lemma eval_fin_poly_pos {m : ℕ} (hm : 1 ≤ m) {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) {u : ℝ} (hu : 0 ≤ u) :
    0 < (∑ i : Fin m, C (a i) * X ^ i.1).eval u := by
  rw [eval_sum_fin]
  have h0 : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨⟨0, hm⟩, h0, ?_⟩
  · simp only [eval_mul, eval_C, eval_pow, eval_X]
    exact mul_nonneg (ha i).le (pow_nonneg hu _)
  · simp only [pow_zero, mul_one, eval_C]
    exact ha ⟨0, hm⟩

private lemma polyP_eval_pos (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j)
    (hkcat : ∀ j, 0 < κ.kcat j) (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j)
    (hlcat : ∀ j, 0 < κ.lcat j) {u : ℝ} (hu : 0 ≤ u) : 0 < (polyP κ).eval u :=
  eval_fin_poly_pos (Nat.succ_pos n) (gammaC_pos κ hkon hkoff hkcat hlon hloff hlcat) hu

private lemma polyQ_eval_pos (hn : 1 ≤ n) (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j)
    (hkcat : ∀ j, 0 < κ.kcat j) (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j)
    (hlcat : ∀ j, 0 < κ.lcat j) {u : ℝ} (hu : 0 ≤ u) : 0 < (polyQ κ).eval u :=
  eval_fin_poly_pos hn (qCoeff_pos κ hkon hkoff hkcat hlon hloff hlcat) hu

private lemma polyR_eval_pos (hn : 1 ≤ n) (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j)
    (hkcat : ∀ j, 0 < κ.kcat j) (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j)
    (hlcat : ∀ j, 0 < κ.lcat j) {u : ℝ} (hu : 0 ≤ u) : 0 < (polyR κ).eval u :=
  eval_fin_poly_pos hn (rCoeff_pos κ hkon hkoff hkcat hlon hloff hlcat) hu

private lemma polyD_natDegree_and_lc (hn : 1 ≤ n)
    (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j) :
    (polyD κ).natDegree = n ∧ 0 < (polyD κ).leadingCoeff := by
  have hQdeg : (polyQ κ).natDegree = n - 1 :=
    natDegree_fin_poly_of_pos hn (qCoeff_pos κ hkon hkoff hkcat hlon hloff hlcat)
  have hRdeg : (polyR κ).natDegree = n - 1 :=
    natDegree_fin_poly_of_pos hn (rCoeff_pos κ hkon hkoff hkcat hlon hloff hlcat)
  have hRlc : 0 < (polyR κ).leadingCoeff := by
    rw [polyR, leadingCoeff_fin_poly_of_pos hn (rCoeff_pos κ hkon hkoff hkcat hlon hloff hlcat)]
    exact rCoeff_pos κ hkon hkoff hkcat hlon hloff hlcat _
  have hRne : polyR κ ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hRlc; linarith
  have hXRdeg : (X * polyR κ).natDegree = n := by
    rw [natDegree_X_mul hRne, hRdeg]; omega
  have hlt : (polyQ κ).degree < (X * polyR κ).degree := by
    have hXRne : X * polyR κ ≠ 0 := mul_ne_zero X_ne_zero hRne
    rw [degree_eq_natDegree hXRne, hXRdeg]
    exact lt_of_le_of_lt degree_le_natDegree (by rw [hQdeg]; exact_mod_cast (by omega : n - 1 < n))
  refine ⟨?_, ?_⟩
  · unfold polyD
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by simpa [degree_neg] using hlt),
      hXRdeg]
  · unfold polyD
    rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt' (by simpa [degree_neg] using hlt),
      leadingCoeff_mul, leadingCoeff_X, one_mul]
    exact hRlc

private lemma polyPhi_natDegree_and_lc (hn : 1 ≤ n)
    (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j)
    {Etot Ftot Stot : ℝ} (hF : 0 < Ftot) :
    (polyPhi κ Etot Ftot Stot).natDegree = 2 * n + 1 ∧
      0 < (polyPhi κ Etot Ftot Stot).leadingCoeff := by
  have hPdeg : (polyP κ).natDegree = n := by
    have := natDegree_fin_poly_of_pos (Nat.succ_pos n)
      (gammaC_pos κ hkon hkoff hkcat hlon hloff hlcat)
    simpa [polyP] using this
  have hPlc : 0 < (polyP κ).leadingCoeff := by
    rw [polyP, leadingCoeff_fin_poly_of_pos (Nat.succ_pos n)
      (gammaC_pos κ hkon hkoff hkcat hlon hloff hlcat)]
    exact gammaC_pos κ hkon hkoff hkcat hlon hloff hlcat _
  have hPne : polyP κ ≠ 0 := fun h ↦ by rw [h, leadingCoeff_zero] at hPlc; linarith
  obtain ⟨hDdeg, hDlc⟩ := polyD_natDegree_and_lc κ hn hkon hkoff hkcat hlon hloff hlcat
  have hDne : polyD κ ≠ 0 := fun h ↦ by rw [h, leadingCoeff_zero] at hDlc; linarith
  have hQdeg : (polyQ κ).natDegree = n - 1 :=
    natDegree_fin_poly_of_pos hn (qCoeff_pos κ hkon hkoff hkcat hlon hloff hlcat)
  have hRdeg : (polyR κ).natDegree = n - 1 :=
    natDegree_fin_poly_of_pos hn (rCoeff_pos κ hkon hkoff hkcat hlon hloff hlcat)
  have hLdeg : (C Ftot * X - C Etot).natDegree = 1 := by
    rw [sub_eq_add_neg, ← C_neg]
    have hlt : (C (-Etot)).degree < (C Ftot * X).degree := by
      have hne : C Ftot * X ≠ 0 := mul_ne_zero (C_ne_zero.mpr hF.ne') X_ne_zero
      rw [degree_eq_natDegree hne, natDegree_C_mul_X _ hF.ne']
      exact lt_of_le_of_lt degree_C_le (by norm_num)
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_C_mul_X _ hF.ne']
  have hLlc : (C Ftot * X - C Etot).leadingCoeff = Ftot := by
    rw [sub_eq_add_neg, ← C_neg]
    have hlt : (C (-Etot)).degree < (C Ftot * X).degree := by
      have hne : C Ftot * X ≠ 0 := mul_ne_zero (C_ne_zero.mpr hF.ne') X_ne_zero
      rw [degree_eq_natDegree hne, natDegree_C_mul_X _ hF.ne']
      exact lt_of_le_of_lt degree_C_le (by norm_num)
    rw [leadingCoeff_add_of_degree_lt' hlt, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X,
      mul_one]
  have hLne : C Ftot * X - C Etot ≠ 0 := fun h ↦ by rw [h, leadingCoeff_zero] at hLlc; linarith
  set T1 := (C Ftot * X - C Etot) * polyP κ * polyD κ
  set T2 := X * (C Ftot * X - C Etot) * (polyQ κ + polyR κ) * polyNf κ Etot Ftot
  set T3 := C Stot * X * polyNf κ Etot Ftot * polyD κ
  have hT1ne : T1 ≠ 0 := mul_ne_zero (mul_ne_zero hLne hPne) hDne
  have hT1deg : T1.natDegree = 2 * n + 1 := by
    rw [natDegree_mul (mul_ne_zero hLne hPne) hDne, natDegree_mul hLne hPne, hLdeg, hPdeg, hDdeg]
    omega
  have hT1lc : 0 < T1.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_mul, hLlc]
    exact mul_pos (mul_pos hF hPlc) hDlc
  have hNf_le : (polyNf κ Etot Ftot).natDegree ≤ n - 1 := by
    unfold polyNf
    calc (C Etot * polyR κ - C Ftot * polyQ κ).natDegree
        ≤ max (C Etot * polyR κ).natDegree (C Ftot * polyQ κ).natDegree := natDegree_sub_le _ _
      _ ≤ max (polyR κ).natDegree (polyQ κ).natDegree :=
        max_le_max (natDegree_C_mul_le Etot (polyR κ)) (natDegree_C_mul_le Ftot (polyQ κ))
      _ = n - 1 := by rw [hRdeg, hQdeg, max_self]
  have hQR_le : (polyQ κ + polyR κ).natDegree ≤ n - 1 := by
    calc (polyQ κ + polyR κ).natDegree
        ≤ max (polyQ κ).natDegree (polyR κ).natDegree := natDegree_add_le _ _
      _ = n - 1 := by rw [hQdeg, hRdeg, max_self]
  have hT2_le : T2.natDegree ≤ 2 * n := by
    calc T2.natDegree
        ≤ (X * (C Ftot * X - C Etot) * (polyQ κ + polyR κ)).natDegree +
            (polyNf κ Etot Ftot).natDegree := natDegree_mul_le
      _ ≤ (X * (C Ftot * X - C Etot)).natDegree + (polyQ κ + polyR κ).natDegree +
            (polyNf κ Etot Ftot).natDegree := by gcongr; exact natDegree_mul_le
      _ ≤ (X.natDegree + (C Ftot * X - C Etot).natDegree) + (polyQ κ + polyR κ).natDegree +
            (polyNf κ Etot Ftot).natDegree := by gcongr; exact natDegree_mul_le
      _ ≤ (1 + 1) + (n - 1) + (n - 1) := by rw [natDegree_X, hLdeg]; omega
      _ = 2 * n := by omega
  have hT3_le : T3.natDegree ≤ 2 * n := by
    calc T3.natDegree
        ≤ (C Stot * X * polyNf κ Etot Ftot).natDegree + (polyD κ).natDegree := natDegree_mul_le
      _ ≤ (C Stot * X).natDegree + (polyNf κ Etot Ftot).natDegree + (polyD κ).natDegree := by
        gcongr; exact natDegree_mul_le
      _ ≤ 1 + (n - 1) + n := by
        have hCX : (C Stot * X).natDegree ≤ 1 := by
          calc (C Stot * X).natDegree ≤ X.natDegree := natDegree_C_mul_le Stot X
            _ = 1 := natDegree_X
        omega
      _ = 2 * n := by omega
  have hrest_lt : (T2 - T3).degree < T1.degree := by
    rw [degree_eq_natDegree hT1ne, hT1deg]
    have hle : (T2 - T3).natDegree ≤ 2 * n := (natDegree_sub_le T2 T3).trans (max_le hT2_le hT3_le)
    exact lt_of_le_of_lt degree_le_natDegree
      (by exact_mod_cast (by omega : (T2 - T3).natDegree < 2 * n + 1))
  have hPhi_eq : polyPhi κ Etot Ftot Stot = T1 + (T2 - T3) := by
    unfold polyPhi; ring
  rw [hPhi_eq]
  refine ⟨?_, ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt hrest_lt, hT1deg]
  · rw [leadingCoeff_add_of_degree_lt' hrest_lt]; exact hT1lc

private lemma polyPhi_eval_zero (hn : 1 ≤ n)
    (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j)
    {Etot Ftot Stot : ℝ} (hE : 0 < Etot) :
    0 < (polyPhi κ Etot Ftot Stot).eval 0 := by
  have hP0 : (polyP κ).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, polyP, coeff_fin_poly]
    simp [gammaC_zero]
  have hQ0 : 0 < (polyQ κ).eval 0 :=
    polyQ_eval_pos κ hn hkon hkoff hkcat hlon hloff hlcat le_rfl
  have hD0 : (polyD κ).eval 0 = -(polyQ κ).eval 0 := by
    simp [polyD]
  have hval : (polyPhi κ Etot Ftot Stot).eval 0 = Etot * (polyQ κ).eval 0 := by
    simp [polyPhi, hP0, hD0]
  rw [hval]
  exact mul_pos hE hQ0

-- Steady-state algebraic elimination.

private lemma steady_state_equations {Etot Ftot Stot : ℝ} {x : State n}
    (hx : x ∈ positiveSteadyStates κ Etot Ftot Stot)
    (_hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j) :
    let u := x.e / x.f
    let w := x.s 0 * x.e
    (∀ j, x.c j = alphaC κ j * x.s j.castSucc * x.e) ∧
    (∀ j, x.d j = betaC κ j * x.s j.succ * x.f) ∧
    (∀ i, x.s i = gammaC κ i * x.s 0 * u ^ i.1) ∧
    w * (polyD κ).eval u = Ftot * u - Etot ∧
    x.f * (polyD κ).eval u = (polyNf κ Etot Ftot).eval u ∧
    x.s 0 * (polyP κ).eval u + w * ((polyQ κ).eval u + (polyR κ).eval u) = Stot ∧
    (polyPhi κ Etot Ftot Stot).eval u = 0 := by
  rcases hx with ⟨⟨hs_pos, hc_pos, hd_pos, he_pos, hf_pos⟩,
    ⟨hds, hdc, hdd, -, -⟩, ⟨hEtot, hFtot, hStot⟩⟩
  intro u w
  have hc_eq : ∀ j, x.c j = alphaC κ j * x.s j.castSucc * x.e := by
    intro j
    have h0 := hdc j
    unfold State.dc at h0
    have hden : κ.koff j + κ.kcat j ≠ 0 := (add_pos (hkoff j) (hkcat j)).ne'
    unfold alphaC
    field_simp [hden]
    linarith
  have hd_eq : ∀ j, x.d j = betaC κ j * x.s j.succ * x.f := by
    intro j
    have h0 := hdd j
    unfold State.dd at h0
    have hden : κ.loff j + κ.lcat j ≠ 0 := (add_pos (hloff j) (hlcat j)).ne'
    unfold betaC
    field_simp [hden]
    linarith
  have hflux : ∀ (k : ℕ) (hk : k < n),
      κ.kcat ⟨k, hk⟩ * x.c ⟨k, hk⟩ = κ.lcat ⟨k, hk⟩ * x.d ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := hds ⟨0, Nat.lt_succ_of_lt hk⟩
      unfold State.ds at h0
      have hsum1 : (∑ j : Fin n, if j.castSucc = ⟨0, Nat.lt_succ_of_lt hk⟩ then
          -(κ.kon j * x.s ⟨0, Nat.lt_succ_of_lt hk⟩ * x.e) + κ.koff j * x.c j +
            κ.lcat j * x.d j else 0) =
          -(κ.kon ⟨0, hk⟩ * x.s (⟨0, hk⟩ : Fin n).castSucc * x.e) +
            κ.koff ⟨0, hk⟩ * x.c ⟨0, hk⟩ + κ.lcat ⟨0, hk⟩ * x.d ⟨0, hk⟩ := by
        rw [Finset.sum_eq_single ⟨0, hk⟩]
        · simp
        · intro j _ hj
          have hne : j.castSucc ≠ ⟨0, Nat.lt_succ_of_lt hk⟩ := fun h ↦
            hj (Fin.ext (by simpa using congrArg Fin.val h))
          simp only [hne, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hsum2 : (∑ j : Fin n, if j.succ = ⟨0, Nat.lt_succ_of_lt hk⟩ then
          κ.kcat j * x.c j - κ.lon j * x.s ⟨0, Nat.lt_succ_of_lt hk⟩ * x.f +
            κ.loff j * x.d j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : j.succ ≠ ⟨0, Nat.lt_succ_of_lt hk⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        simp only [hne, ↓reduceIte]
      rw [hsum1, hsum2, add_zero] at h0
      have hdc0 := hdc ⟨0, hk⟩
      unfold State.dc at hdc0
      linarith
    | succ m ih =>
      intro hk
      have hm : m < n := Nat.lt_of_succ_lt hk
      have hprev := ih hm
      have h0 := hds ⟨m + 1, Nat.lt_succ_of_lt hk⟩
      unfold State.ds at h0
      have hsum1 : (∑ j : Fin n, if j.castSucc = ⟨m + 1, Nat.lt_succ_of_lt hk⟩ then
          -(κ.kon j * x.s ⟨m + 1, Nat.lt_succ_of_lt hk⟩ * x.e) + κ.koff j * x.c j +
            κ.lcat j * x.d j else 0) =
          -(κ.kon ⟨m + 1, hk⟩ * x.s (⟨m + 1, hk⟩ : Fin n).castSucc * x.e) +
            κ.koff ⟨m + 1, hk⟩ * x.c ⟨m + 1, hk⟩ + κ.lcat ⟨m + 1, hk⟩ * x.d ⟨m + 1, hk⟩ := by
        rw [Finset.sum_eq_single ⟨m + 1, hk⟩]
        · simp
        · intro j _ hj
          have hne : j.castSucc ≠ ⟨m + 1, Nat.lt_succ_of_lt hk⟩ := fun h ↦
            hj (Fin.ext (by simpa using congrArg Fin.val h))
          simp only [hne, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hsum2 : (∑ j : Fin n, if j.succ = ⟨m + 1, Nat.lt_succ_of_lt hk⟩ then
          κ.kcat j * x.c j - κ.lon j * x.s ⟨m + 1, Nat.lt_succ_of_lt hk⟩ * x.f +
            κ.loff j * x.d j else 0) =
          κ.kcat ⟨m, hm⟩ * x.c ⟨m, hm⟩ -
            κ.lon ⟨m, hm⟩ * x.s (⟨m, hm⟩ : Fin n).succ * x.f +
            κ.loff ⟨m, hm⟩ * x.d ⟨m, hm⟩ := by
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro j _ hj
          have hne : j.succ ≠ ⟨m + 1, Nat.lt_succ_of_lt hk⟩ := fun h ↦ by
            have := congrArg Fin.val h; exact hj (Fin.ext (by simpa using this))
          simp only [hne, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum1, hsum2] at h0
      have hdc1 := hdc ⟨m + 1, hk⟩
      have hdd0 := hdd ⟨m, hm⟩
      unfold State.dc at hdc1
      unfold State.dd at hdd0
      linarith
  have hs_eq : ∀ i : Fin (n + 1), x.s i = gammaC κ i * x.s 0 * u ^ i.1 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => simp [gammaC_zero]
    | succ m ih =>
      have hm : m < n := Nat.lt_of_succ_lt_succ hk
      have hprev := ih (Nat.lt_succ_of_lt hm)
      have hf1 := hflux m hm
      rw [hc_eq ⟨m, hm⟩, hd_eq ⟨m, hm⟩] at hf1
      have hden1 : κ.lcat ⟨m, hm⟩ ≠ 0 := (hlcat ⟨m, hm⟩).ne'
      have hden2 : betaC κ ⟨m, hm⟩ ≠ 0 := (betaC_pos κ hlon hloff hlcat ⟨m, hm⟩).ne'
      have hden3 : x.f ≠ 0 := hf_pos.ne'
      have hstep : x.s (⟨m, hm⟩ : Fin n).succ =
          gammaStep κ ⟨m, hm⟩ * x.s (⟨m, hm⟩ : Fin n).castSucc * u := by
        unfold gammaStep
        change x.s (⟨m, hm⟩ : Fin n).succ =
          κ.kcat ⟨m, hm⟩ * alphaC κ ⟨m, hm⟩ / (κ.lcat ⟨m, hm⟩ * betaC κ ⟨m, hm⟩) *
            x.s (⟨m, hm⟩ : Fin n).castSucc * (x.e / x.f)
        field_simp [hden1, hden2, hden3]
        linarith
      have hcast : (⟨m + 1, hk⟩ : Fin (n + 1)) = (⟨m, hm⟩ : Fin n).succ := rfl
      rw [hcast, hstep, gammaC_succ]
      change gammaStep κ ⟨m, hm⟩ * x.s ⟨m, Nat.lt_succ_of_lt hm⟩ * u =
        gammaC κ ⟨m, Nat.lt_succ_of_lt hm⟩ * gammaStep κ ⟨m, hm⟩ * x.s 0 * u ^ (m + 1)
      rw [hprev, pow_succ]
      ring
  have hsum_s : ∑ i : Fin (n + 1), x.s i = x.s 0 * (polyP κ).eval u := by
    rw [polyP, eval_sum_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hs_eq i]; simp [eval_mul, eval_C, eval_pow, eval_X]; ring
  have hsum_c : ∑ j : Fin n, x.c j = w * (polyQ κ).eval u := by
    rw [polyQ, eval_sum_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc_eq j, hs_eq j.castSucc]
    simp only [eval_mul, eval_C, eval_pow, eval_X, qCoeff, w, Fin.val_castSucc]
    ring
  have hsum_d : ∑ j : Fin n, x.d j = w * (polyR κ).eval u := by
    rw [polyR, eval_sum_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hd_eq j, hs_eq j.succ]
    simp only [eval_mul, eval_C, eval_pow, eval_X, rCoeff, w, Fin.val_succ, pow_succ]
    have huf : u * x.f = x.e := div_mul_cancel₀ x.e hf_pos.ne'
    calc betaC κ j * (gammaC κ j.succ * x.s 0 * (u ^ j.1 * u)) * x.f
        = betaC κ j * gammaC κ j.succ * x.s 0 * u ^ j.1 * (u * x.f) := by ring
      _ = betaC κ j * gammaC κ j.succ * x.s 0 * u ^ j.1 * x.e := by rw [huf]
      _ = x.s 0 * x.e * (betaC κ j * gammaC κ j.succ * u ^ j.1) := by ring
  have huf : u * x.f = x.e := div_mul_cancel₀ x.e hf_pos.ne'
  have hE1 : u * x.f + w * (polyQ κ).eval u = Etot := by rw [huf, ← hsum_c]; exact hEtot
  have hF1 : x.f + w * (polyR κ).eval u = Ftot := by rw [← hsum_d]; exact hFtot
  have hS1 : x.s 0 * (polyP κ).eval u + w * ((polyQ κ).eval u + (polyR κ).eval u) = Stot := by
    rw [← hsum_s, mul_add, ← hsum_c, ← hsum_d]; linarith
  have hw_D : w * (polyD κ).eval u = Ftot * u - Etot := by
    have hD : (polyD κ).eval u = u * (polyR κ).eval u - (polyQ κ).eval u := by simp [polyD]
    rw [hD]; linear_combination u * hF1 - hE1
  have hf_D : x.f * (polyD κ).eval u = (polyNf κ Etot Ftot).eval u := by
    have hD : (polyD κ).eval u = u * (polyR κ).eval u - (polyQ κ).eval u := by simp [polyD]
    have hN : (polyNf κ Etot Ftot).eval u =
        Etot * (polyR κ).eval u - Ftot * (polyQ κ).eval u := by simp [polyNf]
    rw [hD, hN]; linear_combination (polyR κ).eval u * hE1 - (polyQ κ).eval u * hF1
  have hPhi0 : (polyPhi κ Etot Ftot Stot).eval u = 0 := by
    have hs0_eq : x.s 0 * u * (polyNf κ Etot Ftot).eval u = Ftot * u - Etot := by
      calc x.s 0 * u * (polyNf κ Etot Ftot).eval u
          = x.s 0 * u * (x.f * (polyD κ).eval u) := by rw [hf_D]
        _ = x.s 0 * (u * x.f) * (polyD κ).eval u := by ring
        _ = w * (polyD κ).eval u := by rw [huf]
        _ = Ftot * u - Etot := hw_D
    have hev : (polyPhi κ Etot Ftot Stot).eval u =
        (Ftot * u - Etot) * (polyP κ).eval u * (polyD κ).eval u +
        u * (Ftot * u - Etot) * ((polyQ κ).eval u + (polyR κ).eval u) *
          (polyNf κ Etot Ftot).eval u -
        Stot * u * (polyNf κ Etot Ftot).eval u * (polyD κ).eval u := by
      simp [polyPhi]
    rw [hev]
    linear_combination
      -(polyP κ).eval u * (polyD κ).eval u * hs0_eq
      - u * ((polyQ κ).eval u + (polyR κ).eval u) * (polyNf κ Etot Ftot).eval u * hw_D
      + u * (polyNf κ Etot Ftot).eval u * (polyD κ).eval u * hS1
  exact ⟨hc_eq, hd_eq, hs_eq, hw_D, hf_D, hS1, hPhi0⟩

-- Sign identities at `u_*`, roots of `D`, and roots of `Nf`.

private lemma polyNf_eval_star (Etot Ftot : ℝ) (hF : 0 < Ftot) :
    (polyNf κ Etot Ftot).eval (Etot / Ftot) = Ftot * (polyD κ).eval (Etot / Ftot) := by
  simp only [polyNf, polyD, eval_sub, eval_mul, eval_C, eval_X]
  field_simp [hF.ne']

private lemma polyPhi_eval_of_D_zero (Etot Ftot Stot u : ℝ) (hD : (polyD κ).eval u = 0) :
    (polyNf κ Etot Ftot).eval u = -(Ftot * u - Etot) * (polyR κ).eval u ∧
    (polyPhi κ Etot Ftot Stot).eval u =
      -u * (Ftot * u - Etot) ^ 2 * (polyR κ).eval u * ((polyQ κ).eval u + (polyR κ).eval u) := by
  have hQ : (polyQ κ).eval u = u * (polyR κ).eval u := by
    have : u * (polyR κ).eval u - (polyQ κ).eval u = 0 := by simpa [polyD] using hD
    linarith
  have hNf : (polyNf κ Etot Ftot).eval u = -(Ftot * u - Etot) * (polyR κ).eval u := by
    simp only [polyNf, eval_sub, eval_mul, eval_C, hQ]; ring
  refine ⟨hNf, ?_⟩
  simp only [polyPhi, eval_sub, eval_add, eval_mul, eval_C, eval_X, hD, hNf]
  ring

private lemma polyPhi_eval_of_Nf_zero (Etot Ftot Stot u : ℝ) (hF : 0 < Ftot)
    (hNf : (polyNf κ Etot Ftot).eval u = 0) :
    (polyD κ).eval u = (Ftot * u - Etot) / Ftot * (polyR κ).eval u ∧
    (polyPhi κ Etot Ftot Stot).eval u =
      (Ftot * u - Etot) ^ 2 / Ftot * (polyP κ).eval u * (polyR κ).eval u := by
  have hFQ : Ftot * (polyQ κ).eval u = Etot * (polyR κ).eval u := by
    have : Etot * (polyR κ).eval u - Ftot * (polyQ κ).eval u = 0 := by
      simpa [polyNf] using hNf
    linarith
  have hD : (polyD κ).eval u = (Ftot * u - Etot) / Ftot * (polyR κ).eval u := by
    simp only [polyD, eval_sub, eval_mul, eval_X]
    field_simp [hF.ne']
    linarith
  refine ⟨hD, ?_⟩
  simp only [polyPhi, eval_sub, eval_add, eval_mul, eval_C, eval_X, hNf, hD]
  ring

-- Uniqueness of steady state given the ratio `u = e / f`.

private lemma state_eq_of_ratio_eq_ne {Etot Ftot Stot : ℝ} {x y : State n}
    (hx : x ∈ positiveSteadyStates κ Etot Ftot Stot)
    (hy : y ∈ positiveSteadyStates κ Etot Ftot Stot)
    (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j)
    (hF : 0 < Ftot) (hu : x.e / x.f = y.e / y.f) (hne : x.e / x.f ≠ Etot / Ftot) :
    x = y := by
  have hxe := steady_state_equations κ hx hkon hkoff hkcat hlon hloff hlcat
  have hye := steady_state_equations κ hy hkon hkoff hkcat hlon hloff hlcat
  set u := x.e / x.f
  have hFuE : Ftot * u - Etot ≠ 0 := by
    intro h0; apply hne; field_simp [hF.ne']; linarith
  have hDne : (polyD κ).eval u ≠ 0 := by
    intro h0
    have h1 := hxe.2.2.2.1
    rw [h0, mul_zero] at h1
    exact hFuE h1.symm
  have hw_eq : x.s 0 * x.e = y.s 0 * y.e := by
    have h1 := hxe.2.2.2.1
    have h2 : y.s 0 * y.e * (polyD κ).eval u = Ftot * u - Etot := by
      simpa [u, hu] using hye.2.2.2.1
    exact mul_right_cancel₀ hDne (h1.trans h2.symm)
  have hf_eq : x.f = y.f := by
    have h1 := hxe.2.2.2.2.1
    have h2 : y.f * (polyD κ).eval u = (polyNf κ Etot Ftot).eval u := by
      simpa [u, hu] using hye.2.2.2.2.1
    exact mul_right_cancel₀ hDne (h1.trans h2.symm)
  have he_eq : x.e = y.e := by
    have hxf : x.f ≠ 0 := hx.1.2.2.2.2.ne'
    have hyf : y.f ≠ 0 := hy.1.2.2.2.2.ne'
    have h1 : x.e = u * x.f := (div_mul_cancel₀ x.e hxf).symm
    have h2 : y.e = u * y.f := by rw [hu]; exact (div_mul_cancel₀ y.e hyf).symm
    rw [h1, h2, hf_eq]
  have hs0_eq : x.s 0 = y.s 0 := by
    rw [he_eq] at hw_eq
    exact mul_right_cancel₀ hy.1.2.2.2.1.ne' hw_eq
  have hs_eq : x.s = y.s := by
    funext i
    rw [hxe.2.2.1 i, hye.2.2.1 i, hs0_eq, hu]
  have hc_eq : x.c = y.c := by
    funext j
    rw [hxe.1 j, hye.1 j, hs_eq, he_eq]
  have hd_eq : x.d = y.d := by
    funext j
    rw [hxe.2.1 j, hye.2.1 j, hs_eq, hf_eq]
  exact State.ext hs_eq hc_eq hd_eq he_eq hf_eq

private lemma state_eq_of_ratio_eq_star (hn : 1 ≤ n) {Etot Ftot Stot : ℝ} {x y : State n}
    (hx : x ∈ positiveSteadyStates κ Etot Ftot Stot)
    (hy : y ∈ positiveSteadyStates κ Etot Ftot Stot)
    (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j)
    (hE : 0 < Etot) (hF : 0 < Ftot)
    (hux : x.e / x.f = Etot / Ftot) (huy : y.e / y.f = Etot / Ftot) :
    x = y := by
  have hxe := steady_state_equations κ hx hkon hkoff hkcat hlon hloff hlcat
  have hye := steady_state_equations κ hy hkon hkoff hkcat hlon hloff hlcat
  set u := Etot / Ftot
  have hu_pos : 0 < u := div_pos hE hF
  have hPpos : 0 < (polyP κ).eval u :=
    polyP_eval_pos κ hkon hkoff hkcat hlon hloff hlcat hu_pos.le
  have hQpos : 0 < (polyQ κ).eval u :=
    polyQ_eval_pos κ hn hkon hkoff hkcat hlon hloff hlcat hu_pos.le
  have hRpos : 0 < (polyR κ).eval u :=
    polyR_eval_pos κ hn hkon hkoff hkcat hlon hloff hlcat hu_pos.le
  have hD0 : (polyD κ).eval u = 0 := by
    have h1 := hxe.2.2.2.1
    rw [hux] at h1
    have hFuE : Ftot * u - Etot = 0 := by
      unfold u; field_simp [hF.ne']; ring
    rw [hFuE] at h1
    have hw_pos : 0 < x.s 0 * x.e := mul_pos (hx.1.1 0) hx.1.2.2.2.1
    exact (mul_eq_zero.mp h1).resolve_left hw_pos.ne'
  have hQeq : (polyQ κ).eval u = u * (polyR κ).eval u := by
    have : u * (polyR κ).eval u - (polyQ κ).eval u = 0 := by simpa [polyD] using hD0
    linarith
  have hmono_eq : ∀ z : State n, z ∈ positiveSteadyStates κ Etot Ftot Stot → z.e / z.f = u →
      z.f = Ftot / (1 + z.s 0 * (polyQ κ).eval u) ∧
      z.s 0 * (polyP κ).eval u + Etot + Ftot - (u + 1) * Ftot / (1 + z.s 0 * (polyQ κ).eval u) =
        Stot := by
    intro z hz huz
    have hze := steady_state_equations κ hz hkon hkoff hkcat hlon hloff hlcat
    have hze_eq : z.e = u * z.f := (div_mul_cancel₀ z.e hz.1.2.2.2.2.ne').symm.trans
      (by rw [huz])
    have hden_pos : 0 < 1 + z.s 0 * (polyQ κ).eval u :=
      add_pos zero_lt_one (mul_pos (hz.1.1 0) hQpos)
    have hFrel : z.f * (1 + z.s 0 * (polyQ κ).eval u) = Ftot := by
      have hsum_d : ∑ j : Fin n, z.d j = z.s 0 * z.e * (polyR κ).eval u := by
        have hF1 : z.f + z.s 0 * z.e * (polyR κ).eval u = Ftot := by
          have := hze.2.2.2.2.2.1
          have hE' := hz.2.2.1
          have hF' := hz.2.2.2.1
          have hc_sum : ∑ j, z.c j = z.s 0 * z.e * (polyQ κ).eval u := by
            rw [polyQ, eval_sum_fin, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hze.1 j, hze.2.2.1 j.castSucc, huz]
            simp only [eval_mul, eval_C, eval_pow, eval_X, qCoeff, Fin.val_castSucc]; ring
          have hd_sum : ∑ j, z.d j = z.s 0 * z.e * (polyR κ).eval u := by
            rw [polyR, eval_sum_fin, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hze.2.1 j, hze.2.2.1 j.succ, huz]
            simp only [eval_mul, eval_C, eval_pow, eval_X, rCoeff, Fin.val_succ, pow_succ]
            calc betaC κ j * (gammaC κ j.succ * z.s 0 * (u ^ j.1 * u)) * z.f
                = betaC κ j * gammaC κ j.succ * z.s 0 * u ^ j.1 * (u * z.f) := by ring
              _ = betaC κ j * gammaC κ j.succ * z.s 0 * u ^ j.1 * z.e := by rw [← hze_eq]
              _ = z.s 0 * z.e * (betaC κ j * gammaC κ j.succ * u ^ j.1) := by ring
          linarith
        linarith [hz.2.2.2.1]
      have hF' := hz.2.2.2.1
      rw [hsum_d, hze_eq] at hF'
      have : z.f * (1 + z.s 0 * (u * (polyR κ).eval u)) = Ftot := by linarith
      rwa [← hQeq] at this
    have hzf : z.f = Ftot / (1 + z.s 0 * (polyQ κ).eval u) :=
      eq_div_of_mul_eq hden_pos.ne' hFrel
    have hSrel : z.s 0 * (polyP κ).eval u + Etot + Ftot - (u + 1) * z.f = Stot := by
      have hS1 : z.s 0 * (polyP κ).eval u +
          z.s 0 * z.e * ((polyQ κ).eval u + (polyR κ).eval u) = Stot := by
        simpa [huz] using hze.2.2.2.2.2.1
      have hc_sum : ∑ j, z.c j = z.s 0 * z.e * (polyQ κ).eval u := by
        rw [polyQ, eval_sum_fin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hze.1 j, hze.2.2.1 j.castSucc, huz]
        simp only [eval_mul, eval_C, eval_pow, eval_X, qCoeff, Fin.val_castSucc]; ring
      have hd_sum : ∑ j, z.d j = z.s 0 * z.e * (polyR κ).eval u := by
        rw [polyR, eval_sum_fin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hze.2.1 j, hze.2.2.1 j.succ, huz]
        simp only [eval_mul, eval_C, eval_pow, eval_X, rCoeff, Fin.val_succ, pow_succ]
        calc betaC κ j * (gammaC κ j.succ * z.s 0 * (u ^ j.1 * u)) * z.f
            = betaC κ j * gammaC κ j.succ * z.s 0 * u ^ j.1 * (u * z.f) := by ring
          _ = betaC κ j * gammaC κ j.succ * z.s 0 * u ^ j.1 * z.e := by rw [← hze_eq]
          _ = z.s 0 * z.e * (betaC κ j * gammaC κ j.succ * u ^ j.1) := by ring
      have hE' := hz.2.2.1
      have hF' := hz.2.2.2.1
      linarith
    refine ⟨hzf, ?_⟩
    rw [← hSrel, hzf, mul_div_assoc]
  obtain ⟨hxf, hxS⟩ := hmono_eq x hx hux
  obtain ⟨hyf, hyS⟩ := hmono_eq y hy huy
  have hs0_eq : x.s 0 = y.s 0 := by
    by_contra hne
    have hlt_imp : ∀ a b : ℝ, 0 < a → a < b →
        a * (polyP κ).eval u + Etot + Ftot - (u + 1) * Ftot / (1 + a * (polyQ κ).eval u) <
        b * (polyP κ).eval u + Etot + Ftot - (u + 1) * Ftot / (1 + b * (polyQ κ).eval u) := by
      intro a b ha hab
      have h1 : a * (polyP κ).eval u < b * (polyP κ).eval u :=
        mul_lt_mul_of_pos_right hab hPpos
      have hden_a : 0 < 1 + a * (polyQ κ).eval u := add_pos zero_lt_one (mul_pos ha hQpos)
      have hden_lt : 1 + a * (polyQ κ).eval u < 1 + b * (polyQ κ).eval u := by
        linarith [mul_lt_mul_of_pos_right hab hQpos]
      have hnum_pos : 0 < (u + 1) * Ftot := mul_pos (by linarith) hF
      have h2 : (u + 1) * Ftot / (1 + b * (polyQ κ).eval u) <
          (u + 1) * Ftot / (1 + a * (polyQ κ).eval u) :=
        div_lt_div_of_pos_left hnum_pos hden_a hden_lt
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hlt_imp (x.s 0) (y.s 0) (hx.1.1 0) hlt]
    · linarith [hlt_imp (y.s 0) (x.s 0) (hy.1.1 0) hgt]
  have hf_eq : x.f = y.f := by rw [hxf, hyf, hs0_eq]
  have he_eq : x.e = y.e := by
    have h1 : x.e = u * x.f := (div_mul_cancel₀ x.e hx.1.2.2.2.2.ne').symm.trans (by rw [hux])
    have h2 : y.e = u * y.f := (div_mul_cancel₀ y.e hy.1.2.2.2.2.ne').symm.trans (by rw [huy])
    rw [h1, h2, hf_eq]
  have hs_eq : x.s = y.s := by
    funext i
    rw [hxe.2.2.1 i, hye.2.2.1 i, hs0_eq, hux, huy]
  have hc_eq : x.c = y.c := by
    funext j
    rw [hxe.1 j, hye.1 j, hs_eq, he_eq]
  have hd_eq : x.d = y.d := by
    funext j
    rw [hxe.2.1 j, hye.2.1 j, hs_eq, hf_eq]
  exact State.ext hs_eq hc_eq hd_eq he_eq hf_eq

-- General polynomial root existence helpers.

private lemma exists_neg_root_of_odd_deg {p : ℝ[X]} (hodd : Odd p.natDegree)
    (hlc : 0 < p.leadingCoeff) (h0 : 0 < p.eval 0) :
    ∃ r < 0, p.IsRoot r := by
  by_contra hno
  push Not at hno
  have hgt : ∀ y, p.IsRoot y → 0 < y := by
    intro y hy
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact h0.ne' hy
    · exact hno y hlt hy
  have hpos := Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg hgt hlc.le
  have hpow : (p.natDegree : ℤ).negOnePow = -1 :=
    Int.negOnePow_odd (p.natDegree : ℤ) (by exact_mod_cast hodd)
  rw [hpow] at hpos
  simp at hpos
  linarith

private lemma exists_root_between {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (hsign : (p.eval a < 0 ∧ 0 < p.eval b) ∨ (0 < p.eval a ∧ p.eval b < 0)) :
    ∃ r ∈ Set.Ioo a b, p.IsRoot r := by
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (p.eval a) (p.eval b) := ⟨ha.le, hb.le⟩
    obtain ⟨r, ⟨hra, hrb⟩, hr⟩ := intermediate_value_Icc hab p.continuous.continuousOn hmem
    refine ⟨r, ⟨lt_of_le_of_ne hra fun h ↦ ha.ne (h ▸ hr),
      lt_of_le_of_ne hrb fun h ↦ hb.ne' (h ▸ hr)⟩, hr⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (p.eval b) (p.eval a) := ⟨hb.le, ha.le⟩
    obtain ⟨r, ⟨hra, hrb⟩, hr⟩ := intermediate_value_Icc' hab p.continuous.continuousOn hmem
    refine ⟨r, ⟨lt_of_le_of_ne hra fun h ↦ ha.ne' (h ▸ hr),
      lt_of_le_of_ne hrb fun h ↦ hb.ne (h ▸ hr)⟩, hr⟩

private lemma exists_root_gt_of_eval_neg {p : ℝ[X]} {a : ℝ} (hlc : 0 < p.leadingCoeff)
    (ha : p.eval a < 0) : ∃ r > a, p.IsRoot r := by
  by_contra hno
  push Not at hno
  have hlt : ∀ y, p.IsRoot y → y < a := by
    intro y hy
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact ha.ne hy
    · exact hno y hgt hy
  have hpos := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hlt hlc.le
  linarith

private lemma eval_neg_of_no_root_Ioo {p : ℝ[X]} {a b : ℝ} (hno : ∀ r ∈ Set.Ioo a b, ¬ p.IsRoot r)
    (hb : p.eval b < 0) : ∀ u ∈ Set.Ioo a b, p.eval u < 0 := by
  intro u hu
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hpos
  · exact hno u hu heq.symm
  · obtain ⟨r, hr, hroot⟩ := exists_root_between hu.2.le (Or.inr ⟨hpos, hb⟩)
    exact hno r ⟨hu.1.trans hr.1, hr.2⟩ hroot

private lemma eval_pos_of_no_root_Ioo {p : ℝ[X]} {a b : ℝ} (hno : ∀ r ∈ Set.Ioo a b, ¬ p.IsRoot r)
    (hb : 0 < p.eval b) : ∀ u ∈ Set.Ioo a b, 0 < p.eval u := by
  intro u hu
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hneg
  · exact hno u hu heq
  · obtain ⟨r, hr, hroot⟩ := exists_root_between hu.2.le (Or.inl ⟨hneg, hb⟩)
    exact hno r ⟨hu.1.trans hr.1, hr.2⟩ hroot

private lemma eval_neg_of_no_root_Ioo_left {p : ℝ[X]} {a b : ℝ}
    (hno : ∀ r ∈ Set.Ioo a b, ¬ p.IsRoot r) (ha : p.eval a < 0) :
    ∀ u ∈ Set.Ioo a b, p.eval u < 0 := by
  intro u hu
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hpos
  · exact hno u hu heq.symm
  · obtain ⟨r, hr, hroot⟩ := exists_root_between hu.1.le (Or.inl ⟨ha, hpos⟩)
    exact hno r ⟨hr.1, hr.2.trans hu.2⟩ hroot

private lemma eval_neg_of_no_root_Ioi {p : ℝ[X]} {a : ℝ} (hno : ∀ r > a, ¬ p.IsRoot r)
    (ha : p.eval a < 0) : ∀ u > a, p.eval u < 0 := by
  intro u hu
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hpos
  · exact hno u hu heq.symm
  · obtain ⟨r, hr, hroot⟩ := exists_root_between hu.le (Or.inl ⟨ha, hpos⟩)
    exact hno r hr.1 hroot

-- Forbidden positive root of `polyPhi` when `D(u_*) ≠ 0`.

private lemma exists_forbidden_pos_root (hn : 1 ≤ n)
    (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j)
    {Etot Ftot Stot : ℝ} (hE : 0 < Etot) (hF : 0 < Ftot)
    (hDstar : (polyD κ).eval (Etot / Ftot) ≠ 0) :
    ∃ r > 0, (polyPhi κ Etot Ftot Stot).IsRoot r ∧
      (polyD κ).eval r * (polyNf κ Etot Ftot).eval r < 0 := by
  classical
  set ustar := Etot / Ftot
  have hustar_pos : 0 < ustar := div_pos hE hF
  obtain ⟨_, hDlc⟩ := polyD_natDegree_and_lc κ hn hkon hkoff hkcat hlon hloff hlcat
  have hDne : polyD κ ≠ 0 := fun h ↦ by rw [h, leadingCoeff_zero] at hDlc; linarith
  have hNfne : polyNf κ Etot Ftot ≠ 0 := by
    intro h0
    have hval := polyNf_eval_star κ Etot Ftot hF
    rw [h0, eval_zero] at hval
    exact hDstar ((mul_eq_zero.mp hval.symm).resolve_left hF.ne')
  obtain ⟨_, hPhilc⟩ := polyPhi_natDegree_and_lc κ hn hkon hkoff hkcat hlon hloff hlcat hF
  have hPhi0 : 0 < (polyPhi κ Etot Ftot Stot).eval 0 :=
    polyPhi_eval_zero κ hn hkon hkoff hkcat hlon hloff hlcat hE
  have hD0 : (polyD κ).eval 0 < 0 := by
    have hQ0 : 0 < (polyQ κ).eval 0 :=
      polyQ_eval_pos κ hn hkon hkoff hkcat hlon hloff hlcat le_rfl
    simp [polyD]; linarith
  rcases lt_or_gt_of_ne hDstar with hDneg | hDpos
  · -- Case B: `D(u_*) < 0`. Take the largest root `dmax > u_*` of `D`.
    obtain ⟨r₀, hr₀_gt, hr₀_root⟩ := exists_root_gt_of_eval_neg hDlc hDneg
    let SD : Finset ℝ := (polyD κ).roots.toFinset.filter fun r ↦ ustar < r
    have hSD_ne : SD.Nonempty := ⟨r₀, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hDne).mpr hr₀_root), hr₀_gt⟩⟩
    let dmax := SD.max' hSD_ne
    have hdmax_mem : dmax ∈ SD := Finset.max'_mem SD hSD_ne
    have hdmax_gt : ustar < dmax := (Finset.mem_filter.mp hdmax_mem).2
    have hdmax_pos : 0 < dmax := hustar_pos.trans hdmax_gt
    have hdmax_root : (polyD κ).eval dmax = 0 :=
      (mem_roots hDne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hdmax_mem).1)
    have hD_gt_pos : ∀ u > dmax, 0 < (polyD κ).eval u := by
      intro u hu
      refine Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun y hy ↦ ?_) hDlc.le
      by_cases hyu : ustar < y
      · have hySD : y ∈ SD := Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((mem_roots hDne).mpr hy), hyu⟩
        exact lt_of_le_of_lt (Finset.le_max' SD y hySD) hu
      · linarith
    have hFuE_pos : 0 < Ftot * dmax - Etot := by
      have : Etot < Ftot * dmax := by
        have := (div_lt_iff₀ hF).mp hdmax_gt
        linarith
      linarith
    obtain ⟨hNf_dmax, hPhi_dmax⟩ := polyPhi_eval_of_D_zero κ Etot Ftot Stot dmax hdmax_root
    have hR_dmax : 0 < (polyR κ).eval dmax :=
      polyR_eval_pos κ hn hkon hkoff hkcat hlon hloff hlcat hdmax_pos.le
    have hQ_dmax : 0 < (polyQ κ).eval dmax :=
      polyQ_eval_pos κ hn hkon hkoff hkcat hlon hloff hlcat hdmax_pos.le
    have hNf_dmax_neg : (polyNf κ Etot Ftot).eval dmax < 0 := by
      rw [hNf_dmax]; nlinarith
    have hPhi_dmax_neg : (polyPhi κ Etot Ftot Stot).eval dmax < 0 := by
      rw [hPhi_dmax]
      have hsq : 0 < (Ftot * dmax - Etot) ^ 2 := sq_pos_of_pos hFuE_pos
      have hprod : 0 < dmax * (Ftot * dmax - Etot) ^ 2 * (polyR κ).eval dmax *
          ((polyQ κ).eval dmax + (polyR κ).eval dmax) :=
        mul_pos (mul_pos (mul_pos hdmax_pos hsq) hR_dmax) (add_pos hQ_dmax hR_dmax)
      linarith
    let SN : Finset ℝ := (polyNf κ Etot Ftot).roots.toFinset.filter fun r ↦ dmax < r
    by_cases hSN : SN.Nonempty
    · let c := SN.min' hSN
      have hc_mem : c ∈ SN := Finset.min'_mem SN hSN
      have hc_gt : dmax < c := (Finset.mem_filter.mp hc_mem).2
      have hc_pos : 0 < c := hdmax_pos.trans hc_gt
      have hc_root : (polyNf κ Etot Ftot).eval c = 0 :=
        (mem_roots hNfne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hc_mem).1)
      have hFuEc : 0 < Ftot * c - Etot := by nlinarith
      obtain ⟨_, hPhi_c⟩ := polyPhi_eval_of_Nf_zero κ Etot Ftot Stot c hF hc_root
      have hPhi_c_pos : 0 < (polyPhi κ Etot Ftot Stot).eval c := by
        rw [hPhi_c]
        exact mul_pos (mul_pos (div_pos (sq_pos_of_pos hFuEc) hF)
          (polyP_eval_pos κ hkon hkoff hkcat hlon hloff hlcat hc_pos.le))
          (polyR_eval_pos κ hn hkon hkoff hkcat hlon hloff hlcat hc_pos.le)
      obtain ⟨r, ⟨hr1, hr2⟩, hr_root⟩ :=
        exists_root_between hc_gt.le (Or.inl ⟨hPhi_dmax_neg, hPhi_c_pos⟩)
      have hno_Nf : ∀ y ∈ Set.Ioo dmax c, ¬ (polyNf κ Etot Ftot).IsRoot y := by
        intro y hy hyroot
        have hySN : y ∈ SN := Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((mem_roots hNfne).mpr hyroot), hy.1⟩
        exact (Finset.min'_le SN y hySN).not_gt hy.2
      have hNf_r_neg : (polyNf κ Etot Ftot).eval r < 0 :=
        eval_neg_of_no_root_Ioo_left hno_Nf hNf_dmax_neg r ⟨hr1, hr2⟩
      exact ⟨r, hdmax_pos.trans hr1, hr_root,
        mul_neg_of_pos_of_neg (hD_gt_pos r hr1) hNf_r_neg⟩
    · have hno_Nf : ∀ y > dmax, ¬ (polyNf κ Etot Ftot).IsRoot y := by
        intro y hy hyroot
        exact hSN ⟨y, Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((mem_roots hNfne).mpr hyroot), hy⟩⟩
      obtain ⟨r, hr_gt, hr_root⟩ := exists_root_gt_of_eval_neg hPhilc hPhi_dmax_neg
      have hNf_r_neg : (polyNf κ Etot Ftot).eval r < 0 :=
        eval_neg_of_no_root_Ioi hno_Nf hNf_dmax_neg r hr_gt
      exact ⟨r, hdmax_pos.trans hr_gt, hr_root,
        mul_neg_of_pos_of_neg (hD_gt_pos r hr_gt) hNf_r_neg⟩
  · -- Case A: `D(u_*) > 0`. Take the smallest root `d1 ∈ (0, u_*)` of `D`.
    obtain ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, hr₀_root⟩ :=
      exists_root_between hustar_pos.le (Or.inl ⟨hD0, hDpos⟩)
    let SD : Finset ℝ := (polyD κ).roots.toFinset.filter fun r ↦ 0 < r ∧ r < ustar
    have hSD_ne : SD.Nonempty := ⟨r₀, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hDne).mpr hr₀_root), hr₀_pos, hr₀_lt⟩⟩
    let d1 := SD.min' hSD_ne
    have hd1_mem : d1 ∈ SD := Finset.min'_mem SD hSD_ne
    have hd1_pos : 0 < d1 := (Finset.mem_filter.mp hd1_mem).2.1
    have hd1_lt : d1 < ustar := (Finset.mem_filter.mp hd1_mem).2.2
    have hd1_root : (polyD κ).eval d1 = 0 :=
      (mem_roots hDne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hd1_mem).1)
    have hno_D : ∀ y ∈ Set.Ioo 0 d1, ¬ (polyD κ).IsRoot y := by
      intro y hy hyroot
      have hySD : y ∈ SD := Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots hDne).mpr hyroot), hy.1, hy.2.trans hd1_lt⟩
      exact (Finset.min'_le SD y hySD).not_gt hy.2
    have hD_neg_left : ∀ u ∈ Set.Ioo 0 d1, (polyD κ).eval u < 0 :=
      eval_neg_of_no_root_Ioo_left hno_D hD0
    have hFuE_neg : Ftot * d1 - Etot < 0 := by
      have := (lt_div_iff₀ hF).mp hd1_lt
      linarith
    obtain ⟨hNf_d1, hPhi_d1⟩ := polyPhi_eval_of_D_zero κ Etot Ftot Stot d1 hd1_root
    have hR_d1 : 0 < (polyR κ).eval d1 :=
      polyR_eval_pos κ hn hkon hkoff hkcat hlon hloff hlcat hd1_pos.le
    have hQ_d1 : 0 < (polyQ κ).eval d1 :=
      polyQ_eval_pos κ hn hkon hkoff hkcat hlon hloff hlcat hd1_pos.le
    have hNf_d1_pos : 0 < (polyNf κ Etot Ftot).eval d1 := by
      rw [hNf_d1]; nlinarith
    have hPhi_d1_neg : (polyPhi κ Etot Ftot Stot).eval d1 < 0 := by
      rw [hPhi_d1]
      have hsq : 0 < (Ftot * d1 - Etot) ^ 2 := sq_pos_of_neg hFuE_neg
      have hprod : 0 < d1 * (Ftot * d1 - Etot) ^ 2 * (polyR κ).eval d1 *
          ((polyQ κ).eval d1 + (polyR κ).eval d1) :=
        mul_pos (mul_pos (mul_pos hd1_pos hsq) hR_d1) (add_pos hQ_d1 hR_d1)
      linarith
    let SN : Finset ℝ := (polyNf κ Etot Ftot).roots.toFinset.filter fun r ↦ 0 < r ∧ r < d1
    by_cases hSN : SN.Nonempty
    · let c := SN.max' hSN
      have hc_mem : c ∈ SN := Finset.max'_mem SN hSN
      have hc_pos : 0 < c := (Finset.mem_filter.mp hc_mem).2.1
      have hc_lt : c < d1 := (Finset.mem_filter.mp hc_mem).2.2
      have hc_root : (polyNf κ Etot Ftot).eval c = 0 :=
        (mem_roots hNfne).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hc_mem).1)
      have hFuEc : Ftot * c - Etot < 0 := by
        have := (lt_div_iff₀ hF).mp (hc_lt.trans hd1_lt)
        linarith
      obtain ⟨_, hPhi_c⟩ := polyPhi_eval_of_Nf_zero κ Etot Ftot Stot c hF hc_root
      have hPhi_c_pos : 0 < (polyPhi κ Etot Ftot Stot).eval c := by
        rw [hPhi_c]
        exact mul_pos (mul_pos (div_pos (sq_pos_of_neg hFuEc) hF)
          (polyP_eval_pos κ hkon hkoff hkcat hlon hloff hlcat hc_pos.le))
          (polyR_eval_pos κ hn hkon hkoff hkcat hlon hloff hlcat hc_pos.le)
      obtain ⟨r, ⟨hr1, hr2⟩, hr_root⟩ :=
        exists_root_between hc_lt.le (Or.inr ⟨hPhi_c_pos, hPhi_d1_neg⟩)
      have hno_Nf : ∀ y ∈ Set.Ioo c d1, ¬ (polyNf κ Etot Ftot).IsRoot y := by
        intro y hy hyroot
        have hySN : y ∈ SN := Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((mem_roots hNfne).mpr hyroot), hc_pos.trans hy.1, hy.2⟩
        exact (Finset.le_max' SN y hySN).not_gt hy.1
      have hNf_r_pos : 0 < (polyNf κ Etot Ftot).eval r :=
        eval_pos_of_no_root_Ioo hno_Nf hNf_d1_pos r ⟨hr1, hr2⟩
      exact ⟨r, hc_pos.trans hr1, hr_root,
        mul_neg_of_neg_of_pos (hD_neg_left r ⟨hc_pos.trans hr1, hr2⟩) hNf_r_pos⟩
    · have hno_Nf : ∀ y ∈ Set.Ioo 0 d1, ¬ (polyNf κ Etot Ftot).IsRoot y := by
        intro y hy hyroot
        exact hSN ⟨y, Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((mem_roots hNfne).mpr hyroot), hy.1, hy.2⟩⟩
      obtain ⟨r, ⟨hr1, hr2⟩, hr_root⟩ :=
        exists_root_between hd1_pos.le (Or.inr ⟨hPhi0, hPhi_d1_neg⟩)
      have hNf_r_pos : 0 < (polyNf κ Etot Ftot).eval r :=
        eval_pos_of_no_root_Ioo hno_Nf hNf_d1_pos r ⟨hr1, hr2⟩
      exact ⟨r, hr1, hr_root,
        mul_neg_of_neg_of_pos (hD_neg_left r ⟨hr1, hr2⟩) hNf_r_pos⟩

end ProofHelpers

/-- **At most `2n - 1` positive steady states** (Wang–Sontag 2008, Theorem 3). For every `n ≥ 1`,
every choice of `6n` positive rate constants, and all positive totals `(Etot, Ftot, Stot)`, the
`n`-site distributive futile cycle has at most `2n - 1` positive steady states.

Source: L. Wang, E. D. Sontag, J. Math. Biol. 57 (2008) 29–52, Theorem 3. -/
theorem encard_positiveSteadyStates_le {n : ℕ} (hn : 1 ≤ n) (κ : Rates n)
    (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j)
    {Etot Ftot Stot : ℝ} (hE : 0 < Etot) (hF : 0 < Ftot) (_hS : 0 < Stot) :
    (positiveSteadyStates κ Etot Ftot Stot).encard ≤ (2 * n - 1 : ℕ) := by
  classical
  set S := positiveSteadyStates κ Etot Ftot Stot
  set ustar := Etot / Ftot
  have hustar_pos : 0 < ustar := div_pos hE hF
  obtain ⟨hPhideg, hPhilc⟩ :=
    polyPhi_natDegree_and_lc κ hn hkon hkoff hkcat hlon hloff hlcat hF
  have hPhine : polyPhi κ Etot Ftot Stot ≠ 0 :=
    fun h ↦ by rw [h, leadingCoeff_zero] at hPhilc; linarith
  have hPhi0 : 0 < (polyPhi κ Etot Ftot Stot).eval 0 :=
    polyPhi_eval_zero κ hn hkon hkoff hkcat hlon hloff hlcat hE
  by_cases hDstar : (polyD κ).eval ustar = 0
  · -- Degenerate case `D(u_*) = 0`: `(X - C u_*)^2 ∣ Φ`, quotient `Ψ` has odd degree `2n - 1`.
    have hdvd_L : (X - C ustar) ∣ (C Ftot * X - C Etot) := by
      refine dvd_iff_isRoot.mpr ?_
      simp [ustar, mul_div_cancel₀ _ hF.ne']
    have hdvd_D : (X - C ustar) ∣ polyD κ := dvd_iff_isRoot.mpr hDstar
    have hdvd_Nf : (X - C ustar) ∣ polyNf κ Etot Ftot := by
      refine dvd_iff_isRoot.mpr ?_
      change (polyNf κ Etot Ftot).eval ustar = 0
      rw [polyNf_eval_star κ Etot Ftot hF, hDstar, mul_zero]
    have hdvd_Phi : (X - C ustar) ^ 2 ∣ polyPhi κ Etot Ftot Stot := by
      unfold polyPhi
      rw [sq]
      refine dvd_sub (dvd_add ?_ ?_) ?_
      · have h1 : (X - C ustar) * (X - C ustar) ∣ (C Ftot * X - C Etot) * polyD κ :=
          mul_dvd_mul hdvd_L hdvd_D
        have : (C Ftot * X - C Etot) * polyP κ * polyD κ =
            ((C Ftot * X - C Etot) * polyD κ) * polyP κ := by ring
        rw [this]; exact dvd_mul_of_dvd_left h1 _
      · have h1 : (X - C ustar) * (X - C ustar) ∣
            (C Ftot * X - C Etot) * polyNf κ Etot Ftot := mul_dvd_mul hdvd_L hdvd_Nf
        have : X * (C Ftot * X - C Etot) * (polyQ κ + polyR κ) * polyNf κ Etot Ftot =
            ((C Ftot * X - C Etot) * polyNf κ Etot Ftot) * (X * (polyQ κ + polyR κ)) := by ring
        rw [this]; exact dvd_mul_of_dvd_left h1 _
      · have h1 : (X - C ustar) * (X - C ustar) ∣ polyNf κ Etot Ftot * polyD κ :=
          mul_dvd_mul hdvd_Nf hdvd_D
        have : C Stot * X * polyNf κ Etot Ftot * polyD κ =
            (polyNf κ Etot Ftot * polyD κ) * (C Stot * X) := by ring
        rw [this]; exact dvd_mul_of_dvd_left h1 _
    obtain ⟨Ψ, hPhi_eq⟩ := hdvd_Phi
    have hsq_monic : ((X - C ustar) ^ 2).Monic := (monic_X_sub_C ustar).pow 2
    have hsq_ne : (X - C ustar) ^ 2 ≠ 0 := hsq_monic.ne_zero
    have hPsi_ne : Ψ ≠ 0 := right_ne_zero_of_mul (hPhi_eq ▸ hPhine)
    have hPsi_deg : Ψ.natDegree = 2 * n - 1 := by
      have hdeg := congrArg natDegree hPhi_eq
      rw [hPhideg, natDegree_mul hsq_ne hPsi_ne, natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
      omega
    have hPsi_lc : 0 < Ψ.leadingCoeff := by
      have hlc := congrArg leadingCoeff hPhi_eq
      rw [leadingCoeff_mul, hsq_monic.leadingCoeff, one_mul] at hlc
      rwa [← hlc]
    have hPsi_0 : 0 < Ψ.eval 0 := by
      have h0 := congrArg (eval 0) hPhi_eq
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, zero_sub, neg_sq] at h0
      have hsq_pos : 0 < ustar ^ 2 := sq_pos_of_pos hustar_pos
      nlinarith
    have hPsi_odd : Odd Ψ.natDegree := ⟨n - 1, by omega⟩
    obtain ⟨rneg, hrneg_lt, hrneg_root⟩ := exists_neg_root_of_odd_deg hPsi_odd hPsi_lc hPsi_0
    let Sstar : Set (State n) := {x ∈ S | x.e / x.f = ustar}
    let Srest : Set (State n) := {x ∈ S | x.e / x.f ≠ ustar}
    have hSunion : S = Sstar ∪ Srest := by
      ext x; simp [Sstar, Srest]; tauto
    have hSstar_card : Sstar.encard ≤ 1 := by
      refine Set.encard_le_one_iff.mpr fun x y hx hy ↦ ?_
      exact state_eq_of_ratio_eq_star κ hn hx.1 hy.1 hkon hkoff hkcat hlon hloff hlcat hE hF
        hx.2 hy.2
    let Rfin : Finset ℝ := Ψ.roots.toFinset.erase rneg
    have hRfin_card : Rfin.card ≤ 2 * n - 2 := by
      have hmem : rneg ∈ Ψ.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((mem_roots hPsi_ne).mpr hrneg_root)
      have h1 : Rfin.card + 1 = Ψ.roots.toFinset.card := Finset.card_erase_add_one hmem
      have h2 : Ψ.roots.toFinset.card ≤ Ψ.roots.card := Multiset.toFinset_card_le _
      have h3 : Ψ.roots.card ≤ Ψ.natDegree := card_roots' Ψ
      omega
    have hSrest_card : Srest.encard ≤ (2 * n - 2 : ℕ) := by
      have hmap : Set.MapsTo (fun x : State n ↦ x.e / x.f) Srest (Rfin : Set ℝ) := by
        intro x ⟨hxS, hxne⟩
        have hxe := steady_state_equations κ hxS hkon hkoff hkcat hlon hloff hlcat
        have hPsi_root : Ψ.eval (x.e / x.f) = 0 := by
          have h0 := congrArg (eval (x.e / x.f)) hPhi_eq
          rw [hxe.2.2.2.2.2.2] at h0
          simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h0
          have hne0 : (x.e / x.f - ustar) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hxne)
          exact (mul_eq_zero.mp h0.symm).resolve_left hne0
        have hpos : 0 < x.e / x.f := div_pos hxS.1.2.2.2.1 hxS.1.2.2.2.2
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨(hrneg_lt.trans hpos).ne',
            Multiset.mem_toFinset.mpr ((mem_roots hPsi_ne).mpr hPsi_root)⟩)
      have hinj : Set.InjOn (fun x : State n ↦ x.e / x.f) Srest := fun x hx y hy hxy ↦
        state_eq_of_ratio_eq_ne κ hx.1 hy.1 hkon hkoff hkcat hlon hloff hlcat hF hxy hx.2
      calc Srest.encard = ((fun x : State n ↦ x.e / x.f) '' Srest).encard :=
            (hinj.encard_image).symm
        _ ≤ (Rfin : Set ℝ).encard := Set.encard_le_encard hmap.image_subset
        _ = Rfin.card := Set.encard_coe_eq_coe_finsetCard Rfin
        _ ≤ (2 * n - 2 : ℕ) := by exact_mod_cast hRfin_card
    calc S.encard = (Sstar ∪ Srest).encard := by rw [hSunion]
      _ ≤ Sstar.encard + Srest.encard := Set.encard_union_le Sstar Srest
      _ ≤ 1 + (2 * n - 2 : ℕ) := add_le_add hSstar_card hSrest_card
      _ = (2 * n - 1 : ℕ) := by norm_cast; omega
  · -- Generic case `D(u_*) ≠ 0`: `Φ` has `rneg < 0` and forbidden `rbad > 0`, both excluded.
    have hPhi_odd : Odd (polyPhi κ Etot Ftot Stot).natDegree := ⟨n, by omega⟩
    obtain ⟨rneg, hrneg_lt, hrneg_root⟩ := exists_neg_root_of_odd_deg hPhi_odd hPhilc hPhi0
    obtain ⟨rbad, hrbad_pos, hrbad_root, hrbad_forb⟩ :=
      exists_forbidden_pos_root κ hn hkon hkoff hkcat hlon hloff hlcat hE hF hDstar
    let Rfin : Finset ℝ := ((polyPhi κ Etot Ftot Stot).roots.toFinset.erase rneg).erase rbad
    have hRfin_card : Rfin.card ≤ 2 * n - 1 := by
      have hmem1 : rneg ∈ (polyPhi κ Etot Ftot Stot).roots.toFinset :=
        Multiset.mem_toFinset.mpr ((mem_roots hPhine).mpr hrneg_root)
      have hmem2 : rbad ∈ (polyPhi κ Etot Ftot Stot).roots.toFinset.erase rneg :=
        Finset.mem_erase.mpr ⟨(hrneg_lt.trans hrbad_pos).ne',
          Multiset.mem_toFinset.mpr ((mem_roots hPhine).mpr hrbad_root)⟩
      have h1 : Rfin.card + 1 = ((polyPhi κ Etot Ftot Stot).roots.toFinset.erase rneg).card :=
        Finset.card_erase_add_one hmem2
      have h2 : ((polyPhi κ Etot Ftot Stot).roots.toFinset.erase rneg).card + 1 =
          (polyPhi κ Etot Ftot Stot).roots.toFinset.card := Finset.card_erase_add_one hmem1
      have h3 : (polyPhi κ Etot Ftot Stot).roots.toFinset.card ≤
          (polyPhi κ Etot Ftot Stot).roots.card := Multiset.toFinset_card_le _
      have h4 : (polyPhi κ Etot Ftot Stot).roots.card ≤
          (polyPhi κ Etot Ftot Stot).natDegree := card_roots' _
      omega
    have hne_star : ∀ x ∈ S, x.e / x.f ≠ ustar := by
      intro x hxS hux
      have hxe := steady_state_equations κ hxS hkon hkoff hkcat hlon hloff hlcat
      have h1 := hxe.2.2.2.1
      rw [hux] at h1
      have hFuE : Ftot * ustar - Etot = 0 := by unfold ustar; field_simp [hF.ne']; ring
      rw [hFuE] at h1
      have hw_pos : 0 < x.s 0 * x.e := mul_pos (hxS.1.1 0) hxS.1.2.2.2.1
      exact hDstar ((mul_eq_zero.mp h1).resolve_left hw_pos.ne')
    have hmap : Set.MapsTo (fun x : State n ↦ x.e / x.f) S (Rfin : Set ℝ) := by
      intro x hxS
      have hxe := steady_state_equations κ hxS hkon hkoff hkcat hlon hloff hlcat
      have hpos : 0 < x.e / x.f := div_pos hxS.1.2.2.2.1 hxS.1.2.2.2.2
      have hprod_nn : 0 ≤ (polyD κ).eval (x.e / x.f) * (polyNf κ Etot Ftot).eval (x.e / x.f) := by
        rw [← hxe.2.2.2.2.1]
        have : (polyD κ).eval (x.e / x.f) * (x.f * (polyD κ).eval (x.e / x.f)) =
            x.f * ((polyD κ).eval (x.e / x.f)) ^ 2 := by ring
        rw [this]
        exact mul_nonneg hxS.1.2.2.2.2.le (sq_nonneg _)
      have hne_bad : x.e / x.f ≠ rbad := fun heq ↦ by linarith [heq ▸ hprod_nn]
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne_bad, Finset.mem_erase.mpr
        ⟨(hrneg_lt.trans hpos).ne',
          Multiset.mem_toFinset.mpr ((mem_roots hPhine).mpr hxe.2.2.2.2.2.2)⟩⟩)
    have hinj : Set.InjOn (fun x : State n ↦ x.e / x.f) S := fun x hx y hy hxy ↦
      state_eq_of_ratio_eq_ne κ hx hy hkon hkoff hkcat hlon hloff hlcat hF hxy (hne_star x hx)
    calc S.encard = ((fun x : State n ↦ x.e / x.f) '' S).encard := (hinj.encard_image).symm
      _ ≤ (Rfin : Set ℝ).encard := Set.encard_le_encard hmap.image_subset
      _ = Rfin.card := Set.encard_coe_eq_coe_finsetCard Rfin
      _ ≤ (2 * n - 1 : ℕ) := by exact_mod_cast hRfin_card

end Domains.Biology.Biophysics.FutileCycleSteadyStates
