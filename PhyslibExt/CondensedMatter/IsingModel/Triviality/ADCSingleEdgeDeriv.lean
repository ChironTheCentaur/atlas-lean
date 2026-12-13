/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK2SlackDerivProof
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# One coupling of a double-current sum in closed form (P35-C22-deriv)

Wave 34 packet. #162 reduced Core 2 to the one-edge named Prop `K2SlackEdgeDelMono` and left the
derivative route open: the random-current sums are `tsum`s over currents and nothing in the tree
differentiates them in one coupling. This file removes that obstacle without differentiating a
`tsum`.

## What is proved (no named hypothesis unless stated)

* **Single-edge closed form** (`dce_update_closedForm`). Fix an edge `e₀` of the graph and split the
  two currents on `e₀` into the states `0`, odd, and even `≥ 2`. For any event `P` that sees the
  value of the sum current on `e₀` only through whether it is positive (`EdgeSupportInv`), with
  `x = β s`,
  `Z^{A,B}_{J[e₀ ↦ s]}[P] = C₀₀ + C_ee (cosh² x - 1) + (C_oe + C_eo) sinh x cosh x + C_oo sinh² x`,
  where the five coefficients `edgeRestCoeff` are `tsum`s over the currents that vanish on `e₀`
  and do not depend on `s`. It holds for every real `s` (signed weights, absolute convergence).
* **Derivative without `tsum` differentiation** (`hasDerivAt_dce_update`): the closed form gives
  `HasDerivAt` from `Real.hasDerivAt_sinh`/`cosh`; in particular the cluster weights `mpMu` are
  differentiable in one coupling (`differentiable_mpMu_update`).
* **The normalized `k = 2` slack is differentiable in one coupling**
  (`differentiable_k2NSlack_update`): its spin-side pieces are finite sums of exponentials.
* **Reduction** (`k2SlackEdgeDelMono_of_derivZero`): the named Prop `K2SlackDerivZeroNonneg` (the
  derivative `D_e(J)` of the normalized slack in the coupling of `e`, at the current coupling, is
  `≥ 0` on every finite ferromagnetic graph) implies `K2SlackEdgeDelMono`, hence Core 2
  (`k3Perm6Bound_one_of_derivZero`). Couplings of non-edges do not enter (`k2NSlack_congr`).

## Not proved

`K2SlackDerivZeroNonneg` itself (`D_e(J) ≥ 0`), held for review by the planner. #162's numerics
found no negative single-edge derivative in 1,979 edge cases.
-/

@[expose] public section

open Finset
open scoped BigOperators Nat

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

section ClosedForm

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## A. Splitting a pair of edge currents at one edge -/

/-- A pair of edge currents is its pair of values on `e₀` and a pair of currents vanishing on
`e₀`. -/
def edgeSplitEquiv (e₀ : ↥G.edgeFinset) :
    (ℕ × ℕ) × {pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) // pq.1 e₀ = 0 ∧ pq.2 e₀ = 0}
      ≃ (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) where
  toFun y := (Function.update y.2.1.1 e₀ y.1.1, Function.update y.2.1.2 e₀ y.1.2)
  invFun pq := ((pq.1 e₀, pq.2 e₀),
    ⟨(Function.update pq.1 e₀ 0, Function.update pq.2 e₀ 0), by simp⟩)
  left_inv := by
    rintro ⟨⟨k, l⟩, ⟨⟨p, q⟩, hp, hq⟩⟩
    dsimp only at hp hq
    refine Prod.ext (by simp) (Subtype.ext (Prod.ext ?_ ?_)) <;> funext i <;>
      by_cases h : i = e₀ <;> simp [h, hp, hq]
  right_inv := by
    rintro ⟨p, q⟩
    simp

lemma ofEdgeFun_update (p : ↥G.edgeFinset → ℕ) (e₀ : ↥G.edgeFinset) (k : ℕ) (f : Sym2 V) :
    ofEdgeFun G (Function.update p e₀ k) f = if f = e₀.1 then k else ofEdgeFun G p f := by
  unfold ofEdgeFun
  by_cases hf : f ∈ G.edgeFinset
  · rw [dite_eq_left hf, dite_eq_left hf]
    by_cases h : f = e₀.1
    · subst h; simp
    · rw [ite_eq_right h, Function.update_of_ne (fun h' => h (congrArg Subtype.val h'))]
  · rw [dite_eq_right hf, dite_eq_right hf, ite_eq_right (fun h : f = e₀.1 => hf (h ▸ e₀.2))]

/-- The weight splits off the factor `(βs)^k / k!` of the edge `e₀`. -/
lemma weight_update_split (β s : ℝ) (J : Sym2 V → ℝ) (e₀ : ↥G.edgeFinset)
    (p : ↥G.edgeFinset → ℕ) (hp : p e₀ = 0) (k : ℕ) :
    weight G β (Function.update J e₀.1 s) (ofEdgeFun G (Function.update p e₀ k)) =
      (β * s) ^ k / (k ! : ℝ) * weight G β J (ofEdgeFun G p) := by
  unfold weight
  rw [← Finset.mul_prod_erase G.edgeFinset _ e₀.2, ← Finset.mul_prod_erase G.edgeFinset _ e₀.2]
  have h1 : ofEdgeFun G (Function.update p e₀ k) e₀.1 = k := by
    rw [ofEdgeFun_update, ite_eq_left rfl]
  have h2 : ofEdgeFun G p e₀.1 = 0 := by
    unfold ofEdgeFun; rw [dite_eq_left e₀.2]; exact hp
  rw [h1, h2, Function.update_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  refine congrArg ((β * s) ^ k / (k ! : ℝ) * ·) (Finset.prod_congr rfl fun f hf => ?_)
  have hne := Finset.ne_of_mem_erase hf
  rw [Function.update_of_ne hne, ofEdgeFun_update, ite_eq_right hne]

/-- The sources see a current only modulo `2`. -/
lemma sources_eq_of_mod_two {n n' : Current V} (h : ∀ f, n f % 2 = n' f % 2) :
    Sharpness.sources G n = Sharpness.sources G n' := by
  ext x
  simp only [Sharpness.mem_sources, Nat.odd_iff]
  unfold Sharpness.incidentFlux
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (s := G.edgeFinset.filter fun e => x ∈ e) (f := n')]
  simp_rw [h]

lemma ofEdgeFun_update_mod_two (p : ↥G.edgeFinset → ℕ) (e₀ : ↥G.edgeFinset) {k k' : ℕ}
    (hk : k % 2 = k' % 2) (f : Sym2 V) :
    ofEdgeFun G (Function.update p e₀ k) f % 2 = ofEdgeFun G (Function.update p e₀ k') f % 2 := by
  rw [ofEdgeFun_update, ofEdgeFun_update]
  split_ifs <;> simp [hk]

/-- An event that sees the value on `e₀` only through its positivity. -/
def EdgeSupportInv (e₀ : Sym2 V) (P : Current V → Prop) : Prop :=
  ∀ m m' : Current V, (∀ f, f ≠ e₀ → m f = m' f) → (0 < m e₀ ↔ 0 < m' e₀) → (P m ↔ P m')

/-- The summand of `doubleCurrentEventSum`. -/
noncomputable def dceTerm (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] (pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) : ℝ :=
  (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
    * (if Sharpness.sources G (ofEdgeFun G pq.2) = B then weight G β J (ofEdgeFun G pq.2) else 0)
    * (if P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) then 1 else 0)

lemma dce_eq_tsum_dceTerm (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] :
    doubleCurrentEventSum G β J A B P = ∑' pq, dceTerm G β J A B P pq := rfl

/-- The `s`-free part of a summand: the currents vanish on `e₀`, the sources and the event are
read with the values `k, l` placed on `e₀`. -/
noncomputable def edgeRestTerm (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] (e₀ : ↥G.edgeFinset) (k l : ℕ)
    (pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) : ℝ :=
  (if Sharpness.sources G (ofEdgeFun G (Function.update pq.1 e₀ k)) = A
      then weight G β J (ofEdgeFun G pq.1) else 0)
    * (if Sharpness.sources G (ofEdgeFun G (Function.update pq.2 e₀ l)) = B
        then weight G β J (ofEdgeFun G pq.2) else 0)
    * (if P (fun e => ofEdgeFun G (Function.update pq.1 e₀ k) e +
        ofEdgeFun G (Function.update pq.2 e₀ l) e) then 1 else 0)

/-- **The coefficient of one state class of `e₀`:** the sum over the pairs of currents vanishing
on `e₀`, with representative values `k, l` on `e₀`. It does not depend on `J e₀`. -/
noncomputable def edgeRestCoeff (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] (e₀ : ↥G.edgeFinset) (k l : ℕ) : ℝ :=
  ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
    if pq.1 e₀ = 0 ∧ pq.2 e₀ = 0 then edgeRestTerm G β J A B P e₀ k l pq else 0

/-- A summand at `(k, l)` on `e₀` is `(βs)^k/k! (βs)^l/l!` times the rest term of any
representative of the class of `(k, l)`. -/
lemma dceTerm_split {β s : ℝ} {J : Sym2 V → ℝ} {A B : Finset V} {P : Current V → Prop}
    [DecidablePred P] {e₀ : ↥G.edgeFinset} (hP : EdgeSupportInv e₀.1 P)
    (pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) (hpq : pq.1 e₀ = 0 ∧ pq.2 e₀ = 0)
    {k l k' l' : ℕ} (hk : k % 2 = k' % 2) (hl : l % 2 = l' % 2)
    (hpos : 0 < k + l ↔ 0 < k' + l') :
    dceTerm G β (Function.update J e₀.1 s) A B P
        (Function.update pq.1 e₀ k, Function.update pq.2 e₀ l) =
      (β * s) ^ k / (k ! : ℝ) * ((β * s) ^ l / (l ! : ℝ)) *
        edgeRestTerm G β J A B P e₀ k' l' pq := by
  unfold dceTerm edgeRestTerm
  dsimp only
  rw [weight_update_split G β s J e₀ pq.1 hpq.1, weight_update_split G β s J e₀ pq.2 hpq.2]
  have hA := sources_eq_of_mod_two G (ofEdgeFun_update_mod_two G pq.1 e₀ hk)
  have hB := sources_eq_of_mod_two G (ofEdgeFun_update_mod_two G pq.2 e₀ hl)
  have hE : P (fun e => ofEdgeFun G (Function.update pq.1 e₀ k) e +
        ofEdgeFun G (Function.update pq.2 e₀ l) e) ↔
      P (fun e => ofEdgeFun G (Function.update pq.1 e₀ k') e +
        ofEdgeFun G (Function.update pq.2 e₀ l') e) := by
    refine hP _ _ (fun f hf => ?_) ?_
    · simp only [ofEdgeFun_update, ite_eq_right hf]
    · simp only [ofEdgeFun_update]
      exact hpos
  simp only [hA, hB, hE]
  split_ifs <;> ring

/-! ## B. The five state classes of `e₀` -/

/-- `x^k / k!`. -/
noncomputable def expTerm (x : ℝ) (k : ℕ) : ℝ := x ^ k / (k ! : ℝ)

/-- `x^k / k!` on even `k`, else `0`. -/
noncomputable def evenTerm (x : ℝ) (k : ℕ) : ℝ := if Even k then expTerm x k else 0

/-- `x^k / k!` on odd `k`, else `0`. -/
noncomputable def oddTerm (x : ℝ) (k : ℕ) : ℝ := if Odd k then expTerm x k else 0

lemma summable_norm_expTerm (x : ℝ) : Summable fun k => ‖expTerm x k‖ := by
  refine (Real.summable_pow_div_factorial |x|).congr fun k => ?_
  unfold expTerm
  rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]

lemma summable_norm_evenTerm (x : ℝ) : Summable fun k => ‖evenTerm x k‖ :=
  (summable_norm_expTerm x).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
    unfold evenTerm; split_ifs <;> simp

lemma summable_norm_oddTerm (x : ℝ) : Summable fun k => ‖oddTerm x k‖ :=
  (summable_norm_expTerm x).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
    unfold oddTerm; split_ifs <;> simp

lemma tsum_evenTerm (x : ℝ) : ∑' k, evenTerm x k = Real.cosh x := by
  refine HasSum.tsum_eq ?_
  have h := Real.hasSum_cosh x
  rw [← (show Function.Injective fun n : ℕ => 2 * n from
    fun a b h => by simpa using h).hasSum_iff]
  · convert h using 1
    funext n
    simp [evenTerm, expTerm]
  · rintro k hk
    unfold evenTerm
    rw [ite_eq_right]
    rintro ⟨m, rfl⟩
    exact hk ⟨m, by ring⟩

lemma tsum_oddTerm (x : ℝ) : ∑' k, oddTerm x k = Real.sinh x := by
  refine HasSum.tsum_eq ?_
  have h := Real.hasSum_sinh x
  rw [← (show Function.Injective fun n : ℕ => 2 * n + 1 from
    fun a b h => by simpa using h).hasSum_iff]
  · convert h using 1
    funext n
    simp [oddTerm, expTerm]
  · rintro k hk
    unfold oddTerm
    rw [ite_eq_right]
    rintro ⟨m, rfl⟩
    exact hk ⟨m, rfl⟩

/-- `Σ_{k,l} f(k) g(l) = (Σ f)(Σ g)` for norm-summable `f, g`. -/
lemma tsum_prod_mul {f g : ℕ → ℝ} (hf : Summable fun k => ‖f k‖)
    (hg : Summable fun k => ‖g k‖) :
    ∑' kl : ℕ × ℕ, f kl.1 * g kl.2 = (∑' k, f k) * ∑' k, g k :=
  (tsum_mul_tsum_of_summable_norm hf hg).symm

/-- The class weight of `(0,0)`. -/
noncomputable def cls00 (kl : ℕ × ℕ) : ℝ := if kl = (0, 0) then 1 else 0

/-- The class weight of (even, even), not both `0`. -/
noncomputable def clsEE (x : ℝ) (kl : ℕ × ℕ) : ℝ := evenTerm x kl.1 * evenTerm x kl.2 - cls00 kl

/-- The class weight of (odd, even). -/
noncomputable def clsOE (x : ℝ) (kl : ℕ × ℕ) : ℝ := oddTerm x kl.1 * evenTerm x kl.2

/-- The class weight of (even, odd). -/
noncomputable def clsEO (x : ℝ) (kl : ℕ × ℕ) : ℝ := evenTerm x kl.1 * oddTerm x kl.2

/-- The class weight of (odd, odd). -/
noncomputable def clsOO (x : ℝ) (kl : ℕ × ℕ) : ℝ := oddTerm x kl.1 * oddTerm x kl.2

lemma summable_norm_cls00 : Summable fun kl : ℕ × ℕ => ‖cls00 kl‖ := by
  refine summable_of_ne_finset_zero (s := {(0, 0)}) fun kl hkl => ?_
  rw [Finset.mem_singleton] at hkl
  simp [cls00, hkl]

lemma summable_norm_mul {f g : ℕ → ℝ} (hf : Summable fun k => ‖f k‖)
    (hg : Summable fun k => ‖g k‖) : Summable fun kl : ℕ × ℕ => ‖f kl.1 * g kl.2‖ := by
  simpa only [norm_mul] using Summable.mul_norm hf hg

lemma tsum_cls00 : ∑' kl : ℕ × ℕ, cls00 kl = 1 := by
  unfold cls00; rw [tsum_ite_eq]

lemma tsum_clsEE (x : ℝ) : ∑' kl, clsEE x kl = Real.cosh x ^ 2 - 1 := by
  unfold clsEE
  rw [Summable.tsum_sub (summable_norm_mul (summable_norm_evenTerm x)
      (summable_norm_evenTerm x)).of_norm summable_norm_cls00.of_norm,
    tsum_prod_mul (summable_norm_evenTerm x) (summable_norm_evenTerm x), tsum_cls00,
    tsum_evenTerm]
  ring

lemma tsum_clsOE (x : ℝ) : ∑' kl, clsOE x kl = Real.sinh x * Real.cosh x := by
  unfold clsOE
  rw [tsum_prod_mul (summable_norm_oddTerm x) (summable_norm_evenTerm x), tsum_oddTerm,
    tsum_evenTerm]

lemma tsum_clsEO (x : ℝ) : ∑' kl, clsEO x kl = Real.sinh x * Real.cosh x := by
  unfold clsEO
  rw [tsum_prod_mul (summable_norm_evenTerm x) (summable_norm_oddTerm x), tsum_oddTerm,
    tsum_evenTerm, mul_comm]

lemma tsum_clsOO (x : ℝ) : ∑' kl, clsOO x kl = Real.sinh x ^ 2 := by
  unfold clsOO
  rw [tsum_prod_mul (summable_norm_oddTerm x) (summable_norm_oddTerm x), tsum_oddTerm, sq]

/-- Exactly one class holds at each `(k, l)`, carrying the weight `x^k/k! x^l/l!`. -/
lemma expTerm_mul_eq_cls (x : ℝ) (k l : ℕ) (R00 REE ROE REO ROO : ℝ) :
    expTerm x k * expTerm x l *
        (if k = 0 ∧ l = 0 then R00 else if Even k ∧ Even l then REE
          else if Odd k ∧ Even l then ROE else if Even k ∧ Odd l then REO else ROO) =
      cls00 (k, l) * R00 + clsEE x (k, l) * REE + clsOE x (k, l) * ROE +
        clsEO x (k, l) * REO + clsOO x (k, l) * ROO := by
  unfold clsEE clsOE clsEO clsOO evenTerm oddTerm cls00
  dsimp only
  rcases Nat.even_or_odd k with hk | hk <;> rcases Nat.even_or_odd l with hl | hl
  · by_cases h0 : k = 0 ∧ l = 0
    · obtain ⟨rfl, rfl⟩ := h0
      simp [expTerm]
    · have h0' : (k, l) ≠ (0, 0) := fun h => h0 (Prod.mk.inj h)
      simp [h0, h0', hk, hl, Nat.not_odd_iff_even.mpr hk, Nat.not_odd_iff_even.mpr hl]
  · have h0 : ¬ (k = 0 ∧ l = 0) := fun h => by rw [h.2] at hl; exact Nat.not_odd_zero hl
    have h0' : (k, l) ≠ (0, 0) := fun h => h0 (Prod.mk.inj h)
    simp [h0, h0', hk, hl, Nat.not_odd_iff_even.mpr hk, Nat.not_even_iff_odd.mpr hl]
  · have h0 : ¬ (k = 0 ∧ l = 0) := fun h => by rw [h.1] at hk; exact Nat.not_odd_zero hk
    have h0' : (k, l) ≠ (0, 0) := fun h => h0 (Prod.mk.inj h)
    simp [h0, h0', hk, hl, Nat.not_even_iff_odd.mpr hk, Nat.not_odd_iff_even.mpr hl]
  · have h0 : ¬ (k = 0 ∧ l = 0) := fun h => by rw [h.1] at hk; exact Nat.not_odd_zero hk
    have h0' : (k, l) ≠ (0, 0) := fun h => h0 (Prod.mk.inj h)
    simp [h0, h0', hk, hl, Nat.not_even_iff_odd.mpr hk, Nat.not_even_iff_odd.mpr hl]

/-! ## C. The closed form -/

/-- The rest term is bounded by the product of the two weights. -/
lemma norm_edgeRestTerm_le (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] (e₀ : ↥G.edgeFinset) (k l : ℕ)
    (pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :
    ‖edgeRestTerm G β J A B P e₀ k l pq‖ ≤
      ‖weight G β J (ofEdgeFun G pq.1)‖ * ‖weight G β J (ofEdgeFun G pq.2)‖ := by
  unfold edgeRestTerm
  rw [norm_mul, norm_mul]
  refine (mul_le_of_le_one_right (by positivity) (by split_ifs <;> simp)).trans ?_
  exact mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp) (norm_nonneg _)
    (norm_nonneg _)

lemma summable_norm_edgeRestTerm (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (P : Current V → Prop) [DecidablePred P] (e₀ : ↥G.edgeFinset) (k l : ℕ) :
    Summable fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ‖edgeRestTerm G β J A B P e₀ k l pq‖ :=
  (Summable.mul_norm (summable_norm_weight_ofEdgeFun G β J)
      (summable_norm_weight_ofEdgeFun G β J)).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun pq => by
      have h := norm_edgeRestTerm_le G β J A B P e₀ k l pq
      simpa only [norm_norm, norm_mul] using h

/-- **Single-edge closed form.** For an event that sees `e₀` only through positivity, with
`x = β s`:
`Z^{A,B}_{J[e₀ ↦ s]}[P] = C₀₀ + C_ee (cosh² x - 1) + (C_oe + C_eo) sinh x cosh x + C_oo sinh² x`,
the coefficients `C` being the `s`-free `edgeRestCoeff` with representatives `(0,0)`, `(2,0)`,
`(1,0)`, `(0,1)`, `(1,1)`. -/
theorem dce_update_closedForm (β s : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (P : Current V → Prop) [DecidablePred P] (e₀ : ↥G.edgeFinset) (hP : EdgeSupportInv e₀.1 P) :
    doubleCurrentEventSum G β (Function.update J e₀.1 s) A B P =
      edgeRestCoeff G β J A B P e₀ 0 0 +
        edgeRestCoeff G β J A B P e₀ 2 0 * (Real.cosh (β * s) ^ 2 - 1) +
        (edgeRestCoeff G β J A B P e₀ 1 0 + edgeRestCoeff G β J A B P e₀ 0 1) *
          (Real.sinh (β * s) * Real.cosh (β * s)) +
        edgeRestCoeff G β J A B P e₀ 1 1 * Real.sinh (β * s) ^ 2 := by
  set x := β * s with hx
  -- the rest terms on the subtype of pairs vanishing on `e₀`
  let Sb := {pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) // pq.1 e₀ = 0 ∧ pq.2 e₀ = 0}
  let R : ℕ → ℕ → Sb → ℝ := fun k l pq => edgeRestTerm G β J A B P e₀ k l pq.1
  have hRs : ∀ k l, Summable fun pq : Sb => ‖R k l pq‖ := fun k l =>
    (summable_norm_edgeRestTerm G β J A B P e₀ k l).subtype _
  have hRc : ∀ k l, ∑' pq : Sb, R k l pq = edgeRestCoeff G β J A B P e₀ k l := fun k l => by
    unfold edgeRestCoeff
    rw [show (∑' pq : Sb, R k l pq) = ∑' pq : ↥{pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) |
      pq.1 e₀ = 0 ∧ pq.2 e₀ = 0}, edgeRestTerm G β J A B P e₀ k l pq from rfl, _root_.tsum_subtype]
    refine tsum_congr fun pq => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  -- the summand after the split
  have hterm : ∀ y : (ℕ × ℕ) × Sb,
      dceTerm G β (Function.update J e₀.1 s) A B P (edgeSplitEquiv G e₀ y) =
        cls00 y.1 * R 0 0 y.2 + clsEE x y.1 * R 2 0 y.2 + clsOE x y.1 * R 1 0 y.2 +
          clsEO x y.1 * R 0 1 y.2 + clsOO x y.1 * R 1 1 y.2 := by
    rintro ⟨⟨k, l⟩, pq⟩
    rw [← expTerm_mul_eq_cls]
    change dceTerm G β (Function.update J e₀.1 s) A B P
      (Function.update pq.1.1 e₀ k, Function.update pq.1.2 e₀ l) = _
    have hpq := pq.2
    rcases Nat.even_or_odd k with hk | hk <;> rcases Nat.even_or_odd l with hl | hl
    · by_cases h0 : k = 0 ∧ l = 0
      · obtain ⟨rfl, rfl⟩ := h0
        rw [ite_eq_left ⟨rfl, rfl⟩, dceTerm_split G hP pq.1 hpq rfl rfl Iff.rfl]
        rfl
      · rw [ite_eq_right h0, ite_eq_left ⟨hk, hl⟩, dceTerm_split G hP pq.1 hpq (k' := 2) (l' := 0)
          (by rw [Nat.even_iff.mp hk]) (by rw [Nat.even_iff.mp hl]) ?_]
        · rfl
        · constructor
          · intro _; norm_num
          · intro _; omega
    · have h0 : ¬ (k = 0 ∧ l = 0) := fun h => by rw [h.2] at hl; exact Nat.not_odd_zero hl
      rw [ite_eq_right h0, ite_eq_right (fun h => Nat.not_even_iff_odd.mpr hl h.2),
        ite_eq_right (fun h => Nat.not_even_iff_odd.mpr hl h.2), ite_eq_left ⟨hk, hl⟩,
        dceTerm_split G hP pq.1 hpq (k' := 0) (l' := 1) (by rw [Nat.even_iff.mp hk])
          (by rw [Nat.odd_iff.mp hl]) ?_]
      · rfl
      · have := hl.pos; constructor <;> intro <;> omega
    · have h0 : ¬ (k = 0 ∧ l = 0) := fun h => by rw [h.1] at hk; exact Nat.not_odd_zero hk
      rw [ite_eq_right h0, ite_eq_right (fun h => Nat.not_even_iff_odd.mpr hk h.1),
        ite_eq_left ⟨hk, hl⟩,
        dceTerm_split G hP pq.1 hpq (k' := 1) (l' := 0) (by rw [Nat.odd_iff.mp hk])
          (by rw [Nat.even_iff.mp hl]) ?_]
      · rfl
      · have := hk.pos; constructor <;> intro <;> omega
    · have h0 : ¬ (k = 0 ∧ l = 0) := fun h => by rw [h.1] at hk; exact Nat.not_odd_zero hk
      rw [ite_eq_right h0, ite_eq_right (fun h => Nat.not_even_iff_odd.mpr hk h.1),
        ite_eq_right (fun h => Nat.not_even_iff_odd.mpr hl h.2),
        ite_eq_right (fun h => Nat.not_even_iff_odd.mpr hk h.1),
        dceTerm_split G hP pq.1 hpq (k' := 1) (l' := 1) (by rw [Nat.odd_iff.mp hk])
          (by rw [Nat.odd_iff.mp hl]) ?_]
      · rfl
      · have := hk.pos; constructor <;> intro <;> omega
  -- each class term is a product over `(ℕ × ℕ) × Sb`
  have hprod : ∀ (c : ℕ × ℕ → ℝ), Summable (fun kl => ‖c kl‖) → ∀ k l,
      Summable (fun y : (ℕ × ℕ) × Sb => c y.1 * R k l y.2) ∧
        ∑' y : (ℕ × ℕ) × Sb, c y.1 * R k l y.2 =
          (∑' kl, c kl) * edgeRestCoeff G β J A B P e₀ k l := by
    intro c hc k l
    refine ⟨(Summable.mul_norm hc (hRs k l)).of_norm_bounded (fun y => ?_), ?_⟩
    · rw [norm_mul]
    · rw [← hRc, tsum_mul_tsum_of_summable_norm hc (hRs k l)]
  have h00 := hprod cls00 summable_norm_cls00 0 0
  have hEE := hprod (clsEE x) ((summable_norm_mul (summable_norm_evenTerm x)
    (summable_norm_evenTerm x)).of_norm.sub summable_norm_cls00.of_norm |>.norm) 2 0
  have hOE := hprod (clsOE x) (summable_norm_mul (summable_norm_oddTerm x)
    (summable_norm_evenTerm x)) 1 0
  have hEO := hprod (clsEO x) (summable_norm_mul (summable_norm_evenTerm x)
    (summable_norm_oddTerm x)) 0 1
  have hOO := hprod (clsOO x) (summable_norm_mul (summable_norm_oddTerm x)
    (summable_norm_oddTerm x)) 1 1
  rw [dce_eq_tsum_dceTerm, ← (edgeSplitEquiv G e₀).tsum_eq]
  simp_rw [hterm]
  rw [Summable.tsum_add (((h00.1.add hEE.1).add hOE.1).add hEO.1) hOO.1,
    Summable.tsum_add ((h00.1.add hEE.1).add hOE.1) hEO.1,
    Summable.tsum_add (h00.1.add hEE.1) hOE.1, Summable.tsum_add h00.1 hEE.1,
    h00.2, hEE.2, hOE.2, hEO.2, hOO.2, tsum_cls00, tsum_clsEE, tsum_clsOE, tsum_clsEO,
    tsum_clsOO]
  ring

/-- The closed form as a function of the coupling. -/
noncomputable def edgeClosedForm (β : ℝ) (C00 Cee Coe Ceo Coo : ℝ) (s : ℝ) : ℝ :=
  C00 + Cee * (Real.cosh (β * s) ^ 2 - 1) +
    (Coe + Ceo) * (Real.sinh (β * s) * Real.cosh (β * s)) + Coo * Real.sinh (β * s) ^ 2

/-- **The derivative of the closed form**, from `Real.hasDerivAt_sinh`/`cosh` only. -/
theorem hasDerivAt_edgeClosedForm (β C00 Cee Coe Ceo Coo s : ℝ) :
    HasDerivAt (edgeClosedForm β C00 Cee Coe Ceo Coo)
      (β * (2 * Cee * Real.cosh (β * s) * Real.sinh (β * s) +
        (Coe + Ceo) * (Real.cosh (β * s) ^ 2 + Real.sinh (β * s) ^ 2) +
        2 * Coo * Real.sinh (β * s) * Real.cosh (β * s))) s := by
  have hl : HasDerivAt (fun s => β * s) β s := by
    simpa using (hasDerivAt_id s).const_mul β
  have hc := (Real.hasDerivAt_cosh (β * s)).comp s hl
  have hs := (Real.hasDerivAt_sinh (β * s)).comp s hl
  have h := (((hasDerivAt_const s C00).add (((hc.pow 2).sub_const 1).const_mul Cee)).add
    ((hs.mul hc).const_mul (Coe + Ceo))).add ((hs.pow 2).const_mul Coo)
  convert h using 1
  · funext t
    simp only [edgeClosedForm, Pi.add_apply, Function.comp_apply, Pi.pow_apply, Pi.mul_apply]
  · simp only [Function.comp_apply]
    push_cast
    ring

/-- **`HasDerivAt` of a double-current event sum in one coupling**, with no `tsum`
differentiation. -/
theorem hasDerivAt_dce_update (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (P : Current V → Prop) [DecidablePred P] (e₀ : ↥G.edgeFinset) (hP : EdgeSupportInv e₀.1 P)
    (s : ℝ) :
    HasDerivAt (fun s => doubleCurrentEventSum G β (Function.update J e₀.1 s) A B P)
      (β * (2 * edgeRestCoeff G β J A B P e₀ 2 0 * Real.cosh (β * s) * Real.sinh (β * s) +
        (edgeRestCoeff G β J A B P e₀ 1 0 + edgeRestCoeff G β J A B P e₀ 0 1) *
          (Real.cosh (β * s) ^ 2 + Real.sinh (β * s) ^ 2) +
        2 * edgeRestCoeff G β J A B P e₀ 1 1 * Real.sinh (β * s) * Real.cosh (β * s))) s := by
  have h := hasDerivAt_edgeClosedForm β (edgeRestCoeff G β J A B P e₀ 0 0)
    (edgeRestCoeff G β J A B P e₀ 2 0) (edgeRestCoeff G β J A B P e₀ 1 0)
    (edgeRestCoeff G β J A B P e₀ 0 1) (edgeRestCoeff G β J A B P e₀ 1 1) s
  convert h using 1
  funext t
  rw [dce_update_closedForm G β t J A B P e₀ hP]
  rfl

end ClosedForm

/-! ## D. The cluster event sees one edge only through positivity -/

section Cluster

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma currentSubgraph_eq_of_pos_iff {m m' : Current V} (h : ∀ f, 1 ≤ m f ↔ 1 ≤ m' f) :
    currentSubgraph G m = currentSubgraph G m' := by
  ext x y
  simp only [currentSubgraph_adj, h]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma edgeSupportInv_notConnComp (e₀ : Sym2 V) (w : V) (S : Finset V) :
    EdgeSupportInv e₀ (fun m => notConnComp G m w = S) := by
  intro m m' hoff hpos
  have h : ∀ f, 1 ≤ m f ↔ 1 ≤ m' f := fun f => by
    by_cases hf : f = e₀
    · subst hf; exact hpos
    · rw [hoff f hf]
  have hc : notConnComp G m w = notConnComp G m' w := by
    unfold notConnComp CurrentConnected
    rw [currentSubgraph_eq_of_pos_iff G h]
  change notConnComp G m w = S ↔ notConnComp G m' w = S
  rw [hc]

/-- **The cluster weights are differentiable in one coupling.** -/
theorem differentiable_mpMu_update (β : ℝ) (J : Sym2 V → ℝ) (e₀ : ↥G.edgeFinset) (w : V)
    (S : Finset V) : Differentiable ℝ fun s => mpMu G β (Function.update J e₀.1 s) w S :=
  fun s => (hasDerivAt_dce_update G β J ∅ ∅ _ e₀ (edgeSupportInv_notConnComp G e₀.1 w S)
    s).differentiableAt

end Cluster

/-! ## E. The spin side is differentiable in one coupling -/

section SpinSide

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
lemma differentiable_update_apply (J : Sym2 V → ℝ) (e₀ e : Sym2 V) :
    Differentiable ℝ fun s : ℝ => Function.update J e₀ s e := by
  by_cases h : e = e₀
  · subst h
    simp only [Function.update_self]
    exact fun s => differentiableAt_id
  · simpa only [Function.update_of_ne h] using differentiable_const (J e)

/-- A coupling path, differentiable coupling by coupling. -/
def DiffPath (K : ℝ → Sym2 V → ℝ) : Prop := ∀ e, Differentiable ℝ fun s => K s e

omit [Fintype V] in
lemma diffPath_update (J : Sym2 V → ℝ) (e₀ : Sym2 V) :
    DiffPath fun s => Function.update J e₀ s := fun e => differentiable_update_apply J e₀ e

lemma diffPath_couplingIn {K : ℝ → Sym2 V → ℝ} (hK : DiffPath K) (S : Finset V) :
    DiffPath fun s => couplingIn (K s) S := fun e => by
  unfold couplingIn
  by_cases h : edgeInside S e
  · simpa only [ite_eq_left h] using hK e
  · simpa only [ite_eq_right h] using differentiable_const (0 : ℝ)

omit [DecidableEq V] in
lemma differentiable_boltzmannJ {K : ℝ → Sym2 V → ℝ} (hK : DiffPath K) (β : ℝ)
    (σ : ConfigSpace V) : Differentiable ℝ fun s => boltzmannJ G β (K s) σ := by
  unfold boltzmannJ
  exact ((Differentiable.fun_sum fun e _ => (hK e).mul_const _).const_mul β).exp

lemma differentiable_expectationJ {K : ℝ → Sym2 V → ℝ} (hK : DiffPath K) (β : ℝ)
    (A : Finset V) : Differentiable ℝ fun s => expectationJ G β (K s) A := by
  unfold expectationJ partitionJ
  refine Differentiable.div (Differentiable.fun_sum fun σ _ =>
      (differentiable_boltzmannJ G hK β σ).const_mul _)
    (Differentiable.fun_sum fun σ _ => differentiable_boltzmannJ G hK β σ) fun s => ?_
  exact (partitionJ_pos G β (K s)).ne'

lemma differentiable_currentSum_empty {K : ℝ → Sym2 V → ℝ} (hK : DiffPath K) (β : ℝ) :
    Differentiable ℝ fun s => currentSum G β (K s) ∅ := by
  have h : ∀ s, currentSum G β (K s) ∅ =
      partitionJ G β (K s) / (2 : ℝ) ^ Fintype.card V := fun s => by
    rw [partitionJ_eq_currentSum, mul_div_cancel_left₀ _ (by positivity)]
  simp_rw [h]
  unfold partitionJ
  exact (Differentiable.fun_sum fun σ _ => differentiable_boltzmannJ G hK β σ).div_const _

lemma differentiable_mpG {K : ℝ → Sym2 V → ℝ} (hK : DiffPath K) (β : ℝ) (S : Finset V)
    (a b : V) : Differentiable ℝ fun s => mpG G β (K s) S a b := by
  unfold mpG
  by_cases h : a ∈ S ∧ b ∈ S
  · simp only [ite_eq_left h]
    exact differentiable_expectationJ G (diffPath_couplingIn hK S) β _
  · simp only [ite_eq_right h]
    exact differentiable_const _

/-- **The normalized `k = 2` slack is differentiable in the coupling of an edge.** -/
theorem differentiable_k2NSlack_update (β : ℝ) (J : Sym2 V → ℝ) (e₀ : ↥G.edgeFinset)
    (x u y w : V) :
    Differentiable ℝ fun s => k2NSlack G β (Function.update J e₀.1 s) x u y w := by
  have hK := diffPath_update J e₀.1
  unfold k2NSlack k3SlackSum
  refine Differentiable.div (Differentiable.fun_sum fun S _ => ?_)
    ((differentiable_currentSum_empty G hK β).pow 2) fun s =>
      (pow_pos (currentSum_empty_pos G β _) 2).ne'
  refine (differentiable_mpMu_update G β J e₀ w S).mul (Differentiable.mul ?_ ?_)
  · exact (differentiable_expectationJ G hK β _).sub (differentiable_mpG G hK β S x u)
  · exact (differentiable_expectationJ G hK β _).sub (differentiable_mpG G hK β S u y)

end SpinSide

/-! ## F. Couplings of non-edges do not enter -/

section Congr

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma weight_congr {J J' : Sym2 V → ℝ} (h : ∀ e ∈ G.edgeFinset, J e = J' e) (β : ℝ)
    (n : Current V) : weight G β J n = weight G β J' n := by
  unfold weight
  exact Finset.prod_congr rfl fun e he => by rw [h e he]

omit [DecidableEq V] in
lemma boltzmannJ_congr {J J' : Sym2 V → ℝ} (h : ∀ e ∈ G.edgeFinset, J e = J' e) (β : ℝ)
    (σ : ConfigSpace V) : boltzmannJ G β J σ = boltzmannJ G β J' σ := by
  unfold boltzmannJ
  rw [Finset.sum_congr rfl fun e he => by rw [h e he]]

lemma expectationJ_congr {J J' : Sym2 V → ℝ} (h : ∀ e ∈ G.edgeFinset, J e = J' e) (β : ℝ)
    (A : Finset V) : expectationJ G β J A = expectationJ G β J' A := by
  unfold expectationJ partitionJ
  simp_rw [boltzmannJ_congr G h β]

lemma currentSum_congr {J J' : Sym2 V → ℝ} (h : ∀ e ∈ G.edgeFinset, J e = J' e) (β : ℝ)
    (A : Finset V) : currentSum G β J A = currentSum G β J' A := by
  unfold currentSum
  simp_rw [weight_congr G h β]

lemma dce_congr {J J' : Sym2 V → ℝ} (h : ∀ e ∈ G.edgeFinset, J e = J' e) (β : ℝ)
    (A B : Finset V) (P : Current V → Prop) [DecidablePred P] :
    doubleCurrentEventSum G β J A B P = doubleCurrentEventSum G β J' A B P := by
  unfold doubleCurrentEventSum
  simp_rw [weight_congr G h β]

/-- **Only the couplings of edges enter the normalized slack.** -/
theorem k2NSlack_congr {J J' : Sym2 V → ℝ} (h : ∀ e ∈ G.edgeFinset, J e = J' e) (β : ℝ)
    (x u y w : V) : k2NSlack G β J x u y w = k2NSlack G β J' x u y w := by
  have hS : ∀ S : Finset V, ∀ e ∈ G.edgeFinset, couplingIn J S e = couplingIn J' S e :=
    fun S e he => by unfold couplingIn; rw [h e he]
  unfold k2NSlack k3SlackSum mpMu mpG twoPt
  simp_rw [dce_congr G h β, expectationJ_congr G h β, currentSum_congr G h β,
    fun S => expectationJ_congr G (hS S) β]

end Congr

/-! ## G. The reduction to the derivative at the current coupling -/

/-- The derivative `D_e(J)` of the normalized `k = 2` slack in the coupling of `e`, at the current
coupling (`r = 0` in `J[e ↦ J e + r]`). For an edge it is a true derivative
(`differentiable_k2NSlack_update`). -/
noncomputable def k2SlackEdgeDeriv {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (β : ℝ) (J : Sym2 W → ℝ) (x u y w : W) (e : Sym2 W) : ℝ :=
  deriv (fun r => k2NSlack H β (Function.update J e (J e + r)) x u y w) 0

/-- **Named Prop (P35-C22-deriv): the single-edge derivative of the normalized `k = 2` slack is
nonnegative.** On every finite ferromagnetic graph, for every edge `e`, `D_e(J) ≥ 0`. Held for
review; not proved here. -/
def K2SlackDerivZeroNonneg : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ (x u y w : W) (e : Sym2 W), e ∈ H.edgeFinset → 0 ≤ k2SlackEdgeDeriv H β J x u y w e

/-- **`K2SlackEdgeDelMono` from the derivative Prop (0 further Props).** Along
`s ↦ J[e ↦ s]`, `s ∈ [0, J e]`, every point is ferromagnetic and its derivative is the Prop's
`D_e` at that point; the slack is therefore monotone on `[0, J e]`. -/
theorem k2SlackEdgeDelMono_of_derivZero (hD : K2SlackDerivZeroNonneg) : K2SlackEdgeDelMono := by
  intro W _ _ H _ β J hβ hJ x u y w e
  by_cases he : e ∈ H.edgeFinset
  · set f : ℝ → ℝ := fun s => k2NSlack H β (Function.update J e s) x u y w with hf
    have hdiff : Differentiable ℝ f :=
      differentiable_k2NSlack_update H β J ⟨e, he⟩ x u y w
    have hmono : MonotoneOn f (Set.Icc 0 (J e)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (J e)) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun s hs => ?_
      rw [interior_Icc] at hs
      have hJs : ∀ f ∈ H.edgeFinset, 0 ≤ Function.update J e s f := fun f hf => by
        by_cases h : f = e
        · subst h; rw [Function.update_self]; exact hs.1.le
        · rw [Function.update_of_ne h]; exact hJ f hf
      have h := hD W H β (Function.update J e s) hβ hJs x u y w e he
      unfold k2SlackEdgeDeriv at h
      simp only [Function.update_self, Function.update_idem] at h
      change 0 ≤ deriv (fun r => f (s + r)) 0 at h
      rw [deriv_comp_const_add, add_zero] at h
      exact h
    have h0 := hmono ⟨le_rfl, hJ e he⟩ ⟨hJ e he, le_rfl⟩ (hJ e he)
    simpa only [hf, Function.update_eq_self] using h0
  · refine le_of_eq (k2NSlack_congr H (fun f hf => ?_) β x u y w)
    rw [Function.update_of_ne (fun h : f = e => he (h ▸ hf))]

/-- **Core 2 (`K3Perm6Bound 1`) from the derivative Prop.** -/
theorem k3Perm6Bound_one_of_derivZero (hD : K2SlackDerivZeroNonneg) : K3Perm6Bound 1 :=
  k3Perm6Bound_one_of_edgeDel (k2SlackEdgeDelMono_of_derivZero hD)

end Triviality
end Ising
end StatMech
