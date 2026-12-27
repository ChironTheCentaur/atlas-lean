/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.NewmanGaussianity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Newman's Sub-Gaussian Bound for Block Spins of a Ferromagnetic Ising Model

For a ferromagnetic Ising model on a finite graph at zero field and `β ≥ 0`, and any vertex
set `A` with magnetization `M_A = ∑_{x ∈ A} σ_x`,

  `⟨exp (t M_A)⟩ ≤ exp (t² ⟨M_A²⟩ / 2)`  for every real `t`  (`setMagnetization_mgf_le`).

This is Newman's sub-Gaussian bound (C. M. Newman, *Inequalities for Ising models and field
theories which obey the Lee–Yang theorem*, Comm. Math. Phys. 41 (1975)). The library's
`ADCInfiniteVolumeBoxCLT` notes that the block-spin form of this bound was missing; this file
supplies it.

## Route

* **A.** The weighted Lee–Yang polynomial `P(q) = ∑_σ w(σ) q^{∑_{σ_x=-1} n_x}` for integer
  weights `n ≥ 1` has no zeros in `|q| < 1` (from the multivariate Asano contraction already in
  `LeeYang/`) and satisfies `q^D P(q⁻¹) = P(q)` (spin flip).
* **B.** Hence every root lies on the unit circle and is `≠ 1`.
* **C.** Product formula `⟨e^{tS}⟩² = ∏_ζ (1 + b(ζ) sinh² t)` with `b(ζ) = 2/(1 - Re ζ) > 0`,
  for the weighted spin `S = ∑ n_x σ_x`.
* **D.** `1 + x ≤ eˣ` and the `t → 0` limit give `∑ b(ζ) ≤ ⟨S²⟩`, so
  `⟨e^{tS}⟩ ≤ exp (⟨S²⟩ sinh² t / 2)` (`blockMGF_le_exp_sinh`).
* **E.** Weights `N` on `A` and `1` off `A`, at `t/N`, then `N → ∞`.
-/

@[expose] public section

namespace StatMech.Ising.Scaling

open Finset Polynomial Filter Topology
open StatMech.LeeYang StatMech.Ising

noncomputable local instance newmanPropDecidable (P : Prop) : Decidable P :=
  Classical.propDecidable P

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## A. The weighted Lee–Yang polynomial -/

/-- The weighted number of minus spins `∑_{x : σ_x = -1} n_x`. -/
def weightedMinusCount (n : V → ℕ) (s : ConfigSpace V) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x => s x = false), n x

/-- The weighted Lee–Yang polynomial `∑_σ exp (β ∑_e σ_x σ_y) X^{∑_{σ_x = -1} n_x}`. -/
noncomputable def weightedLeeYangPolynomial (β : ℝ) (n : V → ℕ) : ℂ[X] :=
  ∑ s : ConfigSpace V,
    Polynomial.C (zeroFieldInteractionWeight G β s : ℂ) *
      Polynomial.X ^ weightedMinusCount n s

lemma eval_weightedLeeYangPolynomial (β : ℝ) (n : V → ℕ) (q : ℂ) :
    (weightedLeeYangPolynomial G β n).eval q =
      ∑ s : ConfigSpace V,
        (zeroFieldInteractionWeight G β s : ℂ) * q ^ weightedMinusCount n s := by
  simp [weightedLeeYangPolynomial, Polynomial.eval_finsetSum]

omit [DecidableEq V] in
lemma weightedMinusCount_flip (n : V → ℕ) (s : ConfigSpace V) :
    weightedMinusCount n (leeYangFlip s) = (∑ x, n x) - weightedMinusCount n s := by
  have h := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun x : V => s x = false) (f := n)
  have hflip : (Finset.univ.filter fun x : V => leeYangFlip s x = false) =
      Finset.univ.filter fun x : V => ¬ s x = false := by
    ext x
    cases hx : s x <;> simp [hx]
  unfold weightedMinusCount
  rw [hflip]
  omega

omit [DecidableEq V] in
lemma weightedMinusCount_le (n : V → ℕ) (s : ConfigSpace V) :
    weightedMinusCount n s ≤ ∑ x, n x :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- The weighted anchor point: anchor `v` gets `q ^ n v`, every half-edge variable gets `0`. -/
def weightedAnchorPoint (n : V → ℕ) (q : ℂ) : LeeYangVar G → ℂ
  | Sum.inl v => q ^ n v
  | Sum.inr _ => 0

omit [DecidableEq V] in
lemma leeYangMonomial_anchorSupport_weighted (n : V → ℕ) (sigma : V → Bool) (q : ℂ) :
    leeYangMonomial (leeYangAnchorSupport G sigma) (weightedAnchorPoint G n q) =
      q ^ (∑ v ∈ Finset.univ.filter (fun v => sigma v = true), n v) := by
  unfold leeYangMonomial leeYangAnchorSupport weightedAnchorPoint
  rw [Finset.prod_filter]
  simp only [Fintype.prod_sum_type]
  simp only [Finset.prod_const, one_pow, ite_false, mul_one]
  rw [← Finset.prod_filter, Finset.prod_pow_eq_pow_sum]

lemma leeYangContractedProduct_weighted (β : ℝ) (n : V → ℕ) (q : ℂ) :
    (Real.exp (β * G.edgeFinset.card) : ℂ) *
        leeYangContractedProduct G β (weightedAnchorPoint G n q) =
      (weightedLeeYangPolynomial G β n).eval q := by
  rw [leeYangContractedProduct_eq_sum_sigma, Finset.mul_sum,
    eval_weightedLeeYangPolynomial]
  let F : ConfigSpace V → ℂ := fun sigma ↦
    (Real.exp (β * G.edgeFinset.card) : ℂ) *
      (leeYangChoiceWeight G β (sigma, leeYangTauOf G sigma) *
        leeYangMonomial (leeYangAnchorSupport G sigma) (weightedAnchorPoint G n q))
  change (∑ sigma : ConfigSpace V, F sigma) = _
  rw [show (∑ sigma : ConfigSpace V, F sigma) =
      ∑ s : ConfigSpace V, F (leeYangFlipEquiv s) by
        simpa using (Equiv.sum_comp leeYangFlipEquiv F).symm]
  apply Finset.sum_congr rfl
  intro s _
  have hcount :
      (∑ v ∈ Finset.univ.filter (fun v => leeYangFlip s v = true), n v) =
        weightedMinusCount n s := by
    unfold weightedMinusCount
    congr 1
  have hweight :
      (Real.exp (β * G.edgeFinset.card) : ℂ) *
          leeYangChoiceWeight G β (leeYangFlip s, leeYangTauOf G (leeYangFlip s)) =
        (zeroFieldInteractionWeight G β s : ℂ) := by
    rw [leeYangChoiceWeight_eq_ofReal, ← Complex.ofReal_mul,
      exp_card_mul_leeYangRealChoiceWeight, zeroFieldInteractionWeight_flip]
  simp only [F, leeYangFlipEquiv_apply]
  rw [← mul_assoc, hweight, leeYangMonomial_anchorSupport_weighted, hcount]

/-- **Weighted Lee–Yang theorem, inside the disk.** If every weight is at least `1`, the weighted
polynomial has no zero in the open unit disk. -/
lemma weightedLeeYang_ne_zero_of_norm_lt_one {β : ℝ} (hβ : 0 ≤ β) {n : V → ℕ}
    (hn : ∀ v, 1 ≤ n v) {q : ℂ} (hq : ‖q‖ < 1) :
    (weightedLeeYangPolynomial G β n).eval q ≠ 0 := by
  have hcontracted :
      leeYangContractedProduct G β (weightedAnchorPoint G n q) ≠ 0 := by
    apply leeYangContractedProduct_stable G hβ
    intro k
    rcases k with v | ⟨v, e⟩
    · change ‖q ^ n v‖ < 1
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by have := hn v; omega)
    · simp [weightedAnchorPoint]
  intro heval
  have hprod :
      (Real.exp (β * G.edgeFinset.card) : ℂ) *
          leeYangContractedProduct G β (weightedAnchorPoint G n q) = 0 := by
    rw [leeYangContractedProduct_weighted, heval]
  exact hcontracted ((mul_eq_zero.mp hprod).resolve_left (by
    exact_mod_cast Real.exp_ne_zero (β * G.edgeFinset.card)))

/-- Reciprocity: `q^D P(q⁻¹) = P(q)` with `D = ∑ n`. -/
lemma weightedLeeYang_eval_inv (β : ℝ) (n : V → ℕ) {q : ℂ} (hq : q ≠ 0) :
    q ^ (∑ x, n x) * (weightedLeeYangPolynomial G β n).eval q⁻¹ =
      (weightedLeeYangPolynomial G β n).eval q := by
  rw [eval_weightedLeeYangPolynomial, eval_weightedLeeYangPolynomial, Finset.mul_sum]
  rw [show (∑ s : ConfigSpace V, (zeroFieldInteractionWeight G β s : ℂ) *
        q ^ weightedMinusCount n s) =
      ∑ s : ConfigSpace V, (zeroFieldInteractionWeight G β (leeYangFlipEquiv s) : ℂ) *
        q ^ weightedMinusCount n (leeYangFlipEquiv s) by
        exact (Equiv.sum_comp leeYangFlipEquiv
          (fun s => (zeroFieldInteractionWeight G β s : ℂ) *
            q ^ weightedMinusCount n s)).symm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [leeYangFlipEquiv_apply, zeroFieldInteractionWeight_flip, weightedMinusCount_flip]
  have hle := weightedMinusCount_le n s
  rw [inv_pow, mul_left_comm, ← div_eq_mul_inv, pow_sub₀ q hq hle, div_eq_mul_inv]

/-! ## B. Degree and the unit-circle zeros -/

lemma coeff_weightedLeeYangPolynomial (β : ℝ) (n : V → ℕ) (k : ℕ) :
    (weightedLeeYangPolynomial G β n).coeff k =
      ((∑ s : ConfigSpace V,
        if weightedMinusCount n s = k then zeroFieldInteractionWeight G β s else 0 : ℝ) : ℂ) := by
  simp only [weightedLeeYangPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : weightedMinusCount n s = k
  · simp [h]
  · simp [h, Ne.symm h]

omit [DecidableEq V] in
private lemma zeroFieldInteractionWeight_pos' (β : ℝ) (s : ConfigSpace V) :
    0 < zeroFieldInteractionWeight G β s := Real.exp_pos _

omit [DecidableEq V] in
lemma weightedMinusCount_allMinus (n : V → ℕ) :
    weightedMinusCount n (fun _ => false) = ∑ x, n x := by
  simp [weightedMinusCount]

lemma coeff_weightedLeeYangPolynomial_top_ne_zero (β : ℝ) (n : V → ℕ) :
    (weightedLeeYangPolynomial G β n).coeff (∑ x, n x) ≠ 0 := by
  rw [coeff_weightedLeeYangPolynomial, Complex.ofReal_ne_zero]
  refine ne_of_gt ?_
  calc (0 : ℝ) < zeroFieldInteractionWeight G β (fun _ => false) :=
        zeroFieldInteractionWeight_pos' G β _
    _ = if weightedMinusCount n (fun _ => false) = ∑ x, n x then
          zeroFieldInteractionWeight G β (fun _ => false) else 0 := by
        rw [weightedMinusCount_allMinus, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    _ ≤ _ := by
        refine Finset.single_le_sum (f := fun s : ConfigSpace V =>
          if weightedMinusCount n s = ∑ x, n x then zeroFieldInteractionWeight G β s else 0)
          (fun s _ => ?_) (Finset.mem_univ _)
        split_ifs
        · exact (zeroFieldInteractionWeight_pos' G β s).le
        · exact le_rfl

lemma weightedLeeYangPolynomial_natDegree (β : ℝ) (n : V → ℕ) :
    (weightedLeeYangPolynomial G β n).natDegree = ∑ x, n x := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_
    (coeff_weightedLeeYangPolynomial_top_ne_zero G β n)
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_weightedLeeYangPolynomial, Complex.ofReal_eq_zero]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hle := weightedMinusCount_le n s
  have hne : weightedMinusCount n s ≠ k := by
    have : ∑ x, n x < k := by exact_mod_cast hk
    omega
  simp [hne]

lemma weightedLeeYangPolynomial_ne_zero (β : ℝ) (n : V → ℕ) :
    weightedLeeYangPolynomial G β n ≠ 0 := fun h => by
  have := coeff_weightedLeeYangPolynomial_top_ne_zero G β n
  rw [h, Polynomial.coeff_zero] at this
  exact this rfl

lemma eval_one_weightedLeeYangPolynomial (β : ℝ) (n : V → ℕ) :
    (weightedLeeYangPolynomial G β n).eval 1 =
      ((∑ s : ConfigSpace V, zeroFieldInteractionWeight G β s : ℝ) : ℂ) := by
  rw [eval_weightedLeeYangPolynomial]
  push_cast
  simp

lemma eval_one_weightedLeeYangPolynomial_ne_zero (β : ℝ) (n : V → ℕ) :
    (weightedLeeYangPolynomial G β n).eval 1 ≠ 0 := by
  rw [eval_one_weightedLeeYangPolynomial, Complex.ofReal_ne_zero]
  exact (Finset.sum_pos (fun s _ => zeroFieldInteractionWeight_pos' G β s)
    Finset.univ_nonempty).ne'

/-- **Weighted Lee–Yang circle theorem.** With all weights at least `1`, every zero of the
weighted polynomial lies on the unit circle and differs from `1`. -/
lemma weightedLeeYang_root_unitCircle {β : ℝ} (hβ : 0 ≤ β) {n : V → ℕ}
    (hn : ∀ v, 1 ≤ n v) {ζ : ℂ} (hζ : ζ ∈ (weightedLeeYangPolynomial G β n).roots) :
    ‖ζ‖ = 1 ∧ ζ ≠ 1 := by
  have heval : (weightedLeeYangPolynomial G β n).eval ζ = 0 :=
    (Polynomial.mem_roots (weightedLeeYangPolynomial_ne_zero G β n)).mp hζ
  refine ⟨?_, fun h1 => eval_one_weightedLeeYangPolynomial_ne_zero G β n (h1 ▸ heval)⟩
  have hge : 1 ≤ ‖ζ‖ := not_lt.mp fun hlt =>
    weightedLeeYang_ne_zero_of_norm_lt_one G hβ hn hlt heval
  refine le_antisymm (not_lt.mp fun hgt => ?_) hge
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hge
    norm_num at hge
  have hinv : ‖ζ⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hgt
  have hrec := weightedLeeYang_eval_inv G β n hζ0
  rw [heval] at hrec
  exact weightedLeeYang_ne_zero_of_norm_lt_one G hβ hn hinv
    ((mul_eq_zero.mp hrec).resolve_left (pow_ne_zero _ hζ0))

/-! ## C. The exact product formula for the moment generating function -/

/-- The root weight `b(ζ) = 2 / (1 - Re ζ)`. -/
noncomputable def rootWeight (ζ : ℂ) : ℝ := 2 / (1 - ζ.re)

lemma rootWeight_pos {ζ : ℂ} (h1 : ‖ζ‖ = 1) (hne : ζ ≠ 1) : 0 < rootWeight ζ := by
  have hre : ζ.re < 1 := by
    have hle : ζ.re ≤ 1 := (Complex.re_le_norm ζ).trans h1.le
    refine lt_of_le_of_ne hle fun heq => hne ?_
    have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      have := Complex.sq_norm ζ
      rw [h1, Complex.normSq_apply] at this
      nlinarith
    have him : ζ.im = 0 := by nlinarith
    exact Complex.ext heq him
  unfold rootWeight
  exact div_pos two_pos (by linarith)

/-- The single-root factor `r(ζ, t) = (e^{-t} - ζ e^{t}) / (1 - ζ)`. -/
noncomputable def rootFactor (ζ : ℂ) (t : ℝ) : ℂ :=
  ((Real.exp (-t) : ℂ) - ζ * (Real.exp t : ℂ)) / (1 - ζ)

lemma normSq_rootFactor {ζ : ℂ} (h1 : ‖ζ‖ = 1) (hne : ζ ≠ 1) (t : ℝ) :
    Complex.normSq (rootFactor ζ t) = 1 + rootWeight ζ * Real.sinh t ^ 2 := by
  have hn : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.sq_norm ζ
    rw [h1, Complex.normSq_apply] at this
    nlinarith
  have hb := rootWeight_pos h1 hne
  have hre : 1 - ζ.re ≠ 0 := by
    unfold rootWeight at hb
    intro h
    rw [h, div_zero] at hb
    exact lt_irrefl _ hb
  unfold rootFactor rootWeight
  rw [Complex.normSq_div]
  have hnum : Complex.normSq ((Real.exp (-t) : ℂ) - ζ * (Real.exp t : ℂ)) =
      Real.exp (-t) ^ 2 - 2 * ζ.re + Real.exp t ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.sub_im, Complex.mul_im]
    have hee : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    nlinarith [hee, hn]
  have hden : Complex.normSq (1 - ζ) = 2 * (1 - ζ.re) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith [hn]
  rw [hnum, hden, Real.sinh_eq]
  have hee : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  field_simp
  nlinarith [hee]

/-- The block spin `S = ∑_x n_x σ_x`. -/
noncomputable def blockSpin (n : V → ℕ) (s : ConfigSpace V) : ℝ := ∑ x, (n x : ℝ) * spin s x

omit [DecidableEq V] in
lemma blockSpin_eq (n : V → ℕ) (s : ConfigSpace V) :
    blockSpin n s = ((∑ x, n x : ℕ) : ℝ) - 2 * (weightedMinusCount n s : ℝ) := by
  have hpoint (x : V) :
      (n x : ℝ) * spin s x = n x - 2 * (if s x = false then (n x : ℝ) else 0) := by
    cases hx : s x
    · simp [spin, hx]; ring
    · simp [spin, hx]
  unfold blockSpin weightedMinusCount
  rw [Finset.sum_congr rfl fun x _ => hpoint x, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_filter]
  push_cast
  ring

omit [DecidableEq V] in
private lemma isingWeight_zero_eq (β : ℝ) (s : ConfigSpace V) :
    isingWeight G β 0 s = zeroFieldInteractionWeight G β s := by
  unfold isingWeight hamiltonian zeroFieldInteractionWeight
  congr 1; ring

/-- The moment generating function `t ↦ ⟨e^{t S}⟩` of the block spin at zero field. -/
noncomputable def blockMGF (β : ℝ) (n : V → ℕ) (t : ℝ) : ℝ :=
  isingExpectation G β 0 (fun s => Real.exp (t * blockSpin n s))

lemma blockMGF_eq_real (β : ℝ) (n : V → ℕ) (t : ℝ) :
    blockMGF G β n t =
      Real.exp t ^ (∑ x, n x) *
        (∑ s : ConfigSpace V, zeroFieldInteractionWeight G β s *
          Real.exp (-2 * t) ^ weightedMinusCount n s) /
        ∑ s : ConfigSpace V, zeroFieldInteractionWeight G β s := by
  unfold blockMGF isingExpectation isingProb isingZ
  simp only [isingWeight_zero_eq]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [blockSpin_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  rw [div_mul_eq_mul_div, mul_comm (zeroFieldInteractionWeight G β s)]
  have he : Real.exp (t * (((∑ x, n x : ℕ) : ℝ) - 2 * (weightedMinusCount n s : ℝ))) =
      Real.exp (((∑ x, n x : ℕ) : ℝ) * t) *
        Real.exp ((weightedMinusCount n s : ℝ) * (-2 * t)) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  ring

lemma blockMGF_ofReal_eq (β : ℝ) (n : V → ℕ) (t : ℝ) :
    ((blockMGF G β n t : ℝ) : ℂ) =
      (Real.exp t : ℂ) ^ (∑ x, n x) *
        (weightedLeeYangPolynomial G β n).eval (Real.exp (-2 * t) : ℂ) /
        (weightedLeeYangPolynomial G β n).eval 1 := by
  rw [eval_one_weightedLeeYangPolynomial, eval_weightedLeeYangPolynomial, blockMGF_eq_real]
  push_cast
  rfl

/-- **Exact product formula.** `⟨e^{t S}⟩ = ∏_ζ r(ζ, t)` over the zeros of the weighted
polynomial. -/
lemma blockMGF_eq_prod {β : ℝ} (hβ : 0 ≤ β) {n : V → ℕ} (hn : ∀ v, 1 ≤ n v) (t : ℝ) :
    ((blockMGF G β n t : ℝ) : ℂ) =
      ((weightedLeeYangPolynomial G β n).roots.map fun ζ => rootFactor ζ t).prod := by
  set P := weightedLeeYangPolynomial G β n
  have hPne : P ≠ 0 := weightedLeeYangPolynomial_ne_zero G β n
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hdeg : P.natDegree = ∑ x, n x := weightedLeeYangPolynomial_natDegree G β n
  have hfac : P = C P.leadingCoeff * (P.roots.map fun ζ => X - C ζ).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hev (q : ℂ) : P.eval q = P.leadingCoeff * (P.roots.map fun ζ => q - ζ).prod := by
    conv_lhs => rw [hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_multiset_prod, Multiset.map_map]
  have hroots : ∀ ζ ∈ P.roots, ‖ζ‖ = 1 ∧ ζ ≠ 1 := fun ζ hζ =>
    weightedLeeYang_root_unitCircle G hβ hn hζ
  have hden : (P.roots.map fun ζ => (1 : ℂ) - ζ).prod ≠ 0 := by
    intro h0
    rw [Multiset.prod_eq_zero_iff] at h0
    rcases Multiset.mem_map.mp h0 with ⟨ζ, hζ, h1⟩
    exact (hroots ζ hζ).2 (sub_eq_zero.mp h1).symm
  have hexpD : (Real.exp t : ℂ) ^ (∑ x, n x) = (P.roots.map fun _ => (Real.exp t : ℂ)).prod := by
    rw [Multiset.map_const', Multiset.prod_replicate, hcard, hdeg]
  have hgen : ∀ S : Multiset ℂ, (∀ ζ ∈ S, ζ ≠ 1) →
      (S.map fun _ => (Real.exp t : ℂ)).prod *
          (S.map fun ζ => (Real.exp (-2 * t) : ℂ) - ζ).prod /
          (S.map fun ζ => (1 : ℂ) - ζ).prod =
        (S.map fun ζ => rootFactor ζ t).prod := by
    intro S hS
    induction S using Multiset.induction_on with
    | empty => simp
    | @cons ζ T ih =>
        have hζ : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.mpr
          (hS ζ (Multiset.mem_cons_self ζ T)).symm
        have hT := ih fun w hw => hS w (Multiset.mem_cons_of_mem hw)
        simp only [Multiset.map_cons, Multiset.prod_cons]
        rw [← hT]
        have hT0 : (T.map fun ζ => (1 : ℂ) - ζ).prod ≠ 0 := by
          intro h0
          rw [Multiset.prod_eq_zero_iff] at h0
          rcases Multiset.mem_map.mp h0 with ⟨w, hw, h1⟩
          exact hS w (Multiset.mem_cons_of_mem hw) (sub_eq_zero.mp h1).symm
        have hfac2 : (Real.exp t : ℂ) * ((Real.exp (-2 * t) : ℂ) - ζ) =
            (Real.exp (-t) : ℂ) - ζ * (Real.exp t : ℂ) := by
          have : (Real.exp t : ℂ) * (Real.exp (-2 * t) : ℂ) = (Real.exp (-t) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
          linear_combination this
        unfold rootFactor
        rw [← hfac2]
        field_simp
  rw [blockMGF_ofReal_eq, hev, hev 1, hexpD]
  rw [← hgen P.roots (fun ζ hζ => (hroots ζ hζ).2)]
  field_simp

/-- **Squared product formula.** `⟨e^{t S}⟩² = ∏_ζ (1 + b(ζ) sinh² t)`. -/
theorem blockMGF_sq_eq_prod {β : ℝ} (hβ : 0 ≤ β) {n : V → ℕ} (hn : ∀ v, 1 ≤ n v) (t : ℝ) :
    blockMGF G β n t ^ 2 =
      ((weightedLeeYangPolynomial G β n).roots.map fun ζ =>
        1 + rootWeight ζ * Real.sinh t ^ 2).prod := by
  have h := congrArg Complex.normSq (blockMGF_eq_prod G hβ hn t)
  rw [Complex.normSq_ofReal, map_multiset_prod, Multiset.map_map] at h
  rw [sq, h]
  congr 1
  refine Multiset.map_congr rfl fun ζ hζ => ?_
  have hr := weightedLeeYang_root_unitCircle G hβ hn hζ
  exact normSq_rootFactor hr.1 hr.2 t

/-! ## D. From the product formula to the sub-Gaussian bound -/

private lemma multiset_one_add_sum_le_prod (S : Multiset ℝ) (hS : ∀ x ∈ S, 0 ≤ x) :
    1 + S.sum ≤ (S.map fun x => 1 + x).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a T ih =>
      have ha := hS a (Multiset.mem_cons_self a T)
      have hT := ih fun x hx => hS x (Multiset.mem_cons_of_mem hx)
      have hsum : 0 ≤ T.sum := Multiset.sum_nonneg fun x hx => hS x (Multiset.mem_cons_of_mem hx)
      simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons]
      nlinarith

private lemma multiset_prod_one_add_le_exp (S : Multiset ℝ) (hS : ∀ x ∈ S, 0 ≤ x) :
    (S.map fun x => 1 + x).prod ≤ Real.exp S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a T ih =>
      have ha := hS a (Multiset.mem_cons_self a T)
      have hT := ih fun x hx => hS x (Multiset.mem_cons_of_mem hx)
      have hP : 0 ≤ (T.map fun x => 1 + x).prod := Multiset.prod_nonneg fun y hy => by
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        linarith [hS x (Multiset.mem_cons_of_mem hx)]
      simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons, Real.exp_add]
      have h1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      exact mul_le_mul h1 hT hP (Real.exp_pos a).le

omit [DecidableEq V] in
private lemma blockSpin_flip (n : V → ℕ) (s : ConfigSpace V) :
    blockSpin n (leeYangFlip s) = -blockSpin n s := by
  unfold blockSpin
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold spin leeYangFlip
  cases s x <;> simp

private lemma isingProb_zero_flip (β : ℝ) (s : ConfigSpace V) :
    isingProb G β 0 (leeYangFlip s) = isingProb G β 0 s := by
  unfold isingProb
  rw [isingWeight_zero_eq, isingWeight_zero_eq, zeroFieldInteractionWeight_flip]

lemma blockMGF_neg (β : ℝ) (n : V → ℕ) (t : ℝ) : blockMGF G β n (-t) = blockMGF G β n t := by
  unfold blockMGF isingExpectation
  rw [← Equiv.sum_comp leeYangFlipEquiv]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [leeYangFlipEquiv_apply, isingProb_zero_flip, blockSpin_flip]
  ring_nf

lemma blockMGF_pos (β : ℝ) (n : V → ℕ) (t : ℝ) : 0 < blockMGF G β n t := by
  unfold blockMGF isingExpectation
  exact Finset.sum_pos (fun s _ => mul_pos (isingProb_pos G β 0 s) (Real.exp_pos _))
    Finset.univ_nonempty

/-- The second moment `⟨S²⟩` of the block spin. -/
noncomputable def blockSecondMoment (β : ℝ) (n : V → ℕ) : ℝ :=
  isingExpectation G β 0 (fun s => blockSpin n s ^ 2)

/-- `⟨e^{t S}⟩ ≤ ⟨e^{t² S² / 2}⟩`, from evenness and `cosh x ≤ e^{x² / 2}`. -/
lemma blockMGF_le_gauss (β : ℝ) (n : V → ℕ) (t : ℝ) :
    blockMGF G β n t ≤
      isingExpectation G β 0 (fun s => Real.exp (t ^ 2 * blockSpin n s ^ 2 / 2)) := by
  have hcosh : blockMGF G β n t =
      isingExpectation G β 0 (fun s => Real.cosh (t * blockSpin n s)) := by
    have h2 : 2 * blockMGF G β n t = blockMGF G β n t + blockMGF G β n (-t) := by
      rw [blockMGF_neg]; ring
    have h3 : blockMGF G β n t + blockMGF G β n (-t) =
        2 * isingExpectation G β 0 (fun s => Real.cosh (t * blockSpin n s)) := by
      unfold blockMGF isingExpectation
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only
      rw [Real.cosh_eq, neg_mul]
      ring
    linarith
  rw [hcosh]
  unfold isingExpectation
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (isingProb_nonneg G β 0 s)
  have := Real.cosh_le_exp_half_sq (t * blockSpin n s)
  rwa [mul_pow] at this

private lemma tendsto_exp_sub_one_div_sq (a : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (t ^ 2 * a / 2) - 1) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (a / 2)) := by
  have hup : Tendsto (fun t : ℝ => a / 2 * Real.exp (t ^ 2 * a / 2)) (𝓝[≠] 0)
      (𝓝 (a / 2)) := by
    have hc : Continuous (fun t : ℝ => a / 2 * Real.exp (t ^ 2 * a / 2)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmid : ∀ t : ℝ, t ≠ 0 →
      a / 2 ≤ (Real.exp (t ^ 2 * a / 2) - 1) / t ^ 2 ∧
        (Real.exp (t ^ 2 * a / 2) - 1) / t ^ 2 ≤ a / 2 * Real.exp (t ^ 2 * a / 2) := by
    intro t ht
    have ht2 : 0 < t ^ 2 := by positivity
    have h := Real.add_one_le_exp (-(t ^ 2 * a / 2))
    have hpos := Real.exp_pos (t ^ 2 * a / 2)
    have hmul : Real.exp (-(t ^ 2 * a / 2)) * Real.exp (t ^ 2 * a / 2) = 1 := by
      rw [← Real.exp_add]; simp
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ ht2]
      linarith [Real.add_one_le_exp (t ^ 2 * a / 2)]
    · rw [div_le_iff₀ ht2]
      nlinarith
  rcases le_or_gt 0 a with ha | ha
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hmid t ht).1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hmid t ht).2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hmid t ht).1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hmid t ht).2

private lemma tendsto_sinh_sq_div_sq :
    Tendsto (fun t : ℝ => Real.sinh t ^ 2 / t ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  simp only [zero_add, Real.sinh_zero, sub_zero, smul_eq_mul, Real.cosh_zero] at h
  have h2 := h.pow 2
  rw [one_pow] at h2
  refine h2.congr fun t => ?_
  rw [mul_pow, inv_pow, div_eq_inv_mul]

/-- **The root weights sum to at most the second moment.** -/
lemma rootWeight_sum_le_secondMoment {β : ℝ} (hβ : 0 ≤ β) {n : V → ℕ} (hn : ∀ v, 1 ≤ n v) :
    ((weightedLeeYangPolynomial G β n).roots.map rootWeight).sum ≤
      blockSecondMoment G β n := by
  set P := weightedLeeYangPolynomial G β n
  set B := (P.roots.map rootWeight).sum
  set g : ℝ → ℝ := fun t =>
    isingExpectation G β 0 (fun s => Real.exp (t ^ 2 * blockSpin n s ^ 2 / 2))
  have hb : ∀ ζ ∈ P.roots, 0 < rootWeight ζ := fun ζ hζ => by
    have h := weightedLeeYang_root_unitCircle G hβ hn hζ
    exact rootWeight_pos h.1 h.2
  have hg1 : Tendsto (fun t => (g t - 1) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (blockSecondMoment G β n / 2)) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (ConfigSpace V))
      (fun s _ => (tendsto_exp_sub_one_div_sq (blockSpin n s ^ 2)).const_mul
        (isingProb G β 0 s))
    have hval : (∑ s : ConfigSpace V, isingProb G β 0 s * (blockSpin n s ^ 2 / 2)) =
        blockSecondMoment G β n / 2 := by
      unfold blockSecondMoment isingExpectation
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hval] at hsum
    refine hsum.congr fun t => ?_
    simp only [g, isingExpectation]
    rw [← isingProb_sum_eq_one G β 0, ← Finset.sum_sub_distrib, Finset.sum_div,
      isingProb_sum_eq_one G β 0]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hg0 : Tendsto g (𝓝[≠] 0) (𝓝 1) := by
    have hlim := (hg1.mul (tendsto_id.pow 2 |>.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝 ((0 : ℝ) ^ 2))))
    rw [zero_pow two_ne_zero, mul_zero] at hlim
    have h2 := hlim.add_const 1
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [id]
    field_simp
    ring
  have hrhs : Tendsto (fun t => (g t ^ 2 - 1) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (blockSecondMoment G β n)) := by
    have h := (hg0.add_const 1).mul hg1
    rw [show ((1 : ℝ) + 1) * (blockSecondMoment G β n / 2) = blockSecondMoment G β n by ring] at h
    refine h.congr fun t => by ring
  have hlhs : Tendsto (fun t : ℝ => B * (Real.sinh t ^ 2 / t ^ 2)) (𝓝[≠] 0) (𝓝 B) := by
    simpa using tendsto_sinh_sq_div_sq.const_mul B
  refine le_of_tendsto_of_tendsto' hlhs hrhs fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have ht2 : 0 < t ^ 2 := by positivity
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right ht2]
  have hprod := blockMGF_sq_eq_prod G hβ hn t
  have hlow := multiset_one_add_sum_le_prod
    (P.roots.map fun ζ => rootWeight ζ * Real.sinh t ^ 2) (fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨ζ, hζ, rfl⟩
      exact mul_nonneg (hb ζ hζ).le (sq_nonneg _))
  rw [Multiset.map_map] at hlow
  have hsum : (P.roots.map fun ζ => rootWeight ζ * Real.sinh t ^ 2).sum =
      B * Real.sinh t ^ 2 := by
    rw [Multiset.sum_map_mul_right]
  rw [hsum] at hlow
  have hcomp : (P.roots.map ((fun x => 1 + x) ∘ fun ζ => rootWeight ζ * Real.sinh t ^ 2)) =
      P.roots.map fun ζ => 1 + rootWeight ζ * Real.sinh t ^ 2 := rfl
  rw [hcomp, ← hprod] at hlow
  have hm := blockMGF_le_gauss G β n t
  have hm0 := blockMGF_pos G β n t
  have hsq : blockMGF G β n t ^ 2 ≤ g t ^ 2 := pow_le_pow_left₀ hm0.le hm 2
  linarith

/-- **Newman's sub-Gaussian bound, integer weights.** For weights `n ≥ 1`,
`⟨e^{t S}⟩ ≤ exp (⟨S²⟩ sinh² t / 2)`. -/
theorem blockMGF_le_exp_sinh {β : ℝ} (hβ : 0 ≤ β) {n : V → ℕ} (hn : ∀ v, 1 ≤ n v) (t : ℝ) :
    blockMGF G β n t ≤ Real.exp (blockSecondMoment G β n * Real.sinh t ^ 2 / 2) := by
  set P := weightedLeeYangPolynomial G β n
  have hb : ∀ ζ ∈ P.roots, 0 < rootWeight ζ := fun ζ hζ => by
    have h := weightedLeeYang_root_unitCircle G hβ hn hζ
    exact rootWeight_pos h.1 h.2
  have hprod := blockMGF_sq_eq_prod G hβ hn t
  have hup := multiset_prod_one_add_le_exp
    (P.roots.map fun ζ => rootWeight ζ * Real.sinh t ^ 2) (fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨ζ, hζ, rfl⟩
      exact mul_nonneg (hb ζ hζ).le (sq_nonneg _))
  rw [Multiset.map_map, Multiset.sum_map_mul_right] at hup
  change (P.roots.map fun ζ => 1 + rootWeight ζ * Real.sinh t ^ 2).prod ≤ _ at hup
  rw [← hprod] at hup
  have hB := rootWeight_sum_le_secondMoment G hβ hn
  have hexp : Real.exp ((P.roots.map rootWeight).sum * Real.sinh t ^ 2) ≤
      Real.exp (blockSecondMoment G β n * Real.sinh t ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  have hsq : blockMGF G β n t ^ 2 ≤
      Real.exp (blockSecondMoment G β n * Real.sinh t ^ 2 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (blockSecondMoment G β n * Real.sinh t ^ 2 / 2) =
      blockSecondMoment G β n * Real.sinh t ^ 2 by ring]
    exact hup.trans hexp
  exact (pow_le_pow_iff_left₀ (blockMGF_pos G β n t).le (Real.exp_pos _).le two_ne_zero).mp hsq

/-! ## E. Block spins of a vertex set -/

/-- The magnetization `M_A = ∑_{x ∈ A} σ_x` of a vertex set `A`. -/
noncomputable def setMagnetization (A : Finset V) (s : ConfigSpace V) : ℝ := ∑ x ∈ A, spin s x

/-- The weights `N · 1_A + 1`. -/
def setWeights (A : Finset V) (N : ℕ) : V → ℕ := fun x => N * (if x ∈ A then 1 else 0) + 1

lemma blockSpin_setWeights (A : Finset V) (N : ℕ) (s : ConfigSpace V) :
    blockSpin (setWeights A N) s = N * setMagnetization A s + ∑ x, spin s x := by
  unfold blockSpin setWeights setMagnetization
  push_cast
  simp only [add_mul, one_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  congr 2
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma tendsto_nat_mul_sinh_div (t : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * Real.sinh (t / N)) atTop (𝓝 t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  simp only [zero_add, Real.sinh_zero, sub_zero, smul_eq_mul, Real.cosh_zero] at h
  have hu : Tendsto (fun N : ℕ => t / (N : ℝ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_div_atTop_nhds_zero_nat t)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (N : ℝ) ≠ 0 := by positivity
      exact div_ne_zero ht hN'
  have h2 := (h.comp hu).const_mul t
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp

/-- **Newman's sub-Gaussian bound for the magnetization of a vertex set.** On every finite
graph with ferromagnetic coupling `β ≥ 0` and zero field, for every vertex set `A` and every real
`t`, `⟨e^{t M_A}⟩ ≤ exp (t² ⟨M_A²⟩ / 2)`. -/
theorem setMagnetization_mgf_le {β : ℝ} (hβ : 0 ≤ β) (A : Finset V) (t : ℝ) :
    isingExpectation G β 0 (fun s => Real.exp (t * setMagnetization A s)) ≤
      Real.exp (t ^ 2 * isingExpectation G β 0 (fun s => setMagnetization A s ^ 2) / 2) := by
  have hn (N : ℕ) : ∀ v, 1 ≤ setWeights A N v := fun v => by
    unfold setWeights; omega
  have hbound (N : ℕ) := blockMGF_le_exp_sinh G hβ (hn N) (t / N)
  have hL : Tendsto (fun N : ℕ => blockMGF G β (setWeights A N) (t / N)) atTop
      (𝓝 (isingExpectation G β 0 (fun s => Real.exp (t * setMagnetization A s)))) := by
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hlim := tendsto_finsetSum (Finset.univ : Finset (ConfigSpace V))
      (fun s _ => by
        have hc : Continuous (fun u : ℝ => Real.exp (t * (setMagnetization A s +
            u * ∑ x, spin s x))) := by fun_prop
        exact ((hc.tendsto 0).comp hinv).const_mul (isingProb G β 0 s))
    simp only [zero_mul, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    unfold blockMGF isingExpectation
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Function.comp_apply, blockSpin_setWeights]
    congr 2
    field_simp
  have hR : Tendsto (fun N : ℕ => Real.exp (blockSecondMoment G β (setWeights A N) *
        Real.sinh (t / N) ^ 2 / 2)) atTop
      (𝓝 (Real.exp (t ^ 2 * isingExpectation G β 0 (fun s => setMagnetization A s ^ 2) / 2))) := by
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hm := tendsto_finsetSum (Finset.univ : Finset (ConfigSpace V))
      (fun s _ => by
        have hc : Continuous (fun u : ℝ => (setMagnetization A s + u * ∑ x, spin s x) ^ 2) := by
          fun_prop
        exact ((hc.tendsto 0).comp hinv).const_mul (isingProb G β 0 s))
    simp only [zero_mul, add_zero] at hm
    have hprod := (hm.mul ((tendsto_nat_mul_sinh_div t).pow 2)).div_const 2
    refine (Real.continuous_exp.tendsto _).comp ?_
    have hval : (∑ s : ConfigSpace V, isingProb G β 0 s * setMagnetization A s ^ 2) * t ^ 2 / 2 =
        t ^ 2 * isingExpectation G β 0 (fun s => setMagnetization A s ^ 2) / 2 := by
      unfold isingExpectation; ring
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    unfold blockSecondMoment isingExpectation
    simp only [Function.comp_apply, blockSpin_setWeights]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  exact le_of_tendsto_of_tendsto' hL hR hbound

end StatMech.Ising.Scaling
