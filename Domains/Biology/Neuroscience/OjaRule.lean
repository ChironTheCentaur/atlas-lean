/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Oja's rule extracts the principal component

Proves `tendsto_oja` and `exponentially_stable_oja` (Oja 1982) for the averaged Oja ODE
`z' = C z - (zᵀ C z) z` when `C` is symmetric positive semidefinite with a simple top eigenvalue
`λ₁ > 0` and unit eigenvector `c`.

In an orthonormal eigenbasis `{w_i}` of `C` with `w_{i₀} = c`, coordinates `a_i(t) = z(t) ⬝ᵥ w_i`
satisfy `a_i' = (μ_i - ∑_j μ_j a_j²) a_i`. Whenever `a_{i₀}(0) > 0`, `a_{i₀}(t)` remains strictly
positive for all `t ≥ 0`, the scaled ratios `e^{(λ₁ - μ_i) t} (a_i(t) / a_{i₀}(t))` are constant,
and `e^{2 λ₁ t} / a_{i₀}(t)² - ∑_i (a_i(0) / a_{i₀}(0))² e^{2 μ_i t}` is constant. Both global
convergence to `±c` and local exponential stability follow directly from this exact closed-form
representation.

Sources: E. Oja, "A simplified neuron model as a principal component analyzer", J. Math. Biol. 15
(1982) 267–273.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.OjaRuleWanted

open Matrix Filter Topology

variable {n : ℕ}

/-- The **averaged Oja vector field** `F(z) = C z - (zᵀ C z) z`. -/
def ojaField (C : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  C *ᵥ z - (z ⬝ᵥ C *ᵥ z) • z

/-- `z` solves the averaged Oja ODE `z' = C z - (zᵀ C z) z` for all times `t ≥ 0`. -/
def IsOjaSolution (C : Matrix (Fin n) (Fin n) ℝ) (z : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt z (ojaField C (z t)) t

/-- `c` is a unit eigenvector for a **simple top eigenvalue** `λ₁ > 0` of `C`: `C c = λ₁ c`,
`c ⬝ᵥ c = 1`, every eigenvector for `λ₁` is a multiple of `c`, and every eigenvalue of `C` is at
most `λ₁`. -/
structure IsTopEigenvector (C : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (c : Fin n → ℝ) : Prop where
  pos : 0 < lam
  mulVec_eq : C *ᵥ c = lam • c
  unit : c ⬝ᵥ c = 1
  simple : ∀ v : Fin n → ℝ, C *ᵥ v = lam • v → ∃ a : ℝ, v = a • c
  le : ∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 → C *ᵥ v = μ • v → μ ≤ lam

section Helpers

private lemma tendsto_sum_finset {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset β) {f : β → α → M} {a : β → M}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_sum_finset {α β M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {t : Set α} (s : Finset β) {f : β → α → M}
    (h : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma isOjaSolution_neg {C : Matrix (Fin n) (Fin n) ℝ} {z : ℝ → Fin n → ℝ}
    (hz : IsOjaSolution C z) : IsOjaSolution C (fun t => -z t) := by
  intro t ht
  have h := (hz t ht).neg
  convert h using 1
  simp only [ojaField, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, smul_neg, neg_sub]
  abel

private lemma eq_zero_of_hasDerivAt_zero_Ici {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  have hcont : ContinuousOn f (Set.Ici 0) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
      (fun x hx => (hf x (le_of_lt (by simpa [interior_Ici] using hx))).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  have hanti : MonotoneOn (-f) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont.neg
      (fun x hx => by
        simpa using (hf x (le_of_lt (by simpa [interior_Ici] using hx))).neg.hasDerivWithinAt)
      (fun _ _ => le_rfl)
  have h1 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have h2 : -f 0 ≤ -f t := hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  linarith

private structure AlignedEigenbasis (C : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (c : Fin n → ℝ) where
  i₀ : Fin n
  μ : Fin n → ℝ
  w : Fin n → Fin n → ℝ
  w_i₀ : w i₀ = c
  μ_i₀ : μ i₀ = lam
  μ_nonneg : ∀ i, 0 ≤ μ i
  μ_lt : ∀ i, i ≠ i₀ → μ i < lam
  mulVec_eq : ∀ i, C *ᵥ w i = μ i • w i
  ortho : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0
  expand : ∀ x : Fin n → ℝ, x = ∑ i, (x ⬝ᵥ w i) • w i

private lemma exists_alignedEigenbasis {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    {lam : ℝ} {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c) :
    Nonempty (AlignedEigenbasis C lam c) := by
  classical
  have hH : C.IsHermitian := hC.isHermitian
  let b := hH.eigenvectorBasis
  let μ := hH.eigenvalues
  let v : Fin n → Fin n → ℝ := fun i => ⇑(b i)
  have hv_ortho : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i j
    have horth := orthonormal_iff_ite.mp b.orthonormal i j
    simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using horth
  have hv_expand : ∀ x : Fin n → ℝ, x = ∑ i, (x ⬝ᵥ v i) • v i := by
    intro x
    have hrep := b.sum_repr' (WithLp.toLp 2 x)
    funext k
    have hk := congrFun (congrArg WithLp.ofLp hrep) k
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hk
    simpa [v, dotProduct_comm] using hk.symm
  have hv_eig : ∀ i, C *ᵥ v i = μ i • v i := fun i => hH.mulVec_eigenvectorBasis i
  have hμ_le : ∀ i, μ i ≤ lam := by
    intro i
    have hne : v i ≠ 0 := by
      intro h0
      have := hv_ortho i i
      simp [h0] at this
    exact hc.le (μ i) (v i) hne (hv_eig i)
  have hC_symm : Cᵀ = C := by
    ext i j
    simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congrFun (congrFun hH i) j
  have hc_dot : ∀ i, lam * (c ⬝ᵥ v i) = μ i * (c ⬝ᵥ v i) := by
    intro i
    calc
      lam * (c ⬝ᵥ v i) = (lam • c) ⬝ᵥ v i := by rw [smul_dotProduct, smul_eq_mul]
      _ = (C *ᵥ c) ⬝ᵥ v i := by rw [hc.mulVec_eq]
      _ = c ⬝ᵥ (Cᵀ *ᵥ v i) := by rw [dotProduct_mulVec, vecMul_transpose]
      _ = c ⬝ᵥ (C *ᵥ v i) := by rw [hC_symm]
      _ = c ⬝ᵥ (μ i • v i) := by rw [hv_eig i]
      _ = μ i * (c ⬝ᵥ v i) := by rw [dotProduct_smul, smul_eq_mul]
  have hci₀ : ∃ i₀ : Fin n, c ⬝ᵥ v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hc0 : c = 0 := by
      rw [hv_expand c]
      simp [hall]
    have := hc.unit
    simp [hc0] at this
  obtain ⟨i₀, hi₀_ne⟩ := hci₀
  have hμ_i₀ : μ i₀ = lam := mul_right_cancel₀ hi₀_ne (hc_dot i₀).symm
  have hvi₀_scale : ∃ s : ℝ, v i₀ = s • c := hc.simple (v i₀) (by rw [hv_eig i₀, hμ_i₀])
  obtain ⟨s, hs⟩ := hvi₀_scale
  have hs_sq : s ^ 2 = 1 := by
    have h1 := hv_ortho i₀ i₀
    simp only [↓reduceIte, hs, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc.unit,
      mul_one] at h1
    nlinarith
  have hμ_lt : ∀ i, i ≠ i₀ → μ i < lam := by
    intro i hne
    apply lt_of_le_of_ne (hμ_le i)
    intro heq
    obtain ⟨t, ht⟩ := hc.simple (v i) (by rw [hv_eig i, heq])
    have ht_sq : t ^ 2 = 1 := by
      have h1 := hv_ortho i i
      simp only [↓reduceIte, ht, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc.unit,
        mul_one] at h1
      nlinarith
    have h0 := hv_ortho i i₀
    simp only [hne, ↓reduceIte, ht, hs, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc.unit,
      mul_one] at h0
    nlinarith
  let w : Fin n → Fin n → ℝ := fun i => if i = i₀ then c else v i
  refine ⟨⟨i₀, μ, w, by simp [w], hμ_i₀, fun i => hC.eigenvalues_nonneg i, hμ_lt, ?_, ?_, ?_⟩⟩
  · intro i
    by_cases hi : i = i₀
    · rw [hi]
      simp [w, hc.mulVec_eq, hμ_i₀]
    · simp [w, hi, hv_eig i]
  · intro i j
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · rw [hi, hj]
      simp [w, hc.unit]
    · rw [hi]
      have h0 := hv_ortho i₀ j
      simp only [show i₀ ≠ j from Ne.symm hj, ↓reduceIte, hs, smul_dotProduct, smul_eq_mul] at h0
      have hs0 : s ≠ 0 := by intro h; rw [h] at hs_sq; norm_num at hs_sq
      have : c ⬝ᵥ v j = 0 := (mul_eq_zero.mp h0).resolve_left hs0
      simp [w, hj, Ne.symm hj, this]
    · rw [hj]
      have h0 := hv_ortho i i₀
      simp only [hi, ↓reduceIte, hs, dotProduct_smul, smul_eq_mul] at h0
      have hs0 : s ≠ 0 := by intro h; rw [h] at hs_sq; norm_num at hs_sq
      have : v i ⬝ᵥ c = 0 := (mul_eq_zero.mp h0).resolve_left hs0
      simp [w, hi, this]
    · simp [w, hi, hj, hv_ortho i j]
  · intro x
    conv_lhs => rw [hv_expand x]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = i₀
    · rw [hi]
      simp only [w, ↓reduceIte, hs, dotProduct_smul, smul_eq_mul, smul_smul]
      rw [show s * (x ⬝ᵥ c) * s = (s ^ 2) * (x ⬝ᵥ c) by ring, hs_sq, one_mul]
    · simp [w, hi]

private lemma AlignedEigenbasis.dot_mulVec {C : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {c : Fin n → ℝ}
    (E : AlignedEigenbasis C lam c) (x : Fin n → ℝ) :
    x ⬝ᵥ (C *ᵥ x) = ∑ i, E.μ i * (x ⬝ᵥ E.w i) ^ 2 := by
  have hx := E.expand x
  conv_lhs => rw [hx]
  rw [mulVec_sum]
  simp only [mulVec_smul, E.mulVec_eq, smul_smul, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, E.ortho, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro i _
  have hsum : ∑ j : Fin n, (if j = i then x ⬝ᵥ E.w j else 0) = x ⬝ᵥ E.w i := by
    simp
  rw [hsum]
  ring

private lemma AlignedEigenbasis.dot_self {C : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {c : Fin n → ℝ}
    (E : AlignedEigenbasis C lam c) (x : Fin n → ℝ) :
    x ⬝ᵥ x = ∑ i, (x ⬝ᵥ E.w i) ^ 2 := by
  have hx := E.expand x
  conv_lhs => rw [hx]
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    E.ortho, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro i _
  have hsum : ∑ j : Fin n, (if j = i then x ⬝ᵥ E.w j else 0) = x ⬝ᵥ E.w i := by
    simp
  rw [hsum]
  ring

private lemma AlignedEigenbasis.coord_abs_le_one {C : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    {c : Fin n → ℝ} (E : AlignedEigenbasis C lam c) (i k : Fin n) : |E.w i k| ≤ 1 := by
  have hsq : (E.w i k) ^ 2 ≤ 1 := by
    have hsum : ∑ j, E.w i j * E.w i j = 1 := by simpa [dotProduct] using E.ortho i i
    have hle : E.w i k * E.w i k ≤ ∑ j, E.w i j * E.w i j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (E.w i j)) (Finset.mem_univ k)
    nlinarith
  nlinarith [sq_abs (E.w i k)]

private lemma AlignedEigenbasis.dot_abs_le {C : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {c : Fin n → ℝ}
    (E : AlignedEigenbasis C lam c) (x : Fin n → ℝ) (i : Fin n) :
    |x ⬝ᵥ E.w i| ≤ (n : ℝ) * ‖x‖ := by
  calc
    |x ⬝ᵥ E.w i| = |∑ k, x k * E.w i k| := rfl
    _ ≤ ∑ k : Fin n, |x k * E.w i k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, ‖x‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      calc
        |x k| * |E.w i k| ≤ ‖x‖ * 1 :=
          mul_le_mul (norm_le_pi_norm x k) (E.coord_abs_le_one i k) (abs_nonneg _) (norm_nonneg x)
        _ = ‖x‖ := mul_one _
    _ = (n : ℝ) * ‖x‖ := by simp

private lemma AlignedEigenbasis.hasDerivAt_coord {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    {lam : ℝ} {c : Fin n → ℝ} (E : AlignedEigenbasis C lam c) {z : ℝ → Fin n → ℝ}
    (hz : IsOjaSolution C z) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => z s ⬝ᵥ E.w i)
      ((E.μ i - z t ⬝ᵥ (C *ᵥ z t)) * (z t ⬝ᵥ E.w i)) t := by
  have hC_symm : Cᵀ = C := by
    ext j k
    simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congrFun (congrFun hC.isHermitian j) k
  have hpi : ∀ k : Fin n, HasDerivAt (fun s => z s k) (ojaField C (z t) k) t := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt.comp_hasDerivAt t
      (hz t ht)
  have hsum : HasDerivAt (fun s => ∑ k : Fin n, z s k * E.w i k)
      (∑ k : Fin n, ojaField C (z t) k * E.w i k) t :=
    HasDerivAt.fun_sum fun k _ => (hpi k).mul_const (E.w i k)
  change HasDerivAt (fun s => ∑ k : Fin n, z s k * E.w i k) _ t
  convert hsum using 1
  calc
    (E.μ i - z t ⬝ᵥ (C *ᵥ z t)) * (z t ⬝ᵥ E.w i)
        = z t ⬝ᵥ (E.μ i • E.w i) - (z t ⬝ᵥ (C *ᵥ z t)) * (z t ⬝ᵥ E.w i) := by
          rw [dotProduct_smul, smul_eq_mul]; ring
    _ = z t ⬝ᵥ (Cᵀ *ᵥ E.w i) - (z t ⬝ᵥ (C *ᵥ z t)) * (z t ⬝ᵥ E.w i) := by
          rw [hC_symm, E.mulVec_eq i]
    _ = (C *ᵥ z t) ⬝ᵥ E.w i - (z t ⬝ᵥ (C *ᵥ z t)) * (z t ⬝ᵥ E.w i) := by
          rw [dotProduct_mulVec, vecMul_transpose]
    _ = ojaField C (z t) ⬝ᵥ E.w i := by
          simp [ojaField, sub_dotProduct, smul_dotProduct, smul_eq_mul]

private lemma AlignedEigenbasis.top_coord_pos {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    {lam : ℝ} {c : Fin n → ℝ} (E : AlignedEigenbasis C lam c) {z : ℝ → Fin n → ℝ}
    (hz : IsOjaSolution C z) (hpos : 0 < z 0 ⬝ᵥ c) {t : ℝ} (ht : 0 ≤ t) :
    0 < z t ⬝ᵥ c := by
  by_contra hnot
  push Not at hnot
  let a₀ : ℝ → ℝ := fun s => z s ⬝ᵥ E.w E.i₀
  have ha₀_eq : ∀ s, a₀ s = z s ⬝ᵥ c := fun s => by simp [a₀, E.w_i₀]
  have hda₀ : ∀ s, 0 ≤ s → HasDerivAt a₀ ((lam - z s ⬝ᵥ (C *ᵥ z s)) * a₀ s) s := by
    intro s hs
    simpa [a₀, E.μ_i₀] using E.hasDerivAt_coord hC hz E.i₀ hs
  have ha₀_cont : ContinuousOn a₀ (Set.Icc 0 t) :=
    fun s hs => (hda₀ s hs.1).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun s => z s ⬝ᵥ (C *ᵥ z s)) (Set.Icc 0 t) := by
    have hfun : (fun s => z s ⬝ᵥ (C *ᵥ z s)) =
        fun s => ∑ i : Fin n, E.μ i * (z s ⬝ᵥ E.w i) ^ 2 :=
      funext fun s => E.dot_mulVec (z s)
    rw [hfun]
    refine continuousOn_sum_finset Finset.univ fun i _ => ?_
    have hci : ContinuousOn (fun s => z s ⬝ᵥ E.w i) (Set.Icc 0 t) :=
      fun s hs => (E.hasDerivAt_coord hC hz i hs.1).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (hci.pow 2)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let S : Set ℝ := {s ∈ Set.Icc 0 t | a₀ s ≤ 0}
  have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, by rwa [ha₀_eq]⟩
  have hS_closed : IsClosed S :=
    ha₀_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  let t₀ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_le : t₀ ≤ t := ht₀_mem.1.2
  have ht₀_nonneg : 0 ≤ t₀ := ht₀_mem.1.1
  have hnonneg_on : ∀ s ∈ Set.Icc 0 t₀, 0 ≤ a₀ s := by
    intro s hs
    by_cases hlt : s < t₀
    · by_contra hneg
      push Not at hneg
      have hsS : s ∈ S := ⟨⟨hs.1, le_of_lt (hlt.trans_le ht₀_le)⟩, le_of_lt hneg⟩
      exact not_lt.mpr (csInf_le hS_bdd hsS) hlt
    · have hs_eq : s = t₀ := le_antisymm hs.2 (not_lt.mp hlt)
      subst hs_eq
      have hpos_left : ∀ s ∈ Set.Ico 0 t₀, 0 < a₀ s := by
        intro u hu
        by_contra hle
        push Not at hle
        exact not_lt.mpr (csInf_le hS_bdd ⟨⟨hu.1, le_of_lt (hu.2.trans_le ht₀_le)⟩, hle⟩) hu.2
      by_cases ht₀0 : t₀ = 0
      · rw [ht₀0, ha₀_eq]
        exact le_of_lt hpos
      · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nonneg (Ne.symm ht₀0)
        have hcont0 : ContinuousWithinAt a₀ (Set.Ico 0 t₀) t₀ :=
          (hda₀ t₀ ht₀_nonneg).continuousAt.continuousWithinAt
        have hnhds : Filter.NeBot (𝓝[Set.Ico 0 t₀] t₀) := by
          rw [nhdsWithin_Ico_eq_nhdsLT ht₀_pos]
          infer_instance
        exact ge_of_tendsto hcont0
          (eventually_nhdsWithin_of_forall fun u hu => le_of_lt (hpos_left u hu))
  let K : ℝ := max M 0 + |lam|
  let h : ℝ → ℝ := fun s => Real.exp (K * s) * a₀ s
  have hh_deriv : ∀ s ∈ Set.Icc 0 t₀,
      HasDerivAt h (Real.exp (K * s) * ((K + lam - z s ⬝ᵥ (C *ᵥ z s)) * a₀ s)) s := by
    intro s hs
    have hexp : HasDerivAt (fun u => Real.exp (K * u)) (Real.exp (K * s) * K) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul K).exp
    have hmul := hexp.mul (hda₀ s hs.1)
    convert hmul using 1
    ring
  have hh_mono : MonotoneOn h (Set.Icc 0 t₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
      (fun s hs => (hh_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hh_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => by
        have hsIcc : s ∈ Set.Icc 0 t₀ := interior_subset hs
        have hbound := hM s ⟨hsIcc.1, hsIcc.2.trans ht₀_le⟩
        have hg_le : z s ⬝ᵥ (C *ᵥ z s) ≤ M := (le_abs_self _).trans hbound
        have hK : 0 ≤ K + lam - z s ⬝ᵥ (C *ᵥ z s) := by
          have : -lam ≤ |lam| := neg_le_abs lam
          have : M ≤ max M 0 := le_max_left M 0
          linarith
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hK (hnonneg_on s hsIcc)))
  have hle0 := hh_mono ⟨le_rfl, ht₀_nonneg⟩ ⟨ht₀_nonneg, le_rfl⟩ ht₀_nonneg
  have hh0 : h 0 = z 0 ⬝ᵥ c := by simp [h, ha₀_eq]
  have hht₀ : h t₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ht₀_mem.2
  linarith

private lemma AlignedEigenbasis.closed_form {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    {lam : ℝ} {c : Fin n → ℝ} (E : AlignedEigenbasis C lam c) {z : ℝ → Fin n → ℝ}
    (hz : IsOjaSolution C z) (hpos : 0 < z 0 ⬝ᵥ c) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i, z t ⬝ᵥ E.w i = (z t ⬝ᵥ c) * ((z 0 ⬝ᵥ E.w i) / (z 0 ⬝ᵥ c)) *
      Real.exp (-(lam - E.μ i) * t)) ∧
    1 / (z t ⬝ᵥ c) ^ 2 - 1 =
      ((1 - z 0 ⬝ᵥ z 0) / (z 0 ⬝ᵥ c) ^ 2) * Real.exp (-2 * lam * t) +
      ∑ i ∈ Finset.univ.filter (fun i => i ≠ E.i₀),
        ((z 0 ⬝ᵥ E.w i) ^ 2 / (z 0 ⬝ᵥ c) ^ 2) * Real.exp (-2 * (lam - E.μ i) * t) := by
  let a : Fin n → ℝ → ℝ := fun i s => z s ⬝ᵥ E.w i
  have ha₀_eq : ∀ s, a E.i₀ s = z s ⬝ᵥ c := fun s => by simp [a, E.w_i₀]
  have ha₀_pos : ∀ s, 0 ≤ s → 0 < a E.i₀ s := fun s hs => by
    rw [ha₀_eq]
    exact E.top_coord_pos hC hz hpos hs
  have hda : ∀ i s, 0 ≤ s → HasDerivAt (a i) ((E.μ i - z s ⬝ᵥ (C *ᵥ z s)) * a i s) s :=
    fun i s hs => E.hasDerivAt_coord hC hz i hs
  have hratio : ∀ i s, 0 ≤ s →
      a i s = a E.i₀ s * (a i 0 / a E.i₀ 0) * Real.exp (-(lam - E.μ i) * s) := by
    intro i s hs
    let φ : ℝ → ℝ := fun u => Real.exp ((lam - E.μ i) * u) * (a i u / a E.i₀ u)
    have hφ : ∀ u, 0 ≤ u → HasDerivAt φ 0 u := by
      intro u hu
      have hne : a E.i₀ u ≠ 0 := (ha₀_pos u hu).ne'
      have hexp : HasDerivAt (fun r => Real.exp ((lam - E.μ i) * r))
          (Real.exp ((lam - E.μ i) * u) * (lam - E.μ i)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (lam - E.μ i)).exp
      have hdiv : HasDerivAt (fun r => a i r / a E.i₀ r)
          (((E.μ i - z u ⬝ᵥ (C *ᵥ z u)) * a i u * a E.i₀ u -
            a i u * ((lam - z u ⬝ᵥ (C *ᵥ z u)) * a E.i₀ u)) / (a E.i₀ u) ^ 2) u := by
        have hd0 := hda E.i₀ u hu
        rw [E.μ_i₀] at hd0
        exact (hda i u hu).div hd0 hne
      convert hexp.mul hdiv using 1
      field_simp [hne]
      ring
    have heq := eq_zero_of_hasDerivAt_zero_Ici hφ hs
    simp only [φ, mul_zero, Real.exp_zero, one_mul] at heq
    have hexp_ne : Real.exp ((lam - E.μ i) * s) ≠ 0 := (Real.exp_pos _).ne'
    have hne : a E.i₀ s ≠ 0 := (ha₀_pos s hs).ne'
    have hmul : a i s = a E.i₀ s * (a i 0 / a E.i₀ 0) * (Real.exp ((lam - E.μ i) * s))⁻¹ := by
      have hdiv_eq : a i s / a E.i₀ s = (a i 0 / a E.i₀ 0) * (Real.exp ((lam - E.μ i) * s))⁻¹ := by
        rw [← heq]
        field_simp [hexp_ne]
      rw [mul_assoc, ← hdiv_eq]
      field_simp [hne]
    rw [hmul, ← Real.exp_neg, neg_mul]
  let ψ : ℝ → ℝ := fun u =>
    Real.exp (2 * lam * u) / (a E.i₀ u) ^ 2 -
      ∑ i : Fin n, (a i 0 / a E.i₀ 0) ^ 2 * Real.exp (2 * E.μ i * u)
  have hψ : ∀ u, 0 ≤ u → HasDerivAt ψ 0 u := by
    intro u hu
    have hne : a E.i₀ u ≠ 0 := (ha₀_pos u hu).ne'
    have hne2 : (a E.i₀ u) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hexp : HasDerivAt (fun r => Real.exp (2 * lam * r))
        (Real.exp (2 * lam * u) * (2 * lam)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (2 * lam)).exp
    have hsq : HasDerivAt (fun r => (a E.i₀ r) ^ 2)
        (2 * a E.i₀ u * ((lam - z u ⬝ᵥ (C *ᵥ z u)) * a E.i₀ u)) u := by
      have hd0 := hda E.i₀ u hu
      rw [E.μ_i₀] at hd0
      have hmul := hd0.mul hd0
      have hfun : (fun r => (a E.i₀ r) ^ 2) = fun r => a E.i₀ r * a E.i₀ r :=
        funext fun r => sq (a E.i₀ r)
      rw [hfun]
      convert hmul using 1
      ring
    have hterm1 : HasDerivAt (fun r => Real.exp (2 * lam * r) / (a E.i₀ r) ^ 2)
        ((Real.exp (2 * lam * u) * (2 * lam) * (a E.i₀ u) ^ 2 -
          Real.exp (2 * lam * u) * (2 * a E.i₀ u * ((lam - z u ⬝ᵥ (C *ᵥ z u)) * a E.i₀ u))) /
          ((a E.i₀ u) ^ 2) ^ 2) u :=
      hexp.div hsq hne2
    have hterm2 : HasDerivAt
        (fun r => ∑ i : Fin n, (a i 0 / a E.i₀ 0) ^ 2 * Real.exp (2 * E.μ i * r))
        (∑ i : Fin n, (a i 0 / a E.i₀ 0) ^ 2 * (Real.exp (2 * E.μ i * u) * (2 * E.μ i))) u := by
      apply HasDerivAt.fun_sum
      intro i _
      have he : HasDerivAt (fun r => Real.exp (2 * E.μ i * r))
          (Real.exp (2 * E.μ i * u) * (2 * E.μ i)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (2 * E.μ i)).exp
      exact he.const_mul _
    convert hterm1.sub hterm2 using 1
    have hquad : z u ⬝ᵥ (C *ᵥ z u) =
        (a E.i₀ u) ^ 2 * ∑ i : Fin n, E.μ i * (a i 0 / a E.i₀ 0) ^ 2 *
          Real.exp (-2 * (lam - E.μ i) * u) := by
      rw [E.dot_mulVec (z u), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change E.μ i * (a i u) ^ 2 = _
      rw [hratio i u hu]
      have hexp_sq : Real.exp (-(lam - E.μ i) * u) ^ 2 = Real.exp (-2 * (lam - E.μ i) * u) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      calc
        E.μ i * (a E.i₀ u * (a i 0 / a E.i₀ 0) * Real.exp (-(lam - E.μ i) * u)) ^ 2
            = (a E.i₀ u) ^ 2 * (E.μ i * (a i 0 / a E.i₀ 0) ^ 2 *
                Real.exp (-(lam - E.μ i) * u) ^ 2) := by ring
        _ = (a E.i₀ u) ^ 2 * (E.μ i * (a i 0 / a E.i₀ 0) ^ 2 *
              Real.exp (-2 * (lam - E.μ i) * u)) := by rw [hexp_sq]
    have hsimp1 : (Real.exp (2 * lam * u) * (2 * lam) * (a E.i₀ u) ^ 2 -
        Real.exp (2 * lam * u) * (2 * a E.i₀ u * ((lam - z u ⬝ᵥ (C *ᵥ z u)) * a E.i₀ u))) /
        ((a E.i₀ u) ^ 2) ^ 2 =
        2 * Real.exp (2 * lam * u) * (z u ⬝ᵥ (C *ᵥ z u)) / (a E.i₀ u) ^ 2 := by
      field_simp [hne]
      ring
    rw [hsimp1, hquad]
    have hcancel : 2 * Real.exp (2 * lam * u) * ((a E.i₀ u) ^ 2 *
        ∑ i : Fin n, E.μ i * (a i 0 / a E.i₀ 0) ^ 2 * Real.exp (-2 * (lam - E.μ i) * u)) /
        (a E.i₀ u) ^ 2 =
        ∑ i : Fin n, (a i 0 / a E.i₀ 0) ^ 2 * (Real.exp (2 * E.μ i * u) * (2 * E.μ i)) := by
      rw [show 2 * Real.exp (2 * lam * u) * ((a E.i₀ u) ^ 2 *
          ∑ i : Fin n, E.μ i * (a i 0 / a E.i₀ 0) ^ 2 * Real.exp (-2 * (lam - E.μ i) * u)) /
          (a E.i₀ u) ^ 2 =
          2 * Real.exp (2 * lam * u) *
            ∑ i : Fin n, E.μ i * (a i 0 / a E.i₀ 0) ^ 2 * Real.exp (-2 * (lam - E.μ i) * u) by
        field_simp [hne]]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hexp_mul : Real.exp (2 * lam * u) * Real.exp (-2 * (lam - E.μ i) * u) =
          Real.exp (2 * E.μ i * u) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        2 * Real.exp (2 * lam * u) * (E.μ i * (a i 0 / a E.i₀ 0) ^ 2 *
            Real.exp (-2 * (lam - E.μ i) * u))
            = (a i 0 / a E.i₀ 0) ^ 2 * ((Real.exp (2 * lam * u) *
                Real.exp (-2 * (lam - E.μ i) * u)) * (2 * E.μ i)) := by ring
        _ = (a i 0 / a E.i₀ 0) ^ 2 * (Real.exp (2 * E.μ i * u) * (2 * E.μ i)) := by
            rw [hexp_mul]
    rw [hcancel, sub_self]
  have hψ_eq := eq_zero_of_hasDerivAt_zero_Ici hψ ht
  simp only [ψ, mul_zero, Real.exp_zero, mul_one] at hψ_eq
  refine ⟨fun i => by simpa [a, ha₀_eq] using hratio i t ht, ?_⟩
  have hne0 : a E.i₀ 0 ≠ 0 := (ha₀_pos 0 le_rfl).ne'
  have hsum_zero : ∑ i : Fin n, (a i 0 / a E.i₀ 0) ^ 2 = (z 0 ⬝ᵥ z 0) / (a E.i₀ 0) ^ 2 := by
    rw [E.dot_self (z 0), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow]
  have hinv_eq : 1 / (a E.i₀ t) ^ 2 =
      ((1 - z 0 ⬝ᵥ z 0) / (a E.i₀ 0) ^ 2) * Real.exp (-2 * lam * t) +
      ∑ i : Fin n, (a i 0 / a E.i₀ 0) ^ 2 * Real.exp (-2 * (lam - E.μ i) * t) := by
    have hmul : Real.exp (2 * lam * t) / (a E.i₀ t) ^ 2 =
        (1 - z 0 ⬝ᵥ z 0) / (a E.i₀ 0) ^ 2 +
        ∑ i : Fin n, (a i 0 / a E.i₀ 0) ^ 2 * Real.exp (2 * E.μ i * t) := by
      rw [hsum_zero] at hψ_eq
      linarith [sub_div (1 : ℝ) (z 0 ⬝ᵥ z 0) ((a E.i₀ 0) ^ 2)]
    have hmul2 := congrArg (· * Real.exp (-2 * lam * t)) hmul
    simp only [add_mul, Finset.sum_mul] at hmul2
    have hlhs : Real.exp (2 * lam * t) / (a E.i₀ t) ^ 2 * Real.exp (-2 * lam * t) =
        1 / (a E.i₀ t) ^ 2 := by
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      have : 2 * lam * t + -2 * lam * t = 0 := by ring
      rw [this, Real.exp_zero]
    rw [hlhs] at hmul2
    rw [hmul2]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hsplit : ∑ i : Fin n, (a i 0 / a E.i₀ 0) ^ 2 * Real.exp (-2 * (lam - E.μ i) * t) =
      1 + ∑ i ∈ Finset.univ.filter (fun i => i ≠ E.i₀),
        ((z 0 ⬝ᵥ E.w i) ^ 2 / (z 0 ⬝ᵥ c) ^ 2) * Real.exp (-2 * (lam - E.μ i) * t) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ E.i₀)]
    have hmain : (a E.i₀ 0 / a E.i₀ 0) ^ 2 * Real.exp (-2 * (lam - E.μ E.i₀) * t) = 1 := by
      rw [div_self hne0, E.μ_i₀]
      simp
    rw [hmain]
    congr 1
    have hfilt : Finset.univ.erase E.i₀ = Finset.univ.filter (fun i => i ≠ E.i₀) := by
      ext i
      simp
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_pow, ha₀_eq 0]
  rw [← ha₀_eq t, hinv_eq, hsplit, ha₀_eq 0]
  ring

private lemma tendsto_oja_pos {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) {lam : ℝ}
    {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c) {z : ℝ → Fin n → ℝ}
    (hz : IsOjaSolution C z) (hpos : 0 < z 0 ⬝ᵥ c) :
    Tendsto z atTop (𝓝 c) := by
  obtain ⟨E⟩ := exists_alignedEigenbasis hC hc
  have hexp0 : ∀ {r : ℝ}, 0 < r → Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (𝓝 0) := by
    intro r hr
    have hneg : Tendsto (fun t : ℝ => -r * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id
    exact Real.tendsto_exp_atBot.comp hneg
  have hinv_tendsto : Tendsto (fun t => 1 / (z t ⬝ᵥ c) ^ 2 - 1) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun t =>
        ((1 - z 0 ⬝ᵥ z 0) / (z 0 ⬝ᵥ c) ^ 2) * Real.exp (-2 * lam * t) +
        ∑ i ∈ Finset.univ.filter (fun i => i ≠ E.i₀),
          ((z 0 ⬝ᵥ E.w i) ^ 2 / (z 0 ⬝ᵥ c) ^ 2) * Real.exp (-2 * (lam - E.μ i) * t))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => ((1 - z 0 ⬝ᵥ z 0) / (z 0 ⬝ᵥ c) ^ 2) *
          Real.exp (-2 * lam * t)) atTop (𝓝 0) := by
        simpa [neg_mul] using (hexp0 (by linarith [hc.pos] : 0 < 2 * lam)).const_mul
          ((1 - z 0 ⬝ᵥ z 0) / (z 0 ⬝ᵥ c) ^ 2)
      have h2 : Tendsto (fun t => ∑ i ∈ Finset.univ.filter (fun i => i ≠ E.i₀),
          ((z 0 ⬝ᵥ E.w i) ^ 2 / (z 0 ⬝ᵥ c) ^ 2) * Real.exp (-2 * (lam - E.μ i) * t))
          atTop (𝓝 0) := by
        have hsum := tendsto_sum_finset (Finset.univ.filter (fun i => i ≠ E.i₀)) fun i hi => by
          have hgap : 0 < 2 * (lam - E.μ i) := by
            linarith [E.μ_lt i (Finset.mem_filter.mp hi).2]
          simpa [neg_mul] using (hexp0 hgap).const_mul ((z 0 ⬝ᵥ E.w i) ^ 2 / (z 0 ⬝ᵥ c) ^ 2)
        simpa using hsum
      simpa using h1.add h2
    refine hrhs.congr' (eventually_atTop.mpr ⟨0, fun t ht => ?_⟩)
    exact (E.closed_form hC hz hpos ht).2.symm
  have hinv_one : Tendsto (fun t => 1 / (z t ⬝ᵥ c) ^ 2) atTop (𝓝 1) := by
    have hadd := hinv_tendsto.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [sub_add_cancel] using hadd
  have hsq_one : Tendsto (fun t => (z t ⬝ᵥ c) ^ 2) atTop (𝓝 1) := by
    have := hinv_one.inv₀ one_ne_zero
    simpa using this
  have ha₀_one : Tendsto (fun t => z t ⬝ᵥ c) atTop (𝓝 1) := by
    have hsqrt : Tendsto (fun t => Real.sqrt ((z t ⬝ᵥ c) ^ 2)) atTop (𝓝 1) := by
      have hcomp := (Real.continuous_sqrt.tendsto 1).comp hsq_one
      rw [Real.sqrt_one] at hcomp
      exact hcomp
    refine hsqrt.congr' (eventually_atTop.mpr ⟨0, fun t ht => ?_⟩)
    exact Real.sqrt_sq (E.top_coord_pos hC hz hpos ht).le
  have hcoord : ∀ i, Tendsto (fun t => z t ⬝ᵥ E.w i) atTop (𝓝 (if i = E.i₀ then 1 else 0)) := by
    intro i
    by_cases hi : i = E.i₀
    · rw [hi]
      simpa [E.w_i₀] using ha₀_one
    · simp only [hi, ↓reduceIte]
      have hgap : 0 < lam - E.μ i := sub_pos.mpr (E.μ_lt i hi)
      have hprod : Tendsto (fun t => (z t ⬝ᵥ c) * ((z 0 ⬝ᵥ E.w i) / (z 0 ⬝ᵥ c)) *
          Real.exp (-(lam - E.μ i) * t)) atTop (𝓝 0) := by
        simpa using ((ha₀_one.mul_const ((z 0 ⬝ᵥ E.w i) / (z 0 ⬝ᵥ c))).mul (hexp0 hgap))
      refine hprod.congr' (eventually_atTop.mpr ⟨0, fun t ht => ?_⟩)
      exact ((E.closed_form hC hz hpos ht).1 i).symm
  have hsum : Tendsto (fun t => ∑ i : Fin n, (z t ⬝ᵥ E.w i) • E.w i) atTop
      (𝓝 (∑ i : Fin n, (if i = E.i₀ then (1 : ℝ) else 0) • E.w i)) :=
    tendsto_sum_finset _ fun i _ => (hcoord i).smul_const (E.w i)
  have hlim : (∑ i : Fin n, (if i = E.i₀ then (1 : ℝ) else 0) • E.w i) = c := by
    simp [E.w_i₀]
  rw [hlim] at hsum
  exact hsum.congr fun t => (E.expand (z t)).symm

private lemma exp_stable_coord_bounds {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    {lam : ℝ} {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c) (E : AlignedEigenbasis C lam c)
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le_lam : κ ≤ lam)
    (hκ_le_gap : ∀ i, i ≠ E.i₀ → κ ≤ lam - E.μ i)
    {z : ℝ → Fin n → ℝ} (hz : IsOjaSolution C z)
    (hlt : ‖z 0 - c‖ < 1 / (40 * ((n : ℝ) + 1) ^ 2)) {t : ℝ} (ht : 0 ≤ t) :
    |z t ⬝ᵥ c - 1| ≤ 40 * ((n : ℝ) + 1) * Real.exp (-κ * t) * ‖z 0 - c‖ ∧
    ∀ i, i ≠ E.i₀ → |z t ⬝ᵥ E.w i| ≤ 4 * ((n : ℝ) + 1) * Real.exp (-κ * t) * ‖z 0 - c‖ := by
  let S := Finset.univ.filter (fun i : Fin n => i ≠ E.i₀)
  let M : ℝ := (n : ℝ) + 1
  have hM_ge : 1 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hM_pos : 0 < M := by linarith
  let d₀ := ‖z 0 - c‖
  have hd₀_nonneg : 0 ≤ d₀ := norm_nonneg _
  have hMd_le : M * d₀ ≤ 1 / (40 * M) := by
    have h1 : M * (1 / (40 * M ^ 2)) = 1 / (40 * M) := by field_simp [hM_pos.ne']
    have h2 : M * d₀ ≤ M * (1 / (40 * M ^ 2)) := mul_le_mul_of_nonneg_left hlt.le hM_pos.le
    linarith
  have hMd_lt : M * d₀ < 1 / 40 := by
    have h1 : M * (1 / (40 * M ^ 2)) = 1 / (40 * M) := by field_simp [hM_pos.ne']
    have h2 : M * d₀ < M * (1 / (40 * M ^ 2)) := mul_lt_mul_of_pos_left hlt hM_pos
    have h3 : 1 / (40 * M) ≤ 1 / 40 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have ha₀_diff : |z 0 ⬝ᵥ c - 1| ≤ M * d₀ := by
    have h1 : z 0 ⬝ᵥ c - 1 = (z 0 - c) ⬝ᵥ E.w E.i₀ := by
      rw [E.w_i₀, sub_dotProduct, hc.unit]
    rw [h1]
    exact (E.dot_abs_le (z 0 - c) E.i₀).trans
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hd₀_nonneg)
  have ha₀_lo : (1 / 2 : ℝ) ≤ z 0 ⬝ᵥ c := by linarith [(abs_le.mp ha₀_diff).1]
  have ha₀_hi : z 0 ⬝ᵥ c ≤ 2 := by linarith [(abs_le.mp ha₀_diff).2]
  have hpos : 0 < z 0 ⬝ᵥ c := by linarith
  have hai_bound : ∀ i ∈ S, |z 0 ⬝ᵥ E.w i| ≤ M * d₀ := by
    intro i hi
    have h0 : c ⬝ᵥ E.w i = 0 := by
      have := E.ortho E.i₀ i
      rw [E.w_i₀] at this
      simpa [Ne.symm (Finset.mem_filter.mp hi).2] using this
    have h1 : z 0 ⬝ᵥ E.w i = (z 0 - c) ⬝ᵥ E.w i := by
      rw [sub_dotProduct, h0, sub_zero]
    rw [h1]
    exact (E.dot_abs_le (z 0 - c) i).trans
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hd₀_nonneg)
  have hsum_sq : ∑ i ∈ S, (z 0 ⬝ᵥ E.w i) ^ 2 ≤ M * d₀ := by
    have hcard : (S.card : ℝ) ≤ M := by
      have : (S.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ n)
      dsimp [M]
      linarith
    have hle1 : ∑ i ∈ S, (z 0 ⬝ᵥ E.w i) ^ 2 ≤ ∑ _i ∈ S, (M * d₀) * (1 / (40 * M)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hb := hai_bound i hi
      calc
        (z 0 ⬝ᵥ E.w i) ^ 2 = |z 0 ⬝ᵥ E.w i| * |z 0 ⬝ᵥ E.w i| := by rw [← sq_abs, sq]
        _ ≤ (M * d₀) * (1 / (40 * M)) :=
          mul_le_mul hb (hb.trans hMd_le) (abs_nonneg _) (mul_nonneg hM_pos.le hd₀_nonneg)
    calc
      ∑ i ∈ S, (z 0 ⬝ᵥ E.w i) ^ 2 ≤ (S.card : ℝ) * ((M * d₀) * (1 / (40 * M))) := by
        simpa using hle1
      _ ≤ M * ((M * d₀) * (1 / (40 * M))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (1 / 40) * (M * d₀) := by field_simp [hM_pos.ne']
      _ ≤ M * d₀ := by nlinarith [mul_nonneg hM_pos.le hd₀_nonneg]
  have hnorm_diff : |1 - z 0 ⬝ᵥ z 0| ≤ 4 * M * d₀ := by
    have hdot : z 0 ⬝ᵥ z 0 = (z 0 ⬝ᵥ c) ^ 2 + ∑ i ∈ S, (z 0 ⬝ᵥ E.w i) ^ 2 := by
      rw [E.dot_self (z 0), ← Finset.add_sum_erase _ _ (Finset.mem_univ E.i₀), E.w_i₀]
      congr 1
      have : Finset.univ.erase E.i₀ = S := by ext i; simp [S]
      rw [this]
    rw [hdot]
    have hsub : 1 - ((z 0 ⬝ᵥ c) ^ 2 + ∑ i ∈ S, (z 0 ⬝ᵥ E.w i) ^ 2) =
        -(z 0 ⬝ᵥ c - 1) * (z 0 ⬝ᵥ c + 1) - ∑ i ∈ S, (z 0 ⬝ᵥ E.w i) ^ 2 := by ring
    rw [hsub]
    have h1 : |-(z 0 ⬝ᵥ c - 1) * (z 0 ⬝ᵥ c + 1)| ≤ 3 * (M * d₀) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ z 0 ⬝ᵥ c + 1)]
      nlinarith [ha₀_diff, ha₀_hi, mul_nonneg hM_pos.le hd₀_nonneg]
    have h2 : |∑ i ∈ S, (z 0 ⬝ᵥ E.w i) ^ 2| = ∑ i ∈ S, (z 0 ⬝ᵥ E.w i) ^ 2 :=
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have htri := abs_sub (-(z 0 ⬝ᵥ c - 1) * (z 0 ⬝ᵥ c + 1)) (∑ i ∈ S, (z 0 ⬝ᵥ E.w i) ^ 2)
    linarith
  have hcf := E.closed_form hC hz hpos ht
  have hexp_lam : Real.exp (-2 * lam * t) ≤ Real.exp (-κ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [hκ_le_lam, hc.pos, ht])
  have hexp_gap : ∀ i ∈ S, Real.exp (-2 * (lam - E.μ i) * t) ≤ Real.exp (-κ * t) := fun i hi =>
    Real.exp_le_exp.mpr (by nlinarith [hκ_le_gap i (Finset.mem_filter.mp hi).2, hκ_pos, ht])
  have hexp_gap1 : ∀ i ∈ S, Real.exp (-(lam - E.μ i) * t) ≤ Real.exp (-κ * t) := fun i hi =>
    Real.exp_le_exp.mpr (by nlinarith [hκ_le_gap i (Finset.mem_filter.mp hi).2, ht])
  have ha₀_sq_ge : (1 / 4 : ℝ) ≤ (z 0 ⬝ᵥ c) ^ 2 := by nlinarith
  have hinv_diff : |1 / (z t ⬝ᵥ c) ^ 2 - 1| ≤ 20 * M * Real.exp (-κ * t) * d₀ := by
    rw [hcf.2]
    have htri := abs_add_le
      (((1 - z 0 ⬝ᵥ z 0) / (z 0 ⬝ᵥ c) ^ 2) * Real.exp (-2 * lam * t))
      (∑ i ∈ S, ((z 0 ⬝ᵥ E.w i) ^ 2 / (z 0 ⬝ᵥ c) ^ 2) * Real.exp (-2 * (lam - E.μ i) * t))
    have ht1 : |((1 - z 0 ⬝ᵥ z 0) / (z 0 ⬝ᵥ c) ^ 2) * Real.exp (-2 * lam * t)| ≤
        16 * M * Real.exp (-κ * t) * d₀ := by
      rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (sq_pos_of_pos hpos)]
      have hdiv : |1 - z 0 ⬝ᵥ z 0| / (z 0 ⬝ᵥ c) ^ 2 ≤ 4 * |1 - z 0 ⬝ᵥ z 0| := by
        rw [div_le_iff₀ (sq_pos_of_pos hpos)]
        nlinarith [abs_nonneg (1 - z 0 ⬝ᵥ z 0)]
      calc
        |1 - z 0 ⬝ᵥ z 0| / (z 0 ⬝ᵥ c) ^ 2 * Real.exp (-2 * lam * t)
            ≤ (4 * (4 * M * d₀)) * Real.exp (-κ * t) :=
          mul_le_mul (hdiv.trans (by linarith)) hexp_lam (Real.exp_pos _).le (by positivity)
        _ = 16 * M * Real.exp (-κ * t) * d₀ := by ring
    have ht2 : |∑ i ∈ S, ((z 0 ⬝ᵥ E.w i) ^ 2 / (z 0 ⬝ᵥ c) ^ 2) *
        Real.exp (-2 * (lam - E.μ i) * t)| ≤ 4 * M * Real.exp (-κ * t) * d₀ := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le)]
      calc
        ∑ i ∈ S, ((z 0 ⬝ᵥ E.w i) ^ 2 / (z 0 ⬝ᵥ c) ^ 2) * Real.exp (-2 * (lam - E.μ i) * t)
            ≤ ∑ i ∈ S, ((z 0 ⬝ᵥ E.w i) ^ 2 / (1 / 4)) * Real.exp (-κ * t) := by
          apply Finset.sum_le_sum
          intro i hi
          apply mul_le_mul _ (hexp_gap i hi) (Real.exp_pos _).le (by positivity)
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) ha₀_sq_ge
        _ = 4 * (∑ i ∈ S, (z 0 ⬝ᵥ E.w i) ^ 2) * Real.exp (-κ * t) := by
          rw [← Finset.sum_mul, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ 4 * (M * d₀) * Real.exp (-κ * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_sq (by norm_num))
            (Real.exp_pos _).le
        _ = 4 * M * Real.exp (-κ * t) * d₀ := by ring
    linarith
  have ha_t_pos : 0 < z t ⬝ᵥ c := E.top_coord_pos hC hz hpos ht
  have ha_t_le : z t ⬝ᵥ c ≤ 2 := by
    have hexp_le1 : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hκ_pos, ht])
    have hbd : |1 / (z t ⬝ᵥ c) ^ 2 - 1| ≤ 1 / 2 := by
      calc
        |1 / (z t ⬝ᵥ c) ^ 2 - 1| ≤ 20 * M * Real.exp (-κ * t) * d₀ := hinv_diff
        _ ≤ 20 * M * 1 * d₀ := by
          have : 20 * M * Real.exp (-κ * t) ≤ 20 * M * 1 :=
            mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
          exact mul_le_mul_of_nonneg_right this hd₀_nonneg
        _ ≤ 1 / 2 := by linarith
    have hge : 1 / 2 ≤ 1 / (z t ⬝ᵥ c) ^ 2 := by linarith [(abs_le.mp hbd).1]
    have hsq : (z t ⬝ᵥ c) ^ 2 ≤ 2 := by
      have := (le_div_iff₀ (sq_pos_of_pos ha_t_pos)).mp hge
      linarith
    nlinarith
  refine ⟨?_, fun i hi => ?_⟩
  · have hid : z t ⬝ᵥ c - 1 =
        -((z t ⬝ᵥ c) ^ 2 / (z t ⬝ᵥ c + 1)) * (1 / (z t ⬝ᵥ c) ^ 2 - 1) := by
      field_simp [ha_t_pos.ne', (by linarith : z t ⬝ᵥ c + 1 ≠ 0)]
      ring
    rw [hid, abs_mul, abs_neg, abs_of_pos (div_pos (sq_pos_of_pos ha_t_pos) (by linarith))]
    have hfac : (z t ⬝ᵥ c) ^ 2 / (z t ⬝ᵥ c + 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < z t ⬝ᵥ c + 1)]
      nlinarith
    calc
      (z t ⬝ᵥ c) ^ 2 / (z t ⬝ᵥ c + 1) * |1 / (z t ⬝ᵥ c) ^ 2 - 1|
          ≤ 2 * (20 * M * Real.exp (-κ * t) * d₀) :=
        mul_le_mul hfac hinv_diff (abs_nonneg _) (by norm_num)
      _ = 40 * M * Real.exp (-κ * t) * d₀ := by ring
  · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hcf.1 i, abs_mul, abs_mul, abs_of_pos ha_t_pos, abs_div, abs_of_pos hpos,
      abs_of_pos (Real.exp_pos _)]
    have hdiv : |z 0 ⬝ᵥ E.w i| / (z 0 ⬝ᵥ c) ≤ 2 * (M * d₀) := by
      rw [div_le_iff₀ hpos]
      nlinarith [hai_bound i hiS, ha₀_lo, mul_nonneg hM_pos.le hd₀_nonneg]
    calc
      (z t ⬝ᵥ c) * (|z 0 ⬝ᵥ E.w i| / (z 0 ⬝ᵥ c)) * Real.exp (-(lam - E.μ i) * t)
          ≤ (2 * (2 * (M * d₀))) * Real.exp (-κ * t) :=
        mul_le_mul (mul_le_mul ha_t_le hdiv (by positivity) (by norm_num))
          (hexp_gap1 i hiS) (Real.exp_pos _).le (by positivity)
      _ = 4 * M * Real.exp (-κ * t) * d₀ := by ring

private lemma exp_stable_pos {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) {lam : ℝ}
    {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c) (E : AlignedEigenbasis C lam c) :
    ∃ δ > 0, ∃ K > 0, ∃ κ > 0, ∀ z : ℝ → Fin n → ℝ, IsOjaSolution C z →
      ‖z 0 - c‖ < δ → ∀ t, 0 ≤ t → ‖z t - c‖ ≤ K * Real.exp (-κ * t) * ‖z 0 - c‖ := by
  let S := Finset.univ.filter (fun i : Fin n => i ≠ E.i₀)
  let κ : ℝ := if hS : S.Nonempty then min lam (S.inf' hS fun i => lam - E.μ i) else lam
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    split_ifs with hS
    · exact lt_min hc.pos ((Finset.lt_inf'_iff hS).mpr fun i hi =>
        sub_pos.mpr (E.μ_lt i (Finset.mem_filter.mp hi).2))
    · exact hc.pos
  have hκ_le_lam : κ ≤ lam := by
    dsimp only [κ]
    split_ifs with hS
    · exact min_le_left _ _
    · exact le_rfl
  have hκ_le_gap : ∀ i, i ≠ E.i₀ → κ ≤ lam - E.μ i := by
    intro i hi
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    dsimp only [κ]
    split_ifs with hS
    · exact (min_le_right _ _).trans (Finset.inf'_le _ hiS)
    · exact absurd ⟨i, hiS⟩ hS
  let M : ℝ := (n : ℝ) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := 1 / (40 * M ^ 2)
  let K : ℝ := 44 * M ^ 2
  refine ⟨δ, by positivity, K, by positivity, κ, hκ_pos, fun z hz hlt t ht => ?_⟩
  obtain ⟨ha_t_diff, hai_t⟩ :=
    exp_stable_coord_bounds hC hc E hκ_pos hκ_le_lam hκ_le_gap hz hlt ht
  let d₀ := ‖z 0 - c‖
  have hd₀_nonneg : 0 ≤ d₀ := norm_nonneg _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  have hexp_diff : (z t - c) k =
      (z t ⬝ᵥ c - 1) * E.w E.i₀ k + ∑ i ∈ S, (z t ⬝ᵥ E.w i) * E.w i k := by
    have hzt := congrFun (E.expand (z t)) k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hzt
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ E.i₀), E.w_i₀] at hzt
    have hS_eq : Finset.univ.erase E.i₀ = S := by ext i; simp [S]
    rw [hS_eq] at hzt
    change z t k - c k = _
    rw [hzt, E.w_i₀]
    ring
  rw [Real.norm_eq_abs, hexp_diff]
  have hterm0 : |(z t ⬝ᵥ c - 1) * E.w E.i₀ k| ≤ 40 * M * Real.exp (-κ * t) * d₀ := by
    rw [abs_mul]
    calc
      |z t ⬝ᵥ c - 1| * |E.w E.i₀ k| ≤ (40 * M * Real.exp (-κ * t) * d₀) * 1 :=
        mul_le_mul ha_t_diff (E.coord_abs_le_one E.i₀ k) (abs_nonneg _) (by positivity)
      _ = 40 * M * Real.exp (-κ * t) * d₀ := mul_one _
  have htermS : |∑ i ∈ S, (z t ⬝ᵥ E.w i) * E.w i k| ≤
      4 * (n : ℝ) * M * Real.exp (-κ * t) * d₀ := by
    calc
      |∑ i ∈ S, (z t ⬝ᵥ E.w i) * E.w i k|
          ≤ ∑ i ∈ S, |(z t ⬝ᵥ E.w i) * E.w i k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (4 * M * Real.exp (-κ * t) * d₀) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        calc
          |z t ⬝ᵥ E.w i| * |E.w i k| ≤ (4 * M * Real.exp (-κ * t) * d₀) * 1 :=
            mul_le_mul (hai_t i (Finset.mem_filter.mp hi).2) (E.coord_abs_le_one i k)
              (abs_nonneg _) (by positivity)
          _ = 4 * M * Real.exp (-κ * t) * d₀ := mul_one _
      _ = (S.card : ℝ) * (4 * M * Real.exp (-κ * t) * d₀) := by simp
      _ ≤ (n : ℝ) * (4 * M * Real.exp (-κ * t) * d₀) := by
        have hcard : (S.card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ n)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * (n : ℝ) * M * Real.exp (-κ * t) * d₀ := by ring
  have htri := abs_add_le ((z t ⬝ᵥ c - 1) * E.w E.i₀ k) (∑ i ∈ S, (z t ⬝ᵥ E.w i) * E.w i k)
  have hcomb : 40 * M + 4 * (n : ℝ) * M ≤ K := by
    dsimp [K, M]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hfinal : (40 * M + 4 * (n : ℝ) * M) * (Real.exp (-κ * t) * d₀) ≤
      K * (Real.exp (-κ * t) * d₀) :=
    mul_le_mul_of_nonneg_right hcomb (by positivity)
  linarith

end Helpers

/-- **Convergence of the averaged Oja rule** (Oja 1982). Let `C` be a real symmetric positive
semidefinite `n × n` matrix with a simple top eigenvalue `λ₁ > 0` and unit eigenvector `c`. Then
every solution `z` of `z' = C z - (zᵀ C z) z` on `[0, ∞)` with `z(0) ⬝ᵥ c > 0` converges to `c`,
and every solution with `z(0) ⬝ᵥ c < 0` converges to `-c`.

Source: E. Oja, "A simplified neuron model as a principal component analyzer", J. Math. Biol. 15
(1982) 267–273. -/
public theorem tendsto_oja {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) {lam : ℝ}
    {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c) {z : ℝ → Fin n → ℝ}
    (hz : IsOjaSolution C z) :
    (0 < z 0 ⬝ᵥ c → Tendsto z atTop (𝓝 c)) ∧ (z 0 ⬝ᵥ c < 0 → Tendsto z atTop (𝓝 (-c))) := by
  refine ⟨tendsto_oja_pos hC hc hz, fun hneg => ?_⟩
  have hpos : 0 < (-z 0) ⬝ᵥ c := by simp [neg_dotProduct]; linarith
  have ht := tendsto_oja_pos hC hc (isOjaSolution_neg hz) hpos
  simpa using ht.neg

/-- **Exponential stability of the principal eigenvector** (Oja 1982). Under the hypotheses of
`tendsto_oja`, there are `δ > 0`, `K > 0` and `κ > 0` such that every solution `z` of the
averaged Oja ODE on `[0, ∞)` with `‖z(0) - c‖ < δ` satisfies
`‖z(t) - c‖ ≤ K e^{-κ t} ‖z(0) - c‖` for all `t ≥ 0`, and likewise every solution with
`‖z(0) + c‖ < δ` satisfies `‖z(t) + c‖ ≤ K e^{-κ t} ‖z(0) + c‖` for all `t ≥ 0`.

Source: E. Oja, "A simplified neuron model as a principal component analyzer", J. Math. Biol. 15
(1982) 267–273. -/
public theorem exponentially_stable_oja {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) {lam : ℝ} {c : Fin n → ℝ} (hc : IsTopEigenvector C lam c) :
    ∃ δ > 0, ∃ K > 0, ∃ κ > 0, ∀ z : ℝ → Fin n → ℝ, IsOjaSolution C z →
      (‖z 0 - c‖ < δ → ∀ t, 0 ≤ t → ‖z t - c‖ ≤ K * Real.exp (-κ * t) * ‖z 0 - c‖) ∧
      (‖z 0 + c‖ < δ → ∀ t, 0 ≤ t → ‖z t + c‖ ≤ K * Real.exp (-κ * t) * ‖z 0 + c‖) := by
  obtain ⟨E⟩ := exists_alignedEigenbasis hC hc
  obtain ⟨δ, hδ, K, hK, κ, hκ, hbound⟩ := exp_stable_pos hC hc E
  refine ⟨δ, hδ, K, hK, κ, hκ, fun z hz => ⟨hbound z hz, fun hlt t ht => ?_⟩⟩
  have hlt' : ‖(-z 0) - c‖ < δ := by
    have : (-z 0) - c = -(z 0 + c) := by abel
    rwa [this, norm_neg]
  have hb := hbound (fun s => -z s) (isOjaSolution_neg hz) hlt' t ht
  have h1 : (-z t) - c = -(z t + c) := by abel
  have h2 : (-z 0) - c = -(z 0 + c) := by abel
  rw [h1, h2, norm_neg, norm_neg] at hb
  exact hb

end WantedExt.Biology.Neuroscience.OjaRuleWanted
