/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantFourier3D

/-!
# Recovering a symmetric matrix from its values on null frames

Linear-algebra core of `NearConstantFourier3D.fourier_quadratic`, without the hypotheses on the
conductivity. Let `M` be a complex symmetric `3 × 3` matrix with `κ·M = 0` for some `κ ≠ 0`. For
an orthonormal basis `b` put `τ = |κ|/√2`, `ζ = τ (b₀ + i b₁)` and `η = iκ - ζ`. If
`|η·Mζ| ≤ |κ|² E` for every `b` for which `η` is null with `|η| = |κ|`, then every entry of `M`
is at most `11 E`.

## Main results

* `frame_core`: one frame.
* `entries_le_of_frames`: the entry bound.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The hypothesis on the frame values at the frequency `κ`, with constant `E`. -/
def FrameValuesLe (M : Matrix (Fin 3) (Fin 3) ℂ) (κ : R3) (E : ℝ) : Prop :=
  ∀ b : OrthonormalBasis (Fin 3) ℝ R3,
    ∑ j, ((κ j : ℂ) * I - nullVec b (‖κ‖ / √2) j) ^ 2 = 0 →
    ∑ j, ‖(κ j : ℂ) * I - nullVec b (‖κ‖ / √2) j‖ ^ 2 = ‖κ‖ ^ 2 →
    ‖∑ i, ∑ j, ((κ i : ℂ) * I - nullVec b (‖κ‖ / √2) i) * M i j * nullVec b (‖κ‖ / √2) j‖ ≤
      ‖κ‖ ^ 2 * E

/-- One frame `a, c, e` at the frequency `κ = r e`. -/
theorem frame_core {M : Matrix (Fin 3) (Fin 3) ℂ} (hs : ∀ i j, M i j = M j i) {r E : ℝ}
    (hr : 0 < r) {a c e : R3} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (he : ‖e‖ = 1) (hac : ⟪a, c⟫ = 0)
    (hae : ⟪a, e⟫ = 0) (hce : ⟪c, e⟫ = 0) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hdv : ∀ j, ∑ i, (e i : ℂ) * M i j = 0) (hP : FrameValuesLe M (r • e) E) :
    ‖bil M a a / 2 - bil M c c / 4 + σ * (I * (bil M a c / √2))‖ ≤ E := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have hre : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.le]
  set q : R3 := (√2)⁻¹ • (σ • c + e)
  have hsc : ‖σ • c + e‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, norm_smul, inner_smul_left, hce, hc, he, mul_one, Real.norm_eq_abs,
      sq_abs, hσ]
    norm_num
  have hsc' : ‖e - σ • c‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, hce, hc, he, mul_one,
      Real.norm_eq_abs, sq_abs, hσ]
    norm_num
  have hq : ‖q‖ = 1 := by
    have : ‖q‖ ^ 2 = 1 := by
      simp only [q]
      rw [norm_smul, mul_pow, hsc, norm_inv, Real.norm_of_nonneg h2.le, inv_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg q]
  have haq : ⟪a, q⟫ = 0 := by
    simp only [q, inner_smul_right, inner_add_right, hac, hae]; ring
  obtain ⟨b, hb0, hb1⟩ := exists_basis_pair ha hq haq
  set τ := r / √2
  have hτ2 : τ ^ 2 = r ^ 2 / 2 := by simp only [τ]; rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hz : ∀ j, nullVec b τ j = (τ : ℂ) * a j + ((r / 2 : ℝ) : ℂ) * (σ * c j + e j) * I := by
    intro j
    simp only [nullVec, cvec, hb0, hb1, q, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have : τ * ((√2)⁻¹ * (σ * c j + e j)) = r / 2 * (σ * c j + e j) := by
      calc τ * ((√2)⁻¹ * (σ * c j + e j)) = r / (√2 * √2) * (σ * c j + e j) := by
            simp only [τ]; ring
        _ = _ := by rw [h22]
    rw [this]; push_cast; ring
  have hη : ∀ j, (((r • e : R3) j : ℝ) : ℂ) * I - nullVec b τ j =
      cvec (-(τ • a)) ((r / 2) • (e - σ • c)) j := by
    intro j
    rw [hz]
    simp only [cvec, PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul]
    push_cast; ring
  have hn1 : ‖-(τ • a)‖ ^ 2 = r ^ 2 / 2 := by
    rw [norm_neg, norm_smul, ha, mul_one, Real.norm_eq_abs, sq_abs, hτ2]
  have hn2 : ‖(r / 2) • (e - σ • c)‖ ^ 2 = r ^ 2 / 2 := by
    rw [norm_smul, mul_pow, hsc', Real.norm_eq_abs, sq_abs]; ring
  have hin : ⟪-(τ • a), (r / 2) • (e - σ • c)⟫ = 0 := by
    simp only [inner_neg_left, inner_smul_left, inner_smul_right, inner_sub_right, hac, hae]
    simp
  have hη' : ∀ j, (((r • e : R3) j : ℝ) : ℂ) * I - nullVec b (r / √2) j =
      cvec (-(τ • a)) ((r / 2) • (e - σ • c)) j := hη
  have hP' := hP b (by rw [hre]; simp only [hη']; rw [sum_sq_cvec, hn1, hn2, hin]; simp)
    (by rw [hre]; simp only [hη']; rw [sum_norm_sq_cvec, hn1, hn2]; ring)
  rw [hre] at hP'
  change ‖∑ i, ∑ j, ((((r • e : R3) i : ℝ) : ℂ) * I - nullVec b τ i) * M i j *
      nullVec b τ j‖ ≤ r ^ 2 * E at hP'
  have hval := frame_value hs (a := a) (c := c) hdv (τ : ℂ) ((r / 2 : ℝ) : ℂ) (σ : ℂ)
  have heq : ∑ i, ∑ j, ((((r • e : R3) i : ℝ) : ℂ) * I - nullVec b τ i) * M i j *
      nullVec b τ j = -((r : ℂ) ^ 2 * (bil M a a / 2 - bil M c c / 4 +
        σ * (I * (bil M a c / √2)))) := by
    have h3 : ∀ i, (((r • e : R3) i : ℝ) : ℂ) * I = 2 * ((r / 2 : ℝ) : ℂ) * e i * I := fun i => by
      simp only [PiLp.smul_apply, smul_eq_mul]; push_cast; ring
    simp only [hz, h3]
    rw [hval]
    have h4 : (τ : ℂ) ^ 2 = r ^ 2 / 2 := by exact_mod_cast hτ2
    have h5 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have h6 : (τ : ℂ) = r / √2 := by simp only [τ]; push_cast; rfl
    rw [h4, h5, h6]
    push_cast; field_simp; ring
  rw [heq, norm_neg, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr.le] at hP'
  exact le_of_mul_le_mul_left hP' (pow_pos hr 2)

/-- **Entry bound from the frame values.** -/
theorem entries_le_of_frames {M : Matrix (Fin 3) (Fin 3) ℂ} (hs : ∀ i j, M i j = M j i)
    {κ : R3} (hκ : κ ≠ 0) (hdv : ∀ j, ∑ i, (κ i : ℂ) * M i j = 0) {E : ℝ}
    (hP : FrameValuesLe M κ E) (i j : Fin 3) : ‖M i j‖ ≤ 11 * E := by
  have hr : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  obtain ⟨f, hf⟩ := exists_basis_last (e := ‖κ‖⁻¹ • κ) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'])
  have hκf : ‖κ‖ • f 2 = κ := by rw [hf, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have ho : ∀ k l, k ≠ l → ⟪f k, f l⟫ = 0 := fun k l h => f.orthonormal.2 h
  have h1 : ∀ k, ‖f k‖ = 1 := f.orthonormal.1
  have hdv' : ∀ j, ∑ i, (f 2 i : ℂ) * M i j = 0 := fun j => by
    have h := hdv j
    have h3 : ∀ i, (κ i : ℂ) = (‖κ‖ : ℂ) * f 2 i := fun i => by
      conv_lhs => rw [← hκf]
      simp
    simp only [h3, mul_assoc, ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hr.ne')
  have hP2 : FrameValuesLe M (‖κ‖ • f 2) E := by rw [hκf]; exact hP
  have key := fun (a c : R3) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : ⟪a, c⟫ = 0)
      (hae : ⟪a, f 2⟫ = 0) (hce : ⟪c, f 2⟫ = 0) (σ : ℝ) (hσ : σ ^ 2 = 1) =>
    frame_core hs hr ha hc (h1 2) hac hae hce hσ hdv' hP2
  have k1 := key (f 0) (f 1) (h1 0) (h1 1) (ho _ _ (by decide)) (ho _ _ (by decide))
    (ho _ _ (by decide)) 1 (by norm_num)
  have k2 := key (f 0) (f 1) (h1 0) (h1 1) (ho _ _ (by decide)) (ho _ _ (by decide))
    (ho _ _ (by decide)) (-1) (by norm_num)
  have k3 := key (f 1) (f 0) (h1 1) (h1 0) (ho _ _ (by decide)) (ho _ _ (by decide))
    (ho _ _ (by decide)) 1 (by norm_num)
  have k4 := key (f 1) (f 0) (h1 1) (h1 0) (ho _ _ (by decide)) (ho _ _ (by decide))
    (ho _ _ (by decide)) (-1) (by norm_num)
  rw [bil_comm hs (f 1) (f 0)] at k3 k4
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul, ← sub_eq_add_neg] at k1 k2 k3 k4
  obtain ⟨hp, hq, hs'⟩ := abs_entries_of_frames k1 k2 k3 k4
  have hu : ∀ k l, ‖(f k l : ℂ)‖ ≤ 1 := fun k l => by
    rw [norm_real]; exact (PiLp.norm_apply_le (f k) l).trans_eq (h1 k)
  have hE : 0 ≤ E := (norm_nonneg _).trans k1
  have huu : ∀ k l m n, ‖(f k l : ℂ) * f m n‖ ≤ 1 := fun k l m n => by
    rw [norm_mul]
    exact (mul_le_mul (hu _ _) (hu _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [entry_expand hs f hdv' i j]
  calc _ ≤ ‖(f 0 i : ℂ) * f 0 j * bil M (f 0) (f 0)‖ +
        ‖((f 0 i : ℂ) * f 1 j + f 1 i * f 0 j) * bil M (f 0) (f 1)‖ +
        ‖(f 1 i : ℂ) * f 1 j * bil M (f 1) (f 1)‖ := norm_add₃_le
    _ ≤ 1 * (4 * E) + (1 + 1) * (3 / 2 * E) + 1 * (4 * E) := by
        rw [norm_mul (_ * _), norm_mul (_ + _), norm_mul (_ * _)]
        gcongr
        · exact huu _ _ _ _
        · exact (norm_add_le _ _).trans (add_le_add (huu _ _ _ _) (huu _ _ _ _))
        · exact huu _ _ _ _
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D
