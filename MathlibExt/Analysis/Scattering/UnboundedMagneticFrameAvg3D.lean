/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanRotationAverage3D

/-!
# Unbounded magnetic stability, Theorem A, rung MS7a: the fibre average over frames

PAPER_STEP (haberman-mag-stab-3d) Step 4a. For `H : ℝ³ → ℝ³` with transform `Ĥ`, Haberman's
quantity `J(r, U) = U(e₁ + i e₂)·Ĥ(r U e₃)` (arXiv 1512.01580, l.1211) controls the part of `Ĥ`
orthogonal to the ray: averaged over `O(3)`, `|J(r, ·)|` bounds the sphere mean of `|Ĥ_⊥(r ω)|`.
The two frames `U` and `U R`, `R` the reflection in the plane `e₂^⊥`, have the same `e₃` axis and
give `J = α + iβ` and `α - iβ`; `|α + iβ| + |α - iβ| ≥ √2 (|α|² + |β|²)^{1/2}`.

This section first gives the two invariances of the Haar probability `rotRho` on `O(3)` that the
average needs and that Mathlib provides only for left translations: right translations
(`rotRho_map_mul_right`) and inversion (`rotRho_inv`), both from uniqueness of Haar measure on
the compact group.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

open MeasureTheory Set Real
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

section Haar

/-- A left-invariant probability measure on `O(3)` is `rotRho`. -/
theorem eq_rotRho_of_isMulLeftInvariant (μ : Measure Rot) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] (h1 : μ univ = 1) : μ = rotRho := by
  have h := Measure.haarMeasure_unique μ ⊤
  rw [TopologicalSpace.PositiveCompacts.coe_top, h1, one_smul] at h
  exact h

/-- **Right invariance** of the Haar probability on the compact group `O(3)`. -/
theorem rotRho_map_mul_right (g : Rot) : rotRho.map (· * g) = rotRho := by
  have hm : Measurable fun U : Rot => U * g := (continuous_id.mul continuous_const).measurable
  have : IsFiniteMeasure (rotRho.map (· * g)) := by
    constructor; rw [Measure.map_apply hm MeasurableSet.univ]; simp
  refine eq_rotRho_of_isMulLeftInvariant _ ?_
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, rotRho_univ]

instance : rotRho.IsMulRightInvariant := ⟨rotRho_map_mul_right⟩

/-- **Inversion invariance** of the Haar probability on `O(3)`. -/
theorem rotRho_inv : rotRho.inv = rotRho := by
  have : IsFiniteMeasure rotRho.inv := by
    constructor; rw [Measure.inv_apply, inv_univ]; simp
  refine eq_rotRho_of_isMulLeftInvariant _ ?_
  rw [Measure.inv_apply, inv_univ, rotRho_univ]

instance : rotRho.IsInvInvariant := ⟨rotRho_inv⟩

/-- The sphere mean as a Haar mean with `U` itself (not `U⁻¹`): `∫ G(U ξ) dρ = ⨍_{S²} G(‖ξ‖ ω)`. -/
theorem lintegral_rot_apply' (G : R3 → ℝ≥0∞) (hG : Measurable G) (ξ : R3) :
    ∫⁻ U, G (rotU U ξ) ∂rotRho = sphAvg G ‖ξ‖ := by
  rw [← lintegral_rot_apply G hG ξ, ← lintegral_inv_eq_self]
  congr 1

end Haar

section Frame

/-- The standard basis vector `eⱼ`. -/
def bv (j : Fin 3) : R3 := EuclideanSpace.single j 1

/-- Haberman's frame vector `U(e₁ + i e₂)` (Lean indices `0, 1`), read off `U`'s columns; the same
convention as `UnboundedMagneticPhaseFrame3D.frameZ`. -/
def frameZ (U : Rot) (j : Fin 3) : ℂ := (rotU U (bv 0) j : ℂ) + Complex.I * (rotU U (bv 1) j : ℂ)

/-- **Haberman's `J(r, U) = U(e₁ + i e₂)·Ĥ(r U e₃)`** (arXiv 1512.01580, l.1211), `Hh j = 𝓕(Hⱼ)`. -/
def habJ (Hh : Fin 3 → R3 → ℂ) (r : ℝ) (U : Rot) : ℂ :=
  ∑ j, frameZ U j * Hh j (r • rotU U (bv 2))

/-- `|v_⊥|² = |v|² - |ω·v|²`, the part of `v ∈ ℂ³` orthogonal to the unit vector `ω`. -/
def perpSq (v : Fin 3 → ℂ) (ω : R3) : ℝ := ∑ j, ‖v j‖ ^ 2 - ‖∑ j, (ω j : ℂ) * v j‖ ^ 2

/-- The `i`-th coordinate of `v` in the frame `(U e₁, U e₂, U e₃)`. -/
def frameCoord (U : Rot) (i : Fin 3) (v : Fin 3 → ℂ) : ℂ := ∑ j, (rotU U (bv i) j : ℂ) * v j

theorem inner_rot_bv (U : Rot) (i : Fin 3) (x : R3) :
    inner ℝ (rotU U (bv i)) x = ((rotU U).symm x) i := by
  conv_lhs => rw [← (rotU U).apply_symm_apply x]
  rw [LinearIsometryEquiv.inner_map_map, bv, EuclideanSpace.inner_single_left]
  simp

theorem sum_sq_inner_rot_bv (U : Rot) (x : R3) :
    ∑ i, (inner ℝ (rotU U (bv i)) x) ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [inner_rot_bv]
  rw [← (rotU U).symm.norm_map x, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem frameCoord_eq (U : Rot) (i : Fin 3) (v : Fin 3 → ℂ) :
    frameCoord U i v = (inner ℝ (rotU U (bv i)) (WithLp.toLp 2 fun j => (v j).re) : ℂ) +
      Complex.I * (inner ℝ (rotU U (bv i)) (WithLp.toLp 2 fun j => (v j).im) : ℂ) := by
  simp only [frameCoord, real_inner_comm _ (rotU U (bv i)), PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← Complex.re_add_im (v j)]
  ring

/-- **Parseval in a frame**: `∑ᵢ |frameCoord U i v|² = ∑ⱼ |vⱼ|²`. -/
theorem sum_norm_sq_frameCoord (U : Rot) (v : Fin 3 → ℂ) :
    ∑ i, ‖frameCoord U i v‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  have h : ∀ i, ‖frameCoord U i v‖ ^ 2 =
      (inner ℝ (rotU U (bv i)) (WithLp.toLp 2 fun j => (v j).re)) ^ 2 +
        (inner ℝ (rotU U (bv i)) (WithLp.toLp 2 fun j => (v j).im)) ^ 2 := fun i => by
    rw [frameCoord_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, sum_sq_inner_rot_bv, sum_sq_inner_rot_bv,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Real.norm_eq_abs, sq_abs]; ring

theorem habJ_eq (Hh : Fin 3 → R3 → ℂ) (r : ℝ) (U : Rot) :
    habJ Hh r U = frameCoord U 0 (fun j => Hh j (r • rotU U (bv 2))) +
      Complex.I * frameCoord U 1 (fun j => Hh j (r • rotU U (bv 2))) := by
  simp only [habJ, frameZ, frameCoord, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `|J|² ≤ ...`: the two in-plane frame coordinates give the orthogonal part. -/
theorem perpSq_eq (U : Rot) (v : Fin 3 → ℂ) :
    perpSq v (rotU U (bv 2)) = ‖frameCoord U 0 v‖ ^ 2 + ‖frameCoord U 1 v‖ ^ 2 := by
  have h := sum_norm_sq_frameCoord U v
  rw [Fin.sum_univ_three] at h
  rw [perpSq, ← h]
  simp only [frameCoord]
  ring

/-- The reflection `R` in the plane `e₂^⊥` (Lean index `1`): fixes `e₁, e₃`, sends `e₂ ↦ -e₂`. -/
def reflR : Rot := Unitary.linearIsometryEquiv.symm (Submodule.reflection (ℝ ∙ bv 1)ᗮ)

theorem rotU_reflR_bv1 : rotU reflR (bv 1) = -bv 1 := by
  rw [reflR, rotU_linearIsometryEquiv_symm]
  exact Submodule.reflection_orthogonalComplement_singleton_eq_neg _

theorem rotU_reflR_of_ne {i : Fin 3} (hi : i ≠ 1) : rotU reflR (bv i) = bv i := by
  rw [reflR, rotU_linearIsometryEquiv_symm]
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, bv, bv, EuclideanSpace.inner_single_left]
  simp [hi]

theorem rotU_mul_apply (U W : Rot) (x : R3) : rotU (U * W) x = rotU U (rotU W x) := by
  simp [rotU_apply]

theorem habJ_mul_reflR (Hh : Fin 3 → R3 → ℂ) (r : ℝ) (U : Rot) :
    habJ Hh r (U * reflR) = frameCoord U 0 (fun j => Hh j (r • rotU U (bv 2))) -
      Complex.I * frameCoord U 1 (fun j => Hh j (r • rotU U (bv 2))) := by
  have h0 : rotU (U * reflR) (bv 0) = rotU U (bv 0) := by
    rw [rotU_mul_apply, rotU_reflR_of_ne (by decide)]
  have h1 : rotU (U * reflR) (bv 1) = -rotU U (bv 1) := by
    rw [rotU_mul_apply, rotU_reflR_bv1, map_neg]
  have h2 : rotU (U * reflR) (bv 2) = rotU U (bv 2) := by
    rw [rotU_mul_apply, rotU_reflR_of_ne (by decide)]
  simp only [habJ, frameZ, frameCoord, h0, h1, h2, PiLp.neg_apply, Complex.ofReal_neg,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sqrt_two_mul_le (a b : ℂ) :
    Real.sqrt 2 * Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ‖a + Complex.I * b‖ + ‖a - Complex.I * b‖ := by
  have h1 : 2 * ‖a‖ ≤ ‖a + Complex.I * b‖ + ‖a - Complex.I * b‖ := by
    have := norm_add_le (a + Complex.I * b) (a - Complex.I * b)
    have e : a + Complex.I * b + (a - Complex.I * b) = 2 * a := by ring
    rw [e, norm_mul] at this; simpa using this
  have h2 : 2 * ‖b‖ ≤ ‖a + Complex.I * b‖ + ‖a - Complex.I * b‖ := by
    have := norm_sub_le (a + Complex.I * b) (a - Complex.I * b)
    have e : a + Complex.I * b - (a - Complex.I * b) = 2 * Complex.I * b := by ring
    rw [e, norm_mul, norm_mul, Complex.norm_I] at this; simpa using this
  rw [← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have ha := norm_nonneg a; have hb := norm_nonneg b
  nlinarith [h1, h2]

/-- **The fibre inequality**: `√2 |Ĥ_⊥(r U e₃)| ≤ |J(r, U)| + |J(r, U R)|`. -/
theorem sqrt_two_mul_perp_le (Hh : Fin 3 → R3 → ℂ) (r : ℝ) (U : Rot) :
    Real.sqrt 2 * Real.sqrt (perpSq (fun j => Hh j (r • rotU U (bv 2))) (rotU U (bv 2))) ≤
      ‖habJ Hh r U‖ + ‖habJ Hh r (U * reflR)‖ := by
  rw [perpSq_eq, habJ_eq, habJ_mul_reflR]
  exact sqrt_two_mul_le _ _

/-- The orthogonal part on the unit sphere, as the integrand of `sphAvg`:
`G_r(x) = |Ĥ_⊥(r x)|` with `⊥` taken against `x`. -/
def perpG (Hh : Fin 3 → R3 → ℂ) (r : ℝ) (x : R3) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (perpSq (fun j => Hh j (r • x)) x))

theorem measurable_perpG (Hh : Fin 3 → R3 → ℂ) (hH : ∀ j, Measurable (Hh j)) (r : ℝ) :
    Measurable (perpG Hh r) := by
  unfold perpG perpSq
  have hc : ∀ j, Measurable fun x : R3 => Hh j (r • x) := fun j =>
    (hH j).comp (measurable_const_smul r)
  have hx : ∀ j : Fin 3, Measurable fun x : R3 => ((x j : ℝ) : ℂ) := fun j =>
    Complex.measurable_ofReal.comp (measurable_pi_apply j |>.comp
      (PiLp.continuous_ofLp 2 _).measurable)
  refine ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp ?_)
  refine (Finset.measurable_sum _ fun j _ => (hc j).norm.pow_const 2).sub ?_
  exact (Finset.measurable_sum _ fun j _ => (hx j).mul (hc j)).norm.pow_const 2

theorem continuous_rotU_apply (x : R3) : Continuous fun U : Rot => rotU U x :=
  (continuous_subtype_val (p := (· ∈ unitary (R3 →L[ℝ] R3)))).clm_apply continuous_const

theorem measurable_habJ (Hh : Fin 3 → R3 → ℂ) (hH : ∀ j, Measurable (Hh j)) (r : ℝ) :
    Measurable (habJ Hh r) := by
  have hc : ∀ x : R3, ∀ j : Fin 3, Measurable fun U : Rot => ((rotU U x j : ℝ) : ℂ) := fun x j =>
    Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_rotU_apply x)).measurable)
  refine Finset.measurable_sum _ fun j _ => ?_
  refine ((hc _ j).add (measurable_const.mul (hc _ j))).mul ?_
  exact (hH j).comp (((continuous_rotU_apply (bv 2)).const_smul r).measurable)

theorem norm_bv (j : Fin 3) : ‖bv j‖ = 1 := by simp [bv]

/-- **MS7a, the fibre average** (PAPER_STEP Step 4a): `√2 ⨍_{S²} |Ĥ_⊥(r ω)| ≤ 2 ∫_{O(3)} |J(r, U)|`. -/
theorem sqrt_two_mul_sphAvg_perpG_le (Hh : Fin 3 → R3 → ℂ) (hH : ∀ j, Measurable (Hh j))
    (r : ℝ) :
    ENNReal.ofReal (Real.sqrt 2) * sphAvg (perpG Hh r) 1 ≤ 2 * ∫⁻ U, ‖habJ Hh r U‖ₑ ∂rotRho := by
  have hJ := measurable_habJ Hh hH r
  rw [← norm_bv 2, ← lintegral_rot_apply' _ (measurable_perpG Hh hH r),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ U, ENNReal.ofReal (Real.sqrt 2) * perpG Hh r (rotU U (bv 2)) ∂rotRho
      ≤ ∫⁻ U, (‖habJ Hh r U‖ₑ + ‖habJ Hh r (U * reflR)‖ₑ) ∂rotRho := by
        refine lintegral_mono fun U => ?_
        rw [perpG, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
          ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (sqrt_two_mul_perp_le Hh r U)
    _ = 2 * ∫⁻ U, ‖habJ Hh r U‖ₑ ∂rotRho := by
        rw [lintegral_add_left hJ.eNorm, lintegral_mul_right_eq_self (fun U => ‖habJ Hh r U‖ₑ),
          two_mul]

end Frame

end MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
