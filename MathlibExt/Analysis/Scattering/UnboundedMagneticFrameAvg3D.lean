/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanRotationAverage3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-!
# Unbounded magnetic stability, Theorem A, rung MS7: frame selection, fibre average, ball/tail, rate

PAPER_STEP (haberman-mag-stab-3d) Steps 3-4 and §4.1. For `H : ℝ³ → ℝ³` with transform `Ĥ`,
Haberman's quantity `J(r, U) = U(e₁ + i e₂)·Ĥ(r U e₃)` (arXiv 1512.01580, l.1211) controls the part
of `Ĥ` orthogonal to the ray.

* MS7a, `sqrt_two_mul_sphAvg_perpG_le`: `√2 ⨍_{S²} |Ĥ_⊥(r ω)| ≤ 2 ∫_{O(3)} |J(r, U)| dρ(U)`. The
  frames `U` and `U R`, `R` the reflection in `e₂^⊥`, share the axis `U e₃` and give `J = α ± iβ`;
  `|α + iβ| + |α - iβ| ≥ √2 (|α|² + |β|²)^{1/2}`. This needs right and inversion invariance of the
  Haar probability on the non-abelian `O(3)`, which Mathlib gives only for left translations; both
  are proved here from uniqueness of Haar measure (`rotRho_map_mul_right`, `rotRho_inv`).
* MS7b, `lintegral_closedBall_perpSqG_le`: from Step 2's output `HabStep2Bound` (one bad set of
  frames of mass `≤ β`, `|J| ≤ η` off it, for all `0 < r ≤ ρ`) and `|Ĥ| ≤ K`,
  `∫_{|ξ| ≤ ρ} |Ĥ_⊥|² ≤ (4π/3) ρ³ K (√2 η + 2 K β)`.
* MS7c: `curlHm1Sq_le` (Lagrange's identity, `|k × v|²/|k|² = |v_⊥|²`), the tail
  `∫_{|k| > ρ} |Ĥ_⊥|² ≤ ρ^{-2s} B` under `∫ |k|^{2s}|Ĥ|² ≤ B`, and the headline `habCurlRate`:
  `‖curl H‖_{Ḣ^{-1}} ≤ C T^{-θ₁}` with `a, b, θ₁` and `C` explicit and `θ₁ > 0` (`habTheta1_pos`).

`HabStep2Bound` and the moment bound `B` are hypotheses here: they are MS6's and MS8's outputs.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

open MeasureTheory Set Real
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open scoped FourierTransform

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
def rotFrameZ (U : Rot) (j : Fin 3) : ℂ := (rotU U (bv 0) j : ℂ) + Complex.I * (rotU U (bv 1) j : ℂ)

/-- **Haberman's `J(r, U) = U(e₁ + i e₂)·Ĥ(r U e₃)`** (arXiv 1512.01580, l.1211), `Hh j = 𝓕(Hⱼ)`. -/
def habJ (Hh : Fin 3 → R3 → ℂ) (r : ℝ) (U : Rot) : ℂ :=
  ∑ j, rotFrameZ U j * Hh j (r • rotU U (bv 2))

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
  simp only [habJ, rotFrameZ, frameCoord, Finset.mul_sum, ← Finset.sum_add_distrib]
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
  simp only [habJ, rotFrameZ, frameCoord, h0, h1, h2, PiLp.neg_apply, Complex.ofReal_neg,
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

/-- **MS7a, the fibre average** (PAPER_STEP Step 4a):
`√2 ⨍_{S²} |Ĥ_⊥(r ω)| ≤ 2 ∫_{O(3)} |J(r, U)|`. -/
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

section Ball

/-! ## MS7b: the good/bad split and the ball bound

Polar coordinates on a ball (`lintegral_closedBall_eq`, `lintegral_Ioc_sq`,
`lintegral_closedBall_le`) are re-proved here from `lintegral_eq_sphere_radial` with the same proof
as `W12RotationQuant3D.lean` (#1394 lineage), which this file does not import. -/

theorem sph_univ_mul_sphAvg (G : R3 → ℝ≥0∞) (t : ℝ) :
    ENNReal.ofReal (4 * π) * sphAvg G t = ∫⁻ ω, G (t • (ω : R3)) ∂sph := by
  unfold sphAvg
  rw [← sph_univ, ← mul_assoc, ENNReal.mul_inv_cancel (by rw [sph_univ]; positivity)
    (by rw [sph_univ]; exact ENNReal.ofReal_ne_top), one_mul]

/-- **Polar coordinates on a ball**: `∫_{‖ξ‖ ≤ ρ} G = 4π ∫_0^ρ t² ⨍_{S²} G(tω) dσ(ω) dt`. -/
theorem lintegral_closedBall_eq {G : R3 → ℝ≥0∞} (hG : Measurable G) (ρ : ℝ) :
    ∫⁻ ξ in Metric.closedBall (0 : R3) ρ, G ξ =
      ENNReal.ofReal (4 * π) * ∫⁻ t in Ioc 0 ρ, ENNReal.ofReal (t ^ 2) * sphAvg G t := by
  have hB : MeasurableSet (Metric.closedBall (0 : R3) ρ) :=
    Metric.isClosed_closedBall.measurableSet
  rw [← lintegral_indicator hB, lintegral_eq_sphere_radial _ (hG.indicator hB)]
  have hpt : ∀ ω : Metric.sphere (0 : R3) 1,
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
          (Metric.closedBall (0 : R3) ρ).indicator G (t • (ω : R3)) =
        ∫⁻ t in Ioc 0 ρ, ENNReal.ofReal (t ^ 2) * G (t • (ω : R3)) := by
    intro ω
    have hω : ‖(ω : R3)‖ = 1 := by simp
    have h1 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
          (Metric.closedBall (0 : R3) ρ).indicator G (t • (ω : R3)) =
        (Iic ρ).indicator (fun t => ENNReal.ofReal (t ^ 2) * G (t • (ω : R3))) t := by
      intro t ht
      have hn : ‖t • (ω : R3)‖ = t := by
        rw [norm_smul, hω, mul_one, Real.norm_of_nonneg (le_of_lt ht)]
      by_cases h : t ≤ ρ
      · rw [indicator_of_mem (show t • (ω : R3) ∈ Metric.closedBall (0 : R3) ρ by
            rw [mem_closedBall_zero_iff, hn]; exact h),
          indicator_of_mem (show t ∈ Iic ρ from h)]
      · rw [indicator_of_notMem (show t • (ω : R3) ∉ Metric.closedBall (0 : R3) ρ by
            rw [mem_closedBall_zero_iff, hn]; exact h),
          indicator_of_notMem (show t ∉ Iic ρ from h), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  simp_rw [hpt]
  have hm : Measurable fun p : Metric.sphere (0 : R3) 1 × ℝ =>
      ENNReal.ofReal (p.2 ^ 2) * G (p.2 • (p.1 : R3)) :=
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)).mul
      (hG.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))
  rw [lintegral_lintegral_swap (f := fun (ω : Metric.sphere (0 : R3) 1) (t : ℝ) =>
      ENNReal.ofReal (t ^ 2) * G (t • (ω : R3))) hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  have hmt : Measurable fun ω : Metric.sphere (0 : R3) 1 => G (t • (ω : R3)) :=
    hG.comp (show Continuous fun ω : Metric.sphere (0 : R3) 1 => t • (ω : R3) by
      fun_prop).measurable
  rw [lintegral_const_mul _ hmt, ← sph_univ_mul_sphAvg]
  ring

theorem lintegral_Ioc_sq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ t in Ioc 0 ρ, ENNReal.ofReal (t ^ 2) = ENNReal.ofReal (ρ ^ 3 / 3) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((continuous_pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall fun t => by positivity),
    ← intervalIntegral.integral_of_le hρ, integral_pow]
  norm_num

/-- If every sphere mean of `G` at radius `0 < t ≤ ρ` is `≤ S`, then
`∫_{‖ξ‖ ≤ ρ} G ≤ (4π/3) ρ³ S`. -/
theorem lintegral_closedBall_le {G : R3 → ℝ≥0∞} (hG : Measurable G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {S : ℝ≥0∞} (hS : ∀ t ∈ Ioc 0 ρ, sphAvg G t ≤ S) :
    ∫⁻ ξ in Metric.closedBall (0 : R3) ρ, G ξ ≤ ENNReal.ofReal (4 * π / 3 * ρ ^ 3) * S := by
  rw [lintegral_closedBall_eq hG]
  calc ENNReal.ofReal (4 * π) * ∫⁻ t in Ioc 0 ρ, ENNReal.ofReal (t ^ 2) * sphAvg G t
      ≤ ENNReal.ofReal (4 * π) * ∫⁻ t in Ioc 0 ρ, ENNReal.ofReal (t ^ 2) * S := by
        gcongr ENNReal.ofReal (4 * π) * ?_
        exact setLIntegral_mono' measurableSet_Ioc fun t ht => mul_le_mul' le_rfl (hS t ht)
    _ = ENNReal.ofReal (4 * π / 3 * ρ ^ 3) * S := by
        have hm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ 2) :=
          ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)
        rw [lintegral_mul_const _ hm,
          lintegral_Ioc_sq hρ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-- **Haberman's Step 2 output** (PAPER_STEP Step 2, the MS6 → MS7 interface): one bad set of
frames of Haar mass `≤ β`, off which `|J(r, U)| ≤ η` for every `0 < r ≤ ρ`. -/
def HabStep2Bound (Hh : Fin 3 → R3 → ℂ) (ρ η β : ℝ) : Prop :=
  ∃ Bad : Set Rot, MeasurableSet Bad ∧ rotRho Bad ≤ ENNReal.ofReal β ∧
    ∀ r ∈ Ioc 0 ρ, ∀ U ∉ Bad, ‖habJ Hh r U‖ ≤ η

theorem perpSq_le_sum (v : Fin 3 → ℂ) (ω : R3) : perpSq v ω ≤ ∑ j, ‖v j‖ ^ 2 := by
  unfold perpSq; linarith [sq_nonneg ‖∑ j, (ω j : ℂ) * v j‖]

/-- `|J(r, U)| ≤ √2 K` when `|Ĥ| ≤ K`. -/
theorem norm_habJ_le (Hh : Fin 3 → R3 → ℂ) {K : ℝ} (hK : ∀ x, ∑ j, ‖Hh j x‖ ^ 2 ≤ K ^ 2)
    (hK0 : 0 ≤ K) (r : ℝ) (U : Rot) : ‖habJ Hh r U‖ ≤ Real.sqrt 2 * K := by
  set v : Fin 3 → ℂ := fun j => Hh j (r • rotU U (bv 2))
  have hp := (perpSq_eq U v).symm.trans_le ((perpSq_le_sum v _).trans (hK _))
  rw [habJ_eq]
  set a := frameCoord U 0 v; set b := frameCoord U 1 v
  have h1 : ‖a + Complex.I * b‖ ≤ ‖a‖ + ‖b‖ := by
    simpa [norm_mul, Complex.norm_I] using norm_add_le a (Complex.I * b)
  refine h1.trans ?_
  rw [← Real.sqrt_sq hK0, ← Real.sqrt_mul (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- **The good/bad split** at one radius: `∫_{O(3)} |J(r, ·)| ≤ η + √2 K β`. -/
theorem lintegral_enorm_habJ_le (Hh : Fin 3 → R3 → ℂ) {K : ℝ}
    (hK : ∀ x, ∑ j, ‖Hh j x‖ ^ 2 ≤ K ^ 2) (hK0 : 0 ≤ K) {r η : ℝ} {Bad : Set Rot}
    (hBad : MeasurableSet Bad) (hgood : ∀ U ∉ Bad, ‖habJ Hh r U‖ ≤ η) :
    ∫⁻ U, ‖habJ Hh r U‖ₑ ∂rotRho ≤
      ENNReal.ofReal η + ENNReal.ofReal (Real.sqrt 2 * K) * rotRho Bad := by
  rw [← lintegral_add_compl _ hBad, add_comm]
  gcongr
  · calc ∫⁻ U in Badᶜ, ‖habJ Hh r U‖ₑ ∂rotRho ≤ ∫⁻ _ in Badᶜ, ENNReal.ofReal η ∂rotRho :=
          setLIntegral_mono measurable_const fun U hU => by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hgood U hU)
      _ ≤ ENNReal.ofReal η := by
          rw [setLIntegral_const]
          exact mul_le_of_le_one_right' (prob_le_one)
  · calc ∫⁻ U in Bad, ‖habJ Hh r U‖ₑ ∂rotRho
          ≤ ∫⁻ _ in Bad, ENNReal.ofReal (Real.sqrt 2 * K) ∂rotRho :=
          setLIntegral_mono measurable_const fun U _ => by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_habJ_le Hh hK hK0 r U)
      _ = _ := by rw [setLIntegral_const]

/-- The integrand `|Ĥ_⊥(ξ)|²` with `⊥` against `ξ/|ξ|` (`= |ξ × Ĥ(ξ)|²/|ξ|²`, MS7c). -/
def perpSqG (Hh : Fin 3 → R3 → ℂ) (ξ : R3) : ℝ≥0∞ :=
  ENNReal.ofReal (perpSq (fun j => Hh j ξ) (‖ξ‖⁻¹ • ξ))

theorem continuous_perpSq : Continuous fun p : (Fin 3 → ℂ) × R3 => perpSq p.1 p.2 := by
  unfold perpSq
  have hv : ∀ j : Fin 3, Continuous fun p : (Fin 3 → ℂ) × R3 => p.1 j := fun j =>
    (continuous_apply j).comp continuous_fst
  have hw : ∀ j : Fin 3, Continuous fun p : (Fin 3 → ℂ) × R3 => ((p.2 j : ℝ) : ℂ) := fun j =>
    Complex.continuous_ofReal.comp ((continuous_apply j).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  exact (continuous_finsetSum _ fun j _ => (hv j).norm.pow 2).sub
    ((continuous_finsetSum _ fun j _ => (hw j).mul (hv j)).norm.pow 2)

theorem measurable_perpSqG (Hh : Fin 3 → R3 → ℂ) (hH : ∀ j, Measurable (Hh j)) :
    Measurable (perpSqG Hh) := by
  have h1 : Measurable fun ξ : R3 => (fun j => Hh j ξ : Fin 3 → ℂ) := Measurable.of_eval hH
  have h2 : Measurable fun ξ : R3 => ‖ξ‖⁻¹ • ξ :=
    (continuous_norm.measurable.inv).smul measurable_id
  exact ENNReal.measurable_ofReal.comp (continuous_perpSq.measurable.comp (h1.prodMk h2))

theorem sphAvg_perpSqG_le (Hh : Fin 3 → R3 → ℂ) {K : ℝ}
    (hK : ∀ x, ∑ j, ‖Hh j x‖ ^ 2 ≤ K ^ 2) (hK0 : 0 ≤ K) {r : ℝ} (hr : 0 < r) :
    sphAvg (perpSqG Hh) r ≤ ENNReal.ofReal K * sphAvg (perpG Hh r) 1 := by
  unfold sphAvg
  rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr with ω
  have hω : ‖(ω : R3)‖ = 1 := by simp
  have hn : ‖r • (ω : R3)‖⁻¹ • (r • (ω : R3)) = (ω : R3) := by
    rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul]
  rw [perpSqG, perpG, hn, one_smul, ← ENNReal.ofReal_mul hK0]
  refine ENNReal.ofReal_le_ofReal ?_
  set p := perpSq (fun j => Hh j (r • (ω : R3))) (ω : R3)
  rcases le_or_gt p 0 with h | h
  · exact h.trans (by positivity)
  · have hs : Real.sqrt p ≤ K := by
      rw [← Real.sqrt_sq hK0]; exact Real.sqrt_le_sqrt ((perpSq_le_sum _ _).trans (hK _))
    calc p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt h.le).symm
      _ ≤ K * Real.sqrt p := by gcongr

/-- **MS7b, the ball bound** (PAPER_STEP Step 4b): under Step 2's output and `|Ĥ| ≤ K`,
`∫_{|ξ| ≤ ρ} |Ĥ_⊥|² ≤ (4π/3) ρ³ K (√2 η + 2 K β)`. -/
theorem lintegral_closedBall_perpSqG_le (Hh : Fin 3 → R3 → ℂ) (hH : ∀ j, Measurable (Hh j))
    {K ρ η β : ℝ} (hK : ∀ x, ∑ j, ‖Hh j x‖ ^ 2 ≤ K ^ 2) (hK0 : 0 ≤ K) (hρ : 0 ≤ ρ) (hη : 0 ≤ η)
    (hβ : 0 ≤ β) (hstep : HabStep2Bound Hh ρ η β) :
    ∫⁻ ξ in Metric.closedBall (0 : R3) ρ, perpSqG Hh ξ ≤
      ENNReal.ofReal (4 * π / 3 * ρ ^ 3) *
        ENNReal.ofReal (K * (Real.sqrt 2 * η + 2 * K * β)) := by
  obtain ⟨Bad, hBad, hmass, hgood⟩ := hstep
  refine lintegral_closedBall_le (measurable_perpSqG Hh hH) hρ fun r hr => ?_
  refine (sphAvg_perpSqG_le Hh hK hK0 hr.1).trans ?_
  rw [ENNReal.ofReal_mul hK0]
  gcongr
  have h2 : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt 2) := by simp
  refine (ENNReal.mul_le_mul_iff_right h2.ne' ENNReal.ofReal_ne_top).1 ?_
  refine (sqrt_two_mul_sphAvg_perpG_le Hh hH r).trans ?_
  have hJ := lintegral_enorm_habJ_le Hh hK hK0 hBad (hgood r hr)
  calc 2 * ∫⁻ U, ‖habJ Hh r U‖ₑ ∂rotRho
      ≤ 2 * (ENNReal.ofReal η + ENNReal.ofReal (Real.sqrt 2 * K) * ENNReal.ofReal β) := by
        gcongr
        exact hJ.trans (by gcongr)
    _ = ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (Real.sqrt 2 * η + 2 * K * β) := by
        have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add hη (by positivity), ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        linear_combination (-η) * hs

end Ball

section Curl

/-! ## MS7c: the curl integrand, the tail, and the §4.1 rate -/

theorem norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- **Lagrange's identity** for real `k`, complex `v`: `|k × v|² = |k|²|v|² - |k·v|²`. -/
theorem lagrange (k : R3) (v : Fin 3 → ℂ) :
    ‖(k 1 : ℂ) * v 2 - (k 2 : ℂ) * v 1‖ ^ 2 + ‖(k 2 : ℂ) * v 0 - (k 0 : ℂ) * v 2‖ ^ 2 +
        ‖(k 0 : ℂ) * v 1 - (k 1 : ℂ) * v 0‖ ^ 2 =
      ‖k‖ ^ 2 * ∑ j, ‖v j‖ ^ 2 - ‖∑ j, (k j : ℂ) * v j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, norm_sq_eq_re_im, Real.norm_eq_abs, sq_abs, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `|k × v|²/|k|² = |v_⊥|²` with `⊥` against `k/|k|` (`≤`, with equality off `k = 0`). -/
theorem curl_integrand_le (k : R3) (v : Fin 3 → ℂ) :
    (‖(k 1 : ℂ) * v 2 - (k 2 : ℂ) * v 1‖ₑ ^ 2 + ‖(k 2 : ℂ) * v 0 - (k 0 : ℂ) * v 2‖ₑ ^ 2 +
        ‖(k 0 : ℂ) * v 1 - (k 1 : ℂ) * v 0‖ₑ ^ 2) / ‖k‖ₑ ^ 2 ≤
      ENNReal.ofReal (perpSq v (‖k‖⁻¹ • k)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hn : 0 < ‖k‖ := norm_pos_iff.2 hk
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity), lagrange]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  have hs : ∑ j, ((‖k‖⁻¹ • k) j : ℂ) * v j = ((‖k‖⁻¹ : ℝ) : ℂ) * ∑ j, (k j : ℂ) * v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
  rw [perpSq, hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- **The bridge to MS0's statement**: `curlHm1Sq H ≤ ∫ |Ĥ_⊥|²`. -/
theorem curlHm1Sq_le (H : Fin 3 → R3 → ℝ) :
    curlHm1Sq H ≤ ∫⁻ k, perpSqG (fun j => 𝓕 (fun x => (H j x : ℂ))) k :=
  lintegral_mono fun k => curl_integrand_le k (fun j => 𝓕 (fun x => (H j x : ℂ)) k)

/-- **The tail**: under `∫ |k|^{2s} |Ĥ|² ≤ B`, `∫_{|k| > ρ} |Ĥ_⊥|² ≤ ρ^{-2s} B`. -/
theorem lintegral_tail_perpSqG_le (Hh : Fin 3 → R3 → ℂ) {ρ s B : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s)
    (hB : ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s)) * ENNReal.ofReal (∑ j, ‖Hh j k‖ ^ 2) ≤
      ENNReal.ofReal B) :
    ∫⁻ k in (Metric.closedBall (0 : R3) ρ)ᶜ, perpSqG Hh k ≤
      ENNReal.ofReal (ρ ^ (-(2 * s))) * ENNReal.ofReal B := by
  calc ∫⁻ k in (Metric.closedBall (0 : R3) ρ)ᶜ, perpSqG Hh k
      ≤ ∫⁻ k in (Metric.closedBall (0 : R3) ρ)ᶜ, ENNReal.ofReal (ρ ^ (-(2 * s))) *
          (ENNReal.ofReal (‖k‖ ^ (2 * s)) * ENNReal.ofReal (∑ j, ‖Hh j k‖ ^ 2)) := by
        refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet.compl fun k hk => ?_
        have hk' : ρ < ‖k‖ := by simpa using hk
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((perpSq_le_sum _ _).trans ?_)
        have h1 : 1 ≤ ρ ^ (-(2 * s)) * ‖k‖ ^ (2 * s) := by
          rw [Real.rpow_neg hρ.le, ← Real.inv_rpow hρ.le, ← Real.mul_rpow (by positivity)
            (norm_nonneg _)]
          exact Real.one_le_rpow (by rw [inv_mul_eq_div, one_le_div hρ]; exact hk'.le)
            (by positivity)
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (by positivity) h1
    _ ≤ ∫⁻ k, ENNReal.ofReal (ρ ^ (-(2 * s))) *
          (ENNReal.ofReal (‖k‖ ^ (2 * s)) * ENNReal.ofReal (∑ j, ‖Hh j k‖ ^ 2)) :=
        setLIntegral_le_lintegral _ _
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr

/-- **Ball plus tail**: `curlHm1Sq H ≤ (4π/3)ρ³K(√2η + 2Kβ) + ρ^{-2s}B`. -/
theorem curlHm1Sq_le_ball_tail (H : Fin 3 → R3 → ℝ)
    (hH : ∀ j, Measurable (𝓕 (fun x => (H j x : ℂ))))
    {K ρ η β s B : ℝ}
    (hK : ∀ x, ∑ j, ‖𝓕 (fun x => (H j x : ℂ)) x‖ ^ 2 ≤ K ^ 2) (hK0 : 0 ≤ K) (hρ : 0 < ρ)
    (hη : 0 ≤ η) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hB0 : 0 ≤ B)
    (hstep : HabStep2Bound (fun j => 𝓕 (fun x => (H j x : ℂ))) ρ η β)
    (hB : ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s)) *
      ENNReal.ofReal (∑ j, ‖𝓕 (fun x => (H j x : ℂ)) k‖ ^ 2) ≤ ENNReal.ofReal B) :
    curlHm1Sq H ≤ ENNReal.ofReal (4 * π / 3 * ρ ^ 3 * (K * (Real.sqrt 2 * η + 2 * K * β)) +
      ρ ^ (-(2 * s)) * B) := by
  refine (curlHm1Sq_le H).trans ?_
  have hb : MeasurableSet (Metric.closedBall (0 : R3) ρ) :=
    Metric.isClosed_closedBall.measurableSet
  rw [← lintegral_add_compl _ hb, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 4 * π / 3 * ρ ^ 3 by positivity),
    ENNReal.ofReal_mul (show 0 ≤ ρ ^ (-(2 * s)) by positivity)]
  exact add_le_add (lintegral_closedBall_perpSqG_le _ hH hK hK0 hρ.le hη hβ hstep)
    (lintegral_tail_perpSqG_le _ hρ hs hB)

end Curl

section Rate

/-! ## MS7c: the §4.1 rate arithmetic

PAPER_STEP §4.1: with `L = T^a`, `ρ = T^b`, `η ≤ C₁ ρ^{N₀} L^{2N₁} T^{-1/2}` (the `δ^{1/2}` term is
absorbed into `T^{-1/2}` by the caller) and `β ≤ C₂ (T^{-c₁} + L^{-1})`, every term of the
ball-plus-tail bound is a power of `T`, and `a = 1/(8N₁)`, `b = min(1/(8(3+N₀)), a/6, c₁/6)` make
all of them `≤ T^{-2θ₁}`,
`θ₁ = (1/2) min(1/8, c₁ - 3b, a - 3b, 2s b)`. -/

/-- The four exponent conditions give `ball + tail ≤ C T^{-2θ}`. -/
theorem ball_tail_le_rpow {T a b θ N0 N1 c1 C1 C2 K s B η β : ℝ} (hT : 1 ≤ T) (hK0 : 0 ≤ K)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hB0 : 0 ≤ B)
    (hη : η ≤ C1 * (T ^ b) ^ N0 * (T ^ a) ^ (2 * N1) * T ^ (-(1 / 2 : ℝ)))
    (hβ : β ≤ C2 * (T ^ (-c1) + (T ^ a) ^ (-1 : ℝ)))
    (e1 : 3 * b + b * N0 + a * (2 * N1) + -(1 / 2) ≤ -(2 * θ))
    (e2 : 3 * b + -c1 ≤ -(2 * θ)) (e3 : 3 * b + a * (-1) ≤ -(2 * θ))
    (e4 : b * (-(2 * s)) ≤ -(2 * θ)) :
    4 * π / 3 * (T ^ b) ^ 3 * (K * (Real.sqrt 2 * η + 2 * K * β)) + (T ^ b) ^ (-(2 * s)) * B ≤
      (4 * π / 3 * K * (Real.sqrt 2 * C1 + 4 * K * C2) + B) * T ^ (-(2 * θ)) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hm : ∀ x y : ℝ, x ≤ y → T ^ x ≤ T ^ y := fun x y h => Real.rpow_le_rpow_of_exponent_le hT h
  have hc : ∀ x y : ℝ, (T ^ x) ^ y = T ^ (x * y) := fun x y => (Real.rpow_mul hT0.le x y).symm
  have h3 : (T ^ b) ^ 3 = T ^ (3 * b) := by
    rw [← Real.rpow_natCast, hc]; ring_nf
  set P := T ^ (-(2 * θ))
  have hA : (T ^ b) ^ 3 * η ≤ C1 * P := by
    rw [h3]
    calc T ^ (3 * b) * η ≤ T ^ (3 * b) * (C1 * (T ^ b) ^ N0 * (T ^ a) ^ (2 * N1) *
          T ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = C1 * T ^ (3 * b + b * N0 + a * (2 * N1) + -(1 / 2)) := by
          rw [hc, hc, Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_add hT0]; ring
      _ ≤ C1 * P := by gcongr; exact hm _ _ e1
  have hBt : (T ^ b) ^ 3 * β ≤ 2 * C2 * P := by
    rw [h3]
    calc T ^ (3 * b) * β ≤ T ^ (3 * b) * (C2 * (T ^ (-c1) + (T ^ a) ^ (-1 : ℝ))) := by gcongr
      _ = C2 * (T ^ (3 * b + -c1) + T ^ (3 * b + a * (-1))) := by
          rw [hc, Real.rpow_add hT0, Real.rpow_add hT0]; ring
      _ ≤ C2 * (P + P) := by gcongr; exacts [hm _ _ e2, hm _ _ e3]
      _ = 2 * C2 * P := by ring
  have htail : (T ^ b) ^ (-(2 * s)) * B ≤ B * P := by
    rw [hc, mul_comm]; gcongr; exact hm _ _ e4
  calc 4 * π / 3 * (T ^ b) ^ 3 * (K * (Real.sqrt 2 * η + 2 * K * β)) + (T ^ b) ^ (-(2 * s)) * B
      = 4 * π / 3 * K * (Real.sqrt 2 * ((T ^ b) ^ 3 * η) + 2 * K * ((T ^ b) ^ 3 * β)) +
          (T ^ b) ^ (-(2 * s)) * B := by ring
    _ ≤ 4 * π / 3 * K * (Real.sqrt 2 * (C1 * P) + 2 * K * (2 * C2 * P)) + B * P := by
        gcongr
    _ = _ := by ring

/-- `a = 1/(8N₁)` (PAPER_STEP §4.1). -/
def habA (N1 : ℝ) : ℝ := 1 / (8 * N1)

/-- `b = min(1/(8(3+N₀)), a/6, c₁/6)`. -/
def habB (N0 N1 c1 : ℝ) : ℝ := min (1 / (8 * (3 + N0))) (min (habA N1 / 6) (c1 / 6))

/-- `θ₁ = (1/2) min(1/8, c₁ - 3b, a - 3b, 2s'b)`. -/
def habTheta1 (N0 N1 c1 s : ℝ) : ℝ :=
  1 / 2 * min (1 / 8) (min (c1 - 3 * habB N0 N1 c1) (min (habA N1 - 3 * habB N0 N1 c1)
    (2 * s * habB N0 N1 c1)))

theorem habB_pos {N0 N1 c1 : ℝ} (hN0 : 0 ≤ N0) (hN1 : 0 < N1) (hc1 : 0 < c1) :
    0 < habB N0 N1 c1 := by
  unfold habB habA
  refine lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- `θ₁ > 0`: the rate is a genuine power of `T`, no floor (PAPER_STEP §4.1). -/
theorem habTheta1_pos {N0 N1 c1 s : ℝ} (hN0 : 0 ≤ N0) (hN1 : 0 < N1) (hc1 : 0 < c1) (hs : 0 < s) :
    0 < habTheta1 N0 N1 c1 s := by
  have hb := habB_pos hN0 hN1 hc1
  have hb2 : habB N0 N1 c1 ≤ habA N1 / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have hb3 : habB N0 N1 c1 ≤ c1 / 6 := (min_le_right _ _).trans (min_le_right _ _)
  have ha : 0 < habA N1 := by unfold habA; positivity
  unfold habTheta1
  refine mul_pos (by norm_num) (lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith)
    (by positivity))))

/-- **MS7c headline (PAPER_STEP §4.1, Theorem A's curl half given Step 2)**: for `T ≥ 1`, with
`ρ = T^b`, `L = T^a` and Step 2's output at `(ρ, η, β)`,
`‖curl H‖_{Ḣ^{-1}} ≤ C T^{-θ₁}`, `C = ((4π/3) K (√2 C₁ + 4 K C₂) + B)^{1/2}`, `θ₁ > 0`. -/
theorem habCurlRate (H : Fin 3 → R3 → ℝ) (hH : ∀ j, Measurable (𝓕 (fun x => (H j x : ℂ))))
    {N0 N1 c1 s C1 C2 K B T η β : ℝ} (hN0 : 0 ≤ N0) (hN1 : 0 < N1) (hc1 : 0 < c1) (hs : 0 < s)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hK0 : 0 ≤ K) (hB0 : 0 ≤ B) (hT : 1 ≤ T) (hη0 : 0 ≤ η)
    (hβ0 : 0 ≤ β)
    (hK : ∀ x, ∑ j, ‖𝓕 (fun x => (H j x : ℂ)) x‖ ^ 2 ≤ K ^ 2)
    (hstep : HabStep2Bound (fun j => 𝓕 (fun x => (H j x : ℂ))) (T ^ habB N0 N1 c1) η β)
    (hη : η ≤ C1 * (T ^ habB N0 N1 c1) ^ N0 * (T ^ habA N1) ^ (2 * N1) * T ^ (-(1 / 2 : ℝ)))
    (hβ : β ≤ C2 * (T ^ (-c1) + (T ^ habA N1) ^ (-1 : ℝ)))
    (hB : ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s)) *
      ENNReal.ofReal (∑ j, ‖𝓕 (fun x => (H j x : ℂ)) k‖ ^ 2) ≤ ENNReal.ofReal B) :
    curlHm1Sq H ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (4 * π / 3 * K * (Real.sqrt 2 * C1 + 4 * K * C2) + B) *
        T ^ (-habTheta1 N0 N1 c1 s)) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  set b := habB N0 N1 c1 with hbdef
  set a := habA N1
  set θ := habTheta1 N0 N1 c1 s with hθdef
  have hb := habB_pos hN0 hN1 hc1
  have hb1 : b ≤ 1 / (8 * (3 + N0)) := min_le_left _ _
  have h2θ : 2 * θ = min (1 / 8) (min (c1 - 3 * b) (min (a - 3 * b) (2 * s * b))) := by
    rw [hθdef, habTheta1]; ring
  have hθ8 : 2 * θ ≤ 1 / 8 := h2θ ▸ min_le_left _ _
  have hθc : 2 * θ ≤ c1 - 3 * b := h2θ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hθa : 2 * θ ≤ a - 3 * b :=
    h2θ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθs : 2 * θ ≤ 2 * s * b :=
    h2θ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbN : b * (3 + N0) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_right hb1 (show 0 ≤ 3 + N0 by linarith)
    rwa [show 1 / (8 * (3 + N0)) * (3 + N0) = 1 / 8 by field_simp] at this
  have haN : a * (2 * N1) = 1 / 4 := by
    change 1 / (8 * N1) * (2 * N1) = 1 / 4; field_simp; ring
  have hmain := ball_tail_le_rpow (θ := θ) (s := s) (K := K) (B := B) hT hK0 hC1 hC2 hB0 hη hβ
    (by nlinarith) (by linarith) (by linarith) (by nlinarith)
  have hcurl := curlHm1Sq_le_ball_tail H hH hK hK0 (Real.rpow_pos_of_pos hT0 b) hη0 hβ0 hs.le hB0
    hstep hB
  calc curlHm1Sq H ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal ((4 * π / 3 * K * (Real.sqrt 2 * C1 + 4 * K * C2) + B) *
          T ^ (-(2 * θ))) ^ (1 / 2 : ℝ) := by
        gcongr
        exact hcurl.trans (ENNReal.ofReal_le_ofReal hmain)
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow,
          ← Real.rpow_mul hT0.le]
        congr 3; ring

end Rate

end MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
