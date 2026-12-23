/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma52Sphere3D
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# One averaging measure on rotations: Haberman's (20) (AH81, parallel piece P2)

`Rot = unitary (ℝ³ →L[ℝ] ℝ³)` is `O(3)` (as a compact topological group, with its Borel sets);
`rotU : Rot → (ℝ³ ≃ₗᵢ[ℝ] ℝ³)` is Mathlib's `Unitary.linearIsometryEquiv`. `rotRho` is the Haar
probability measure on `Rot`.

* `rotRho_univ`: `rotRho univ = 1`.
* `lintegral_rot_apply` (**Haberman (20)**): for measurable `G` and every `ξ`,
  `∫ G(U⁻¹ ξ) dρ(U) = sphAvg G ‖ξ‖` (normalized surface measure on the sphere of radius `‖ξ‖`).
* `rotRho_near_one_pos`: `0 < ρ {U | ∀ x, ‖U x - x‖ ≤ η ‖x‖}` for every `η > 0`.
* `habXdotAvg_eq_rot`: Lemma 5.2's average (`habXdotAvg`, sphere form) is the `ρ`-average of
  `‖g‖²_{Ẋ^{-1/2}_{ζ(τ,U)}}` over the rotated frames `F.map U`.

Route for (20): `φ ξ := ∫ G(U⁻¹ξ) dρ` is invariant under every rotation (left invariance of Haar),
hence constant on spheres (reflections act transitively); so `φ ξ = sphAvg φ ‖ξ‖`, and Tonelli plus
rotation invariance of the surface measure (`lintegral_sph_comp_eq`, from polar coordinates and
`volume` invariance) give `sphAvg G ‖ξ‖`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Real
open scoped ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The group `O(3)` and its Haar probability -/

/-- `star` (the adjoint) is continuous on `ℝ³ →L[ℝ] ℝ³`; Mathlib's instance is stated for the
norm topology, which is the same topology but not reducibly. -/
instance : ContinuousStar (R3 →L[ℝ] R3) :=
  ⟨by exact (NormedStarGroup.to_continuousStar (E := R3 →L[ℝ] R3)).continuous_star⟩

/-- `O(3)`, as the unitary elements of `ℝ³ →L[ℝ] ℝ³`. -/
abbrev Rot : Type := unitary (R3 →L[ℝ] R3)

/-- A rotation as a linear isometry equivalence. -/
def rotU (U : Rot) : R3 ≃ₗᵢ[ℝ] R3 := Unitary.linearIsometryEquiv U

theorem rotU_apply (U : Rot) (x : R3) : rotU U x = (U : R3 →L[ℝ] R3) x := rfl

theorem rotU_symm_apply (U : Rot) (x : R3) :
    (rotU U).symm x = ((star U : Rot) : R3 →L[ℝ] R3) x := rfl

theorem isCompact_rot : IsCompact (unitary (R3 →L[ℝ] R3) : Set (R3 →L[ℝ] R3)) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitary ?_
  refine (Metric.isBounded_closedBall (x := (0 : R3 →L[ℝ] R3)) (r := 1)).subset fun u hu => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [Unitary.norm_map ⟨u, hu⟩ x, one_mul]

instance : CompactSpace Rot := isCompact_iff_compactSpace.mp isCompact_rot

instance : MeasurableSpace Rot := borel Rot

instance : BorelSpace Rot := ⟨rfl⟩

/-- The Haar probability measure on `O(3)`. -/
def rotRho : Measure Rot := Measure.haarMeasure ⊤

instance : rotRho.IsHaarMeasure := by unfold rotRho; infer_instance

theorem rotRho_univ : rotRho Set.univ = 1 := by
  have := Measure.haarMeasure_self (G := Rot) (K₀ := ⊤)
  simpa [rotRho] using this

instance : IsProbabilityMeasure rotRho := ⟨rotRho_univ⟩

/-! ## Rotation invariance of the surface measure -/

/-- The radial lift of `g`: `‖k‖⁻² g(k/‖k‖)` on the unit ball. Its integral is `∫_{S²} g`. -/
def sphLift (g : R3 → ℝ≥0∞) (k : R3) : ℝ≥0∞ :=
  (Metric.closedBall (0 : R3) 1).indicator
    (fun k => ENNReal.ofReal (‖k‖⁻¹ ^ 2) * g (‖k‖⁻¹ • k)) k

theorem measurable_sphLift {g : R3 → ℝ≥0∞} (hg : Measurable g) : Measurable (sphLift g) := by
  unfold sphLift
  refine Measurable.indicator ?_ Metric.isClosed_closedBall.measurableSet
  have h1 : Measurable fun k : R3 => ‖k‖⁻¹ := measurable_norm.inv
  exact (ENNReal.measurable_ofReal.comp (h1.pow_const 2)).mul (hg.comp (h1.smul measurable_id))

theorem lintegral_sphLift {g : R3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ k, sphLift g k = ∫⁻ ω, g ω ∂sph := by
  rw [lintegral_eq_sphere_radial _ (measurable_sphLift hg)]
  refine lintegral_congr fun ω => ?_
  have hω : ‖(ω : R3)‖ = 1 := by simp
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * sphLift g (t • (ω : R3)) =
      (Iic (1 : ℝ)).indicator (fun _ => g ω) t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hn : ‖t • (ω : R3)‖ = t := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ht0.le]
    unfold sphLift
    by_cases h1 : t ≤ 1
    · rw [indicator_of_mem (show t • (ω : R3) ∈ Metric.closedBall (0 : R3) 1 by
          rw [mem_closedBall_zero_iff, hn]; exact h1),
        indicator_of_mem (show t ∈ Iic (1 : ℝ) from h1), hn, smul_smul,
        inv_mul_cancel₀ ht0.ne', one_smul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        inv_pow, mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    · rw [indicator_of_notMem (show t • (ω : R3) ∉ Metric.closedBall (0 : R3) 1 by
          rw [mem_closedBall_zero_iff, hn]; exact h1),
        indicator_of_notMem (show t ∉ Iic (1 : ℝ) from h1), mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_indicator_const measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one, mul_one]

/-- **Rotation invariance of `sph`**: `∫_{S²} g(Vω) dσ = ∫_{S²} g dσ` for every linear isometry. -/
theorem lintegral_sph_comp_eq (V : R3 ≃ₗᵢ[ℝ] R3) {g : R3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (V ω) ∂sph = ∫⁻ ω, g ω ∂sph := by
  have hgV : Measurable fun x => g (V x) := hg.comp V.continuous.measurable
  rw [← lintegral_sphLift hgV, ← lintegral_sphLift hg]
  have hcomp : sphLift (fun x => g (V x)) = fun k => sphLift g (V k) := by
    funext k
    unfold sphLift
    have hn : ‖V k‖ = ‖k‖ := V.norm_map k
    by_cases h : k ∈ Metric.closedBall (0 : R3) 1
    · rw [indicator_of_mem h, indicator_of_mem (show V k ∈ Metric.closedBall (0 : R3) 1 by
        rwa [mem_closedBall_zero_iff, hn, ← mem_closedBall_zero_iff]), hn]
      simp only [map_smul]
    · rw [indicator_of_notMem h, indicator_of_notMem (show V k ∉ Metric.closedBall (0 : R3) 1 by
        rwa [mem_closedBall_zero_iff, hn, ← mem_closedBall_zero_iff])]
  rw [hcomp]
  exact (V.measurePreserving).lintegral_comp (measurable_sphLift hg)

theorem sph_univ_ne_zero : sph Set.univ ≠ 0 := by rw [sph_univ]; simp [Real.pi_pos]

theorem sph_univ_ne_top : sph Set.univ ≠ ⊤ := by rw [sph_univ]; exact ENNReal.ofReal_ne_top

/-! ## Haberman's (20) -/

theorem rotU_mul_symm_apply (W U : Rot) (x : R3) :
    (rotU (W * U)).symm x = (rotU U).symm ((rotU W).symm x) := by
  simp [rotU_symm_apply, star_mul]

theorem rotU_linearIsometryEquiv_symm (e : R3 ≃ₗᵢ[ℝ] R3) :
    rotU (Unitary.linearIsometryEquiv.symm e) = e :=
  MulEquiv.apply_symm_apply _ e

/-- The rotation average `φ ξ = ∫ G(U⁻¹ ξ) dρ(U)`. -/
def rotAvg (G : R3 → ℝ≥0∞) (ξ : R3) : ℝ≥0∞ := ∫⁻ U, G ((rotU U).symm ξ) ∂rotRho

theorem rotAvg_symm_apply (G : R3 → ℝ≥0∞) (W : Rot) (ξ : R3) :
    rotAvg G ((rotU W).symm ξ) = rotAvg G ξ := by
  unfold rotAvg
  have := lintegral_mul_left_eq_self (μ := rotRho) (fun U => G ((rotU U).symm ξ)) W
  simp only [rotU_mul_symm_apply] at this
  exact this

/-- `φ` is constant on spheres: a reflection carries `ξ` to any `y` with `‖y‖ = ‖ξ‖`. -/
theorem rotAvg_eq_of_norm_eq (G : R3 → ℝ≥0∞) {ξ y : R3} (h : ‖ξ‖ = ‖y‖) :
    rotAvg G y = rotAvg G ξ := by
  set e : R3 ≃ₗᵢ[ℝ] R3 := Submodule.reflection (ℝ ∙ (ξ - y))ᗮ
  have hy : (rotU (Unitary.linearIsometryEquiv.symm e)).symm ξ = y := by
    rw [rotU_linearIsometryEquiv_symm, Submodule.reflection_symm]
    exact Submodule.reflection_sub h
  rw [← hy, rotAvg_symm_apply]

theorem measurable_rot_apply_smul {G : R3 → ℝ≥0∞} (hG : Measurable G) (r : ℝ) :
    Measurable fun p : Metric.sphere (0 : R3) 1 × Rot =>
      G ((rotU p.2).symm (r • (p.1 : R3))) := by
  have hc : Continuous fun p : Metric.sphere (0 : R3) 1 × Rot =>
      ((star p.2 : Rot) : R3 →L[ℝ] R3) (r • (p.1 : R3)) := by
    refine Continuous.clm_apply ?_ ?_
    · exact continuous_subtype_val.comp (continuous_star.comp continuous_snd)
    · fun_prop
  exact hG.comp hc.measurable

/-- **Haberman's (20)**: `∫_{O(3)} G(U⁻¹ ξ) dρ(U) = ⨍_{S²} G(‖ξ‖ ω) dσ(ω)`. -/
theorem lintegral_rot_apply (G : R3 → ℝ≥0∞) (hG : Measurable G) (ξ : R3) :
    ∫⁻ U, G ((rotU U).symm ξ) ∂rotRho = sphAvg G ‖ξ‖ := by
  change rotAvg G ξ = _
  -- `sphAvg (rotAvg G) ‖ξ‖ = rotAvg G ξ` (constant on the sphere)
  have h1 : sphAvg (rotAvg G) ‖ξ‖ = rotAvg G ξ := by
    unfold sphAvg
    have hc : ∀ ω : Metric.sphere (0 : R3) 1, rotAvg G (‖ξ‖ • (ω : R3)) = rotAvg G ξ := by
      intro ω
      refine rotAvg_eq_of_norm_eq G ?_
      rw [norm_smul, norm_norm]; simp
    simp_rw [hc, lintegral_const]
    rw [mul_comm (rotAvg G ξ), ← mul_assoc, ENNReal.inv_mul_cancel sph_univ_ne_zero
      sph_univ_ne_top, one_mul]
  -- Tonelli and rotation invariance of `sph`
  have h2 : sphAvg (rotAvg G) ‖ξ‖ = sphAvg G ‖ξ‖ := by
    unfold sphAvg rotAvg
    congr 1
    rw [lintegral_lintegral_swap (f := fun (ω : Metric.sphere (0 : R3) 1) (U : Rot) =>
      G ((rotU U).symm (‖ξ‖ • (ω : R3)))) (measurable_rot_apply_smul hG _).aemeasurable]
    have hinner : ∀ U : Rot, ∫⁻ ω, G ((rotU U).symm (‖ξ‖ • (ω : R3))) ∂sph =
        ∫⁻ ω, G (‖ξ‖ • (ω : R3)) ∂sph := by
      intro U
      have := lintegral_sph_comp_eq (rotU U).symm (g := fun x => G (‖ξ‖ • x))
        (hG.comp (by fun_prop : Measurable fun x : R3 => ‖ξ‖ • x))
      simpa only [map_smul] using this
    simp_rw [hinner, lintegral_const, rotRho_univ, mul_one]
  rw [← h1, h2]

/-- Every neighbourhood of the identity has positive `ρ`-measure. -/
theorem rotRho_near_one_pos {η : ℝ} (hη : 0 < η) :
    0 < rotRho {U | ∀ x, ‖rotU U x - x‖ ≤ η * ‖x‖} := by
  have hopen : IsOpen {U : Rot | ‖(U : R3 →L[ℝ] R3) - 1‖ < η} :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.sub continuous_const))
      continuous_const
  have hne : ({U : Rot | ‖(U : R3 →L[ℝ] R3) - 1‖ < η} : Set Rot).Nonempty :=
    ⟨1, by simpa using hη⟩
  refine (hopen.measure_pos rotRho hne).trans_le (measure_mono fun U hU x => ?_)
  have hU : ‖(U : R3 →L[ℝ] R3) - 1‖ < η := hU
  calc ‖rotU U x - x‖ = ‖((U : R3 →L[ℝ] R3) - 1) x‖ := by
        simp [rotU_apply]
    _ ≤ ‖(U : R3 →L[ℝ] R3) - 1‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ η * ‖x‖ := by gcongr

/-! ## Lemma 5.2's average as a `ρ`-average -/

/-- Lemma 5.2's averaged norm (`habXdotAvg`, sphere form) is the `ρ`-average over rotated frames
of `‖g‖²_{Ẋ^{-1/2}_{ζ(τ,U)}}`. -/
theorem habXdotAvg_eq_rot (M : ℝ) (F : HabFrame) {g : R3 → ℂ} (hg : Measurable g) :
    habXdotAvg M F g = (ENNReal.ofReal M)⁻¹ * ∫⁻ τ in Icc M (2 * M),
      ∫⁻ U, habXdotHat τ (F.map (rotU U)) (-(1 / 2)) g ∂rotRho := by
  unfold habXdotAvg
  congr 1
  refine lintegral_congr fun τ => ?_
  simp_rw [habXdotHat_neg_half]
  have hG : Measurable fun k : R3 => (‖habSym τ F k‖ₑ)⁻¹ := by
    have : Continuous fun k : R3 => habSym τ F k := by unfold habSym; fun_prop
    exact this.measurable.eNorm.inv
  have hpt : ∀ (U : Rot) (ξ : R3), habSym τ (F.map (rotU U)) (freq ξ) =
      habSym τ F ((rotU U).symm (freq ξ)) := by
    intro U ξ
    conv_lhs => rw [← (rotU U).apply_symm_apply (freq ξ)]
    exact habSym_map τ (rotU U) F _
  simp_rw [hpt]
  have hmeas : Measurable fun p : Rot × R3 =>
      (‖habSym τ F ((rotU p.1).symm (freq p.2))‖ₑ)⁻¹ * ‖g p.2‖ₑ ^ 2 := by
    have hc : Continuous fun p : Rot × R3 =>
        ((star p.1 : Rot) : R3 →L[ℝ] R3) (freq p.2) := by
      refine Continuous.clm_apply ?_ ?_
      · exact continuous_subtype_val.comp (continuous_star.comp continuous_fst)
      · unfold freq; fun_prop
    exact (hG.comp hc.measurable).mul ((hg.comp measurable_snd).eNorm.pow_const 2)
  rw [lintegral_lintegral_swap (f := fun (U : Rot) (ξ : R3) =>
    (‖habSym τ F ((rotU U).symm (freq ξ))‖ₑ)⁻¹ * ‖g ξ‖ₑ ^ 2) hmeas.aemeasurable]
  refine lintegral_congr fun ξ => ?_
  rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
    lintegral_rot_apply (fun k => (‖habSym τ F k‖ₑ)⁻¹) hG]

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
