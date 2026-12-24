/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import MathlibExt.Analysis.Scattering.HabermanRotationAverage3D
public import MathlibExt.Analysis.Scattering.HabermanMarcinkiewicz3D

/-!
# Haberman's Lemma 5.1 on `ℝ³` (AH81, rung R5a)

Haberman (arXiv:1410.2201) Lemma 5.1: for `f ∈ L^p`, `2 ≤ p ≤ ∞`, and `ν ≤ λ`,
`A_{λ,ν}(U) = (λ/ν)^{1/p} ‖P_λ P^{Ue₁}_{≤ν} f‖_p` satisfies `‖A_{λ,ν}‖_{L^p(O(n))} ≲ ‖f‖_p`.
His proof: interpolate between `p = ∞` (Littlewood–Paley projections are bounded on `L^∞`) and
`p = 2` (Plancherel, Fubini, then (20) and spherical coordinates bound the averaged multiplier
`∫_{O(n)} |φ(ξ/λ) χ(ξ·Ue₁/ν)|² dμ(U) ≲ ν/λ`).

Here, at `n = 3`, `p = 3`:

* `sph_cap_le`: `σ {ω : |⟨e₁, ω⟩| ≤ b} ≤ 24 b` (Archimedes, as an upper bound).
* `rotRho_cap_le`: `ρ {U : |⟨U e₁, ξ⟩| ≤ a} ≤ 2a / ‖ξ‖` (via (20), `lintegral_rot_apply`).
* `lintegral_rot_dir_sq_le` (**the `p = 2` kernel estimate**): if `|ψ| ≤ 1` and `ψ = 0` off
  `[-2, 2]`, then `∫ |ψ(⟨U e₁, ξ⟩/ν)|² dρ(U) ≤ 4ν / ‖ξ‖`; on the annulus
  `‖ξ‖ ≥ λ/2` this is `≤ 8ν/λ`.
* `habLemma51_of_endpoints` (**Lemma 5.1, interpolation on `O(3) × ℝ³`**): for an operator family
  `T U` subadditive on `L² + L^∞`, with the averaged `L²` bound
  `∫∫ |T U f|² ≤ M₂² ∫ |f|²` and the uniform bound `|T U f x| ≤ Minf ‖f‖_∞`,
  `∫_{O(3)} ‖T U f‖₃³ dρ(U) ≤ 27 M₂² Minf ‖f‖₃³`. With `M₂² ≲ ν/λ` this is
  `∫ A_{λ,ν}(U)³ dρ ≲ ‖f‖₃³`.

## Not done here (named)

The concrete `P_λ P^{ω}_{≤ν}` (smooth kernels, shared with Lemma 4.2's main term) and the step
from the kernel estimate to the averaged `L²` bound for *all* `f ∈ L²` (Plancherel for a
convolution with an `L²` function: `𝓕 (K ∗ f) = 𝓕K · 𝓕f` in `L²`) are not formalized; the
`L²` endpoint enters `habLemma51_of_endpoints` as a hypothesis.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Real
open scoped ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## The spherical cap -/

theorem lintegral_Ioi_sq_indicator_Iic_one :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * (Iic (1 : ℝ)).indicator 1 t =
      ENNReal.ofReal (1 / 3) := by
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * (Iic (1 : ℝ)).indicator 1 t =
      (Iic (1 : ℝ)).indicator (fun t => ENNReal.ofReal (t ^ 2)) t := by
    intro t _
    by_cases h : t ≤ 1
    · rw [indicator_of_mem (show t ∈ Iic (1 : ℝ) from h), indicator_of_mem
        (show t ∈ Iic (1 : ℝ) from h)]; simp
    · rw [indicator_of_notMem (show t ∉ Iic (1 : ℝ) from h), indicator_of_notMem
        (show t ∉ Iic (1 : ℝ) from h)]; simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  · exact (continuous_pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall fun t => sq_nonneg t

/-- **Archimedes, upper bound**: `σ {ω : |⟨e₁, ω⟩| ≤ b} ≤ 24 b`. -/
theorem sph_cap_le (F : HabFrame) {b : ℝ} (hb : 0 ≤ b) :
    sph {ω | |inner ℝ F.e1 (ω : R3)| ≤ b} ≤ ENNReal.ofReal (24 * b) := by
  obtain ⟨B, hB0, -⟩ := F.exists_basis
  set S : Set R3 := {k | ‖k‖ ≤ 1 ∧ |inner ℝ F.e1 k| ≤ b * ‖k‖}
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_norm measurable_const).inter
      (measurableSet_le (continuous_const.inner continuous_id).abs.measurable
        (measurable_const.mul measurable_norm))
  have hcapm : MeasurableSet {ω : Metric.sphere (0 : R3) 1 | |inner ℝ F.e1 (ω : R3)| ≤ b} :=
    measurableSet_le (continuous_const.inner continuous_subtype_val).abs.measurable
      measurable_const
  -- polar coordinates: `vol S = σ(cap) / 3`
  have hpolar : volume S = ENNReal.ofReal (1 / 3) *
      sph {ω | |inner ℝ F.e1 (ω : R3)| ≤ b} := by
    rw [← lintegral_indicator_one hSm, lintegral_eq_sphere_radial (S.indicator 1)
      (measurable_const.indicator hSm)]
    rw [← lintegral_indicator_one hcapm, ← lintegral_const_mul (ENNReal.ofReal (1 / 3))
      (f := {ω : Metric.sphere (0 : R3) 1 | |inner ℝ F.e1 (ω : R3)| ≤ b}.indicator 1)
      (measurable_one.indicator hcapm)]
    refine lintegral_congr fun ω => ?_
    have hω : ‖(ω : R3)‖ = 1 := by simp
    have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * S.indicator 1 (t • (ω : R3)) =
        {ω : Metric.sphere (0 : R3) 1 | |inner ℝ F.e1 (ω : R3)| ≤ b}.indicator 1 ω *
          (ENNReal.ofReal (t ^ 2) * (Iic (1 : ℝ)).indicator 1 t) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hn : ‖t • (ω : R3)‖ = t := by
        rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ht0.le]
      have hin : |inner ℝ F.e1 (t • (ω : R3))| = t * |inner ℝ F.e1 (ω : R3)| := by
        rw [inner_smul_right, abs_mul, abs_of_pos ht0]
      by_cases h1 : t ≤ 1 <;> by_cases h2 : |inner ℝ F.e1 (ω : R3)| ≤ b
      · rw [indicator_of_mem (show t • (ω : R3) ∈ S from ⟨by rw [hn]; exact h1, by
            rw [hin, hn, mul_comm]; exact mul_le_mul_of_nonneg_right h2 ht0.le⟩),
          indicator_of_mem (show ω ∈ {ω : Metric.sphere (0 : R3) 1 |
            |inner ℝ F.e1 (ω : R3)| ≤ b} from h2), indicator_of_mem (show t ∈ Iic (1 : ℝ) from h1)]
        simp
      · rw [indicator_of_notMem (show t • (ω : R3) ∉ S from fun h => h2 (by
            have := h.2; rw [hin, hn, mul_comm] at this
            exact le_of_mul_le_mul_right this ht0)),
          indicator_of_notMem (show ω ∉ {ω : Metric.sphere (0 : R3) 1 |
            |inner ℝ F.e1 (ω : R3)| ≤ b} from h2)]
        simp
      · rw [indicator_of_notMem (show t • (ω : R3) ∉ S from fun h => h1 (by
            have := h.1; rwa [hn] at this)),
          indicator_of_notMem (show t ∉ Iic (1 : ℝ) from h1)]
        simp
      · rw [indicator_of_notMem (show t • (ω : R3) ∉ S from fun h => h1 (by
            have := h.1; rwa [hn] at this)),
          indicator_of_notMem (show t ∉ Iic (1 : ℝ) from h1)]
        simp
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_const_mul _ (by
      exact (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ 2)).mul
        (measurable_const.indicator measurableSet_Iic)), lintegral_Ioi_sq_indicator_Iic_one,
      mul_comm]
  -- the cone `S` lies in a box of volume `8 b`
  have hbox : volume S ≤ ENNReal.ofReal (8 * b) := by
    set P : Set (Fin 3 → ℝ) := Set.pi univ fun i => Icc (-(if i = 0 then b else 1))
      (if i = 0 then b else 1)
    have hsub : S ⊆ coordEquiv B ⁻¹' P := by
      intro k hk
      simp only [mem_preimage, P, mem_pi, mem_univ, true_implies, mem_Icc]
      intro i
      have hki := abs_coord_le B k i
      have hk1 : ‖k‖ ≤ 1 := hk.1
      by_cases hi : i = 0
      · subst hi
        simp only [ite_true]
        rw [← abs_le, coordEquiv_apply, hB0]
        exact hk.2.trans (by nlinarith [norm_nonneg k])
      · simp only [hi, ite_false]
        rw [← abs_le]; exact hki.trans hk1
    calc volume S ≤ volume (coordEquiv B ⁻¹' P) := measure_mono hsub
      _ = volume P := (measurePreserving_coordEquiv B).measure_preimage
          (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet
      _ = ENNReal.ofReal (8 * b) := by
          rw [show P = Icc (fun i : Fin 3 => -(if i = 0 then b else 1))
              (fun i => if i = 0 then b else 1) from Set.pi_univ_Icc _ _, Real.volume_Icc_pi,
            Fin.prod_univ_three]
          simp only [Fin.isValue, ite_true, show (1 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 0 by decide, ite_false]
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
          congr 1; ring
  have h3 : sph {ω | |inner ℝ F.e1 (ω : R3)| ≤ b} = 3 * volume S := by
    rw [hpolar, ← mul_assoc, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h3]
  calc 3 * volume S ≤ 3 * ENNReal.ofReal (8 * b) := by gcongr
    _ = ENNReal.ofReal (24 * b) := by
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf

theorem inner_rotU_eq (U : Rot) (e ξ : R3) :
    inner ℝ (rotU U e) ξ = inner ℝ e ((rotU U).symm ξ) := by
  conv_lhs => rw [← (rotU U).apply_symm_apply ξ]
  exact (rotU U).inner_map_map e _

/-- `ρ {U : |⟨U e₁, ξ⟩| ≤ a} ≤ 2a/‖ξ‖`: the rotated direction rarely lies near the plane `ξ⊥`. -/
theorem rotRho_cap_le (F : HabFrame) {a : ℝ} (ha : 0 ≤ a) {ξ : R3} (hξ : ξ ≠ 0) :
    rotRho {U | |inner ℝ (rotU U F.e1) ξ| ≤ a} ≤ ENNReal.ofReal (2 * a / ‖ξ‖) := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set C : Set R3 := {k | |inner ℝ F.e1 k| ≤ a}
  have hCm : MeasurableSet C := measurableSet_le (by fun_prop) measurable_const
  have hset : {U : Rot | |inner ℝ (rotU U F.e1) ξ| ≤ a} =
      (fun U : Rot => (rotU U).symm ξ) ⁻¹' C := by
    ext U; simp [C, inner_rotU_eq]
  have hSm : MeasurableSet {U : Rot | |inner ℝ (rotU U F.e1) ξ| ≤ a} := by
    rw [hset]
    refine hCm.preimage ?_
    have hc : Continuous fun U : Rot => ((star U : Rot) : R3 →L[ℝ] R3) ξ :=
      (continuous_subtype_val.comp continuous_star).clm_apply continuous_const
    exact hc.measurable
  rw [← lintegral_indicator_one hSm, hset]
  have : ((fun U : Rot => (rotU U).symm ξ) ⁻¹' C).indicator (1 : Rot → ℝ≥0∞) =
      fun U => C.indicator 1 ((rotU U).symm ξ) := by
    funext U
    by_cases h : (rotU U).symm ξ ∈ C
    · rw [indicator_of_mem (show U ∈ (fun U : Rot => (rotU U).symm ξ) ⁻¹' C from h),
        indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (show U ∉ (fun U : Rot => (rotU U).symm ξ) ⁻¹' C from h),
        indicator_of_notMem h]
  rw [this]
  change ∫⁻ U, C.indicator 1 ((rotU U).symm ξ) ∂rotRho ≤ _
  rw [lintegral_rot_apply (C.indicator 1) (measurable_const.indicator hCm)]
  unfold sphAvg
  have hcap : (fun ω : Metric.sphere (0 : R3) 1 => C.indicator (1 : R3 → ℝ≥0∞) (‖ξ‖ • (ω : R3))) =
      {ω : Metric.sphere (0 : R3) 1 | |inner ℝ F.e1 (ω : R3)| ≤ a / ‖ξ‖}.indicator 1 := by
    funext ω
    have hiff : ‖ξ‖ • (ω : R3) ∈ C ↔ |inner ℝ F.e1 (ω : R3)| ≤ a / ‖ξ‖ := by
      simp only [C, mem_ofPred_eq, inner_smul_right, abs_mul, abs_norm]
      rw [le_div_iff₀ hr, mul_comm]
    by_cases h : |inner ℝ F.e1 (ω : R3)| ≤ a / ‖ξ‖
    · rw [indicator_of_mem (hiff.2 h), indicator_of_mem (show ω ∈ {ω : Metric.sphere (0 : R3) 1 |
        |inner ℝ F.e1 (ω : R3)| ≤ a / ‖ξ‖} from h)]; rfl
    · rw [indicator_of_notMem (fun h' => h (hiff.1 h')), indicator_of_notMem
        (show ω ∉ {ω : Metric.sphere (0 : R3) 1 | |inner ℝ F.e1 (ω : R3)| ≤ a / ‖ξ‖} from h)]
  rw [hcap, lintegral_indicator_one (measurableSet_le (by fun_prop) measurable_const), sph_univ]
  calc (ENNReal.ofReal (4 * π))⁻¹ * sph {ω | |inner ℝ F.e1 (ω : R3)| ≤ a / ‖ξ‖}
      ≤ (ENNReal.ofReal (4 * π))⁻¹ * ENNReal.ofReal (24 * (a / ‖ξ‖)) := by
        gcongr; exact sph_cap_le F (div_nonneg ha hr.le)
    _ = ENNReal.ofReal (24 * (a / ‖ξ‖) / (4 * π)) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.div_eq_inv_mul]
    _ ≤ ENNReal.ofReal (2 * a / ‖ξ‖) := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ (by positivity)]
        have hq : 0 ≤ a / ‖ξ‖ := div_nonneg ha hr.le
        have : 24 * (a / ‖ξ‖) ≤ 2 * (a / ‖ξ‖) * (4 * π) := by nlinarith [Real.pi_gt_three]
        calc 24 * (a / ‖ξ‖) ≤ 2 * (a / ‖ξ‖) * (4 * π) := this
          _ = 2 * a / ‖ξ‖ * (4 * π) := by ring

/-- **The `p = 2` kernel estimate of Lemma 5.1**: for a directional cutoff `ψ` with `|ψ| ≤ 1`,
`ψ = 0` off `[-2, 2]`, `∫ |ψ(⟨U e₁, ξ⟩/ν)|² dρ(U) ≤ 4ν/‖ξ‖`. -/
theorem lintegral_rot_dir_sq_le (F : HabFrame) {ψ : ℝ → ℂ} (hψ1 : ∀ s, ‖ψ s‖ ≤ 1)
    (hψ2 : ∀ s, 2 < |s| → ψ s = 0) {ν : ℝ} (hν : 0 < ν) {ξ : R3} (hξ : ξ ≠ 0) :
    ∫⁻ U, ‖ψ (inner ℝ (rotU U F.e1) ξ / ν)‖ₑ ^ 2 ∂rotRho ≤ ENNReal.ofReal (4 * ν / ‖ξ‖) := by
  have hSm : MeasurableSet {U : Rot | |inner ℝ (rotU U F.e1) ξ| ≤ 2 * ν} := by
    have hc : Continuous fun U : Rot => inner ℝ (rotU U F.e1) ξ := by
      have : Continuous fun U : Rot => (U : R3 →L[ℝ] R3) F.e1 :=
        continuous_subtype_val.clm_apply continuous_const
      exact this.inner continuous_const
    exact measurableSet_le hc.abs.measurable measurable_const
  calc ∫⁻ U, ‖ψ (inner ℝ (rotU U F.e1) ξ / ν)‖ₑ ^ 2 ∂rotRho
      ≤ ∫⁻ U, {U : Rot | |inner ℝ (rotU U F.e1) ξ| ≤ 2 * ν}.indicator 1 U ∂rotRho := by
        refine lintegral_mono fun U => ?_
        by_cases h : |inner ℝ (rotU U F.e1) ξ| ≤ 2 * ν
        · rw [indicator_of_mem (show U ∈ {U : Rot | |inner ℝ (rotU U F.e1) ξ| ≤ 2 * ν} from h)]
          have : ‖ψ (inner ℝ (rotU U F.e1) ξ / ν)‖ₑ ≤ 1 := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (hψ1 _)
          simpa using pow_le_one₀ bot_le this
        · have h' : 2 < |inner ℝ (rotU U F.e1) ξ / ν| := by
            rw [abs_div, abs_of_pos hν, lt_div_iff₀ hν]; linarith
          rw [hψ2 _ h']; simp
    _ = rotRho {U : Rot | |inner ℝ (rotU U F.e1) ξ| ≤ 2 * ν} := lintegral_indicator_one hSm
    _ ≤ ENNReal.ofReal (2 * (2 * ν) / ‖ξ‖) := rotRho_cap_le F (by positivity) hξ
    _ = ENNReal.ofReal (4 * ν / ‖ξ‖) := by ring_nf

/-- **Lemma 5.1, interpolation step** (fibred form). Let `T U` be a family of operators on
functions on `ℝ³`, indexed by rotations, with the joint map `(U, x) ↦ T U f x` measurable for the
product `ρ ⊗ dx`. If the averaged `L²` bound `∫ρ ‖T U f‖₂² ≤ M₂² ‖f‖₂²` holds (Haberman's
Plancherel step, where `M₂² ≲ ν/λ` comes from `lintegral_rot_dir_sq_le`) and the pointwise
`L^∞` bound `|T U f| ≤ M∞ ‖f‖_∞` holds (the kernel is in `L¹` uniformly in `U`), then the averaged
`L³` bound `∫ρ ‖T U f‖₃³ ≤ 27 M₂² M∞ ‖f‖₃³` follows (Marcinkiewicz on `Rot × ℝ³`). -/
theorem habLemma51_of_endpoints (T : Rot → (R3 → ℂ) → R3 → ℂ)
    (hadd : ∀ f g, MemLp f 2 (volume : Measure R3) → MemLp g ⊤ (volume : Measure R3) →
      ∀ᵐ p ∂(rotRho.prod (volume : Measure R3)),
        ‖T p.1 (f + g) p.2‖ ≤ ‖T p.1 f p.2‖ + ‖T p.1 g p.2‖)
    (hmeas : ∀ f, AEStronglyMeasurable f (volume : Measure R3) →
      AEStronglyMeasurable (fun p : Rot × R3 => T p.1 f p.2) (rotRho.prod volume))
    {M₂ Minf : ℝ≥0∞} (hM₂ : M₂ ≠ ⊤) (hMinf : Minf ≠ ⊤)
    (h2 : ∀ f, MemLp f 2 (volume : Measure R3) →
      ∫⁻ U, ∫⁻ x, ‖T U f x‖ₑ ^ 2 ∂volume ∂rotRho ≤ M₂ ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂volume)
    (hinf : ∀ f, MemLp f ⊤ (volume : Measure R3) →
      ∀ U x, ‖T U f x‖ₑ ≤ Minf * eLpNorm f ⊤ volume) :
    ∀ f, MemLp f 3 (volume : Measure R3) →
      ∫⁻ U, ∫⁻ x, ‖T U f x‖ₑ ^ 3 ∂volume ∂rotRho ≤
        27 * M₂ ^ 2 * Minf * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂volume := by
  intro f hf
  set T' : (R3 → ℂ) → Rot × R3 → ℂ := fun f p => T p.1 f p.2
  have hprod : ∀ g, AEStronglyMeasurable g (volume : Measure R3) → ∀ n : ℕ,
      ∫⁻ p, ‖T' g p‖ₑ ^ n ∂(rotRho.prod volume) = ∫⁻ U, ∫⁻ x, ‖T U g x‖ₑ ^ n ∂volume ∂rotRho :=
    fun g hg n => lintegral_prod _ ((hmeas g hg).aemeasurable.eNorm.pow_const n)
  have key := eLpNorm_three_le_of_two_top (μ := (volume : Measure R3))
    (ν := rotRho.prod (volume : Measure R3)) T' hadd
    (fun g hg => hmeas g hg.aestronglyMeasurable) hM₂ hMinf
    (fun g hg => by
      rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq_eq
        (hmeas g hg.aestronglyMeasurable), mul_pow, eLpNorm_two_sq_eq hg.aestronglyMeasurable,
        hprod g hg.aestronglyMeasurable 2]
      exact h2 g hg)
    (fun g hg => by
      rw [eLpNorm_exponent_top] <;> first
        | exact essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun p => hinf g hg p.1 p.2)
        | exact hmeas g hg.aestronglyMeasurable)
    f hf
  have key3 := pow_le_pow_left₀ bot_le key 3
  rw [eLpNorm_three_eq (hmeas f hf.aestronglyMeasurable), eLpNorm_three_eq hf.aestronglyMeasurable,
    hprod f hf.aestronglyMeasurable 3] at key3
  have hc : ∀ X : ℝ≥0∞, (X ^ (1 / 3 : ℝ)) ^ 3 = X := fun X => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hc2 : (M₂ ^ (2 / 3 : ℝ)) ^ 3 = M₂ ^ 2 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]; norm_num
  rw [mul_pow, mul_pow, mul_pow, hc, hc, hc, hc2] at key3
  calc _ ≤ _ := key3
    _ = 27 * M₂ ^ 2 * Minf * ∫⁻ x, ‖f x‖ₑ ^ 3 ∂volume := by norm_num

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
