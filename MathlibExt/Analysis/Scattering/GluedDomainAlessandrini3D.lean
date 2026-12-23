/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
public import MathlibExt.Analysis.Scattering.GluedDomainFullDataCalderon3D
public import MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D

/-!
# The Alessandrini step on the Kelvin-glued domain (`AH91-F` rung 2)

STATUS: PARTIAL (rung 2a done; rung 2b in progress).

* Rung 2a, `cgo_fin_quasimode_exists_pot_3D`: the finite-Fourier CGO quasimodes of
  `CalderonEndToEndDtN3D.cgo_fin_quasimode_exists_3D` (`AH54`) for an arbitrary measurable bounded
  potential `q` supported in `X` (no conductivity, no continuity): `‖Δ v - q v‖_{L²(Q_L)}² ≤ ε`,
  with the same remainder and gradient bounds.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D

open MeasureTheory Filter Topology Real Matrix Laplacian
open scoped BigOperators RealInnerProductSpace ENNReal Matrix ComplexConjugate FourierTransform
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D

/-! ## Section 1: Rung 2a, CGO quasimodes for a bounded measurable potential -/

private theorem integrableOn_boxSetND_real_of_continuous {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) {f : Rd d → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume := by
  have hsub : boxSetND b L ⊆
      boxCoordEquiv b '' (Set.univ.pi fun _ : Fin d => Set.Icc (-L / 2) (L / 2)) := by
    intro x hx
    refine ⟨fun j => ⟪b j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), ?_⟩
    rw [boxCoordEquiv_apply]
    have hrepr : WithLp.toLp 2 (fun j => ⟪b j, x⟫) = b.repr x := by
      ext j; rw [b.repr_apply_apply]
    rw [hrepr, LinearIsometryEquiv.symm_apply_apply]
  have hK : IsCompact
      (boxCoordEquiv b '' (Set.univ.pi fun _ : Fin d => Set.Icc (-L / 2) (L / 2))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)))
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub

private lemma sq_add_le_two_mul_sq_early (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma integrable_comp_torusToBoxND_of_continuous (b : OrthonormalBasis (Fin 3) ℝ R3)
    {L : ℝ} (hL : 0 < L) {g : R3 → ℝ} (hg : Continuous g) :
    Integrable (fun τ => g (torusToBoxND b L τ)) (torusMeasureND 3) := by
  have hsub : Set.range (torusToBoxND b L) ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * L) := by
    rintro _ ⟨τ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖torusToBoxND b L τ‖ ^ 2 ≤ (Real.sqrt 3 * L) ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      have ht : ∀ j : Fin 3, ‖b.repr (torusToBoxND b L τ) j‖ ^ 2 ≤ L ^ 2 := fun j => by
        have hcoord : b.repr (torusToBoxND b L τ) j =
            L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j := by
          unfold torusToBoxND; rw [LinearIsometryEquiv.apply_symm_apply]
        rw [hcoord, Real.norm_eq_abs, sq_abs]
        have hI := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).2 j
        have habs : |(UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j| ≤
            1 := abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩
        have hsq1 : ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j) ^ 2
            ≤ 1 := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
        rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hsq1 (sq_nonneg L)).trans_eq (mul_one _)
      calc ∑ j : Fin 3, ‖b.repr (torusToBoxND b L τ) j‖ ^ 2
          ≤ ∑ _j : Fin 3, L ^ 2 := Finset.sum_le_sum fun j _ => ht j
        _ = 3 * L ^ 2 := by simp
        _ = (Real.sqrt 3 * L) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3) (Real.sqrt 3 * L)).exists_bound_of_continuousOn
    hg.continuousOn
  have hcomp : AEStronglyMeasurable (fun τ => g (torusToBoxND b L τ)) (torusMeasureND 3) :=
    hg.aestronglyMeasurable.comp_measurable (measurable_torusToBoxND b L)
  refine (integrable_const (max B 0)).mono' hcomp (Eventually.of_forall fun τ => ?_)
  exact (hB _ (hsub ⟨τ, rfl⟩)).trans (le_max_left _ _)

private theorem setIntegral_boxSetND_b3_le_torus_meas (ξ : R3) {L : ℝ} (hL : 0 < L)
    {g : R3 → ℝ} (hg_int : IntegrableOn g (boxSetND (cgoFrameND hd3 ξ) (2 * L)) volume)
    (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ x in boxSetND b3 L, g x ≤
      (2 * L) ^ 3 * ∫ τ, g (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ) ∂(torusMeasureND 3) := by
  set b := cgoFrameND hd3 ξ
  have h2L : 0 < 2 * L := by positivity
  have hmono : ∫ x in boxSetND b3 L, g x ≤ ∫ x in boxSetND b (2 * L), g x :=
    setIntegral_mono_set hg_int (Eventually.of_forall hg_nn)
      (Eventually.of_forall (boxSetND_b3_subset_rotated_2L ξ hL))
  have htor := integral_torusToBoxND b h2L hg_int.aestronglyMeasurable
  have hmul : (2 * L) ^ 3 * ((2 * L) ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos h2L 3).ne'
  have hsm : ∫ τ, g (torusToBoxND b (2 * L) τ) ∂(torusMeasureND 3) =
      ((2 * L) ^ 3)⁻¹ * ∫ x in boxSetND b (2 * L), g x := by
    simpa [smul_eq_mul] using htor
  rw [hsm, ← mul_assoc, hmul, one_mul]
  exact hmono

/-- **Rung 2a: CGO quasimodes for any bounded measurable potential.** For `q` measurable,
`‖q‖ ≤ M` everywhere and `q = 0` off `X ⊆ closedBall 0 R` (`2 R < L`), `ξ ∈ ℝ³`, `σ = ±1`,
`s > L M / π` and `ε > 0`, there is a finite trigonometric polynomial quasimode
`v = cgoFinWave3D ξ s (2 L) σ F c` with `∫_{Q_L} ‖Δ v - q v‖² ≤ ε`, remainder
`∫_{Q_L} ‖ψ‖² ≤ (2L)³ ρ_rem²` and the `F`-independent gradient bound of `AH54`. -/
theorem cgo_fin_quasimode_exists_pot_3D {X : Set R3} (hX : MeasurableSet X)
    {R L M : ℝ} (hR : 0 < R) (_hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hM : 0 ≤ M)
    {q : R3 → ℂ} (hq_meas : Measurable q) (hq_le : ∀ x, ‖q x‖ ≤ M) (hq_out : ∀ x ∉ X, q x = 0)
    (ξ : R3) {s : ℝ} (hs : 0 < s) (hs_big : L * M / Real.pi < s)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      let v := cgoFinWave3D ξ s (2 * L) σ F c
      let ρ_rem := L * M / (Real.pi * s - L * M)
      let G_mult := max (3 * L / Real.pi) (1 / cgoBetaND ξ s)
      (∫ x in boxSetND b3 L, ‖laplacian v x - q x * v x‖ ^ 2 ≤ ε) ∧
      (∫ x in boxSetND b3 L, ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2 ≤ (2 * L) ^ 3 * ρ_rem ^ 2) ∧
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 ≤
        2 * Real.exp (Real.sqrt 3 * L * cgoBetaND ξ s) * (2 * L) ^ 3 *
          (4 * (cgoBetaND ξ s) ^ 2 * (1 + ρ_rem ^ 2) + G_mult ^ 2 * (M * (1 + ρ_rem)) ^ 2)) := by
  have hL : 0 < L := by linarith
  have h2L : 0 < 2 * L := by positivity
  set b := cgoFrameND hd3 ξ
  set β := cgoBetaND ξ s
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  set ρ_rem := L * M / (Real.pi * s - L * M)
  have hden_pos : 0 < Real.pi * s - L * M := by
    have h1 := (div_lt_iff₀ Real.pi_pos).mp hs_big; linarith
  have hρ_nn : 0 ≤ ρ_rem := by positivity
  have hq_mem : MemLp (fun x => -q x) ⊤ (volume.restrict X) :=
    memLp_top_of_bound hq_meas.neg.aestronglyMeasurable M (Eventually.of_forall fun x => by
      rw [norm_neg]; exact hq_le x)
  let qNeg : LInfRd 3 X := hq_mem.toLp _
  have hqNeg_norm : ‖qNeg‖ ≤ M := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top]
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => by
          rw [norm_neg]; exact hq_le x))).trans_eq (ENNReal.toReal_ofReal hM)
    · exact hq_meas.neg.aestronglyMeasurable
  have hqNeg_ae : (qNeg : R3 → ℂ) =ᵐ[volume.restrict X] fun x => -q x :=
    hq_mem.coeFn_toLp
  let G_op := faddeevSignedTorusOp3D ξ hs h2L σ hσ
  let M_op := torusContrastMulCLMND 1 hX qNeg b h2L
  let T := G_op * M_op
  let src := torusSourceND hd3 1 hX qNeg b h2L
  have hT_le : ‖T‖ ≤ L * M / (Real.pi * s) := by
    calc ‖T‖ ≤ ‖G_op‖ * ‖M_op‖ := norm_mul_le G_op M_op
      _ ≤ (2 * L / (2 * Real.pi * s)) * (1 ^ 2 * ‖qNeg‖) :=
          mul_le_mul (norm_faddeevSignedTorusOp3D_le ξ hs h2L σ hσ)
            (norm_torusContrastMulCLMND_le 1 hX qNeg b h2L) (norm_nonneg _) (by positivity)
      _ ≤ (2 * L / (2 * Real.pi * s)) * M := by
          rw [one_pow, one_mul]
          exact mul_le_mul_of_nonneg_left hqNeg_norm (by positivity)
      _ = L * M / (Real.pi * s) := by field_simp [Real.pi_pos.ne', hs.ne']
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  let r : L2TorusND 3 := neumannInverse T (G_op src)
  let f : L2TorusND 3 := M_op r + src
  have hr_eq : r = G_op f := by
    have hsol := neumannInverse_solves hT_lt (G_op src)
    change r - G_op (M_op r) = G_op src at hsol
    rw [map_add, ← hsol]; abel
  have hr_norm : ‖r‖ ≤ ρ_rem := by
    have hq_lt : L * M / (Real.pi * s) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h1q : 0 < 1 - L * M / (Real.pi * s) := sub_pos.mpr hq_lt
    have hsrc_le : ‖G_op src‖ ≤ L * M / (Real.pi * s) := by
      calc ‖G_op src‖ ≤ ‖G_op‖ * ‖src‖ := G_op.le_opNorm src
        _ ≤ (2 * L / (2 * Real.pi * s)) * (1 ^ 2 * ‖qNeg‖) :=
            mul_le_mul (norm_faddeevSignedTorusOp3D_le ξ hs h2L σ hσ)
              (norm_torusSourceND_le hd3 1 hX qNeg b h2L) (norm_nonneg _) (by positivity)
        _ ≤ (2 * L / (2 * Real.pi * s)) * M := by
            rw [one_pow, one_mul]
            exact mul_le_mul_of_nonneg_left hqNeg_norm (by positivity)
        _ = L * M / (Real.pi * s) := by field_simp [Real.pi_pos.ne', hs.ne']
    calc ‖r‖ ≤ ‖neumannInverse T‖ * ‖G_op src‖ := (neumannInverse T).le_opNorm _
      _ ≤ (1 - ‖T‖)⁻¹ * (L * M / (Real.pi * s)) :=
          mul_le_mul (norm_neumannInverse_le hT_lt) hsrc_le (norm_nonneg _)
            (inv_nonneg.mpr (sub_pos.mpr hT_lt).le)
      _ ≤ (1 - L * M / (Real.pi * s))⁻¹ * (L * M / (Real.pi * s)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ h1q (by linarith)) (by positivity)
      _ = ρ_rem := by
          dsimp only [ρ_rem]
          field_simp [Real.pi_pos.ne', hs.ne', hden_pos.ne']
  have hf_norm : ‖f‖ ≤ M * (1 + ρ_rem) := by
    calc ‖f‖ ≤ ‖M_op r‖ + ‖src‖ := norm_add_le _ _
      _ ≤ ‖M_op‖ * ‖r‖ + 1 ^ 2 * ‖qNeg‖ :=
          add_le_add (M_op.le_opNorm r) (norm_torusSourceND_le hd3 1 hX qNeg b h2L)
      _ ≤ (1 ^ 2 * ‖qNeg‖) * ‖r‖ + 1 ^ 2 * ‖qNeg‖ :=
          add_le_add (mul_le_mul_of_nonneg_right
            (norm_torusContrastMulCLMND_le 1 hX qNeg b h2L) (norm_nonneg _)) le_rfl
      _ ≤ M * ρ_rem + M := by
          rw [one_pow, one_mul]
          exact add_le_add (mul_le_mul hqNeg_norm hr_norm (norm_nonneg _) hM) hqNeg_norm
      _ = M * (1 + ρ_rem) := by ring
  let c : (Fin 3 → ℤ) → ℂ := fun n => (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n
  let fh : (Fin 3 → ℤ) → ℂ := fun n => (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n
  have hcf : ∀ n : Fin 3 → ℤ, faddeevSignedEig3D ξ s (2 * L) σ n * c n = fh n := fun n => by
    have hlam_ne : faddeevSignedEig3D ξ s (2 * L) σ n ≠ 0 := by
      intro h0
      have hge := norm_faddeevSignedEig3D_ge_beta ξ hs h2L σ hσ n
      rw [h0, norm_zero] at hge
      have hpos : 0 < 2 * Real.pi * β / (2 * L) := by positivity
      linarith
    have hrep : c n = (faddeevSignedEig3D ξ s (2 * L) σ n)⁻¹ * fh n := by
      dsimp only [c, fh]; rw [hr_eq]; exact faddeevSignedTorusOp3D_repr ξ hs h2L σ hσ f n
    rw [hrep, ← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
  -- Choose finite F such that both Fourier tail errors ‖f - f_F‖ and ‖r - r_F‖ are tiny.
  set K_res : ℝ := Real.exp (Real.sqrt 3 * L * β) * (2 * L) ^ 3 * (2 * (1 + M ^ 2))
  have hK_pos : 0 < K_res := by positivity
  set δ : ℝ := Real.sqrt (ε / K_res)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hK_pos)
  have hsum_r : Tendsto (fun s : Finset (Fin 3 → ℤ) =>
      ∑ n ∈ s, c n • UnitAddTorus.mFourierBasis (d := Fin 3) n) atTop (𝓝 r) :=
    (UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr r
  have hsum_f : Tendsto (fun s : Finset (Fin 3 → ℤ) =>
      ∑ n ∈ s, fh n • UnitAddTorus.mFourierBasis (d := Fin 3) n) atTop (𝓝 f) :=
    (UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr f
  obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.mp hsum_r δ hδ
  obtain ⟨F₂, hF₂⟩ := Metric.tendsto_atTop.mp hsum_f δ hδ
  classical
  let F : Finset (Fin 3 → ℤ) := F₁ ∪ F₂
  have hr_tail : ‖(∑ n ∈ F, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) - r‖ < δ := by
    have h := hF₁ F Finset.subset_union_left
    rw [dist_eq_norm] at h
    simpa [c, UnitAddTorus.coe_mFourierBasis] using h
  have hf_tail : ‖(∑ n ∈ F, fh n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) - f‖ < δ := by
    have h := hF₂ F Finset.subset_union_right
    rw [dist_eq_norm] at h
    simpa [fh, UnitAddTorus.coe_mFourierBasis] using h
  refine ⟨F, c, ?_, ?_, ?_⟩
  · -- Goal 1: PDE residual ≤ ε
    let v := cgoFinWave3D ξ s (2 * L) σ F c
    have hv_sm : ContDiff ℝ 2 v := (contDiff_cgoFinWave3D ξ s (2 * L) σ F c).of_le (by simp)
    let rF : L2TorusND 3 := ∑ n ∈ F, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n
    let fF : L2TorusND 3 := ∑ n ∈ F, fh n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n
    have hS_cont : Continuous (fun x => ∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) :=
      continuous_finsetSum _ fun n _ => continuous_const.mul
        (contDiff_shiftedModeND b (2 * L) n).continuous
    have hψ_cont : Continuous (fun x => 1 + cgoFinRem3D ξ (2 * L) F c x) :=
      continuous_const.add (contDiff_cgoFinRem3D ξ (2 * L) F c).continuous
    have hDR_cont : Continuous (fun x =>
        2 * (‖∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x‖ ^ 2 +
          M ^ 2 * ‖1 + cgoFinRem3D ξ (2 * L) F c x‖ ^ 2)) :=
      continuous_const.mul ((hS_cont.norm.pow 2).add (continuous_const.mul (hψ_cont.norm.pow 2)))
    have hgR_meas : Measurable (fun x =>
        ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
          q x * (1 + cgoFinRem3D ξ (2 * L) F c x)‖ ^ 2) :=
      ((hS_cont.measurable.neg).sub (hq_meas.mul hψ_cont.measurable)).norm.pow_const 2
    have hgR_le : ∀ x, ‖‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
          q x * (1 + cgoFinRem3D ξ (2 * L) F c x)‖ ^ 2‖ ≤
        2 * (‖∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x‖ ^ 2 +
          M ^ 2 * ‖1 + cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) := fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
          q x * (1 + cgoFinRem3D ξ (2 * L) F c x)‖ ≤
          ‖∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x‖ +
            M * ‖1 + cgoFinRem3D ξ (2 * L) F c x‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hq_le x) (norm_nonneg _))
      have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sq_add_le_two_mul_sq_early _ _)
      rw [mul_pow] at h2
      exact h2
    have hint_box : ∀ (b' : OrthonormalBasis (Fin 3) ℝ R3) (L' : ℝ), IntegrableOn (fun x =>
        ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
          q x * (1 + cgoFinRem3D ξ (2 * L) F c x)‖ ^ 2) (boxSetND b' L') volume := fun b' L' =>
      (integrableOn_boxSetND_real_of_continuous b' L' hDR_cont).mono'
        hgR_meas.aestronglyMeasurable (Eventually.of_forall hgR_le)
    have hw_sq : ∀ x ∈ boxSetND b3 L, ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2 ≤
        Real.exp (Real.sqrt 3 * L * β) := fun x hx => by
      have hw := norm_cgoSignedPlaneWave_le_on_box ξ hs hL σ hσ hx
      calc ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2
          ≤ (Real.exp ((Real.sqrt 3 / 2) * L * β)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hw 2
        _ = Real.exp (Real.sqrt 3 * L * β) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hfact : ∀ x, laplacian v x - q x * v x =
        cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x *
          (-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
            q x * (1 + cgoFinRem3D ξ (2 * L) F c x)) := fun x => by
      have hlap := laplacian_cgoFinWave3D ξ s (2 * L) σ hσ F c x
      simp_rw [hcf] at hlap
      dsimp only [v] at hlap ⊢
      rw [hlap]; unfold cgoFinWave3D; ring
    have hdiv_pt : ∀ x ∈ boxSetND b3 L,
        ‖laplacian v x - q x * v x‖ ^ 2 ≤
          Real.exp (Real.sqrt 3 * L * β) *
            ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
              q x * (1 + cgoFinRem3D ξ (2 * L) F c x)‖ ^ 2 := by
      intro x hx
      rw [hfact x, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (hw_sq x hx) (sq_nonneg _)
    have hint_lhs_box : IntegrableOn (fun x => ‖laplacian v x - q x * v x‖ ^ 2)
        (boxSetND b3 L) volume := by
      have hl : Continuous (laplacian v) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b3 v)]
        exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hv_sm
      have hmeas : Measurable (fun x => ‖laplacian v x - q x * v x‖ ^ 2) :=
        (hl.measurable.sub (hq_meas.mul hv_sm.continuous.measurable)).norm.pow_const 2
      refine ((hint_box b3 L).const_mul (Real.exp (Real.sqrt 3 * L * β))).mono'
        hmeas.aestronglyMeasurable ?_
      refine (ae_restrict_iff' (measurableSet_boxSetND b3 L)).mpr
        (Eventually.of_forall fun x hx => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hdiv_pt x hx
    have hstep1 : ∫ x in boxSetND b3 L, ‖laplacian v x - q x * v x‖ ^ 2 ≤
        Real.exp (Real.sqrt 3 * L * β) *
          ∫ x in boxSetND b3 L,
            ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
              q x * (1 + cgoFinRem3D ξ (2 * L) F c x)‖ ^ 2 := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_lhs_box ((hint_box b3 L).const_mul _)
        (measurableSet_boxSetND b3 L) hdiv_pt
    have hstep2 := setIntegral_boxSetND_b3_le_torus_meas ξ hL (hint_box b (2 * L))
      (fun _ => sq_nonneg _)
    -- Relate the torus integrand to ‖(fF - f) τ‖ and ‖(rF - r) τ‖ a.e.
    have hae_fin : ∀ (a : (Fin 3 → ℤ) → ℂ) (gF : L2TorusND 3),
        gF = ∑ n ∈ F, a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n →
        (fun τ => (gF : UnitAddTorus (Fin 3) → ℂ) τ) =ᵐ[torusMeasureND 3]
          fun τ => ∑ n ∈ F, a n * UnitAddTorus.mFourier n τ := by
      intro a gF hgF; subst hgF
      induction F using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℂ 2 (torusMeasureND 3)
      | @insert k s hk ih =>
        simp only [Finset.sum_insert hk] at ih ⊢
        filter_upwards [Lp.coeFn_add (a k • UnitAddTorus.mFourierLp (d := Fin 3) 2 k) _,
          Lp.coeFn_smul (a k) (UnitAddTorus.mFourierLp (d := Fin 3) 2 k),
          UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 k, ih] with τ ha hs hm hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs ⊢
        rw [ha, hs, hm, hi]
    have hae_rF := hae_fin c rF rfl
    have hae_fF := hae_fin fh fF rfl
    have hae_q_torus : ∀ᵐ τ ∂(torusMeasureND 3),
        torusContrastFunND 1 qNeg b (2 * L) τ =
          -q (torusToBoxND b (2 * L) τ) := by
      have hmap := map_torusToBoxND_eq b h2L
      have hq_ae_box : ∀ᵐ x ∂((volume : Measure R3).restrict (boxSetND b (2 * L))),
          (((1 : ℝ) ^ 2 : ℝ) : ℂ) * X.indicator (qNeg : R3 → ℂ) x =
            -q x := by
        have h1 : ∀ᵐ x ∂volume, x ∈ X → (qNeg : R3 → ℂ) x = -q x :=
          (ae_restrict_iff' hX).mp hqNeg_ae
        refine ae_restrict_of_ae ?_
        filter_upwards [h1] with x hx
        by_cases hxX : x ∈ X
        · simp [hxX, hx hxX]
        · simp [hxX, hq_out x hxX]
      have hq_ae_map : ∀ᵐ x ∂(Measure.map (torusToBoxND b (2 * L)) (torusMeasureND 3)),
          (((1 : ℝ) ^ 2 : ℝ) : ℂ) * X.indicator (qNeg : R3 → ℂ) x =
            -q x := by
        rw [hmap, ae_iff, smul_apply, ae_iff.mp hq_ae_box, smul_zero]
      exact ae_of_ae_map (measurable_torusToBoxND b (2 * L)).aemeasurable hq_ae_map
    have hae_f_def : ∀ᵐ τ ∂(torusMeasureND 3),
        (f : UnitAddTorus (Fin 3) → ℂ) τ =
          torusContrastFunND 1 qNeg b (2 * L) τ * (r : UnitAddTorus (Fin 3) → ℂ) τ +
            conj (halfPhaseND hd3 b (2 * L) (torusToBoxND b (2 * L) τ)) *
              torusContrastFunND 1 qNeg b (2 * L) τ := by
      have hf_add := Lp.coeFn_add (M_op r) src
      have hMr : (M_op r : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
          fun τ => torusContrastFunND 1 qNeg b (2 * L) τ * (r : UnitAddTorus (Fin 3) → ℂ) τ :=
        (memLp_torusContrastFunND_mul 1 hX qNeg b h2L r).coeFn_toLp
      have hsrc_ae : (src : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
          fun τ => conj (halfPhaseND hd3 b (2 * L) (torusToBoxND b (2 * L) τ)) *
            torusContrastFunND 1 qNeg b (2 * L) τ := by
        dsimp only [src]; unfold torusSourceND; exact MemLp.coeFn_toLp _
      filter_upwards [hf_add, hMr, hsrc_ae] with τ h1 h2 h3
      simp only [Pi.add_apply] at h1
      rw [h1, h2, h3]
    have htor_bound : ∫ τ,
        ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n (torusToBoxND b (2 * L) τ)) -
          q (torusToBoxND b (2 * L) τ) *
            (1 + cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ))‖ ^ 2 ∂(torusMeasureND 3) ≤
        2 * (‖fF - f‖ ^ 2 + M ^ 2 * ‖rF - r‖ ^ 2) := by
      have hnorm_sq_L2 : ∀ g : L2TorusND 3,
          ∫ τ, ‖(g : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2 ∂(torusMeasureND 3) = ‖g‖ ^ 2 := fun g => by
        have h1 : ‖g‖ ^ 2 = RCLike.re (inner ℂ g g) :=
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) g
        rw [h1, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) g g)]
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (g τ)
      have hint_r : Integrable (fun τ => ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^
        2)
          (torusMeasureND 3) := (Lp.memLp (rF - r)).norm.integrable_sq
      have hint_f : Integrable (fun τ => ‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^
        2)
          (torusMeasureND 3) := (Lp.memLp (fF - f)).norm.integrable_sq
      have hint_lhs : Integrable (fun τ =>
          ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n (torusToBoxND b (2 * L) τ)) -
            q (torusToBoxND b (2 * L) τ) *
              (1 + cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ))‖ ^ 2)
          (torusMeasureND 3) :=
        (integrable_comp_torusToBoxND_of_continuous b h2L hDR_cont).mono'
          (hgR_meas.comp (measurable_torusToBoxND b (2 * L))).aestronglyMeasurable
          (Eventually.of_forall fun τ => hgR_le _)
      have hint_rhs : Integrable (fun τ =>
          2 * (‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2 +
            M ^ 2 * ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2))
          (torusMeasureND 3) :=
        (hint_f.add (hint_r.const_mul (M ^ 2))).const_mul 2
      calc ∫ τ, ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n (torusToBoxND b (2 * L) τ)) -
              q (torusToBoxND b (2 * L) τ) *
                (1 + cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ))‖ ^ 2 ∂(torusMeasureND 3)
          ≤ ∫ τ, (2 * (‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2 +
              M ^ 2 * ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2))
                ∂(torusMeasureND 3) := by
            refine integral_mono_ae hint_lhs hint_rhs ?_
            filter_upwards [hae_rF, hae_fF, hae_q_torus, hae_f_def, Lp.coeFn_sub fF f,
              Lp.coeFn_sub rF r] with τ hrF hfF hqt hfdef hsf hsr
            set x := torusToBoxND b (2 * L) τ
            set hp := halfPhaseND hd3 b (2 * L) x
            have hhp_mul : hp * conj hp = 1 := by
              rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_halfPhaseND]; norm_num
            have hfF_shift : ∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x =
                hp * (fF : UnitAddTorus (Fin 3) → ℂ) τ := by
              rw [hfF, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [shiftedModeND_torusToBoxND b h2L n τ]; ring
            have hrF_shift : cgoFinRem3D ξ (2 * L) F c x = hp * (rF : UnitAddTorus (Fin 3) → ℂ) τ :=
              by
              unfold cgoFinRem3D; rw [hrF, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [shiftedModeND_torusToBoxND b h2L n τ]; ring
            have h1_id : -(hp * (fF : UnitAddTorus (Fin 3) → ℂ) τ) -
                q x * (1 + hp * (rF : UnitAddTorus (Fin 3) → ℂ) τ) =
                -hp * (((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ +
                  q x *
                    ((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ) := by
              simp only [Pi.sub_apply] at hsf hsr
              rw [hsf, hsr, hfdef, hqt]
              linear_combination (q x) * hhp_mul
            rw [hfF_shift, hrF_shift, h1_id, norm_mul, norm_neg, norm_halfPhaseND, one_mul]
            have htri : ‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ +
                q x *
                  ((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ≤
                ‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ +
                  M * ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ := by
              refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hq_le x) (norm_nonneg _)
            have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
              (sq_add_le_two_mul_sq_early _ _)
            rw [mul_pow] at hsq
            exact hsq
        _ = 2 * (‖fF - f‖ ^ 2 + M ^ 2 * ‖rF - r‖ ^ 2) := by
            rw [integral_const_mul, integral_add hint_f (hint_r.const_mul (M ^ 2)),
              integral_const_mul, hnorm_sq_L2 (fF - f), hnorm_sq_L2 (rF - r)]
    have htail_sq : 2 * (‖fF - f‖ ^ 2 + M ^ 2 * ‖rF - r‖ ^ 2) ≤ 2 * (1 + M ^ 2) * δ ^ 2 := by
      have hf2 : ‖fF - f‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf_tail.le 2
      have hr2 : ‖rF - r‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_tail.le 2
      have h1 : M ^ 2 * ‖rF - r‖ ^ 2 ≤ M ^ 2 * δ ^ 2 :=
        mul_le_mul_of_nonneg_left hr2 (sq_nonneg M)
      exact (mul_le_mul_of_nonneg_left (add_le_add hf2 h1) (by norm_num)).trans_eq (by ring)
    calc ∫ x in boxSetND b3 L, ‖laplacian v x - q x * v x‖ ^ 2
        ≤ Real.exp (Real.sqrt 3 * L * β) *
            ((2 * L) ^ 3 * (2 * (1 + M ^ 2) * δ ^ 2)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left
            (hstep2.trans (mul_le_mul_of_nonneg_left (htor_bound.trans htail_sq) (by positivity)))
            (by positivity))
      _ = K_res * δ ^ 2 := by dsimp only [K_res]; ring
      _ = ε := by
          dsimp only [δ]; rw [Real.sq_sqrt (div_nonneg hε.le hK_pos.le)]
          exact mul_div_cancel₀ ε hK_pos.ne'
  · -- Goal 2: ‖ψ_F‖_{L²(Q_L)}² ≤ (2 * L)³ * ρ_rem²
    have hcont_rem : Continuous (fun x => ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) :=
      (contDiff_cgoFinRem3D ξ (2 * L) F c).continuous.norm.pow 2
    have h1 := setIntegral_boxSetND_b3_le_torus ξ hL hcont_rem (fun _ => sq_nonneg _)
    have h2 : ∫ τ, ‖cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ)‖ ^ 2 ∂(torusMeasureND 3) =
        ∑ n ∈ F, ‖c n‖ ^ 2 :=
      integral_norm_sq_finSum_shiftedMode_torus b h2L F c
    have hsum_le : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ ‖r‖ ^ 2 := by
      have hrep := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map r
      rw [← hrep]
      have hsq : ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr r‖ ^ 2 =
          ∑' n : Fin 3 → ℤ, ‖c n‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r)
        simpa [c] using h
      rw [hsq]
      have hs_summ : Summable fun n : Fin 3 → ℤ => ‖c n‖ ^ 2 := by
        have h := ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r).2.summable
          (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        simpa [c] using h
      exact hs_summ.sum_le_tsum F (fun _ _ => sq_nonneg _)
    exact h1.trans (by
      rw [h2]
      exact mul_le_mul_of_nonneg_left
        (hsum_le.trans (pow_le_pow_left₀ (norm_nonneg _) hr_norm 2)) (by positivity))
  · -- Goal 3: ‖∇ v_F‖_{L²(Q_L)}² ≤ explicit F-independent bound
    have hc_sum : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ ρ_rem ^ 2 := by
      have hrep := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map r
      have hsq : ‖r‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖c n‖ ^ 2 := by
        rw [← hrep]
        have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r)
        simpa [c] using h
      have hs_summ : Summable fun n : Fin 3 → ℤ => ‖c n‖ ^ 2 := by
        have h := ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r).2.summable
          (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        simpa [c] using h
      exact (hs_summ.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans
        (hsq.symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) hr_norm 2))
    have hgrad_sum : ∑ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 ≤
        (max (3 * L / Real.pi) (1 / β)) ^ 2 * (M * (1 + ρ_rem)) ^ 2 := by
      have hinner : ∀ n ∈ F,
          ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 ≤
            (max (3 * L / Real.pi) (1 / β)) ^ 2 * ‖fh n‖ ^ 2 := fun n _ => by
        have hmult := freq_div_norm_faddeevSignedEig3D_le ξ hs h2L σ hσ n
        have h3L : 3 * (2 * L) / (2 * Real.pi) = 3 * L / Real.pi := by
          field_simp [Real.pi_pos.ne']
        rw [h3L] at hmult
        have hlam_pos : 0 < ‖faddeevSignedEig3D ξ s (2 * L) σ n‖ :=
          lt_of_lt_of_le (by positivity) (norm_faddeevSignedEig3D_ge_beta ξ hs h2L σ hσ n)
        have h1 : ‖shiftedFreqVec3D ξ (2 * L) n‖ * ‖c n‖ ≤
            max (3 * L / Real.pi) (1 / β) * ‖fh n‖ := by
          have hmul := (div_le_iff₀ hlam_pos).mp hmult
          calc ‖shiftedFreqVec3D ξ (2 * L) n‖ * ‖c n‖
              ≤ (max (3 * L / Real.pi) (1 / β) * ‖faddeevSignedEig3D ξ s (2 * L) σ n‖) * ‖c n‖ :=
                mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
            _ = max (3 * L / Real.pi) (1 / β) * ‖faddeevSignedEig3D ξ s (2 * L) σ n * c n‖ := by
                rw [norm_mul]; ring
            _ = max (3 * L / Real.pi) (1 / β) * ‖fh n‖ := by rw [hcf n]
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        simpa [mul_pow] using h2
      have hsum_f : ∑ n ∈ F, ‖fh n‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have hrep := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map f
        have hsq : ‖f‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖fh n‖ ^ 2 := by
          rw [← hrep]
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
            ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f)
          simpa [fh] using h
        have hs_summ : Summable fun n : Fin 3 → ℤ => ‖fh n‖ ^ 2 := by
          have h := ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f).2.summable
            (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          simpa [fh] using h
        exact (hs_summ.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans hsq.symm.le
      calc ∑ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2
          ≤ ∑ n ∈ F, (max (3 * L / Real.pi) (1 / β)) ^ 2 * ‖fh n‖ ^ 2 :=
            Finset.sum_le_sum hinner
        _ = (max (3 * L / Real.pi) (1 / β)) ^ 2 * ∑ n ∈ F, ‖fh n‖ ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ (max (3 * L / Real.pi) (1 / β)) ^ 2 * (M * (1 + ρ_rem)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (hsum_f.trans (pow_le_pow_left₀ (norm_nonneg _) hf_norm 2)) (sq_nonneg _)
    exact cgo_fin_wave_grad_L2_le_3D ξ hL hs hσ F c hc_sum hgrad_sum



end MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D
