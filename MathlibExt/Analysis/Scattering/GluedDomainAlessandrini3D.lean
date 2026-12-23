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

STATUS: DONE for the Fourier form of rung 2, with well-posedness and the meaning of the abstract
interface fields `fullWP` / `fullData` as premises (`AH94`: no Rellich in Mathlib, so
well-posedness of a non-coercive Schrödinger form is assumed, not proved).

* Rung 2a, `cgo_fin_quasimode_exists_pot_3D`: the finite-Fourier CGO quasimodes of
  `CalderonEndToEndDtN3D.cgo_fin_quasimode_exists_3D` (`AH54`) for an arbitrary measurable bounded
  potential `q` supported in `X` (no conductivity, no continuity): `‖Δ v - q v‖_{L²(Q_L)}² ≤ ε`,
  with the same remainder and gradient bounds.
* Section 2: the residual identity `schrodFormDom_embH1Dom_eq_inner`, the bounded correction
  `exists_correction_of_wellPosed` (open mapping), and `alessandrini_estimate_schrod`.
* Section 3, `integral_exp_eq_zero_of_hasEqualWeakH1DtNDom`: on ANY bounded measurable `Ω`, two
  bounded real potentials with well-posed Dirichlet problems and equal weak DtN pairings satisfy
  `∫_Ω (q₁ - q₂) e^{-i⟨ξ,x⟩} = 0` for every `ξ` (CGO quasimodes, `H¹₀` corrections, real and
  imaginary parts, `ε → 0`, then `s → ∞`).
* Section 4, `alessandriniFourierOnGlued_of_weakDtN`: `AlessandriniFourierOnGlued I` on the glued
  domain `G`, given that `I.fullWP r` gives `GluedSchrodWP r` and equal `I.fullData` gives
  `HasEqualWeakH1DtNDom`. `gluedSchrodData` / `GluedSchrodWP` are the concrete `AH94` candidates
  for those fields (`hasEqualWeakH1DtNDom_of_gluedSchrodData_eq`).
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

theorem integrableOn_boxSetND_of_continuous {d : ℕ}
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
      (integrableOn_boxSetND_of_continuous b' L' hDR_cont).mono'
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



/-! ## Section 2: Residual of a smooth function and the bounded Dirichlet solution operator -/

open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D

theorem gradVec_gradVec_eq {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (x : R3) (i : Fin 3) :
    gradVec (fun y => gradVec f y i) x i =
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  rw [iteratedFDeriv_two_apply]
  simp only [gradVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem laplacian_eq_sum_gradVec {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (x : R3) :
    Δ f x = ∑ i : Fin 3, gradVec (fun y => gradVec f y i) x i := by
  rw [congr_fun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gradVec_gradVec_eq hf x i]
  simp

theorem contDiff_gradVec_one {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (fun y => gradVec f y i) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem continuous_gradVec_of_one {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (fun y => gradVec f y i) :=
  ((hf.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous

theorem integrable_dom_of_continuous_hasCompactSupport {Ω : Set R3} {g : R3 → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) : Integrable g (μDom Ω) :=
  (hg.integrable_of_hasCompactSupport hc).restrict

theorem sum_integral_grad_grad_eq {Ω : Set R3} {f e : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (he : ContDiff ℝ 2 e) (hT : IsDomTest Ω e) :
    ∫ x in Ω, ∑ i : Fin 3, gradVec f x i * gradVec e x i = -∫ x in Ω, Δ f x * e x := by
  have hd1 : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => gradVec f y i) := fun i =>
    contDiff_gradVec_one hf i
  have he1 : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => gradVec e y i) := fun i =>
    contDiff_gradVec_one he i
  have hgrad_e_cs : ∀ i : Fin 3, HasCompactSupport (fun y => gradVec e y i) := fun i => by
    exact (hT.1.fderiv ℝ).comp_left (g := fun T : R3 →L[ℝ] ℝ =>
      T (EuclideanSpace.single i 1)) (by simp)
  have hI1 : ∀ i : Fin 3, Integrable (fun x => gradVec f x i * gradVec e x i) (μDom Ω) :=
    fun i => integrable_dom_of_continuous_hasCompactSupport
      ((hd1 i).continuous.mul (he1 i).continuous) (hgrad_e_cs i).mul_left
  have hI2 : ∀ i : Fin 3,
      Integrable (fun x => gradVec (fun y => gradVec f y i) x i * e x) (μDom Ω) :=
    fun i => integrable_dom_of_continuous_hasCompactSupport
      ((continuous_gradVec_of_one (hd1 i) i).mul he.continuous)
      hT.1.mul_left
  have hibp : ∀ i : Fin 3, ∫ x in Ω, gradVec f x i * gradVec e x i =
      -∫ x in Ω, gradVec (fun y => gradVec f y i) x i * e x := fun i => by
    have h := integral_ibp_dom_eq_zero (hd1 i) (he.of_le (by norm_num)) hT i
    rw [integral_add (hI1 i) (hI2 i)] at h
    linarith
  rw [integral_finsetSum _ fun i _ => hI1 i, Finset.sum_congr rfl fun i _ => hibp i,
    Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => hI2 i]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [laplacian_eq_sum_gradVec hf x, Finset.sum_mul]

theorem inner_h1GradLpDom_embH1Dom {Ω : Set R3} {f e : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hm : MemLp (jet4 f) 2 (μDom Ω)) (he : ContDiff ℝ 1 e) (hme : MemLp (jet4 e) 2 (μDom Ω)) :
    ⟪h1GradLpDom Ω (embH1Dom f hf hm), h1GradLpDom Ω (embH1Dom e he hme)⟫ =
      ∫ x in Ω, ∑ i : Fin 3, gradVec f x i * gradVec e x i := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gradProjCLM.coeFn_compLp (embH1Dom f hf hm).1,
    gradProjCLM.coeFn_compLp (embH1Dom e he hme).1, hm.coeFn_toLp, hme.coeFn_toLp]
    with x h1 h2 h3 h4
  change inner ℝ ((gradProjCLM.compLp (embH1Dom f hf hm).1) x)
    ((gradProjCLM.compLp (embH1Dom e he hme).1) x) = _
  rw [h1, h2]
  change inner ℝ (gradProjCLM ((hm.toLp (jet4 f)) x)) (gradProjCLM ((hme.toLp (jet4 e)) x)) = _
  rw [h3, h4]
  simp [gradProjCLM, jet4, PiLp.inner_apply, mul_comm]

theorem schrodFormDom_embH1Dom_test {Ω : Set R3} (Q : Lp ℝ ∞ (μDom Ω)) {q : R3 → ℝ}
    (hQ : Q =ᵐ[μDom Ω] q) {f e : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hm : MemLp (jet4 f) 2 (μDom Ω))
    (he : ContDiff ℝ 2 e) (hT : IsDomTest Ω e) :
    schrodFormDom Ω Q (embH1Dom f (hf.of_le (by norm_num)) hm)
        (embH1Dom e (he.of_le (by norm_num))
          (memLp_jet4_of_hasCompactSupport Ω (he.of_le (by norm_num)) hT.1)) =
      ∫ x in Ω, (-(Δ f x) + q x * f x) * e x := by
  have hme := memLp_jet4_of_hasCompactSupport Ω (he.of_le (by norm_num)) hT.1
  rw [schrodFormDom_apply, inner_h1GradLpDom_embH1Dom, sum_integral_grad_grad_eq hf he hT]
  have hpot : ∫ x, ((embH1Dom f (hf.of_le (by norm_num)) hm).1 x : EuclideanSpace ℝ (Fin 4)) 0 *
      (Q x * ((embH1Dom e (he.of_le (by norm_num)) hme).1 x : EuclideanSpace ℝ (Fin 4)) 0)
        ∂(μDom Ω) = ∫ x in Ω, q x * f x * e x := by
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp, hme.coeFn_toLp, hQ] with x h1 h2 h3
    change ((hm.toLp (jet4 f)) x : EuclideanSpace ℝ (Fin 4)) 0 *
      (Q x * ((hme.toLp (jet4 e)) x : EuclideanSpace ℝ (Fin 4)) 0) = _
    rw [h1, h2, h3]
    simp [jet4]; ring
  rw [hpot]
  have hIΔ : Integrable (fun x => Δ f x * e x) (μDom Ω) := by
    have hc : Continuous (Δ f) := by
      rw [funext (laplacian_eq_sum_gradVec hf)]
      exact continuous_finsetSum _ fun i _ =>
        continuous_gradVec_of_one (contDiff_gradVec_one hf i) i
    exact integrable_dom_of_continuous_hasCompactSupport (hc.mul he.continuous) hT.1.mul_left
  have hIq : Integrable (fun x => q x * f x * e x) (μDom Ω) := by
    have hfe : Integrable (fun x => f x * e x) (μDom Ω) :=
      integrable_dom_of_continuous_hasCompactSupport (hf.continuous.mul he.continuous)
        hT.1.mul_left
    have hqm : MemLp q ⊤ (μDom Ω) := (Lp.memLp Q).ae_eq hQ
    have h := hfe.mul_of_top_right hqm
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]; ring
  rw [← integral_neg]
  change ∫ x, -(Δ f x * e x) ∂(μDom Ω) + ∫ x, q x * f x * e x ∂(μDom Ω) = _
  have hIn : Integrable (fun x => -(Δ f x * e x)) (μDom Ω) := hIΔ.neg
  rw [← integral_add hIn hIq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

theorem memLp_two_dom_of_bound {Ω : Set R3} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {g : R3 → ℝ} (hg : AEStronglyMeasurable g (μDom Ω)) {C : ℝ} (hC : ∀ x ∈ Ω, |g x| ≤ C) :
    MemLp g 2 (μDom Ω) := by
  have : IsFiniteMeasure (μDom Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  refine (memLp_top_of_bound hg C ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem hΩ] with x hx
  rw [Real.norm_eq_abs]; exact hC x hx

/-- The Schrödinger residual `-Δ f + q f` of a smooth `f`. -/
noncomputable def schrodResid (q f : R3 → ℝ) (x : R3) : ℝ := -(Δ f x) + q x * f x

theorem continuous_laplacian_of_contDiff {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  rw [funext (laplacian_eq_sum_gradVec hf)]
  exact continuous_finsetSum _ fun i _ => continuous_gradVec_of_one (contDiff_gradVec_one hf i) i

theorem memLp_schrodResid {Ω : Set R3} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {q : R3 → ℝ} (hq : Measurable q) {M : ℝ} (hqM : ∀ x ∈ Ω, |q x| ≤ M) {f : R3 → ℝ}
    (hf : ContDiff ℝ 2 f) : MemLp (schrodResid q f) 2 (μDom Ω) := by
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    (continuous_laplacian_of_contDiff hf).continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine memLp_two_dom_of_bound hΩ hb
    (((continuous_laplacian_of_contDiff hf).measurable.neg.add
      (hq.mul hf.continuous.measurable)).aestronglyMeasurable) (C := C₁ + M * C₂)
    fun x hx => ?_
  have h1 := hC₁ x (subset_closure hx)
  have h2 := hC₂ x (subset_closure hx)
  rw [Real.norm_eq_abs] at h1 h2
  have hM : 0 ≤ M := (abs_nonneg _).trans (hqM x hx)
  unfold schrodResid
  calc |-(Δ f x) + q x * f x| ≤ |Δ f x| + |q x| * |f x| := by
        rw [← abs_mul]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    _ ≤ C₁ + M * C₂ := add_le_add h1 (mul_le_mul (hqM x hx) h2 (abs_nonneg _) hM)

/-- **Residual identity.** For a smooth `f`, `S_q(f, e) = ⟪-Δ f + q f, e⟫_{L²(Ω)}` for every
`e ∈ H¹₀(Ω)`. -/
theorem schrodFormDom_embH1Dom_eq_inner {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (Q : Lp ℝ ∞ (μDom Ω)) {q : R3 → ℝ} (hQ : Q =ᵐ[μDom Ω] q)
    (hq : Measurable q) {M : ℝ} (hqM : ∀ x ∈ Ω, |q x| ≤ M) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hm : MemLp (jet4 f) 2 (μDom Ω)) :
    ∀ e ∈ H10Dom hΩ, schrodFormDom Ω Q (embH1Dom f (hf.of_le (by norm_num)) hm) e =
      ⟪(memLp_schrodResid hΩ hb hq hqM hf).toLp (schrodResid q f), h1ValLpDom Ω e⟫ := by
  refine H10Dom_closed_prop hΩ (isClosed_eq (schrodFormDom Ω Q _).continuous
    (continuous_const.inner (h1ValLpDom Ω).continuous)) fun e he hT => ?_
  rw [schrodFormDom_embH1Dom_test Q hQ hf hm he hT, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  have hme := memLp_jet4_of_hasCompactSupport Ω (he.of_le (by norm_num)) hT.1
  filter_upwards [(memLp_schrodResid hΩ hb hq hqM hf).coeFn_toLp,
    h1ValLpDom_coeFn Ω (embH1Dom e (he.of_le (by norm_num)) hme), hme.coeFn_toLp]
    with x h1 h2 h3
  rw [h1, h2]
  change _ = inner ℝ (schrodResid q f x) (((hme.toLp (jet4 e)) x : EuclideanSpace ℝ (Fin 4)) 0)
  rw [h3]
  simp [jet4, schrodResid, mul_comm]

theorem norm_h1ValLpDom_le {Ω : Set R3} (u : H1Dom Ω) : ‖h1ValLpDom Ω u‖ ≤ ‖u‖ := by
  have h := h1ValNormSqDom_le Ω u
  unfold h1ValNormSqDom at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h

/-- **Bounded solution operator.** A well-posed form has a bounded inverse (open mapping): there
is `C` such that every `F` whose `B`-residual against `H¹₀(Ω)` is `⟪ρ, ·⟫_{L²}` has a correction
`w ∈ H¹₀(Ω)` with `B (F + w) = 0` on `H¹₀(Ω)` and `‖w‖ ≤ C ‖ρ‖`. -/
theorem exists_correction_of_wellPosed {Ω : Set R3} {hΩ : MeasurableSet Ω}
    {B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ} (hB : IsDomWellPosedForm hΩ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : H1Dom Ω) (ρ : Lp ℝ 2 (μDom Ω)),
      (∀ e ∈ H10Dom hΩ, B F e = ⟪ρ, h1ValLpDom Ω e⟫) →
        ∃ w ∈ H10Dom hΩ, (∀ e ∈ H10Dom hΩ, B (F + w) e = 0) ∧ ‖w‖ ≤ C * ‖ρ‖ := by
  let A := (H10Dom hΩ).subtypeL
  let T : H10Dom hΩ →L[ℝ] StrongDual ℝ (H10Dom hΩ) := B.bilinearComp A A
  have hT : ∀ w v : H10Dom hΩ, T w v = B w.1 v.1 := fun _ _ => rfl
  have hsurj : Function.Surjective T := by
    intro ℓ
    obtain ⟨w, hw, _⟩ := hB.2 ℓ
    exact ⟨w, ContinuousLinearMap.ext fun v => (hT w v).trans (hw v)⟩
  obtain ⟨C, hC, hpre⟩ := ContinuousLinearMap.exists_preimage_norm_le (𝕜 := ℝ) (𝕜' := ℝ)
    (σ := RingHom.id ℝ) (E := H10Dom hΩ) (F := StrongDual ℝ (H10Dom hΩ)) T hsurj
  refine ⟨C, hC.le, fun F ρ hF => ?_⟩
  let ℓ : StrongDual ℝ (H10Dom hΩ) := -((B F).comp A)
  have hℓ : ‖ℓ‖ ≤ ‖ρ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have h1 : ℓ v = -⟪ρ, h1ValLpDom Ω v.1⟫ := by
      change -(B F) v.1 = _
      rw [hF v.1 v.2]
    rw [h1, norm_neg]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_h1ValLpDom_le v.1) (norm_nonneg _))
  obtain ⟨w, hTw, hw⟩ := hpre ℓ
  refine ⟨w.1, w.2, fun e he => ?_, ?_⟩
  · have h2 := congrArg (fun φ : StrongDual ℝ (H10Dom hΩ) => φ ⟨e, he⟩) hTw
    simp only [hT] at h2
    rw [map_add, add_apply, h2]
    simp [ℓ, A]
  · exact hw.trans (mul_le_mul_of_nonneg_left hℓ hC.le)

/-- The difference of two Schrödinger forms is the potential pairing. -/
theorem schrodFormDom_sub_eq (Ω : Set R3) (Q₁ Q₂ : Lp ℝ ∞ (μDom Ω)) (u v : H1Dom Ω) :
    schrodFormDom Ω Q₁ u v - schrodFormDom Ω Q₂ u v =
      ⟪h1ValLpDom Ω u, (mulLinfCLM Q₁ - mulLinfCLM Q₂) (h1ValLpDom Ω v)⟫ := by
  simp only [schrodFormDom, add_apply, pairCLM_apply, ContinuousLinearMap.comp_apply,
    sub_apply, inner_sub_right]
  ring

theorem inner_potential_eq_integral {Ω : Set R3} (Q₁ Q₂ : Lp ℝ ∞ (μDom Ω)) {q₁ q₂ : R3 → ℝ}
    (hQ₁ : Q₁ =ᵐ[μDom Ω] q₁) (hQ₂ : Q₂ =ᵐ[μDom Ω] q₂) {f₁ f₂ : R3 → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hm₁ : MemLp (jet4 f₁) 2 (μDom Ω))
    (hf₂ : ContDiff ℝ 1 f₂) (hm₂ : MemLp (jet4 f₂) 2 (μDom Ω)) :
    ⟪h1ValLpDom Ω (embH1Dom f₁ hf₁ hm₁),
        (mulLinfCLM Q₁ - mulLinfCLM Q₂) (h1ValLpDom Ω (embH1Dom f₂ hf₂ hm₂))⟫ =
      ∫ x in Ω, (q₁ x - q₂ x) * f₁ x * f₂ x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  set V₂ := h1ValLpDom Ω (embH1Dom f₂ hf₂ hm₂)
  filter_upwards [h1ValLpDom_coeFn Ω (embH1Dom f₁ hf₁ hm₁),
    h1ValLpDom_coeFn Ω (embH1Dom f₂ hf₂ hm₂),
    hm₁.coeFn_toLp, hm₂.coeFn_toLp, hQ₁, hQ₂, mulLinfCLM_coeFn Q₁ V₂, mulLinfCLM_coeFn Q₂ V₂,
    Lp.coeFn_sub (mulLinfCLM Q₁ V₂) (mulLinfCLM Q₂ V₂)] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  change inner ℝ _ (((mulLinfCLM Q₁ V₂ - mulLinfCLM Q₂ V₂ : Lp ℝ 2 (μDom Ω))) x) = _
  rw [h9, Pi.sub_apply, h7, h8, h5, h6, h1]
  have hv2 : (V₂ : R3 → ℝ) x = f₂ x := by
    rw [h2]; change ((hm₂.toLp (jet4 f₂)) x : EuclideanSpace ℝ (Fin 4)) 0 = _; rw [h4]; simp [jet4]
  rw [hv2]
  change inner ℝ (((hm₁.toLp (jet4 f₁)) x : EuclideanSpace ℝ (Fin 4)) 0) _ = _
  rw [h3]
  simp [jet4]; ring

/-- **Alessandrini estimate for approximate solutions.** Equal weak DtN maps of two well-posed
Schrödinger forms: for smooth `f₁, f₂` with residuals `ρ₁, ρ₂`,
`|∫_Ω (q₁ - q₂) f₁ f₂| ≤ K (C₁ ‖ρ₁‖ ‖f₂‖ + C₂ ‖f₁‖ ‖ρ₂‖ + C₁ C₂ ‖ρ₁‖ ‖ρ₂‖)` with constants
depending only on the two forms. -/
theorem alessandrini_estimate_schrod {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {Q₁ Q₂ : Lp ℝ ∞ (μDom Ω)} {q₁ q₂ : R3 → ℝ}
    (hQ₁ : Q₁ =ᵐ[μDom Ω] q₁) (hQ₂ : Q₂ =ᵐ[μDom Ω] q₂) (hq₁ : Measurable q₁)
    (hq₂ : Measurable q₂) {M : ℝ} (hqM₁ : ∀ x ∈ Ω, |q₁ x| ≤ M) (hqM₂ : ∀ x ∈ Ω, |q₂ x| ≤ M)
    (hB₁ : SchrodWellPosedDom hΩ Q₁) (hB₂ : SchrodWellPosedDom hΩ Q₂)
    (hEq : HasEqualWeakH1DtNDom hB₁ hB₂) :
    ∃ K C₁ C₂ : ℝ, 0 ≤ K ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (f₁ f₂ : R3 → ℝ) (hf₁ : ContDiff ℝ 2 f₁)
      (hf₂ : ContDiff ℝ 2 f₂),
      |∫ x in Ω, (q₁ x - q₂ x) * f₁ x * f₂ x| ≤
        K * (C₁ * ‖(memLp_schrodResid hΩ hb hq₁ hqM₁ hf₁).toLp (schrodResid q₁ f₁)‖ *
              ‖h1ValLpDom Ω (embH1Dom f₂ (hf₂.of_le (by norm_num))
                (memLp_jet4_of_isBounded hb (hf₂.of_le (by norm_num))))‖ +
          C₂ * ‖h1ValLpDom Ω (embH1Dom f₁ (hf₁.of_le (by norm_num))
                (memLp_jet4_of_isBounded hb (hf₁.of_le (by norm_num))))‖ *
              ‖(memLp_schrodResid hΩ hb hq₂ hqM₂ hf₂).toLp (schrodResid q₂ f₂)‖ +
          C₁ * C₂ * ‖(memLp_schrodResid hΩ hb hq₁ hqM₁ hf₁).toLp (schrodResid q₁ f₁)‖ *
              ‖(memLp_schrodResid hΩ hb hq₂ hqM₂ hf₂).toLp (schrodResid q₂ f₂)‖) := by
  obtain ⟨C₁, hC₁, hcorr₁⟩ := exists_correction_of_wellPosed hB₁
  obtain ⟨C₂, hC₂, hcorr₂⟩ := exists_correction_of_wellPosed hB₂
  obtain ⟨Mop, hMop⟩ : ∃ Mop : Lp ℝ 2 (μDom Ω) →L[ℝ] Lp ℝ 2 (μDom Ω),
      Mop = mulLinfCLM Q₁ - mulLinfCLM Q₂ := ⟨_, rfl⟩
  refine ⟨‖Mop‖, C₁, C₂, norm_nonneg _, hC₁, hC₂, fun f₁ f₂ hf₁ hf₂ => ?_⟩
  set F₁ := embH1Dom f₁ (hf₁.of_le (by norm_num))
    (memLp_jet4_of_isBounded hb (hf₁.of_le (by norm_num)))
  set F₂ := embH1Dom f₂ (hf₂.of_le (by norm_num))
    (memLp_jet4_of_isBounded hb (hf₂.of_le (by norm_num)))
  set ρ₁ := (memLp_schrodResid hΩ hb hq₁ hqM₁ hf₁).toLp (schrodResid q₁ f₁)
  set ρ₂ := (memLp_schrodResid hΩ hb hq₂ hqM₂ hf₂).toLp (schrodResid q₂ f₂)
  obtain ⟨w₁, hw₁, hsol₁, hn₁⟩ := hcorr₁ F₁ ρ₁
    (schrodFormDom_embH1Dom_eq_inner hΩ hb Q₁ hQ₁ hq₁ hqM₁ hf₁ _)
  obtain ⟨w₂, hw₂, hsol₂, hn₂⟩ := hcorr₂ F₂ ρ₂
    (schrodFormDom_embH1Dom_eq_inner hΩ hb Q₂ hQ₂ hq₂ hqM₂ hf₂ _)
  have hA := alessandrini_solutions_of_hasEqualWeakH1DtNDom hEq hsol₁ hsol₂
  have h0 : ⟪h1ValLpDom Ω (F₁ + w₁), Mop (h1ValLpDom Ω (F₂ + w₂))⟫ = 0 := by
    have h := schrodFormDom_sub_eq Ω Q₁ Q₂ (F₁ + w₁) (F₂ + w₂)
    rw [hA, sub_self, ← hMop] at h
    exact h.symm
  rw [map_add, map_add] at h0
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = h1ValLpDom Ω F₁ := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = h1ValLpDom Ω F₂ := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁e⟩ : ∃ a, a = h1ValLpDom Ω w₁ := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂e⟩ : ∃ a, a = h1ValLpDom Ω w₂ := ⟨_, rfl⟩
  rw [← ha₁, ← ha₂, ← hb₁e, ← hb₂e] at h0
  have hexp : ⟪a₁, Mop a₂⟫ = -(⟪b₁, Mop a₂⟫ + ⟪a₁, Mop b₂⟫ + ⟪b₁, Mop b₂⟫) := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right] at h0
    linarith
  have hb₁ : ‖b₁‖ ≤ C₁ * ‖ρ₁‖ := by rw [hb₁e]; exact (norm_h1ValLpDom_le w₁).trans hn₁
  have hb₂ : ‖b₂‖ ≤ C₂ * ‖ρ₂‖ := by rw [hb₂e]; exact (norm_h1ValLpDom_le w₂).trans hn₂
  have hK : ∀ X Y : Lp ℝ 2 (μDom Ω), |⟪X, Mop Y⟫| ≤ ‖Mop‖ * (‖X‖ * ‖Y‖) := fun X Y => by
    rw [← Real.norm_eq_abs]
    calc ‖⟪X, Mop Y⟫‖ ≤ ‖X‖ * ‖Mop Y‖ := norm_inner_le_norm _ _
      _ ≤ ‖X‖ * (‖Mop‖ * ‖Y‖) := mul_le_mul_of_nonneg_left (Mop.le_opNorm Y) (norm_nonneg _)
      _ = ‖Mop‖ * (‖X‖ * ‖Y‖) := by ring
  have hI := inner_potential_eq_integral Q₁ Q₂ hQ₁ hQ₂ (hf₁.of_le (by norm_num))
    (memLp_jet4_of_isBounded hb (hf₁.of_le (by norm_num))) (hf₂.of_le (by norm_num))
    (memLp_jet4_of_isBounded hb (hf₂.of_le (by norm_num)))
  rw [← hMop] at hI
  rw [← hI]
  change |⟪h1ValLpDom Ω F₁, Mop (h1ValLpDom Ω F₂)⟫| ≤ _
  rw [← ha₁, ← ha₂, hexp, abs_neg]
  have e1 := hK b₁ a₂
  have e2 := hK a₁ b₂
  have e3 := hK b₁ b₂
  have hKn := norm_nonneg Mop
  have t1 : ‖b₁‖ * ‖a₂‖ ≤ C₁ * ‖ρ₁‖ * ‖a₂‖ := mul_le_mul_of_nonneg_right hb₁ (norm_nonneg _)
  have t2 : ‖a₁‖ * ‖b₂‖ ≤ C₂ * ‖a₁‖ * ‖ρ₂‖ := by
    rw [mul_comm C₂, mul_assoc]; exact mul_le_mul_of_nonneg_left hb₂ (norm_nonneg _)
  have t3 : ‖b₁‖ * ‖b₂‖ ≤ C₁ * C₂ * ‖ρ₁‖ * ‖ρ₂‖ := by
    calc ‖b₁‖ * ‖b₂‖ ≤ (C₁ * ‖ρ₁‖) * (C₂ * ‖ρ₂‖) :=
          mul_le_mul hb₁ hb₂ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc |⟪b₁, Mop a₂⟫ + ⟪a₁, Mop b₂⟫ + ⟪b₁, Mop b₂⟫|
      ≤ |⟪b₁, Mop a₂⟫| + |⟪a₁, Mop b₂⟫| + |⟪b₁, Mop b₂⟫| := abs_add_three _ _ _
    _ ≤ ‖Mop‖ * (‖b₁‖ * ‖a₂‖) + ‖Mop‖ * (‖a₁‖ * ‖b₂‖) + ‖Mop‖ * (‖b₁‖ * ‖b₂‖) := by linarith
    _ ≤ _ := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) hKn


/-! ## Section 3: CGO pairing and the Fourier identity on a bounded domain -/

theorem norm_sq_toLp_dom {Ω : Set R3} {g : R3 → ℝ} (hg : MemLp g 2 (μDom Ω)) :
    ‖hg.toLp g‖ ^ 2 = ∫ x in Ω, g x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]; simp [sq]

theorem integrable_dom_of_bound {Ω : Set R3} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {E : Type*} [NormedAddCommGroup E] {g : R3 → E} (hg : AEStronglyMeasurable g (μDom Ω))
    {C : ℝ} (hC : ∀ x ∈ Ω, ‖g x‖ ≤ C) : Integrable g (μDom Ω) := by
  have : IsFiniteMeasure (μDom Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  refine (memLp_top_of_bound hg C ?_).integrable le_top
  filter_upwards [ae_restrict_mem hΩ] with x hx
  exact hC x hx

theorem exists_bound_closure {Ω : Set R3} (hb : Bornology.IsBounded Ω) {g : R3 → ℝ}
    (hg : Continuous g) : ∃ C, ∀ x ∈ Ω, |g x| ≤ C := by
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x (subset_closure hx)⟩

/-- A real part (or imaginary part) map: real-linear, `ℝ`-homogeneous, and `1`-Lipschitz. -/
structure IsRealPart (l : ℂ →L[ℝ] ℝ) : Prop where
  abs_le : ∀ z : ℂ, |l z| ≤ ‖z‖
  ofReal_mul : ∀ (r : ℝ) (z : ℂ), l ((r : ℂ) * z) = r * l z

theorem isRealPart_re : IsRealPart Complex.reCLM :=
  ⟨fun z => Complex.abs_re_le_norm z, fun r z => by simp⟩

theorem isRealPart_im : IsRealPart Complex.imCLM :=
  ⟨fun z => Complex.abs_im_le_norm z, fun r z => by simp⟩

theorem contDiff_realPart {l : ℂ →L[ℝ] ℝ} {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 2 (fun x => l (v x)) := l.contDiff.comp hv

/-- The residual of a real part of a complex quasimode is controlled by the complex residual on a
box containing `Ω`. -/
theorem norm_sq_schrodResid_realPart_le {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {L : ℝ} (hΩbox : Ω ⊆ boxSetND b3 L) {q : R3 → ℝ}
    (hq : Measurable q) {M : ℝ} (hqM : ∀ x ∈ Ω, |q x| ≤ M) {v : R3 → ℂ} (hv : ContDiff ℝ 2 v)
    {l : ℂ →L[ℝ] ℝ} (hl : IsRealPart l) :
    ‖(memLp_schrodResid hΩ hb hq hqM (contDiff_realPart (l := l) hv)).toLp
        (schrodResid q fun x => l (v x))‖ ^ 2 ≤
      ∫ x in boxSetND b3 L, ‖Δ v x - Ω.indicator (fun y => (q y : ℂ)) x * v x‖ ^ 2 := by
  have hM : 0 ≤ M ∨ Ω = ∅ := by
    rcases Ω.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hqM x hx))
  have hΔ : Continuous (Δ v) := by
    rw [funext (laplacian_eq_sum_dirDeriv2 b3 v)]
    exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hv
  set qt : R3 → ℂ := Ω.indicator (fun y => (q y : ℂ))
  have hqt_meas : Measurable qt := (Complex.measurable_ofReal.comp hq).indicator hΩ
  have hqt_le : ∀ x, ‖qt x‖ ≤ max M 0 := fun x => by
    by_cases hx : x ∈ Ω
    · simp only [qt, Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
      exact (hqM x hx).trans (le_max_left _ _)
    · simp [qt, Set.indicator_of_notMem hx]
  have hR_meas : Measurable (fun x => ‖Δ v x - qt x * v x‖ ^ 2) :=
    (hΔ.measurable.sub (hqt_meas.mul hv.continuous.measurable)).norm.pow_const 2
  have hR_box : IntegrableOn (fun x => ‖Δ v x - qt x * v x‖ ^ 2) (boxSetND b3 L) volume := by
    have hD : Continuous (fun x => 2 * (‖Δ v x‖ ^ 2 + (max M 0) ^ 2 * ‖v x‖ ^ 2)) :=
      continuous_const.mul ((hΔ.norm.pow 2).add (continuous_const.mul (hv.continuous.norm.pow 2)))
    refine (integrableOn_boxSetND_of_continuous b3 L hD).mono'
      hR_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖Δ v x - qt x * v x‖ ≤ ‖Δ v x‖ + max M 0 * ‖v x‖ := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hqt_le x) (norm_nonneg _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖Δ v x‖ - max M 0 * ‖v x‖)]
  rw [norm_sq_toLp_dom]
  have hpt : ∀ x ∈ Ω, schrodResid q (fun y => l (v y)) x ^ 2 ≤ ‖Δ v x - qt x * v x‖ ^ 2 := by
    intro x hx
    have hlap : Δ (fun y => l (v y)) x = l (Δ v x) :=
      (hv.contDiffAt).laplacian_CLM_comp_left (l := l)
    have hrep : schrodResid q (fun y => l (v y)) x = -l (Δ v x - qt x * v x) := by
      unfold schrodResid
      rw [hlap, map_sub, ← hl.ofReal_mul]
      simp only [qt, Set.indicator_of_mem hx]; ring
    rw [hrep, neg_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hl.abs_le _) 2
  calc ∫ x in Ω, schrodResid q (fun y => l (v y)) x ^ 2
      ≤ ∫ x in Ω, ‖Δ v x - qt x * v x‖ ^ 2 :=
        setIntegral_mono_on
          (memLp_schrodResid hΩ hb hq hqM (contDiff_realPart (l := l) hv)).integrable_sq
          (hR_box.mono_set hΩbox) hΩ hpt
    _ ≤ ∫ x in boxSetND b3 L, ‖Δ v x - qt x * v x‖ ^ 2 :=
        setIntegral_mono_set hR_box (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall hΩbox)

theorem norm_sq_val_realPart_le {Ω : Set R3} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) {l : ℂ →L[ℝ] ℝ} (hl : IsRealPart l) :
    ‖h1ValLpDom Ω (embH1Dom (fun x => l (v x)) ((contDiff_realPart (l := l) hv).of_le
        (by norm_num)) (memLp_jet4_of_isBounded hb ((contDiff_realPart (l := l) hv).of_le
          (by norm_num))))‖ ^ 2 ≤ ∫ x in Ω, ‖v x‖ ^ 2 := by
  change h1ValNormSqDom Ω _ ≤ _
  rw [h1ValNormSqDom_embH1Dom]
  obtain ⟨C, hC⟩ := exists_bound_closure hb (hv.continuous.norm.pow 2)
  have hI : Integrable (fun x => ‖v x‖ ^ 2) (μDom Ω) :=
    integrable_dom_of_bound hΩ hb (hv.continuous.norm.pow 2).aestronglyMeasurable
      (fun x hx => by rw [Real.norm_eq_abs]; exact hC x hx)
  obtain ⟨C', hC'⟩ := exists_bound_closure hb ((contDiff_realPart (l := l) hv).continuous.pow 2)
  have hI' : Integrable (fun x => (l (v x)) ^ 2) (μDom Ω) :=
    integrable_dom_of_bound hΩ hb
      ((contDiff_realPart (l := l) hv).continuous.pow 2).aestronglyMeasurable
      (fun x hx => by rw [Real.norm_eq_abs]; exact hC' x hx)
  refine integral_mono hI' hI fun x => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hl.abs_le _) 2

theorem le_of_sq_le_sq' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) (ha : 0 ≤ a) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb (by norm_num)).mp h

/-- **CGO pairing estimate.** Under equal weak DtN maps, for complex smooth `v₁, v₂` with box
residuals `≤ r_j²` and `L²(Ω)` masses `≤ S_j²`,
`‖∫_Ω (q₁ - q₂) v₁ v₂‖ ≤ 4 K (C₁ r₁ S₂ + C₂ S₁ r₂ + C₁ C₂ r₁ r₂)`. -/
theorem norm_integral_pair_le {Ω : Set R3} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {L : ℝ} (hΩbox : Ω ⊆ boxSetND b3 L) {Q₁ Q₂ : Lp ℝ ∞ (μDom Ω)} {q₁ q₂ : R3 → ℝ}
    (hQ₁ : Q₁ =ᵐ[μDom Ω] q₁) (hQ₂ : Q₂ =ᵐ[μDom Ω] q₂) (hq₁ : Measurable q₁)
    (hq₂ : Measurable q₂) {M : ℝ} (hqM₁ : ∀ x ∈ Ω, |q₁ x| ≤ M) (hqM₂ : ∀ x ∈ Ω, |q₂ x| ≤ M)
    (hB₁ : SchrodWellPosedDom hΩ Q₁) (hB₂ : SchrodWellPosedDom hΩ Q₂)
    (hEq : HasEqualWeakH1DtNDom hB₁ hB₂) :
    ∃ K C₁ C₂ : ℝ, 0 ≤ K ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (v₁ v₂ : R3 → ℂ), ContDiff ℝ 2 v₁ →
      ContDiff ℝ 2 v₂ → ∀ r₁ r₂ S₁ S₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ S₁ → 0 ≤ S₂ →
      ∫ x in boxSetND b3 L, ‖Δ v₁ x - Ω.indicator (fun y => (q₁ y : ℂ)) x * v₁ x‖ ^ 2 ≤ r₁ ^ 2 →
      ∫ x in boxSetND b3 L, ‖Δ v₂ x - Ω.indicator (fun y => (q₂ y : ℂ)) x * v₂ x‖ ^ 2 ≤ r₂ ^ 2 →
      ∫ x in Ω, ‖v₁ x‖ ^ 2 ≤ S₁ ^ 2 → ∫ x in Ω, ‖v₂ x‖ ^ 2 ≤ S₂ ^ 2 →
      ‖∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) * (v₁ x * v₂ x)‖ ≤
        4 * K * (C₁ * r₁ * S₂ + C₂ * S₁ * r₂ + C₁ * C₂ * r₁ * r₂) := by
  obtain ⟨K, C₁, C₂, hK, hC₁, hC₂, hest⟩ :=
    alessandrini_estimate_schrod hΩ hb hQ₁ hQ₂ hq₁ hq₂ hqM₁ hqM₂ hB₁ hB₂ hEq
  refine ⟨K, C₁, C₂, hK, hC₁, hC₂, fun v₁ v₂ hv₁ hv₂ r₁ r₂ S₁ S₂ hr₁ hr₂ hS₁ hS₂ hR₁ hR₂ hV₁ hV₂
    => ?_⟩
  set B := K * (C₁ * r₁ * S₂ + C₂ * S₁ * r₂ + C₁ * C₂ * r₁ * r₂)
  have hpair : ∀ (l₁ l₂ : ℂ →L[ℝ] ℝ), IsRealPart l₁ → IsRealPart l₂ →
      |∫ x in Ω, (q₁ x - q₂ x) * l₁ (v₁ x) * l₂ (v₂ x)| ≤ B := fun l₁ l₂ hl₁ hl₂ => by
    refine (hest _ _ (contDiff_realPart (l := l₁) hv₁) (contDiff_realPart (l := l₂) hv₂)).trans ?_
    have e1 := le_of_sq_le_sq' hr₁ ((norm_sq_schrodResid_realPart_le hΩ hb hΩbox hq₁ hqM₁ hv₁
      hl₁).trans hR₁) (norm_nonneg _)
    have e2 := le_of_sq_le_sq' hr₂ ((norm_sq_schrodResid_realPart_le hΩ hb hΩbox hq₂ hqM₂ hv₂
      hl₂).trans hR₂) (norm_nonneg _)
    have f1 := le_of_sq_le_sq' hS₁ ((norm_sq_val_realPart_le hΩ hb hv₁ hl₁).trans hV₁)
      (norm_nonneg _)
    have f2 := le_of_sq_le_sq' hS₂ ((norm_sq_val_realPart_le hΩ hb hv₂ hl₂).trans hV₂)
      (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ hK
    gcongr
  -- integrability of the four real products
  have hint : ∀ (l₁ l₂ : ℂ →L[ℝ] ℝ),
      Integrable (fun x => (q₁ x - q₂ x) * l₁ (v₁ x) * l₂ (v₂ x)) (μDom Ω) := fun l₁ l₂ => by
    obtain ⟨A₁, hA₁⟩ := exists_bound_closure hb (contDiff_realPart (l := l₁) hv₁).continuous
    obtain ⟨A₂, hA₂⟩ := exists_bound_closure hb (contDiff_realPart (l := l₂) hv₂).continuous
    refine integrable_dom_of_bound hΩ hb (C := (M + M) * A₁ * A₂)
      (((hq₁.sub hq₂).mul (contDiff_realPart (l := l₁) hv₁).continuous.measurable).mul
        (contDiff_realPart (l := l₂) hv₂).continuous.measurable).aestronglyMeasurable
      fun x hx => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hd : |q₁ x - q₂ x| ≤ M + M := (abs_sub _ _).trans (add_le_add (hqM₁ x hx) (hqM₂ x hx))
    exact mul_le_mul (mul_le_mul hd (hA₁ x hx) (abs_nonneg _)
      ((abs_nonneg _).trans hd)) (hA₂ x hx) (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans hd) ((abs_nonneg _).trans (hA₁ x hx)))
  have hgint : Integrable (fun x => ((q₁ x - q₂ x : ℝ) : ℂ) * (v₁ x * v₂ x)) (μDom Ω) := by
    obtain ⟨A₁, hA₁⟩ := exists_bound_closure hb hv₁.continuous.norm
    obtain ⟨A₂, hA₂⟩ := exists_bound_closure hb hv₂.continuous.norm
    refine integrable_dom_of_bound hΩ hb (C := (M + M) * (A₁ * A₂))
      ((Complex.measurable_ofReal.comp (hq₁.sub hq₂)).mul
        (hv₁.continuous.mul hv₂.continuous).measurable).aestronglyMeasurable fun x hx => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hd : |q₁ x - q₂ x| ≤ M + M := (abs_sub _ _).trans (add_le_add (hqM₁ x hx) (hqM₂ x hx))
    have h1 := hA₁ x hx; have h2 := hA₂ x hx
    rw [abs_of_nonneg (norm_nonneg _)] at h1 h2
    exact mul_le_mul hd (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
      (by positivity) ((abs_nonneg _).trans hd)
  have hre : (∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) * (v₁ x * v₂ x)).re =
      (∫ x in Ω, (q₁ x - q₂ x) * Complex.reCLM (v₁ x) * Complex.reCLM (v₂ x)) -
        ∫ x in Ω, (q₁ x - q₂ x) * Complex.imCLM (v₁ x) * Complex.imCLM (v₂ x) := by
    have h0 : (∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) * (v₁ x * v₂ x)).re =
        ∫ x in Ω, (((q₁ x - q₂ x : ℝ) : ℂ) * (v₁ x * v₂ x)).re := (integral_re hgint).symm
    rw [h0, ← integral_sub (hint _ _) (hint _ _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  have him : (∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) * (v₁ x * v₂ x)).im =
      (∫ x in Ω, (q₁ x - q₂ x) * Complex.reCLM (v₁ x) * Complex.imCLM (v₂ x)) +
        ∫ x in Ω, (q₁ x - q₂ x) * Complex.imCLM (v₁ x) * Complex.reCLM (v₂ x) := by
    have h0 : (∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) * (v₁ x * v₂ x)).im =
        ∫ x in Ω, (((q₁ x - q₂ x : ℝ) : ℂ) * (v₁ x * v₂ x)).im := (integral_im hgint).symm
    rw [h0, ← integral_add (hint _ _) (hint _ _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  have p1 := hpair _ _ isRealPart_re isRealPart_re
  have p2 := hpair _ _ isRealPart_im isRealPart_im
  have p3 := hpair _ _ isRealPart_re isRealPart_im
  have p4 := hpair _ _ isRealPart_im isRealPart_re
  calc ‖∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) * (v₁ x * v₂ x)‖
      ≤ |(∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) * (v₁ x * v₂ x)).re| +
          |(∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) * (v₁ x * v₂ x)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (B + B) + (B + B) := by
        rw [hre, him]
        exact add_le_add ((abs_sub _ _).trans (add_le_add p1 p2))
          ((abs_add_le _ _).trans (add_le_add p3 p4))
    _ = 4 * K * (C₁ * r₁ * S₂ + C₂ * S₁ * r₂ + C₁ * C₂ * r₁ * r₂) := by ring

theorem integral_norm_sq_box_mono {Ω : Set R3} (_hΩ : MeasurableSet Ω) {L : ℝ}
    (hΩbox : Ω ⊆ boxSetND b3 L) {ψ : R3 → ℂ} (hψ : Continuous ψ) :
    ∫ x in Ω, ‖ψ x‖ ^ 2 ≤ ∫ x in boxSetND b3 L, ‖ψ x‖ ^ 2 :=
  setIntegral_mono_set (integrableOn_boxSetND_of_continuous b3 L (hψ.norm.pow 2))
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hΩbox)

/-- `L²(Ω)` mass of a finite-Fourier CGO wave. -/
theorem integral_norm_sq_cgoFinWave_le {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {L : ℝ} (hL : 0 < L) (hΩbox : Ω ⊆ boxSetND b3 L) (ξ : R3)
    {s : ℝ} (hs : 0 < s) {σ : ℝ} (hσ : σ ^ 2 = 1) (F : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) {Ψ : ℝ}
    (hψ : ∫ x in boxSetND b3 L, ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2 ≤ Ψ) :
    ∫ x in Ω, ‖cgoFinWave3D ξ s (2 * L) σ F c x‖ ^ 2 ≤
      Real.exp (Real.sqrt 3 * L * cgoBetaND ξ s) * (2 * ((volume Ω).toReal + Ψ)) := by
  set E := Real.exp (Real.sqrt 3 * L * cgoBetaND ξ s)
  have hψc : Continuous (cgoFinRem3D ξ (2 * L) F c) :=
    (contDiff_cgoFinRem3D ξ (2 * L) F c).continuous
  have hvc : Continuous (cgoFinWave3D ξ s (2 * L) σ F c) :=
    (contDiff_cgoFinWave3D ξ s (2 * L) σ F c).continuous
  obtain ⟨A, hA⟩ := exists_bound_closure hb (hvc.norm.pow 2)
  have hI : Integrable (fun x => ‖cgoFinWave3D ξ s (2 * L) σ F c x‖ ^ 2) (μDom Ω) :=
    integrable_dom_of_bound hΩ hb (hvc.norm.pow 2).aestronglyMeasurable
      (fun x hx => by rw [Real.norm_eq_abs]; exact hA x hx)
  obtain ⟨A', hA'⟩ := exists_bound_closure hb (hψc.norm.pow 2)
  have hIψ : Integrable (fun x => ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) (μDom Ω) :=
    integrable_dom_of_bound hΩ hb (hψc.norm.pow 2).aestronglyMeasurable
      (fun x hx => by rw [Real.norm_eq_abs]; exact hA' x hx)
  have hfin : volume Ω < ⊤ := hb.measure_lt_top
  have : IsFiniteMeasure (μDom Ω) := isFiniteMeasure_restrict.mpr hfin.ne
  have hIb : Integrable (fun x => E * (2 * (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2))) (μDom Ω) :=
    (((integrable_const (1 : ℝ)).add hIψ).const_mul 2).const_mul E
  have hpt : ∀ x ∈ Ω, ‖cgoFinWave3D ξ s (2 * L) σ F c x‖ ^ 2 ≤
      E * (2 * (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2)) := fun x hx => by
    have hw := norm_cgoSignedPlaneWave_le_on_box ξ hs hL σ hσ (hΩbox hx)
    have hw2 : ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2 ≤ E := by
      calc ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2
          ≤ (Real.exp ((Real.sqrt 3 / 2) * L * cgoBetaND ξ s)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hw 2
        _ = E := by rw [← Real.exp_nat_mul]; congr 1; ring
    unfold cgoFinWave3D
    rw [norm_mul, mul_pow]
    have h1 : ‖1 + cgoFinRem3D ξ (2 * L) F c x‖ ^ 2 ≤ 2 * (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) :=
      by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (1 : ℂ) (cgoFinRem3D ξ (2 * L) F c x)) 2
      rw [norm_one] at this
      nlinarith [sq_nonneg (1 - ‖cgoFinRem3D ξ (2 * L) F c x‖)]
    exact mul_le_mul hw2 h1 (sq_nonneg _) (Real.exp_pos _).le
  calc ∫ x in Ω, ‖cgoFinWave3D ξ s (2 * L) σ F c x‖ ^ 2
      ≤ ∫ x in Ω, E * (2 * (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2)) :=
        setIntegral_mono_on hI hIb hΩ hpt
    _ = E * (2 * ((volume Ω).toReal + ∫ x in Ω, ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2)) := by
        rw [integral_const_mul, integral_const_mul, integral_add (integrable_const _) hIψ]
        simp [Measure.real, Measure.restrict_apply MeasurableSet.univ]
    _ ≤ E * (2 * ((volume Ω).toReal + Ψ)) := by
        gcongr
        exact (integral_norm_sq_box_mono hΩ hΩbox hψc).trans hψ

theorem norm_integral_psi_le {Ω : Set R3} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {L : ℝ} (hΩbox : Ω ⊆ boxSetND b3 L) {D : R3 → ℝ} (_hD : Measurable D) {M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hDM : ∀ x ∈ Ω, |D x| ≤ M₂) {e : R3 → ℂ} (_he : Continuous e)
    (he1 : ∀ x, ‖e x‖ = 1) {ψ₁ ψ₂ : R3 → ℂ} (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂)
    {Ψ : ℝ} (h₁ : ∫ x in boxSetND b3 L, ‖ψ₁ x‖ ^ 2 ≤ Ψ)
    (h₂ : ∫ x in boxSetND b3 L, ‖ψ₂ x‖ ^ 2 ≤ Ψ) {δ : ℝ} (hδ : 0 < δ) :
    ‖∫ x in Ω, (D x : ℂ) * (e x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x))‖ ≤
      M₂ * (δ * (volume Ω).toReal + Ψ / δ + Ψ) := by
  have : IsFiniteMeasure (μDom Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hI : ∀ {ψ : R3 → ℂ}, Continuous ψ → Integrable (fun x => ‖ψ x‖ ^ 2) (μDom Ω) :=
    fun {ψ} hψ => by
      obtain ⟨A, hA⟩ := exists_bound_closure hb (hψ.norm.pow 2)
      exact integrable_dom_of_bound hΩ hb (hψ.norm.pow 2).aestronglyMeasurable
        (fun x hx => by rw [Real.norm_eq_abs]; exact hA x hx)
  set k := 1 / (2 * δ) + 1 / 2
  have hg : Integrable (fun x => M₂ * (δ + (‖ψ₁ x‖ ^ 2 + ‖ψ₂ x‖ ^ 2) * k)) (μDom Ω) :=
    ((integrable_const δ).add (((hI hψ₁).add (hI hψ₂)).mul_const k)).const_mul M₂
  have hpt : ∀ x ∈ Ω, ‖(D x : ℂ) * (e x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x))‖ ≤
      M₂ * (δ + (‖ψ₁ x‖ ^ 2 + ‖ψ₂ x‖ ^ 2) * k) := fun x hx => by
    rw [norm_mul, norm_mul, he1, one_mul, Complex.norm_real, Real.norm_eq_abs]
    set a := ‖ψ₁ x‖
    set b := ‖ψ₂ x‖
    have hab : ‖ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x‖ ≤ a + b + a * b := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]; exact add_le_add (norm_add_le _ _) le_rfl
    have hsq : ∀ t : ℝ, t ≤ δ / 2 + t ^ 2 / (2 * δ) := fun t => by
      have h0 : 0 ≤ (t - δ) ^ 2 / (2 * δ) := by positivity
      have h1 : (t - δ) ^ 2 / (2 * δ) = t ^ 2 / (2 * δ) - t + δ / 2 := by field_simp; ring
      linarith
    have hk : a + b + a * b ≤ δ + (a ^ 2 + b ^ 2) * k := by
      have e1 := hsq a; have e2 := hsq b
      have e3 : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
      have e4 : (a ^ 2 + b ^ 2) * k = a ^ 2 / (2 * δ) + b ^ 2 / (2 * δ) + (a ^ 2 + b ^ 2) / 2 := by
        simp only [k]; ring
      linarith
    exact mul_le_mul (hDM x hx) (hab.trans hk) (norm_nonneg _) hM₂
  calc ‖∫ x in Ω, (D x : ℂ) * (e x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x))‖
      ≤ ∫ x in Ω, M₂ * (δ + (‖ψ₁ x‖ ^ 2 + ‖ψ₂ x‖ ^ 2) * k) :=
        norm_integral_le_of_norm_le hg ((ae_restrict_iff' hΩ).mpr (Eventually.of_forall hpt))
    _ = M₂ * (δ * (volume Ω).toReal +
          ((∫ x in Ω, ‖ψ₁ x‖ ^ 2) + ∫ x in Ω, ‖ψ₂ x‖ ^ 2) * k) := by
        have hI12 : Integrable (fun x => (‖ψ₁ x‖ ^ 2 + ‖ψ₂ x‖ ^ 2) * k) (μDom Ω) :=
          ((hI hψ₁).add (hI hψ₂)).mul_const k
        have hI1 : Integrable (fun x => ‖ψ₁ x‖ ^ 2 + ‖ψ₂ x‖ ^ 2) (μDom Ω) := (hI hψ₁).add (hI hψ₂)
        rw [integral_const_mul]
        congr 1
        change ∫ x, (δ + (‖ψ₁ x‖ ^ 2 + ‖ψ₂ x‖ ^ 2) * k) ∂(μDom Ω) = _
        rw [integral_add (integrable_const δ) hI12, integral_mul_const]
        change _ + (∫ x, (‖ψ₁ x‖ ^ 2 + ‖ψ₂ x‖ ^ 2) ∂(μDom Ω)) * k = _
        rw [integral_add (hI hψ₁) (hI hψ₂)]
        simp [Measure.real, mul_comm, μDom]
    _ ≤ M₂ * (δ * (volume Ω).toReal + (Ψ + Ψ) * k) := by
        gcongr
        · exact (integral_norm_sq_box_mono hΩ hΩbox hψ₁).trans h₁
        · exact (integral_norm_sq_box_mono hΩ hΩbox hψ₂).trans h₂
    _ = M₂ * (δ * (volume Ω).toReal + Ψ / δ + Ψ) := by
        simp only [k]; field_simp; ring

theorem continuous_fourierPhase (ξ : R3) :
    Continuous (fun x : R3 => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))

theorem norm_fourierPhase (ξ x : R3) : ‖Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem tendsto_cgoRemRatio {L M : ℝ} :
    Tendsto (fun s : ℝ => L * M / (Real.pi * s - L * M)) atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => Real.pi * s - L * M) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-(L * M))
      (tendsto_id.const_mul_atTop Real.pi_pos)
  exact tendsto_const_nhds.div_atTop h

/-- **Rung 2b on any bounded domain.** Equal weak DtN maps of two well-posed Schrödinger
forms on a bounded measurable `Ω ⊆ closedBall 0 R` make the Fourier transform of
`1_Ω (q₁ - q₂)` vanish at every frequency. -/
theorem integral_exp_eq_zero_of_hasEqualWeakH1DtNDom {Ω : Set R3} (hΩ : MeasurableSet Ω)
    {R L : ℝ} (hR : 0 < R) (hΩsub : Ω ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    {Q₁ Q₂ : Lp ℝ ∞ (μDom Ω)} {q₁ q₂ : R3 → ℝ}
    (hQ₁ : Q₁ =ᵐ[μDom Ω] q₁) (hQ₂ : Q₂ =ᵐ[μDom Ω] q₂) (hq₁ : Measurable q₁)
    (hq₂ : Measurable q₂) {M : ℝ} (hM : 0 ≤ M) (hqM₁ : ∀ x ∈ Ω, |q₁ x| ≤ M)
    (hqM₂ : ∀ x ∈ Ω, |q₂ x| ≤ M)
    (hB₁ : SchrodWellPosedDom hΩ Q₁) (hB₂ : SchrodWellPosedDom hΩ Q₂)
    (hEq : HasEqualWeakH1DtNDom hB₁ hB₂) (ξ : R3) :
    ∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) = 0 := by
  have hL : 0 < L := by linarith
  have hb : Bornology.IsBounded Ω := Metric.isBounded_closedBall.subset hΩsub
  have hΩbox : Ω ⊆ boxSetND b3 L := fun x hx => closedBall_subset_boxSetND hRL b3 (hΩsub hx)
  obtain ⟨K, C₁, C₂, hK, hC₁, hC₂, hpair⟩ :=
    norm_integral_pair_le hΩ hb hΩbox hQ₁ hQ₂ hq₁ hq₂ hqM₁ hqM₂ hB₁ hB₂ hEq
  set V := (volume Ω).toReal
  set e : R3 → ℂ := fun x => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))
  set I := ‖∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) * e x‖
  have hqt_meas : ∀ {q : R3 → ℝ}, Measurable q →
      Measurable (Ω.indicator (fun y => (q y : ℂ))) := fun hq =>
    (Complex.measurable_ofReal.comp hq).indicator hΩ
  have hqt_le : ∀ {q : R3 → ℝ}, (∀ x ∈ Ω, |q x| ≤ M) →
      ∀ x, ‖Ω.indicator (fun y => (q y : ℂ)) x‖ ≤ M := fun hqM x => by
    by_cases hx : x ∈ Ω
    · simp only [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]; exact hqM x hx
    · simp [Set.indicator_of_notMem hx, hM]
  have hqt_out : ∀ (q : R3 → ℝ) (x : R3), x ∉ Ω → Ω.indicator (fun y => (q y : ℂ)) x = 0 :=
    fun _ _ hx => Set.indicator_of_notMem hx _
  have hD : ∀ x ∈ Ω, |q₁ x - q₂ x| ≤ M + M := fun x hx =>
    (abs_sub _ _).trans (add_le_add (hqM₁ x hx) (hqM₂ x hx))
  let ρf : ℝ → ℝ := fun s => L * M / (Real.pi * s - L * M)
  let A : ℝ → ℝ := fun s =>
    (M + M) * ((ρf s + s⁻¹) * V + (2 * L) ^ 3 * ρf s + (2 * L) ^ 3 * ρf s ^ 2)
  have hstep : ∀ s : ℝ, 0 < s → L * M / Real.pi < s → I ≤ A s := by
    intro s hs hs_big
    have hden : 0 < Real.pi * s - L * M := by
      have h1 := (div_lt_iff₀ Real.pi_pos).mp hs_big; linarith
    have hρ : 0 ≤ ρf s := div_nonneg (mul_nonneg hL.le hM) hden.le
    set Ψ := (2 * L) ^ 3 * ρf s ^ 2
    set E := Real.exp (Real.sqrt 3 * L * cgoBetaND ξ s)
    set S := Real.sqrt (E * (2 * (V + Ψ)))
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    have hSsq : S ^ 2 = E * (2 * (V + Ψ)) := Real.sq_sqrt (by positivity)
    set δ := ρf s + s⁻¹
    have hδ : 0 < δ := add_pos_of_nonneg_of_pos hρ (inv_pos.mpr hs)
    have hbound : ∀ ε : ℝ, 0 < ε → I ≤ 4 * K * (C₁ * Real.sqrt ε * S + C₂ * S * Real.sqrt ε +
        C₁ * C₂ * Real.sqrt ε * Real.sqrt ε) + A s := by
      intro ε hε
      obtain ⟨F₁, c₁, hR₁, hψ₁, -⟩ := cgo_fin_quasimode_exists_pot_3D hΩ hR hΩsub hRL hM
        (hqt_meas hq₁) (hqt_le hqM₁) (hqt_out q₁) ξ hs hs_big 1 (by norm_num) hε
      obtain ⟨F₂, c₂, hR₂, hψ₂, -⟩ := cgo_fin_quasimode_exists_pot_3D hΩ hR hΩsub hRL hM
        (hqt_meas hq₂) (hqt_le hqM₂) (hqt_out q₂) ξ hs hs_big (-1) (by norm_num) hε
      have hv₁ : ContDiff ℝ 2 (cgoFinWave3D ξ s (2 * L) 1 F₁ c₁) :=
        (contDiff_cgoFinWave3D ξ s (2 * L) 1 F₁ c₁).of_le (by simp)
      have hv₂ : ContDiff ℝ 2 (cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂) :=
        (contDiff_cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂).of_le (by simp)
      have hψ₁c : Continuous (cgoFinRem3D ξ (2 * L) F₁ c₁) :=
        (contDiff_cgoFinRem3D ξ (2 * L) F₁ c₁).continuous
      have hψ₂c : Continuous (cgoFinRem3D ξ (2 * L) F₂ c₂) :=
        (contDiff_cgoFinRem3D ξ (2 * L) F₂ c₂).continuous
      have hm₁ := integral_norm_sq_cgoFinWave_le hΩ hb hL hΩbox ξ hs (σ := 1) (by norm_num)
        F₁ c₁ hψ₁
      have hm₂ := integral_norm_sq_cgoFinWave_le hΩ hb hL hΩbox ξ hs (σ := -1) (by norm_num)
        F₂ c₂
        hψ₂
      rw [← hSsq] at hm₁ hm₂
      have hP := hpair _ _ hv₁ hv₂ (Real.sqrt ε) (Real.sqrt ε) S S (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _) hS hS (by rw [Real.sq_sqrt hε.le]; exact hR₁)
        (by rw [Real.sq_sqrt hε.le]; exact hR₂) hm₁ hm₂
      have hpsi := norm_integral_psi_le hΩ hb hΩbox (hq₁.sub hq₂) (by positivity : 0 ≤ M + M)
        hD (continuous_fourierPhase ξ) (norm_fourierPhase ξ) hψ₁c hψ₂c hψ₁ hψ₂ hδ
      have hprod : ∀ x, cgoFinWave3D ξ s (2 * L) 1 F₁ c₁ x * cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂ x
          = e x + e x * (cgoFinRem3D ξ (2 * L) F₁ c₁ x + cgoFinRem3D ξ (2 * L) F₂ c₂ x +
            cgoFinRem3D ξ (2 * L) F₁ c₁ x * cgoFinRem3D ξ (2 * L) F₂ c₂ x) := fun x => by
        have h := cgoPlaneWaveND_signed_mul ξ s x
        simp only [cgoFinWave3D, e]
        rw [← h]; ring
      have hint1 : Integrable (fun x => ((q₁ x - q₂ x : ℝ) : ℂ) *
          (cgoFinWave3D ξ s (2 * L) 1 F₁ c₁ x * cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂ x))
          (μDom Ω) := by
        obtain ⟨A₀, hA₀⟩ := exists_bound_closure hb (hv₁.continuous.mul hv₂.continuous).norm
        refine integrable_dom_of_bound hΩ hb (C := (M + M) * A₀)
          ((Complex.measurable_ofReal.comp (hq₁.sub hq₂)).mul
            (hv₁.continuous.mul hv₂.continuous).measurable).aestronglyMeasurable
          fun x hx => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 := hA₀ x hx
        rw [abs_of_nonneg (norm_nonneg _)] at h2
        exact mul_le_mul (hD x hx) h2 (norm_nonneg _) (by positivity)
      have hint2 : Integrable (fun x => ((q₁ x - q₂ x : ℝ) : ℂ) *
          (e x * (cgoFinRem3D ξ (2 * L) F₁ c₁ x + cgoFinRem3D ξ (2 * L) F₂ c₂ x +
            cgoFinRem3D ξ (2 * L) F₁ c₁ x * cgoFinRem3D ξ (2 * L) F₂ c₂ x))) (μDom Ω) := by
        have hc : Continuous (fun x => e x * (cgoFinRem3D ξ (2 * L) F₁ c₁ x +
            cgoFinRem3D ξ (2 * L) F₂ c₂ x +
            cgoFinRem3D ξ (2 * L) F₁ c₁ x * cgoFinRem3D ξ (2 * L) F₂ c₂ x)) :=
          (continuous_fourierPhase ξ).mul ((hψ₁c.add hψ₂c).add (hψ₁c.mul hψ₂c))
        obtain ⟨A₀, hA₀⟩ := exists_bound_closure hb hc.norm
        refine integrable_dom_of_bound hΩ hb (C := (M + M) * A₀)
          ((Complex.measurable_ofReal.comp (hq₁.sub hq₂)).mul hc.measurable).aestronglyMeasurable
          fun x hx => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h2 := hA₀ x hx
        rw [abs_of_nonneg (norm_nonneg _)] at h2
        exact mul_le_mul (hD x hx) h2 (norm_nonneg _) (by positivity)
      have hsplit : ∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) * e x =
          (∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) *
            (cgoFinWave3D ξ s (2 * L) 1 F₁ c₁ x * cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂ x)) -
          ∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) *
            (e x * (cgoFinRem3D ξ (2 * L) F₁ c₁ x + cgoFinRem3D ξ (2 * L) F₂ c₂ x +
              cgoFinRem3D ξ (2 * L) F₁ c₁ x * cgoFinRem3D ξ (2 * L) F₂ c₂ x)) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hprod]; ring
      have hΨδ : Ψ / δ ≤ (2 * L) ^ 3 * ρf s := by
        rw [div_le_iff₀ hδ]
        have : ρf s ^ 2 ≤ ρf s * δ := by
          simp only [δ]; nlinarith [inv_pos.mpr hs]
        calc Ψ = (2 * L) ^ 3 * ρf s ^ 2 := rfl
          _ ≤ (2 * L) ^ 3 * (ρf s * δ) := by gcongr
          _ = (2 * L) ^ 3 * ρf s * δ := by ring
      calc I = ‖(∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) *
            (cgoFinWave3D ξ s (2 * L) 1 F₁ c₁ x * cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂ x)) -
          ∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) *
            (e x * (cgoFinRem3D ξ (2 * L) F₁ c₁ x + cgoFinRem3D ξ (2 * L) F₂ c₂ x +
              cgoFinRem3D ξ (2 * L) F₁ c₁ x * cgoFinRem3D ξ (2 * L) F₂ c₂ x))‖ := by
            simp only [I]; rw [hsplit]
        _ ≤ _ := norm_sub_le _ _
        _ ≤ 4 * K * (C₁ * Real.sqrt ε * S + C₂ * S * Real.sqrt ε +
              C₁ * C₂ * Real.sqrt ε * Real.sqrt ε) + A s := by
            refine add_le_add hP (hpsi.trans ?_)
            simp only [A]
            have hMM : 0 ≤ M + M := by positivity
            refine mul_le_mul_of_nonneg_left ?_ hMM
            linarith
    have hcont : Continuous (fun ε : ℝ => 4 * K * (C₁ * Real.sqrt ε * S + C₂ * S * Real.sqrt ε +
        C₁ * C₂ * Real.sqrt ε * Real.sqrt ε) + A s) := by fun_prop
    have htend := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [Real.sqrt_zero, mul_zero, zero_mul, add_zero, zero_add] at htend
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)
  have hA : Tendsto A atTop (𝓝 0) := by
    have hρ := tendsto_cgoRemRatio (L := L) (M := M)
    have h := ((((hρ.add tendsto_inv_atTop_zero).mul_const V).add
      (hρ.const_mul ((2 * L) ^ 3))).add ((hρ.pow 2).const_mul ((2 * L) ^ 3))).const_mul (M + M)
    simpa using h
  have hI0 : I ≤ 0 := ge_of_tendsto hA ((eventually_gt_atTop (max (L * M / Real.pi) 0)).mono
    fun s hs => hstep s ((le_max_right _ _).trans_lt hs) ((le_max_left _ _).trans_lt hs))
  exact norm_le_zero_iff.mp hI0

/-! ## Section 4: The glued domain `G` and `AlessandriniFourierOnGlued` -/

section Glued

open MathlibExt.Analysis.Scattering.GluedDomainFullDataCalderon3D
open MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCalderon3D

variable {L ρ : ℝ} {c : R3}

theorem memLp_real_of_gluedRegular {r : R3 → ℝ} (h : GluedRegular L ρ c r) :
    MemLp r ⊤ (μDom (gluedDomain L ρ c)) := by
  obtain ⟨M, hM⟩ := h.bounded
  refine memLp_top_of_bound h.measurable.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem (measurableSet_gluedDomain L ρ c)] with x hx
  rw [Real.norm_eq_abs]; exact hM x hx

/-- The real `L^∞(G)` class of a regular glued potential (the Schrödinger potential of
`AH94`'s `schrodFormDom`). -/
noncomputable def toLInfReal {r : R3 → ℝ} (h : GluedRegular L ρ c r) :
    Lp ℝ ∞ (μDom (gluedDomain L ρ c)) :=
  (memLp_real_of_gluedRegular h).toLp r

/-- Well-posedness of the Dirichlet problem for `Δ - r` on `G` (`0` is not a Dirichlet
eigenvalue), the `AH94` form of `fullWP`. -/
def GluedSchrodWP (r : R3 → ℝ) : Prop :=
  ∃ h : GluedRegular L ρ c r, SchrodWellPosedDom (measurableSet_gluedDomain L ρ c) (toLInfReal h)

/-- The weak full Cauchy data on `G`: the graph of the weak DtN pairing of `Δ - r`, the `AH94`
form of `fullData`. -/
def gluedSchrodData (r : R3 → ℝ) :
    Set (H1Dom (gluedDomain L ρ c) × H1Dom (gluedDomain L ρ c) × ℝ) :=
  {p | ∃ hW : GluedSchrodWP (L := L) (ρ := ρ) (c := c) r, p.2.2 = weakDtNPairingDom hW.2 p.1 p.2.1}

/-- Equal weak full data give equal DtN pairings. -/
theorem hasEqualWeakH1DtNDom_of_gluedSchrodData_eq {r₁ r₂ : R3 → ℝ}
    (hW₁ : GluedSchrodWP (L := L) (ρ := ρ) (c := c) r₁)
    (hW₂ : GluedSchrodWP (L := L) (ρ := ρ) (c := c) r₂)
    (hD : gluedSchrodData (L := L) (ρ := ρ) (c := c) r₁ = gluedSchrodData r₂) :
    HasEqualWeakH1DtNDom hW₁.2 hW₂.2 := by
  intro g h
  have hmem : (g, h, weakDtNPairingDom hW₁.2 g h) ∈ gluedSchrodData (L := L) (ρ := ρ) (c := c) r₂ :=
    hD ▸ ⟨hW₁, rfl⟩
  obtain ⟨hW₂', hEq⟩ := hmem
  have : hW₂' = hW₂ := rfl
  subst this
  exact hEq

theorem fourier_contrastExt_eq_integral {r₁ r₂ : R3 → ℝ} (h₁ : GluedRegular L ρ c r₁)
    (h₂ : GluedRegular L ρ c r₂) (ζ : R3) :
    FourierTransform.fourier (contrastExt (gluedDomain L ρ c) (toLInf h₁ - toLInf h₂)) ζ =
      ∫ x in gluedDomain L ρ c, ((r₁ x - r₂ x : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (⟪(2 * Real.pi) • ζ, x⟫ : ℂ)) := by
  have hX := measurableSet_gluedDomain L ρ c
  rw [Real.fourier_eq']
  have hind : (fun v => Complex.exp (↑(-2 * Real.pi * ⟪v, ζ⟫) * Complex.I) •
      contrastExt (gluedDomain L ρ c) (toLInf h₁ - toLInf h₂) v) =
      (gluedDomain L ρ c).indicator (fun v => Complex.exp (↑(-2 * Real.pi * ⟪v, ζ⟫) *
        Complex.I) • ((toLInf h₁ - toLInf h₂ : LInfR3 (gluedDomain L ρ c)) : R3 → ℂ) v) := by
    funext v
    by_cases hv : v ∈ gluedDomain L ρ c
    · simp [contrastExt, Set.indicator_of_mem hv]
    · simp [contrastExt, Set.indicator_of_notMem hv]
  rw [hind, integral_indicator hX]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (toLInf h₁) (toLInf h₂), toLInf_ae h₁, toLInf_ae h₂]
    with x hs h1 h2
  rw [hs, Pi.sub_apply, h1, h2, smul_eq_mul, real_inner_smul_left, real_inner_comm]
  push_cast
  ring_nf

/-- **Rung 2 (`AH91-F`), Fourier form, for the `AH94` data.** If the interface's `fullWP` is
well-posedness of `Δ - r` on `G` and equal `fullData` gives equal weak DtN maps on `G`, then
`AlessandriniFourierOnGlued` holds. -/
theorem alessandriniFourierOnGlued_of_weakDtN (hρ : 0 < ρ) (I : AH91DataInterface L ρ c)
    (hWP : ∀ r, GluedRegular L ρ c r → I.fullWP r → GluedSchrodWP (L := L) (ρ := ρ) (c := c) r)
    (hData : ∀ r₁ r₂ (h₁ : GluedRegular L ρ c r₁) (h₂ : GluedRegular L ρ c r₂)
      (w₁ : I.fullWP r₁) (w₂ : I.fullWP r₂), I.fullData r₁ = I.fullData r₂ →
        HasEqualWeakH1DtNDom (hWP r₁ h₁ w₁).2 (hWP r₂ h₂ w₂).2) :
    AlessandriniFourierOnGlued I := by
  intro r₁ r₂ h₁ h₂ w₁ w₂ hD ζ
  have hX := measurableSet_gluedDomain L ρ c
  obtain ⟨hr₁, hB₁⟩ := hWP r₁ h₁ w₁
  obtain ⟨hr₂, hB₂⟩ := hWP r₂ h₂ w₂
  have hEq := hData r₁ r₂ h₁ h₂ w₁ w₂ hD
  obtain ⟨M₁, hM₁⟩ := h₁.bounded
  obtain ⟨M₂, hM₂⟩ := h₂.bounded
  set M := max (max M₁ M₂) 0
  rw [fourier_contrastExt_eq_integral h₁ h₂ ζ]
  exact integral_exp_eq_zero_of_hasEqualWeakH1DtNDom hX (gluedRadius_pos L ρ c)
    (gluedDomain_subset_closedBall hρ) (two_mul_gluedRadius_lt L ρ c)
    (memLp_real_of_gluedRegular h₁).coeFn_toLp (memLp_real_of_gluedRegular h₂).coeFn_toLp
    h₁.measurable h₂.measurable
    (le_max_right _ _)
    (fun x hx => (hM₁ x hx).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun x hx => (hM₂ x hx).trans ((le_max_right _ _).trans (le_max_left _ _)))
    hB₁ hB₂ hEq _

/-- `FullDataStepReg` (rung 1 of `AH91-F`) from the weak DtN form of the data. -/
theorem fullDataStepReg_of_weakDtN (hρ : 0 < ρ) (I : AH91DataInterface L ρ c)
    (hWP : ∀ r, GluedRegular L ρ c r → I.fullWP r → GluedSchrodWP (L := L) (ρ := ρ) (c := c) r)
    (hData : ∀ r₁ r₂ (h₁ : GluedRegular L ρ c r₁) (h₂ : GluedRegular L ρ c r₂)
      (w₁ : I.fullWP r₁) (w₂ : I.fullWP r₂), I.fullData r₁ = I.fullData r₂ →
        HasEqualWeakH1DtNDom (hWP r₁ h₁ w₁).2 (hWP r₂ h₂ w₂).2) :
    FullDataStepReg I :=
  fullDataStepReg_of_alessandriniFourier hρ (alessandriniFourierOnGlued_of_weakDtN hρ I hWP hData)

/-- An `AH91DataInterface` whose full-data fields are the concrete `AH94` ones on `G`
(`gluedSchrodData`, `GluedSchrodWP`); the local and outer fields are placeholders, unused by the
full-data step. -/
noncomputable def gluedWeakInterface (L ρ : ℝ) (c : R3) : AH91DataInterface L ρ c where
  LocalCarrier := PUnit
  localData := fun _ _ _ => ∅
  OuterCarrier := PUnit
  outerData := fun _ => ∅
  FullCarrier := H1Dom (gluedDomain L ρ c) × H1Dom (gluedDomain L ρ c) × ℝ
  fullData := gluedSchrodData (L := L) (ρ := ρ) (c := c)
  localWP := fun _ => True
  outerWP := fun _ => True
  fullWP := GluedSchrodWP (L := L) (ρ := ρ) (c := c)

/-- **Rung 2 with no premises, for the concrete data.** On the glued domain `G` with the weak
DtN data of `AH94`, two regular potentials with well-posed Dirichlet problems and equal full weak
data agree on `G` off the cavity sphere. -/
theorem fullDataStepReg_gluedWeakInterface (hρ : 0 < ρ) :
    FullDataStepReg (gluedWeakInterface L ρ c) :=
  fullDataStepReg_of_weakDtN hρ _ (fun _ _ w => w)
    (fun _ _ _ _ w₁ w₂ hD => hasEqualWeakH1DtNDom_of_gluedSchrodData_eq w₁ w₂ hD)

end Glued

end MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D
