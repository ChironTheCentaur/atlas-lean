/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import MathlibExt.Analysis.Scattering.SmallLipschitzCalderon3D

/-!
# Caro–Rogers (2016) Unrestricted Large-Lipschitz 3D Calderón Spine (AH76)

Formalizes the Riesz-representation / Hahn–Banach CGO existence engine (Caro–Rogers 2016,
*Forum Math. Pi* 4, e2, Proposition 2.5) and the unrestricted large-Lipschitz `W^{1,∞}` 3D Calderón
global uniqueness pipeline (Theorem 1) in the non-vacuous weak Hilbert Sobolev space `H¹(Q_L)`,
eliminating the small-Lipschitz contraction restriction `(144 L / π)(K / c_min) ≤ 1 / 4` of
`AH71` (`SmallLipschitzCalderon3D`) modularly behind the single `r`-independent adjoint a priori
estimate contract `HasCaroRogersAdjointAPrioriEst` (Caro–Rogers Proposition 2.4).

## Architecture

1. **Section 1 — Abstract Hilbert-Space Riesz Surjectivity
   (`exists_riesz_solution_of_adjoint_a_priori`):**
   - Pure Hilbert-space Hahn–Banach + Fréchet–Riesz representation theorem: for any bounded
     operator `S : H →L[ℂ] H` and submodule `V ⊆ H`, an adjoint a priori estimate
     `∀ φ ∈ V, ‖φ‖ ≤ C_CR * ‖S† φ‖` yields for every `b : H` a solution `w : H` with
     `‖w‖ ≤ C_CR * ‖b‖` and `∀ φ ∈ V, ⟪φ, S w - b⟫ = 0`.
2. **Section 2 — Canonical `r`-Independent Weighted Schrödinger Operator (`crSchrodingerOp3D`):**
   - Defines the exact `r`-independent weak Liouville operator `crSchrodingerOp3D = P_phase + Q_op`
     on `l2Zd 3`, proves explicit operator-norm bounds for arbitrary `K ≥ 0`, defines the exact
     test submodule `crTestSubmodule3D`, proves the exact weak-pairing identity
     `crSchrodingerOp3D_weak_pairing_eq`, and establishes `HasCaroRogersAdjointAPrioriEst`
     unconditionally in the small-Lipschitz regime (`hasCaroRogersAdjointAPrioriEst_of_small_lip`)
     as a non-vacuity and strict-generalization proof.
3. **Section 3 — Caro–Rogers Proposition 2.5 (`caro_rogers_c1_cgo_quasimode_exists_3D`):**
   - Constructs finite-Fourier `tauFinWave3D` CGO quasimodes approximating exact weak `H¹(Q_L)`
     Dirichlet lifts to arbitrary precision `ε > 0` with uniform Bourgain `X_{ζ,τ}^{1/2}` bound
     `C_CR * (9 √E_d + √(2 L / (π β)) M_q)` for **arbitrary `K ≥ 0`** (zero smallness condition).
4. **Section 4 — Caro–Rogers Theorem 1 Unrestricted Large-Lipschitz Uniqueness in Weak `H¹(Q_L)`:**
   - Combines Proposition 2.5 with Haberman–Tataru simultaneous averaging (`AH60`), Banach–Alaoglu
     weak `L²` gradients and `L^∞`–Lipschitz DtN stability (`AH71`), and the weak Plancherel energy
     limit to prove `caro_rogers_unrestricted_lipschitz_calderon_3D_H1` for arbitrary `K ≥ 0`.
5. **Section 5 — Concrete Unconditional Large-Lipschitz (`K = 10`) Non-`C¹` 3D Cone Witness &
   Capstone:**
   - Constructs `largeLipschitzConeCond x := 1 + 10 * max 0 (1 - ‖x‖)` strictly outside both `C¹`
     (`AH60`) and the small-Lipschitz threshold (`AH71`, violating `(144 * 3 / π) * 10 ≤ 1 / 4`
     by over a factor of 5,000), and bundles `caro_rogers_unrestricted_lipschitz_3D_capstone`.

## Attribution & Honest Scope

Formalizes Caro & Rogers (2016), *Global uniqueness for the Calderón problem with Lipschitz
conductivities*, Forum Math. Pi 4, e2 (Proposition 2.5 and Theorem 1) in `Q_L ⊂ ℝ³`, cleanly
modularized over the convex-weight 1D Carleman a priori estimate `HasCaroRogersAdjointAPrioriEst`
(Proposition 2.4, dispatched separately as `AH74`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersUnrestrictedLipschitz3D

open MeasureTheory Filter Topology Real ContinuousLinearMap
open scoped BigOperators RealInnerProductSpace ENNReal ComplexConjugate FourierTransform

open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D
open MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.SmallLipschitzCalderon3D

/-! ## Section 1: Abstract Hilbert-Space Riesz Surjectivity (Caro–Rogers Prop. 2.5 Core) -/

section HilbertRieszSurjectivity

/-- **Caro–Rogers Proposition 2.5 Abstract Hilbert-Space Surjectivity Engine:**
let `H` be a complex Hilbert space, `S : H →L[ℂ] H` a bounded linear operator, and `V ⊆ H` a
subspace on which the adjoint a priori estimate `‖φ‖ ≤ C_CR * ‖S† φ‖` holds. Then for EVERY
right-hand side `b : H`, there exists `w : H` satisfying:
1. the uniform a priori bound `‖w‖ ≤ C_CR * ‖b‖`, and
2. the weak equation `⟪φ, S w - b⟫ = 0` for all `φ ∈ V`. -/
theorem exists_riesz_solution_of_adjoint_a_priori {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : H →L[ℂ] H) (V : Submodule ℂ H) {C_CR : ℝ} (hC_nn : 0 ≤ C_CR)
    (h_est : ∀ φ ∈ V, ‖φ‖ ≤ C_CR * ‖ContinuousLinearMap.adjoint S φ‖) (b : H) :
    ∃ w : H, ‖w‖ ≤ C_CR * ‖b‖ ∧ ∀ φ ∈ V, inner ℂ φ (S w - b) = 0 := by
  let Sadj : H →L[ℂ] H := ContinuousLinearMap.adjoint S
  let K : Submodule ℂ H := Submodule.map Sadj.toLinearMap V
  have hinj : ∀ φ₁ ∈ V, ∀ φ₂ ∈ V, Sadj φ₁ = Sadj φ₂ → φ₁ = φ₂ := by
    intro φ₁ h₁ φ₂ h₂ heq
    have hsub : φ₁ - φ₂ ∈ V := V.sub_mem h₁ h₂
    have h0 : Sadj (φ₁ - φ₂) = 0 := by rw [map_sub, heq, sub_self]
    have hle := h_est (φ₁ - φ₂) hsub
    change ‖φ₁ - φ₂‖ ≤ C_CR * ‖Sadj (φ₁ - φ₂)‖ at hle
    rw [h0, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  let pre : K → H := fun y => Classical.choose y.2
  have hpre_mem : ∀ y : K, pre y ∈ V := fun y => (Classical.choose_spec y.2).1
  have hpre_eq : ∀ y : K, Sadj (pre y) = (y : H) := fun y => (Classical.choose_spec y.2).2
  let Λ₀_lin : K →ₗ[ℂ] ℂ :=
    { toFun := fun y => inner ℂ b (pre y)
      map_add' := fun y₁ y₂ => by
        have hsum : pre (y₁ + y₂) = pre y₁ + pre y₂ := by
          refine hinj _ (hpre_mem _) _ (V.add_mem (hpre_mem y₁) (hpre_mem y₂)) ?_
          rw [map_add, hpre_eq, hpre_eq, hpre_eq]; rfl
        rw [hsum, inner_add_right]
      map_smul' := fun c y => by
        have hsm : pre (c • y) = c • pre y := by
          refine hinj _ (hpre_mem _) _ (V.smul_mem c (hpre_mem y)) ?_
          rw [map_smul, hpre_eq, hpre_eq]; rfl
        rw [hsm, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  have hΛ₀_bd : ∀ y : K, ‖Λ₀_lin y‖ ≤ (C_CR * ‖b‖) * ‖y‖ := fun y => by
    change ‖inner ℂ b (pre y)‖ ≤ (C_CR * ‖b‖) * ‖(y : H)‖
    have h1 := norm_inner_le_norm (𝕜 := ℂ) b (pre y)
    have h2 : ‖pre y‖ ≤ C_CR * ‖(y : H)‖ := by
      have h := h_est (pre y) (hpre_mem y)
      change ‖pre y‖ ≤ C_CR * ‖Sadj (pre y)‖ at h
      rwa [hpre_eq y] at h
    calc ‖inner ℂ b (pre y)‖ ≤ ‖b‖ * ‖pre y‖ := h1
      _ ≤ ‖b‖ * (C_CR * ‖(y : H)‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg b)
      _ = (C_CR * ‖b‖) * ‖(y : H)‖ := by ring
  let Λ₀ : StrongDual ℂ K := Λ₀_lin.mkContinuous (C_CR * ‖b‖) hΛ₀_bd
  have hΛ₀_norm : ‖Λ₀‖ ≤ C_CR * ‖b‖ :=
    LinearMap.mkContinuous_norm_le Λ₀_lin (mul_nonneg hC_nn (norm_nonneg b)) hΛ₀_bd
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq K Λ₀
  let w : H := (InnerProductSpace.toDual ℂ H).symm g
  refine ⟨w, ?_, ?_⟩
  · have hw_norm : ‖w‖ = ‖g‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map g
    rw [hw_norm, hg_norm]
    exact hΛ₀_norm
  · intro φ hφ
    let y : K := ⟨Sadj φ, ⟨φ, hφ, rfl⟩⟩
    have hpre_y : pre y = φ := hinj _ (hpre_mem y) _ hφ (hpre_eq y)
    have hw_y : inner ℂ w (Sadj φ) = inner ℂ b φ := by
      calc inner ℂ w (Sadj φ) = g (Sadj φ) := InnerProductSpace.toDual_symm_apply
        _ = g (y : H) := rfl
        _ = Λ₀ y := hg_ext y
        _ = inner ℂ b (pre y) := rfl
        _ = inner ℂ b φ := by rw [hpre_y]
    have hconj : inner ℂ (Sadj φ) w = inner ℂ φ b := by
      calc inner ℂ (Sadj φ) w = conj (inner ℂ w (Sadj φ)) := (inner_conj_symm _ _).symm
        _ = conj (inner ℂ b φ) := by rw [hw_y]
        _ = inner ℂ φ b := inner_conj_symm _ _
    have hSw : inner ℂ φ (S w) = inner ℂ φ b := by
      rw [← ContinuousLinearMap.adjoint_inner_left S w φ]
      exact hconj
    rw [inner_sub_right, hSw, sub_self]

end HilbertRieszSurjectivity

/-! ## Section 2: Canonical `r`-Independent Schrödinger Operator & Adjoint A Priori Contract -/

section CaroRogersOperatorAndContract

/-- Local torus continuity bound helper (matching `AH60`). -/
private lemma exists_bound_torusToBoxND_cr (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) {g : R3 → ℂ} (hg : Continuous g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : UnitAddTorus (Fin 3), ‖g (torusToBoxND b L t)‖ ≤ B := by
  have hsub : Set.range (torusToBoxND b L) ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * L) := by
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖torusToBoxND b L t‖ ^ 2 ≤ (Real.sqrt 3 * L) ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      have ht : ∀ j : Fin 3, ‖b.repr (torusToBoxND b L t) j‖ ^ 2 ≤ L ^ 2 := fun j => by
        have hcoord : b.repr (torusToBoxND b L t) j =
            L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).1 j := by
          unfold torusToBoxND; rw [LinearIsometryEquiv.apply_symm_apply]
        rw [hcoord, Real.norm_eq_abs, sq_abs]
        have hI := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).2 j
        have habs : |(UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).1 j| ≤
            1 := abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩
        have hsq1 : ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).1 j) ^ 2
            ≤ 1 := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
        rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hsq1 (sq_nonneg L)).trans_eq (mul_one _)
      calc ∑ j : Fin 3, ‖b.repr (torusToBoxND b L t) j‖ ^ 2
          ≤ ∑ _j : Fin 3, L ^ 2 := Finset.sum_le_sum fun j _ => ht j
        _ = 3 * L ^ 2 := by simp
        _ = (Real.sqrt 3 * L) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3) (Real.sqrt 3 * L)).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun t => (hB _ (hsub ⟨t, rfl⟩)).trans (le_max_left _ _)⟩

private lemma integrableOn_boxSetND_real_of_continuous_cr (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L : ℝ) {f : R3 → ℝ} (hf : Continuous f) : IntegrableOn f (boxSetND b L) volume := by
  have h1 := integrableOn_boxSetND_of_continuous b L (Complex.continuous_ofReal.comp hf)
  exact Complex.reCLM.integrable_comp h1

/-- `MemLp 2` of a continuous function restricted to `boxSetND b3 L` with `conj(tauPhase3D)` on
`L2TorusND 3`. -/
lemma memLp_torus_indicator_tau_cr (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) {f : R3 → ℂ} (hf : Continuous f) :
    MemLp (fun t => (boxSetND b3 L).indicator
        (fun z => conj (tauPhase3D b τ z) * f z) (torusToBoxND b (2 * L) t)) 2
      (torusMeasureND 3) := by
  have h2L : 0 < 2 * L := by positivity
  obtain ⟨B, hBnn, hB⟩ := exists_bound_torusToBoxND_cr b h2L hf
  have hmeas : AEStronglyMeasurable (fun t => (boxSetND b3 L).indicator
      (fun z => conj (tauPhase3D b τ z) * f z) (torusToBoxND b (2 * L) t))
      (torusMeasureND 3) := by
    have hinner : Measurable (fun z : R3 => conj (tauPhase3D b τ z) * f z) :=
      (Complex.continuous_conj.measurable.comp (measurable_tauPhase3D b τ)).mul hf.measurable
    exact ((hinner.indicator (measurableSet_boxSetND b3 L)).comp
      (measurable_torusToBoxND b (2 * L))).aestronglyMeasurable
  refine MemLp.of_bound hmeas B (Eventually.of_forall fun t => ?_)
  by_cases hm : torusToBoxND b (2 * L) t ∈ boxSetND b3 L
  · rw [Set.indicator_of_mem hm, norm_mul, RCLike.norm_conj, norm_tauPhase3D, one_mul]
    exact hB t
  · rw [Set.indicator_of_notMem hm, norm_zero]; exact hBnn

private lemma inner_l2Torus_tau_box_indicator_cr (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) {f g : R3 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (gLp : L2TorusND 3)
    (hg_ae : (gLp : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
        g (torusToBoxND b (2 * L) t)) :
    inner ℂ ((memLp_torus_indicator_tau_cr b hL τ hf).toLp _) gLp =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * ∫ x in boxSetND b3 L, conj (f x) * g x := by
  have h2L : 0 < 2 * L := by positivity
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun t => inner ℂ (((memLp_torus_indicator_tau_cr b hL τ hf).toLp _) t) (gLp t)) =ᵐ[
      torusMeasureND 3]
      fun t => (boxSetND b3 L).indicator (fun z => conj (f z) * g z)
        (torusToBoxND b (2 * L) t) := by
    filter_upwards [(memLp_torus_indicator_tau_cr b hL τ hf).coeFn_toLp, hg_ae] with t h1 h2
    rw [h1, h2, RCLike.inner_apply']
    set x := torusToBoxND b (2 * L) t
    set tp := tauPhase3D b τ x
    by_cases hm : x ∈ boxSetND b3 L
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      have hmul : tp * conj tp = 1 := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_tauPhase3D]; norm_num
      linear_combination (conj (f x) * g x) * hmul
    · simp [hm]
  rw [integral_congr_ae hae]
  have hmeas_ind : AEStronglyMeasurable
      ((boxSetND b3 L).indicator (fun z : R3 => conj (f z) * g z))
      (volume.restrict (boxSetND b (2 * L))) :=
    (((Complex.continuous_conj.comp hf).mul hg).measurable.indicator
      (measurableSet_boxSetND b3 L)).aestronglyMeasurable
  rw [integral_torusToBoxND b h2L hmeas_ind, integral_indicator (measurableSet_boxSetND b3 L),
    Measure.restrict_restrict (measurableSet_boxSetND b3 L),
    Set.inter_eq_left.mpr (boxSetND_b3_subset_any_2L b hL), Complex.real_smul,
    Complex.ofReal_inv]

private lemma inner_l2Torus_tau_box_indicator_both_cr (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) {f g : R3 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    inner ℂ ((memLp_torus_indicator_tau_cr b hL τ hf).toLp _)
        ((memLp_torus_indicator_tau_cr b hL τ hg).toLp _) =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * ∫ x in boxSetND b3 L, conj (f x) * g x := by
  have h2L : 0 < 2 * L := by positivity
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun t => inner ℂ (((memLp_torus_indicator_tau_cr b hL τ hf).toLp _) t)
        (((memLp_torus_indicator_tau_cr b hL τ hg).toLp _) t)) =ᵐ[torusMeasureND 3]
      fun t => (boxSetND b3 L).indicator (fun z => conj (f z) * g z)
        (torusToBoxND b (2 * L) t) := by
    filter_upwards [(memLp_torus_indicator_tau_cr b hL τ hf).coeFn_toLp,
      (memLp_torus_indicator_tau_cr b hL τ hg).coeFn_toLp] with t h1 h2
    rw [h1, h2, RCLike.inner_apply']
    set x := torusToBoxND b (2 * L) t
    set tp := tauPhase3D b τ x
    by_cases hm : x ∈ boxSetND b3 L
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Set.indicator_of_mem hm, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hmul : tp * conj tp = 1 := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_tauPhase3D]; norm_num
      linear_combination (conj (f x) * g x) * hmul
    · simp [hm]
  rw [integral_congr_ae hae]
  have hmeas_ind : AEStronglyMeasurable
      ((boxSetND b3 L).indicator (fun z : R3 => conj (f z) * g z))
      (volume.restrict (boxSetND b (2 * L))) :=
    (((Complex.continuous_conj.comp hf).mul hg).measurable.indicator
      (measurableSet_boxSetND b3 L)).aestronglyMeasurable
  rw [integral_torusToBoxND b h2L hmeas_ind, integral_indicator (measurableSet_boxSetND b3 L),
    Measure.restrict_restrict (measurableSet_boxSetND b3 L),
    Set.inter_eq_left.mpr (boxSetND_b3_subset_any_2L b hL), Complex.real_smul,
    Complex.ofReal_inv]

private lemma repr_torus_indicator_tau_eq_box_cr (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) {f : R3 → ℂ} (hf : Continuous f) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        ((memLp_torus_indicator_tau_cr b hL τ hf).toLp _) n =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
        ∫ x in boxSetND b3 L, conj (tauMode3D b L τ n x) * f x := by
  have h2L : 0 < 2 * L := by positivity
  rw [HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis, MeasureTheory.L2.inner_def]
  have hae : (fun t => inner ℂ ((UnitAddTorus.mFourierLp (d := Fin 3) 2 n) t)
      (((memLp_torus_indicator_tau_cr b hL τ hf).toLp _) t)) =ᵐ[torusMeasureND 3]
      fun t => (boxSetND b3 L).indicator
        (fun z => conj (tauMode3D b L τ n z) * f z) (torusToBoxND b (2 * L) t) := by
    filter_upwards [UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 n,
      (memLp_torus_indicator_tau_cr b hL τ hf).coeFn_toLp] with t hm h1
    rw [hm, h1, RCLike.inner_apply']
    set x := torusToBoxND b (2 * L) t
    by_cases hxm : x ∈ boxSetND b3 L
    · rw [Set.indicator_of_mem hxm, Set.indicator_of_mem hxm,
        tauMode3D_torusToBoxND b hL τ n t, map_mul]
      change conj (UnitAddTorus.mFourier n t) * (conj (tauPhase3D b τ x) * f x) =
        (conj (tauPhase3D b τ x) * conj (UnitAddTorus.mFourier n t)) * f x
      ring
    · simp [hxm]
  change ∫ t, inner ℂ ((UnitAddTorus.mFourierLp (d := Fin 3) 2 n) t)
      (((memLp_torus_indicator_tau_cr b hL τ hf).toLp _) t) ∂(torusMeasureND 3) = _
  rw [integral_congr_ae hae]
  have hmeas_ind : AEStronglyMeasurable
      ((boxSetND b3 L).indicator (fun z : R3 => conj (tauMode3D b L τ n z) * f z))
      (volume.restrict (boxSetND b (2 * L))) :=
    (((Complex.continuous_conj.comp (contDiff_tauMode3D b L τ n).continuous).mul
      hf).measurable.indicator (measurableSet_boxSetND b3 L)).aestronglyMeasurable
  rw [integral_torusToBoxND b h2L hmeas_ind, integral_indicator (measurableSet_boxSetND b3 L),
    Measure.restrict_restrict (measurableSet_boxSetND b3 L),
    Set.inter_eq_left.mpr (boxSetND_b3_subset_any_2L b hL), Complex.real_smul,
    Complex.ofReal_inv]

private lemma repr_torus_indicator_tau_eq_fourier_cr (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) {f : R3 → ℂ} (hf : Continuous f)
    (hf_z : ∀ x, x ∉ boxSetND b3 L → f x = 0) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        ((memLp_torus_indicator_tau_cr b hL τ hf).toLp _) n =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n) := by
  rw [repr_torus_indicator_tau_eq_box_cr b hL τ hf n]
  congr 1
  rw [Real.fourier_eq', ← integral_indicator (measurableSet_boxSetND b3 L)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ boxSetND b3 L
  · dsimp only
    rw [Set.indicator_of_mem hx, tauMode3D_eq_exp_inner, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, smul_eq_mul]
    congr 2
    rw [real_inner_smul_right, real_inner_comm x (tauFreqVec3D b L τ n)]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpi]
  · dsimp only
    rw [Set.indicator_of_notMem hx, hf_z x hx, smul_zero]

lemma repr_torus_indicator_tau_dirDeriv_eq_cr (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hφ_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      φ (boxPoint b3 k (L / 2) y) = 0 ∧ φ (boxPoint b3 k (-L / 2) y) = 0)
    (j : Fin 3) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        ((memLp_torus_indicator_tau_cr b hL τ
          (show Continuous (dirDeriv b j φ) from
            (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
              (hφ.continuous_fderiv one_ne_zero))).toLp _) n =
      (Complex.I * (tauFreq3D L τ n j : ℂ)) *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
          ((memLp_torus_indicator_tau_cr b hL τ hφ.continuous).toLp _) n := by
  have hdφ_c : Continuous (dirDeriv b j φ) :=
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hφ.continuous_fderiv one_ne_zero)
  rw [repr_torus_indicator_tau_eq_box_cr b hL τ hdφ_c n,
    repr_torus_indicator_tau_eq_box_cr b hL τ hφ.continuous n]
  have hmode_c1 : ContDiff ℝ 1 (fun z => conj (tauMode3D b L τ n z)) :=
    Complex.conjCLE.contDiff.comp ((contDiff_tauMode3D b L τ n).of_le (by simp))
  have hibp := box_ibp_C1_vec_3D hL (b j) hmode_c1 hφ hφ_bdry
  have hd_mode : ∀ x : R3,
      fderiv ℝ (fun z => conj (tauMode3D b L τ n z)) x (b j) =
        -(Complex.I * (tauFreq3D L τ n j : ℂ)) * conj (tauMode3D b L τ n x) := fun x => by
    change dirDeriv b j (fun z => conj (tauMode3D b L τ n z)) x = _
    rw [dirDeriv_conj_eq b j ((contDiff_tauMode3D b L τ n).of_le (by simp)) x,
      dirDeriv_tauMode3D b L τ n j x, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  change (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
      ∫ x in boxSetND b3 L, conj (tauMode3D b L τ n x) * fderiv ℝ φ x (b j) = _
  rw [hibp]
  have hcongr : ∫ x in boxSetND b3 L,
        fderiv ℝ (fun z => conj (tauMode3D b L τ n z)) x (b j) * φ x =
      -(Complex.I * (tauFreq3D L τ n j : ℂ)) *
        ∫ x in boxSetND b3 L, conj (tauMode3D b L τ n x) * φ x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [hd_mode x]; ring
  rw [hcongr]; ring

private lemma repr_finset_sum_mFourier_cr (F : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ)
    (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        (∑ m ∈ F, a m • UnitAddTorus.mFourierBasis (d := Fin 3) m) n =
      if n ∈ F then a n else 0 := by
  rw [map_sum]
  simp only [map_smul, HilbertBasis.repr_self, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ m ∈ F,
      a m * (lp.single (E := fun _ : Fin 3 → ℤ => ℂ) 2 m (1 : ℂ) : (Fin 3 → ℤ) → ℂ) n =
        if n = m then a m else 0 := fun m _ => by
    by_cases hnm : n = m
    · subst hnm; simp [lp.single_apply]
    · simp [lp.single_apply, hnm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]

private lemma repr_finset_sum_mFourierLp_cr (F : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ)
    (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        (∑ m ∈ F, a m • UnitAddTorus.mFourierLp (d := Fin 3) 2 m) n =
      if n ∈ F then a n else 0 := by
  have heq : (∑ m ∈ F, a m • UnitAddTorus.mFourierLp (d := Fin 3) 2 m) =
      ∑ m ∈ F, a m • UnitAddTorus.mFourierBasis (d := Fin 3) m :=
    Finset.sum_congr rfl fun m _ => by rw [UnitAddTorus.coe_mFourierBasis]
  rw [heq]; exact repr_finset_sum_mFourier_cr F a n

private lemma ae_finset_sum_mFourier_tauMode_cr (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) (F : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ) :
    ((∑ n ∈ F, a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n : L2TorusND 3) :
        UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
        ∑ n ∈ F, a n * tauMode3D b L τ n (torusToBoxND b (2 * L) t) := by
  have hsum_ae : ∀ (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → L2TorusND 3),
      ((∑ n ∈ S, g n : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun t => ∑ n ∈ S, (g n : UnitAddTorus (Fin 3) → ℂ) t := fun S g => by
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasureND 3)] with t ht; exact ht
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm]
      filter_upwards [Lp.coeFn_add (g m) (∑ n ∈ s, g n), ih] with t hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert hm]
  have hterm_ae : ∀ n : Fin 3 → ℤ,
      ((a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n : L2TorusND 3) :
          UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
          (a n * tauMode3D b L τ n (torusToBoxND b (2 * L) t)) := fun n => by
    filter_upwards [Lp.coeFn_smul (a n) (UnitAddTorus.mFourierLp (d := Fin 3) 2 n),
      UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 n] with t h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, tauMode3D_torusToBoxND b hL τ n t]
    have hmul : conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
        tauPhase3D b τ (torusToBoxND b (2 * L) t) = 1 := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, norm_tauPhase3D]; norm_num
    linear_combination (a n * UnitAddTorus.mFourier n t) * hmul.symm
  have hall := (ae_ball_iff F.countable_toSet).mpr fun n _ => hterm_ae n
  filter_upwards [hsum_ae F (fun n => a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n), hall]
    with t hs ha
  rw [hs, Finset.sum_congr rfl ha, ← Finset.mul_sum]

private lemma sum_sq_le_norm_sq_l2Zd_cr (F : Finset (Fin 3 → ℤ)) (w : l2Zd 3) :
    ∑ n ∈ F, ‖w n‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have hsq : ‖w‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖w n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
    simpa using h
  have hs_s : Summable fun n : Fin 3 → ℤ => ‖w n‖ ^ 2 := by
    simpa using w.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  rw [hsq]
  exact hs_s.sum_le_tsum F (fun _ _ => sq_nonneg _)

/-- Inverse Bourgain weight diagonal multiplier `ω_n⁻¹` on `l2Zd 3`. -/
def crInvWeightOp (ξ : R3) {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L) : l2Zd 3 →L[ℂ] l2Zd 3 :=
  l2ZdDiagCLM (fun n => ((htWeight3D ξ s θ σ L τ n : ℝ) : ℂ)⁻¹)
    (Real.sqrt_nonneg (2 * L / (Real.pi * cgoBetaND ξ s)))
    fun n => by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (htWeight3D_pos ξ hs hL θ hσ hτ n)]
      exact inv_htWeight3D_le ξ hs hL θ hσ hτ n

/-- Weighted derivative diagonal multiplier `i κ_{n,τ,j} / ω_n` on `l2Zd 3`. -/
def crDerivWeightOp (ξ : R3) {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (hs_xi : ‖ξ‖ ≤ s)
    (hs_L : Real.pi / (8 * L) ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ}
    (hτ : τ ∈ tauBox3D L) (j : Fin 3) : l2Zd 3 →L[ℂ] l2Zd 3 :=
  l2ZdDiagCLM (fun n => Complex.I * (tauFreq3D L τ n j : ℂ) / (htWeight3D ξ s θ σ L τ n : ℂ))
    (Real.sqrt_nonneg (32 * L * cgoBetaND ξ s / Real.pi))
    fun n => by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (htWeight3D_pos ξ hs hL θ hσ hτ n)]
      have hcoord : |tauFreq3D L τ n j| ≤ ‖tauFreqVec3D (rotFrame3D ξ θ) L τ n‖ := by
        have h1 : (tauFreq3D L τ n j) ^ 2 ≤ ‖tauFreqVec3D (rotFrame3D ξ θ) L τ n‖ ^ 2 := by
          rw [norm_sq_tauFreqVec3D]
          exact Finset.single_le_sum (f := fun i => (tauFreq3D L τ n i) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have hrt := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at hrt
      exact (div_le_div_of_nonneg_right hcoord
        (htWeight3D_pos ξ hs hL θ hσ hτ n).le).trans
        (norm_tauFreq_div_htWeight3D_le ξ hs hL hs_xi hs_L θ hσ hτ n)

/-- Unitary symbol phase diagonal multiplier `htPhase3D n` on `l2Zd 3`. -/
def crPhaseOp (ξ : R3) {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L) : l2Zd 3 →L[ℂ] l2Zd 3 :=
  l2ZdDiagCLM (fun n => htPhase3D ξ s θ σ L τ n) zero_le_one
    fun n => (norm_htPhase3D ξ hs hL θ hσ hτ n).le

/-- Unitary property: `crPhaseOp` is an isometry on `l2Zd 3` and so is its adjoint. -/
theorem norm_crPhaseOp_adjoint_apply (ξ : R3) {L s : ℝ} (hL : 0 < L) (hs : 0 < s) (θ : ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L) (φ : l2Zd 3) :
    ‖ContinuousLinearMap.adjoint (crPhaseOp ξ hL hs θ hσ hτ) φ‖ = ‖φ‖ := by
  let P := crPhaseOp ξ hL hs θ hσ hτ
  have hP_iso : ∀ u : l2Zd 3, ‖P u‖ = ‖u‖ := fun u => by
    have hsq1 : ‖P u‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖P u n‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (P u)
      simpa using h
    have hsq2 : ‖u‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖u n‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
      simpa using h
    have heq : ‖P u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [hsq1, hsq2]
      refine tsum_congr fun n => ?_
      change ‖htPhase3D ξ s θ σ L τ n * u n‖ ^ 2 = ‖u n‖ ^ 2
      rw [norm_mul, norm_htPhase3D ξ hs hL θ hσ hτ n, one_mul]
    nlinarith [norm_nonneg (P u), norm_nonneg u]
  let Pinv : l2Zd 3 →L[ℂ] l2Zd 3 :=
    l2ZdDiagCLM (fun n => conj (htPhase3D ξ s θ σ L τ n)) zero_le_one
      fun n => by rw [RCLike.norm_conj]; exact (norm_htPhase3D ξ hs hL θ hσ hτ n).le
  have hadj_eq : ContinuousLinearMap.adjoint P = Pinv := by
    apply ContinuousLinearMap.ext fun y => ?_
    apply ext_inner_right ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_left P x y, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    rw [RCLike.inner_apply', RCLike.inner_apply']
    change conj (y n) * (htPhase3D ξ s θ σ L τ n * x n) =
      conj (conj (htPhase3D ξ s θ σ L τ n) * y n) * x n
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hPinv_iso : ∀ u : l2Zd 3, ‖Pinv u‖ = ‖u‖ := fun u => by
    have hsq1 : ‖Pinv u‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖Pinv u n‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (Pinv u)
      simpa using h
    have hsq2 : ‖u‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖u n‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
      simpa using h
    have heq : ‖Pinv u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [hsq1, hsq2]
      refine tsum_congr fun n => ?_
      change ‖conj (htPhase3D ξ s θ σ L τ n) * u n‖ ^ 2 = ‖u n‖ ^ 2
      rw [norm_mul, RCLike.norm_conj, norm_htPhase3D ξ hs hL θ hσ hτ n, one_mul]
    nlinarith [norm_nonneg (Pinv u), norm_nonneg u]
  rw [hadj_eq]
  exact hPinv_iso φ

/-- Torus multiplication operator by the rotated logarithmic gradient component
`a_b j x = ∑_k ⟪b3 k, b j⟫ * b3GradLog γ k x`. -/
def crMulAbOp (ξ : R3) {L c_min C_max K : ℝ} (hc_min : 0 < c_min) (hK : 0 ≤ K) (θ : ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) (j : Fin 3) :
    L2TorusND 3 →L[ℂ] L2TorusND 3 :=
  let b := rotFrame3D ξ θ
  let hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  have ha_bd : ∀ (k : Fin 3) (x : R3), |b3GradLog γ k x| ≤ K / (2 * c_min) := fun k x => by
    unfold b3GradLog
    rw [abs_div, abs_of_pos (mul_pos two_pos (hγ_pos x))]
    exact div_le_div₀ hK (hgrad x k) (by positivity) (by linarith [(hbnd x).1])
  have hcont : Continuous (fun x : R3 =>
      ((∑ k : Fin 3, ⟪b3 k, b j⟫ * b3GradLog γ k x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun k _ =>
      continuous_const.mul (continuous_b3GradLog hγ hγ_pos k))
  torusMulBoundedCLM
    (fun t => ((∑ k : Fin 3, ⟪b3 k, b j⟫ * b3GradLog γ k (torusToBoxND b (2 * L) t) : ℝ) : ℂ))
    (hcont.measurable.comp (measurable_torusToBoxND b (2 * L))).aestronglyMeasurable
    (by positivity : 0 ≤ 3 * (K / (2 * c_min)))
    fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |∑ k : Fin 3, ⟪b3 k, b j⟫ * b3GradLog γ k (torusToBoxND b (2 * L) t)|
          ≤ ∑ k : Fin 3, |⟪b3 k, b j⟫ * b3GradLog γ k (torusToBoxND b (2 * L) t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 3, K / (2 * c_min) := Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            have h1 : |⟪b3 k, b j⟫| ≤ 1 := by
              calc _ ≤ ‖b3 k‖ * ‖b j‖ := abs_real_inner_le_norm _ _
                _ = 1 := by rw [b3.orthonormal.1 k, b.orthonormal.1 j, mul_one]
            calc _ ≤ 1 * (K / (2 * c_min)) := mul_le_mul h1 (ha_bd k _) (abs_nonneg _) zero_le_one
              _ = K / (2 * c_min) := one_mul _
        _ = 3 * (K / (2 * c_min)) := by simp

/-- Operator norm bound for `crMulAbOp`. -/
lemma norm_crMulAbOp_le (ξ : R3) {L c_min C_max K : ℝ} (hc_min : 0 < c_min) (hK : 0 ≤ K) (θ : ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) (j : Fin 3) :
    ‖crMulAbOp ξ (L := L) hc_min hK θ hγ hbnd hgrad j‖ ≤ 3 * (K / (2 * c_min)) := by
  unfold crMulAbOp
  exact norm_torusMulBoundedCLM_le _ _ _ _

/-- Almost-everywhere evaluation formula for `crMulAbOp`. -/
lemma crMulAbOp_coeFn (ξ : R3) {L c_min C_max K : ℝ} (hc_min : 0 < c_min) (hK : 0 ≤ K) (θ : ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) (j : Fin 3) (f : L2TorusND 3) :
    (crMulAbOp ξ (L := L) hc_min hK θ hγ hbnd hgrad j f : UnitAddTorus (Fin 3) → ℂ)
      =ᵐ[torusMeasureND 3] fun t =>
        ((∑ k : Fin 3, ⟪b3 k, rotFrame3D ξ θ j⟫ *
          b3GradLog γ k (torusToBoxND (rotFrame3D ξ θ) (2 * L) t) : ℝ) : ℂ) *
          (f : UnitAddTorus (Fin 3) → ℂ) t := by
  unfold crMulAbOp
  exact torusMulBoundedCLM_coeFn _ _ _ _ f

/-- Torus multiplication operator by the squared logarithmic gradient
`|a|² = ∑_k (b3GradLog γ k)²`. -/
def crMulA2Op (ξ : R3) {L c_min C_max K : ℝ} (hc_min : 0 < c_min) (hK : 0 ≤ K) (θ : ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) : L2TorusND 3 →L[ℂ] L2TorusND 3 :=
  let b := rotFrame3D ξ θ
  let hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  have ha_bd : ∀ (k : Fin 3) (x : R3), |b3GradLog γ k x| ≤ K / (2 * c_min) := fun k x => by
    unfold b3GradLog
    rw [abs_div, abs_of_pos (mul_pos two_pos (hγ_pos x))]
    exact div_le_div₀ hK (hgrad x k) (by positivity) (by linarith [(hbnd x).1])
  have hcont : Continuous (fun x : R3 => ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun k _ =>
      (continuous_b3GradLog hγ hγ_pos k).pow 2)
  torusMulBoundedCLM
    (fun t => ((∑ k : Fin 3, (b3GradLog γ k (torusToBoxND b (2 * L) t)) ^ 2 : ℝ) : ℂ))
    (hcont.measurable.comp (measurable_torusToBoxND b (2 * L))).aestronglyMeasurable
    (by positivity : 0 ≤ 3 * (K / (2 * c_min)) ^ 2)
    fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
      calc ∑ k : Fin 3, (b3GradLog γ k (torusToBoxND b (2 * L) t)) ^ 2
          ≤ ∑ _k : Fin 3, (K / (2 * c_min)) ^ 2 := Finset.sum_le_sum fun k _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_bd k _) 2
        _ = 3 * (K / (2 * c_min)) ^ 2 := by simp

/-- Operator norm bound for `crMulA2Op`. -/
lemma norm_crMulA2Op_le (ξ : R3) {L c_min C_max K : ℝ} (hc_min : 0 < c_min) (hK : 0 ≤ K) (θ : ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) :
    ‖crMulA2Op ξ (L := L) hc_min hK θ hγ hbnd hgrad‖ ≤ 3 * (K / (2 * c_min)) ^ 2 := by
  unfold crMulA2Op
  exact norm_torusMulBoundedCLM_le _ _ _ _

/-- Almost-everywhere evaluation formula for `crMulA2Op`. -/
lemma crMulA2Op_coeFn (ξ : R3) {L c_min C_max K : ℝ} (hc_min : 0 < c_min) (hK : 0 ≤ K) (θ : ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) (f : L2TorusND 3) :
    (crMulA2Op ξ (L := L) hc_min hK θ hγ hbnd hgrad f : UnitAddTorus (Fin 3) → ℂ)
      =ᵐ[torusMeasureND 3] fun t =>
        ((∑ k : Fin 3,
          (b3GradLog γ k (torusToBoxND (rotFrame3D ξ θ) (2 * L) t)) ^ 2 : ℝ) : ℂ) *
          (f : UnitAddTorus (Fin 3) → ℂ) t := by
  unfold crMulA2Op
  exact torusMulBoundedCLM_coeFn _ _ _ _ f

/-- **Canonical `r`-Independent Weak Liouville Potential Operator `Q_op` on `l2Zd 3`:**
implements `ω⁻¹ q_γ ω⁻¹` in exact divergence form for ANY `C¹` conductivity `γ` with arbitrary
gradient bound `K ≥ 0` (ZERO splitting parameter `r` and ZERO smallness assumption!). -/
def crPotentialOp3D (ξ : R3) {L s c_min C_max K : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hc_min : 0 < c_min) (hK : 0 ≤ K) (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) : l2Zd 3 →L[ℂ] l2Zd 3 :=
  let B_repr : L2TorusND 3 →L[ℂ] l2Zd 3 :=
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap
  let B_symm : l2Zd 3 →L[ℂ] L2TorusND 3 :=
    ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv :
      l2Zd 3 ≃L[ℂ] L2TorusND 3).toContinuousLinearMap
  let D_inv := crInvWeightOp ξ hL hs θ hσ hτ
  let D_drv := fun j => crDerivWeightOp ξ hL hs hs_xi hs_L θ hσ hτ j
  let M_ab := fun j => crMulAbOp ξ (L := L) hc_min hK θ hγ hbnd hgrad j
  let M_a2 := crMulA2Op ξ (L := L) hc_min hK θ hγ hbnd hgrad
  (∑ j : Fin 3, (D_drv j).comp (B_repr.comp ((M_ab j).comp (B_symm.comp D_inv)))) +
    (∑ j : Fin 3, -(D_inv.comp (B_repr.comp ((M_ab j).comp (B_symm.comp (D_drv j)))))) +
    D_inv.comp (B_repr.comp (M_a2.comp (B_symm.comp D_inv)))

/-- **Canonical `r`-Independent Weighted Caro–Rogers Schrödinger Operator on `l2Zd 3`:**
`crSchrodingerOp3D = crPhaseOp + crPotentialOp3D` represents `ω⁻¹ (-Δ - 2 ζ · ∇ + q_γ) ω⁻¹`
on `l2Zd 3` with ZERO splitting scale `r` and ZERO smallness restriction on `K`. -/
def crSchrodingerOp3D (ξ : R3) {L s c_min C_max K : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hc_min : 0 < c_min) (hK : 0 ≤ K) (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) : l2Zd 3 →L[ℂ] l2Zd 3 :=
  crPhaseOp ξ hL hs θ hσ hτ +
    crPotentialOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad

/-- **Explicit Uniform Operator Norm Bound for `crPotentialOp3D` (Arbitrary `K ≥ 0`):**
`‖crPotentialOp3D‖ ≤ (144 L / π) * (K / (2 c_min)) + (2 L / (π β)) * (3 (K / (2 c_min))²)`. -/
theorem norm_crPotentialOp3D_le (ξ : R3) {L s c_min C_max K : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hc_min : 0 < c_min) (hK : 0 ≤ K) (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) :
    ‖crPotentialOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad‖ ≤
      (144 * L / Real.pi) * (K / (2 * c_min)) +
        (2 * L / (Real.pi * cgoBetaND ξ s)) * (3 * (K / (2 * c_min)) ^ 2) := by
  set β := cgoBetaND ξ s
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  set c_inv : ℝ := Real.sqrt (2 * L / (Real.pi * β))
  set c_drv : ℝ := Real.sqrt (32 * L * β / Real.pi)
  have hc_prod : c_drv * c_inv = 8 * L / Real.pi := by
    dsimp only [c_drv, c_inv]
    rw [← Real.sqrt_mul (by positivity)]
    have heq : (32 * L * β / Real.pi) * (2 * L / (Real.pi * β)) = (8 * L / Real.pi) ^ 2 := by
      field_simp [Real.pi_pos.ne', hβ.ne']; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  let B_repr : L2TorusND 3 →L[ℂ] l2Zd 3 :=
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap
  let B_symm : l2Zd 3 →L[ℂ] L2TorusND 3 :=
    ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv :
      l2Zd 3 ≃L[ℂ] L2TorusND 3).toContinuousLinearMap
  let D_inv := crInvWeightOp ξ hL hs θ hσ hτ
  let D_drv := fun j => crDerivWeightOp ξ hL hs hs_xi hs_L θ hσ hτ j
  let M_ab := fun j => crMulAbOp ξ (L := L) hc_min hK θ hγ hbnd hgrad j
  let M_a2 := crMulA2Op ξ (L := L) hc_min hK θ hγ hbnd hgrad
  have hBrepr_op : ‖B_repr‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
      rw [one_mul]; exact ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map f).le
  have hBsymm_op : ‖B_symm‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]; exact ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.norm_map w).le
  have hi1 : ‖D_inv‖ ≤ c_inv := norm_l2ZdDiagCLM_le _ _ _
  have hd1 : ∀ j, ‖D_drv j‖ ≤ c_drv := fun j => norm_l2ZdDiagCLM_le _ _ _
  have hm_ab : ∀ j, ‖M_ab j‖ ≤ 3 * (K / (2 * c_min)) := fun j =>
    norm_crMulAbOp_le ξ hc_min hK θ hγ hbnd hgrad j
  have hm_a2 : ‖M_a2‖ ≤ 3 * (K / (2 * c_min)) ^ 2 :=
    norm_crMulA2Op_le ξ hc_min hK θ hγ hbnd hgrad
  have hK1 : ∀ j : Fin 3,
      ‖(D_drv j).comp (B_repr.comp ((M_ab j).comp (B_symm.comp D_inv)))‖ ≤
        (24 * L / Real.pi) * (K / (2 * c_min)) := fun j => by
    have s4 : ‖B_symm.comp D_inv‖ ≤ 1 * c_inv :=
      (opNorm_comp_le _ _).trans (mul_le_mul hBsymm_op hi1 (norm_nonneg _) zero_le_one)
    have s3 : ‖(M_ab j).comp (B_symm.comp D_inv)‖ ≤ (3 * (K / (2 * c_min))) * (1 * c_inv) :=
      (opNorm_comp_le _ _).trans (mul_le_mul (hm_ab j) s4 (norm_nonneg _) (by positivity))
    have s2 : ‖B_repr.comp ((M_ab j).comp (B_symm.comp D_inv))‖ ≤
        1 * ((3 * (K / (2 * c_min))) * (1 * c_inv)) :=
      (opNorm_comp_le _ _).trans (mul_le_mul hBrepr_op s3 (norm_nonneg _) zero_le_one)
    have s1 := (opNorm_comp_le (D_drv j) _).trans
      (mul_le_mul (hd1 j) s2 (norm_nonneg _) (Real.sqrt_nonneg _))
    calc _ ≤ c_drv * (1 * ((3 * (K / (2 * c_min))) * (1 * c_inv))) := s1
      _ = (c_drv * c_inv) * (3 * (K / (2 * c_min))) := by ring
      _ = (24 * L / Real.pi) * (K / (2 * c_min)) := by rw [hc_prod]; ring
  have hK2 : ∀ j : Fin 3,
      ‖-(D_inv.comp (B_repr.comp ((M_ab j).comp (B_symm.comp (D_drv j)))))‖ ≤
        (24 * L / Real.pi) * (K / (2 * c_min)) := fun j => by
    rw [norm_neg]
    have s4 : ‖B_symm.comp (D_drv j)‖ ≤ 1 * c_drv :=
      (opNorm_comp_le _ _).trans (mul_le_mul hBsymm_op (hd1 j) (norm_nonneg _) zero_le_one)
    have s3 : ‖(M_ab j).comp (B_symm.comp (D_drv j))‖ ≤ (3 * (K / (2 * c_min))) * (1 * c_drv) :=
      (opNorm_comp_le _ _).trans (mul_le_mul (hm_ab j) s4 (norm_nonneg _) (by positivity))
    have s2 : ‖B_repr.comp ((M_ab j).comp (B_symm.comp (D_drv j)))‖ ≤
        1 * ((3 * (K / (2 * c_min))) * (1 * c_drv)) :=
      (opNorm_comp_le _ _).trans (mul_le_mul hBrepr_op s3 (norm_nonneg _) zero_le_one)
    have s1 := (opNorm_comp_le D_inv _).trans
      (mul_le_mul hi1 s2 (norm_nonneg _) (Real.sqrt_nonneg _))
    calc _ ≤ c_inv * (1 * ((3 * (K / (2 * c_min))) * (1 * c_drv))) := s1
      _ = (c_drv * c_inv) * (3 * (K / (2 * c_min))) := by ring
      _ = (24 * L / Real.pi) * (K / (2 * c_min)) := by rw [hc_prod]; ring
  have hK0 : ‖D_inv.comp (B_repr.comp (M_a2.comp (B_symm.comp D_inv)))‖ ≤
      (2 * L / (Real.pi * β)) * (3 * (K / (2 * c_min)) ^ 2) := by
    have s4 : ‖B_symm.comp D_inv‖ ≤ 1 * c_inv :=
      (opNorm_comp_le _ _).trans (mul_le_mul hBsymm_op hi1 (norm_nonneg _) zero_le_one)
    have s3 : ‖M_a2.comp (B_symm.comp D_inv)‖ ≤ (3 * (K / (2 * c_min)) ^ 2) * (1 * c_inv) :=
      (opNorm_comp_le _ _).trans (mul_le_mul hm_a2 s4 (norm_nonneg _) (by positivity))
    have s2 : ‖B_repr.comp (M_a2.comp (B_symm.comp D_inv))‖ ≤
        1 * ((3 * (K / (2 * c_min)) ^ 2) * (1 * c_inv)) :=
      (opNorm_comp_le _ _).trans (mul_le_mul hBrepr_op s3 (norm_nonneg _) zero_le_one)
    have s1 := (opNorm_comp_le D_inv _).trans
      (mul_le_mul hi1 s2 (norm_nonneg _) (Real.sqrt_nonneg _))
    calc _ ≤ c_inv * (1 * ((3 * (K / (2 * c_min)) ^ 2) * (1 * c_inv))) := s1
      _ = c_inv ^ 2 * (3 * (K / (2 * c_min)) ^ 2) := by ring
      _ = (2 * L / (Real.pi * β)) * (3 * (K / (2 * c_min)) ^ 2) := by
          dsimp only [c_inv]; rw [Real.sq_sqrt (by positivity)]
  have hsum1 : ‖∑ j : Fin 3, (D_drv j).comp (B_repr.comp ((M_ab j).comp (B_symm.comp D_inv)))‖ ≤
      3 * ((24 * L / Real.pi) * (K / (2 * c_min))) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hK1 j).trans_eq (by simp))
  have hsum2 : ‖∑ j : Fin 3, -(D_inv.comp (B_repr.comp ((M_ab j).comp (B_symm.comp (D_drv j)))))‖ ≤
      3 * ((24 * L / Real.pi) * (K / (2 * c_min))) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hK2 j).trans_eq (by simp))
  change ‖(∑ j : Fin 3, (D_drv j).comp (B_repr.comp ((M_ab j).comp (B_symm.comp D_inv)))) +
      (∑ j : Fin 3, -(D_inv.comp (B_repr.comp ((M_ab j).comp (B_symm.comp (D_drv j)))))) +
      D_inv.comp (B_repr.comp (M_a2.comp (B_symm.comp D_inv)))‖ ≤ _
  have htri1 := norm_add_le
    ((∑ j : Fin 3, (D_drv j).comp (B_repr.comp ((M_ab j).comp (B_symm.comp D_inv)))) +
      (∑ j : Fin 3, -(D_inv.comp (B_repr.comp ((M_ab j).comp (B_symm.comp (D_drv j)))))))
    (D_inv.comp (B_repr.comp (M_a2.comp (B_symm.comp D_inv))))
  have htri2 := norm_add_le
    (∑ j : Fin 3, (D_drv j).comp (B_repr.comp ((M_ab j).comp (B_symm.comp D_inv))))
    (∑ j : Fin 3, -(D_inv.comp (B_repr.comp ((M_ab j).comp (B_symm.comp (D_drv j))))))
  have h144 : 3 * ((24 * L / Real.pi) * (K / (2 * c_min))) +
      3 * ((24 * L / Real.pi) * (K / (2 * c_min))) =
      (144 * L / Real.pi) * (K / (2 * c_min)) := by ring
  linarith

/-- Explicit uniform operator norm bound for `crSchrodingerOp3D` for arbitrary `K ≥ 0`. -/
theorem norm_crSchrodingerOp3D_le (ξ : R3) {L s c_min C_max K : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hc_min : 0 < c_min) (hK : 0 ≤ K) (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) :
    ‖crSchrodingerOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad‖ ≤
      1 + (144 * L / Real.pi) * (K / (2 * c_min)) +
        (2 * L / (Real.pi * cgoBetaND ξ s)) * (3 * (K / (2 * c_min)) ^ 2) := by
  unfold crSchrodingerOp3D
  have hP : ‖crPhaseOp ξ hL hs θ hσ hτ‖ ≤ 1 := norm_l2ZdDiagCLM_le _ _ _
  have hQ := norm_crPotentialOp3D_le ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad
  linarith [norm_add_le (crPhaseOp ξ hL hs θ hσ hτ)
    (crPotentialOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad)]

/-- Weighted Bourgain `X_{ζ,τ}^{1/2}` test vector `Φ_ω(e) ∈ l2Zd 3` associated with a `C²`
boundary-vanishing test function `e` on `Q_L`. -/
def crTestVec3D (ξ : R3) {L s c_min C_max : ℝ} (hL : 0 < L) (hs : 0 < s) (hc_min : 0 < c_min)
    (hs_xi : ‖ξ‖ ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (e : R3 → ℝ) (he : ContDiff ℝ 2 e) (hbe : VanishesBoxBdryR L e) : l2Zd 3 :=
  let b := rotFrame3D ξ θ
  let ζ := rotCgoVec3D ξ s θ σ
  let β := cgoBetaND ξ s
  let hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  let φ : R3 → ℂ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ x * (e x : ℂ))
  have hφ : ContDiff ℝ 1 φ := Complex.conjCLE.contDiff.comp
    ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
      (contDiff_realCondSqrt_C1 hγ hγ_pos)).mul
      (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num))))
  have hφ_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      φ (boxPoint b3 k (L / 2) y) = 0 ∧ φ (boxPoint b3 k (-L / 2) y) = 0 := fun k y hy => by
    obtain ⟨hp, hn⟩ := hbe k y hy
    exact ⟨by simp [φ, hp], by simp [φ, hn]⟩
  have hdφ_c : ∀ j : Fin 3, Continuous (dirDeriv b j φ) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hφ.continuous_fderiv one_ne_zero)
  let Φ_Lp : L2TorusND 3 := (memLp_torus_indicator_tau_cr b hL τ hφ.continuous).toLp _
  let Φ_j : Fin 3 → L2TorusND 3 := fun j =>
    (memLp_torus_indicator_tau_cr b hL τ (hdφ_c j)).toLp _
  let B := UnitAddTorus.mFourierBasis (d := Fin 3)
  ⟨fun n => (htWeight3D ξ s θ σ L τ n : ℂ) * B.repr Φ_Lp n, by
    have hterm_sq : ∀ n : Fin 3 → ℤ,
        ‖(htWeight3D ξ s θ σ L τ n : ℂ) * B.repr Φ_Lp n‖ ^ 2 ≤
          25 * β ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 + 2 * ∑ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2 :=
      fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hw := htWeight3D_sq_le ξ (L := L) hs hs_xi θ hσ τ n
        have hsum_j : ∑ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2 =
            ‖tauFreqVec3D b L τ n‖ ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 := by
          have h1 : ∀ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2 =
              (tauFreq3D L τ n j) ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 := fun j => by
            rw [repr_torus_indicator_tau_dirDeriv_eq_cr b hL τ hφ hφ_bdry j n, norm_mul, norm_mul,
              Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          simp_rw [h1, ← Finset.sum_mul, norm_sq_tauFreqVec3D]
        rw [hsum_j]
        calc (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2
            ≤ (25 * β ^ 2 + 2 * ‖tauFreqVec3D b L τ n‖ ^ 2) * ‖B.repr Φ_Lp n‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hw (sq_nonneg _)
          _ = _ := by ring
    have hs_0 : Summable fun n : Fin 3 → ℤ => ‖B.repr Φ_Lp n‖ ^ 2 := by
      simpa using (B.repr Φ_Lp).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hs_j : ∀ j : Fin 3, Summable fun n : Fin 3 → ℤ => ‖B.repr (Φ_j j) n‖ ^ 2 := fun j => by
      simpa using (B.repr (Φ_j j)).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hs_rhs : Summable fun n : Fin 3 → ℤ =>
        25 * β ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 + 2 * ∑ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2 :=
      (hs_0.mul_left _).add ((summable_sum fun j _ => hs_j j).mul_left 2)
    have hs_w : Summable fun n : Fin 3 → ℤ =>
        ‖(htWeight3D ξ s θ σ L τ n : ℂ) * B.repr Φ_Lp n‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hterm_sq hs_rhs
    change Memℓp (fun n : Fin 3 → ℤ => (htWeight3D ξ s θ σ L τ n : ℂ) * B.repr Φ_Lp n) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa using hs_w⟩

/-- Exact coordinate formula for `crTestVec3D`. -/
theorem crTestVec3D_apply (ξ : R3) {L s c_min C_max : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hc_min : 0 < c_min) (hs_xi : ‖ξ‖ ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (e : R3 → ℝ) (he : ContDiff ℝ 2 e) (hbe : VanishesBoxBdryR L e) (n : Fin 3 → ℤ) :
    let b := rotFrame3D ξ θ
    let ζ := rotCgoVec3D ξ s θ σ
    let hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
    let φ : R3 → ℂ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ x * (e x : ℂ))
    have hφ : ContDiff ℝ 1 φ := Complex.conjCLE.contDiff.comp
      ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
        (contDiff_realCondSqrt_C1 hγ hγ_pos)).mul
        (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num))))
    crTestVec3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd e he hbe n =
      (htWeight3D ξ s θ σ L τ n : ℂ) *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
          ((memLp_torus_indicator_tau_cr b hL τ hφ.continuous).toLp _) n := rfl

/-- Complex linear span of all weighted boundary-vanishing test vectors `crTestVec3D ... e` in
`l2Zd 3`. -/
def crTestSubmodule3D (ξ : R3) {L s c_min C_max : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hc_min : 0 < c_min) (hs_xi : ‖ξ‖ ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) :
    Submodule ℂ (l2Zd 3) :=
  Submodule.span ℂ { Φ : l2Zd 3 | ∃ (e : R3 → ℝ) (he : ContDiff ℝ 2 e)
    (hbe : VanishesBoxBdryR L e),
    Φ = crTestVec3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd e he hbe }

/-- Every `crTestVec3D ... e` lies in `crTestSubmodule3D`. -/
theorem crTestVec3D_mem_submodule (ξ : R3) {L s c_min C_max : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hc_min : 0 < c_min) (hs_xi : ‖ξ‖ ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (e : R3 → ℝ) (he : ContDiff ℝ 2 e) (hbe : VanishesBoxBdryR L e) :
    crTestVec3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd e he hbe ∈
      crTestSubmodule3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd :=
  Submodule.subset_span ⟨e, he, hbe, rfl⟩

/-- Uniform `H¹(Q_L)`-to-`X_{ζ,τ}^{1/2}` bound for `crTestVec3D`
(`C_Φ` independent of `e, θ, τ`). -/
theorem exists_crTestVec3D_norm_le (ξ : R3) {L s c_min C_max K : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hc_min : 0 < c_min) (hC_max : 0 < C_max) (_hK : 0 ≤ K) (hs_xi : ‖ξ‖ ≤ s)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) :
    ∃ C_Φ : ℝ, 0 ≤ C_Φ ∧
      ∀ (e : R3 → ℝ) (he : ContDiff ℝ 2 e) (hbe : VanishesBoxBdryR L e),
        ‖crTestVec3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd e he hbe‖ ≤
          C_Φ * ‖embH1 L hL e (he.of_le (by norm_num))‖ := by
  set b := rotFrame3D ξ θ
  set ζ := rotCgoVec3D ξ s θ σ
  set β := cgoBetaND ξ s
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  let K_sq : ℝ := ((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) *
    (25 * β ^ 2 * C_max + 6 * (6 * β ^ 2 * C_max + 3 * K ^ 2 / (4 * c_min) + C_max))
  refine ⟨Real.sqrt K_sq, Real.sqrt_nonneg _, fun e he hbe => ?_⟩
  let φ : R3 → ℂ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ x * (e x : ℂ))
  have hφ : ContDiff ℝ 1 φ := Complex.conjCLE.contDiff.comp
    ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
      (contDiff_realCondSqrt_C1 hγ hγ_pos)).mul
      (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num))))
  have hφ_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      φ (boxPoint b3 k (L / 2) y) = 0 ∧ φ (boxPoint b3 k (-L / 2) y) = 0 := fun k y hy => by
    obtain ⟨hp, hn⟩ := hbe k y hy
    exact ⟨by simp [φ, hp], by simp [φ, hn]⟩
  have hdφ_c : ∀ j : Fin 3, Continuous (dirDeriv b j φ) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hφ.continuous_fderiv one_ne_zero)
  let Φ_Lp : L2TorusND 3 := (memLp_torus_indicator_tau_cr b hL τ hφ.continuous).toLp _
  let Φ_j : Fin 3 → L2TorusND 3 := fun j =>
    (memLp_torus_indicator_tau_cr b hL τ (hdφ_c j)).toLp _
  let B := UnitAddTorus.mFourierBasis (d := Fin 3)
  let Φ_ω := crTestVec3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd e he hbe
  have hterm_sq : ∀ n : Fin 3 → ℤ,
      ‖Φ_ω n‖ ^ 2 ≤ 25 * β ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 +
        2 * ∑ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2 := fun n => by
    change ‖(htWeight3D ξ s θ σ L τ n : ℂ) * B.repr Φ_Lp n‖ ^ 2 ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hw := htWeight3D_sq_le ξ (L := L) hs hs_xi θ hσ τ n
    have hsum_j : ∑ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2 =
        ‖tauFreqVec3D b L τ n‖ ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 := by
      have h1 : ∀ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2 =
          (tauFreq3D L τ n j) ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 := fun j => by
        rw [repr_torus_indicator_tau_dirDeriv_eq_cr b hL τ hφ hφ_bdry j n, norm_mul, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [h1, ← Finset.sum_mul, norm_sq_tauFreqVec3D]
    rw [hsum_j]
    calc (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2
        ≤ (25 * β ^ 2 + 2 * ‖tauFreqVec3D b L τ n‖ ^ 2) * ‖B.repr Φ_Lp n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = _ := by ring
  have hs_0 : Summable fun n : Fin 3 → ℤ => ‖B.repr Φ_Lp n‖ ^ 2 := by
    simpa using (B.repr Φ_Lp).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hs_j : ∀ j : Fin 3, Summable fun n : Fin 3 → ℤ => ‖B.repr (Φ_j j) n‖ ^ 2 := fun j => by
    simpa using (B.repr (Φ_j j)).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hs_rhs : Summable fun n : Fin 3 → ℤ =>
      25 * β ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 + 2 * ∑ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2 :=
    (hs_0.mul_left _).add ((summable_sum fun j _ => hs_j j).mul_left 2)
  have hs_w : Summable fun n : Fin 3 → ℤ => ‖Φ_ω n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hterm_sq hs_rhs
  have hnorm_ω_sq : ‖Φ_ω‖ ^ 2 ≤
      25 * β ^ 2 * ‖Φ_Lp‖ ^ 2 + 2 * ∑ j : Fin 3, ‖Φ_j j‖ ^ 2 := by
    have hsq_ω : ‖Φ_ω‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖Φ_ω n‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) Φ_ω
      simpa using h
    have hsq_0 : ‖Φ_Lp‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖B.repr Φ_Lp n‖ ^ 2 := by
      rw [← B.repr.norm_map Φ_Lp]
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr Φ_Lp)
      simpa using h
    have hsq_j : ∀ j : Fin 3, ‖Φ_j j‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖B.repr (Φ_j j) n‖ ^ 2 := fun j => by
      rw [← B.repr.norm_map (Φ_j j)]
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr (Φ_j j))
      simpa using h
    rw [hsq_ω, hsq_0]
    simp_rw [hsq_j]
    calc ∑' n : Fin 3 → ℤ, ‖Φ_ω n‖ ^ 2
        ≤ ∑' n : Fin 3 → ℤ, (25 * β ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 +
            2 * ∑ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2) :=
          hs_w.tsum_le_tsum hterm_sq hs_rhs
      _ = 25 * β ^ 2 * (∑' n, ‖B.repr Φ_Lp n‖ ^ 2) +
            2 * ∑ j : Fin 3, (∑' n, ‖B.repr (Φ_j j) n‖ ^ 2) := by
          rw [Summable.tsum_add (hs_0.mul_left _) ((summable_sum fun j _ => hs_j j).mul_left 2),
            tsum_mul_left, tsum_mul_left, Summable.tsum_finsetSum fun j _ => hs_j j]
  have hnorm_ind_sq : ∀ {f : R3 → ℂ} (hf : Continuous f),
      ‖(memLp_torus_indicator_tau_cr b hL τ hf).toLp _‖ ^ 2 =
        ((2 * L) ^ 3)⁻¹ * ∫ x in boxSetND b3 L, ‖f x‖ ^ 2 := fun {f} hf => by
    have h1 := inner_l2Torus_tau_box_indicator_both_cr b hL τ hf hf
    have hlhs : inner ℂ ((memLp_torus_indicator_tau_cr b hL τ hf).toLp _)
        ((memLp_torus_indicator_tau_cr b hL τ hf).toLp _) =
        ((‖(memLp_torus_indicator_tau_cr b hL τ hf).toLp _‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    have hrhs : ∫ x in boxSetND b3 L, conj (f x) * f x =
        ((∫ x in boxSetND b3 L, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      have hif : IntegrableOn (fun x : R3 => ‖f x‖ ^ 2) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_of_continuous_cr b3 L (hf.norm.pow 2)
      have hcomm := (Complex.ofRealCLM.integral_comp_comm hif).symm
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hcomm]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [hlhs, hrhs, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at h1
    exact Complex.ofReal_injective h1
  have hexp_sq : ∀ x ∈ boxSetND b3 L,
      ‖cgoPlaneWaveND ζ x‖ ^ 2 ≤ Real.exp (Real.sqrt 3 * L * β) := fun x hx => by
    have h1 := norm_cgoPlaneWaveND_rotCgoVec3D_le ξ hs hL θ hσ hx
    calc ‖cgoPlaneWaveND ζ x‖ ^ 2
        ≤ (Real.exp ((Real.sqrt 3 / 2) * L * β)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = Real.exp (Real.sqrt 3 * L * β) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hφ_L2 : ‖Φ_Lp‖ ^ 2 ≤
      ((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) * C_max *
        h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) := by
    rw [hnorm_ind_sq hφ.continuous, h1ValNormSq_embH1]
    have hpt : ∀ x ∈ boxSetND b3 L,
        ‖φ x‖ ^ 2 ≤ Real.exp (Real.sqrt 3 * L * β) * C_max * (e x) ^ 2 := fun x hx => by
      dsimp only [φ]
      rw [RCLike.norm_conj, norm_mul, norm_mul, mul_pow, mul_pow]
      have hs_sq : ‖realCondSqrt γ x‖ ^ 2 ≤ C_max := by
        unfold realCondSqrt
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hγ_pos x).le]
        exact (hbnd x).2
      have he_sq : ‖(e x : ℂ)‖ ^ 2 = (e x) ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [he_sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hexp_sq x hx) hs_sq (sq_nonneg _) (Real.exp_nonneg _)) (sq_nonneg _)
    have hmono := setIntegral_mono_on
      (integrableOn_boxSetND_real_of_continuous_cr b3 L (hφ.continuous.norm.pow 2))
      ((integrableOn_boxSetND_real_of_continuous_cr b3 L (he.continuous.pow 2)).const_mul _)
      (measurableSet_boxSetND b3 L) hpt
    rw [integral_const_mul] at hmono
    calc _ ≤ ((2 * L) ^ 3)⁻¹ * (Real.exp (Real.sqrt 3 * L * β) * C_max *
            ∫ x in boxSetND b3 L, (e x) ^ 2) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = _ := by ring
  have hdφ_L2 : ∑ j : Fin 3, ‖Φ_j j‖ ^ 2 ≤
      ((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) *
        (3 * (6 * β ^ 2 * C_max + 3 * K ^ 2 / (4 * c_min)) *
            h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) +
          3 * C_max * h1GradNormSq L (embH1 L hL e (he.of_le (by norm_num)))) := by
    have hsum_eq : ∑ j : Fin 3, ‖Φ_j j‖ ^ 2 =
        ((2 * L) ^ 3)⁻¹ * ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j φ x‖ ^ 2 := by
      have hi_j : ∀ j : Fin 3, IntegrableOn (fun x => ‖dirDeriv b j φ x‖ ^ 2)
          (boxSetND b3 L) volume := fun j =>
        integrableOn_boxSetND_real_of_continuous_cr b3 L ((hdφ_c j).norm.pow 2)
      rw [Finset.sum_congr rfl fun j _ => hnorm_ind_sq (hdφ_c j), ← Finset.mul_sum,
        ← integral_finsetSum Finset.univ (fun j _ => hi_j j)]
      congr 1
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
        sum_sq_norm_clm_orthonormal b b3 (fderiv ℝ φ x)
    rw [hsum_eq, h1ValNormSq_embH1, h1GradNormSq_embH1]
    have hsq3 : ∀ a₁ a₂ a₃ : ℝ, (a₁ + a₂ + a₃) ^ 2 ≤ 3 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) :=
      fun a₁ a₂ a₃ => by
        nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₂ - a₃), sq_nonneg (a₃ - a₁)]
    have hb3_eq : ∀ j : Fin 3, b3 j = EuclideanSpace.single j (1 : ℝ) := fun j => by
      ext k; simp [b3, EuclideanSpace.basisFun_apply]
    have hpt : ∀ x ∈ boxSetND b3 L,
        ∑ j : Fin 3, ‖dirDeriv b3 j φ x‖ ^ 2 ≤
          Real.exp (Real.sqrt 3 * L * β) *
            (3 * (6 * β ^ 2 * C_max + 3 * K ^ 2 / (4 * c_min)) * (e x) ^ 2 +
              3 * C_max * ∑ j : Fin 3, (gradVec e x j) ^ 2) := fun x hx => by
      have hterm : ∀ j : Fin 3,
          ‖dirDeriv b3 j φ x‖ ^ 2 ≤
            Real.exp (Real.sqrt 3 * L * β) *
              (3 * (2 * β ^ 2 * C_max + K ^ 2 / (4 * c_min)) * (e x) ^ 2 +
                3 * C_max * (gradVec e x j) ^ 2) := fun j => by
        let Q : R3 → ℂ := fun z => cgoPlaneWaveND ζ z * realCondSqrt γ z * (e z : ℂ)
        have hQ_c1 : ContDiff ℝ 1 Q :=
          (((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
            (contDiff_realCondSqrt_C1 hγ hγ_pos)).mul
            (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num)))
        rw [dirDeriv_conj_eq b3 j hQ_c1 x, RCLike.norm_conj]
        have hdQ : dirDeriv b3 j Q x =
            cgoPlaneWaveND ζ x *
              (Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ) +
                ((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x * (e x : ℂ) +
                realCondSqrt γ x * (fderiv ℝ e x (b3 j) : ℂ)) := by
          have heC : DifferentiableAt ℝ (fun z => (e z : ℂ)) x :=
            (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num))).differentiable
              one_ne_zero x
          dsimp only [Q]
          rw [dirDeriv_mul b3 j
            ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
              (contDiff_realCondSqrt_C1 hγ hγ_pos)).differentiable one_ne_zero x) heC,
            dirDeriv_mul b3 j
              (((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).differentiable one_ne_zero x)
              ((contDiff_realCondSqrt_C1 hγ hγ_pos).differentiable one_ne_zero x),
            dirDeriv_cgoPlaneWaveND b3 j ζ x,
            dirDeriv_realCondSqrt_C1 b3 j hγ hγ_pos x,
            dirDeriv_ofReal b3 j (he.of_le (by norm_num))]
          ring
        rw [hdQ, norm_mul, mul_pow]
        have hs_sq : ‖realCondSqrt γ x‖ ^ 2 = γ x := by
          unfold realCondSqrt
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hγ_pos x).le]
        have htri : ‖Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ) +
              ((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x * (e x : ℂ) +
              realCondSqrt γ x * (fderiv ℝ e x (b3 j) : ℂ)‖ ^ 2 ≤
            3 * (2 * β ^ 2 * C_max + K ^ 2 / (4 * c_min)) * (e x) ^ 2 +
              3 * C_max * (gradVec e x j) ^ 2 := by
          have ht1 := norm_add_le
            (Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ) +
              ((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x * (e x : ℂ))
            (realCondSqrt γ x * (fderiv ℝ e x (b3 j) : ℂ))
          have ht2 := norm_add_le
            (Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ))
            (((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x * (e x : ℂ))
          have ht3 : ‖Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ) +
              ((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x * (e x : ℂ) +
              realCondSqrt γ x * (fderiv ℝ e x (b3 j) : ℂ)‖ ^ 2 ≤
            3 * (‖Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ)‖ ^ 2 +
              ‖((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x * (e x : ℂ)‖ ^ 2 +
              ‖realCondSqrt γ x * (fderiv ℝ e x (b3 j) : ℂ)‖ ^ 2) :=
            (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2).trans (hsq3 _ _ _)
          have hA : ‖Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ)‖ ^ 2 ≤
              2 * β ^ 2 * C_max * (e x) ^ 2 := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, mul_pow, mul_pow, hs_sq, sq_abs]
            have hz := norm_evalRND_rotCgoVec3D_le ξ hs θ hσ (b3 j) (b3.orthonormal.1 j)
            have hz2 : ‖evalRND ζ (b3 j)‖ ^ 2 ≤ 2 * β ^ 2 := by
              calc _ ≤ (Real.sqrt 2 * β) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
                _ = 2 * β ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hz2 (hbnd x).2 (hγ_pos x).le (by positivity)) (sq_nonneg _)
          have hB : ‖((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) *
                realCondSqrt γ x * (e x : ℂ)‖ ^ 2 ≤
              (K ^ 2 / (4 * c_min)) * (e x) ^ 2 := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hs_sq]
            have h1 : (fderiv ℝ γ x (b3 j) / (2 * γ x)) ^ 2 * γ x =
                (fderiv ℝ γ x (b3 j)) ^ 2 / (4 * γ x) := by
              field_simp [(hγ_pos x).ne']; ring
            rw [h1]
            have h2 : (fderiv ℝ γ x (b3 j)) ^ 2 / (4 * γ x) ≤ K ^ 2 / (4 * c_min) := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith [(hbnd x).1])
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgrad x j) 2
            exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          have hC : ‖realCondSqrt γ x * (fderiv ℝ e x (b3 j) : ℂ)‖ ^ 2 ≤
              C_max * (gradVec e x j) ^ 2 := by
            rw [norm_mul, mul_pow, hs_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            unfold gradVec; rw [← hb3_eq j]
            exact mul_le_mul_of_nonneg_right (hbnd x).2 (sq_nonneg _)
          linarith
        exact mul_le_mul (hexp_sq x hx) htri (sq_nonneg _) (Real.exp_nonneg _)
      calc ∑ j : Fin 3, ‖dirDeriv b3 j φ x‖ ^ 2
          ≤ ∑ j : Fin 3, Real.exp (Real.sqrt 3 * L * β) *
              (3 * (2 * β ^ 2 * C_max + K ^ 2 / (4 * c_min)) * (e x) ^ 2 +
                3 * C_max * (gradVec e x j) ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = _ := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    have hi_lhs : IntegrableOn (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j φ x‖ ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous_cr b3 L (continuous_finsetSum _ fun j _ =>
        (((ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp
          (hφ.continuous_fderiv one_ne_zero)).norm).pow 2)
    have hi_e : IntegrableOn (fun x => (e x) ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous_cr b3 L (he.continuous.pow 2)
    have hi_ge : IntegrableOn (fun x => ∑ j : Fin 3, (gradVec e x j) ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous_cr b3 L (continuous_finsetSum Finset.univ fun j _ =>
        (continuous_gradVec_coord_h1 (he.of_le (by norm_num)) j).pow 2)
    let c_e : ℝ := 3 * (6 * β ^ 2 * C_max + 3 * K ^ 2 / (4 * c_min))
    have hi_em : IntegrableOn (fun x => c_e * (e x) ^ 2) (boxSetND b3 L) volume :=
      hi_e.const_mul c_e
    have hi_gem : IntegrableOn (fun x => 3 * C_max * ∑ j : Fin 3, (gradVec e x j) ^ 2)
        (boxSetND b3 L) volume := hi_ge.const_mul (3 * C_max)
    have hi_rhs : IntegrableOn (fun x => Real.exp (Real.sqrt 3 * L * β) *
        (c_e * (e x) ^ 2 + 3 * C_max * ∑ j : Fin 3, (gradVec e x j) ^ 2))
        (boxSetND b3 L) volume := (hi_em.add hi_gem).const_mul _
    have hmono := setIntegral_mono_on hi_lhs hi_rhs (measurableSet_boxSetND b3 L) hpt
    rw [integral_const_mul, integral_add hi_em hi_gem,
      integral_const_mul, integral_const_mul] at hmono
    calc _ ≤ ((2 * L) ^ 3)⁻¹ * (Real.exp (Real.sqrt 3 * L * β) *
            (3 * (6 * β ^ 2 * C_max + 3 * K ^ 2 / (4 * c_min)) *
                (∫ x in boxSetND b3 L, (e x) ^ 2) +
              3 * C_max * ∫ x in boxSetND b3 L, ∑ j : Fin 3, (gradVec e x j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = _ := by ring
  have hcomb : ‖Φ_ω‖ ^ 2 ≤ K_sq * ‖embH1 L hL e (he.of_le (by norm_num))‖ ^ 2 := by
    rw [h1_norm_sq_eq]
    have hv_nn : 0 ≤ h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) := sq_nonneg _
    have hg_nn : 0 ≤ h1GradNormSq L (embH1 L hL e (he.of_le (by norm_num))) := sq_nonneg _
    have hfac : 0 ≤ ((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) := by positivity
    have hA_le : 25 * β ^ 2 * C_max + 6 * (6 * β ^ 2 * C_max + 3 * K ^ 2 / (4 * c_min)) ≤
        25 * β ^ 2 * C_max + 6 * (6 * β ^ 2 * C_max + 3 * K ^ 2 / (4 * c_min) + C_max) := by
      linarith
    have hB_le : 6 * C_max ≤
        25 * β ^ 2 * C_max + 6 * (6 * β ^ 2 * C_max + 3 * K ^ 2 / (4 * c_min) + C_max) := by
      have : 0 ≤ 25 * β ^ 2 * C_max + 6 * (6 * β ^ 2 * C_max + 3 * K ^ 2 / (4 * c_min)) := by
        positivity
      linarith
    calc ‖Φ_ω‖ ^ 2
        ≤ 25 * β ^ 2 * (((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) * C_max *
              h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num)))) +
          2 * (((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) *
            (3 * (6 * β ^ 2 * C_max + 3 * K ^ 2 / (4 * c_min)) *
                h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) +
              3 * C_max * h1GradNormSq L (embH1 L hL e (he.of_le (by norm_num))))) := by
          linarith [mul_le_mul_of_nonneg_left hφ_L2 (by positivity : 0 ≤ 25 * β ^ 2),
            mul_le_mul_of_nonneg_left hdφ_L2 (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) *
            ((25 * β ^ 2 * C_max + 6 * (6 * β ^ 2 * C_max + 3 * K ^ 2 / (4 * c_min))) *
                h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) +
              (6 * C_max) * h1GradNormSq L (embH1 L hL e (he.of_le (by norm_num)))) := by ring
      _ ≤ K_sq * (h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) +
            h1GradNormSq L (embH1 L hL e (he.of_le (by norm_num)))) := by
          dsimp only [K_sq]
          rw [mul_assoc (((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β))]
          refine mul_le_mul_of_nonneg_left ?_ hfac
          conv_rhs => rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hA_le hv_nn)
            (mul_le_mul_of_nonneg_right hB_le hg_nn)
  have hrt := Real.sqrt_le_sqrt hcomb
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity : 0 ≤ K_sq),
    Real.sqrt_sq (norm_nonneg _)] at hrt

/-- **Box-Integral Split for the `r`-Independent LHS Operator & Scale-`r` RHS Source:**
integrates `a_r = mollify3D r a` by parts ONLY on the source term (`1`), keeping the `ψ`
potential terms 100% independent of `r`! -/
private lemma cr_weak_pairing_box_split_3D (ξ : R3) {L s r : ℝ} (hL : 0 < L) (_hr : 0 < r)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x)
    (ha_r_c2 : ∀ k : Fin 3, ContDiff ℝ 2 (mollify3D r (b3GradLog γ k)))
    (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    {e : R3 → ℝ} (he : ContDiff ℝ 2 e) (hbe : VanishesBoxBdryR L e) :
    let b := rotFrame3D ξ θ
    let ζ := rotCgoVec3D ξ s θ σ
    let ψ := tauFinRem3D b L τ F c
    let v := tauFinWave3D ξ s θ σ L τ F c
    let u := fun x => (realCondSqrt γ x)⁻¹ * v x
    let φ : R3 → ℂ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ x * (e x : ℂ))
    let a_r : Fin 3 → R3 → ℝ := fun k => mollify3D r (b3GradLog γ k)
    let a_b : Fin 3 → R3 → ℝ := fun j x => ∑ k : Fin 3, ⟪b3 k, b j⟫ * b3GradLog γ k x
    let a_sq : R3 → ℝ := fun x => ∑ k : Fin 3, (b3GradLog γ k x) ^ 2
    let d_b : Fin 3 → R3 → ℝ := fun j x =>
      ∑ k : Fin 3, ⟪b3 k, b j⟫ * (b3GradLog γ k x - a_r k x)
    let q_sm : R3 → ℝ := fun x =>
      (∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k)) + ∑ k : Fin 3, (b3GradLog γ k x) ^ 2
    ∫ x in boxSetND b3 L, (γ x : ℂ) *
        ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ) =
      (∫ x in boxSetND b3 L, conj (φ x) *
          ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x) +
      (∫ x in boxSetND b3 L, conj (φ x) * ((a_sq x : ℂ) * ψ x)) -
      (∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * ((a_b j x : ℂ) * ψ x)) -
      (∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (φ x) * ((a_b j x : ℂ) * dirDeriv b j ψ x)) +
      (∫ x in boxSetND b3 L, conj (φ x) * (q_sm x : ℂ)) -
      (∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * (d_b j x : ℂ)) := by
  intro b ζ ψ v u φ a_r a_b a_sq d_b q_sm
  let Q : R3 → ℂ := fun x => cgoPlaneWaveND ζ x * realCondSqrt γ x * (e x : ℂ)
  have hQ_eq : ∀ x, conj (φ x) = Q x := fun x => by simp [φ, Q]
  have hQ_c1 : ContDiff ℝ 1 Q :=
    (((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul (contDiff_realCondSqrt_C1 hγ hγ_pos)).mul
      (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num)))
  have hφ_c1 : ContDiff ℝ 1 φ := Complex.conjCLE.contDiff.comp hQ_c1
  have hu_c1 : ContDiff ℝ 1 u :=
    (contDiff_inv_realCondSqrt_C1 hγ hγ_pos).mul
      ((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num))
  have hψ_c2 : ContDiff ℝ 2 ψ := (contDiff_tauFinRem3D b L τ F c).of_le (by simp)
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ_c2.of_le (by norm_num)
  have hQ_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Q (boxPoint b3 k (L / 2) y) = 0 ∧ Q (boxPoint b3 k (-L / 2) y) = 0 := fun k y hy => by
    obtain ⟨hp, hn⟩ := hbe k y hy
    exact ⟨by simp [Q, hp], by simp [Q, hn]⟩
  let z_j : Fin 3 → ℂ := fun j => Complex.I * evalRND ζ (b j)
  have hz_sum_sq : ∑ j : Fin 3, (z_j j) ^ 2 = 0 := by
    have ⟨he0, he1, he2⟩ := evalRND_rotCgoVec3D_frame ξ s θ σ
    rw [Fin.sum_univ_three]
    dsimp only [z_j]
    rw [he0, he1, he2]
    have hβ2 : (cgoBetaND ξ s) ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := by
      unfold cgoBetaND; exact Real.sq_sqrt (by positivity)
    have hβ2C : ((cgoBetaND ξ s : ℂ)) ^ 2 = (s : ℂ) ^ 2 + (‖ξ‖ : ℂ) ^ 2 / 4 := by
      exact_mod_cast hβ2
    have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      calc (Complex.I : ℂ) ^ 4 = ((Complex.I : ℂ) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hI2]; norm_num
    push_cast
    linear_combination ((‖ξ‖ : ℂ) ^ 2 / 4 + (σ : ℂ) ^ 2 * (s : ℂ) ^ 2) * hI2 +
      ((σ : ℂ) ^ 2 * ((cgoBetaND ξ s : ℂ)) ^ 2) * hI4 + (σ : ℂ) ^ 2 * hβ2C +
      ((‖ξ‖ : ℂ) ^ 2 / 4) * hσC
  have hab_dir : ∀ (j : Fin 3) (x : R3), a_b j x = fderiv ℝ γ x (b j) / (2 * γ x) := fun j x => by
    have hexp : b j = ∑ k : Fin 3, ⟪b3 k, b j⟫ • b3 k := by
      have h := (b3.sum_repr' (b j)).symm
      simpa [b3.repr_apply_apply] using h
    dsimp only [a_b, b3GradLog]
    conv_rhs => rw [hexp]
    rw [map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]; ring
  let ar_b : Fin 3 → R3 → ℝ := fun j x => ∑ k : Fin 3, ⟪b3 k, b j⟫ * a_r k x
  have ha_split : ∀ (j : Fin 3) (x : R3), a_b j x = ar_b j x + d_b j x := fun j x => by
    dsimp only [a_b, ar_b, d_b]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have ha_sq_eq : ∀ x : R3, ∑ j : Fin 3, (a_b j x) ^ 2 = a_sq x := fun x => by
    let T : R3 →L[ℝ] ℂ :=
      ((2 * γ x)⁻¹ : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ γ x))
    have hT := sum_clm_mul_orthonormal b b3 T T
    have hl : ∑ j : Fin 3, T (b j) * T (b j) = ((∑ j : Fin 3, (a_b j x) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [T, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, hab_dir]
      push_cast; ring
    have hr : ∑ k : Fin 3, T (b3 k) * T (b3 k) = ((a_sq x : ℝ) : ℂ) := by
      dsimp only [a_sq]; rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [T, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        smul_eq_mul, b3GradLog]
      push_cast; ring
    rw [hl, hr] at hT
    exact Complex.ofReal_injective hT
  have hdiv_ar : ∀ x : R3, ∑ j : Fin 3, fderiv ℝ (ar_b j) x (b j) =
      ∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k) := fun x => by
    have hfd_ar : ∀ j : Fin 3, fderiv ℝ (ar_b j) x (b j) =
        ∑ k : Fin 3, ⟪b3 k, b j⟫ * fderiv ℝ (a_r k) x (b j) := fun j => by
      have hsum : ar_b j = ∑ k : Fin 3, fun z => ⟪b3 k, b j⟫ * a_r k z := by
        funext z; simp [ar_b]
      have h1 : HasFDerivAt (ar_b j)
          (∑ k : Fin 3, ⟪b3 k, b j⟫ • fderiv ℝ (a_r k) x) x := by
        rw [hsum]
        exact HasFDerivAt.sum fun k _ =>
          (((ha_r_c2 k).differentiable (by norm_num) x).hasFDerivAt).const_mul _
      rw [h1.fderiv, sum_apply]
      refine Finset.sum_congr rfl fun k _ => by simp
    simp_rw [hfd_ar]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : b3 k = ∑ j : Fin 3, ⟪b3 k, b j⟫ • b j := by
      have h := (b.sum_repr' (b3 k)).symm
      simpa [b.repr_apply_apply, real_inner_comm] using h
    conv_rhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  -- Pointwise identity keeping `a_b` unsplit on `ψ` and splitting `a_b = ar_b + d_b` on `1`
  have hpt_alg : ∀ x : R3,
      (γ x : ℂ) * ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ) =
        (∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
            z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)) +
        ((a_sq x : ℂ) * ψ x * Q x) -
        (∑ j : Fin 3, (a_b j x : ℂ) * ψ x * dirDeriv b j Q x) -
        (∑ j : Fin 3, (a_b j x : ℂ) * dirDeriv b j ψ x * Q x) +
        (∑ j : Fin 3, (-(ar_b j x : ℂ) * dirDeriv b j Q x)) +
        ((a_sq x : ℂ) * Q x) -
        (∑ j : Fin 3, (d_b j x : ℂ) * dirDeriv b j Q x) := fun x => by
    have hrot : ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ) =
        ∑ j : Fin 3, dirDeriv b j u x * (fderiv ℝ e x (b j) : ℂ) :=
      sum_clm_mul_orthonormal b3 b (fderiv ℝ u x) (Complex.ofRealCLM.comp (fderiv ℝ e x))
    rw [hrot, Finset.mul_sum]
    have hterm : ∀ j : Fin 3,
        (γ x : ℂ) * (dirDeriv b j u x * (fderiv ℝ e x (b j) : ℂ)) =
          (dirDeriv b j ψ x * dirDeriv b j Q x +
            z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x) -
          (z_j j) ^ 2 * (1 + ψ x) * Q x +
          ((a_b j x) ^ 2 : ℝ) * ψ x * Q x -
          (a_b j x : ℂ) * ψ x * dirDeriv b j Q x -
          (a_b j x : ℂ) * dirDeriv b j ψ x * Q x +
          (-(ar_b j x : ℂ) * dirDeriv b j Q x) +
          ((a_b j x) ^ 2 : ℝ) * Q x -
          (d_b j x : ℂ) * dirDeriv b j Q x := fun j => by
      have hdu : dirDeriv b j u x =
          (realCondSqrt γ x)⁻¹ * cgoPlaneWaveND ζ x *
            (dirDeriv b j ψ x + (z_j j - (a_b j x : ℂ)) * (1 + ψ x)) := by
        dsimp only [u, v, tauFinWave3D]
        have hdv : dirDeriv b j (fun z => cgoPlaneWaveND ζ z * (1 + ψ z)) x =
            cgoPlaneWaveND ζ x * (z_j j * (1 + ψ x) + dirDeriv b j ψ x) := by
          rw [dirDeriv_mul b j ((contDiff_cgoPlaneWaveND ζ).differentiable (by norm_num) x)
            ((contDiff_const.add hψ_c1).differentiable one_ne_zero x),
            dirDeriv_cgoPlaneWaveND b j ζ x,
            dirDeriv_add b j (differentiableAt_const (1 : ℂ))
              (hψ_c1.differentiable one_ne_zero x),
            show dirDeriv b j (fun _ : R3 => (1 : ℂ)) x = 0 by
              unfold dirDeriv; rw [fderiv_const_apply]; rfl,
            zero_add]
          dsimp only [z_j]; ring
        rw [dirDeriv_mul b j
          ((contDiff_inv_realCondSqrt_C1 hγ hγ_pos).differentiable one_ne_zero x)
          ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul (contDiff_const.add hψ_c1)
            ).differentiable one_ne_zero x),
          dirDeriv_inv_realCondSqrt_C1 b j hγ hγ_pos x, hdv, hab_dir j x]
        ring
      have hdQ : dirDeriv b j Q x =
          cgoPlaneWaveND ζ x * realCondSqrt γ x * (fderiv ℝ e x (b j) : ℂ) +
            (z_j j + (a_b j x : ℂ)) * Q x := by
        have heC : DifferentiableAt ℝ (fun z => (e z : ℂ)) x :=
          (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num))).differentiable one_ne_zero x
        dsimp only [Q]
        rw [dirDeriv_mul b j
          ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
            (contDiff_realCondSqrt_C1 hγ hγ_pos)).differentiable one_ne_zero x) heC,
          dirDeriv_mul b j
            (((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).differentiable one_ne_zero x)
            ((contDiff_realCondSqrt_C1 hγ hγ_pos).differentiable one_ne_zero x),
          dirDeriv_cgoPlaneWaveND b j ζ x,
          dirDeriv_realCondSqrt_C1 b j hγ hγ_pos x,
          dirDeriv_ofReal b j (he.of_le (by norm_num)), hab_dir j x]
        dsimp only [z_j]; ring
      have hsq : (γ x : ℂ) * (realCondSqrt γ x)⁻¹ = realCondSqrt γ x := by
        have hs2 : realCondSqrt γ x * realCondSqrt γ x = (γ x : ℂ) := by
          unfold realCondSqrt
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hγ_pos x).le]
        have hne := realCondSqrt_ne_zero hγ_pos x
        rw [← hs2, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      have ha_c : (a_b j x : ℂ) = (ar_b j x : ℂ) + (d_b j x : ℂ) := by
        exact_mod_cast ha_split j x
      have hfac : (γ x : ℂ) * (dirDeriv b j u x * (fderiv ℝ e x (b j) : ℂ)) =
          (dirDeriv b j ψ x + (z_j j - (a_b j x : ℂ)) * (1 + ψ x)) *
            (cgoPlaneWaveND ζ x * realCondSqrt γ x * (fderiv ℝ e x (b j) : ℂ)) := by
        rw [hdu]
        calc _ = ((γ x : ℂ) * (realCondSqrt γ x)⁻¹) * cgoPlaneWaveND ζ x *
              (dirDeriv b j ψ x + (z_j j - (a_b j x : ℂ)) * (1 + ψ x)) *
              (fderiv ℝ e x (b j) : ℂ) := by ring
          _ = _ := by rw [hsq]; ring
      have he_sub : cgoPlaneWaveND ζ x * realCondSqrt γ x * (fderiv ℝ e x (b j) : ℂ) =
          dirDeriv b j Q x - (z_j j + (a_b j x : ℂ)) * Q x := by
        linear_combination -hdQ
      rw [hfac, he_sub, Complex.ofReal_pow]
      linear_combination -(dirDeriv b j Q x) * ha_c
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hz0 : ∑ j : Fin 3, (z_j j) ^ 2 * (1 + ψ x) * Q x = 0 := by
      have h1 : ∑ j : Fin 3, (z_j j) ^ 2 * (1 + ψ x) * Q x =
          (∑ j : Fin 3, (z_j j) ^ 2) * ((1 + ψ x) * Q x) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hz_sum_sq, zero_mul]
    have ha2ψ : ∑ j : Fin 3, ((a_b j x) ^ 2 : ℝ) * ψ x * Q x = (a_sq x : ℂ) * ψ x * Q x := by
      have h1 : ∑ j : Fin 3, ((a_b j x) ^ 2 : ℝ) * ψ x * Q x =
          ((∑ j : Fin 3, (a_b j x) ^ 2 : ℝ) : ℂ) * (ψ x * Q x) := by
        rw [Complex.ofReal_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, ha_sq_eq x]; ring
    have ha21 : ∑ j : Fin 3, ((a_b j x) ^ 2 : ℝ) * Q x = (a_sq x : ℂ) * Q x := by
      have h1 : ∑ j : Fin 3, ((a_b j x) ^ 2 : ℝ) * Q x =
          ((∑ j : Fin 3, (a_b j x) ^ 2 : ℝ) : ℂ) * Q x := by
        rw [Complex.ofReal_sum, Finset.sum_mul]
      rw [h1, ha_sq_eq x]
    rw [hz0, ha2ψ, ha21]; ring
  -- Integrate the principal part by parts
  have hprinc_ibp :
      ∫ x in boxSetND b3 L, ∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
          z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x) =
        ∫ x in boxSetND b3 L, Q x *
          ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x := by
    have hdψ_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (dirDeriv b j ψ) := fun j =>
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp
        ((contDiff_succ_iff_fderiv (n := 1)).mp hψ_c2).2.2)
    have hdQ_c : ∀ j : Fin 3, Continuous (dirDeriv b j Q) := fun j =>
      (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hQ_c1.continuous_fderiv one_ne_zero)
    have hterm_ibp : ∀ j : Fin 3,
        ∫ x in boxSetND b3 L, (dirDeriv b j ψ x * dirDeriv b j Q x +
            z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x) =
          ∫ x in boxSetND b3 L, Q x *
            (-dirDeriv b j (dirDeriv b j ψ) x - 2 * z_j j * dirDeriv b j ψ x) := fun j => by
      have hi1 : IntegrableOn (fun x => dirDeriv b j ψ x * dirDeriv b j Q x) (boxSetND b3 L)
          volume :=
        integrableOn_boxSetND_of_continuous b3 L ((hdψ_c1 j).continuous.mul (hdQ_c j))
      have hi2 : IntegrableOn (fun x => z_j j * (1 + ψ x) * dirDeriv b j Q x) (boxSetND b3 L)
          volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((continuous_const.mul (continuous_const.add hψ_c1.continuous)).mul (hdQ_c j))
      have hi3 : IntegrableOn (fun x => z_j j * dirDeriv b j ψ x * Q x) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((continuous_const.mul (hdψ_c1 j).continuous).mul hQ_c1.continuous)
      have hi12 : IntegrableOn (fun x => dirDeriv b j ψ x * dirDeriv b j Q x +
          z_j j * (1 + ψ x) * dirDeriv b j Q x) (boxSetND b3 L) volume := hi1.add hi2
      rw [integral_sub hi12 hi3, integral_add hi1 hi2]
      have hibp1 : ∫ x in boxSetND b3 L, dirDeriv b j ψ x * dirDeriv b j Q x =
          -∫ x in boxSetND b3 L, dirDeriv b j (dirDeriv b j ψ) x * Q x :=
        box_ibp_C1_vec_3D hL (b j) (hdψ_c1 j) hQ_c1 hQ_bdry
      have hibp2 : ∫ x in boxSetND b3 L, z_j j * (1 + ψ x) * dirDeriv b j Q x =
          -∫ x in boxSetND b3 L, z_j j * dirDeriv b j ψ x * Q x := by
        have h := box_ibp_C1_vec_3D hL (b j) (u := fun z => z_j j * (1 + ψ z))
          (contDiff_const.mul (contDiff_const.add hψ_c1)) hQ_c1 hQ_bdry
        refine h.trans ?_
        congr 1
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
        have hd : fderiv ℝ (fun z => z_j j * (1 + ψ z)) x (b j) = z_j j * dirDeriv b j ψ x := by
          have h1 := dirDeriv_const_mul b j (z_j j)
            (((contDiff_const (c := (1 : ℂ))).add hψ_c1).differentiable one_ne_zero x)
          have h2 := dirDeriv_add b j (differentiableAt_const (1 : ℂ))
            (hψ_c1.differentiable one_ne_zero x)
          have h3 : dirDeriv b j (fun _ : R3 => (1 : ℂ)) x = 0 := by
            unfold dirDeriv; rw [fderiv_const_apply]; rfl
          unfold dirDeriv at h1 h2 h3 ⊢; rw [h1, h2, h3, zero_add]
        rw [hd]
      rw [hibp1, hibp2]
      have hid2 : IntegrableOn (fun x => dirDeriv b j (dirDeriv b j ψ) x * Q x)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          (((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
            ((hdψ_c1 j).continuous_fderiv one_ne_zero)).mul hQ_c1.continuous)
      have hid2n : IntegrableOn (fun x => -(dirDeriv b j (dirDeriv b j ψ) x * Q x))
          (boxSetND b3 L) volume := hid2.neg
      have hi3n : IntegrableOn (fun x => -(z_j j * dirDeriv b j ψ x * Q x))
          (boxSetND b3 L) volume := hi3.neg
      have hcomb : IntegrableOn (fun x => -(dirDeriv b j (dirDeriv b j ψ) x * Q x) +
          -(z_j j * dirDeriv b j ψ x * Q x)) (boxSetND b3 L) volume := hid2n.add hi3n
      rw [← integral_neg, ← integral_neg, ← integral_add hid2n hi3n, ← integral_sub hcomb hi3]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
    have hi_sum : ∀ j : Fin 3, IntegrableOn (fun x => dirDeriv b j ψ x * dirDeriv b j Q x +
        z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)
        (boxSetND b3 L) volume := fun j =>
      integrableOn_boxSetND_of_continuous b3 L
        ((((hdψ_c1 j).continuous.mul (hdQ_c j)).add
          ((continuous_const.mul (continuous_const.add hψ_c1.continuous)).mul (hdQ_c j))).sub
          ((continuous_const.mul (hdψ_c1 j).continuous).mul hQ_c1.continuous))
    have hi_rhs : ∀ j : Fin 3, IntegrableOn (fun x => Q x *
        (-dirDeriv b j (dirDeriv b j ψ) x - 2 * z_j j * dirDeriv b j ψ x))
        (boxSetND b3 L) volume := fun j =>
      integrableOn_boxSetND_of_continuous b3 L
        (hQ_c1.continuous.mul
          ((((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
            ((hdψ_c1 j).continuous_fderiv one_ne_zero)).neg).sub
            (continuous_const.mul (hdψ_c1 j).continuous)))
    rw [integral_finsetSum _ (fun j _ => hi_sum j), Finset.sum_congr rfl (fun j _ => hterm_ibp j),
      ← integral_finsetSum _ (fun j _ => hi_rhs j)]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hdd : ∀ j : Fin 3, dirDeriv b j (dirDeriv b j ψ) x =
        ∑ n ∈ F, -((tauFreq3D L τ n j : ℂ)) ^ 2 * c n * tauMode3D b L τ n x := fun j => by
      have heq : dirDeriv b j ψ =
          tauFinRem3D b L τ F (fun n => Complex.I * (tauFreq3D L τ n j : ℂ) * c n) :=
        funext fun z => dirDeriv_tauFinRem3D b L τ F c j z
      rw [heq, dirDeriv_tauFinRem3D]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination ((tauFreq3D L τ n j : ℂ) ^ 2 * c n * tauMode3D b L τ n x) * hI2
    have hsym_pt : ∀ j : Fin 3,
        -dirDeriv b j (dirDeriv b j ψ) x - 2 * z_j j * dirDeriv b j ψ x =
          ∑ n ∈ F, (((tauFreq3D L τ n j : ℂ)) ^ 2 +
            2 * evalRND ζ (b j) * (tauFreq3D L τ n j : ℂ)) * c n * tauMode3D b L τ n x :=
        fun j => by
      rw [hdd j, dirDeriv_tauFinRem3D, ← Finset.sum_neg_distrib, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [z_j]
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination -2 * (evalRND ζ (b j) * (tauFreq3D L τ n j : ℂ) * c n *
        tauMode3D b L τ n x) * hI2
    simp_rw [hsym_pt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [htEig3D_eq_sum, Finset.sum_mul, Finset.sum_mul]
  -- Integrate ONLY the `1`-source `ar_b` term by parts
  have har_b_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (ar_b j) := fun j =>
    ContDiff.sum (s := Finset.univ) fun k _ =>
      contDiff_const.mul ((ha_r_c2 k).of_le (by norm_num))
  have har_ibp :
      ∫ x in boxSetND b3 L, ∑ j : Fin 3, (-(ar_b j x : ℂ) * dirDeriv b j Q x) =
        ∫ x in boxSetND b3 L, ((∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k) : ℝ) : ℂ) * Q x := by
    have har_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun z => (ar_b j z : ℂ)) := fun j =>
      Complex.ofRealCLM.contDiff.comp (har_b_c1 j)
    have hdQ_c : ∀ j : Fin 3, Continuous (dirDeriv b j Q) := fun j =>
      (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hQ_c1.continuous_fderiv one_ne_zero)
    have hterm_ar : ∀ j : Fin 3,
        ∫ x in boxSetND b3 L, (-(ar_b j x : ℂ) * dirDeriv b j Q x) =
          ∫ x in boxSetND b3 L, (fderiv ℝ (ar_b j) x (b j) : ℂ) * Q x := fun j => by
      have h1 := box_ibp_C1_vec_3D hL (b j) (har_c1 j) hQ_c1 hQ_bdry
      have hneg : ∫ x in boxSetND b3 L, (-(ar_b j x : ℂ) * dirDeriv b j Q x) =
          -∫ x in boxSetND b3 L, (ar_b j x : ℂ) * fderiv ℝ Q x (b j) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
          unfold dirDeriv; ring
      rw [hneg, h1, neg_neg]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      have hd : fderiv ℝ (fun z => (ar_b j z : ℂ)) x (b j) = (fderiv ℝ (ar_b j) x (b j) : ℂ) :=
        dirDeriv_ofReal b j (har_b_c1 j) x
      rw [hd]
    have hi_ar1 : ∀ j : Fin 3, IntegrableOn (fun x => -(ar_b j x : ℂ) * dirDeriv b j Q x)
        (boxSetND b3 L) volume := fun j =>
      integrableOn_boxSetND_of_continuous b3 L ((har_c1 j).continuous.neg.mul (hdQ_c j))
    have hi_ar2 : ∀ j : Fin 3, IntegrableOn (fun x => (fderiv ℝ (ar_b j) x (b j) : ℂ) * Q x)
        (boxSetND b3 L) volume := fun j =>
      integrableOn_boxSetND_of_continuous b3 L
        ((Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp
          ((har_b_c1 j).continuous_fderiv one_ne_zero))).mul hQ_c1.continuous)
    rw [integral_finsetSum _ (fun j _ => hi_ar1 j), Finset.sum_congr rfl (fun j _ => hterm_ar j),
      ← integral_finsetSum _ (fun j _ => hi_ar2 j)]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hdiv_ar x]
  -- Combine all 7 pieces
  have ha_b_c : ∀ j : Fin 3, Continuous (a_b j) := fun j =>
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_b3GradLog hγ hγ_pos k)
  have ha_sq_c : Continuous a_sq :=
    continuous_finsetSum _ fun k _ => (continuous_b3GradLog hγ hγ_pos k).pow 2
  have hd_b_c : ∀ j : Fin 3, Continuous (d_b j) := fun j =>
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_b3GradLog hγ hγ_pos k).sub (ha_r_c2 k).continuous)
  have hdQ_c : ∀ j : Fin 3, Continuous (dirDeriv b j Q) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hQ_c1.continuous_fderiv one_ne_zero)
  have hdψ_c : ∀ j : Fin 3, Continuous (dirDeriv b j ψ) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hψ_c1.continuous_fderiv one_ne_zero)
  have hi_1 : IntegrableOn (fun x => ∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
      z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun j _ =>
      (((hdψ_c j).mul (hdQ_c j)).add
        ((continuous_const.mul (continuous_const.add hψ_c1.continuous)).mul (hdQ_c j))).sub
        ((continuous_const.mul (hdψ_c j)).mul hQ_c1.continuous))
  have hi_2 : IntegrableOn (fun x => (a_sq x : ℂ) * ψ x * Q x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      (((Complex.continuous_ofReal.comp ha_sq_c).mul hψ_c1.continuous).mul hQ_c1.continuous)
  have hi_3j : ∀ j : Fin 3, IntegrableOn (fun x => (a_b j x : ℂ) * ψ x * dirDeriv b j Q x)
      (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuous b3 L
      (((Complex.continuous_ofReal.comp (ha_b_c j)).mul hψ_c1.continuous).mul (hdQ_c j))
  have hi_4j : ∀ j : Fin 3, IntegrableOn (fun x => (a_b j x : ℂ) * dirDeriv b j ψ x * Q x)
      (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuous b3 L
      (((Complex.continuous_ofReal.comp (ha_b_c j)).mul (hdψ_c j)).mul hQ_c1.continuous)
  have hi_5 : IntegrableOn (fun x => ∑ j : Fin 3, (-(ar_b j x : ℂ) * dirDeriv b j Q x))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_ofReal.comp (har_b_c1 j).continuous).neg.mul (hdQ_c j))
  have hi_6 : IntegrableOn (fun x => (a_sq x : ℂ) * Q x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      ((Complex.continuous_ofReal.comp ha_sq_c).mul hQ_c1.continuous)
  have hi_7j : ∀ j : Fin 3, IntegrableOn (fun x => (d_b j x : ℂ) * dirDeriv b j Q x)
      (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuous b3 L
      ((Complex.continuous_ofReal.comp (hd_b_c j)).mul (hdQ_c j))
  have hi_3 : IntegrableOn (fun x => ∑ j : Fin 3, (a_b j x : ℂ) * ψ x * dirDeriv b j Q x)
      (boxSetND b3 L) volume := integrable_finsetSum Finset.univ (fun j _ => hi_3j j)
  have hi_4 : IntegrableOn (fun x => ∑ j : Fin 3, (a_b j x : ℂ) * dirDeriv b j ψ x * Q x)
      (boxSetND b3 L) volume := integrable_finsetSum Finset.univ (fun j _ => hi_4j j)
  have hi_7 : IntegrableOn (fun x => ∑ j : Fin 3, (d_b j x : ℂ) * dirDeriv b j Q x)
      (boxSetND b3 L) volume := integrable_finsetSum Finset.univ (fun j _ => hi_7j j)
  have hi_12 : IntegrableOn (fun x =>
      (∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
        z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)) +
      (a_sq x : ℂ) * ψ x * Q x) (boxSetND b3 L) volume := hi_1.add hi_2
  have hi_123 : IntegrableOn (fun x =>
      (∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
        z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)) +
      (a_sq x : ℂ) * ψ x * Q x -
      ∑ j : Fin 3, (a_b j x : ℂ) * ψ x * dirDeriv b j Q x) (boxSetND b3 L) volume :=
    hi_12.sub hi_3
  have hi_1234 : IntegrableOn (fun x =>
      (∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
        z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)) +
      (a_sq x : ℂ) * ψ x * Q x -
      (∑ j : Fin 3, (a_b j x : ℂ) * ψ x * dirDeriv b j Q x) -
      ∑ j : Fin 3, (a_b j x : ℂ) * dirDeriv b j ψ x * Q x) (boxSetND b3 L) volume :=
    hi_123.sub hi_4
  have hi_12345 : IntegrableOn (fun x =>
      (∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
        z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)) +
      (a_sq x : ℂ) * ψ x * Q x -
      (∑ j : Fin 3, (a_b j x : ℂ) * ψ x * dirDeriv b j Q x) -
      (∑ j : Fin 3, (a_b j x : ℂ) * dirDeriv b j ψ x * Q x) +
      ∑ j : Fin 3, (-(ar_b j x : ℂ) * dirDeriv b j Q x)) (boxSetND b3 L) volume :=
    hi_1234.add hi_5
  have hi_123456 : IntegrableOn (fun x =>
      (∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
        z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)) +
      (a_sq x : ℂ) * ψ x * Q x -
      (∑ j : Fin 3, (a_b j x : ℂ) * ψ x * dirDeriv b j Q x) -
      (∑ j : Fin 3, (a_b j x : ℂ) * dirDeriv b j ψ x * Q x) +
      (∑ j : Fin 3, (-(ar_b j x : ℂ) * dirDeriv b j Q x)) +
      (a_sq x : ℂ) * Q x) (boxSetND b3 L) volume := hi_12345.add hi_6
  have hrw : ∫ x in boxSetND b3 L, (γ x : ℂ) *
        ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ) =
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
          z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)) +
      (∫ x in boxSetND b3 L, (a_sq x : ℂ) * ψ x * Q x) -
      (∑ j : Fin 3, ∫ x in boxSetND b3 L, (a_b j x : ℂ) * ψ x * dirDeriv b j Q x) -
      (∑ j : Fin 3, ∫ x in boxSetND b3 L, (a_b j x : ℂ) * dirDeriv b j ψ x * Q x) +
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, (-(ar_b j x : ℂ) * dirDeriv b j Q x)) +
      (∫ x in boxSetND b3 L, (a_sq x : ℂ) * Q x) -
      (∑ j : Fin 3, ∫ x in boxSetND b3 L, (d_b j x : ℂ) * dirDeriv b j Q x) := by
    rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) (fun x _ => hpt_alg x),
      integral_sub hi_123456 hi_7, integral_add hi_12345 hi_6, integral_add hi_1234 hi_5,
      integral_sub hi_123 hi_4, integral_sub hi_12 hi_3, integral_add hi_1 hi_2,
      integral_finsetSum _ (fun j _ => hi_3j j),
      integral_finsetSum _ (fun j _ => hi_4j j),
      integral_finsetSum _ (fun j _ => hi_7j j)]
  rw [hrw, hprinc_ibp, har_ibp]
  have hdj_conj : ∀ j x, conj (dirDeriv b j φ x) = dirDeriv b j Q x := fun j x => by
    rw [← dirDeriv_conj_eq b j hφ_c1 x]
    have heq : (fun z => conj (φ z)) = Q := funext hQ_eq
    rw [heq]
  have h1 : ∫ x in boxSetND b3 L, Q x *
        ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x =
      ∫ x in boxSetND b3 L, conj (φ x) *
        ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x :=
    setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by rw [hQ_eq x]
  have h2 : ∫ x in boxSetND b3 L, (a_sq x : ℂ) * ψ x * Q x =
      ∫ x in boxSetND b3 L, conj (φ x) * ((a_sq x : ℂ) * ψ x) :=
    setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by rw [hQ_eq x]; ring
  have h3 : (∑ j : Fin 3, ∫ x in boxSetND b3 L, (a_b j x : ℂ) * ψ x * dirDeriv b j Q x) =
      ∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * ((a_b j x : ℂ) * ψ x) :=
    Finset.sum_congr rfl fun j _ =>
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by rw [hdj_conj j x]; ring
  have h4 : (∑ j : Fin 3, ∫ x in boxSetND b3 L, (a_b j x : ℂ) * dirDeriv b j ψ x * Q x) =
      ∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (φ x) * ((a_b j x : ℂ) * dirDeriv b j ψ x) :=
    Finset.sum_congr rfl fun j _ =>
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by rw [hQ_eq x]; ring
  have h56 : (∫ x in boxSetND b3 L, ((∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k) : ℝ) : ℂ) * Q x) +
        (∫ x in boxSetND b3 L, (a_sq x : ℂ) * Q x) =
      ∫ x in boxSetND b3 L, conj (φ x) * (q_sm x : ℂ) := by
    have hdiv_int : IntegrableOn
        (fun x => ((∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k) : ℝ) : ℂ) * Q x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        ((Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
          (ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
            (((ha_r_c2 k).of_le (by norm_num)).continuous_fderiv one_ne_zero))).mul
          hQ_c1.continuous)
    rw [← integral_add hdiv_int hi_6]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [hQ_eq x]; dsimp only [q_sm, a_sq]; push_cast; ring
  have h7 : (∑ j : Fin 3, ∫ x in boxSetND b3 L, (d_b j x : ℂ) * dirDeriv b j Q x) =
      ∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * (d_b j x : ℂ) :=
    Finset.sum_congr rfl fun j _ =>
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by rw [hdj_conj j x]; ring
  rw [h1, h2, h3, h4, h7]
  linear_combination h56

/-- Scale-`r` weighted RHS source vector `b_rhs ∈ l2Zd 3` for Caro–Rogers Proposition 2.5. -/
def crSourceVec3D (ξ : R3) {L s r c_min C_max : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hc_min : 0 < c_min) (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (ha_r_c2 : ∀ k : Fin 3, ContDiff ℝ 2 (mollify3D r (b3GradLog γ k))) : l2Zd 3 :=
  let b := rotFrame3D ξ θ
  let hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  let B_repr : L2TorusND 3 →L[ℂ] l2Zd 3 :=
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap
  let D_inv := crInvWeightOp ξ hL hs θ hσ hτ
  let D_drv := fun j => crDerivWeightOp ξ hL hs hs_xi hs_L θ hσ hτ j
  let ind_db : Fin 3 → L2TorusND 3 := fun j =>
    (memLp_torus_indicator_tau_cr b hL τ
      (show Continuous (fun x : R3 =>
          ((∑ k : Fin 3, ⟪b3 k, b j⟫ *
            (b3GradLog γ k x - mollify3D r (b3GradLog γ k) x) : ℝ) : ℂ)) from
        Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun k _ =>
          continuous_const.mul ((continuous_b3GradLog hγ hγ_pos k).sub
            (ha_r_c2 k).continuous)))).toLp _
  let ind_qsm : L2TorusND 3 :=
    (memLp_torus_indicator_tau_cr b hL τ
      (show Continuous (fun x : R3 =>
          (((∑ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ k)) x (b3 k)) +
            ∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ)) from
        Complex.continuous_ofReal.comp ((continuous_finsetSum Finset.univ fun k _ =>
          (ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
            (((ha_r_c2 k).of_le (by norm_num)).continuous_fderiv one_ne_zero)).add
          (continuous_finsetSum Finset.univ fun k _ =>
            (continuous_b3GradLog hγ hγ_pos k).pow 2)))).toLp _
  Neg.neg ((∑ j : Fin 3, D_drv j (B_repr (ind_db j))) + D_inv (B_repr ind_qsm))

/-- **Exact `l2Zd 3` Weak-Pairing Identity for `crSchrodingerOp3D`:**
for any finite Fourier truncation `w_F` of `w_star` and ANY `C²` boundary-vanishing test `e`,
`∫_{Q_L} γ ∑_j ∂_j u_F ∂_j e = (2 L)³ * ⟪crTestVec3D e, crSchrodingerOp3D w_F - crSourceVec3D⟫`. -/
theorem crSchrodingerOp3D_weak_pairing_eq (ξ : R3) {L s r c_min C_max K : ℝ} (hL : 0 < L)
    (hs : 0 < s) (hr : 0 < r) (hc_min : 0 < c_min) (hK : 0 ≤ K) (hs_xi : ‖ξ‖ ≤ s)
    (hs_L : Real.pi / (8 * L) ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ}
    (hτ : τ ∈ tauBox3D L) {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K)
    (ha_r_c2 : ∀ k : Fin 3, ContDiff ℝ 2 (mollify3D r (b3GradLog γ k)))
    (F : Finset (Fin 3 → ℤ)) (w_star w_F : l2Zd 3)
    (hwF_apply : ∀ n : Fin 3 → ℤ, w_F n = if n ∈ F then w_star n else 0)
    (e : R3 → ℝ) (he : ContDiff ℝ 2 e) (hbe : VanishesBoxBdryR L e) :
    let c : (Fin 3 → ℤ) → ℂ := fun n => ((htWeight3D ξ s θ σ L τ n : ℝ) : ℂ)⁻¹ * w_star n
    let u := fun x => (realCondSqrt γ x)⁻¹ * tauFinWave3D ξ s θ σ L τ F c x
    ∫ x in boxSetND b3 L, (γ x : ℂ) *
        ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ) =
      (((2 * L) ^ 3 : ℝ) : ℂ) *
        inner ℂ (crTestVec3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd e he hbe)
          (crSchrodingerOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad w_F -
            crSourceVec3D ξ hL hs hc_min hs_xi hs_L θ hσ hτ hγ hbnd ha_r_c2) := by
  intro c u
  set b := rotFrame3D ξ θ
  set ζ := rotCgoVec3D ξ s θ σ
  set ω := htWeight3D ξ s θ σ L τ
  set ψ := tauFinRem3D b L τ F c
  have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  let B_repr : L2TorusND 3 →L[ℂ] l2Zd 3 :=
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap
  let B_symm : l2Zd 3 →L[ℂ] L2TorusND 3 :=
    ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv :
      l2Zd 3 ≃L[ℂ] L2TorusND 3).toContinuousLinearMap
  let D_inv := crInvWeightOp ξ hL hs θ hσ hτ
  let D_drv := fun j => crDerivWeightOp ξ hL hs hs_xi hs_L θ hσ hτ j
  let P_phase := crPhaseOp ξ hL hs θ hσ hτ
  let M_ab := fun j => crMulAbOp ξ (L := L) hc_min hK θ hγ hbnd hgrad j
  let M_a2 := crMulA2Op ξ (L := L) hc_min hK θ hγ hbnd hgrad
  let a_r : Fin 3 → R3 → ℝ := fun k => mollify3D r (b3GradLog γ k)
  let a_b : Fin 3 → R3 → ℝ := fun j x => ∑ k : Fin 3, ⟪b3 k, b j⟫ * b3GradLog γ k x
  let a_sq : R3 → ℝ := fun x => ∑ k : Fin 3, (b3GradLog γ k x) ^ 2
  let d_b : Fin 3 → R3 → ℝ := fun j x => ∑ k : Fin 3, ⟪b3 k, b j⟫ * (b3GradLog γ k x - a_r k x)
  let q_sm : R3 → ℝ := fun x =>
    (∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k)) + ∑ k : Fin 3, (b3GradLog γ k x) ^ 2
  have ha_b_c : ∀ j : Fin 3, Continuous (fun x => (a_b j x : ℂ)) := fun j =>
    Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_b3GradLog hγ hγ_pos k))
  have ha_sq_c : Continuous (fun x => (a_sq x : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
      (continuous_b3GradLog hγ hγ_pos k).pow 2)
  have hd_b_c : ∀ j : Fin 3, Continuous (fun x => (d_b j x : ℂ)) := fun j =>
    Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_b3GradLog hγ hγ_pos k).sub (ha_r_c2 k).continuous))
  have hq_sm_c : Continuous (fun x => (q_sm x : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_finsetSum _ fun k _ =>
      (ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
        (((ha_r_c2 k).of_le (by norm_num)).continuous_fderiv one_ne_zero)).add
      (continuous_finsetSum _ fun k _ => (continuous_b3GradLog hγ hγ_pos k).pow 2))
  let φ : R3 → ℂ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ x * (e x : ℂ))
  have hφ : ContDiff ℝ 1 φ := Complex.conjCLE.contDiff.comp
    ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
      (contDiff_realCondSqrt_C1 hγ hγ_pos)).mul
      (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num))))
  have hφ_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      φ (boxPoint b3 k (L / 2) y) = 0 ∧ φ (boxPoint b3 k (-L / 2) y) = 0 := fun k y hy => by
    obtain ⟨hp, hn⟩ := hbe k y hy
    exact ⟨by simp [φ, hp], by simp [φ, hn]⟩
  have hdφ_c : ∀ j : Fin 3, Continuous (dirDeriv b j φ) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hφ.continuous_fderiv one_ne_zero)
  let Φ_Lp : L2TorusND 3 := (memLp_torus_indicator_tau_cr b hL τ hφ.continuous).toLp _
  let Φ_j : Fin 3 → L2TorusND 3 := fun j => (memLp_torus_indicator_tau_cr b hL τ (hdφ_c j)).toLp _
  let Φ_ω := crTestVec3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd e he hbe
  have hω_ne : ∀ n : Fin 3 → ℤ, (ω n : ℂ) ≠ 0 := fun n =>
    Complex.ofReal_ne_zero.mpr (htWeight3D_pos ξ hs hL θ hσ hτ n).ne'
  have hcancel2L : (((2 * L) ^ 3 : ℝ) : ℂ) * (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity : (2 * L) ^ 3 ≠ 0), Complex.ofReal_one]
  have hadj_inv : ∀ g : L2TorusND 3, inner ℂ Φ_ω (D_inv (B_repr g)) = inner ℂ Φ_Lp g := fun g => by
    rw [lp.inner_eq_tsum, ← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.inner_map_map Φ_Lp g,
      lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    rw [RCLike.inner_apply', RCLike.inner_apply']
    change conj ((ω n : ℂ) * B_repr Φ_Lp n) * (((ω n : ℂ))⁻¹ * B_repr g n) =
      conj (B_repr Φ_Lp n) * B_repr g n
    rw [map_mul, Complex.conj_ofReal]
    have hne := hω_ne n; field_simp [hne]
  have hadj_deriv : ∀ (j : Fin 3) (g : L2TorusND 3),
      inner ℂ Φ_ω (D_drv j (B_repr g)) = -inner ℂ (Φ_j j) g := fun j g => by
    rw [lp.inner_eq_tsum, ← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.inner_map_map (Φ_j j) g,
      lp.inner_eq_tsum, ← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [RCLike.inner_apply', RCLike.inner_apply']
    have hdj : B_repr (Φ_j j) n = (Complex.I * (tauFreq3D L τ n j : ℂ)) * B_repr Φ_Lp n :=
      repr_torus_indicator_tau_dirDeriv_eq_cr b hL τ hφ hφ_bdry j n
    change conj ((ω n : ℂ) * B_repr Φ_Lp n) *
        ((Complex.I * (tauFreq3D L τ n j : ℂ) / (ω n : ℂ)) * B_repr g n) =
      -(conj (B_repr (Φ_j j) n) * B_repr g n)
    rw [map_mul, Complex.conj_ofReal, hdj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hne := hω_ne n; field_simp [hne]
  have hψ_Lp_eq : B_symm (D_inv w_F) =
      ∑ n ∈ F, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n := by
    apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
    ext n
    change (B_repr (B_symm (D_inv w_F))) n = _
    have hcan : B_repr (B_symm (D_inv w_F)) = D_inv w_F :=
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.apply_symm_apply _
    rw [hcan]
    change ((ω n : ℂ))⁻¹ * w_F n = _
    rw [hwF_apply, repr_finset_sum_mFourierLp_cr]
    by_cases hn : n ∈ F <;> simp [hn, c, ω]
  have hψ_ae : (B_symm (D_inv w_F) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
        ψ (torusToBoxND b (2 * L) t) := by
    rw [hψ_Lp_eq]; exact ae_finset_sum_mFourier_tauMode_cr b hL τ F c
  have hdψ_Lp_eq : ∀ j : Fin 3, B_symm (D_drv j w_F) =
      ∑ n ∈ F, (Complex.I * (tauFreq3D L τ n j : ℂ) * c n) •
        UnitAddTorus.mFourierLp (d := Fin 3) 2 n := fun j => by
    apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
    ext n
    change (B_repr (B_symm (D_drv j w_F))) n = _
    have hcan : B_repr (B_symm (D_drv j w_F)) = D_drv j w_F :=
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.apply_symm_apply _
    rw [hcan]
    change (Complex.I * (tauFreq3D L τ n j : ℂ) / (ω n : ℂ)) * w_F n = _
    rw [hwF_apply, repr_finset_sum_mFourierLp_cr]
    by_cases hn : n ∈ F
    · simp only [hn, ↓reduceIte, c, ω]; ring
    · simp [hn]
  have hdψ_ae : ∀ j : Fin 3, (B_symm (D_drv j w_F) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[
      torusMeasureND 3]
      fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
        dirDeriv b j ψ (torusToBoxND b (2 * L) t) := fun j => by
    rw [hdψ_Lp_eq j]
    filter_upwards [ae_finset_sum_mFourier_tauMode_cr b hL τ F
      (fun n => Complex.I * (tauFreq3D L τ n j : ℂ) * c n)] with t ht
    rw [ht, dirDeriv_tauFinRem3D]
  have hterm1 : (((2 * L) ^ 3 : ℝ) : ℂ) * inner ℂ Φ_ω (P_phase w_F) =
      ∫ x in boxSetND b3 L, conj (φ x) *
        ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x := by
    let lam_Lp : L2TorusND 3 :=
      ∑ n ∈ F, (htEig3D ξ s θ σ L τ n * c n) • UnitAddTorus.mFourierLp (d := Fin 3) 2 n
    have h1 : inner ℂ Φ_ω (P_phase w_F) = inner ℂ Φ_Lp lam_Lp := by
      rw [lp.inner_eq_tsum, ← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.inner_map_map
        Φ_Lp lam_Lp, lp.inner_eq_tsum]
      refine tsum_congr fun n => ?_
      rw [RCLike.inner_apply', RCLike.inner_apply']
      change conj ((ω n : ℂ) * B_repr Φ_Lp n) * (htPhase3D ξ s θ σ L τ n * w_F n) =
        conj (B_repr Φ_Lp n) * (UnitAddTorus.mFourierBasis (d := Fin 3)).repr lam_Lp n
      rw [map_mul, Complex.conj_ofReal, hwF_apply, repr_finset_sum_mFourierLp_cr]
      by_cases hn : n ∈ F
      · simp only [hn, ↓reduceIte, c]
        rw [htEig3D_eq_phase_mul_weight_sq ξ hs hL θ hσ hτ n]
        have hne := hω_ne n
        change ((ω n : ℂ) * conj (B_repr Φ_Lp n)) * (htPhase3D ξ s θ σ L τ n * w_star n) =
          conj (B_repr Φ_Lp n) *
            ((htPhase3D ξ s θ σ L τ n * (ω n : ℂ) ^ 2) * (((ω n : ℂ))⁻¹ * w_star n))
        field_simp [hne]
      · simp [hn]
    have hcont : Continuous (fun x => ∑ n ∈ F,
        htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x) :=
      continuous_finsetSum F fun n _ => continuous_const.mul (contDiff_tauMode3D b L τ n).continuous
    rw [h1, inner_l2Torus_tau_box_indicator_cr b hL τ hφ.continuous hcont lam_Lp
      (ae_finset_sum_mFourier_tauMode_cr b hL τ F (fun n => htEig3D ξ s θ σ L τ n * c n))]
    linear_combination (∫ x in boxSetND b3 L, conj (φ x) *
      ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x) * hcancel2L
  have ht0 : (((2 * L) ^ 3 : ℝ) : ℂ) *
      inner ℂ Φ_ω (D_inv (B_repr (M_a2 (B_symm (D_inv w_F))))) =
      ∫ x in boxSetND b3 L, conj (φ x) * ((a_sq x : ℂ) * ψ x) := by
    rw [hadj_inv]
    have hm_ae : (M_a2 (B_symm (D_inv w_F)) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
          ((a_sq (torusToBoxND b (2 * L) t) : ℂ) * ψ (torusToBoxND b (2 * L) t)) := by
      filter_upwards [crMulA2Op_coeFn ξ (L := L) hc_min hK θ hγ hbnd hgrad (B_symm (D_inv w_F)),
        hψ_ae] with t h1 h2
      rw [show (M_a2 (B_symm (D_inv w_F)) : UnitAddTorus (Fin 3) → ℂ) t =
        (a_sq (torusToBoxND b (2 * L) t) : ℂ) *
          (B_symm (D_inv w_F) : UnitAddTorus (Fin 3) → ℂ) t from h1, h2]
      ring
    have hiA := inner_l2Torus_tau_box_indicator_cr b hL τ hφ.continuous
      (ha_sq_c.mul (contDiff_tauFinRem3D b L τ F c).continuous) _ hm_ae
    simp only [Pi.mul_apply] at hiA
    rw [hiA]
    linear_combination (∫ x in boxSetND b3 L, conj (φ x) * ((a_sq x : ℂ) * ψ x)) * hcancel2L
  have ht1 : ∀ j : Fin 3,
      (((2 * L) ^ 3 : ℝ) : ℂ) *
        inner ℂ Φ_ω (D_drv j (B_repr (M_ab j (B_symm (D_inv w_F))))) =
        -∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * ((a_b j x : ℂ) * ψ x) := fun j => by
    rw [hadj_deriv j]
    have hm_ae : (M_ab j (B_symm (D_inv w_F)) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
          ((a_b j (torusToBoxND b (2 * L) t) : ℂ) * ψ (torusToBoxND b (2 * L) t)) := by
      filter_upwards [crMulAbOp_coeFn ξ (L := L) hc_min hK θ hγ hbnd hgrad j (B_symm (D_inv w_F)),
        hψ_ae] with t h1 h2
      rw [show (M_ab j (B_symm (D_inv w_F)) : UnitAddTorus (Fin 3) → ℂ) t =
        (a_b j (torusToBoxND b (2 * L) t) : ℂ) *
          (B_symm (D_inv w_F) : UnitAddTorus (Fin 3) → ℂ) t from h1, h2]
      ring
    have hiA := inner_l2Torus_tau_box_indicator_cr b hL τ (hdφ_c j)
      ((ha_b_c j).mul (contDiff_tauFinRem3D b L τ F c).continuous) _ hm_ae
    simp only [Pi.mul_apply] at hiA
    rw [hiA]
    linear_combination
      -(∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * ((a_b j x : ℂ) * ψ x)) * hcancel2L
  have ht2 : ∀ j : Fin 3,
      (((2 * L) ^ 3 : ℝ) : ℂ) *
        inner ℂ Φ_ω (-(D_inv (B_repr (M_ab j (B_symm (D_drv j w_F)))))) =
        -∫ x in boxSetND b3 L, conj (φ x) * ((a_b j x : ℂ) * dirDeriv b j ψ x) := fun j => by
    rw [inner_neg_right, hadj_inv]
    have hm_ae : (M_ab j (B_symm (D_drv j w_F)) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
          ((a_b j (torusToBoxND b (2 * L) t) : ℂ) *
            dirDeriv b j ψ (torusToBoxND b (2 * L) t)) := by
      filter_upwards [crMulAbOp_coeFn ξ (L := L) hc_min hK θ hγ hbnd hgrad j (B_symm (D_drv j w_F)),
        hdψ_ae j] with t h1 h2
      rw [show (M_ab j (B_symm (D_drv j w_F)) : UnitAddTorus (Fin 3) → ℂ) t =
        (a_b j (torusToBoxND b (2 * L) t) : ℂ) *
          (B_symm (D_drv j w_F) : UnitAddTorus (Fin 3) → ℂ) t from h1, h2]
      ring
    have hdψ_c : Continuous (dirDeriv b j ψ) :=
      (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        (((contDiff_tauFinRem3D b L τ F c).of_le (by simp)).continuous_fderiv one_ne_zero)
    have hiA := inner_l2Torus_tau_box_indicator_cr b hL τ hφ.continuous ((ha_b_c j).mul hdψ_c)
      _ hm_ae
    simp only [Pi.mul_apply] at hiA
    rw [hiA]
    linear_combination
      -(∫ x in boxSetND b3 L, conj (φ x) * ((a_b j x : ℂ) * dirDeriv b j ψ x)) * hcancel2L
  have hts1 : ∀ j : Fin 3,
      (((2 * L) ^ 3 : ℝ) : ℂ) *
        inner ℂ Φ_ω (D_drv j (B_repr ((memLp_torus_indicator_tau_cr b hL τ (hd_b_c j)).toLp _))) =
        -∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * (d_b j x : ℂ) := fun j => by
    rw [hadj_deriv j, inner_l2Torus_tau_box_indicator_both_cr b hL τ (hdφ_c j) (hd_b_c j)]
    linear_combination -(∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * (d_b j x : ℂ)) * hcancel2L
  have hts0 :
      (((2 * L) ^ 3 : ℝ) : ℂ) *
        inner ℂ Φ_ω (D_inv (B_repr ((memLp_torus_indicator_tau_cr b hL τ hq_sm_c).toLp _))) =
        ∫ x in boxSetND b3 L, conj (φ x) * (q_sm x : ℂ) := by
    rw [hadj_inv, inner_l2Torus_tau_box_indicator_both_cr b hL τ hφ.continuous hq_sm_c]
    linear_combination (∫ x in boxSetND b3 L, conj (φ x) * (q_sm x : ℂ)) * hcancel2L
  rw [cr_weak_pairing_box_split_3D ξ hL hr θ hσ τ hγ hγ_pos ha_r_c2 F c he hbe]
  have hrhs_split :
      crSchrodingerOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad w_F -
        crSourceVec3D ξ hL hs hc_min hs_xi hs_L θ hσ hτ hγ hbnd ha_r_c2 =
      P_phase w_F +
        ((∑ j : Fin 3, D_drv j (B_repr (M_ab j (B_symm (D_inv w_F))))) +
          (∑ j : Fin 3, -(D_inv (B_repr (M_ab j (B_symm (D_drv j w_F)))))) +
          D_inv (B_repr (M_a2 (B_symm (D_inv w_F))))) +
        ((∑ j : Fin 3, D_drv j (B_repr ((memLp_torus_indicator_tau_cr b hL τ
            (hd_b_c j)).toLp _))) +
          D_inv (B_repr ((memLp_torus_indicator_tau_cr b hL τ hq_sm_c).toLp _))) := by
    unfold crSchrodingerOp3D crPotentialOp3D crSourceVec3D
    simp only [add_apply, sum_apply, neg_apply, comp_apply, sub_neg_eq_add]
    rfl
  rw [hrhs_split]
  have hΦ_eq : crTestVec3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd e he hbe = Φ_ω := rfl
  rw [hΦ_eq]
  simp only [inner_add_right, inner_sum, mul_add, Finset.mul_sum]
  rw [hterm1, ht0, hts0]
  have hsum_t1 : (∑ j : Fin 3, (((2 * L) ^ 3 : ℝ) : ℂ) *
      inner ℂ Φ_ω (D_drv j (B_repr (M_ab j (B_symm (D_inv w_F)))))) =
      -∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * ((a_b j x : ℂ) * ψ x) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => ht1 j
  have hsum_t2 : (∑ j : Fin 3, (((2 * L) ^ 3 : ℝ) : ℂ) *
      inner ℂ Φ_ω (-(D_inv (B_repr (M_ab j (B_symm (D_drv j w_F))))))) =
      -∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (φ x) * ((a_b j x : ℂ) * dirDeriv b j ψ x) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => ht2 j
  have hsum_ts1 : (∑ j : Fin 3, (((2 * L) ^ 3 : ℝ) : ℂ) *
      inner ℂ Φ_ω (D_drv j (B_repr ((memLp_torus_indicator_tau_cr b hL τ
        (hd_b_c j)).toLp _)))) =
      -∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * (d_b j x : ℂ) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => hts1 j
  rw [hsum_t1, hsum_t2, hsum_ts1]
  have heq1 : (∫ x in boxSetND b3 L, ∑ n ∈ F,
      conj (φ x) * (htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x)) =
      ∫ x in boxSetND b3 L, conj (φ x) *
        ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x :=
    setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => (Finset.mul_sum _ _ _).symm
  change (((((∫ x in boxSetND b3 L, ∑ n ∈ F,
        conj (φ x) * (htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x)) +
      ∫ x in boxSetND b3 L, conj (φ x) * ((a_sq x : ℂ) * ψ x)) -
      ∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * ((a_b j x : ℂ) * ψ x)) -
      ∑ j : Fin 3, ∫ x in boxSetND b3 L,
        conj (φ x) * ((a_b j x : ℂ) * dirDeriv b j ψ x)) +
      ∫ x in boxSetND b3 L, conj (φ x) * (q_sm x : ℂ)) -
      ∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * (d_b j x : ℂ) = _
  rw [heq1]
  ring

/-- **Caro–Rogers (2016) Proposition 2.4 Adjoint A Priori Estimate Contract:**
asserts that for a given conductivity class `(L, c_min, C_max, K)` (with **ARBITRARY `K ≥ 0`**!),
there exist constants `C_CR ≥ 0` and `S_CR ≥ 1` (depending ONLY on `L, c_min, C_max, K`,
independent of `r`, `ε`, `ξ`, `s`, `θ`, `τ`) such that for every `C¹` conductivity `γ` in the class
and every frequency parameter `s ≥ max S_CR (max ‖ξ‖ (π / (8 L)))`, the canonical adjoint operator
`crSchrodingerOp3D.adjoint` satisfies the uniform Carleman a priori bound
`‖φ‖ ≤ C_CR * ‖(crSchrodingerOp3D ...).adjoint φ‖` on `crTestSubmodule3D`. -/
def HasCaroRogersAdjointAPrioriEst (L c_min C_max K : ℝ) (hL : 0 < L) (hc_min : 0 < c_min)
    (hK : 0 ≤ K) (C_CR S_CR : ℝ) : Prop :=
  0 ≤ C_CR ∧ 1 ≤ S_CR ∧
  ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K)
    (ξ : R3) {s θ σ : ℝ} {τ : Fin 3 → ℝ}
    (hs : 0 < s), S_CR ≤ s → ∀ (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s)
    (hσ : σ ^ 2 = 1) (hτ : τ ∈ tauBox3D L),
    ∀ φ ∈ crTestSubmodule3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd,
      ‖φ‖ ≤ C_CR *
        ‖ContinuousLinearMap.adjoint
          (crSchrodingerOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad) φ‖

/-- **Non-Vacuity & Strict Generalization of `AH71`:**
whenever the Haberman–Tataru small-Lipschitz threshold `(144 L / π) * (K / c_min) ≤ 1 / 4` holds,
`HasCaroRogersAdjointAPrioriEst` holds **UNCONDITIONALLY** with `C_CR = 2`! -/
theorem hasCaroRogersAdjointAPrioriEst_of_small_lip {L c_min C_max K : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hK : 0 ≤ K)
    (hsmall : (144 * L / Real.pi) * (K / c_min) ≤ 1 / 4) :
    ∃ S_CR : ℝ, HasCaroRogersAdjointAPrioriEst L c_min C_max K hL hc_min hK 2 S_CR := by
  let S_CR : ℝ := max 1 ((8 * L / Real.pi) * (3 * (K / (2 * c_min)) ^ 2))
  refine ⟨S_CR, by norm_num, le_max_left _ _, ?_⟩
  intro γ hγ hbnd hgrad ξ s θ σ τ hs hs_CR hs_xi hs_L hσ hτ φ _hφ
  let P := crPhaseOp ξ hL hs θ hσ hτ
  let Q := crPotentialOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad
  have hβ_ge : s ≤ cgoBetaND ξ s := by
    unfold cgoBetaND
    have h1 : s ^ 2 ≤ s ^ 2 + ‖ξ‖ ^ 2 / 4 := by linarith [sq_nonneg ‖ξ‖]
    have hrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hs.le] at hrt
  have hβ : 0 < cgoBetaND ξ s := cgoBetaND_pos ξ hs
  have hQ_term1 : (144 * L / Real.pi) * (K / (2 * c_min)) ≤ 1 / 4 := by
    have hhalf : K / (2 * c_min) ≤ K / c_min := by
      have : K / (2 * c_min) = (1 / 2) * (K / c_min) := by ring
      rw [this]; nlinarith [div_nonneg hK hc_min.le]
    calc (144 * L / Real.pi) * (K / (2 * c_min))
        ≤ (144 * L / Real.pi) * (K / c_min) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ ≤ 1 / 4 := hsmall
  have hQ_term2 : (2 * L / (Real.pi * cgoBetaND ξ s)) * (3 * (K / (2 * c_min)) ^ 2) ≤ 1 / 4 := by
    have hS : (8 * L / Real.pi) * (3 * (K / (2 * c_min)) ^ 2) ≤ cgoBetaND ξ s :=
      (le_max_right _ _).trans (hs_CR.trans hβ_ge)
    have hrew : (2 * L / (Real.pi * cgoBetaND ξ s)) * (3 * (K / (2 * c_min)) ^ 2) =
        ((8 * L / Real.pi) * (3 * (K / (2 * c_min)) ^ 2)) / (4 * cgoBetaND ξ s) := by
      field_simp [Real.pi_pos.ne', hβ.ne']; ring
    rw [hrew, div_le_iff₀ (by positivity)]
    linarith
  have hQ_le : ‖Q‖ ≤ 1 / 2 :=
    (norm_crPotentialOp3D_le ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad).trans
      (by linarith)
  have hQadj_le : ‖ContinuousLinearMap.adjoint Q‖ ≤ 1 / 2 := by
    rwa [ContinuousLinearMap.adjoint.norm_map]
  have hPφ : ‖ContinuousLinearMap.adjoint P φ‖ = ‖φ‖ :=
    norm_crPhaseOp_adjoint_apply ξ hL hs θ hσ hτ φ
  have hSadj : ContinuousLinearMap.adjoint (P + Q) φ =
      ContinuousLinearMap.adjoint P φ + ContinuousLinearMap.adjoint Q φ := by
    rw [map_add, add_apply]
  have htri : ‖ContinuousLinearMap.adjoint P φ‖ ≤
      ‖ContinuousLinearMap.adjoint (P + Q) φ‖ + ‖ContinuousLinearMap.adjoint Q φ‖ := by
    have h1 : ContinuousLinearMap.adjoint P φ =
        ContinuousLinearMap.adjoint (P + Q) φ - ContinuousLinearMap.adjoint Q φ := by
      rw [hSadj]; abel
    rw [h1]; exact norm_sub_le _ _
  have hQφ : ‖ContinuousLinearMap.adjoint Q φ‖ ≤ (1 / 2) * ‖φ‖ :=
    ((ContinuousLinearMap.adjoint Q).le_opNorm φ).trans
      (mul_le_mul_of_nonneg_right hQadj_le (norm_nonneg φ))
  change ‖φ‖ ≤ 2 * ‖ContinuousLinearMap.adjoint (P + Q) φ‖
  linarith

end CaroRogersOperatorAndContract

/-! ## Section 3: Caro–Rogers Prop. 2.5 — Unrestricted Large-Lipschitz `C¹` CGO Quasimodes -/

section CaroRogersCGOQuasimode

/-- **Caro–Rogers (2016) Proposition 2.5 — Unrestricted Large-Lipschitz `C¹` CGO Quasimodes:**
assuming ONLY the `r`-independent adjoint a priori estimate `HasCaroRogersAdjointAPrioriEst`
(ZERO smallness condition on `K`, ZERO `hcontr_d`, ZERO `hcontr_q`!), for ANY `ContDiff ℝ 1`
conductivity `γ` with `c_min ≤ γ ≤ C_max`, `|∂_k γ| ≤ K`, `tsupport (γ - 1) ⊆ closedBall 0 R`,
any splitting scale `r > 0` (`R + √3 r < L / 2`), any `s ≥ max S_CR (max ‖ξ‖ (π / (8 L)))`, and
any `ε > 0`, Riesz representation + finite Fourier truncation produces `(F, c)` such that
`u_F = (√γ)⁻¹ * tauFinWave3D ξ s θ σ L τ F c` satisfies:
1. Weak `H¹(Q_L)` Dirichlet-lift gradient error `h1GradNormSqC L (U_F - Ulift) ≤ ε²`, AND
2. `F`-independent Bourgain `X_{ζ,τ}^{1/2}` bound
   `∑_{n ∈ F} ω_n² ‖c n‖² ≤ (C_CR * (9 √E_d + √(2 L / (π β)) M_q))²`. -/
theorem caro_rogers_c1_cgo_quasimode_exists_3D (ξ : R3)
    {R L s r c_min C_max K C_CR S_CR M_q E_d ε : ℝ}
    (hL : 0 < L) (_hR : 0 ≤ R) (hs : 0 < s) (hr : 0 < r) (hc_min : 0 < c_min) (hK : 0 ≤ K)
    (hRr : R + Real.sqrt 3 * r < L / 2)
    (hs_CR : S_CR ≤ s) (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    (hCR : HasCaroRogersAdjointAPrioriEst L c_min C_max K hL hc_min hK C_CR S_CR)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hsupp : tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K)
    (hMq_nn : 0 ≤ M_q) (hEd_nn : 0 ≤ E_d) (hε : 0 < ε)
    (hq_bd : ∀ x : R3, |∑ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ k)) x (b3 k) +
        ∑ k : Fin 3, (b3GradLog γ k x) ^ 2| ≤ M_q)
    (hEd : ∀ k : Fin 3,
      htEnergy3D ξ s θ σ L τ
        (fun x => ((b3GradLog γ k x - mollify3D r (b3GradLog γ k) x : ℝ) : ℂ)) ≤
        ENNReal.ofReal E_d) :
    ∃ (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      let v := tauFinWave3D ξ s θ σ L τ F c
      let u := fun x => (realCondSqrt γ x)⁻¹ * v x
      have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
      have hu : ContDiff ℝ 1 u :=
        (contDiff_inv_realCondSqrt_C1 hγ hγ_pos).mul
          ((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num))
      let U := embH1C L hL u hu
      let Ulift := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ.continuous)
        (isAnisoElliptic_isoMat3 hbnd) U
      h1GradNormSqC L (U.1 - Ulift.1, U.2 - Ulift.2) ≤ ε ^ 2 ∧
      ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 ≤
        (C_CR * (9 * Real.sqrt E_d + Real.sqrt (2 * L / (Real.pi * cgoBetaND ξ s)) * M_q)) ^ 2 := by
  set b := rotFrame3D ξ θ
  set β := cgoBetaND ξ s
  set ω := htWeight3D ξ s θ σ L τ
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  have hC_max : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  have ha_bd : ∀ (k : Fin 3) (z : R3), |b3GradLog γ k z| ≤ K / (2 * c_min) := fun k z => by
    unfold b3GradLog
    rw [abs_div, abs_of_pos (mul_pos two_pos (hγ_pos z))]
    exact div_le_div₀ hK (hgrad z k) (by positivity) (by linarith [(hbnd z).1])
  have ha_r_c2 : ∀ k : Fin 3, ContDiff ℝ 2 (mollify3D r (b3GradLog γ k)) := fun k =>
    (contDiff_mollify3D_two hr (by positivity : 0 ≤ K / (2 * c_min))
      (continuous_b3GradLog hγ hγ_pos k).aestronglyMeasurable (ha_bd k)).1
  let B_repr : L2TorusND 3 →L[ℂ] l2Zd 3 :=
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap
  let B_symm : l2Zd 3 →L[ℂ] L2TorusND 3 :=
    ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv :
      l2Zd 3 ≃L[ℂ] L2TorusND 3).toContinuousLinearMap
  let S_op := crSchrodingerOp3D ξ hL hs hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad
  let b_rhs := crSourceVec3D ξ hL hs hc_min hs_xi hs_L θ hσ hτ hγ hbnd ha_r_c2
  let V_test := crTestSubmodule3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd
  set c_inv : ℝ := Real.sqrt (2 * L / (Real.pi * β))
  -- Step 1: Bound the source norm ‖b_rhs‖ ≤ 9 √E_d + c_inv * M_q
  have hb_rhs_le : ‖b_rhs‖ ≤ 9 * Real.sqrt E_d + c_inv * M_q := by
    let D_inv := crInvWeightOp ξ hL hs θ hσ hτ
    let D_drv := fun j => crDerivWeightOp ξ hL hs hs_xi hs_L θ hσ hτ j
    let d_k : Fin 3 → R3 → ℝ := fun k x => b3GradLog γ k x - mollify3D r (b3GradLog γ k) x
    let d_b : Fin 3 → R3 → ℝ := fun j x => ∑ k : Fin 3, ⟪b3 k, b j⟫ * d_k k x
    let q_sm : R3 → ℝ := fun x =>
      (∑ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ k)) x (b3 k)) +
        ∑ k : Fin 3, (b3GradLog γ k x) ^ 2
    have hd_b_c : ∀ j : Fin 3, Continuous (fun x => (d_b j x : ℂ)) := fun j =>
      Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun k _ =>
        continuous_const.mul ((continuous_b3GradLog hγ hγ_pos k).sub (ha_r_c2 k).continuous))
    have hq_sm_c : Continuous (fun x => (q_sm x : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_finsetSum Finset.univ fun k _ =>
        (ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
          (((ha_r_c2 k).of_le (by norm_num)).continuous_fderiv one_ne_zero)).add
        (continuous_finsetSum Finset.univ fun k _ => (continuous_b3GradLog hγ hγ_pos k).pow 2))
    let ind_db : Fin 3 → L2TorusND 3 := fun j =>
      (memLp_torus_indicator_tau_cr b hL τ (hd_b_c j)).toLp _
    let ind_qsm : L2TorusND 3 := (memLp_torus_indicator_tau_cr b hL τ hq_sm_c).toLp _
    have hs0 : ‖D_inv (B_repr ind_qsm)‖ ≤ c_inv * M_q := by
      have hind_le : ‖ind_qsm‖ ≤ M_q := by
        rw [Lp.norm_def]
        have he : eLpNorm ind_qsm 2 (torusMeasureND 3) ≤ ENNReal.ofReal M_q := by
          calc eLpNorm ind_qsm 2 (torusMeasureND 3)
              ≤ (torusMeasureND 3 Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal M_q := by
                refine eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable ind_qsm) ?_
                filter_upwards [(memLp_torus_indicator_tau_cr b hL τ hq_sm_c).coeFn_toLp] with
                  t ht
                change ‖((memLp_torus_indicator_tau_cr b hL τ hq_sm_c).toLp _) t‖ ≤ M_q
                rw [ht]
                by_cases hm : torusToBoxND b (2 * L) t ∈ boxSetND b3 L
                · rw [Set.indicator_of_mem hm, norm_mul, RCLike.norm_conj, norm_tauPhase3D,
                    one_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact hq_bd _
                · rw [Set.indicator_of_notMem hm, norm_zero]; exact hMq_nn
            _ = ENNReal.ofReal M_q := by rw [measure_univ, ENNReal.one_rpow, one_mul]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hMq_nn)
      calc ‖D_inv (B_repr ind_qsm)‖
          ≤ ‖D_inv‖ * ‖B_repr ind_qsm‖ := D_inv.le_opNorm _
        _ = ‖D_inv‖ * ‖ind_qsm‖ := by
            rw [show ‖B_repr ind_qsm‖ = ‖ind_qsm‖ from
              (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map ind_qsm]
        _ ≤ c_inv * M_q := mul_le_mul (norm_l2ZdDiagCLM_le _ _ _) hind_le (norm_nonneg _)
            (Real.sqrt_nonneg _)
    have hs1 : ∀ j : Fin 3, ‖D_drv j (B_repr (ind_db j))‖ ≤ 3 * Real.sqrt E_d := fun j => by
      have hd_k_c : ∀ k : Fin 3, Continuous (fun x => (d_k k x : ℂ)) := fun k =>
        Complex.continuous_ofReal.comp
          ((continuous_b3GradLog hγ hγ_pos k).sub (ha_r_c2 k).continuous)
      let ind_dk : Fin 3 → L2TorusND 3 := fun k =>
        (memLp_torus_indicator_tau_cr b hL τ (hd_k_c k)).toLp _
      have hind_lin : ind_db j = ∑ k : Fin 3, ((⟪b3 k, b j⟫ : ℝ) : ℂ) • ind_dk k := by
        apply Lp.ext
        have hsum_ae : ∀ (S : Finset (Fin 3)) (g : Fin 3 → L2TorusND 3),
            ((∑ k ∈ S, g k : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
              fun t => ∑ k ∈ S, (g k : UnitAddTorus (Fin 3) → ℂ) t := fun S g => by
          classical
          induction S using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasureND 3)] with t ht; exact ht
          | @insert m s hm ih =>
            rw [Finset.sum_insert hm]
            filter_upwards [Lp.coeFn_add (g m) (∑ k ∈ s, g k), ih] with t hadd hih
            rw [hadd, Pi.add_apply, hih, Finset.sum_insert hm]
        have hsmul_ae : ∀ k : Fin 3,
            ((((⟪b3 k, b j⟫ : ℝ) : ℂ) • ind_dk k : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[
              torusMeasureND 3] fun t => ((⟪b3 k, b j⟫ : ℝ) : ℂ) *
                (boxSetND b3 L).indicator (fun z => conj (tauPhase3D b τ z) * (d_k k z : ℂ))
                  (torusToBoxND b (2 * L) t) := fun k => by
          filter_upwards [Lp.coeFn_smul ((⟪b3 k, b j⟫ : ℝ) : ℂ) (ind_dk k),
            (memLp_torus_indicator_tau_cr b hL τ (hd_k_c k)).coeFn_toLp] with t h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
        filter_upwards [(memLp_torus_indicator_tau_cr b hL τ (hd_b_c j)).coeFn_toLp,
          hsum_ae Finset.univ (fun k => ((⟪b3 k, b j⟫ : ℝ) : ℂ) • ind_dk k),
          hsmul_ae 0, hsmul_ae 1, hsmul_ae 2] with t ht hsum h0 h1 h2
        change ((memLp_torus_indicator_tau_cr b hL τ (hd_b_c j)).toLp _) t = _
        rw [ht, hsum, Fin.sum_univ_three, h0, h1, h2]
        by_cases hm : torusToBoxND b (2 * L) t ∈ boxSetND b3 L
        · simp only [Set.indicator_of_mem hm, d_b, Fin.sum_univ_three]
          push_cast; ring
        · simp [hm]
      have hterm_k : ∀ k : Fin 3, ‖D_drv j (B_repr (ind_dk k))‖ ≤ Real.sqrt E_d := fun k => by
        let w : l2Zd 3 := D_drv j (B_repr (ind_dk k))
        have hsq : ‖w‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖w n‖ ^ 2 := by
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
          simpa using h
        have hs_w : Summable fun n : Fin 3 → ℤ => ‖w n‖ ^ 2 := by
          simpa using w.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        have hdk_z : ∀ x, x ∉ boxSetND b3 L → (d_k k x : ℂ) = 0 := fun x hx => by
          have hgt : R + Real.sqrt 3 * r < ‖x‖ := by
            by_contra hle; push Not at hle
            have hlt : ‖x‖ < L / 2 := lt_of_le_of_lt hle hRr
            exact hx fun i => by
              have hcs : |⟪b3 i, x⟫| ≤ ‖x‖ := by
                calc |⟪b3 i, x⟫| ≤ ‖b3 i‖ * ‖x‖ := abs_real_inner_le_norm _ _
                  _ = ‖x‖ := by rw [b3.orthonormal.1 i, one_mul]
              have habs := abs_lt.mp (hcs.trans_lt hlt)
              exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
          have ha0 : b3GradLog γ k x = 0 :=
            b3GradLog_eq_zero_of_notMem_closedBall hsupp k (by nlinarith [Real.sqrt_nonneg 3])
          have har0 : mollify3D r (b3GradLog γ k) x = 0 :=
            mollify3D_eq_zero_outside hr
              (fun z hz => b3GradLog_eq_zero_of_notMem_closedBall hsupp k hz) hgt
          simp [d_k, ha0, har0]
        have hpt_le : ∀ n : Fin 3 → ℤ,
            ENNReal.ofReal (‖w n‖ ^ 2) ≤ ENNReal.ofReal
              ((‖tauFreqVec3D b L τ n‖ ^ 2 / ‖htEig3D ξ s θ σ L τ n‖) *
                ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
                  𝓕 (fun x => (d_k k x : ℂ)) ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖ ^ 2) :=
          fun n => by
            refine ENNReal.ofReal_le_ofReal ?_
            have hw_n : w n = (Complex.I * (tauFreq3D L τ n j : ℂ) / (ω n : ℂ)) *
                ((((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
                  𝓕 (fun x => (d_k k x : ℂ)) ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)) := by
              change D_drv j (B_repr (ind_dk k)) n = _
              dsimp only [D_drv, crDerivWeightOp]
              rw [l2ZdDiagCLM_apply]
              congr 1
              exact repr_torus_indicator_tau_eq_fourier_cr b hL τ (hd_k_c k) hdk_z n
            rw [hw_n, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, div_pow, sq_abs,
              sq_abs]
            have hω2 : (ω n) ^ 2 = ‖htEig3D ξ s θ σ L τ n‖ := Real.sq_sqrt (norm_nonneg _)
            rw [hω2]
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right ?_ (norm_nonneg _)) (sq_nonneg _)
            rw [norm_sq_tauFreqVec3D]
            exact Finset.single_le_sum (f := fun i => (tauFreq3D L τ n i) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have hle_enn : ENNReal.ofReal (‖w‖ ^ 2) ≤ ENNReal.ofReal E_d := by
          rw [hsq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs_w]
          exact (tsum_le_tsum hpt_le).trans (hEd k)
        have hle_sq : ‖w‖ ^ 2 ≤ E_d := (ENNReal.ofReal_le_ofReal_iff hEd_nn).mp hle_enn
        have hrt := Real.sqrt_le_sqrt hle_sq
        rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
      rw [hind_lin, map_sum, map_sum]
      calc ‖∑ k : Fin 3, D_drv j (B_repr (((⟪b3 k, b j⟫ : ℝ) : ℂ) • ind_dk k))‖
          ≤ ∑ k : Fin 3, ‖D_drv j (B_repr (((⟪b3 k, b j⟫ : ℝ) : ℂ) • ind_dk k))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k : Fin 3, Real.sqrt E_d := Finset.sum_le_sum fun k _ => by
            rw [map_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
            have h1 : |⟪b3 k, b j⟫| ≤ 1 := by
              calc _ ≤ ‖b3 k‖ * ‖b j‖ := abs_real_inner_le_norm _ _
                _ = 1 := by rw [b3.orthonormal.1 k, b.orthonormal.1 j, mul_one]
            calc |⟪b3 k, b j⟫| * ‖D_drv j (B_repr (ind_dk k))‖
                ≤ 1 * Real.sqrt E_d := mul_le_mul h1 (hterm_k k) (norm_nonneg _) zero_le_one
              _ = Real.sqrt E_d := one_mul _
        _ = 3 * Real.sqrt E_d := by simp
    have hb_eq : b_rhs = -((∑ j : Fin 3, D_drv j (B_repr (ind_db j))) + D_inv (B_repr ind_qsm)) :=
      rfl
    rw [hb_eq, norm_neg]
    have hsum1 : ‖∑ j : Fin 3, D_drv j (B_repr (ind_db j))‖ ≤ 9 * Real.sqrt E_d :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hs1 j).trans_eq (by simp; ring))
    exact (norm_add_le _ _).trans (add_le_add hsum1 hs0)
  -- Step 2: Apply Caro–Rogers Prop. 2.5 Hilbert-space Riesz representation (ZERO smallness!)
  obtain ⟨w_star, hw_star_norm_raw, hw_star_weak⟩ :=
    exists_riesz_solution_of_adjoint_a_priori S_op V_test hCR.1
      (hCR.2.2 hγ hbnd hgrad ξ hs hs_CR hs_xi hs_L hσ hτ) b_rhs
  have hw_star_norm : ‖w_star‖ ≤ C_CR * (9 * Real.sqrt E_d + c_inv * M_q) :=
    hw_star_norm_raw.trans (mul_le_mul_of_nonneg_left hb_rhs_le hCR.1)
  -- Step 3: Finite Fourier truncation F with residual ≤ ε in H¹(Q_L)
  obtain ⟨C_Φ, hCΦ_nn, hCΦ⟩ := exists_crTestVec3D_norm_le ξ hL hs hc_min hC_max hK hs_xi θ hσ τ
    hγ hbnd hgrad
  let R_res : ℝ := ε * c_min / Real.sqrt (2 * (1 + L ^ 2 / 12))
  have hR_res : 0 < R_res := by positivity
  let η : ℝ := R_res / ((2 * L) ^ 3 * (C_Φ + 1) * (‖S_op‖ + 1))
  have hη : 0 < η := by positivity
  have hhasSum := (UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr (B_symm w_star)
  obtain ⟨F, hF_dist⟩ := Metric.tendsto_atTop.mp hhasSum η hη
  have hF_close : ‖B_symm w_star -
      ∑ n ∈ F, w_star n • UnitAddTorus.mFourierBasis (d := Fin 3) n‖ < η := by
    have hrepr_eq : ∀ n : Fin 3 → ℤ,
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (B_symm w_star) n = w_star n := fun n => by
      have hcan : (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (B_symm w_star) = w_star :=
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.apply_symm_apply w_star
      rw [hcan]
    have h1 := hF_dist F (Finset.Subset.refl F)
    rw [dist_comm, dist_eq_norm] at h1
    simpa only [hrepr_eq] using h1
  let w_F : l2Zd 3 := B_repr (∑ n ∈ F, w_star n • UnitAddTorus.mFourierBasis (d := Fin 3) n)
  have hwF_apply : ∀ n : Fin 3 → ℤ, w_F n = if n ∈ F then w_star n else 0 := fun n =>
    repr_finset_sum_mFourier_cr F w_star n
  have hw_diff : ‖w_F - w_star‖ < η := by
    rw [norm_sub_rev]
    have h1 : w_star - w_F =
        B_repr (B_symm w_star - ∑ n ∈ F, w_star n • UnitAddTorus.mFourierBasis (d := Fin 3) n) := by
      rw [map_sub]
      congr 1
      exact ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.apply_symm_apply w_star).symm
    rw [h1, show ‖B_repr _‖ = ‖B_symm w_star -
      ∑ n ∈ F, w_star n • UnitAddTorus.mFourierBasis (d := Fin 3) n‖ from
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map _]
    exact hF_close
  let c : (Fin 3 → ℤ) → ℂ := fun n => ((ω n : ℝ) : ℂ)⁻¹ * w_star n
  refine ⟨F, c, ?_, ?_⟩
  · -- Part 1: Weak H¹(Q_L) Dirichlet-lift error ≤ ε²
    let v := tauFinWave3D ξ s θ σ L τ F c
    let u := fun x => (realCondSqrt γ x)⁻¹ * v x
    have hu : ContDiff ℝ 1 u :=
      (contDiff_inv_realCondSqrt_C1 hγ hγ_pos).mul
        ((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num))
    have hres_all : ∀ (e : R3 → ℝ) (he : ContDiff ℝ 2 e), VanishesBoxBdryR L e →
        ‖∫ x in boxSetND b3 L, (γ x : ℂ) *
            ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ)‖ ≤
          R_res * ‖embH1 L hL e (he.of_le (by norm_num))‖ := by
      intro e he hbe
      rw [crSchrodingerOp3D_weak_pairing_eq ξ hL hs hr hc_min hK hs_xi hs_L θ hσ hτ hγ hbnd hgrad
        ha_r_c2 F w_star w_F hwF_apply e he hbe]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      let Φ_e := crTestVec3D ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd e he hbe
      have hmem_e : Φ_e ∈ V_test := crTestVec3D_mem_submodule ξ hL hs hc_min hs_xi θ hσ τ hγ hbnd
        e he hbe
      have hzero_star : inner ℂ Φ_e (S_op w_star - b_rhs) = 0 := hw_star_weak Φ_e hmem_e
      have hsub_eq : S_op w_F - b_rhs = S_op (w_F - w_star) + (S_op w_star - b_rhs) := by
        rw [map_sub]; abel
      have hinner_eq : inner ℂ Φ_e (S_op w_F - b_rhs) = inner ℂ Φ_e (S_op (w_F - w_star)) := by
        rw [hsub_eq, inner_add_right, hzero_star, add_zero]
      change (2 * L) ^ 3 * ‖inner ℂ Φ_e (S_op w_F - b_rhs)‖ ≤ _
      rw [hinner_eq]
      have hSw : ‖S_op (w_F - w_star)‖ ≤ (‖S_op‖ + 1) * η :=
        (S_op.le_opNorm _).trans
          (mul_le_mul (by linarith) hw_diff.le (norm_nonneg _) (by positivity))
      calc (2 * L) ^ 3 * ‖inner ℂ Φ_e (S_op (w_F - w_star))‖
          ≤ (2 * L) ^ 3 * (‖Φ_e‖ * ‖S_op (w_F - w_star)‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
        _ ≤ (2 * L) ^ 3 * ((C_Φ * ‖embH1 L hL e (he.of_le (by norm_num))‖) *
              ((‖S_op‖ + 1) * η)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hCΦ e he hbe) hSw (norm_nonneg _) (by positivity)) (by positivity)
        _ ≤ (2 * L) ^ 3 * (((C_Φ + 1) * ‖embH1 L hL e (he.of_le (by norm_num))‖) *
              ((‖S_op‖ + 1) * η)) := by
            have h1 : C_Φ ≤ C_Φ + 1 := by linarith
            gcongr
        _ = R_res * ‖embH1 L hL e (he.of_le (by norm_num))‖ := by
            dsimp only [η]
            have hne1 : (2 * L) ^ 3 ≠ 0 := by positivity
            have hne2 : C_Φ + 1 ≠ 0 := by positivity
            have hne3 : ‖S_op‖ + 1 ≠ 0 := by positivity
            field_simp [hne1, hne2, hne3]
    have hlift := weak_H1_lift_grad_err_of_residual_C1 hL hc_min hR_res.le hγ.continuous hbnd hu
      hres_all
    refine hlift.trans_eq ?_
    dsimp only [R_res]
    rw [div_div, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + L ^ 2 / 12))]
    have hne1 : c_min ≠ 0 := hc_min.ne'
    have hne2 : 2 * (1 + L ^ 2 / 12) ≠ 0 := by positivity
    field_simp [hne1, hne2]
  · -- Part 2: F-independent Bourgain X_{ζ,τ}^{1/2} bound
    have hterm : ∀ n ∈ F, (ω n) ^ 2 * ‖c n‖ ^ 2 = ‖w_star n‖ ^ 2 := fun n _ => by
      dsimp only [c]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (htWeight3D_pos ξ hs hL θ hσ hτ n), mul_pow, inv_pow, ← mul_assoc,
        mul_inv_cancel₀ (pow_pos (htWeight3D_pos ξ hs hL θ hσ hτ n) 2).ne', one_mul]
    rw [Finset.sum_congr rfl hterm]
    exact (sum_sq_le_norm_sq_l2Zd_cr F w_star).trans
      (pow_le_pow_left₀ (norm_nonneg _) hw_star_norm 2)

end CaroRogersCGOQuasimode

/-! ## Section 4: Caro–Rogers Theorem 1 — Unrestricted Lipschitz Uniqueness in Weak `H¹(Q_L)` -/

section CaroRogersTheorem1Uniqueness

/-- Any continuous real function is integrable on the closed box `boxSetND b L`. -/
private lemma integrableOn_boxSetND_real_of_continuous (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L : ℝ) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume :=
  (integrableOn_boxSetND_of_continuous b L (Complex.continuous_ofReal.comp hf)).re

/-- Plancherel inner product identity on `ℝ³` for arbitrary `L¹ ∩ L²` complex functions. -/
private lemma plancherel_inner_fourier_3D_sl {f g : R3 → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    Integrable (fun ζ : R3 => conj (𝓕 f ζ) * 𝓕 g ζ) volume ∧
      ∫ ζ : R3, conj (𝓕 f ζ) * 𝓕 g ζ = ∫ x : R3, conj (f x) * g x := by
  let fL : Lp ℂ 2 (volume : Measure R3) := hf2.toLp f
  let gL : Lp ℂ 2 (volume : Measure R3) := hg2.toLp g
  have hFf := fourier_ae_eq_L2_Rd hf1 hf2
  have hFg := fourier_ae_eq_L2_Rd hg1 hg2
  have hint : Integrable (fun ζ : R3 => conj (𝓕 f ζ) * 𝓕 g ζ) volume := by
    refine (L2.integrable_inner (𝕜 := ℂ)
      (𝓕 fL : Lp ℂ 2 (volume : Measure R3)) (𝓕 gL : Lp ℂ 2 (volume : Measure R3))).congr ?_
    filter_upwards [hFf, hFg] with ζ h1 h2
    rw [RCLike.inner_apply, mul_comm, ← h1, ← h2]
  refine ⟨hint, ?_⟩
  have h1 : inner ℂ (𝓕 fL : Lp ℂ 2 (volume : Measure R3))
      (𝓕 gL : Lp ℂ 2 (volume : Measure R3)) = inner ℂ fL gL :=
    (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map fL gL
  have eL : ∫ ζ : R3, conj (𝓕 f ζ) * 𝓕 g ζ =
      inner ℂ (𝓕 fL : Lp ℂ 2 (volume : Measure R3)) (𝓕 gL : Lp ℂ 2 (volume : Measure R3)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hFf, hFg] with ζ h1 h2
    rw [RCLike.inner_apply, mul_comm, ← h1, ← h2]
  have eR : ∫ x : R3, conj (f x) * g x = inner ℂ fL gL := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply, mul_comm, h1, h2]
  rw [eL, eR, h1]

/-- Elementary Cauchy–Schwarz inequality on `boxSetND b3 L` for arbitrary `IntegrableOn`
nonnegative measurable functions (works for both continuous and raw `L²` weak gradients!). -/
private lemma setIntegral_mul_le_sqrt_mul_sqrt_box_sl {L : ℝ} {f g : R3 → ℝ}
    (hi_fg : IntegrableOn (fun x => f x * g x) (boxSetND b3 L) volume)
    (hi_f : IntegrableOn (fun x => (f x) ^ 2) (boxSetND b3 L) volume)
    (hi_g : IntegrableOn (fun x => (g x) ^ 2) (boxSetND b3 L) volume) :
    ∫ x in boxSetND b3 L, f x * g x ≤
      Real.sqrt (∫ x in boxSetND b3 L, (f x) ^ 2) *
        Real.sqrt (∫ x in boxSetND b3 L, (g x) ^ 2) := by
  set I_fg := ∫ x in boxSetND b3 L, f x * g x
  set I_f := ∫ x in boxSetND b3 L, (f x) ^ 2
  set I_g := ∫ x in boxSetND b3 L, (g x) ^ 2
  have hIf_nn : 0 ≤ I_f := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hIg_nn : 0 ≤ I_g := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 < t → 2 * t * I_fg ≤ t ^ 2 * I_f + I_g := fun t _ => by
    have hpt : ∀ x ∈ boxSetND b3 L, 2 * t * (f x * g x) ≤ t ^ 2 * (f x) ^ 2 + (g x) ^ 2 :=
      fun x _ => by nlinarith [sq_nonneg (t * f x - g x)]
    have hi_ft : IntegrableOn (fun x => t ^ 2 * (f x) ^ 2) (boxSetND b3 L) volume :=
      hi_f.const_mul (t ^ 2)
    have hi_ftg : IntegrableOn (fun x => t ^ 2 * (f x) ^ 2 + (g x) ^ 2) (boxSetND b3 L) volume :=
      hi_ft.add hi_g
    have hmono := setIntegral_mono_on (hi_fg.const_mul (2 * t))
      hi_ftg (measurableSet_boxSetND b3 L) hpt
    rw [integral_const_mul, integral_add hi_ft hi_g, integral_const_mul] at hmono
    exact hmono
  rcases hIf_nn.eq_or_lt with hIf0 | hIf_pos
  · rw [← hIf0, Real.sqrt_zero, zero_mul]
    by_contra hlt; push Not at hlt
    have h1 := hquad ((I_g + 1) / (2 * I_fg)) (by positivity)
    rw [← hIf0, mul_zero, zero_add] at h1
    have h2 : 2 * ((I_g + 1) / (2 * I_fg)) * I_fg = I_g + 1 := by field_simp [hlt.ne']
    linarith
  · rcases hIg_nn.eq_or_lt with hIg0 | hIg_pos
    · rw [← hIg0, Real.sqrt_zero, mul_zero]
      by_contra hlt; push Not at hlt
      have ht_pos : 0 < I_fg / (I_f + 1) := by positivity
      have h1 := hquad (I_fg / (I_f + 1)) ht_pos
      rw [← hIg0, add_zero] at h1
      have h2 : 2 * I_fg ≤ (I_fg / (I_f + 1)) * I_f := by
        have hmul : (I_fg / (I_f + 1)) * (2 * I_fg) ≤
            (I_fg / (I_f + 1)) * ((I_fg / (I_f + 1)) * I_f) := by linarith
        exact le_of_mul_le_mul_left hmul ht_pos
      have h3 : (I_fg / (I_f + 1)) * I_f < I_fg := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < I_f + 1)]
        nlinarith
      linarith
    · have ht_pos : 0 < Real.sqrt I_g / Real.sqrt I_f :=
        div_pos (Real.sqrt_pos.mpr hIg_pos) (Real.sqrt_pos.mpr hIf_pos)
      have h1 := hquad (Real.sqrt I_g / Real.sqrt I_f) ht_pos
      have hsq : (Real.sqrt I_g / Real.sqrt I_f) ^ 2 * I_f = I_g := by
        rw [div_pow, Real.sq_sqrt hIg_nn, Real.sq_sqrt hIf_nn]
        field_simp [hIf_pos.ne']
      rw [hsq] at h1
      have h2 : (Real.sqrt I_g / Real.sqrt I_f) * I_fg ≤ I_g := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_pos.mpr hIf_pos).le
      have hl : Real.sqrt I_f * ((Real.sqrt I_g / Real.sqrt I_f) * I_fg) =
          Real.sqrt I_g * I_fg := by
        field_simp [(Real.sqrt_pos.mpr hIf_pos).ne']
      have hr : Real.sqrt I_f * I_g = Real.sqrt I_g * (Real.sqrt I_f * Real.sqrt I_g) := by
        calc Real.sqrt I_f * I_g = Real.sqrt I_f * (Real.sqrt I_g * Real.sqrt I_g) := by
              rw [Real.mul_self_sqrt hIg_nn]
          _ = Real.sqrt I_g * (Real.sqrt I_f * Real.sqrt I_g) := by ring
      rw [hl, hr] at h3
      exact le_of_mul_le_mul_left h3 (Real.sqrt_pos.mpr hIg_pos)

/-- Direct finite-sum proof of the Haberman–Tataru `X_{ζ,τ}^{1/2}` linear gradient pairing bound
using `dirDeriv_tauFinRem3D` and `tauMode3D_eq_exp_inner` (no torus `L²` wrapper needed). -/
private lemma ht_linear_grad_pairing_bound_3D_sl (ξ : R3) {L s M_g B_w : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hMg : 0 ≤ M_g) (hBw : 0 ≤ B_w)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {g : R3 → ℂ} (hg_c : Continuous g) (hg_z : ∀ x, x ∉ boxSetND b3 L → g x = 0)
    (hg_E : htEnergy3D ξ s θ σ L τ g ≤ ENNReal.ofReal (M_g ^ 2))
    {F : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ}
    (hc_w : ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 ≤ B_w ^ 2)
    (j : Fin 3) :
    ‖∫ x in boxSetND b3 L, conj (g x) *
        dirDeriv (rotFrame3D ξ θ) j (tauFinRem3D (rotFrame3D ξ θ) L τ F c) x‖ ≤
      (2 * L) ^ 3 * M_g * B_w := by
  set b := rotFrame3D ξ θ
  set ω := htWeight3D ξ s θ σ L τ
  set ψ := tauFinRem3D b L τ F c
  have hmode_c : ∀ n : Fin 3 → ℤ, Continuous (tauMode3D b L τ n) := fun n => by
    have heq : tauMode3D b L τ n = fun x =>
        Complex.exp (Complex.I * (⟪tauFreqVec3D b L τ n, x⟫ : ℂ)) :=
      funext fun x => tauMode3D_eq_exp_inner b L τ n x
    rw [heq]
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  have hmode_int : ∀ n : Fin 3 → ℤ,
      ∫ x in boxSetND b3 L, conj (g x) * tauMode3D b L τ n x =
        conj (𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)) := fun n => by
    have hpt : ∀ x : R3, conj (g x) * tauMode3D b L τ n x =
        conj (Complex.exp (-2 * Real.pi * Complex.I *
          (⟪x, (2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n⟫ : ℂ)) * g x) := fun x => by
      rw [tauMode3D_eq_exp_inner, map_mul, ← Complex.exp_conj]
      rw [mul_comm]
      congr 1; congr 1
      rw [real_inner_smul_right, real_inner_comm x (tauFreqVec3D b L τ n)]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      simp only [map_mul, map_neg, map_inv₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
      field_simp [hpi]
    rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hpt x]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hg_z x hx, mul_zero, map_zero]]
    rw [integral_conj]
    congr 1
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    congr 2; push_cast; ring
  have hsum_eq : ∫ x in boxSetND b3 L, conj (g x) * dirDeriv b j ψ x =
      ∑ n ∈ F, (Complex.I * (tauFreq3D L τ n j : ℂ) * c n) *
        conj (𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)) := by
    have hrew : ∫ x in boxSetND b3 L, conj (g x) * dirDeriv b j ψ x =
        ∫ x in boxSetND b3 L, ∑ n ∈ F,
          (Complex.I * (tauFreq3D L τ n j : ℂ) * c n) * (conj (g x) * tauMode3D b L τ n x) := by
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [dirDeriv_tauFinRem3D, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hrew, integral_finsetSum]
    · exact Finset.sum_congr rfl fun n _ => by rw [integral_const_mul, hmode_int n]
    · intro n _
      exact integrableOn_boxSetND_of_continuous b3 L
        (continuous_const.mul ((Complex.continuous_conj.comp hg_c).mul (hmode_c n)))
  rw [hsum_eq]
  have hV_pos : (0 : ℝ) < (2 * L) ^ 3 := by positivity
  have hsum_tri : ‖∑ n ∈ F, (Complex.I * (tauFreq3D L τ n j : ℂ) * c n) *
        conj (𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n))‖ ≤
      (2 * L) ^ 3 * ∑ n ∈ F, ((|tauFreq3D L τ n j| / ω n) *
          ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
            𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖) * (ω n * ‖c n‖) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ n ∈ F, ‖(Complex.I * (tauFreq3D L τ n j : ℂ) * c n) *
            conj (𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n))‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun n _ => by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
            norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV_pos]
          have hω : ω n ≠ 0 := (htWeight3D_pos ξ hs hL θ hσ hτ n).ne'
          field_simp [hω, hV_pos.ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
    (fun n => (|tauFreq3D L τ n j| / ω n) *
      ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖)
    (fun n => ω n * ‖c n‖)
  have h1_le : ∑ n ∈ F, ((|tauFreq3D L τ n j| / ω n) *
        ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
          𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖) ^ 2 ≤ M_g ^ 2 := by
    have hterm_le : ∀ n : Fin 3 → ℤ,
        ENNReal.ofReal (((|tauFreq3D L τ n j| / ω n) *
            ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
              𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖) ^ 2) ≤
          ENNReal.ofReal ((‖tauFreqVec3D b L τ n‖ ^ 2 / ‖htEig3D ξ s θ σ L τ n‖) *
            ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
              𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖ ^ 2) := fun n => by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_pow, div_pow, sq_abs]
      have hω2 : (ω n) ^ 2 = ‖htEig3D ξ s θ σ L τ n‖ := Real.sq_sqrt (norm_nonneg _)
      rw [hω2]
      refine mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ?_ (norm_nonneg _)) (sq_nonneg _)
      rw [norm_sq_tauFreqVec3D]
      exact Finset.single_le_sum (f := fun i => (tauFreq3D L τ n i) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have henn : ENNReal.ofReal (∑ n ∈ F, ((|tauFreq3D L τ n j| / ω n) *
          ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
            𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖) ^ 2) ≤
        ENNReal.ofReal (M_g ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      calc ∑ n ∈ F, _ ≤ ∑ n ∈ F, ENNReal.ofReal
            ((‖tauFreqVec3D b L τ n‖ ^ 2 / ‖htEig3D ξ s θ σ L τ n‖) *
              ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
                𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖ ^ 2) :=
            Finset.sum_le_sum fun n _ => hterm_le n
        _ ≤ htEnergy3D ξ s θ σ L τ g := sum_le_tsum F
        _ ≤ ENNReal.ofReal (M_g ^ 2) := hg_E
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M_g)).mp henn
  have h2_le : ∑ n ∈ F, (ω n * ‖c n‖) ^ 2 ≤ B_w ^ 2 := by simpa only [mul_pow] using hc_w
  have hinner_le : ∑ n ∈ F, ((|tauFreq3D L τ n j| / ω n) *
        ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
          𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖) * (ω n * ‖c n‖) ≤ M_g * B_w := by
    have hnn : 0 ≤ ∑ n ∈ F, ((|tauFreq3D L τ n j| / ω n) *
        ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
          𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖) * (ω n * ‖c n‖) :=
      Finset.sum_nonneg fun n _ => by
        have hω : 0 < ω n := htWeight3D_pos ξ hs hL θ hσ hτ n
        positivity
    have hsq := hcs.trans ((mul_le_mul h1_le h2_le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans_eq
      (by ring : _ = (M_g * B_w) ^ 2))
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hnn, Real.sqrt_sq (mul_nonneg hMg hBw)] at hrt
  calc _ ≤ (2 * L) ^ 3 * (M_g * B_w) :=
        hsum_tri.trans (mul_le_mul_of_nonneg_left hinner_le hV_pos.le)
    _ = (2 * L) ^ 3 * M_g * B_w := by ring

/-- `L²` and `H¹`-seminorm bounds on a finite-Fourier `τ`-shifted CGO remainder `ψ_F`. -/
private lemma ht_rem_l2_and_grad_bounds_3D_sl (ξ : R3) {L s B_w : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {F : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ}
    (hcw : ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 ≤ B_w ^ 2) :
    let b := rotFrame3D ξ θ
    let β := cgoBetaND ξ s
    (∫ x in boxSetND b3 L, ‖tauFinRem3D b L τ F c x‖ ^ 2 ≤
      (2 * L) ^ 3 * ((2 * L / (Real.pi * β)) * B_w ^ 2)) ∧
    (∫ x in boxSetND b3 L, ∑ k : Fin 3, ‖dirDeriv b3 k (tauFinRem3D b L τ F c) x‖ ^ 2 ≤
      (2 * L) ^ 3 * ((32 * L * β / Real.pi) * B_w ^ 2)) := by
  intro b β
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hc_sum : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ (2 * L / (Real.pi * β)) * B_w ^ 2 := by
    calc ∑ n ∈ F, ‖c n‖ ^ 2
        = ∑ n ∈ F, ((htWeight3D ξ s θ σ L τ n)⁻¹) ^ 2 *
            ((htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2) :=
          Finset.sum_congr rfl fun n _ => by
            have hne := (htWeight3D_pos ξ hs hL θ hσ hτ n).ne'
            field_simp [hne]
      _ ≤ ∑ n ∈ F, (2 * L / (Real.pi * β)) * ((htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2) := by
          refine Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          have h1 := inv_htWeight3D_le ξ hs hL θ hσ hτ n
          calc ((htWeight3D ξ s θ σ L τ n)⁻¹) ^ 2
              ≤ (Real.sqrt (2 * L / (Real.pi * β))) ^ 2 :=
                pow_le_pow_left₀ (inv_nonneg.mpr (htWeight3D_pos ξ hs hL θ hσ hτ n).le) h1 2
            _ = 2 * L / (Real.pi * β) := Real.sq_sqrt (by positivity)
      _ = (2 * L / (Real.pi * β)) * ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * L / (Real.pi * β)) * B_w ^ 2 := mul_le_mul_of_nonneg_left hcw (by positivity)
  have hgrad_sum : ∑ n ∈ F, ‖tauFreqVec3D b L τ n‖ ^ 2 * ‖c n‖ ^ 2 ≤
      (32 * L * β / Real.pi) * B_w ^ 2 := by
    calc ∑ n ∈ F, ‖tauFreqVec3D b L τ n‖ ^ 2 * ‖c n‖ ^ 2
        = ∑ n ∈ F, (‖tauFreqVec3D b L τ n‖ / htWeight3D ξ s θ σ L τ n) ^ 2 *
            ((htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2) :=
          Finset.sum_congr rfl fun n _ => by
            have hne := (htWeight3D_pos ξ hs hL θ hσ hτ n).ne'
            field_simp [hne]
      _ ≤ ∑ n ∈ F, (32 * L * β / Real.pi) * ((htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2) := by
          refine Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          have h1 := norm_tauFreq_div_htWeight3D_le ξ hs hL hs_xi hs_L θ hσ hτ n
          calc _ ≤ (Real.sqrt (32 * L * β / Real.pi)) ^ 2 :=
                pow_le_pow_left₀
                  (div_nonneg (norm_nonneg _) (htWeight3D_pos ξ hs hL θ hσ hτ n).le) h1 2
            _ = 32 * L * β / Real.pi := Real.sq_sqrt (by positivity)
      _ = (32 * L * β / Real.pi) * ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (32 * L * β / Real.pi) * B_w ^ 2 := mul_le_mul_of_nonneg_left hcw (by positivity)
  constructor
  · exact (integral_norm_sq_tauFinRem3D_box_le b hL τ F c).trans
      (mul_le_mul_of_nonneg_left hc_sum (by positivity))
  · have hrot : (fun x => ∑ k : Fin 3, ‖dirDeriv b3 k (tauFinRem3D b L τ F c) x‖ ^ 2) =
        fun x => ∑ j : Fin 3, ‖dirDeriv b j (tauFinRem3D b L τ F c) x‖ ^ 2 :=
      funext fun x => sum_sq_norm_clm_orthonormal b3 b (fderiv ℝ (tauFinRem3D b L τ F c) x)
    rw [hrot]
    exact (integral_norm_sq_dirDeriv_tauFinRem3D_box_le b hL τ F c).trans
      (mul_le_mul_of_nonneg_left hgrad_sum (by positivity))

/-- **Exact `C¹` Weak Alessandrini Identity with Explicit DtN Mismatch Term:**
identical to `c1_exact_weak_alessandrini_3D` WITHOUT assuming `HasEqualWeakH1AnisoDtN`, keeping
the explicit boundary DtN difference

`tau_fin_wave_h1_grad_bound_3D` to `γ ≡ 1`). -/
private lemma tau_fin_wave_h1_grad_bound_unit_3D (ξ : R3) {L s B_w : ℝ} (hL : 0 < L)
    (hs : 0 < s) (hBw : 0 ≤ B_w) (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {F : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ}
    (hc_w : ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 ≤ B_w ^ 2) :
    let v := tauFinWave3D ξ s θ σ L τ F c
    let β := cgoBetaND ξ s
    let ρ_sq := (2 * L / (Real.pi * β)) * B_w ^ 2
    let G_sq := (32 * L * β / Real.pi) * B_w ^ 2
    h1GradNormSqC L (embH1C L hL v ((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num))) ≤
      (2 * (2 * (2 * L) ^ 3 * (12 * β ^ 2 * (1 + ρ_sq) + G_sq))) *
        Real.exp (Real.sqrt 3 * L * β) := by
  intro v β ρ_sq G_sq
  have h1 := tau_fin_wave_h1_grad_bound_3D ξ hL hs zero_lt_one le_rfl hBw hs_xi hs_L θ hσ hτ
    (γ := fun _ => (1 : ℝ)) (C_max := 1) contDiff_const (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun x _ j => by simp) hc_w
  dsimp only at h1
  have hu_eq : (fun x => (realCondSqrt (fun _ => (1 : ℝ)) x)⁻¹ * v x) = v := funext fun x => by
    simp [realCondSqrt]
  have hemb_congr : ∀ {f g : R3 → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g),
      f = g → embH1C L hL f hf = embH1C L hL g hg := by
    rintro f _ hf hg rfl; rfl
  rw [hemb_congr _ ((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num)) hu_eq] at h1
  exact h1.trans_eq (by dsimp only [β, ρ_sq, G_sq]; ring)

/-- Algebraic decomposition of the `C¹` Alessandrini integral into
`distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀` plus `I_A, I_B1, I_B2, I_C`. -/
private lemma distLiouvilleFourier3D_sub_decomp_3D_sl {L s : ℝ} (ζ₀ : R3) (θ : ℝ) (τ : Fin 3 → ℝ)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hγ₁_pos : ∀ x, 0 < γ₁ x) (hγ₂_pos : ∀ x, 0 < γ₂ x)
    (F₁ F₂ : Finset (Fin 3 → ℤ)) (c₁ c₂ : (Fin 3 → ℤ) → ℂ) :
    let ξ := (2 * Real.pi) • ζ₀
    let b := rotFrame3D ξ θ
    let ψ₁ := tauFinRem3D b L τ F₁ c₁
    let ψ₂ := tauFinRem3D b L τ F₂ c₂
    let v₁ := tauFinWave3D ξ s θ 1 L τ F₁ c₁
    let v₂ := tauFinWave3D ξ s θ (-1) L τ F₂ c₂
    let E : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ))
    let da : Fin 3 → R3 → ℝ := fun k x => b3GradLog γ₁ k x - b3GradLog γ₂ k x
    let dq : R3 → ℝ := fun x => ∑ k : Fin 3, ((b3GradLog γ₁ k x) ^ 2 - (b3GradLog γ₂ k x) ^ 2)
    (∫ x in boxSetND b3 L,
        (-(∑ k : Fin 3, ((da k x : ℝ) : ℂ) * dirDeriv b3 k (fun z => v₁ z * v₂ z) x) +
          (dq x : ℂ) * (v₁ x * v₂ x))) =
      (distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀) +
      (∫ x in boxSetND b3 L,
        ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
          E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)) -
      (∑ k : Fin 3, ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x) -
      (∑ k : Fin 3, ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₂ x) -
      (∫ x in boxSetND b3 L,
        ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)) := by
  intro ξ b ψ₁ ψ₂ v₁ v₂ E da dq
  let M_E : R3 →L[ℝ] ℂ := (-2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ζ₀))
  have hE_M : E = fun x => Complex.exp (M_E x) := funext fun x => by
    dsimp only [E, M_E]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_comm ζ₀ x]
  have hE_c1 : ContDiff ℝ 1 E := by rw [hE_M]; exact Complex.contDiff_exp.comp M_E.contDiff
  have hdE : ∀ (k : Fin 3) (x : R3),
      dirDeriv b3 k E x = (-2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * E x := fun k x => by
    have hfd : HasFDerivAt (fun y => Complex.exp (M_E y)) (Complex.exp (M_E x) • M_E) x := by
      have h1 := (Complex.hasDerivAt_exp (M_E x)).hasFDerivAt.restrictScalars ℝ
      exact (h1.comp x M_E.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [mul_comm])
    unfold dirDeriv
    rw [hE_M, hfd.fderiv, smul_apply, smul_eq_mul]
    dsimp only [M_E]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_comm ζ₀ (b3 k)]
    ring
  have hv12_eq : (fun x => v₁ x * v₂ x) =
      fun x => E x * (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) := funext fun x => by
    dsimp only [v₁, v₂, tauFinWave3D]
    have hph : cgoPlaneWaveND (rotCgoVec3D ξ s θ 1) x *
        cgoPlaneWaveND (rotCgoVec3D ξ s θ (-1)) x = E x := by
      rw [cgoPlaneWaveND_rotCgoVec3D_mul]
      dsimp only [E, ξ]; congr 1
      rw [real_inner_smul_left, real_inner_comm ζ₀ x]; push_cast; ring
    calc cgoPlaneWaveND (rotCgoVec3D ξ s θ 1) x * (1 + ψ₁ x) *
          (cgoPlaneWaveND (rotCgoVec3D ξ s θ (-1)) x * (1 + ψ₂ x))
        = (cgoPlaneWaveND (rotCgoVec3D ξ s θ 1) x *
            cgoPlaneWaveND (rotCgoVec3D ξ s θ (-1)) x) * ((1 + ψ₁ x) * (1 + ψ₂ x)) := by ring
      _ = E x * (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) := by rw [hph]; ring
  have hda_c : ∀ k, Continuous (da k) := fun k =>
    (continuous_b3GradLog hγ₁ hγ₁_pos k).sub (continuous_b3GradLog hγ₂ hγ₂_pos k)
  have hdq_c : Continuous dq := continuous_finsetSum _ fun k _ =>
    ((continuous_b3GradLog hγ₁ hγ₁_pos k).pow 2).sub ((continuous_b3GradLog hγ₂ hγ₂_pos k).pow 2)
  have hψ₁_c : Continuous ψ₁ := (contDiff_tauFinRem3D b L τ F₁ c₁).continuous
  have hψ₂_c : Continuous ψ₂ := (contDiff_tauFinRem3D b L τ F₂ c₂).continuous
  have hdψ₁_c : ∀ k, Continuous (dirDeriv b3 k ψ₁) := fun k =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
      (((contDiff_tauFinRem3D b L τ F₁ c₁).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hdψ₂_c : ∀ k, Continuous (dirDeriv b3 k ψ₂) := fun k =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
      (((contDiff_tauFinRem3D b L τ F₂ c₂).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hI_dist_eq : distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀ =
      ∫ x in boxSetND b3 L,
        ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
          E x := by
    have h1 : ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x),
        distLiouvilleFourier3D L γ ζ₀ =
          ∫ x in boxSetND b3 L,
            ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
                (b3GradLog γ k x : ℂ)) +
              ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ)) * E x := fun {γ} hγ hγ_pos => by
      unfold distLiouvilleFourier3D
      have hterm : ∀ k : Fin 3,
          (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
            ∫ x in boxSetND b3 L, ((fderiv ℝ γ x (b3 k) / (2 * γ x) : ℝ) : ℂ) * E x =
          ∫ x in boxSetND b3 L,
            ((2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ k x : ℂ)) * E x :=
          fun k => by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
        unfold b3GradLog; ring
      have hi_k : ∀ k : Fin 3, IntegrableOn (fun x =>
          ((2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ k x : ℂ)) * E x)
          (boxSetND b3 L) volume := fun k =>
        integrableOn_boxSetND_of_continuous b3 L
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_b3GradLog hγ hγ_pos k))).mul hE_c1.continuous)
      have hi_q : IntegrableOn (fun x =>
          ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) * E x) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
            (continuous_b3GradLog hγ hγ_pos k).pow 2)).mul hE_c1.continuous)
      have hsum : (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
          ∫ x in boxSetND b3 L, ((fderiv ℝ γ x (b3 k) / (2 * γ x) : ℝ) : ℂ) * E x) =
          ∫ x in boxSetND b3 L, ∑ k : Fin 3,
            ((2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ k x : ℂ)) * E x := by
        rw [Finset.sum_congr rfl fun k _ => hterm k, ← integral_finsetSum _ fun k _ => hi_k k]
      change (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
          ∫ x in boxSetND b3 L, ((fderiv ℝ γ x (b3 k) / (2 * γ x) : ℝ) : ℂ) * E x) +
          ∫ x in boxSetND b3 L, ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) * E x = _
      rw [hsum, ← integral_add (integrable_finsetSum _ fun k _ => hi_k k) hi_q]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [← Finset.sum_mul, add_mul]
    have hi1 : IntegrableOn (fun x =>
        ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ₁ k x : ℂ)) +
          ((∑ k : Fin 3, (b3GradLog γ₁ k x) ^ 2 : ℝ) : ℂ)) * E x) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        (((continuous_finsetSum _ fun k _ => continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_b3GradLog hγ₁ hγ₁_pos k))).add
          (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
            (continuous_b3GradLog hγ₁ hγ₁_pos k).pow 2))).mul hE_c1.continuous)
    have hi2 : IntegrableOn (fun x =>
        ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ₂ k x : ℂ)) +
          ((∑ k : Fin 3, (b3GradLog γ₂ k x) ^ 2 : ℝ) : ℂ)) * E x) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        (((continuous_finsetSum _ fun k _ => continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_b3GradLog hγ₂ hγ₂_pos k))).add
          (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
            (continuous_b3GradLog hγ₂ hγ₂_pos k).pow 2))).mul hE_c1.continuous)
    rw [h1 hγ₁ hγ₁_pos, h1 hγ₂ hγ₂_pos, ← integral_sub hi1 hi2]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    dsimp only [da, dq]
    simp only [Complex.ofReal_sum, Complex.ofReal_sub, Finset.sum_sub_distrib]
    have hs : (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
          ((b3GradLog γ₁ k x : ℂ) - (b3GradLog γ₂ k x : ℂ))) =
        (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ₁ k x : ℂ)) -
        (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ₂ k x : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs]; ring
  have hpt : ∀ x : R3,
      (-(∑ k : Fin 3, ((da k x : ℝ) : ℂ) * dirDeriv b3 k (fun z => v₁ z * v₂ z) x) +
        (dq x : ℂ) * (v₁ x * v₂ x)) =
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x +
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) -
      (∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x) -
      (∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₂ x) -
      (∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
        (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)) := fun x => by
    have hdv : ∀ k : Fin 3, dirDeriv b3 k (fun z => v₁ z * v₂ z) x =
        (-2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * E x *
          (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) +
        E x * (dirDeriv b3 k ψ₁ x + dirDeriv b3 k ψ₂ x +
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)) := fun k => by
      rw [hv12_eq]
      have h1 : DifferentiableAt ℝ E x := hE_c1.differentiable one_ne_zero x
      have h2 : DifferentiableAt ℝ ψ₁ x := (contDiff_tauFinRem3D b L τ F₁ c₁).differentiable
        (by simp) x
      have h3 : DifferentiableAt ℝ ψ₂ x := (contDiff_tauFinRem3D b L τ F₂ c₂).differentiable
        (by simp) x
      have hd1 : DifferentiableAt ℝ (fun z => 1 + ψ₁ z) x :=
        (differentiableAt_const (1 : ℂ)).add h2
      have hd2 : DifferentiableAt ℝ (fun z => 1 + ψ₁ z + ψ₂ z) x := hd1.add h3
      have hd3 : DifferentiableAt ℝ (fun z => ψ₁ z * ψ₂ z) x := h2.mul h3
      have hsum_d : DifferentiableAt ℝ (fun z => 1 + ψ₁ z + ψ₂ z + ψ₁ z * ψ₂ z) x := hd2.add hd3
      rw [dirDeriv_mul b3 k h1 hsum_d, hdE k x]
      have hd_inner : dirDeriv b3 k (fun z => 1 + ψ₁ z + ψ₂ z + ψ₁ z * ψ₂ z) x =
          dirDeriv b3 k ψ₁ x + dirDeriv b3 k ψ₂ x +
            (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x) := by
        rw [dirDeriv_add b3 k hd2 hd3, dirDeriv_add b3 k hd1 h3,
          dirDeriv_add b3 k (differentiableAt_const (1 : ℂ)) h2,
          show dirDeriv b3 k (fun _ : R3 => (1 : ℂ)) x = 0 by
            unfold dirDeriv; rw [fderiv_const_apply]; rfl,
          zero_add, dirDeriv_mul b3 k h2 h3]
      rw [hd_inner]
    have hvx : v₁ x * v₂ x = E x * (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) := congrFun hv12_eq x
    rw [hvx]
    simp_rw [hdv]
    have hsplit : (∑ k : Fin 3, (da k x : ℂ) *
          ((-2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * E x *
            (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) +
          E x * (dirDeriv b3 k ψ₁ x + dirDeriv b3 k ψ₂ x +
            (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)))) =
        -(∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) *
          E x * (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) +
        (∑ k : Fin 3, (da k x : ℂ) * E x * dirDeriv b3 k ψ₁ x) +
        (∑ k : Fin 3, (da k x : ℂ) * E x * dirDeriv b3 k ψ₂ x) +
        (∑ k : Fin 3, (da k x : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)) := by
      have ht : ∀ k : Fin 3, (da k x : ℂ) *
          ((-2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * E x *
            (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) +
          E x * (dirDeriv b3 k ψ₁ x + dirDeriv b3 k ψ₂ x +
            (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x))) =
        ((-(2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) *
          E x * (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) +
        (da k x : ℂ) * E x * dirDeriv b3 k ψ₁ x) +
        (da k x : ℂ) * E x * dirDeriv b3 k ψ₂ x +
        (da k x : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x) := fun k => by ring
      rw [Finset.sum_congr rfl fun k _ => ht k, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      congr 3
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
      congr 2; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]; ring
  have hi_dist : IntegrableOn (fun x =>
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      (((continuous_finsetSum _ fun k _ => continuous_const.mul
        (Complex.continuous_ofReal.comp (hda_c k))).add
        (Complex.continuous_ofReal.comp hdq_c)).mul hE_c1.continuous)
  have hi_A : IntegrableOn (fun x =>
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      ((((continuous_finsetSum _ fun k _ => continuous_const.mul
        (Complex.continuous_ofReal.comp (hda_c k))).add
        (Complex.continuous_ofReal.comp hdq_c)).mul hE_c1.continuous).mul
        ((hψ₁_c.add hψ₂_c).add (hψ₁_c.mul hψ₂_c)))
  have hi_B1k : ∀ k : Fin 3, IntegrableOn (fun x =>
      ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x) (boxSetND b3 L) volume := fun k =>
    integrableOn_boxSetND_of_continuous b3 L
      (((Complex.continuous_ofReal.comp (hda_c k)).mul hE_c1.continuous).mul (hdψ₁_c k))
  have hi_B2k : ∀ k : Fin 3, IntegrableOn (fun x =>
      ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₂ x) (boxSetND b3 L) volume := fun k =>
    integrableOn_boxSetND_of_continuous b3 L
      (((Complex.continuous_ofReal.comp (hda_c k)).mul hE_c1.continuous).mul (hdψ₂_c k))
  have hi_B1 : IntegrableOn (fun x =>
      ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x) (boxSetND b3 L) volume :=
    integrable_finsetSum _ fun k _ => hi_B1k k
  have hi_B2 : IntegrableOn (fun x =>
      ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₂ x) (boxSetND b3 L) volume :=
    integrable_finsetSum _ fun k _ => hi_B2k k
  have hi_C : IntegrableOn (fun x =>
      ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
        (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun k _ =>
      ((Complex.continuous_ofReal.comp (hda_c k)).mul hE_c1.continuous).mul
        (((hdψ₁_c k).mul hψ₂_c).add (hψ₁_c.mul (hdψ₂_c k))))
  have hi_dA : IntegrableOn (fun x =>
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x +
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)) (boxSetND b3 L) volume := hi_dist.add hi_A
  have hi_dAB1 : IntegrableOn (fun x =>
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x +
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) -
      ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x)
      (boxSetND b3 L) volume := hi_dA.sub hi_B1
  have hi_dAB12 : IntegrableOn (fun x =>
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x +
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) -
      ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x -
      ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₂ x)
      (boxSetND b3 L) volume := hi_dAB1.sub hi_B2
  rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hpt x,
    integral_sub hi_dAB12 hi_C, integral_sub hi_dAB1 hi_B2, integral_sub hi_dA hi_B1,
    integral_add hi_dist hi_A, ← hI_dist_eq,
    integral_finsetSum _ fun k _ => hi_B1k k, integral_finsetSum _ fun k _ => hi_B2k k]

/-- Linear gradient pairing bound for Term B (`‖∑_k ∫ da_k E ∂_k ψ‖ ≤ 9 (2 L)³ M_g B_w`). -/
private lemma distLiouvilleFourier3D_termB_bound_3D_sl {R L s M_g B_w : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hs : 0 < s) (hMg : 0 ≤ M_g) (hBw : 0 ≤ B_w) (ζ₀ : R3) (θ : ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hγ₁_pos : ∀ x, 0 < γ₁ x) (hγ₂_pos : ∀ x, 0 < γ₂ x)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    {F : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ}
    (hcw : ∑ n ∈ F, (htWeight3D ((2 * Real.pi) • ζ₀) s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 ≤ B_w ^ 2)
    (hgE : ∀ k : Fin 3,
      htEnergy3D ((2 * Real.pi) • ζ₀) s θ σ L τ
        (fun x => conj (((b3GradLog γ₁ k x - b3GradLog γ₂ k x : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)))) ≤
        ENNReal.ofReal (M_g ^ 2)) :
    ‖∑ k : Fin 3, ∫ x in boxSetND b3 L,
        ((b3GradLog γ₁ k x - b3GradLog γ₂ k x : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)) *
          dirDeriv b3 k (tauFinRem3D (rotFrame3D ((2 * Real.pi) • ζ₀) θ) L τ F c) x‖ ≤
      9 * (2 * L) ^ 3 * M_g * B_w := by
  set ξ := (2 * Real.pi) • ζ₀
  set b := rotFrame3D ξ θ
  set ψ := tauFinRem3D b L τ F c
  let E : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ))
  let da : Fin 3 → R3 → ℝ := fun k x => b3GradLog γ₁ k x - b3GradLog γ₂ k x
  have hE_c : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hda_c : ∀ k, Continuous (da k) := fun k =>
    (continuous_b3GradLog hγ₁ hγ₁_pos k).sub (continuous_b3GradLog hγ₂ hγ₂_pos k)
  have hdψ_b : ∀ j, Continuous (dirDeriv b j ψ) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
      (((contDiff_tauFinRem3D b L τ F c).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hda_z : ∀ k x, x ∉ boxSetND b3 L → conj (((da k x : ℝ) : ℂ) * E x) = 0 := fun k x hx => by
    have hnot : R < ‖x‖ := by
      by_contra hle; push Not at hle
      exact hx (closedBall_subset_boxSetND hRL b3 (by
        rwa [Metric.mem_closedBall, dist_zero_right]))
    dsimp only [da]
    rw [b3GradLog_eq_zero_of_notMem_closedBall hsupp₁ k hnot,
      b3GradLog_eq_zero_of_notMem_closedBall hsupp₂ k hnot]
    simp
  have hterm : ∀ k : Fin 3,
      ‖∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ x‖ ≤
        3 * (2 * L) ^ 3 * M_g * B_w := fun k => by
    have hrot : ∀ x : R3, dirDeriv b3 k ψ x =
        ∑ j : Fin 3, (⟪b j, b3 k⟫ : ℂ) * dirDeriv b j ψ x := fun x => by
      unfold dirDeriv
      have hvec : b3 k = ∑ j : Fin 3, ⟪b j, b3 k⟫ • b j := by
        have h1 := (b.sum_repr (b3 k)).symm
        exact h1.trans (Finset.sum_congr rfl fun j _ => by rw [b.repr_apply_apply])
      conv_lhs => rw [hvec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Complex.real_smul]
    have hint_eq : ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ x =
        ∑ j : Fin 3, (⟪b j, b3 k⟫ : ℂ) *
          ∫ x in boxSetND b3 L, conj (conj (((da k x : ℝ) : ℂ) * E x)) *
            dirDeriv b j ψ x := by
      have hcongr : ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ x =
          ∫ x in boxSetND b3 L, ∑ j : Fin 3, (⟪b j, b3 k⟫ : ℂ) *
            (conj (conj (((da k x : ℝ) : ℂ) * E x)) * dirDeriv b j ψ x) :=
        setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
          rw [hrot x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [starRingEnd_self_apply]; ring
      rw [hcongr, integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      · intro j _
        exact integrableOn_boxSetND_of_continuous b3 L
          (continuous_const.mul
            ((Complex.continuous_conj.comp (Complex.continuous_conj.comp
              ((Complex.continuous_ofReal.comp (hda_c k)).mul hE_c))).mul (hdψ_b j)))
    rw [hint_eq]
    calc ‖∑ j : Fin 3, (⟪b j, b3 k⟫ : ℂ) *
            ∫ x in boxSetND b3 L, conj (conj (((da k x : ℝ) : ℂ) * E x)) *
              dirDeriv b j ψ x‖
        ≤ ∑ j : Fin 3, ‖(⟪b j, b3 k⟫ : ℂ) *
            ∫ x in boxSetND b3 L, conj (conj (((da k x : ℝ) : ℂ) * E x)) *
              dirDeriv b j ψ x‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, (2 * L) ^ 3 * M_g * B_w := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hcs : |⟪b j, b3 k⟫| ≤ 1 := by
            calc |⟪b j, b3 k⟫| ≤ ‖b j‖ * ‖b3 k‖ := abs_real_inner_le_norm _ _
              _ = 1 := by rw [b.orthonormal.1 j, b3.orthonormal.1 k, mul_one]
          have hlin := ht_linear_grad_pairing_bound_3D_sl ξ hL hs hMg hBw θ hσ hτ
            (Complex.continuous_conj.comp ((Complex.continuous_ofReal.comp (hda_c k)).mul hE_c))
            (hda_z k) (hgE k) hcw j
          calc |⟪b j, b3 k⟫| * _ ≤ 1 * ((2 * L) ^ 3 * M_g * B_w) :=
                mul_le_mul hcs hlin (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = 3 * (2 * L) ^ 3 * M_g * B_w := by simp; ring
  calc ‖∑ k : Fin 3, ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ x‖
      ≤ ∑ k : Fin 3, ‖∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin 3, 3 * (2 * L) ^ 3 * M_g * B_w := Finset.sum_le_sum fun k _ => hterm k
    _ = 9 * (2 * L) ^ 3 * M_g * B_w := by simp; ring

/-- Quadratic gradient×remainder bound for Term C (`β` cancels completely!). -/
private lemma distLiouvilleFourier3D_termC_bound_3D_sl {L M_a β B_w : ℝ} (hL : 0 < L)
    (hMa : 0 ≤ M_a) (hβ : 0 < β) (_hBw : 0 ≤ B_w) (ζ₀ : R3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (τ : Fin 3 → ℝ) {da : Fin 3 → R3 → ℝ} (hda_c : ∀ k, Continuous (da k))
    (hda_bd : ∀ x ∈ boxSetND b3 L, ∀ k : Fin 3, |da k x| ≤ M_a)
    (F₁ F₂ : Finset (Fin 3 → ℤ)) (c₁ c₂ : (Fin 3 → ℤ) → ℂ)
    (hL2_ψ₁ : ∫ x in boxSetND b3 L, ‖tauFinRem3D b L τ F₁ c₁ x‖ ^ 2 ≤
      (2 * L) ^ 3 * ((2 * L / (Real.pi * β)) * B_w ^ 2))
    (hL2_ψ₂ : ∫ x in boxSetND b3 L, ‖tauFinRem3D b L τ F₂ c₂ x‖ ^ 2 ≤
      (2 * L) ^ 3 * ((2 * L / (Real.pi * β)) * B_w ^ 2))
    (hL2_dψ₁ : ∫ x in boxSetND b3 L,
      ∑ k : Fin 3, ‖dirDeriv b3 k (tauFinRem3D b L τ F₁ c₁) x‖ ^ 2 ≤
        (2 * L) ^ 3 * ((32 * L * β / Real.pi) * B_w ^ 2))
    (hL2_dψ₂ : ∫ x in boxSetND b3 L,
      ∑ k : Fin 3, ‖dirDeriv b3 k (tauFinRem3D b L τ F₂ c₂) x‖ ^ 2 ≤
        (2 * L) ^ 3 * ((32 * L * β / Real.pi) * B_w ^ 2)) :
    let ψ₁ := tauFinRem3D b L τ F₁ c₁
    let ψ₂ := tauFinRem3D b L τ F₂ c₂
    let E : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ))
    ‖∫ x in boxSetND b3 L, ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
        (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖ ≤
      2 * (Real.sqrt 3 * M_a) * (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 := by
  intro ψ₁ ψ₂ E
  have hE_c : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hE_norm : ∀ x : R3, ‖E x‖ = 1 := fun x => by
    dsimp only [E]
    have hre : (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)).re = 0 := by simp [mul_assoc]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hψ₁_c : Continuous ψ₁ := (contDiff_tauFinRem3D b L τ F₁ c₁).continuous
  have hψ₂_c : Continuous ψ₂ := (contDiff_tauFinRem3D b L τ F₂ c₂).continuous
  have hdψ₁_c : ∀ k, Continuous (dirDeriv b3 k ψ₁) := fun k =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
      (((contDiff_tauFinRem3D b L τ F₁ c₁).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hdψ₂_c : ∀ k, Continuous (dirDeriv b3 k ψ₂) := fun k =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
      (((contDiff_tauFinRem3D b L τ F₂ c₂).of_le (by simp)).continuous_fderiv one_ne_zero)
  let g1 : R3 → ℝ := fun x => Real.sqrt (∑ k : Fin 3, ‖dirDeriv b3 k ψ₁ x‖ ^ 2)
  let g2 : R3 → ℝ := fun x => Real.sqrt (∑ k : Fin 3, ‖dirDeriv b3 k ψ₂ x‖ ^ 2)
  have hg1_c : Continuous g1 := (continuous_finsetSum _ fun k _ => (hdψ₁_c k).norm.pow 2).sqrt
  have hg2_c : Continuous g2 := (continuous_finsetSum _ fun k _ => (hdψ₂_c k).norm.pow 2).sqrt
  have hsum_le_sqrt3 : ∀ f : Fin 3 → ℝ, (∀ k, 0 ≤ f k) →
      ∑ k : Fin 3, f k ≤ Real.sqrt 3 * Real.sqrt (∑ k : Fin 3, (f k) ^ 2) := fun f hf => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hcs
    have hrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ => hf k),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hrt
    simpa using hrt
  have hpt : ∀ x ∈ boxSetND b3 L,
      ‖∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖ ≤
        (Real.sqrt 3 * M_a) * (g1 x * ‖ψ₂ x‖ + g2 x * ‖ψ₁ x‖) := fun x hx => by
    have h1 : ‖∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖ ≤
        M_a * ((∑ k : Fin 3, ‖dirDeriv b3 k ψ₁ x‖) * ‖ψ₂ x‖ +
          (∑ k : Fin 3, ‖dirDeriv b3 k ψ₂ x‖) * ‖ψ₁ x‖) := by
      calc _ ≤ ∑ k : Fin 3, ‖((da k x : ℝ) : ℂ) * E x *
            (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin 3, M_a * (‖dirDeriv b3 k ψ₁ x‖ * ‖ψ₂ x‖ +
            ‖dirDeriv b3 k ψ₂ x‖ * ‖ψ₁ x‖) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm x, mul_one]
            refine mul_le_mul (hda_bd x hx k) ?_ (norm_nonneg _) hMa
            calc _ ≤ ‖dirDeriv b3 k ψ₁ x * ψ₂ x‖ + ‖ψ₁ x * dirDeriv b3 k ψ₂ x‖ := norm_add_le _ _
              _ = ‖dirDeriv b3 k ψ₁ x‖ * ‖ψ₂ x‖ + ‖dirDeriv b3 k ψ₂ x‖ * ‖ψ₁ x‖ := by
                  rw [norm_mul, norm_mul, mul_comm ‖ψ₁ x‖]
        _ = M_a * ((∑ k : Fin 3, ‖dirDeriv b3 k ψ₁ x‖) * ‖ψ₂ x‖ +
            (∑ k : Fin 3, ‖dirDeriv b3 k ψ₂ x‖) * ‖ψ₁ x‖) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 := hsum_le_sqrt3 (fun k => ‖dirDeriv b3 k ψ₁ x‖) (fun _ => norm_nonneg _)
    have h3 := hsum_le_sqrt3 (fun k => ‖dirDeriv b3 k ψ₂ x‖) (fun _ => norm_nonneg _)
    calc _ ≤ M_a * ((Real.sqrt 3 * g1 x) * ‖ψ₂ x‖ + (Real.sqrt 3 * g2 x) * ‖ψ₁ x‖) :=
          h1.trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) hMa)
      _ = (Real.sqrt 3 * M_a) * (g1 x * ‖ψ₂ x‖ + g2 x * ‖ψ₁ x‖) := by ring
  have hprod_eq : Real.sqrt ((2 * L) ^ 3 * ((32 * L * β / Real.pi) * B_w ^ 2)) *
      Real.sqrt ((2 * L) ^ 3 * ((2 * L / (Real.pi * β)) * B_w ^ 2)) =
      (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : ((2 * L) ^ 3 * ((32 * L * β / Real.pi) * B_w ^ 2)) *
        ((2 * L) ^ 3 * ((2 * L / (Real.pi * β)) * B_w ^ 2)) =
        ((2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2) ^ 2 := by
      field_simp [Real.pi_ne_zero, hβ.ne']; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hcs_1 : ∫ x in boxSetND b3 L, g1 x * ‖ψ₂ x‖ ≤
      (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 := by
    have h1 := setIntegral_mul_le_sqrt_mul_sqrt_box_sl (L := L)
      (integrableOn_boxSetND_real_of_continuous b3 L (hg1_c.mul hψ₂_c.norm))
      (integrableOn_boxSetND_real_of_continuous b3 L (hg1_c.pow 2))
      (integrableOn_boxSetND_real_of_continuous b3 L (hψ₂_c.norm.pow 2))
    have hg1_sq : (fun x => (g1 x) ^ 2) = fun x => ∑ k : Fin 3, ‖dirDeriv b3 k ψ₁ x‖ ^ 2 :=
      funext fun x => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hg1_sq] at h1
    exact h1.trans ((mul_le_mul (Real.sqrt_le_sqrt hL2_dψ₁) (Real.sqrt_le_sqrt hL2_ψ₂)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq hprod_eq)
  have hcs_2 : ∫ x in boxSetND b3 L, g2 x * ‖ψ₁ x‖ ≤
      (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 := by
    have h1 := setIntegral_mul_le_sqrt_mul_sqrt_box_sl (L := L)
      (integrableOn_boxSetND_real_of_continuous b3 L (hg2_c.mul hψ₁_c.norm))
      (integrableOn_boxSetND_real_of_continuous b3 L (hg2_c.pow 2))
      (integrableOn_boxSetND_real_of_continuous b3 L (hψ₁_c.norm.pow 2))
    have hg2_sq : (fun x => (g2 x) ^ 2) = fun x => ∑ k : Fin 3, ‖dirDeriv b3 k ψ₂ x‖ ^ 2 :=
      funext fun x => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hg2_sq] at h1
    exact h1.trans ((mul_le_mul (Real.sqrt_le_sqrt hL2_dψ₂) (Real.sqrt_le_sqrt hL2_ψ₁)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq hprod_eq)
  have hi_Cn : IntegrableOn (fun x =>
      ‖∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
        (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (continuous_finsetSum _ fun k _ =>
      ((Complex.continuous_ofReal.comp (hda_c k)).mul hE_c).mul
        (((hdψ₁_c k).mul hψ₂_c).add (hψ₁_c.mul (hdψ₂_c k)))).norm
  have hi_g1 : IntegrableOn (fun x => g1 x * ‖ψ₂ x‖) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (hg1_c.mul hψ₂_c.norm)
  have hi_g2 : IntegrableOn (fun x => g2 x * ‖ψ₁ x‖) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (hg2_c.mul hψ₁_c.norm)
  have hi_g12 : IntegrableOn (fun x => (Real.sqrt 3 * M_a) * (g1 x * ‖ψ₂ x‖ + g2 x * ‖ψ₁ x‖))
      (boxSetND b3 L) volume := (hi_g1.add hi_g2).const_mul _
  calc ‖∫ x in boxSetND b3 L, ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖
      ≤ ∫ x in boxSetND b3 L, ‖∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in boxSetND b3 L, (Real.sqrt 3 * M_a) * (g1 x * ‖ψ₂ x‖ + g2 x * ‖ψ₁ x‖) :=
        setIntegral_mono_on hi_Cn hi_g12 (measurableSet_boxSetND b3 L) hpt
    _ = (Real.sqrt 3 * M_a) *
          ((∫ x in boxSetND b3 L, g1 x * ‖ψ₂ x‖) + (∫ x in boxSetND b3 L, g2 x * ‖ψ₁ x‖)) := by
        rw [integral_const_mul, integral_add hi_g1 hi_g2]
    _ ≤ (Real.sqrt 3 * M_a) *
          ((2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 +
            (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hcs_1 hcs_2) (by positivity)
    _ = _ := by ring

/-- **5-Term Haberman–Tataru Fourier-Mode Bound with Explicit DtN Mismatch:**
same as `AH60`'s 4-term bound plus an explicit `+ D_dtn` term for the DtN difference
`‖weakIsoDtNPairingC γ₁ V₁ V₂ - weakIsoDtNPairingC γ₂ V₁ V₂‖ ≤ D_dtn`! -/
private lemma distLiouvilleFourier3D_sub_approx_with_dtn_gap_3D
    {R L c_min C_max M₁ s B_w M_g ε_lift D_dtn : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    (hM₁ : 0 ≤ M₁) (hs : 0 < s) (hBw : 0 ≤ B_w) (hMg : 0 ≤ M_g) (hε_lift : 0 ≤ ε_lift)
    (ζ₀ : R3) (hs_xi : ‖(2 * Real.pi) • ζ₀‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s)
    (hβ_L : 2 * L / Real.pi ≤ cgoBetaND ((2 * Real.pi) • ζ₀) s)
    (θ : ℝ) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hγ₁_grad : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₁ x (b3 j)| ≤ M₁)
    (hγ₂_grad : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₂ x (b3 j)| ≤ M₁)
    {F₁ F₂ : Finset (Fin 3 → ℤ)} {c₁ c₂ : (Fin 3 → ℤ) → ℂ}
    (hc₁_w : ∑ n ∈ F₁, (htWeight3D ((2 * Real.pi) • ζ₀) s θ 1 L τ n) ^ 2 * ‖c₁ n‖ ^ 2 ≤ B_w ^ 2)
    (hc₂_w : ∑ n ∈ F₂, (htWeight3D ((2 * Real.pi) • ζ₀) s θ (-1) L τ n) ^ 2 * ‖c₂ n‖ ^ 2 ≤
      B_w ^ 2)
    (hg_E1 : ∀ k : Fin 3,
      htEnergy3D ((2 * Real.pi) • ζ₀) s θ 1 L τ
        (fun x => conj (((b3GradLog γ₁ k x - b3GradLog γ₂ k x : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)))) ≤
        ENNReal.ofReal (M_g ^ 2))
    (hg_E2 : ∀ k : Fin 3,
      htEnergy3D ((2 * Real.pi) • ζ₀) s θ (-1) L τ
        (fun x => conj (((b3GradLog γ₁ k x - b3GradLog γ₂ k x : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)))) ≤
        ENNReal.ofReal (M_g ^ 2))
    (hlift₁ :
      have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
      let v₁ := tauFinWave3D ((2 * Real.pi) • ζ₀) s θ 1 L τ F₁ c₁
      let u₁ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₁ x
      have hu₁ : ContDiff ℝ 1 u₁ :=
        (contDiff_inv_realCondSqrt_C1 hγ₁ hγ₁_pos).mul
          ((contDiff_tauFinWave3D ((2 * Real.pi) • ζ₀) s θ 1 L τ F₁ c₁).of_le (by norm_num))
      let U₁ := embH1C L hL u₁ hu₁
      let H₁ := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) U₁
      h1GradNormSqC L (U₁.1 - H₁.1, U₁.2 - H₁.2) ≤ ε_lift ^ 2)
    (hlift₂ :
      have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
      let v₂ := tauFinWave3D ((2 * Real.pi) • ζ₀) s θ (-1) L τ F₂ c₂
      let u₂ := fun x => (realCondSqrt γ₂ x)⁻¹ * v₂ x
      have hu₂ : ContDiff ℝ 1 u₂ :=
        (contDiff_inv_realCondSqrt_C1 hγ₂ hγ₂_pos).mul
          ((contDiff_tauFinWave3D ((2 * Real.pi) • ζ₀) s θ (-1) L τ F₂ c₂).of_le (by norm_num))
      let U₂ := embH1C L hL u₂ hu₂
      let H₂ := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂) U₂
      h1GradNormSqC L (U₂.1 - H₂.1, U₂.2 - H₂.2) ≤ ε_lift ^ 2)
    (hdtn_gap :
      let v₁ := tauFinWave3D ((2 * Real.pi) • ζ₀) s θ 1 L τ F₁ c₁
      let v₂ := tauFinWave3D ((2 * Real.pi) • ζ₀) s θ (-1) L τ F₂ c₂
      let V₁ := embH1C L hL v₁
        ((contDiff_tauFinWave3D ((2 * Real.pi) • ζ₀) s θ 1 L τ F₁ c₁).of_le (by norm_num))
      let V₂ := embH1C L hL v₂
        ((contDiff_tauFinWave3D ((2 * Real.pi) • ζ₀) s θ (-1) L τ F₂ c₂).of_le (by norm_num))
      ‖weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ V₁ V₂ -
        weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ V₁ V₂‖ ≤ D_dtn) :
    let ξ := (2 * Real.pi) • ζ₀
    let β := cgoBetaND ξ s
    let ρ_sq := (2 * L / (Real.pi * β)) * B_w ^ 2
    let G_sq := (32 * L * β / Real.pi) * B_w ^ 2
    let G_bd := ((3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (2 * (2 * L) ^ 3 * (1 + ρ_sq)) +
      (2 / c_min) * (2 * (2 * L) ^ 3 * (12 * β ^ 2 * (1 + ρ_sq) + G_sq))) *
      Real.exp (Real.sqrt 3 * L * β)
    let M_a := M₁ / c_min
    let M_q0 := 6 * (M₁ / (2 * c_min)) ^ 2
    let W₀ := 2 * Real.pi * ‖ζ₀‖ * (3 * M_a) + M_q0
    ‖distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀‖ ≤
      4 * C_max * Real.sqrt G_bd * ε_lift + D_dtn +
      W₀ * (2 * L) ^ 3 * (2 * B_w + B_w ^ 2) * Real.sqrt (2 * L / (Real.pi * β)) +
      18 * (2 * L) ^ 3 * M_g * B_w +
      2 * (Real.sqrt 3 * M_a) * (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 := by
  intro ξ β ρ_sq G_sq G_bd M_a M_q0 W₀
  set b := rotFrame3D ξ θ
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hσ1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσ2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hC_max : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  set ψ₁ := tauFinRem3D b L τ F₁ c₁
  set ψ₂ := tauFinRem3D b L τ F₂ c₂
  set v₁ := tauFinWave3D ξ s θ 1 L τ F₁ c₁
  set v₂ := tauFinWave3D ξ s θ (-1) L τ F₂ c₂
  have hv₁ : ContDiff ℝ 2 v₁ := contDiff_tauFinWave3D ξ s θ 1 L τ F₁ c₁
  have hv₂ : ContDiff ℝ 2 v₂ := contDiff_tauFinWave3D ξ s θ (-1) L τ F₂ c₂
  let E : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ))
  have hE_c : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hE_norm : ∀ x : R3, ‖E x‖ = 1 := fun x => by
    dsimp only [E]
    have hre : (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)).re = 0 := by simp [mul_assoc]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  let da : Fin 3 → R3 → ℝ := fun k x => b3GradLog γ₁ k x - b3GradLog γ₂ k x
  let dq : R3 → ℝ := fun x => ∑ k : Fin 3, ((b3GradLog γ₁ k x) ^ 2 - (b3GradLog γ₂ k x) ^ 2)
  have hda_c : ∀ k, Continuous (da k) := fun k =>
    (continuous_b3GradLog hγ₁ hγ₁_pos k).sub (continuous_b3GradLog hγ₂ hγ₂_pos k)
  have hdq_c : Continuous dq := continuous_finsetSum _ fun k _ =>
    ((continuous_b3GradLog hγ₁ hγ₁_pos k).pow 2).sub ((continuous_b3GradLog hγ₂ hγ₂_pos k).pow 2)
  have hda_bd : ∀ x ∈ boxSetND b3 L, ∀ k : Fin 3, |da k x| ≤ M_a := fun x hx k => by
    have h1 : |b3GradLog γ₁ k x| ≤ M₁ / (2 * c_min) := by
      unfold b3GradLog
      rw [abs_div, abs_of_pos (mul_pos two_pos (hγ₁_pos x))]
      exact div_le_div₀ hM₁ (hγ₁_grad x hx k) (by positivity)
        (mul_le_mul_of_nonneg_left (hbnd₁ x).1 zero_le_two)
    have h2 : |b3GradLog γ₂ k x| ≤ M₁ / (2 * c_min) := by
      unfold b3GradLog
      rw [abs_div, abs_of_pos (mul_pos two_pos (hγ₂_pos x))]
      exact div_le_div₀ hM₁ (hγ₂_grad x hx k) (by positivity)
        (mul_le_mul_of_nonneg_left (hbnd₂ x).1 zero_le_two)
    calc |da k x| ≤ |b3GradLog γ₁ k x| + |b3GradLog γ₂ k x| := abs_sub _ _
      _ ≤ M₁ / (2 * c_min) + M₁ / (2 * c_min) := add_le_add h1 h2
      _ = M_a := by dsimp only [M_a]; ring
  have hdq_bd : ∀ x ∈ boxSetND b3 L, |dq x| ≤ M_q0 := fun x hx => by
    have hterm : ∀ k : Fin 3, |(b3GradLog γ₁ k x) ^ 2 - (b3GradLog γ₂ k x) ^ 2| ≤
        2 * (M₁ / (2 * c_min)) ^ 2 := fun k => by
      have h1 : |b3GradLog γ₁ k x| ≤ M₁ / (2 * c_min) := by
        unfold b3GradLog
        rw [abs_div, abs_of_pos (mul_pos two_pos (hγ₁_pos x))]
        exact div_le_div₀ hM₁ (hγ₁_grad x hx k) (by positivity)
          (mul_le_mul_of_nonneg_left (hbnd₁ x).1 zero_le_two)
      have h2 : |b3GradLog γ₂ k x| ≤ M₁ / (2 * c_min) := by
        unfold b3GradLog
        rw [abs_div, abs_of_pos (mul_pos two_pos (hγ₂_pos x))]
        exact div_le_div₀ hM₁ (hγ₂_grad x hx k) (by positivity)
          (mul_le_mul_of_nonneg_left (hbnd₂ x).1 zero_le_two)
      calc |(b3GradLog γ₁ k x) ^ 2 - (b3GradLog γ₂ k x) ^ 2|
          ≤ |(b3GradLog γ₁ k x) ^ 2| + |(b3GradLog γ₂ k x) ^ 2| := abs_sub _ _
        _ = |b3GradLog γ₁ k x| ^ 2 + |b3GradLog γ₂ k x| ^ 2 := by rw [abs_pow, abs_pow]
        _ ≤ (M₁ / (2 * c_min)) ^ 2 + (M₁ / (2 * c_min)) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 2) (pow_le_pow_left₀ (abs_nonneg _) h2 2)
        _ = 2 * (M₁ / (2 * c_min)) ^ 2 := by ring
    calc |dq x| ≤ ∑ k : Fin 3, |(b3GradLog γ₁ k x) ^ 2 - (b3GradLog γ₂ k x) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 3, 2 * (M₁ / (2 * c_min)) ^ 2 := Finset.sum_le_sum fun k _ => hterm k
      _ = M_q0 := by simp [M_q0]; ring
  obtain ⟨hL2_ψ₁, hL2_dψ₁⟩ := ht_rem_l2_and_grad_bounds_3D_sl ξ hL hs hs_xi hs_L θ hσ1 hτ hc₁_w
  obtain ⟨hL2_ψ₂, hL2_dψ₂⟩ := ht_rem_l2_and_grad_bounds_3D_sl ξ hL hs hs_xi hs_L θ hσ2 hτ hc₂_w
  have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) ≤ (2 * L) ^ 3 := by
    have h1 := setIntegral_boxSetND_b3_le_torus_any b hL
      (continuous_const : Continuous fun _ : R3 => (1 : ℝ)) (fun _ => zero_le_one)
    simpa [Measure.real] using h1
  have haless := c1_weak_alessandrini_with_dtn_gap_3D hL hR hRL hc_min hγ₁ hγ₂ hsupp₁ hsupp₂
    hbnd₁ hbnd₂ hv₁ hv₂
  have hdecomp := distLiouvilleFourier3D_sub_decomp_3D_sl (L := L) (s := s) ζ₀ θ τ
    hγ₁ hγ₂ hγ₁_pos hγ₂_pos F₁ F₂ c₁ c₂
  let I_dist : ℂ := distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀
  let I_A : ℂ := ∫ x in boxSetND b3 L,
    ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
      E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)
  let I_B1 : ℂ := ∑ k : Fin 3, ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x
  let I_B2 : ℂ := ∑ k : Fin 3, ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₂ x
  let I_C : ℂ := ∫ x in boxSetND b3 L,
    ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
      (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)
  let I_L : ℂ := ∫ x in boxSetND b3 L,
    (-(∑ k : Fin 3, ((da k x : ℝ) : ℂ) * dirDeriv b3 k (fun z => v₁ z * v₂ z) x) +
      (dq x : ℂ) * (v₁ x * v₂ x))
  have hdecomp' : I_L = I_dist + I_A - I_B1 - I_B2 - I_C := hdecomp
  have hψ₁_c : Continuous ψ₁ := (contDiff_tauFinRem3D b L τ F₁ c₁).continuous
  have hψ₂_c : Continuous ψ₂ := (contDiff_tauFinRem3D b L τ F₂ c₂).continuous
  -- Bound 1: Lift error + DtN gap
  have hbound_L : ‖I_L‖ ≤ 4 * C_max * Real.sqrt G_bd * ε_lift + D_dtn := by
    change ‖∫ x in boxSetND b3 L, _‖ ≤ _
    rw [haless]
    let u₁ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₁ x
    let w₂ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₂ x
    let w₁ := fun x => (realCondSqrt γ₂ x)⁻¹ * v₁ x
    let u₂ := fun x => (realCondSqrt γ₂ x)⁻¹ * v₂ x
    have hu₁ : ContDiff ℝ 1 u₁ :=
      (contDiff_inv_realCondSqrt_C1 hγ₁ hγ₁_pos).mul (hv₁.of_le (by norm_num))
    have hw₂ : ContDiff ℝ 1 w₂ :=
      (contDiff_inv_realCondSqrt_C1 hγ₁ hγ₁_pos).mul (hv₂.of_le (by norm_num))
    have hw₁ : ContDiff ℝ 1 w₁ :=
      (contDiff_inv_realCondSqrt_C1 hγ₂ hγ₂_pos).mul (hv₁.of_le (by norm_num))
    have hu₂ : ContDiff ℝ 1 u₂ :=
      (contDiff_inv_realCondSqrt_C1 hγ₂ hγ₂_pos).mul (hv₂.of_le (by norm_num))
    let V₁ := embH1C L hL v₁ (hv₁.of_le (by norm_num))
    let V₂ := embH1C L hL v₂ (hv₂.of_le (by norm_num))
    let U₁ := embH1C L hL u₁ hu₁
    let W₂ := embH1C L hL w₂ hw₂
    let W₁ := embH1C L hL w₁ hw₁
    let U₂ := embH1C L hL u₂ hu₂
    let H₁ := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) U₁
    let H₂ := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) U₂
    have hW2_bd : h1GradNormSqC L W₂ ≤ G_bd :=
      tau_fin_wave_h1_grad_bound_3D ξ hL hs hc_min hM₁ hBw hs_xi hs_L θ hσ2 hτ hγ₁ hbnd₁
        hγ₁_grad hc₂_w
    have hW1_bd : h1GradNormSqC L W₁ ≤ G_bd :=
      tau_fin_wave_h1_grad_bound_3D ξ hL hs hc_min hM₁ hBw hs_xi hs_L θ hσ1 hτ hγ₂ hbnd₂
        hγ₂_grad hc₁_w
    have hb1 := norm_h1AnisoBilinC_le hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (U₁.1 - H₁.1, U₁.2 - H₁.2) W₂
    have hb2 := norm_h1AnisoBilinC_le hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) W₁ (U₂.1 - H₂.1, U₂.2 - H₂.2)
    have hrt1 : Real.sqrt (h1GradNormSqC L (U₁.1 - H₁.1, U₁.2 - H₁.2)) ≤ ε_lift := by
      calc _ ≤ Real.sqrt (ε_lift ^ 2) := Real.sqrt_le_sqrt hlift₁
        _ = ε_lift := Real.sqrt_sq hε_lift
    have hrt2 : Real.sqrt (h1GradNormSqC L (U₂.1 - H₂.1, U₂.2 - H₂.2)) ≤ ε_lift := by
      calc _ ≤ Real.sqrt (ε_lift ^ 2) := Real.sqrt_le_sqrt hlift₂
        _ = ε_lift := Real.sqrt_sq hε_lift
    have hterm1 : ‖h1AnisoBilinC L (isoMat3 γ₁) (U₁.1 - H₁.1, U₁.2 - H₁.2) W₂‖ ≤
        2 * C_max * Real.sqrt G_bd * ε_lift := by
      calc _ ≤ 2 * C_max * Real.sqrt (h1GradNormSqC L (U₁.1 - H₁.1, U₁.2 - H₁.2)) *
            Real.sqrt (h1GradNormSqC L W₂) := hb1
        _ ≤ 2 * C_max * ε_lift * Real.sqrt G_bd :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrt1 (by positivity))
              (Real.sqrt_le_sqrt hW2_bd) (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    have hterm2 : ‖h1AnisoBilinC L (isoMat3 γ₂) W₁ (U₂.1 - H₂.1, U₂.2 - H₂.2)‖ ≤
        2 * C_max * Real.sqrt G_bd * ε_lift := by
      calc _ ≤ 2 * C_max * Real.sqrt (h1GradNormSqC L W₁) *
            Real.sqrt (h1GradNormSqC L (U₂.1 - H₂.1, U₂.2 - H₂.2)) := hb2
        _ ≤ 2 * C_max * Real.sqrt G_bd * ε_lift :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW1_bd) (by positivity))
              hrt2 (Real.sqrt_nonneg _) (by positivity)
    calc _ ≤ ‖h1AnisoBilinC L (isoMat3 γ₁) (U₁.1 - H₁.1, U₁.2 - H₁.2) W₂ -
            h1AnisoBilinC L (isoMat3 γ₂) W₁ (U₂.1 - H₂.1, U₂.2 - H₂.2)‖ +
          ‖weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ V₁ V₂ -
            weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ V₁ V₂‖ := norm_add_le _ _
      _ ≤ (‖h1AnisoBilinC L (isoMat3 γ₁) (U₁.1 - H₁.1, U₁.2 - H₁.2) W₂‖ +
            ‖h1AnisoBilinC L (isoMat3 γ₂) W₁ (U₂.1 - H₂.1, U₂.2 - H₂.2)‖) + D_dtn :=
          add_le_add (norm_sub_le _ _) hdtn_gap
      _ ≤ (2 * C_max * Real.sqrt G_bd * ε_lift + 2 * C_max * Real.sqrt G_bd * ε_lift) + D_dtn :=
          add_le_add (add_le_add hterm1 hterm2) le_rfl
      _ = 4 * C_max * Real.sqrt G_bd * ε_lift + D_dtn := by ring
  -- Bound 2: Term A
  have hbound_A : ‖I_A‖ ≤
      W₀ * (2 * L) ^ 3 * (2 * B_w + B_w ^ 2) * Real.sqrt (2 * L / (Real.pi * β)) := by
    have hW_pt : ∀ x ∈ boxSetND b3 L,
        ‖((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) +
          (dq x : ℂ)) * E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)‖ ≤
          W₀ * (1 * ‖ψ₁ x‖ + 1 * ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) := fun x hx => by
      rw [norm_mul, norm_mul, hE_norm x, mul_one]
      have hw : ‖(∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) +
            (dq x : ℂ)‖ ≤ W₀ := by
        have hs : ‖∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)‖ ≤
            2 * Real.pi * ‖ζ₀‖ * (3 * M_a) := by
          calc _ ≤ ∑ k : Fin 3, ‖(2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _k : Fin 3, 2 * Real.pi * ‖ζ₀‖ * M_a := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
                  Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
                have hcs : |⟪b3 k, ζ₀⟫| ≤ ‖ζ₀‖ := by
                  calc |⟪b3 k, ζ₀⟫| ≤ ‖b3 k‖ * ‖ζ₀‖ := abs_real_inner_le_norm _ _
                    _ = ‖ζ₀‖ := by rw [b3.orthonormal.1 k, one_mul]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hcs (by positivity))
                  (hda_bd x hx k) (abs_nonneg _) (by positivity)
            _ = 2 * Real.pi * ‖ζ₀‖ * (3 * M_a) := by simp; ring
        have hq : ‖(dq x : ℂ)‖ ≤ M_q0 := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hdq_bd x hx
        exact (norm_add_le _ _).trans (add_le_add hs hq)
      have hψ : ‖ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x‖ ≤ 1 * ‖ψ₁ x‖ + 1 * ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖ := by
        calc _ ≤ ‖ψ₁ x + ψ₂ x‖ + ‖ψ₁ x * ψ₂ x‖ := norm_add_le _ _
          _ ≤ (‖ψ₁ x‖ + ‖ψ₂ x‖) + ‖ψ₁ x‖ * ‖ψ₂ x‖ := by
              rw [norm_mul]; exact add_le_add (norm_add_le _ _) le_rfl
          _ = _ := by ring
      exact mul_le_mul hw hψ (norm_nonneg _) (by dsimp only [W₀, M_a, M_q0]; positivity)
    have hi_norm : IntegrableOn (fun x =>
        ‖((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) +
          (dq x : ℂ)) * E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)‖) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L
        ((((continuous_finsetSum _ fun k _ => continuous_const.mul
          (Complex.continuous_ofReal.comp (hda_c k))).add
          (Complex.continuous_ofReal.comp hdq_c)).mul hE_c).mul
          ((hψ₁_c.add hψ₂_c).add (hψ₁_c.mul hψ₂_c))).norm
    have hi_p1 : IntegrableOn (fun x => (1 : ℝ) * ‖ψ₁ x‖) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (continuous_const.mul hψ₁_c.norm)
    have hi_p2 : IntegrableOn (fun x => (1 : ℝ) * ‖ψ₂ x‖) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (continuous_const.mul hψ₂_c.norm)
    have hi_p12 : IntegrableOn (fun x => ‖ψ₁ x‖ * ‖ψ₂ x‖) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (hψ₁_c.norm.mul hψ₂_c.norm)
    have hcs1 : ∫ x in boxSetND b3 L, (1 : ℝ) * ‖ψ₁ x‖ ≤
        (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w := by
      have h1 := setIntegral_mul_le_sqrt_mul_sqrt_box_sl (L := L)
        hi_p1 (integrableOn_boxSetND_real_of_continuous b3 L continuous_const)
        (integrableOn_boxSetND_real_of_continuous b3 L (hψ₁_c.norm.pow 2))
      have h1sq : ∫ _x in boxSetND b3 L, (1 : ℝ) ^ 2 ≤ (2 * L) ^ 3 := by
        simpa [one_pow] using hvol
      calc _ ≤ Real.sqrt ((2 * L) ^ 3) * Real.sqrt ((2 * L) ^ 3 * ρ_sq) :=
            h1.trans (mul_le_mul (Real.sqrt_le_sqrt h1sq) (Real.sqrt_le_sqrt hL2_ψ₁)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w := by
            rw [Real.sqrt_mul (by positivity), ← mul_assoc,
              Real.mul_self_sqrt (by positivity),
              show ρ_sq = (2 * L / (Real.pi * β)) * B_w ^ 2 from rfl,
              Real.sqrt_mul (by positivity), Real.sqrt_sq hBw]; ring
    have hcs2 : ∫ x in boxSetND b3 L, (1 : ℝ) * ‖ψ₂ x‖ ≤
        (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w := by
      have h1 := setIntegral_mul_le_sqrt_mul_sqrt_box_sl (L := L)
        hi_p2 (integrableOn_boxSetND_real_of_continuous b3 L continuous_const)
        (integrableOn_boxSetND_real_of_continuous b3 L (hψ₂_c.norm.pow 2))
      have h1sq : ∫ _x in boxSetND b3 L, (1 : ℝ) ^ 2 ≤ (2 * L) ^ 3 := by
        simpa [one_pow] using hvol
      calc _ ≤ Real.sqrt ((2 * L) ^ 3) * Real.sqrt ((2 * L) ^ 3 * ρ_sq) :=
            h1.trans (mul_le_mul (Real.sqrt_le_sqrt h1sq) (Real.sqrt_le_sqrt hL2_ψ₂)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w := by
            rw [Real.sqrt_mul (by positivity), ← mul_assoc,
              Real.mul_self_sqrt (by positivity),
              show ρ_sq = (2 * L / (Real.pi * β)) * B_w ^ 2 from rfl,
              Real.sqrt_mul (by positivity), Real.sqrt_sq hBw]; ring
    have hcs12 : ∫ x in boxSetND b3 L, ‖ψ₁ x‖ * ‖ψ₂ x‖ ≤
        (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w ^ 2 := by
      have h1 := setIntegral_mul_le_sqrt_mul_sqrt_box_sl (L := L)
        hi_p12 (integrableOn_boxSetND_real_of_continuous b3 L (hψ₁_c.norm.pow 2))
        (integrableOn_boxSetND_real_of_continuous b3 L (hψ₂_c.norm.pow 2))
      have ht_le1 : 2 * L / (Real.pi * β) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h2 := mul_le_mul_of_nonneg_left hβ_L Real.pi_pos.le
        rwa [mul_div_cancel₀ _ Real.pi_ne_zero] at h2
      have ht_le_sqrt : 2 * L / (Real.pi * β) ≤ Real.sqrt (2 * L / (Real.pi * β)) := by
        have hsq : (2 * L / (Real.pi * β)) ^ 2 ≤ 2 * L / (Real.pi * β) := by
          nlinarith [show (0 : ℝ) ≤ 2 * L / (Real.pi * β) by positivity]
        calc 2 * L / (Real.pi * β)
            = Real.sqrt ((2 * L / (Real.pi * β)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (2 * L / (Real.pi * β)) := Real.sqrt_le_sqrt hsq
      calc _ ≤ Real.sqrt ((2 * L) ^ 3 * ρ_sq) * Real.sqrt ((2 * L) ^ 3 * ρ_sq) :=
            h1.trans (mul_le_mul (Real.sqrt_le_sqrt hL2_ψ₁) (Real.sqrt_le_sqrt hL2_ψ₂)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (2 * L) ^ 3 * (2 * L / (Real.pi * β)) * B_w ^ 2 := by
            rw [Real.mul_self_sqrt (by dsimp only [ρ_sq]; positivity)]; dsimp only [ρ_sq]; ring
        _ ≤ (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w ^ 2 := by gcongr
    have hW0_nn : 0 ≤ W₀ := by dsimp only [W₀, M_a, M_q0]; positivity
    have hi_p12_sum : IntegrableOn (fun x => (1 : ℝ) * ‖ψ₁ x‖ + 1 * ‖ψ₂ x‖)
        (boxSetND b3 L) volume := hi_p1.add hi_p2
    have hi_p_all : IntegrableOn (fun x => W₀ * (1 * ‖ψ₁ x‖ + 1 * ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖))
        (boxSetND b3 L) volume := (hi_p12_sum.add hi_p12).const_mul W₀
    calc ‖I_A‖ ≤ ∫ x in boxSetND b3 L,
          ‖((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) +
            (dq x : ℂ)) * E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in boxSetND b3 L, W₀ * (1 * ‖ψ₁ x‖ + 1 * ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) :=
          setIntegral_mono_on hi_norm hi_p_all (measurableSet_boxSetND b3 L) hW_pt
      _ = W₀ * ((∫ x in boxSetND b3 L, (1 : ℝ) * ‖ψ₁ x‖) +
            (∫ x in boxSetND b3 L, (1 : ℝ) * ‖ψ₂ x‖) +
            (∫ x in boxSetND b3 L, ‖ψ₁ x‖ * ‖ψ₂ x‖)) := by
          rw [integral_const_mul, integral_add hi_p12_sum hi_p12, integral_add hi_p1 hi_p2]
      _ ≤ W₀ * ((2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w +
            (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w +
            (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hcs1 hcs2) hcs12) hW0_nn
      _ = _ := by ring
  have hbound_B1 : ‖I_B1‖ ≤ 9 * (2 * L) ^ 3 * M_g * B_w :=
    distLiouvilleFourier3D_termB_bound_3D_sl hL hRL hs hMg hBw ζ₀ θ hσ1 hτ hγ₁ hγ₂
      hγ₁_pos hγ₂_pos hsupp₁ hsupp₂ hc₁_w hg_E1
  have hbound_B2 : ‖I_B2‖ ≤ 9 * (2 * L) ^ 3 * M_g * B_w :=
    distLiouvilleFourier3D_termB_bound_3D_sl hL hRL hs hMg hBw ζ₀ θ hσ2 hτ hγ₁ hγ₂
      hγ₁_pos hγ₂_pos hsupp₁ hsupp₂ hc₂_w hg_E2
  have hbound_C : ‖I_C‖ ≤
      2 * (Real.sqrt 3 * M_a) * (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 :=
    distLiouvilleFourier3D_termC_bound_3D_sl hL (by dsimp only [M_a]; positivity) hβ hBw ζ₀ b τ
      hda_c hda_bd F₁ F₂ c₁ c₂ hL2_ψ₁ hL2_ψ₂ hL2_dψ₁ hL2_dψ₂
  have hrearr : I_dist = I_L - I_A + I_B1 + I_B2 + I_C := by rw [hdecomp']; ring
  change ‖I_dist‖ ≤ _
  rw [hrearr]
  have htri : ‖I_L - I_A + I_B1 + I_B2 + I_C‖ ≤ ‖I_L‖ + ‖I_A‖ + ‖I_B1‖ + ‖I_B2‖ + ‖I_C‖ := by
    calc _ ≤ ‖I_L - I_A + I_B1 + I_B2‖ + ‖I_C‖ := norm_add_le _ _
      _ ≤ (‖I_L - I_A + I_B1‖ + ‖I_B2‖) + ‖I_C‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖I_L - I_A‖ + ‖I_B1‖) + ‖I_B2‖) + ‖I_C‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ (((‖I_L‖ + ‖I_A‖) + ‖I_B1‖) + ‖I_B2‖) + ‖I_C‖ :=
          add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
  linarith only [htri, hbound_L, hbound_A, hbound_B1, hbound_B2, hbound_C]

/-- **Explicit `ε`-Independent Smooth-Potential Bound `M_q(r)`:**
for ANY `C¹` conductivity `γ` with `c_min ≤ γ` and `|∂_k γ| ≤ K` everywhere, and any splitting
scale `r > 0`, `|∑_k ∂_k (mollify3D r (b3GradLog γ k)) x + ∑_k (b3GradLog γ k x)²|` is bounded by
`3 * ((35 / 16) / r) * (K / (2 * c_min)) + 3 * (K / (2 * c_min)) ^ 2` — completely independent of
the inner mollification scale `ε`! -/
private lemma abs_fderiv_mollify3D_b3GradLog_le {r K c_min : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hγ_lo : ∀ x, c_min ≤ γ x) (hγ_grad : ∀ (x : R3) (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K)
    (x : R3) :
    |∑ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ k)) x (b3 k) +
        ∑ k : Fin 3, (b3GradLog γ k x) ^ 2| ≤
      3 * ((35 / 16 : ℝ) / r) * (K / (2 * c_min)) + 3 * (K / (2 * c_min)) ^ 2 := by
  have hγ_pos : ∀ z, 0 < γ z := fun z => lt_of_lt_of_le hc_min (hγ_lo z)
  have ha_bd : ∀ (k : Fin 3) (z : R3), |b3GradLog γ k z| ≤ K / (2 * c_min) := fun k z => by
    unfold b3GradLog
    rw [abs_div, abs_of_pos (mul_pos two_pos (hγ_pos z))]
    exact div_le_div₀ hK (hγ_grad z k) (by positivity)
      (mul_le_mul_of_nonneg_left (hγ_lo z) zero_le_two)
  have hd_bd : ∀ k : Fin 3, |fderiv ℝ (mollify3D r (b3GradLog γ k)) x (b3 k)| ≤
      ((35 / 16 : ℝ) / r) * (K / (2 * c_min)) := fun k => by
    have hcd := contDiff_mollify3D_two hr (by positivity : 0 ≤ K / (2 * c_min))
      (continuous_b3GradLog hγ hγ_pos k).aestronglyMeasurable (ha_bd k)
    rw [hcd.2.1 k x]
    have hd1_c : Continuous (polyMollifier3D_d1 r k) := by
      have heq : polyMollifier3D_d1 r k = fun y => fderiv ℝ (polyMollifier3D r) y (b3 k) :=
        funext fun y => (fderiv_polyMollifier3D_basis hr k y).symm
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
        ((contDiff_polyMollifier3D hr).continuous_fderiv (by norm_num))
    have hd1_int : Integrable (fun y : R3 => |polyMollifier3D_d1 r k y|) volume := by
      refine hd1_c.abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : R3) (Real.sqrt 3 * r + 1)) fun y hy => ?_)
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have hgt0 : Real.sqrt 3 * r < ‖y‖ := by linarith
      have hev : polyMollifier3D r =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt0] with z hz
        exact polyMollifier3D_eq_zero_of_norm_gt hr hz
      have h0 : polyMollifier3D_d1 r k y = 0 := by
        rw [← fderiv_polyMollifier3D_basis hr k y, hev.fderiv_eq]; simp
      exact hy (by dsimp only; rw [h0, abs_zero])
    have hi_lhs : Integrable (fun y : R3 =>
        |polyMollifier3D_d1 r k y * b3GradLog γ k (x - y)|) volume :=
      (hd1_int.mul_const (K / (2 * c_min))).mono'
        ((hd1_c.mul ((continuous_b3GradLog hγ hγ_pos k).comp
          (continuous_const.sub continuous_id))).abs.aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
          exact mul_le_mul_of_nonneg_left (ha_bd k (x - y)) (abs_nonneg _))
    calc |∫ y : R3, polyMollifier3D_d1 r k y * b3GradLog γ k (x - y)|
        ≤ ∫ y : R3, |polyMollifier3D_d1 r k y * b3GradLog γ k (x - y)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y : R3, |polyMollifier3D_d1 r k y| * (K / (2 * c_min)) :=
          integral_mono hi_lhs (hd1_int.mul_const _) fun y => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ha_bd k (x - y)) (abs_nonneg _)
      _ = ((35 / 16 : ℝ) / r) * (K / (2 * c_min)) := by
          rw [integral_mul_const, integral_abs_polyMollifier3D_d1_eq hr k]
  have h1 : |∑ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ k)) x (b3 k)| ≤
      3 * ((35 / 16 : ℝ) / r) * (K / (2 * c_min)) := by
    calc _ ≤ ∑ k : Fin 3, |fderiv ℝ (mollify3D r (b3GradLog γ k)) x (b3 k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 3, ((35 / 16 : ℝ) / r) * (K / (2 * c_min)) :=
          Finset.sum_le_sum fun k _ => hd_bd k
      _ = 3 * ((35 / 16 : ℝ) / r) * (K / (2 * c_min)) := by simp; ring
  have h2 : |∑ k : Fin 3, (b3GradLog γ k x) ^ 2| ≤ 3 * (K / (2 * c_min)) ^ 2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc _ ≤ ∑ _k : Fin 3, (K / (2 * c_min)) ^ 2 := Finset.sum_le_sum fun k _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_bd k x) 2
      _ = 3 * (K / (2 * c_min)) ^ 2 := by simp
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- **Quantitative Convergence of Mollified to Weak Distributional Liouville Fourier:**
explicitly bounds the Fourier-mode approximation error in terms of `L²` gradient convergence. -/
private lemma distLiouvilleFourier3D_mollify_sub_weak_le {L K c_min C_max ε δ_L2 : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) (hc_min : 0 < c_min) (hε : 0 < ε) (hδ : 0 ≤ δ_L2)
    {γ : R3 → ℝ} (hγ_cont : Continuous γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hlip : ∀ x y : R3, |γ x - γ y| ≤ K * ‖x - y‖)
    {g : Fin 3 → R3 → ℝ} (hg_mem : ∀ k, MemLp (g k) 2 volume) (hg_bd : ∀ k x, |g k x| ≤ K)
    (hg_comm : ∀ (k : Fin 3) (h : ℝ), 0 < h → ∀ x : R3,
      fderiv ℝ (mollify3D h γ) x (b3 k) = mollify3D h (g k) x)
    (hL2 : ∀ k : Fin 3, ∫ x : R3, (b3GradLog (mollify3D ε γ) k x - g k x / (2 * γ x)) ^ 2 ≤
      δ_L2 ^ 2)
    (ζ₀ : R3) :
    ‖distLiouvilleFourier3D L (mollify3D ε γ) ζ₀ - distLiouvilleFourier3D_weak L γ g ζ₀‖ ≤
      3 * (2 * Real.pi * ‖ζ₀‖ + K / c_min) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  have hγ_bd : ∀ z, |γ z| ≤ C_max := fun z => abs_le.mpr ⟨by linarith [(hbnd z).1], (hbnd z).2⟩
  have hm_cd : ContDiff ℝ 2 (mollify3D ε γ) :=
    (contDiff_mollify3D_two hε hCmax.le hγ_cont.aestronglyMeasurable hγ_bd).1
  have hm_bnd : ∀ x, c_min ≤ mollify3D ε γ x ∧ mollify3D ε γ x ≤ C_max :=
    mollify3D_bounds hε hγ_cont.aestronglyMeasurable hbnd
  have hm_pos : ∀ x, 0 < mollify3D ε γ x := fun x => lt_of_lt_of_le hc_min (hm_bnd x).1
  let E : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ))
  have hE_c : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hE_norm : ∀ x, ‖E x‖ = 1 := fun x => by
    dsimp only [E]
    have hre : (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)).re = 0 := by simp [mul_assoc]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  let a_ε : Fin 3 → R3 → ℝ := fun k x => b3GradLog (mollify3D ε γ) k x
  let a : Fin 3 → R3 → ℝ := fun k x => g k x / (2 * γ x)
  have haε_c : ∀ k, Continuous (a_ε k) := fun k =>
    continuous_b3GradLog (hm_cd.of_le (by norm_num)) hm_pos k
  have haε_bd : ∀ k x, |a_ε k x| ≤ K / (2 * c_min) := fun k x => by
    dsimp only [a_ε, b3GradLog]
    rw [abs_div, abs_of_pos (mul_pos two_pos (hm_pos x))]
    exact div_le_div₀ hK
      (abs_fderiv_mollify3D_le_lip hε hK hCmax.le hγ_cont.aestronglyMeasurable hγ_bd hlip k x)
      (by positivity) (mul_le_mul_of_nonneg_left (hm_bnd x).1 zero_le_two)
  have ha_bd : ∀ k x, |a k x| ≤ K / (2 * c_min) := fun k x => by
    dsimp only [a]
    rw [abs_div, abs_of_pos (mul_pos two_pos (hγ_pos x))]
    exact div_le_div₀ hK (hg_bd k x) (by positivity)
      (mul_le_mul_of_nonneg_left (hbnd x).1 zero_le_two)
  have ha_sm : ∀ k, AEStronglyMeasurable (a k) volume := fun k => by
    have heq : a k = fun x => g k x * (2 * γ x)⁻¹ := funext fun x => div_eq_mul_inv _ _
    rw [heq]
    exact (hg_mem k).aestronglyMeasurable.mul
      ((continuous_const.mul hγ_cont).inv₀ fun x =>
        (mul_pos two_pos (hγ_pos x)).ne').aestronglyMeasurable
  have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) ≤ (2 * L) ^ 3 := by
    have h1 := setIntegral_boxSetND_b3_le_torus_any b3 hL
      (continuous_const : Continuous fun _ : R3 => (1 : ℝ)) (fun _ => zero_le_one)
    simpa [Measure.real] using h1
  have hL1_diff : ∀ k : Fin 3, ∫ x in boxSetND b3 L, |a_ε k x - a k x| ≤
      Real.sqrt ((2 * L) ^ 3) * δ_L2 := fun k => by
    have hi_1 : IntegrableOn (fun _ : R3 => (1 : ℝ) ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L continuous_const
    have hi_d : IntegrableOn (fun x => |a_ε k x - a k x|) (boxSetND b3 L) volume := by
      refine (integrableOn_boxSetND_real_of_continuous b3 L
        (continuous_const : Continuous fun _ : R3 => K / c_min)).mono'
        ((continuous_abs.comp_aestronglyMeasurable
          ((haε_c k).aestronglyMeasurable.sub (ha_sm k))).restrict)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      calc |a_ε k x - a k x| ≤ |a_ε k x| + |a k x| := abs_sub _ _
        _ ≤ K / (2 * c_min) + K / (2 * c_min) := add_le_add (haε_bd k x) (ha_bd k x)
        _ = K / c_min := by ring
    have hi_d2 : IntegrableOn (fun x => |a_ε k x - a k x| ^ 2) (boxSetND b3 L) volume := by
      refine (integrableOn_boxSetND_real_of_continuous b3 L
        (continuous_const : Continuous fun _ : R3 => (K / c_min) ^ 2)).mono'
        (((continuous_abs.comp_aestronglyMeasurable
          ((haε_c k).aestronglyMeasurable.sub (ha_sm k))).pow 2).restrict)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |a_ε k x - a k x| ≤ K / c_min := by
        calc |a_ε k x - a k x| ≤ |a_ε k x| + |a k x| := abs_sub _ _
          _ ≤ K / (2 * c_min) + K / (2 * c_min) := add_le_add (haε_bd k x) (ha_bd k x)
          _ = K / c_min := by ring
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hcs := setIntegral_mul_le_sqrt_mul_sqrt_box_sl (L := L)
      (f := fun _ => (1 : ℝ)) (g := fun x => |a_ε k x - a k x|)
      (by simpa [one_mul] using hi_d) hi_1 hi_d2
    have hbox_le : ∫ x in boxSetND b3 L, |a_ε k x - a k x| ^ 2 ≤ δ_L2 ^ 2 := by
      have hsq_eq : (fun x => |a_ε k x - a k x| ^ 2) = fun x => (a_ε k x - a k x) ^ 2 :=
        funext fun x => sq_abs _
      rw [hsq_eq]
      have hfull_int : Integrable (fun x : R3 => (a_ε k x - a k x) ^ 2) volume := by
        have h1 : Integrable (fun x : R3 => (mollify3D ε (g k) x) ^ 2) volume :=
          (mollify3D_L2_le_L2 hε (hg_mem k)).1
        have h2 : Integrable (fun x : R3 => (g k x) ^ 2) volume :=
          ((memLp_two_iff_integrable_sq_norm (hg_mem k).aestronglyMeasurable).mp (hg_mem k)).congr
            (Eventually.of_forall fun x => by simp [Real.norm_eq_abs, sq_abs])
        refine ((h1.add h2).const_mul (1 / (2 * c_min ^ 2))).mono'
          (((haε_c k).aestronglyMeasurable.sub (ha_sm k)).pow 2)
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have haε_sq : (a_ε k x) ^ 2 ≤ (mollify3D ε (g k) x) ^ 2 / (4 * c_min ^ 2) := by
          dsimp only [a_ε, b3GradLog]
          rw [hg_comm k ε hε x, div_pow, mul_pow]
          have hden : 4 * c_min ^ 2 ≤ 2 ^ 2 * mollify3D ε γ x ^ 2 := by
            have := pow_le_pow_left₀ hc_min.le (hm_bnd x).1 2; linarith
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
        have ha_sq : (a k x) ^ 2 ≤ (g k x) ^ 2 / (4 * c_min ^ 2) := by
          dsimp only [a]; rw [div_pow, mul_pow]
          have hden : 4 * c_min ^ 2 ≤ 2 ^ 2 * γ x ^ 2 := by
            have := pow_le_pow_left₀ hc_min.le (hbnd x).1 2; linarith
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
        have hsq2 : (a_ε k x - a k x) ^ 2 ≤ 2 * (a_ε k x) ^ 2 + 2 * (a k x) ^ 2 := by
          nlinarith [sq_nonneg (a_ε k x + a k x)]
        dsimp only [Pi.add_apply]
        have hcomb : 2 * ((mollify3D ε (g k) x) ^ 2 / (4 * c_min ^ 2)) +
            2 * ((g k x) ^ 2 / (4 * c_min ^ 2)) =
            1 / (2 * c_min ^ 2) * (mollify3D ε (g k) x ^ 2 + g k x ^ 2) := by ring
        linarith only [hsq2, haε_sq, ha_sq, hcomb]
      exact (setIntegral_le_integral hfull_int (Eventually.of_forall fun _ => sq_nonneg _)).trans
        (hL2 k)
    calc ∫ x in boxSetND b3 L, |a_ε k x - a k x|
        = ∫ x in boxSetND b3 L, (1 : ℝ) * |a_ε k x - a k x| := by simp [one_mul]
      _ ≤ Real.sqrt (∫ _x in boxSetND b3 L, (1 : ℝ) ^ 2) *
          Real.sqrt (∫ x in boxSetND b3 L, |a_ε k x - a k x| ^ 2) := hcs
      _ ≤ Real.sqrt ((2 * L) ^ 3) * Real.sqrt (δ_L2 ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (by simpa [one_pow] using hvol))
            (Real.sqrt_le_sqrt hbox_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((2 * L) ^ 3) * δ_L2 := by rw [Real.sqrt_sq hδ]
  -- Now bound linear part and quadratic part
  unfold distLiouvilleFourier3D distLiouvilleFourier3D_weak
  have hlin_int1 : ∀ k : Fin 3, IntegrableOn (fun x => ((a_ε k x : ℝ) : ℂ) * E x)
      (boxSetND b3 L) volume := fun k =>
    integrableOn_boxSetND_of_continuous b3 L ((Complex.continuous_ofReal.comp (haε_c k)).mul hE_c)
  have hlin_int2 : ∀ k : Fin 3, IntegrableOn (fun x => ((a k x : ℝ) : ℂ) * E x)
      (boxSetND b3 L) volume := fun k => by
    refine (integrableOn_boxSetND_real_of_continuous b3 L
      (continuous_const : Continuous fun _ : R3 => K / (2 * c_min))).mono'
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable (ha_sm k)).mul
        hE_c.aestronglyMeasurable).restrict)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm x, mul_one]; exact ha_bd k x
  have hlin_bd : ‖(∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
        ∫ x in boxSetND b3 L, ((a_ε k x : ℝ) : ℂ) * E x) -
      (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
        ∫ x in boxSetND b3 L, ((a k x : ℝ) : ℂ) * E x)‖ ≤
      3 * (2 * Real.pi * ‖ζ₀‖) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k : Fin 3, ‖(2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
            (∫ x in boxSetND b3 L, ((a_ε k x : ℝ) : ℂ) * E x) -
            (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
            (∫ x in boxSetND b3 L, ((a k x : ℝ) : ℂ) * E x)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 3, (2 * Real.pi * ‖ζ₀‖) * (Real.sqrt ((2 * L) ^ 3) * δ_L2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← mul_sub, norm_mul, ← integral_sub (hlin_int1 k) (hlin_int2 k)]
          have hc : ‖2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)‖ ≤ 2 * Real.pi * ‖ζ₀‖ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
            have hcs : |⟪b3 k, ζ₀⟫| ≤ ‖ζ₀‖ := by
              calc |⟪b3 k, ζ₀⟫| ≤ ‖b3 k‖ * ‖ζ₀‖ := abs_real_inner_le_norm _ _
                _ = ‖ζ₀‖ := by rw [b3.orthonormal.1 k, one_mul]
            exact mul_le_mul_of_nonneg_left hcs (by positivity)
          have hi : ‖∫ x in boxSetND b3 L, (((a_ε k x : ℝ) : ℂ) * E x -
              ((a k x : ℝ) : ℂ) * E x)‖ ≤ Real.sqrt ((2 * L) ^ 3) * δ_L2 := by
            calc _ ≤ ∫ x in boxSetND b3 L, ‖((a_ε k x : ℝ) : ℂ) * E x -
                  ((a k x : ℝ) : ℂ) * E x‖ := norm_integral_le_integral_norm _
              _ = ∫ x in boxSetND b3 L, |a_ε k x - a k x| :=
                  setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
                    rw [← sub_mul, norm_mul, hE_norm x, mul_one, ← Complex.ofReal_sub,
                      Complex.norm_real, Real.norm_eq_abs]
              _ ≤ Real.sqrt ((2 * L) ^ 3) * δ_L2 := hL1_diff k
          exact mul_le_mul hc hi (norm_nonneg _) (by positivity)
      _ = 3 * (2 * Real.pi * ‖ζ₀‖) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by simp; ring
  have hq_int1 : IntegrableOn (fun x => ((∑ k : Fin 3, (a_ε k x) ^ 2 : ℝ) : ℂ) * E x)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      ((Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun k _ => (haε_c k).pow 2)).mul hE_c)
  have hq_int2 : IntegrableOn (fun x => ((∑ k : Fin 3, (a k x) ^ 2 : ℝ) : ℂ) * E x)
      (boxSetND b3 L) volume := by
    refine (integrableOn_boxSetND_real_of_continuous b3 L
      (continuous_const : Continuous fun _ : R3 => 3 * (K / (2 * c_min)) ^ 2)).mono'
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum _ fun k _ => (ha_sm k).pow 2)).mul
        hE_c.aestronglyMeasurable).restrict)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm x, mul_one,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc _ ≤ ∑ _k : Fin 3, (K / (2 * c_min)) ^ 2 := Finset.sum_le_sum fun k _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_bd k x) 2
      _ = 3 * (K / (2 * c_min)) ^ 2 := by simp
  have hq_bd : ‖(∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a_ε k x) ^ 2 : ℝ) : ℂ) * E x) -
      (∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a k x) ^ 2 : ℝ) : ℂ) * E x)‖ ≤
      3 * (K / c_min) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by
    rw [← integral_sub hq_int1 hq_int2]
    have hi_norm : IntegrableOn (fun x => ‖((∑ k : Fin 3, (a_ε k x) ^ 2 : ℝ) : ℂ) * E x -
        ((∑ k : Fin 3, (a k x) ^ 2 : ℝ) : ℂ) * E x‖) (boxSetND b3 L) volume :=
      (hq_int1.sub hq_int2).norm
    have hi_rhs_k : ∀ k : Fin 3, IntegrableOn (fun x => (K / c_min) * |a_ε k x - a k x|)
        (boxSetND b3 L) volume := fun k => by
      have hi_d : IntegrableOn (fun x => |a_ε k x - a k x|) (boxSetND b3 L) volume := by
        refine (integrableOn_boxSetND_real_of_continuous b3 L
          (continuous_const : Continuous fun _ : R3 => K / c_min)).mono'
          ((continuous_abs.comp_aestronglyMeasurable
            ((haε_c k).aestronglyMeasurable.sub (ha_sm k))).restrict)
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        calc |a_ε k x - a k x| ≤ |a_ε k x| + |a k x| := abs_sub _ _
          _ ≤ K / (2 * c_min) + K / (2 * c_min) := add_le_add (haε_bd k x) (ha_bd k x)
          _ = K / c_min := by ring
      exact hi_d.const_mul _
    calc _ ≤ ∫ x in boxSetND b3 L, ‖((∑ k : Fin 3, (a_ε k x) ^ 2 : ℝ) : ℂ) * E x -
            ((∑ k : Fin 3, (a k x) ^ 2 : ℝ) : ℂ) * E x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in boxSetND b3 L, ∑ k : Fin 3, (K / c_min) * |a_ε k x - a k x| :=
          setIntegral_mono_on hi_norm (integrable_finsetSum _ fun k _ => hi_rhs_k k)
            (measurableSet_boxSetND b3 L) fun x _ => by
            rw [← sub_mul, norm_mul, hE_norm x, mul_one, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            have hdiff : (a_ε k x) ^ 2 - (a k x) ^ 2 = (a_ε k x + a k x) * (a_ε k x - a k x) := by
              ring
            rw [hdiff, abs_mul]
            have hsum_le : |a_ε k x + a k x| ≤ K / c_min := by
              calc |a_ε k x + a k x| ≤ |a_ε k x| + |a k x| := abs_add_le _ _
                _ ≤ K / (2 * c_min) + K / (2 * c_min) := add_le_add (haε_bd k x) (ha_bd k x)
                _ = K / c_min := by ring
            exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
      _ = ∑ k : Fin 3, (K / c_min) * ∫ x in boxSetND b3 L, |a_ε k x - a k x| := by
          rw [integral_finsetSum _ fun k _ => hi_rhs_k k]
          exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      _ ≤ ∑ _k : Fin 3, (K / c_min) * (Real.sqrt ((2 * L) ^ 3) * δ_L2) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hL1_diff k) (by positivity)
      _ = 3 * (K / c_min) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by simp; ring
  have hrew : ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
        ∫ x in boxSetND b3 L, ((a_ε k x : ℝ) : ℂ) * E x) +
      ∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a_ε k x) ^ 2 : ℝ) : ℂ) * E x) -
    ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
        ∫ x in boxSetND b3 L, ((a k x : ℝ) : ℂ) * E x) +
      ∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a k x) ^ 2 : ℝ) : ℂ) * E x) =
    ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
        ∫ x in boxSetND b3 L, ((a_ε k x : ℝ) : ℂ) * E x) -
      (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
        ∫ x in boxSetND b3 L, ((a k x : ℝ) : ℂ) * E x)) +
    ((∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a_ε k x) ^ 2 : ℝ) : ℂ) * E x) -
      (∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a k x) ^ 2 : ℝ) : ℂ) * E x)) := by ring
  change ‖((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
        ∫ x in boxSetND b3 L, ((a_ε k x : ℝ) : ℂ) * E x) +
      ∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a_ε k x) ^ 2 : ℝ) : ℂ) * E x) -
    ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
        ∫ x in boxSetND b3 L, ((a k x : ℝ) : ℂ) * E x) +
      ∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a k x) ^ 2 : ℝ) : ℂ) * E x)‖ ≤ _
  rw [hrew]
  calc _ ≤ _ + _ := norm_add_le _ _
    _ ≤ 3 * (2 * Real.pi * ‖ζ₀‖) * Real.sqrt ((2 * L) ^ 3) * δ_L2 +
        3 * (K / c_min) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := add_le_add hlin_bd hq_bd
    _ = 3 * (2 * Real.pi * ‖ζ₀‖ + K / c_min) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by ring

/-- `L²` tail bound for the Haberman–Tataru high-frequency splitting of a mollified Lipschitz
conductivity `γ_ε = mollify3D ε γ` in terms of the `L²` mollification errors of the weak
gradient `a = g / (2γ)`. -/
private lemma mollify3D_b3GradLog_tail_L2_le {L r ε K c_min C_max δ_r δ_ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hK : 0 ≤ K) (hc_min : 0 < c_min)
    (_hδr : 0 ≤ δ_r) (_hδε : 0 ≤ δ_ε)
    {γ : R3 → ℝ} (hγ_cont : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hlip : ∀ x y : R3, |γ x - γ y| ≤ K * ‖x - y‖)
    {g : Fin 3 → R3 → ℝ} (hg_mem : ∀ k, MemLp (g k) 2 volume) (hg_bd : ∀ k x, |g k x| ≤ K)
    (hg_comm : ∀ (k : Fin 3) (h : ℝ), 0 < h → ∀ x : R3,
      fderiv ℝ (mollify3D h γ) x (b3 k) = mollify3D h (g k) x)
    (k : Fin 3)
    (hr_L2 : ∫ x : R3, (mollify3D r (fun z => g k z / (2 * γ z)) x - g k x / (2 * γ x)) ^ 2 ≤
      δ_r ^ 2)
    (hε_L2 : ∫ x : R3, (b3GradLog (mollify3D ε γ) k x - g k x / (2 * γ x)) ^ 2 ≤ δ_ε ^ 2) :
    ∫ x in boxSetND b3 L,
      ‖((b3GradLog (mollify3D ε γ) k x -
          mollify3D r (b3GradLog (mollify3D ε γ) k) x : ℝ) : ℂ)‖ ^ 2 ≤
      6 * δ_ε ^ 2 + 3 * δ_r ^ 2 := by
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  have hγ_bd : ∀ z, |γ z| ≤ C_max := fun z => abs_le.mpr ⟨by linarith [(hbnd z).1], (hbnd z).2⟩
  have hm_cd : ContDiff ℝ 2 (mollify3D ε γ) :=
    (contDiff_mollify3D_two hε hCmax.le hγ_cont.aestronglyMeasurable hγ_bd).1
  have hm_bnd : ∀ x, c_min ≤ mollify3D ε γ x ∧ mollify3D ε γ x ≤ C_max :=
    mollify3D_bounds hε hγ_cont.aestronglyMeasurable hbnd
  have hm_pos : ∀ x, 0 < mollify3D ε γ x := fun x => lt_of_lt_of_le hc_min (hm_bnd x).1
  let a_ε : R3 → ℝ := b3GradLog (mollify3D ε γ) k
  let a : R3 → ℝ := fun x => g k x / (2 * γ x)
  let Δ : R3 → ℝ := fun x => a_ε x - a x
  have haε_c : Continuous a_ε := continuous_b3GradLog (hm_cd.of_le (by norm_num)) hm_pos k
  have haε_bd : ∀ x, |a_ε x| ≤ K / (2 * c_min) := fun x => by
    dsimp only [a_ε, b3GradLog]
    rw [abs_div, abs_of_pos (mul_pos two_pos (hm_pos x))]
    exact div_le_div₀ hK
      (abs_fderiv_mollify3D_le_lip hε hK hCmax.le hγ_cont.aestronglyMeasurable hγ_bd hlip k x)
      (by positivity) (mul_le_mul_of_nonneg_left (hm_bnd x).1 zero_le_two)
  have ha_bd : ∀ x, |a x| ≤ K / (2 * c_min) := fun x => by
    dsimp only [a]; rw [abs_div, abs_of_pos (mul_pos two_pos (hγ_pos x))]
    exact div_le_div₀ hK (hg_bd k x) (by positivity)
      (mul_le_mul_of_nonneg_left (hbnd x).1 zero_le_two)
  have ha_sm : AEStronglyMeasurable a volume := by
    have heq : a = fun x => g k x * (2 * γ x)⁻¹ := funext fun x => div_eq_mul_inv _ _
    rw [heq]
    exact (hg_mem k).aestronglyMeasurable.mul
      ((continuous_const.mul hγ_cont).inv₀ fun x =>
        (mul_pos two_pos (hγ_pos x)).ne').aestronglyMeasurable
  have ha_mem : MemLp a 2 volume := by
    refine ((hg_mem k).const_mul (1 / (2 * c_min))).mono ha_sm (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos two_pos (hγ_pos x)), Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * c_min)), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (hbnd x).1 zero_le_two)
  have hmg_c : Continuous (mollify3D ε (g k)) :=
    (contDiff_mollify3D_two hε hK (hg_mem k).aestronglyMeasurable (hg_bd k)).1.continuous
  have hmg_mem : MemLp (mollify3D ε (g k)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hmg_c.aestronglyMeasurable).mpr
      ((mollify3D_L2_le_L2 hε (hg_mem k)).1.congr (Eventually.of_forall fun x => by
        simp [Real.norm_eq_abs, sq_abs]))
  have haε_mem : MemLp a_ε 2 volume := by
    refine (hmg_mem.const_mul (1 / (2 * c_min))).mono haε_c.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    dsimp only [a_ε, b3GradLog]
    rw [hg_comm k ε hε x, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos two_pos (hm_pos x)),
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * c_min)),
      one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (hm_bnd x).1 zero_le_two)
  have hΔ_mem : MemLp Δ 2 volume := haε_mem.sub ha_mem
  have hm_lin : ∀ x : R3, mollify3D r a_ε x - mollify3D r a x = mollify3D r Δ x := fun x => by
    unfold mollify3D
    have hphi_int : Integrable (polyMollifier3D r) volume :=
      (contDiff_polyMollifier3D hr).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : R3) (Real.sqrt 3 * r)) fun y hy => by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt; push Not at hgt
          exact hy (polyMollifier3D_eq_zero_of_norm_gt hr hgt))
    have hsub_mp : MeasurePreserving (fun y : R3 => x - y) (volume : Measure R3) volume := by
      have h1 : MeasurePreserving (fun y : R3 => x + -y) (volume : Measure R3) volume :=
        (measurePreserving_add_left (volume : Measure R3) x).comp
          (Measure.measurePreserving_neg (volume : Measure R3))
      simpa only [sub_eq_add_neg] using h1
    have hi1 : Integrable (fun y : R3 => polyMollifier3D r y * a_ε (x - y)) volume :=
      (hphi_int.mul_const (K / (2 * c_min))).mono'
        ((contDiff_polyMollifier3D hr).continuous.aestronglyMeasurable.mul
          (haε_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hr y)]
          exact mul_le_mul_of_nonneg_left (haε_bd (x - y)) (polyMollifier3D_nonneg hr y))
    have hi2 : Integrable (fun y : R3 => polyMollifier3D r y * a (x - y)) volume :=
      (hphi_int.mul_const (K / (2 * c_min))).mono'
        ((contDiff_polyMollifier3D hr).continuous.aestronglyMeasurable.mul
          (ha_sm.comp_measurePreserving hsub_mp))
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hr y)]
          exact mul_le_mul_of_nonneg_left (ha_bd (x - y)) (polyMollifier3D_nonneg hr y))
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only [Δ]; ring)
  have hi_Δ : Integrable (fun x : R3 => (Δ x) ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm hΔ_mem.aestronglyMeasurable).mp hΔ_mem).congr
      (Eventually.of_forall fun x => by simp [Real.norm_eq_abs, sq_abs])
  have hi_mΔ : Integrable (fun x : R3 => (mollify3D r Δ x) ^ 2) volume :=
    (mollify3D_L2_le_L2 hr hΔ_mem).1
  have hmΔ_le : ∫ x : R3, (mollify3D r Δ x) ^ 2 ≤ ∫ x : R3, (Δ x) ^ 2 :=
    (mollify3D_L2_le_L2 hr hΔ_mem).2
  have hma_c : Continuous (mollify3D r a) :=
    (contDiff_mollify3D_two hr (by positivity : 0 ≤ K / (2 * c_min)) ha_sm ha_bd).1.continuous
  have hma_mem : MemLp (mollify3D r a) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hma_c.aestronglyMeasurable).mpr
      ((mollify3D_L2_le_L2 hr ha_mem).1.congr (Eventually.of_forall fun x => by
        simp [Real.norm_eq_abs, sq_abs]))
  have hi_ar : Integrable (fun x : R3 => (mollify3D r a x - a x) ^ 2) volume := by
    have hsub := hma_mem.sub ha_mem
    exact ((memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub).congr
      (Eventually.of_forall fun x => by simp [Real.norm_eq_abs, sq_abs])
  have hmaε_c : Continuous (mollify3D r a_ε) :=
    (contDiff_mollify3D_two hr (by positivity : 0 ≤ K / (2 * c_min))
      haε_c.aestronglyMeasurable haε_bd).1.continuous
  have hmaε_mem : MemLp (mollify3D r a_ε) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hmaε_c.aestronglyMeasurable).mpr
      ((mollify3D_L2_le_L2 hr haε_mem).1.congr (Eventually.of_forall fun x => by
        simp [Real.norm_eq_abs, sq_abs]))
  have htail_mem : MemLp (fun x => a_ε x - mollify3D r a_ε x) 2 volume := haε_mem.sub hmaε_mem
  have hi_tail : Integrable (fun x : R3 => (a_ε x - mollify3D r a_ε x) ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm htail_mem.aestronglyMeasurable).mp htail_mem).congr
      (Eventually.of_forall fun x => by simp [Real.norm_eq_abs, sq_abs])
  have hi_rhs1 : Integrable (fun x : R3 => 3 * (Δ x) ^ 2 + 3 * (mollify3D r a x - a x) ^ 2)
      volume := (hi_Δ.const_mul 3).add (hi_ar.const_mul 3)
  have hi_rhs : Integrable (fun x : R3 =>
      3 * (Δ x) ^ 2 + 3 * (mollify3D r a x - a x) ^ 2 + 3 * (mollify3D r Δ x) ^ 2) volume :=
    hi_rhs1.add (hi_mΔ.const_mul 3)
  have hbox_eq : ∫ x in boxSetND b3 L,
      ‖((a_ε x - mollify3D r a_ε x : ℝ) : ℂ)‖ ^ 2 =
      ∫ x in boxSetND b3 L, (a_ε x - mollify3D r a_ε x) ^ 2 :=
    setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hbox_eq]
  have hpt : ∀ x : R3, (a_ε x - mollify3D r a_ε x) ^ 2 ≤
      3 * (Δ x) ^ 2 + 3 * (mollify3D r a x - a x) ^ 2 + 3 * (mollify3D r Δ x) ^ 2 := fun x => by
    have hsplit : a_ε x - mollify3D r a_ε x = Δ x - (mollify3D r a x - a x) - mollify3D r Δ x := by
      have hl := hm_lin x; dsimp only [Δ] at hl ⊢; linarith
    rw [hsplit]
    nlinarith [sq_nonneg (Δ x + (mollify3D r a x - a x)),
      sq_nonneg (Δ x + mollify3D r Δ x),
      sq_nonneg ((mollify3D r a x - a x) - mollify3D r Δ x)]
  calc ∫ x in boxSetND b3 L, (a_ε x - mollify3D r a_ε x) ^ 2
      ≤ ∫ x : R3, (a_ε x - mollify3D r a_ε x) ^ 2 :=
        setIntegral_le_integral hi_tail (Eventually.of_forall fun _ => sq_nonneg _)
    _ ≤ ∫ x : R3, (3 * (Δ x) ^ 2 + 3 * (mollify3D r a x - a x) ^ 2 +
          3 * (mollify3D r Δ x) ^ 2) := integral_mono hi_tail hi_rhs hpt
    _ = 3 * (∫ x : R3, (Δ x) ^ 2) + 3 * (∫ x : R3, (mollify3D r a x - a x) ^ 2) +
          3 * (∫ x : R3, (mollify3D r Δ x) ^ 2) := by
        rw [integral_add hi_rhs1 (hi_mΔ.const_mul 3), integral_add (hi_Δ.const_mul 3)
          (hi_ar.const_mul 3), integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 3 * δ_ε ^ 2 + 3 * δ_r ^ 2 + 3 * δ_ε ^ 2 := by
        have h1 : ∫ x : R3, (Δ x) ^ 2 ≤ δ_ε ^ 2 := hε_L2
        have h2 : ∫ x : R3, (mollify3D r a x - a x) ^ 2 ≤ δ_r ^ 2 := hr_L2
        have h3 : ∫ x : R3, (mollify3D r Δ x) ^ 2 ≤ δ_ε ^ 2 := hmΔ_le.trans h1
        linarith
    _ = 6 * δ_ε ^ 2 + 3 * δ_r ^ 2 := by ring

/-- Simultaneous splitting scale `r > 0` achieving `L²` mollification error `≤ δ_r²` for all six
weak log-gradient components `a₁ k, a₂ k` inside the geometric collar `√3 * r ≤ (L / 2 - R) / 4`. -/
private lemma exists_r_mollify_a_L2_sub_le {R L c_min C_max δ_r : ℝ}
    (hRL : 2 * R < L) (hc_min : 0 < c_min) (hδr : 0 < δ_r)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    {g₁ g₂ : Fin 3 → R3 → ℝ}
    (hg₁_mem : ∀ k, MemLp (g₁ k) 2 volume) (hg₂_mem : ∀ k, MemLp (g₂ k) 2 volume) :
    ∃ r > 0, Real.sqrt 3 * r ≤ (L / 2 - R) / 4 ∧
      (∀ k : Fin 3, ∫ x : R3,
        (mollify3D r (fun z => g₁ k z / (2 * γ₁ z)) x - g₁ k x / (2 * γ₁ x)) ^ 2 ≤ δ_r ^ 2) ∧
      (∀ k : Fin 3, ∫ x : R3,
        (mollify3D r (fun z => g₂ k z / (2 * γ₂ z)) x - g₂ k x / (2 * γ₂ x)) ^ 2 ≤ δ_r ^ 2) := by
  have ha_mem : ∀ {γ : R3 → ℝ} (hγ_c : Continuous γ) (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
      {g : R3 → ℝ} (hg : MemLp g 2 volume),
      MemLp (fun z => g z / (2 * γ z)) 2 volume := by
    intro γ hγ_c hb g hg
    have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hb x).1
    have hsm : AEStronglyMeasurable (fun z => g z / (2 * γ z)) volume := by
      have heq : (fun z => g z / (2 * γ z)) = fun z => g z * (2 * γ z)⁻¹ :=
        funext fun z => div_eq_mul_inv _ _
      rw [heq]
      exact hg.aestronglyMeasurable.mul
        ((continuous_const.mul hγ_c).inv₀ fun x =>
          (mul_pos two_pos (hγ_pos x)).ne').aestronglyMeasurable
    refine (hg.const_mul (1 / (2 * c_min))).mono hsm (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos two_pos (hγ_pos x)), Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * c_min)), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (hb x).1 zero_le_two)
  have h1 : ∀ k : Fin 3, ∃ r₀ > 0, ∀ h : ℝ, 0 < h → h ≤ r₀ →
      ∫ x : R3, (mollify3D h (fun z => g₁ k z / (2 * γ₁ z)) x - g₁ k x / (2 * γ₁ x)) ^ 2 ≤
        δ_r ^ 2 :=
    fun k => exists_mollify3D_L2_sub_le (ha_mem hγ₁_cont hbnd₁ (hg₁_mem k)) (sq_pos_of_pos hδr)
  have h2 : ∀ k : Fin 3, ∃ r₀ > 0, ∀ h : ℝ, 0 < h → h ≤ r₀ →
      ∫ x : R3, (mollify3D h (fun z => g₂ k z / (2 * γ₂ z)) x - g₂ k x / (2 * γ₂ x)) ^ 2 ≤
        δ_r ^ 2 :=
    fun k => exists_mollify3D_L2_sub_le (ha_mem hγ₂_cont hbnd₂ (hg₂_mem k)) (sq_pos_of_pos hδr)
  choose r₁ hr₁_pos hr₁ using h1
  choose r₂ hr₂_pos hr₂ using h2
  set r_geom : ℝ := (L / 2 - R) / (4 * Real.sqrt 3)
  have hr_geom_pos : 0 < r_geom := by
    have hnum : 0 < L / 2 - R := by linarith
    dsimp only [r_geom]; positivity
  set r : ℝ := min r_geom
    (min (min (r₁ 0) (min (r₁ 1) (r₁ 2))) (min (r₂ 0) (min (r₂ 1) (r₂ 2))))
  have hr_pos : 0 < r :=
    lt_min hr_geom_pos (lt_min (lt_min (hr₁_pos 0) (lt_min (hr₁_pos 1) (hr₁_pos 2)))
      (lt_min (hr₂_pos 0) (lt_min (hr₂_pos 1) (hr₂_pos 2))))
  have hr_geom_le : Real.sqrt 3 * r ≤ (L / 2 - R) / 4 := by
    have hle : r ≤ r_geom := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 3)
    have hcancel : Real.sqrt 3 * r_geom = (L / 2 - R) / 4 := by
      dsimp only [r_geom]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    exact hmul.trans_eq hcancel
  refine ⟨r, hr_pos, hr_geom_le, fun k => hr₁ k r hr_pos ?_, fun k => hr₂ k r hr_pos ?_⟩
  · fin_cases k
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
  · fin_cases k
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))

/-- Averaged Haberman–Tataru energy pigeonhole specialized to mollified Lipschitz conductivities
`(mollify3D ε γ₁, mollify3D ε γ₂)`. -/
private lemma exists_good_ht_params_mollify_3D
    {R L c_min C_max K r ε S δ_ht : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hK : 0 ≤ K)
    (hr : 0 < r) (hε : 0 < ε) (hδht : 0 < δ_ht)
    (hRεr : R + Real.sqrt 3 * ε + Real.sqrt 3 * r < L / 2)
    (ζ₀ : R3)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlip₁ : ∀ x y : R3, |γ₁ x - γ₁ y| ≤ K * ‖x - y‖)
    (hlip₂ : ∀ x y : R3, |γ₂ x - γ₂ y| ≤ K * ‖x - y‖)
    (hS1 : 1 ≤ S)
    (hSxi1 : 8 * ‖(2 * Real.pi) • ζ₀‖ ≤ S)
    (hSxi2 : (8 * ‖(2 * Real.pi) • ζ₀‖) ^ 2 ≤ S)
    (hd₁_L2 : ∀ k : Fin 3, ∫ x in boxSetND b3 L,
      ‖((b3GradLog (mollify3D ε γ₁) k x -
          mollify3D r (b3GradLog (mollify3D ε γ₁) k) x : ℝ) : ℂ)‖ ^ 2 ≤ δ_ht ^ 2)
    (hd₂_L2 : ∀ k : Fin 3, ∫ x in boxSetND b3 L,
      ‖((b3GradLog (mollify3D ε γ₂) k x -
          mollify3D r (b3GradLog (mollify3D ε γ₂) k) x : ℝ) : ℂ)‖ ^ 2 ≤ δ_ht ^ 2) :
    let C_p : ℝ := 24 * (2 * L / Real.pi) ^ 3 * htAvgConst3D L
    let M_g_base : ℝ := Real.sqrt ((2 * L) ^ 3) * (K / c_min + 1)
    let ξ := (2 * Real.pi) • ζ₀
    ∃ s ∈ Set.Ioc S (2 * S), ∃ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), ∃ τ ∈ tauBox3D L,
      (∀ k : Fin 3, htEnergy3D ξ s θ 1 L τ
        (fun x => ((b3GradLog (mollify3D ε γ₁) k x -
          mollify3D r (b3GradLog (mollify3D ε γ₁) k) x : ℝ) : ℂ)) ≤
        ENNReal.ofReal (C_p * δ_ht ^ 2)) ∧
      (∀ k : Fin 3, htEnergy3D ξ s θ (-1) L τ
        (fun x => ((b3GradLog (mollify3D ε γ₂) k x -
          mollify3D r (b3GradLog (mollify3D ε γ₂) k) x : ℝ) : ℂ)) ≤
        ENNReal.ofReal (C_p * δ_ht ^ 2)) ∧
      (∀ k : Fin 3, htEnergy3D ξ s θ 1 L τ
        (fun x => conj (((b3GradLog (mollify3D ε γ₁) k x -
          b3GradLog (mollify3D ε γ₂) k x : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)))) ≤
        ENNReal.ofReal (C_p * M_g_base ^ 2)) ∧
      (∀ k : Fin 3, htEnergy3D ξ s θ (-1) L τ
        (fun x => conj (((b3GradLog (mollify3D ε γ₁) k x -
          b3GradLog (mollify3D ε γ₂) k x : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)))) ≤
        ENNReal.ofReal (C_p * M_g_base ^ 2)) := by
  intro C_p M_g_base ξ
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hγ₁_bd : ∀ z, |γ₁ z| ≤ C_max := fun z =>
    abs_le.mpr ⟨by linarith [(hbnd₁ z).1], (hbnd₁ z).2⟩
  have hγ₂_bd : ∀ z, |γ₂ z| ≤ C_max := fun z =>
    abs_le.mpr ⟨by linarith [(hbnd₂ z).1], (hbnd₂ z).2⟩
  set γ₁_ε := mollify3D ε γ₁
  set γ₂_ε := mollify3D ε γ₂
  set R_ε := R + Real.sqrt 3 * ε
  have hRL_ε : 2 * R_ε < L := by
    have : 0 < Real.sqrt 3 * r := by positivity
    dsimp only [R_ε]; linarith
  have hγ₁ε_c1 : ContDiff ℝ 1 γ₁_ε :=
    (contDiff_mollify3D_two hε hCmax.le hγ₁_cont.aestronglyMeasurable hγ₁_bd).1.of_le (by norm_num)
  have hγ₂ε_c1 : ContDiff ℝ 1 γ₂_ε :=
    (contDiff_mollify3D_two hε hCmax.le hγ₂_cont.aestronglyMeasurable hγ₂_bd).1.of_le (by norm_num)
  have hm₁_b : ∀ x, c_min ≤ γ₁_ε x ∧ γ₁_ε x ≤ C_max :=
    mollify3D_bounds hε hγ₁_cont.aestronglyMeasurable hbnd₁
  have hm₂_b : ∀ x, c_min ≤ γ₂_ε x ∧ γ₂_ε x ≤ C_max :=
    mollify3D_bounds hε hγ₂_cont.aestronglyMeasurable hbnd₂
  have hm₁_pos : ∀ x, 0 < γ₁_ε x := fun x => lt_of_lt_of_le hc_min (hm₁_b x).1
  have hm₂_pos : ∀ x, 0 < γ₂_ε x := fun x => lt_of_lt_of_le hc_min (hm₂_b x).1
  have hsupp₁_ε : tsupport (fun x => γ₁_ε x - 1) ⊆ Metric.closedBall (0 : R3) R_ε :=
    tsupport_mollify3D_sub_one_subset hε Set.Subset.rfl hsupp₁
  have hsupp₂_ε : tsupport (fun x => γ₂_ε x - 1) ⊆ Metric.closedBall (0 : R3) R_ε :=
    tsupport_mollify3D_sub_one_subset hε Set.Subset.rfl hsupp₂
  have hgrad₁_ε : ∀ x (k : Fin 3), |fderiv ℝ γ₁_ε x (b3 k)| ≤ K := fun x k =>
    abs_fderiv_mollify3D_le_lip hε hK hCmax.le hγ₁_cont.aestronglyMeasurable hγ₁_bd hlip₁ k x
  have hgrad₂_ε : ∀ x (k : Fin 3), |fderiv ℝ γ₂_ε x (b3 k)| ≤ K := fun x k =>
    abs_fderiv_mollify3D_le_lip hε hK hCmax.le hγ₂_cont.aestronglyMeasurable hγ₂_bd hlip₂ k x
  let E : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ))
  have hE_c : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hE_norm : ∀ x, ‖E x‖ = 1 := fun x => by
    dsimp only [E]
    have hre : (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)).re = 0 := by simp [mul_assoc]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  let d₁ : Fin 3 → R3 → ℂ := fun k x =>
    ((b3GradLog γ₁_ε k x - mollify3D r (b3GradLog γ₁_ε k) x : ℝ) : ℂ)
  let d₂ : Fin 3 → R3 → ℂ := fun k x =>
    ((b3GradLog γ₂_ε k x - mollify3D r (b3GradLog γ₂_ε k) x : ℝ) : ℂ)
  let g : Fin 3 → R3 → ℂ := fun k x =>
    conj (((b3GradLog γ₁_ε k x - b3GradLog γ₂_ε k x : ℝ) : ℂ) * E x)
  have hd_cont : ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
      (hgr : ∀ x (k : Fin 3), |fderiv ℝ γ x (b3 k)| ≤ K) (k : Fin 3),
      Continuous (fun x => ((b3GradLog γ k x - mollify3D r (b3GradLog γ k) x : ℝ) : ℂ)) := by
    intro γ hγ hb hgr k
    have hp : ∀ z, 0 < γ z := fun z => lt_of_lt_of_le hc_min (hb z).1
    have ha_b : ∀ z, |b3GradLog γ k z| ≤ K / (2 * c_min) := fun z => by
      unfold b3GradLog; rw [abs_div, abs_of_pos (mul_pos two_pos (hp z))]
      exact div_le_div₀ hK (hgr z k) (by positivity)
        (mul_le_mul_of_nonneg_left (hb z).1 zero_le_two)
    have hm_c : Continuous (mollify3D r (b3GradLog γ k)) :=
      (contDiff_mollify3D_two hr (by positivity : 0 ≤ K / (2 * c_min))
        (continuous_b3GradLog hγ hp k).aestronglyMeasurable ha_b).1.continuous
    exact Complex.continuous_ofReal.comp ((continuous_b3GradLog hγ hp k).sub hm_c)
  have hd₁_c : ∀ k, Continuous (d₁ k) := hd_cont hγ₁ε_c1 hm₁_b hgrad₁_ε
  have hd₂_c : ∀ k, Continuous (d₂ k) := hd_cont hγ₂ε_c1 hm₂_b hgrad₂_ε
  have hg_c : ∀ k, Continuous (g k) := fun k =>
    Complex.continuous_conj.comp ((Complex.continuous_ofReal.comp
      ((continuous_b3GradLog hγ₁ε_c1 hm₁_pos k).sub
        (continuous_b3GradLog hγ₂ε_c1 hm₂_pos k))).mul hE_c)
  have h2Rεr : 2 * (R_ε + Real.sqrt 3 * r) < L := by dsimp only [R_ε]; linarith
  have hd_zero : ∀ {γ : R3 → ℝ}, (tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R_ε) →
      ∀ k x, x ∉ boxSetND b3 L →
        ((b3GradLog γ k x - mollify3D r (b3GradLog γ k) x : ℝ) : ℂ) = 0 := by
    intro γ hsp k x hx
    have hbig : R_ε + Real.sqrt 3 * r < ‖x‖ := by
      by_contra hle; push Not at hle
      exact hx (closedBall_subset_boxSetND h2Rεr b3 (by
        rwa [Metric.mem_closedBall, dist_zero_right]))
    have hR_lt : R_ε < ‖x‖ :=
      lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg 3) hr.le)) hbig
    rw [b3GradLog_eq_zero_of_notMem_closedBall hsp k hR_lt,
      mollify3D_eq_zero_outside hr
        (fun w hw => b3GradLog_eq_zero_of_notMem_closedBall hsp k hw) hbig]
    simp
  have hg_z : ∀ k x, x ∉ boxSetND b3 L → g k x = 0 := fun k x hx => by
    have hR_lt : R_ε < ‖x‖ := by
      by_contra hle; push Not at hle
      exact hx (closedBall_subset_boxSetND hRL_ε b3 (by
        rwa [Metric.mem_closedBall, dist_zero_right]))
    dsimp only [g]
    rw [b3GradLog_eq_zero_of_notMem_closedBall hsupp₁_ε k hR_lt,
      b3GradLog_eq_zero_of_notMem_closedBall hsupp₂_ε k hR_lt]
    simp
  have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) ≤ (2 * L) ^ 3 := by
    have h1 := setIntegral_boxSetND_b3_le_torus_any b3 hL
      (continuous_const : Continuous fun _ : R3 => (1 : ℝ)) (fun _ => zero_le_one)
    simpa [Measure.real] using h1
  have hMg_base_pos : 0 < M_g_base := by dsimp only [M_g_base]; positivity
  have hg_L2 : ∀ k, ∫ x in boxSetND b3 L, ‖g k x‖ ^ 2 ≤ M_g_base ^ 2 := fun k => by
    have hi1 := integrableOn_boxSetND_real_of_continuous b3 L ((hg_c k).norm.pow 2)
    have hi2 := integrableOn_boxSetND_real_of_continuous b3 L
      (continuous_const : Continuous fun _ : R3 => (K / c_min + 1) ^ 2 * (1 : ℝ))
    calc ∫ x in boxSetND b3 L, ‖g k x‖ ^ 2
        ≤ ∫ _x in boxSetND b3 L, (K / c_min + 1) ^ 2 * (1 : ℝ) :=
          setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L) fun x _ => by
            dsimp only [g]
            rw [RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm x,
              mul_one, mul_one]
            have h1 : |b3GradLog γ₁_ε k x| ≤ K / (2 * c_min) := by
              unfold b3GradLog; rw [abs_div, abs_of_pos (mul_pos two_pos (hm₁_pos x))]
              exact div_le_div₀ hK (hgrad₁_ε x k) (by positivity)
                (mul_le_mul_of_nonneg_left (hm₁_b x).1 zero_le_two)
            have h2 : |b3GradLog γ₂_ε k x| ≤ K / (2 * c_min) := by
              unfold b3GradLog; rw [abs_div, abs_of_pos (mul_pos two_pos (hm₂_pos x))]
              exact div_le_div₀ hK (hgrad₂_ε x k) (by positivity)
                (mul_le_mul_of_nonneg_left (hm₂_b x).1 zero_le_two)
            have h3 : |b3GradLog γ₁_ε k x - b3GradLog γ₂_ε k x| ≤ K / c_min + 1 := by
              have hsub := (abs_sub _ _).trans (add_le_add h1 h2)
              have heq : K / (2 * c_min) + K / (2 * c_min) = K / c_min := by ring
              linarith only [hsub, heq]
            exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = (K / c_min + 1) ^ 2 * ∫ _x in boxSetND b3 L, (1 : ℝ) := integral_const_mul _ _
      _ ≤ (K / c_min + 1) ^ 2 * (2 * L) ^ 3 := mul_le_mul_of_nonneg_left hvol (sq_nonneg _)
      _ = M_g_base ^ 2 := by
          dsimp only [M_g_base]
          rw [mul_pow (Real.sqrt ((2 * L) ^ 3)), Real.sq_sqrt (by positivity)]; ring
  exact exists_good_ht_params_3D ξ hL hS1 hSxi1 hSxi2 hδht hMg_base_pos
    hd₁_c hd₂_c hg_c (hd_zero hsupp₁_ε) (hd_zero hsupp₂_ε) hg_z hd₁_L2 hd₂_L2 hg_L2

/-- DtN perturbation gap on a pair of `C¹` CGO quasimodes for mollified Lipschitz conductivities. -/
private lemma dtn_gap_of_mollify_cgo_3D
    {L c_min C_max K ε S B₀ η s β : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hK : 0 ≤ K) (hε : 0 < ε) (hB0 : 0 < B₀)
    (hs_pos : 0 < s) (hβ_pos : 0 < β) (hβ_le_3S : β ≤ 3 * S) (hβ_L : 2 * L / Real.pi ≤ β)
    (hS_pos : 0 < S)
    {ξ : R3} (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s) (hβ_eq : β = cgoBetaND ξ s)
    (θ : ℝ) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlip₁ : ∀ x y : R3, |γ₁ x - γ₁ y| ≤ K * ‖x - y‖)
    (hlip₂ : ∀ x y : R3, |γ₂ x - γ₂ y| ≤ K * ‖x - y‖)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₁_cont)
        (isAnisoElliptic_isoMat3 hbnd₁))
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₂_cont)
        (isAnisoElliptic_isoMat3 hbnd₂)))
    (hε_dtn : 24 * (K * Real.sqrt 3 * ε) * (C_max / c_min) *
      (2 * (2 * (2 * L) ^ 3 * (12 * (3 * S) ^ 2 * (1 + B₀ ^ 2) +
        (32 * L * (3 * S) / Real.pi) * B₀ ^ 2)) *
        Real.exp (Real.sqrt 3 * L * (3 * S))) ≤ η / 8)
    {F₁ F₂ : Finset (Fin 3 → ℤ)} {c₁ c₂ : (Fin 3 → ℤ) → ℂ}
    (hc₁_w : ∑ n ∈ F₁, (htWeight3D ξ s θ 1 L τ n) ^ 2 * ‖c₁ n‖ ^ 2 ≤ B₀ ^ 2)
    (hc₂_w : ∑ n ∈ F₂, (htWeight3D ξ s θ (-1) L τ n) ^ 2 * ‖c₂ n‖ ^ 2 ≤ B₀ ^ 2)
    (hγ₁ε_c : Continuous (mollify3D ε γ₁)) (hγ₂ε_c : Continuous (mollify3D ε γ₂))
    (hm₁_b : ∀ x, c_min ≤ mollify3D ε γ₁ x ∧ mollify3D ε γ₁ x ≤ C_max)
    (hm₂_b : ∀ x, c_min ≤ mollify3D ε γ₂ x ∧ mollify3D ε γ₂ x ≤ C_max) :
    ‖weakIsoDtNPairingC hL hc_min hγ₁ε_c hm₁_b
        (embH1C L hL (tauFinWave3D ξ s θ 1 L τ F₁ c₁)
          ((contDiff_tauFinWave3D ξ s θ 1 L τ F₁ c₁).of_le (by norm_num)))
        (embH1C L hL (tauFinWave3D ξ s θ (-1) L τ F₂ c₂)
          ((contDiff_tauFinWave3D ξ s θ (-1) L τ F₂ c₂).of_le (by norm_num))) -
      weakIsoDtNPairingC hL hc_min hγ₂ε_c hm₂_b
        (embH1C L hL (tauFinWave3D ξ s θ 1 L τ F₁ c₁)
          ((contDiff_tauFinWave3D ξ s θ 1 L τ F₁ c₁).of_le (by norm_num)))
        (embH1C L hL (tauFinWave3D ξ s θ (-1) L τ F₂ c₂)
          ((contDiff_tauFinWave3D ξ s θ (-1) L τ F₂ c₂).of_le (by norm_num)))‖ ≤ η / 8 := by
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  set v₁ := tauFinWave3D ξ s θ 1 L τ F₁ c₁
  set v₂ := tauFinWave3D ξ s θ (-1) L τ F₂ c₂
  have hv₁ : ContDiff ℝ 2 v₁ := contDiff_tauFinWave3D ξ s θ 1 L τ F₁ c₁
  have hv₂ : ContDiff ℝ 2 v₂ := contDiff_tauFinWave3D ξ s θ (-1) L τ F₂ c₂
  set V₁ := embH1C L hL v₁ (hv₁.of_le (by norm_num))
  set V₂ := embH1C L hL v₂ (hv₂.of_le (by norm_num))
  set G_u := 2 * (2 * (2 * L) ^ 3 * (12 * (3 * S) ^ 2 * (1 + B₀ ^ 2) +
    (32 * L * (3 * S) / Real.pi) * B₀ ^ 2)) * Real.exp (Real.sqrt 3 * L * (3 * S))
  have hunit_le : ∀ {σ : ℝ} (hσ : σ ^ 2 = 1) {F : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ},
      (∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 ≤ B₀ ^ 2) →
      h1GradNormSqC L (embH1C L hL (tauFinWave3D ξ s θ σ L τ F c)
        ((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num))) ≤ G_u := by
    intro σ hσ F c hcw
    have hu := tau_fin_wave_h1_grad_bound_unit_3D ξ hL hs_pos hB0.le hs_xi hs_L θ hσ hτ hcw
    rw [← hβ_eq] at hu
    have hρ_le : (2 * L / (Real.pi * β)) * B₀ ^ 2 ≤ B₀ ^ 2 := by
      have h1 : 2 * L / (Real.pi * β) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := mul_le_mul_of_nonneg_left hβ_L Real.pi_pos.le
        rwa [mul_div_cancel₀ _ Real.pi_ne_zero] at this
      calc (2 * L / (Real.pi * β)) * B₀ ^ 2 ≤ 1 * B₀ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg B₀)
        _ = B₀ ^ 2 := one_mul _
    have hG_le : (32 * L * β / Real.pi) * B₀ ^ 2 ≤ (32 * L * (3 * S) / Real.pi) * B₀ ^ 2 := by
      gcongr
    have hβ2_le : β ^ 2 ≤ (3 * S) ^ 2 := pow_le_pow_left₀ hβ_pos.le hβ_le_3S 2
    have hexp_le : Real.exp (Real.sqrt 3 * L * β) ≤ Real.exp (Real.sqrt 3 * L * (3 * S)) :=
      Real.exp_le_exp.mpr (by gcongr)
    refine hu.trans ?_
    dsimp only [G_u]
    refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
    gcongr
  have hV1_bd : h1GradNormSqC L V₁ ≤ G_u := hunit_le (by norm_num : (1 : ℝ) ^ 2 = 1) hc₁_w
  have hV2_bd : h1GradNormSqC L V₂ ≤ G_u := hunit_le (by norm_num : (-1 : ℝ) ^ 2 = 1) hc₂_w
  have hraw := norm_weakIsoDtNPairingC_mollify_sub_le hL hc_min hK hε hγ₁_cont hγ₂_cont
    hbnd₁ hbnd₂ hlip₁ hlip₂ hdtn hv₁ hv₂
  dsimp only at hraw
  have hprod_le : Real.sqrt (h1GradNormSqC L V₁) * Real.sqrt (h1GradNormSqC L V₂) ≤ G_u := by
    calc Real.sqrt (h1GradNormSqC L V₁) * Real.sqrt (h1GradNormSqC L V₂)
        ≤ Real.sqrt G_u * Real.sqrt G_u :=
          mul_le_mul (Real.sqrt_le_sqrt hV1_bd) (Real.sqrt_le_sqrt hV2_bd)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = G_u := Real.mul_self_sqrt (by dsimp only [G_u]; positivity)
  have hstep : 24 * (K * Real.sqrt 3 * ε) * (C_max / c_min) *
      Real.sqrt (h1GradNormSqC L V₁) * Real.sqrt (h1GradNormSqC L V₂) ≤
      24 * (K * Real.sqrt 3 * ε) * (C_max / c_min) * G_u := by
    rw [mul_assoc (24 * (K * Real.sqrt 3 * ε) * (C_max / c_min))]
    exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
  exact (hraw.trans hstep).trans hε_dtn

/-- Inner Caro–Rogers assembly step for fixed `(r, S, ε, B₀, δ_ht, η)`: invokes the averaged
energy pigeonhole, builds both `C¹` CGO quasimodes for `(mollify3D ε γ₁, mollify3D ε γ₂)`, and
applies the five-term Alessandrini bound with explicit DtN perturbation gap. -/
private lemma distLiouvilleFourier3D_mollify_sub_le_of_params_cr
    {R L c_min C_max K C_CR S_CR r ε S B₀ δ_ht η : ℝ}
    (hL : 0 < L) (_hR : 0 < R) (hc_min : 0 < c_min) (hK : 0 ≤ K)
    (hr : 0 < r) (hε : 0 < ε) (hB0 : 0 < B₀) (hδht : 0 < δ_ht) (hη : 0 < η)
    (hCR : HasCaroRogersAdjointAPrioriEst L c_min C_max K hL hc_min hK C_CR S_CR)
    (hRεr : R + Real.sqrt 3 * ε + Real.sqrt 3 * r < L / 2)
    (ζ₀ : R3)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlip₁ : ∀ x y : R3, |γ₁ x - γ₁ y| ≤ K * ‖x - y‖)
    (hlip₂ : ∀ x y : R3, |γ₂ x - γ₂ y| ≤ K * ‖x - y‖)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₁_cont)
        (isAnisoElliptic_isoMat3 hbnd₁))
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₂_cont)
        (isAnisoElliptic_isoMat3 hbnd₂)))
    (hS1 : 1 ≤ S)
    (hS_CR : S_CR ≤ S)
    (hSxi1 : 8 * ‖(2 * Real.pi) • ζ₀‖ ≤ S)
    (hSxi2 : (8 * ‖(2 * Real.pi) • ζ₀‖) ^ 2 ≤ S)
    (hSL : Real.pi / (8 * L) ≤ S)
    (hS2L : 2 * L / Real.pi ≤ S)
    (hSAS : (2 * max C_CR 1 * (3 * ((35 / 16 : ℝ) / r) * (K / (2 * c_min)) +
      3 * (K / (2 * c_min)) ^ 2 + 1) / B₀) ^ 2 * (2 * L / Real.pi) ≤ S)
    (hSAW : (8 * ((2 * Real.pi * ‖ζ₀‖ * (3 * (K / c_min)) + 6 * (K / (2 * c_min)) ^ 2) *
      (2 * L) ^ 3 * (2 * B₀ + B₀ ^ 2) + 1) / η) ^ 2 * (2 * L / Real.pi) ≤ S)
    (hB_term : 18 * (2 * L) ^ 3 *
      (Real.sqrt (24 * (2 * L / Real.pi) ^ 3 * htAvgConst3D L) *
        (Real.sqrt ((2 * L) ^ 3) * (K / c_min + 1))) * B₀ ≤ η / 8)
    (hC_term : 2 * (Real.sqrt 3 * (K / c_min)) * (2 * L) ^ 3 * (8 * L / Real.pi) * B₀ ^ 2 ≤ η / 8)
    (hδ_B0 : 9 * max C_CR 1 * Real.sqrt (24 * (2 * L / Real.pi) ^ 3 * htAvgConst3D L) * δ_ht ≤
      B₀ / 2)
    (hε_dtn : 24 * (K * Real.sqrt 3 * ε) * (C_max / c_min) *
      (2 * (2 * (2 * L) ^ 3 * (12 * (3 * S) ^ 2 * (1 + B₀ ^ 2) +
        (32 * L * (3 * S) / Real.pi) * B₀ ^ 2)) *
        Real.exp (Real.sqrt 3 * L * (3 * S))) ≤ η / 8)
    (hd₁_L2 : ∀ k : Fin 3, ∫ x in boxSetND b3 L,
      ‖((b3GradLog (mollify3D ε γ₁) k x -
          mollify3D r (b3GradLog (mollify3D ε γ₁) k) x : ℝ) : ℂ)‖ ^ 2 ≤ δ_ht ^ 2)
    (hd₂_L2 : ∀ k : Fin 3, ∫ x in boxSetND b3 L,
      ‖((b3GradLog (mollify3D ε γ₂) k x -
          mollify3D r (b3GradLog (mollify3D ε γ₂) k) x : ℝ) : ℂ)‖ ^ 2 ≤ δ_ht ^ 2) :
    ‖distLiouvilleFourier3D L (mollify3D ε γ₁) ζ₀ -
      distLiouvilleFourier3D L (mollify3D ε γ₂) ζ₀‖ ≤ 5 * η / 8 := by
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hCCR'_pos : 0 < max C_CR 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hγ₁_bd : ∀ z, |γ₁ z| ≤ C_max := fun z =>
    abs_le.mpr ⟨by linarith [(hbnd₁ z).1], (hbnd₁ z).2⟩
  have hγ₂_bd : ∀ z, |γ₂ z| ≤ C_max := fun z =>
    abs_le.mpr ⟨by linarith [(hbnd₂ z).1], (hbnd₂ z).2⟩
  set γ₁_ε := mollify3D ε γ₁
  set γ₂_ε := mollify3D ε γ₂
  set R_ε := R + Real.sqrt 3 * ε
  have hRε_nn : 0 ≤ R_ε := by dsimp only [R_ε]; positivity
  have hRL_ε : 2 * R_ε < L := by
    have : 0 < Real.sqrt 3 * r := by positivity
    dsimp only [R_ε]; linarith
  have hγ₁ε_c1 : ContDiff ℝ 1 γ₁_ε :=
    (contDiff_mollify3D_two hε hCmax.le hγ₁_cont.aestronglyMeasurable hγ₁_bd).1.of_le (by norm_num)
  have hγ₂ε_c1 : ContDiff ℝ 1 γ₂_ε :=
    (contDiff_mollify3D_two hε hCmax.le hγ₂_cont.aestronglyMeasurable hγ₂_bd).1.of_le (by norm_num)
  have hm₁_b : ∀ x, c_min ≤ γ₁_ε x ∧ γ₁_ε x ≤ C_max :=
    mollify3D_bounds hε hγ₁_cont.aestronglyMeasurable hbnd₁
  have hm₂_b : ∀ x, c_min ≤ γ₂_ε x ∧ γ₂_ε x ≤ C_max :=
    mollify3D_bounds hε hγ₂_cont.aestronglyMeasurable hbnd₂
  have hsupp₁_ε : tsupport (fun x => γ₁_ε x - 1) ⊆ Metric.closedBall (0 : R3) R_ε :=
    tsupport_mollify3D_sub_one_subset hε Set.Subset.rfl hsupp₁
  have hsupp₂_ε : tsupport (fun x => γ₂_ε x - 1) ⊆ Metric.closedBall (0 : R3) R_ε :=
    tsupport_mollify3D_sub_one_subset hε Set.Subset.rfl hsupp₂
  have hgrad₁_ε : ∀ x (k : Fin 3), |fderiv ℝ γ₁_ε x (b3 k)| ≤ K := fun x k =>
    abs_fderiv_mollify3D_le_lip hε hK hCmax.le hγ₁_cont.aestronglyMeasurable hγ₁_bd hlip₁ k x
  have hgrad₂_ε : ∀ x (k : Fin 3), |fderiv ℝ γ₂_ε x (b3 k)| ≤ K := fun x k =>
    abs_fderiv_mollify3D_le_lip hε hK hCmax.le hγ₂_cont.aestronglyMeasurable hγ₂_bd hlip₂ k x
  set ξ := (2 * Real.pi) • ζ₀
  set M_a := K / c_min
  set M_q0 := 6 * (K / (2 * c_min)) ^ 2
  set W₀ := 2 * Real.pi * ‖ζ₀‖ * (3 * M_a) + M_q0
  set M_q := 3 * ((35 / 16 : ℝ) / r) * (K / (2 * c_min)) + 3 * (K / (2 * c_min)) ^ 2
  set M_g_base : ℝ := Real.sqrt ((2 * L) ^ 3) * (M_a + 1)
  have hMq_nn : 0 ≤ M_q := by dsimp only [M_q]; positivity
  have hMq1_pos : 0 < M_q + 1 := by linarith only [hMq_nn]
  obtain ⟨s, hs_mem, θ, _, τ, hτ, hEd₁, hEd₂, hgE₁, hgE₂⟩ :=
    exists_good_ht_params_mollify_3D hL hc_min hK hr hε hδht hRεr ζ₀ hγ₁_cont hγ₂_cont
      hsupp₁ hsupp₂ hbnd₁ hbnd₂ hlip₁ hlip₂ hS1 hSxi1 hSxi2 hd₁_L2 hd₂_L2
  have hS_lt_s : S < s := hs_mem.1
  have hs_le_2S : s ≤ 2 * S := hs_mem.2
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (hS1.trans hS_lt_s.le)
  have hs_CR : S_CR ≤ s := hS_CR.trans hS_lt_s.le
  have hs_xi : ‖ξ‖ ≤ s := by linarith only [hSxi1, hS_lt_s, norm_nonneg ξ]
  have hs_L : Real.pi / (8 * L) ≤ s := hSL.trans hS_lt_s.le
  set β := cgoBetaND ξ s
  have hβ_pos : 0 < β := cgoBetaND_pos ξ hs_pos
  have hs_le_β : s ≤ β := by
    change s ≤ Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
      _ ≤ Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hS_lt_β : S < β := lt_of_lt_of_le hS_lt_s hs_le_β
  have hβ_le_3S : β ≤ 3 * S := by
    change Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4) ≤ 3 * S
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
    have hsq : s ^ 2 + ‖ξ‖ ^ 2 / 4 ≤ (3 * S) ^ 2 := by
      have h1 : s ^ 2 ≤ (2 * S) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le_2S 2
      have h2 : ‖ξ‖ ^ 2 ≤ S ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith only [hSxi1, norm_nonneg ξ]) 2
      nlinarith
    calc Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4) ≤ Real.sqrt ((3 * S) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 3 * S := Real.sqrt_sq (by positivity)
  have hβ_L : 2 * L / Real.pi ≤ β := hS2L.trans hS_lt_β.le
  have hC_p_pos : 0 < 24 * (2 * L / Real.pi) ^ 3 * htAvgConst3D L := by
    unfold htAvgConst3D htPointwiseAvgConst
    have h200 : (0 : ℝ) < max (2 * L / Real.pi) 200 :=
      lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    positivity
  set C_p : ℝ := 24 * (2 * L / Real.pi) ^ 3 * htAvgConst3D L
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  have hsqrt_le_AS : max C_CR 1 * Real.sqrt (2 * L / (Real.pi * β)) * M_q ≤ B₀ / 2 := by
    have h1 : 2 * L / (Real.pi * β) ≤ (B₀ / (2 * max C_CR 1 * (M_q + 1))) ^ 2 := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hS_lt_β.le Real.pi_pos.le)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have hA : (2 * max C_CR 1 * (M_q + 1) / B₀) ^ 2 * (2 * L / Real.pi) *
          (B₀ / (2 * max C_CR 1 * (M_q + 1))) ^ 2 = 2 * L / Real.pi := by
        field_simp [hB0.ne', hCCR'_pos.ne', hMq1_pos.ne', Real.pi_ne_zero]
      have hmul := mul_le_mul_of_nonneg_right hSAS
        (sq_nonneg (B₀ / (2 * max C_CR 1 * (M_q + 1))))
      rw [hA] at hmul
      have hpi := mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
      rw [mul_div_cancel₀ _ Real.pi_ne_zero] at hpi
      linarith only [hpi]
    have hrt : Real.sqrt (2 * L / (Real.pi * β)) ≤ B₀ / (2 * max C_CR 1 * (M_q + 1)) := by
      calc _ ≤ Real.sqrt ((B₀ / (2 * max C_CR 1 * (M_q + 1))) ^ 2) := Real.sqrt_le_sqrt h1
        _ = B₀ / (2 * max C_CR 1 * (M_q + 1)) := Real.sqrt_sq (by positivity)
    calc max C_CR 1 * Real.sqrt (2 * L / (Real.pi * β)) * M_q
        ≤ max C_CR 1 * (B₀ / (2 * max C_CR 1 * (M_q + 1))) * (M_q + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrt hCCR'_pos.le)
            (le_add_of_nonneg_right zero_le_one) hMq_nn (by positivity)
      _ = B₀ / 2 := by field_simp [hCCR'_pos.ne', hMq1_pos.ne']
  have htermA_le : W₀ * (2 * L) ^ 3 * (2 * B₀ + B₀ ^ 2) * Real.sqrt (2 * L / (Real.pi * β)) ≤
      η / 8 := by
    set W_tot := W₀ * (2 * L) ^ 3 * (2 * B₀ + B₀ ^ 2)
    have hWt_nn : 0 ≤ W_tot := by dsimp only [W_tot, W₀, M_a, M_q0]; positivity
    have hWt1_pos : 0 < W_tot + 1 := by linarith only [hWt_nn]
    have h1 : 2 * L / (Real.pi * β) ≤ (η / (8 * (W_tot + 1))) ^ 2 := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hS_lt_β.le Real.pi_pos.le)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have hA : (8 * (W_tot + 1) / η) ^ 2 * (2 * L / Real.pi) * (η / (8 * (W_tot + 1))) ^ 2 =
          2 * L / Real.pi := by field_simp [hη.ne', hWt1_pos.ne', Real.pi_ne_zero]
      have hmul := mul_le_mul_of_nonneg_right hSAW (sq_nonneg (η / (8 * (W_tot + 1))))
      rw [hA] at hmul
      have hpi := mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
      rw [mul_div_cancel₀ _ Real.pi_ne_zero] at hpi
      linarith only [hpi]
    have hrt : Real.sqrt (2 * L / (Real.pi * β)) ≤ η / (8 * (W_tot + 1)) := by
      calc _ ≤ Real.sqrt ((η / (8 * (W_tot + 1))) ^ 2) := Real.sqrt_le_sqrt h1
        _ = η / (8 * (W_tot + 1)) := Real.sqrt_sq (by positivity)
    calc W_tot * Real.sqrt (2 * L / (Real.pi * β))
        ≤ (W_tot + 1) * (η / (8 * (W_tot + 1))) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) hrt (Real.sqrt_nonneg _) hWt1_pos.le
      _ = η / 8 := by field_simp [hWt1_pos.ne']
  -- Build both C¹ CGO quasimodes for (γ₁_ε, γ₂_ε) via Caro–Rogers Prop. 2.5 (ZERO smallness!)
  set ρ_sq := (2 * L / (Real.pi * β)) * B₀ ^ 2
  set G_sq := (32 * L * β / Real.pi) * B₀ ^ 2
  set G_bd := ((3 * K ^ 2 / (2 * c_min ^ 3)) * (2 * (2 * L) ^ 3 * (1 + ρ_sq)) +
    (2 / c_min) * (2 * (2 * L) ^ 3 * (12 * β ^ 2 * (1 + ρ_sq) + G_sq))) *
    Real.exp (Real.sqrt 3 * L * β)
  have hGbd_nn : 0 ≤ G_bd := by dsimp only [G_bd, ρ_sq, G_sq]; positivity
  set ε_lift := η / (8 * (4 * C_max * Real.sqrt G_bd + 1))
  have hε_lift_pos : 0 < ε_lift := by dsimp only [ε_lift]; positivity
  have hBw_comb : C_CR * (9 * Real.sqrt (C_p * δ_ht ^ 2) +
      Real.sqrt (2 * L / (Real.pi * β)) * M_q) ≤ B₀ := by
    have hrt : Real.sqrt (C_p * δ_ht ^ 2) = Real.sqrt C_p * δ_ht := by
      rw [Real.sqrt_mul hC_p_pos.le, Real.sqrt_sq hδht.le]
    rw [hrt]
    have hle_max : C_CR * (9 * (Real.sqrt C_p * δ_ht) +
        Real.sqrt (2 * L / (Real.pi * β)) * M_q) ≤
        max C_CR 1 * (9 * (Real.sqrt C_p * δ_ht) +
          Real.sqrt (2 * L / (Real.pi * β)) * M_q) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h1 : max C_CR 1 * (9 * (Real.sqrt C_p * δ_ht) +
        Real.sqrt (2 * L / (Real.pi * β)) * M_q) =
        9 * max C_CR 1 * Real.sqrt C_p * δ_ht +
          max C_CR 1 * Real.sqrt (2 * L / (Real.pi * β)) * M_q := by ring
    linarith only [hle_max, h1, hδ_B0, hsqrt_le_AS]
  have hBw_sq : (C_CR * (9 * Real.sqrt (C_p * δ_ht ^ 2) +
      Real.sqrt (2 * L / (Real.pi * β)) * M_q)) ^ 2 ≤ B₀ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hCR.1 (by positivity)) hBw_comb 2
  obtain ⟨F₁, c₁, hlift₁, hc₁_raw⟩ := caro_rogers_c1_cgo_quasimode_exists_3D ξ hL hRε_nn
    hs_pos hr hc_min hK hRεr hs_CR hs_xi hs_L θ (by norm_num : (1 : ℝ) ^ 2 = 1) hτ hCR
    hγ₁ε_c1 hsupp₁_ε hm₁_b hgrad₁_ε hMq_nn (by positivity : 0 ≤ C_p * δ_ht ^ 2) hε_lift_pos
    (fun x => abs_fderiv_mollify3D_b3GradLog_le hr hK hc_min hγ₁ε_c1 (fun z => (hm₁_b z).1)
      hgrad₁_ε x)
    hEd₁
  obtain ⟨F₂, c₂, hlift₂, hc₂_raw⟩ := caro_rogers_c1_cgo_quasimode_exists_3D ξ hL hRε_nn
    hs_pos hr hc_min hK hRεr hs_CR hs_xi hs_L θ (by norm_num : (-1 : ℝ) ^ 2 = 1) hτ hCR
    hγ₂ε_c1 hsupp₂_ε hm₂_b hgrad₂_ε hMq_nn (by positivity : 0 ≤ C_p * δ_ht ^ 2) hε_lift_pos
    (fun x => abs_fderiv_mollify3D_b3GradLog_le hr hK hc_min hγ₂ε_c1 (fun z => (hm₂_b z).1)
      hgrad₂_ε x)
    hEd₂
  have hc₁_w : ∑ n ∈ F₁, (htWeight3D ξ s θ 1 L τ n) ^ 2 * ‖c₁ n‖ ^ 2 ≤ B₀ ^ 2 :=
    hc₁_raw.trans hBw_sq
  have hc₂_w : ∑ n ∈ F₂, (htWeight3D ξ s θ (-1) L τ n) ^ 2 * ‖c₂ n‖ ^ 2 ≤ B₀ ^ 2 :=
    hc₂_raw.trans hBw_sq
  -- Bound the DtN perturbation gap on the CGO pair (V₁, V₂) by η / 8
  have hdtn_gap := dtn_gap_of_mollify_cgo_3D hL hc_min hK hε hB0 hs_pos hβ_pos hβ_le_3S hβ_L
    hS_pos hs_xi hs_L rfl θ hτ hγ₁_cont hγ₂_cont hbnd₁ hbnd₂ hlip₁ hlip₂ hdtn hε_dtn
    hc₁_w hc₂_w hγ₁ε_c1.continuous hγ₂ε_c1.continuous hm₁_b hm₂_b
  -- Apply the 5-term approximate Alessandrini bound with D_dtn = η / 8
  set M_g : ℝ := Real.sqrt C_p * M_g_base
  have hMg_nn : 0 ≤ M_g := by dsimp only [M_g]; positivity
  have hMg_sq : C_p * (Real.sqrt ((2 * L) ^ 3) * (K / c_min + 1)) ^ 2 = M_g ^ 2 := by
    dsimp only [M_g, M_g_base, M_a]
    rw [mul_pow (Real.sqrt C_p), Real.sq_sqrt hC_p_pos.le]
  have happrox := distLiouvilleFourier3D_sub_approx_with_dtn_gap_3D hL hRε_nn hRL_ε hc_min hK
    hs_pos hB0.le hMg_nn hε_lift_pos.le ζ₀ hs_xi hs_L hβ_L θ hτ
    hγ₁ε_c1 hγ₂ε_c1 hsupp₁_ε hsupp₂_ε hm₁_b hm₂_b (fun x _ k => hgrad₁_ε x k)
    (fun x _ k => hgrad₂_ε x k) hc₁_w hc₂_w
    (fun k => by rw [← hMg_sq]; exact hgE₁ k) (fun k => by rw [← hMg_sq]; exact hgE₂ k)
    hlift₁ hlift₂ hdtn_gap
  dsimp only at happrox
  have hlift_bd : 4 * C_max * Real.sqrt G_bd * ε_lift ≤ η / 8 := by
    have hden : 0 < 4 * C_max * Real.sqrt G_bd + 1 := by positivity
    calc 4 * C_max * Real.sqrt G_bd * (η / (8 * (4 * C_max * Real.sqrt G_bd + 1)))
        ≤ (4 * C_max * Real.sqrt G_bd + 1) * (η / (8 * (4 * C_max * Real.sqrt G_bd + 1))) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = η / 8 := by field_simp [hden.ne']
  linarith only [happrox, hlift_bd, htermA_le, hB_term, hC_term]

/-- **Caro–Rogers (2016) Weak Distributional Liouville Fourier Identity for Unrestricted
Large-Lipschitz Conductivities (`W^{1,∞} \ C¹`, Arbitrary `K ≥ 0`):**
given the `r`-independent adjoint a priori estimate `HasCaroRogersAdjointAPrioriEst` (with ZERO
smallness condition on `K`!), if two raw `K`-Lipschitz conductivities `γ₁, γ₂` with
`c_min ≤ γ_j ≤ C_max`, `tsupport (γ_j - 1) ⊆ closedBall 0 R`, and `2 * R < L` share their
measurable weak `H¹(Q_L)` conormal DtN map, then their weak distributional Liouville Fourier
transforms agree identically at EVERY frequency `ζ₀ ∈ ℝ³`! -/
theorem distLiouvilleFourier3D_weak_eq_of_caro_rogers_dtn_3D
    {R L c_min C_max K C_CR S_CR : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hK : 0 ≤ K)
    (hCR : HasCaroRogersAdjointAPrioriEst L c_min C_max K hL hc_min hK C_CR S_CR)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlip₁ : ∀ x y : R3, |γ₁ x - γ₁ y| ≤ K * ‖x - y‖)
    (hlip₂ : ∀ x y : R3, |γ₂ x - γ₂ y| ≤ K * ‖x - y‖)
    {g₁ g₂ : Fin 3 → R3 → ℝ}
    (hg₁_mem : ∀ k, MemLp (g₁ k) 2 volume) (hg₂_mem : ∀ k, MemLp (g₂ k) 2 volume)
    (hg₁_bd : ∀ k x, |g₁ k x| ≤ K) (hg₂_bd : ∀ k x, |g₂ k x| ≤ K)
    (hg₁_supp : ∀ k x, R < ‖x‖ → g₁ k x = 0) (hg₂_supp : ∀ k x, R < ‖x‖ → g₂ k x = 0)
    (hg₁_comm : ∀ (k : Fin 3) (h : ℝ), 0 < h → ∀ x : R3,
      fderiv ℝ (mollify3D h γ₁) x (b3 k) = mollify3D h (g₁ k) x)
    (hg₂_comm : ∀ (k : Fin 3) (h : ℝ), 0 < h → ∀ x : R3,
      fderiv ℝ (mollify3D h γ₂) x (b3 k) = mollify3D h (g₂ k) x)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₁_cont)
        (isAnisoElliptic_isoMat3 hbnd₁))
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₂_cont)
        (isAnisoElliptic_isoMat3 hbnd₂)))
    (ζ₀ : R3) :
    distLiouvilleFourier3D_weak L γ₁ g₁ ζ₀ = distLiouvilleFourier3D_weak L γ₂ g₂ ζ₀ := by
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hnorm_zero : ‖distLiouvilleFourier3D_weak L γ₁ g₁ ζ₀ -
      distLiouvilleFourier3D_weak L γ₂ g₂ ζ₀‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (norm_nonneg _)
    rw [zero_add]
    set ξ := (2 * Real.pi) • ζ₀
    set M_a := K / c_min
    set M_q0 := 6 * (K / (2 * c_min)) ^ 2
    set W₀ := 2 * Real.pi * ‖ζ₀‖ * (3 * M_a) + M_q0
    set C_CR' : ℝ := max C_CR 1
    have hCCR'_pos : 0 < C_CR' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set C_p : ℝ := 24 * (2 * L / Real.pi) ^ 3 * htAvgConst3D L
    have hCp_pos : 0 < C_p := by
      dsimp only [C_p]; unfold htAvgConst3D htPointwiseAvgConst
      have h200 : (0 : ℝ) < max (2 * L / Real.pi) 200 :=
        lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      positivity
    set M_g := Real.sqrt C_p * (Real.sqrt ((2 * L) ^ 3) * (M_a + 1))
    set D_B := 18 * (2 * L) ^ 3 * M_g + 1
    set D_C := 2 * (Real.sqrt 3 * M_a) * (2 * L) ^ 3 * (8 * L / Real.pi) + 1
    have hDB_pos : 0 < D_B := by dsimp only [D_B, M_g, M_a]; positivity
    have hDC_pos : 0 < D_C := by dsimp only [D_C, M_a]; positivity
    set B₀ := min 1 (min (η / (8 * D_B)) (η / (8 * D_C)))
    have hB0_pos : 0 < B₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hB0_le1 : B₀ ≤ 1 := min_le_left _ _
    have hB_term : 18 * (2 * L) ^ 3 * M_g * B₀ ≤ η / 8 := by
      have hle : B₀ ≤ η / (8 * D_B) := (min_le_right _ _).trans (min_le_left _ _)
      calc 18 * (2 * L) ^ 3 * M_g * B₀ ≤ D_B * (η / (8 * D_B)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hle hB0_pos.le hDB_pos.le
        _ = η / 8 := by field_simp [hDB_pos.ne']
    have hC_term : 2 * (Real.sqrt 3 * M_a) * (2 * L) ^ 3 * (8 * L / Real.pi) * B₀ ^ 2 ≤ η / 8 := by
      have hle : B₀ ≤ η / (8 * D_C) := (min_le_right _ _).trans (min_le_right _ _)
      have hsq : B₀ ^ 2 ≤ B₀ := by nlinarith
      calc 2 * (Real.sqrt 3 * M_a) * (2 * L) ^ 3 * (8 * L / Real.pi) * B₀ ^ 2
          ≤ D_C * (η / (8 * D_C)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) (hsq.trans hle) (sq_nonneg _) hDC_pos.le
        _ = η / 8 := by field_simp [hDC_pos.ne']
    set δ_ht := B₀ / (18 * C_CR' * Real.sqrt C_p)
    have hδht_pos : 0 < δ_ht := by dsimp only [δ_ht]; positivity
    have hδ_B0 : 9 * C_CR' * Real.sqrt C_p * δ_ht ≤ B₀ / 2 := by
      dsimp only [δ_ht]
      have hrt : Real.sqrt C_p ≠ 0 := (Real.sqrt_pos.mpr hCp_pos).ne'
      field_simp [hrt, hCCR'_pos.ne']; linarith
    -- Step 1: Choose r > 0 (independent of S and ε)
    obtain ⟨r, hr_pos, hr_geom_le, hr₁_L2, hr₂_L2⟩ := exists_r_mollify_a_L2_sub_le hRL hc_min
      (by positivity : 0 < δ_ht / 3) hγ₁_cont hγ₂_cont hbnd₁ hbnd₂ hg₁_mem hg₂_mem
    -- Step 2: Fix ε-independent M_q(r) and choose S ≥ max 1 S_CR
    set M_q := 3 * ((35 / 16 : ℝ) / r) * (K / (2 * c_min)) + 3 * (K / (2 * c_min)) ^ 2
    set A_S := (2 * C_CR' * (M_q + 1) / B₀) ^ 2 * (2 * L / Real.pi)
    set A_W := (8 * (W₀ * (2 * L) ^ 3 * (2 * B₀ + B₀ ^ 2) + 1) / η) ^ 2 * (2 * L / Real.pi)
    set S := max (max (max 1 (8 * ‖ξ‖)) (max ((8 * ‖ξ‖) ^ 2) (Real.pi / (8 * L))))
      (max (max (2 * L / Real.pi) S_CR) (max A_S A_W))
    have hS1 : 1 ≤ S := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hSxi1 : 8 * ‖ξ‖ ≤ S :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hSxi2 : (8 * ‖ξ‖) ^ 2 ≤ S :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    have hSL : Real.pi / (8 * L) ≤ S :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    have hS2L : 2 * L / Real.pi ≤ S :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    have hS_CR : S_CR ≤ S :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    have hSAS : A_S ≤ S :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hSAW : A_W ≤ S :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    -- Step 3: Choose ε > 0 tiny relative to r, S, and η
    set D_F := 3 * (2 * Real.pi * ‖ζ₀‖ + K / c_min) * Real.sqrt ((2 * L) ^ 3) + 1
    have hDF_pos : 0 < D_F := by dsimp only [D_F]; positivity
    set δ_ε := min (δ_ht / 3) (η / (8 * D_F))
    have hδε_pos : 0 < δ_ε := lt_min (by positivity) (by positivity)
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_b3GradLog_mollify3D_L2_sub_le hR hK hc_min hγ₁_cont
      hbnd₁ hlip₁ hsupp₁ hg₁_mem hg₁_bd hg₁_supp hg₁_comm (sq_pos_of_pos hδε_pos)
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_b3GradLog_mollify3D_L2_sub_le hR hK hc_min hγ₂_cont
      hbnd₂ hlip₂ hsupp₂ hg₂_mem hg₂_bd hg₂_supp hg₂_comm (sq_pos_of_pos hδε_pos)
    set G_u := 2 * (2 * (2 * L) ^ 3 * (12 * (3 * S) ^ 2 * (1 + B₀ ^ 2) +
      (32 * L * (3 * S) / Real.pi) * B₀ ^ 2)) * Real.exp (Real.sqrt 3 * L * (3 * S))
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
    set D_dtn := 24 * (K * Real.sqrt 3) * (C_max / c_min) * G_u + 1
    have hDdtn_pos : 0 < D_dtn := by dsimp only [D_dtn, G_u]; positivity
    set r_geom := (L / 2 - R) / (4 * Real.sqrt 3)
    have hr_geom_pos : 0 < r_geom := by
      have : 0 < L / 2 - R := by linarith
      dsimp only [r_geom]; positivity
    set ε := min (min r_geom (η / (8 * D_dtn))) (min ε₁ ε₂)
    have hε_pos : 0 < ε :=
      lt_min (lt_min hr_geom_pos (by positivity)) (lt_min hε₁_pos hε₂_pos)
    have hRεr : R + Real.sqrt 3 * ε + Real.sqrt 3 * r < L / 2 := by
      have hε_g : Real.sqrt 3 * ε ≤ (L / 2 - R) / 4 := by
        have hle : ε ≤ r_geom := (min_le_left _ _).trans (min_le_left _ _)
        have hmul := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 3)
        have hc : Real.sqrt 3 * r_geom = (L / 2 - R) / 4 := by
          dsimp only [r_geom]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        exact hmul.trans_eq hc
      linarith only [hRL, hε_g, hr_geom_le]
    have hε_dtn : 24 * (K * Real.sqrt 3 * ε) * (C_max / c_min) * G_u ≤ η / 8 := by
      have hle : ε ≤ η / (8 * D_dtn) := (min_le_left _ _).trans (min_le_right _ _)
      have hrew : 24 * (K * Real.sqrt 3 * ε) * (C_max / c_min) * G_u =
          (24 * (K * Real.sqrt 3) * (C_max / c_min) * G_u) * ε := by ring
      rw [hrew]
      calc _ ≤ D_dtn * (η / (8 * D_dtn)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hle hε_pos.le hDdtn_pos.le
        _ = η / 8 := by field_simp [hDdtn_pos.ne']
    have hL2_1 : ∀ k, ∫ x : R3, (b3GradLog (mollify3D ε γ₁) k x - g₁ k x / (2 * γ₁ x)) ^ 2 ≤
        δ_ε ^ 2 := hε₁ ε hε_pos ((min_le_right _ _).trans (min_le_left _ _))
    have hL2_2 : ∀ k, ∫ x : R3, (b3GradLog (mollify3D ε γ₂) k x - g₂ k x / (2 * γ₂ x)) ^ 2 ≤
        δ_ε ^ 2 := hε₂ ε hε_pos ((min_le_right _ _).trans (min_le_right _ _))
    have h63 : 6 * δ_ε ^ 2 + 3 * (δ_ht / 3) ^ 2 ≤ δ_ht ^ 2 := by
      have hle : δ_ε ^ 2 ≤ (δ_ht / 3) ^ 2 :=
        pow_le_pow_left₀ hδε_pos.le (min_le_left _ _) 2
      nlinarith
    have hd₁_L2 : ∀ k : Fin 3, ∫ x in boxSetND b3 L,
        ‖((b3GradLog (mollify3D ε γ₁) k x -
            mollify3D r (b3GradLog (mollify3D ε γ₁) k) x : ℝ) : ℂ)‖ ^ 2 ≤ δ_ht ^ 2 := fun k =>
      (mollify3D_b3GradLog_tail_L2_le hr_pos hε_pos hK hc_min (by positivity) hδε_pos.le
        hγ₁_cont hbnd₁ hlip₁ hg₁_mem hg₁_bd hg₁_comm k (hr₁_L2 k) (hL2_1 k)).trans h63
    have hd₂_L2 : ∀ k : Fin 3, ∫ x in boxSetND b3 L,
        ‖((b3GradLog (mollify3D ε γ₂) k x -
            mollify3D r (b3GradLog (mollify3D ε γ₂) k) x : ℝ) : ℂ)‖ ^ 2 ≤ δ_ht ^ 2 := fun k =>
      (mollify3D_b3GradLog_tail_L2_le hr_pos hε_pos hK hc_min (by positivity) hδε_pos.le
        hγ₂_cont hbnd₂ hlip₂ hg₂_mem hg₂_bd hg₂_comm k (hr₂_L2 k) (hL2_2 k)).trans h63
    -- Step 4: Combine mollified Fourier difference with weak convergence bounds
    have hmid := distLiouvilleFourier3D_mollify_sub_le_of_params_cr hL hR hc_min hK hr_pos hε_pos
      hB0_pos hδht_pos hη hCR hRεr ζ₀ hγ₁_cont hγ₂_cont hsupp₁ hsupp₂ hbnd₁ hbnd₂ hlip₁ hlip₂
      hdtn hS1 hS_CR hSxi1 hSxi2 hSL hS2L hSAS hSAW hB_term hC_term hδ_B0 hε_dtn hd₁_L2 hd₂_L2
    have hF1 : ‖distLiouvilleFourier3D L (mollify3D ε γ₁) ζ₀ -
        distLiouvilleFourier3D_weak L γ₁ g₁ ζ₀‖ ≤ η / 8 := by
      refine (distLiouvilleFourier3D_mollify_sub_weak_le hL hK hc_min hε_pos hδε_pos.le
        hγ₁_cont hbnd₁ hlip₁ hg₁_mem hg₁_bd hg₁_comm hL2_1 ζ₀).trans ?_
      have hle : δ_ε ≤ η / (8 * D_F) := min_le_right _ _
      calc 3 * (2 * Real.pi * ‖ζ₀‖ + K / c_min) * Real.sqrt ((2 * L) ^ 3) * δ_ε
          ≤ D_F * (η / (8 * D_F)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hle hδε_pos.le hDF_pos.le
        _ = η / 8 := by field_simp [hDF_pos.ne']
    have hF2 : ‖distLiouvilleFourier3D L (mollify3D ε γ₂) ζ₀ -
        distLiouvilleFourier3D_weak L γ₂ g₂ ζ₀‖ ≤ η / 8 := by
      refine (distLiouvilleFourier3D_mollify_sub_weak_le hL hK hc_min hε_pos hδε_pos.le
        hγ₂_cont hbnd₂ hlip₂ hg₂_mem hg₂_bd hg₂_comm hL2_2 ζ₀).trans ?_
      have hle : δ_ε ≤ η / (8 * D_F) := min_le_right _ _
      calc 3 * (2 * Real.pi * ‖ζ₀‖ + K / c_min) * Real.sqrt ((2 * L) ^ 3) * δ_ε
          ≤ D_F * (η / (8 * D_F)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hle hδε_pos.le hDF_pos.le
        _ = η / 8 := by field_simp [hDF_pos.ne']
    have htri : ‖distLiouvilleFourier3D_weak L γ₁ g₁ ζ₀ - distLiouvilleFourier3D_weak L γ₂ g₂ ζ₀‖ ≤
        ‖distLiouvilleFourier3D L (mollify3D ε γ₁) ζ₀ - distLiouvilleFourier3D_weak L γ₁ g₁ ζ₀‖ +
        ‖distLiouvilleFourier3D L (mollify3D ε γ₁) ζ₀ -
          distLiouvilleFourier3D L (mollify3D ε γ₂) ζ₀‖ +
        ‖distLiouvilleFourier3D L (mollify3D ε γ₂) ζ₀ -
          distLiouvilleFourier3D_weak L γ₂ g₂ ζ₀‖ := by
      have hsplit : distLiouvilleFourier3D_weak L γ₁ g₁ ζ₀ -
          distLiouvilleFourier3D_weak L γ₂ g₂ ζ₀ =
          -(distLiouvilleFourier3D L (mollify3D ε γ₁) ζ₀ -
            distLiouvilleFourier3D_weak L γ₁ g₁ ζ₀) +
          (distLiouvilleFourier3D L (mollify3D ε γ₁) ζ₀ -
            distLiouvilleFourier3D L (mollify3D ε γ₂) ζ₀) +
          (distLiouvilleFourier3D L (mollify3D ε γ₂) ζ₀ -
            distLiouvilleFourier3D_weak L γ₂ g₂ ζ₀) := by ring
      rw [hsplit]
      calc _ ≤ ‖-(distLiouvilleFourier3D L (mollify3D ε γ₁) ζ₀ -
              distLiouvilleFourier3D_weak L γ₁ g₁ ζ₀) +
            (distLiouvilleFourier3D L (mollify3D ε γ₁) ζ₀ -
              distLiouvilleFourier3D L (mollify3D ε γ₂) ζ₀)‖ + _ := norm_add_le _ _
        _ ≤ (‖-(distLiouvilleFourier3D L (mollify3D ε γ₁) ζ₀ -
              distLiouvilleFourier3D_weak L γ₁ g₁ ζ₀)‖ + _) + _ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = _ := by rw [norm_neg]
    linarith only [htri, hF1, hmid, hF2, hη]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- Elementary Lipschitz bound for `Real.log` on `[c_min, ∞)`:
`|log a - log b| ≤ |a - b| / c_min`. -/
private lemma abs_log_sub_log_le_div {c_min a b : ℝ} (hc_min : 0 < c_min)
    (ha : c_min ≤ a) (hb : c_min ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c_min := by
  have ha_pos : 0 < a := lt_of_lt_of_le hc_min ha
  have hb_pos : 0 < b := lt_of_lt_of_le hc_min hb
  have h1 : Real.log a - Real.log b ≤ |a - b| / c_min := by
    rw [← Real.log_div ha_pos.ne' hb_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    have hsub : a / b - 1 = (a - b) / b := by field_simp [hb_pos.ne']
    rw [hsub] at hlog
    calc Real.log (a / b) ≤ (a - b) / b := hlog
      _ ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb_pos.le
      _ ≤ |a - b| / c_min := div_le_div_of_nonneg_left (abs_nonneg _) hc_min hb
  have h2 : Real.log b - Real.log a ≤ |a - b| / c_min := by
    rw [← Real.log_div hb_pos.ne' ha_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have hsub : b / a - 1 = (b - a) / a := by field_simp [ha_pos.ne']
    rw [hsub] at hlog
    calc Real.log (b / a) ≤ (b - a) / a := hlog
      _ ≤ |b - a| / a := div_le_div_of_nonneg_right (le_abs_self _) ha_pos.le
      _ = |a - b| / a := by rw [abs_sub_comm]
      _ ≤ |a - b| / c_min := div_le_div_of_nonneg_left (abs_nonneg _) hc_min ha
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Plancherel pairing bound between a compactly supported `C¹` test function `φ` and the
mollification defect
`distLiouvilleFourier3D L (mollify3D ε γ) - distLiouvilleFourier3D_weak L γ g`. -/
private lemma pl_weak_diff_pairing_bound_3D {R L K c_min C_max ε δ_L2 B_φ B_dφ : ℝ}
    (hL : 0 < L) (hRL_ε : 2 * (R + Real.sqrt 3 * ε) < L) (hK : 0 ≤ K) (hc_min : 0 < c_min)
    (hε : 0 < ε) (hδ : 0 ≤ δ_L2) (hBφ : 0 ≤ B_φ) (hBdφ : 0 ≤ B_dφ)
    {γ : R3 → ℝ} (hγ_cont : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hlip : ∀ x y : R3, |γ x - γ y| ≤ K * ‖x - y‖)
    (hsupp : tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    {g : Fin 3 → R3 → ℝ} (hg_mem : ∀ k, MemLp (g k) 2 volume) (hg_bd : ∀ k x, |g k x| ≤ K)
    (hg_supp : ∀ k x, R < ‖x‖ → g k x = 0)
    (_hg_comm : ∀ (k : Fin 3) (h : ℝ), 0 < h → ∀ x : R3,
      fderiv ℝ (mollify3D h γ) x (b3 k) = mollify3D h (g k) x)
    (hL2 : ∀ k : Fin 3, ∫ x : R3, (b3GradLog (mollify3D ε γ) k x - g k x / (2 * γ x)) ^ 2 ≤
      δ_L2 ^ 2)
    {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hφ_supp : tsupport φ ⊆ Metric.closedBall (0 : R3) (R + Real.sqrt 3 * ε))
    (hφ_bd : ∀ x, ‖φ x‖ ≤ B_φ) (hdφ_bd : ∀ (k : Fin 3) (x : R3), ‖dirDeriv b3 k φ x‖ ≤ B_dφ) :
    Integrable (fun ζ : R3 => conj (𝓕 φ ζ) *
      (distLiouvilleFourier3D L (mollify3D ε γ) ζ - distLiouvilleFourier3D_weak L γ g ζ)) volume ∧
    ‖∫ ζ : R3, conj (𝓕 φ ζ) *
      (distLiouvilleFourier3D L (mollify3D ε γ) ζ - distLiouvilleFourier3D_weak L γ g ζ)‖ ≤
      3 * (B_dφ + B_φ * (K / c_min)) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  have hγ_bd : ∀ z, |γ z| ≤ C_max := fun z => abs_le.mpr ⟨by linarith [(hbnd z).1], (hbnd z).2⟩
  set γ_ε := mollify3D ε γ
  set R_ε := R + Real.sqrt 3 * ε
  have hm_cd : ContDiff ℝ 2 γ_ε :=
    (contDiff_mollify3D_two hε hCmax.le hγ_cont.aestronglyMeasurable hγ_bd).1
  have hm_bnd : ∀ x, c_min ≤ γ_ε x ∧ γ_ε x ≤ C_max :=
    mollify3D_bounds hε hγ_cont.aestronglyMeasurable hbnd
  have hm_pos : ∀ x, 0 < γ_ε x := fun x => lt_of_lt_of_le hc_min (hm_bnd x).1
  have hsupp_ε : tsupport (fun x => γ_ε x - 1) ⊆ Metric.closedBall (0 : R3) R_ε :=
    tsupport_mollify3D_sub_one_subset hε Set.Subset.rfl hsupp
  let a_ε : Fin 3 → R3 → ℝ := fun k => b3GradLog γ_ε k
  let a : Fin 3 → R3 → ℝ := fun k x => g k x / (2 * γ x)
  let Δa : Fin 3 → R3 → ℂ := fun k x => ((a_ε k x - a k x : ℝ) : ℂ)
  let Δq : R3 → ℂ := fun x => ((∑ k : Fin 3, ((a_ε k x) ^ 2 - (a k x) ^ 2) : ℝ) : ℂ)
  have haε_c : ∀ k, Continuous (a_ε k) := fun k =>
    continuous_b3GradLog (hm_cd.of_le (by norm_num)) hm_pos k
  have haε_bd : ∀ k x, |a_ε k x| ≤ K / (2 * c_min) := fun k x => by
    dsimp only [a_ε, b3GradLog]
    rw [abs_div, abs_of_pos (mul_pos two_pos (hm_pos x))]
    exact div_le_div₀ hK
      (abs_fderiv_mollify3D_le_lip hε hK hCmax.le hγ_cont.aestronglyMeasurable hγ_bd hlip k x)
      (by positivity) (mul_le_mul_of_nonneg_left (hm_bnd x).1 zero_le_two)
  have ha_bd : ∀ k x, |a k x| ≤ K / (2 * c_min) := fun k x => by
    dsimp only [a]; rw [abs_div, abs_of_pos (mul_pos two_pos (hγ_pos x))]
    exact div_le_div₀ hK (hg_bd k x) (by positivity)
      (mul_le_mul_of_nonneg_left (hbnd x).1 zero_le_two)
  have ha_sm : ∀ k, AEStronglyMeasurable (a k) volume := fun k => by
    have heq : a k = fun x => g k x * (2 * γ x)⁻¹ := funext fun x => div_eq_mul_inv _ _
    rw [heq]
    exact (hg_mem k).aestronglyMeasurable.mul
      ((continuous_const.mul hγ_cont).inv₀ fun x =>
        (mul_pos two_pos (hγ_pos x)).ne').aestronglyMeasurable
  have hΔa_zero : ∀ k x, x ∉ boxSetND b3 L → Δa k x = 0 := fun k x hx => by
    have hgt : R_ε < ‖x‖ := by
      by_contra hle; push Not at hle
      exact hx (closedBall_subset_boxSetND hRL_ε b3 (by
        rwa [Metric.mem_closedBall, dist_zero_right]))
    have hgtR : R < ‖x‖ := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hgt
    dsimp only [Δa, a_ε, a]
    rw [b3GradLog_eq_zero_of_notMem_closedBall hsupp_ε k hgt, hg_supp k x hgtR]; simp
  have hΔq_zero : ∀ x, x ∉ boxSetND b3 L → Δq x = 0 := fun x hx => by
    have hgt : R_ε < ‖x‖ := by
      by_contra hle; push Not at hle
      exact hx (closedBall_subset_boxSetND hRL_ε b3 (by
        rwa [Metric.mem_closedBall, dist_zero_right]))
    have hgtR : R < ‖x‖ := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hgt
    dsimp only [Δq, a_ε, a]
    have hsum : ∑ k : Fin 3, ((b3GradLog γ_ε k x) ^ 2 - (g k x / (2 * γ x)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [b3GradLog_eq_zero_of_notMem_closedBall hsupp_ε k hgt, hg_supp k x hgtR]; simp
    rw [hsum, Complex.ofReal_zero]
  have hΔa_bd : ∀ k x, ‖Δa k x‖ ≤ K / c_min := fun k x => by
    dsimp only [Δa]; rw [Complex.norm_real, Real.norm_eq_abs]
    calc |a_ε k x - a k x| ≤ |a_ε k x| + |a k x| := abs_sub _ _
      _ ≤ K / (2 * c_min) + K / (2 * c_min) := add_le_add (haε_bd k x) (ha_bd k x)
      _ = K / c_min := by ring
  have hΔq_bd : ∀ x, ‖Δq x‖ ≤ 3 * (K / c_min) ^ 2 := fun x => by
    dsimp only [Δq]; rw [Complex.norm_real, Real.norm_eq_abs]
    calc |∑ k : Fin 3, ((a_ε k x) ^ 2 - (a k x) ^ 2)|
        ≤ ∑ k : Fin 3, |(a_ε k x) ^ 2 - (a k x) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 3, (K / c_min) ^ 2 := Finset.sum_le_sum fun k _ => by
          have h1 : (a_ε k x) ^ 2 - (a k x) ^ 2 = (a_ε k x + a k x) * (a_ε k x - a k x) := by ring
          rw [h1, abs_mul]
          have hs1 : |a_ε k x + a k x| ≤ K / c_min := by
            calc _ ≤ |a_ε k x| + |a k x| := abs_add_le _ _
              _ ≤ K / (2 * c_min) + K / (2 * c_min) := add_le_add (haε_bd k x) (ha_bd k x)
              _ = K / c_min := by ring
          have hs2 : |a_ε k x - a k x| ≤ K / c_min := by
            calc _ ≤ |a_ε k x| + |a k x| := abs_sub _ _
              _ ≤ K / (2 * c_min) + K / (2 * c_min) := add_le_add (haε_bd k x) (ha_bd k x)
              _ = K / c_min := by ring
          exact (mul_le_mul hs1 hs2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      _ = 3 * (K / c_min) ^ 2 := by simp
  have hmem_of_bdd_box : ∀ {f : R3 → ℂ} {M : ℝ}, 0 ≤ M → AEStronglyMeasurable f volume →
      (∀ x, x ∉ boxSetND b3 L → f x = 0) → (∀ x, ‖f x‖ ≤ M) →
      Integrable f volume ∧ MemLp f 2 volume := by
    intro f M hM hsm hz hbd
    have hind : f = (boxSetND b3 L).indicator f := funext fun x => by
      by_cases hx : x ∈ boxSetND b3 L
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hz x hx]
    have hi_on : IntegrableOn f (boxSetND b3 L) volume :=
      (integrableOn_boxSetND_real_of_continuous b3 L
        (continuous_const : Continuous fun _ : R3 => M)).mono'
        hsm.restrict (Eventually.of_forall hbd)
    have hi : Integrable f volume := by
      rw [hind]; exact hi_on.integrable_indicator (measurableSet_boxSetND b3 L)
    have hi2_on : IntegrableOn (fun x => ‖f x‖ ^ 2) (boxSetND b3 L) volume :=
      (integrableOn_boxSetND_real_of_continuous b3 L
        (continuous_const : Continuous fun _ : R3 => M ^ 2)).mono'
        (hsm.norm.pow 2).restrict (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd x) 2)
    have hi2 : Integrable (fun x => ‖f x‖ ^ 2) volume := by
      have hind2 : (fun x => ‖f x‖ ^ 2) = (boxSetND b3 L).indicator (fun x => ‖f x‖ ^ 2) :=
        funext fun x => by
          by_cases hx : x ∈ boxSetND b3 L
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, hz x hx, norm_zero, zero_pow two_ne_zero]
      rw [hind2]; exact hi2_on.integrable_indicator (measurableSet_boxSetND b3 L)
    exact ⟨hi, (memLp_two_iff_integrable_sq_norm hsm).mpr hi2⟩
  have hΔa_im : ∀ k, Integrable (Δa k) volume ∧ MemLp (Δa k) 2 volume := fun k =>
    hmem_of_bdd_box (by positivity)
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((haε_c k).aestronglyMeasurable.sub (ha_sm k)))
      (hΔa_zero k) (hΔa_bd k)
  have hΔq_im : Integrable Δq volume ∧ MemLp Δq 2 volume :=
    hmem_of_bdd_box (by positivity)
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
          ((haε_c k).pow 2).aestronglyMeasurable.sub ((ha_sm k).pow 2)))
      hΔq_zero hΔq_bd
  have hφ_zero : ∀ x, x ∉ boxSetND b3 L → φ x = 0 ∧ ∀ k, dirDeriv b3 k φ x = 0 := fun x hx => by
    have hnot : x ∉ tsupport φ := fun h => hx (closedBall_subset_boxSetND hRL_ε b3 (hφ_supp h))
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    refine ⟨hev.self_of_nhds, fun k => ?_⟩
    unfold dirDeriv; rw [hev.fderiv_eq]; simp
  have hφ_im : Integrable φ volume ∧ MemLp φ 2 volume :=
    hmem_of_bdd_box hBφ hφ.continuous.aestronglyMeasurable (fun x hx => (hφ_zero x hx).1) hφ_bd
  have hdφ_c : ∀ k, Continuous (dirDeriv b3 k φ) := fun k =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hdφ_im : ∀ k, Integrable (dirDeriv b3 k φ) volume ∧
      MemLp (dirDeriv b3 k φ) 2 volume := fun k =>
    hmem_of_bdd_box hBdφ (hdφ_c k).aestronglyMeasurable (fun x hx => (hφ_zero x hx).2 k) (hdφ_bd k)
  -- Express (D(γ_ε) - D_weak(γ, g)) as ∑_k (2πi ⟨b3 k, ζ⟩) 𝓕(Δa k) ζ + 𝓕(Δq) ζ
  have hF_eq : ∀ ζ : R3,
      distLiouvilleFourier3D L γ_ε ζ - distLiouvilleFourier3D_weak L γ g ζ =
        (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) * 𝓕 (Δa k) ζ) + 𝓕 Δq ζ := by
    intro ζ
    let E : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫ : ℂ))
    have hE_c : Continuous E := Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
    have hE_norm : ∀ x, ‖E x‖ = 1 := fun x => by
      dsimp only [E]
      have hre : (-2 * Real.pi * Complex.I * (⟪x, ζ⟫ : ℂ)).re = 0 := by simp [mul_assoc]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hF_box : ∀ {f : R3 → ℂ}, (∀ x, x ∉ boxSetND b3 L → f x = 0) →
        𝓕 f ζ = ∫ x in boxSetND b3 L, f x * E x := fun {f} hz => by
      rw [Real.fourier_eq', ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hz x hx, smul_zero]]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      simp only [E, smul_eq_mul]; rw [mul_comm]; congr 2; push_cast; ring
    have hlin : ∀ k : Fin 3,
        (∫ x in boxSetND b3 L, ((a_ε k x : ℝ) : ℂ) * E x) -
          (∫ x in boxSetND b3 L, ((a k x : ℝ) : ℂ) * E x) = 𝓕 (Δa k) ζ := fun k => by
      have hi1 : IntegrableOn (fun x => ((a_ε k x : ℝ) : ℂ) * E x) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((Complex.continuous_ofReal.comp (haε_c k)).mul hE_c)
      have hi2 : IntegrableOn (fun x => ((a k x : ℝ) : ℂ) * E x) (boxSetND b3 L) volume :=
        (integrableOn_boxSetND_real_of_continuous b3 L
          (continuous_const : Continuous fun _ : R3 => K / (2 * c_min))).mono'
          (((Complex.continuous_ofReal.comp_aestronglyMeasurable (ha_sm k)).mul
            hE_c.aestronglyMeasurable).restrict)
          (Eventually.of_forall fun x => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm x, mul_one]; exact ha_bd k x)
      rw [← integral_sub hi1 hi2, hF_box (hΔa_zero k)]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      dsimp only [Δa]; push_cast; ring
    have hquad : (∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a_ε k x) ^ 2 : ℝ) : ℂ) * E x) -
        (∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a k x) ^ 2 : ℝ) : ℂ) * E x) = 𝓕 Δq ζ := by
      have hi1 : IntegrableOn (fun x => ((∑ k : Fin 3, (a_ε k x) ^ 2 : ℝ) : ℂ) * E x)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((Complex.continuous_ofReal.comp
            (continuous_finsetSum _ fun k _ => (haε_c k).pow 2)).mul hE_c)
      have hi2 : IntegrableOn (fun x => ((∑ k : Fin 3, (a k x) ^ 2 : ℝ) : ℂ) * E x)
          (boxSetND b3 L) volume :=
        (integrableOn_boxSetND_real_of_continuous b3 L
          (continuous_const : Continuous fun _ : R3 => 3 * (K / (2 * c_min)) ^ 2)).mono'
          (((Complex.continuous_ofReal.comp_aestronglyMeasurable
            (Finset.aestronglyMeasurable_fun_sum _ fun k _ => (ha_sm k).pow 2)).mul
            hE_c.aestronglyMeasurable).restrict)
          (Eventually.of_forall fun x => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm x, mul_one,
              abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            calc _ ≤ ∑ _k : Fin 3, (K / (2 * c_min)) ^ 2 := Finset.sum_le_sum fun k _ => by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_bd k x) 2
              _ = 3 * (K / (2 * c_min)) ^ 2 := by simp)
      rw [← integral_sub hi1 hi2, hF_box hΔq_zero]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      dsimp only [Δq]; rw [← sub_mul, ← Complex.ofReal_sub, ← Finset.sum_sub_distrib]
    unfold distLiouvilleFourier3D distLiouvilleFourier3D_weak
    have hsplit : ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
          ∫ x in boxSetND b3 L, ((a_ε k x : ℝ) : ℂ) * E x) +
        ∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a_ε k x) ^ 2 : ℝ) : ℂ) * E x) -
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
          ∫ x in boxSetND b3 L, ((a k x : ℝ) : ℂ) * E x) +
        ∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a k x) ^ 2 : ℝ) : ℂ) * E x) =
      (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
          ((∫ x in boxSetND b3 L, ((a_ε k x : ℝ) : ℂ) * E x) -
            (∫ x in boxSetND b3 L, ((a k x : ℝ) : ℂ) * E x))) +
      ((∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a_ε k x) ^ 2 : ℝ) : ℂ) * E x) -
        (∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a k x) ^ 2 : ℝ) : ℂ) * E x)) := by
      rw [show (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
            ((∫ x in boxSetND b3 L, ((a_ε k x : ℝ) : ℂ) * E x) -
              (∫ x in boxSetND b3 L, ((a k x : ℝ) : ℂ) * E x))) =
          (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
            ∫ x in boxSetND b3 L, ((a_ε k x : ℝ) : ℂ) * E x) -
          (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
            ∫ x in boxSetND b3 L, ((a k x : ℝ) : ℂ) * E x) from by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
      ring
    change ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
          ∫ x in boxSetND b3 L, ((a_ε k x : ℝ) : ℂ) * E x) +
        ∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a_ε k x) ^ 2 : ℝ) : ℂ) * E x) -
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
          ∫ x in boxSetND b3 L, ((a k x : ℝ) : ℂ) * E x) +
        ∫ x in boxSetND b3 L, ((∑ k : Fin 3, (a k x) ^ 2 : ℝ) : ℂ) * E x) = _
    rw [hsplit, hquad]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hlin k]
  -- Apply Plancherel to each term using fourier_dirDeriv_eq_mul_of_supp
  have hpl_k : ∀ k : Fin 3, Integrable (fun ζ : R3 => conj (𝓕 (dirDeriv b3 k φ) ζ) * 𝓕 (Δa k) ζ)
      volume ∧ ∫ ζ : R3, conj (𝓕 (dirDeriv b3 k φ) ζ) * 𝓕 (Δa k) ζ =
        ∫ x : R3, conj (dirDeriv b3 k φ x) * Δa k x := fun k =>
    plancherel_inner_fourier_3D_sl (hdφ_im k).1 (hdφ_im k).2 (hΔa_im k).1 (hΔa_im k).2
  have hpl_q : Integrable (fun ζ : R3 => conj (𝓕 φ ζ) * 𝓕 Δq ζ) volume ∧
      ∫ ζ : R3, conj (𝓕 φ ζ) * 𝓕 Δq ζ = ∫ x : R3, conj (φ x) * Δq x :=
    plancherel_inner_fourier_3D_sl hφ_im.1 hφ_im.2 hΔq_im.1 hΔq_im.2
  have hpt_ζ : ∀ ζ : R3, conj (𝓕 φ ζ) *
      (distLiouvilleFourier3D L γ_ε ζ - distLiouvilleFourier3D_weak L γ g ζ) =
      -(∑ k : Fin 3, conj (𝓕 (dirDeriv b3 k φ) ζ) * 𝓕 (Δa k) ζ) +
        conj (𝓕 φ ζ) * 𝓕 Δq ζ := fun ζ => by
    rw [hF_eq ζ, mul_add, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fourier_dirDeriv_eq_mul_of_supp hL hRL_ε hφ hφ_supp k ζ]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hi_neg : Integrable (fun ζ : R3 =>
      -(∑ k : Fin 3, conj (𝓕 (dirDeriv b3 k φ) ζ) * 𝓕 (Δa k) ζ)) volume :=
    (integrable_finsetSum _ fun k _ => (hpl_k k).1).neg
  have hint_all : Integrable (fun ζ : R3 => conj (𝓕 φ ζ) *
      (distLiouvilleFourier3D L γ_ε ζ - distLiouvilleFourier3D_weak L γ g ζ)) volume := by
    rw [show (fun ζ => conj (𝓕 φ ζ) *
        (distLiouvilleFourier3D L γ_ε ζ - distLiouvilleFourier3D_weak L γ g ζ)) =
        fun ζ => -(∑ k : Fin 3, conj (𝓕 (dirDeriv b3 k φ) ζ) * 𝓕 (Δa k) ζ) +
          conj (𝓕 φ ζ) * 𝓕 Δq ζ from funext hpt_ζ]
    exact hi_neg.add hpl_q.1
  refine ⟨hint_all, ?_⟩
  have hint_eq : ∫ ζ : R3, conj (𝓕 φ ζ) *
      (distLiouvilleFourier3D L γ_ε ζ - distLiouvilleFourier3D_weak L γ g ζ) =
      -(∑ k : Fin 3, ∫ x in boxSetND b3 L, conj (dirDeriv b3 k φ x) * Δa k x) +
        ∫ x in boxSetND b3 L, conj (φ x) * Δq x := by
    rw [show (fun ζ => conj (𝓕 φ ζ) *
        (distLiouvilleFourier3D L γ_ε ζ - distLiouvilleFourier3D_weak L γ g ζ)) =
        fun ζ => -(∑ k : Fin 3, conj (𝓕 (dirDeriv b3 k φ) ζ) * 𝓕 (Δa k) ζ) +
          conj (𝓕 φ ζ) * 𝓕 Δq ζ from funext hpt_ζ]
    rw [integral_add hi_neg hpl_q.1,
      integral_neg, integral_finsetSum _ fun k _ => (hpl_k k).1, hpl_q.2]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hpl_k k).2, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hΔa_zero k x hx, mul_zero]]
    · exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hΔq_zero x hx, mul_zero]).symm
  rw [hint_eq]
  -- L¹ Cauchy-Schwarz bound on |a_ε k - a k| over boxSetND b3 L
  have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) ≤ (2 * L) ^ 3 := by
    have h1 := setIntegral_boxSetND_b3_le_torus_any b3 hL
      (continuous_const : Continuous fun _ : R3 => (1 : ℝ)) (fun _ => zero_le_one)
    simpa [Measure.real] using h1
  have hL1_diff : ∀ k : Fin 3, ∫ x in boxSetND b3 L, |a_ε k x - a k x| ≤
      Real.sqrt ((2 * L) ^ 3) * δ_L2 := fun k => by
    have hi_d : IntegrableOn (fun x => |a_ε k x - a k x|) (boxSetND b3 L) volume :=
      (integrableOn_boxSetND_real_of_continuous b3 L
        (continuous_const : Continuous fun _ : R3 => K / c_min)).mono'
        ((continuous_abs.comp_aestronglyMeasurable
          ((haε_c k).aestronglyMeasurable.sub (ha_sm k))).restrict)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          calc |a_ε k x - a k x| ≤ |a_ε k x| + |a k x| := abs_sub _ _
            _ ≤ K / (2 * c_min) + K / (2 * c_min) := add_le_add (haε_bd k x) (ha_bd k x)
            _ = K / c_min := by ring)
    have hi_d2 : IntegrableOn (fun x => |a_ε k x - a k x| ^ 2) (boxSetND b3 L) volume :=
      (integrableOn_boxSetND_real_of_continuous b3 L
        (continuous_const : Continuous fun _ : R3 => (K / c_min) ^ 2)).mono'
        (((continuous_abs.comp_aestronglyMeasurable
          ((haε_c k).aestronglyMeasurable.sub (ha_sm k))).pow 2).restrict)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : |a_ε k x - a k x| ≤ K / c_min := by
            calc _ ≤ |a_ε k x| + |a k x| := abs_sub _ _
              _ ≤ K / (2 * c_min) + K / (2 * c_min) := add_le_add (haε_bd k x) (ha_bd k x)
              _ = K / c_min := by ring
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
    have hcs := setIntegral_mul_le_sqrt_mul_sqrt_box_sl (L := L)
      (f := fun _ => (1 : ℝ)) (g := fun x => |a_ε k x - a k x|)
      (by simpa [one_mul] using hi_d)
      (integrableOn_boxSetND_real_of_continuous b3 L continuous_const) hi_d2
    have hbox_le : ∫ x in boxSetND b3 L, |a_ε k x - a k x| ^ 2 ≤ δ_L2 ^ 2 := by
      have hsq_eq : (fun x => |a_ε k x - a k x| ^ 2) = fun x => (a_ε k x - a k x) ^ 2 :=
        funext fun x => sq_abs _
      rw [hsq_eq]
      have hfull : Integrable (fun x : R3 => (a_ε k x - a k x) ^ 2) volume :=
        ((memLp_two_iff_integrable_sq_norm (hΔa_im k).2.aestronglyMeasurable).mp
          (hΔa_im k).2).congr (Eventually.of_forall fun x => by
            dsimp only [Δa]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
      exact (setIntegral_le_integral hfull (Eventually.of_forall fun _ => sq_nonneg _)).trans
        (hL2 k)
    calc ∫ x in boxSetND b3 L, |a_ε k x - a k x|
        = ∫ x in boxSetND b3 L, (1 : ℝ) * |a_ε k x - a k x| := by simp [one_mul]
      _ ≤ Real.sqrt (∫ _x in boxSetND b3 L, (1 : ℝ) ^ 2) *
          Real.sqrt (∫ x in boxSetND b3 L, |a_ε k x - a k x| ^ 2) := hcs
      _ ≤ Real.sqrt ((2 * L) ^ 3) * Real.sqrt (δ_L2 ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (by simpa [one_pow] using hvol))
            (Real.sqrt_le_sqrt hbox_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((2 * L) ^ 3) * δ_L2 := by rw [Real.sqrt_sq hδ]
  have hterm1 : ‖-(∑ k : Fin 3, ∫ x in boxSetND b3 L, conj (dirDeriv b3 k φ x) * Δa k x)‖ ≤
      3 * B_dφ * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by
    rw [norm_neg]
    calc _ ≤ ∑ k : Fin 3, ‖∫ x in boxSetND b3 L, conj (dirDeriv b3 k φ x) * Δa k x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k : Fin 3, B_dφ * (Real.sqrt ((2 * L) ^ 3) * δ_L2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hi_l : IntegrableOn (fun x => ‖conj (dirDeriv b3 k φ x) * Δa k x‖)
              (boxSetND b3 L) volume :=
            (integrableOn_boxSetND_real_of_continuous b3 L
              (continuous_const : Continuous fun _ : R3 => B_dφ * (K / c_min))).mono'
              (((Complex.continuous_conj.comp (hdφ_c k)).aestronglyMeasurable.mul
                (hΔa_im k).1.aestronglyMeasurable).norm.restrict)
              (Eventually.of_forall fun x => by
                rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, RCLike.norm_conj]
                exact mul_le_mul (hdφ_bd k x) (hΔa_bd k x) (norm_nonneg _) hBdφ)
          have hi_r : IntegrableOn (fun x => B_dφ * |a_ε k x - a k x|) (boxSetND b3 L) volume :=
            ((integrableOn_boxSetND_real_of_continuous b3 L
              (continuous_const : Continuous fun _ : R3 => K / c_min)).mono'
              ((continuous_abs.comp_aestronglyMeasurable
                ((haε_c k).aestronglyMeasurable.sub (ha_sm k))).restrict)
              (Eventually.of_forall fun x => by
                rw [Real.norm_of_nonneg (abs_nonneg _)]
                calc _ ≤ |a_ε k x| + |a k x| := abs_sub _ _
                  _ ≤ K / (2 * c_min) + K / (2 * c_min) := add_le_add (haε_bd k x) (ha_bd k x)
                  _ = K / c_min := by ring)).const_mul B_dφ
          calc _ ≤ ∫ x in boxSetND b3 L, ‖conj (dirDeriv b3 k φ x) * Δa k x‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ x in boxSetND b3 L, B_dφ * |a_ε k x - a k x| :=
                setIntegral_mono_on hi_l hi_r (measurableSet_boxSetND b3 L) fun x _ => by
                  rw [norm_mul, RCLike.norm_conj]
                  dsimp only [Δa]; rw [Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_right (hdφ_bd k x) (abs_nonneg _)
            _ = B_dφ * ∫ x in boxSetND b3 L, |a_ε k x - a k x| := integral_const_mul _ _
            _ ≤ B_dφ * (Real.sqrt ((2 * L) ^ 3) * δ_L2) :=
                mul_le_mul_of_nonneg_left (hL1_diff k) hBdφ
      _ = 3 * B_dφ * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by simp; ring
  have hterm2 : ‖∫ x in boxSetND b3 L, conj (φ x) * Δq x‖ ≤
      3 * (B_φ * (K / c_min)) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by
    have hi_l : IntegrableOn (fun x => ‖conj (φ x) * Δq x‖) (boxSetND b3 L) volume :=
      (integrableOn_boxSetND_real_of_continuous b3 L
        (continuous_const : Continuous fun _ : R3 => B_φ * (3 * (K / c_min) ^ 2))).mono'
        (((Complex.continuous_conj.comp hφ.continuous).aestronglyMeasurable.mul
          hΔq_im.1.aestronglyMeasurable).norm.restrict)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, RCLike.norm_conj]
          exact mul_le_mul (hφ_bd x) (hΔq_bd x) (norm_nonneg _) hBφ)
    have hi_r : ∀ k : Fin 3, IntegrableOn (fun x => B_φ * (K / c_min) * |a_ε k x - a k x|)
        (boxSetND b3 L) volume := fun k =>
      ((integrableOn_boxSetND_real_of_continuous b3 L
        (continuous_const : Continuous fun _ : R3 => K / c_min)).mono'
        ((continuous_abs.comp_aestronglyMeasurable
          ((haε_c k).aestronglyMeasurable.sub (ha_sm k))).restrict)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          calc _ ≤ |a_ε k x| + |a k x| := abs_sub _ _
            _ ≤ K / (2 * c_min) + K / (2 * c_min) := add_le_add (haε_bd k x) (ha_bd k x)
            _ = K / c_min := by ring)).const_mul _
    calc _ ≤ ∫ x in boxSetND b3 L, ‖conj (φ x) * Δq x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in boxSetND b3 L, ∑ k : Fin 3, B_φ * (K / c_min) * |a_ε k x - a k x| :=
          setIntegral_mono_on hi_l (integrable_finsetSum _ fun k _ => hi_r k)
            (measurableSet_boxSetND b3 L) fun x _ => by
            rw [norm_mul, RCLike.norm_conj]
            dsimp only [Δq]; rw [Complex.norm_real, Real.norm_eq_abs]
            have hsum_le : |∑ k : Fin 3, ((a_ε k x) ^ 2 - (a k x) ^ 2)| ≤
                ∑ k : Fin 3, (K / c_min) * |a_ε k x - a k x| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
                have hdiff : (a_ε k x) ^ 2 - (a k x) ^ 2 = (a_ε k x + a k x) * (a_ε k x - a k x) :=
                  by ring
                rw [hdiff, abs_mul]
                have hs : |a_ε k x + a k x| ≤ K / c_min := by
                  calc _ ≤ |a_ε k x| + |a k x| := abs_add_le _ _
                    _ ≤ K / (2 * c_min) + K / (2 * c_min) := add_le_add (haε_bd k x) (ha_bd k x)
                    _ = K / c_min := by ring
                exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))
            calc ‖φ x‖ * |∑ k : Fin 3, ((a_ε k x) ^ 2 - (a k x) ^ 2)|
                ≤ B_φ * ∑ k : Fin 3, (K / c_min) * |a_ε k x - a k x| :=
                  mul_le_mul (hφ_bd x) hsum_le (abs_nonneg _) hBφ
              _ = ∑ k : Fin 3, B_φ * (K / c_min) * |a_ε k x - a k x| := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k : Fin 3, B_φ * (K / c_min) * ∫ x in boxSetND b3 L, |a_ε k x - a k x| := by
          rw [integral_finsetSum _ fun k _ => hi_r k]
          exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      _ ≤ ∑ _k : Fin 3, B_φ * (K / c_min) * (Real.sqrt ((2 * L) ^ 3) * δ_L2) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hL1_diff k) (by positivity)
      _ = 3 * (B_φ * (K / c_min)) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by simp; ring
  calc _ ≤ _ + _ := norm_add_le _ _
    _ ≤ 3 * B_dφ * Real.sqrt ((2 * L) ^ 3) * δ_L2 +
        3 * (B_φ * (K / c_min)) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := add_le_add hterm1 hterm2
    _ = 3 * (B_dφ + B_φ * (K / c_min)) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by ring

/-- **Plancherel `ε → 0` Passage for Raw Lipschitz Conductivities:**
if `distLiouvilleFourier3D_weak L γ₁ g₁ ζ = distLiouvilleFourier3D_weak L γ₂ g₂ ζ` for all
`ζ ∈ ℝ³`, then `γ₁ = γ₂` everywhere on `ℝ³`! -/
private lemma pl_weak_energy_limit_3D {R L c_min C_max K : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hK : 0 ≤ K)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlip₁ : ∀ x y : R3, |γ₁ x - γ₁ y| ≤ K * ‖x - y‖)
    (hlip₂ : ∀ x y : R3, |γ₂ x - γ₂ y| ≤ K * ‖x - y‖)
    {g₁ g₂ : Fin 3 → R3 → ℝ}
    (hg₁_mem : ∀ k, MemLp (g₁ k) 2 volume) (hg₂_mem : ∀ k, MemLp (g₂ k) 2 volume)
    (hg₁_bd : ∀ k x, |g₁ k x| ≤ K) (hg₂_bd : ∀ k x, |g₂ k x| ≤ K)
    (hg₁_supp : ∀ k x, R < ‖x‖ → g₁ k x = 0) (hg₂_supp : ∀ k x, R < ‖x‖ → g₂ k x = 0)
    (hg₁_comm : ∀ (k : Fin 3) (h : ℝ), 0 < h → ∀ x : R3,
      fderiv ℝ (mollify3D h γ₁) x (b3 k) = mollify3D h (g₁ k) x)
    (hg₂_comm : ∀ (k : Fin 3) (h : ℝ), 0 < h → ∀ x : R3,
      fderiv ℝ (mollify3D h γ₂) x (b3 k) = mollify3D h (g₂ k) x)
    (hF_eq : ∀ ζ : R3, distLiouvilleFourier3D_weak L γ₁ g₁ ζ =
      distLiouvilleFourier3D_weak L γ₂ g₂ ζ) :
    γ₁ = γ₂ := by
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hγ₁_bd : ∀ z, |γ₁ z| ≤ C_max := fun z => abs_le.mpr ⟨by linarith [(hbnd₁ z).1], (hbnd₁ z).2⟩
  have hγ₂_bd : ∀ z, |γ₂ z| ≤ C_max := fun z => abs_le.mpr ⟨by linarith [(hbnd₂ z).1], (hbnd₂ z).2⟩
  let ℓ : R3 → ℝ := fun x => (1 / 2) * (Real.log (γ₁ x) - Real.log (γ₂ x))
  have hℓ_c : Continuous ℓ :=
    continuous_const.mul ((hγ₁_cont.log fun x => (hγ₁_pos x).ne').sub
      (hγ₂_cont.log fun x => (hγ₂_pos x).ne'))
  have hℓ_zero_out : ∀ x, x ∉ boxSetND b3 L → ℓ x = 0 := fun x hx => by
    have h1 : x ∉ tsupport (fun z => γ₁ z - 1) :=
      fun h => hx (closedBall_subset_boxSetND hRL b3 (hsupp₁ h))
    have h2 : x ∉ tsupport (fun z => γ₂ z - 1) :=
      fun h => hx (closedBall_subset_boxSetND hRL b3 (hsupp₂ h))
    have e1 : γ₁ x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => γ₁ z - 1) h1
    have e2 : γ₂ x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => γ₂ z - 1) h2
    dsimp only [ℓ]; rw [show γ₁ x = 1 by linarith, show γ₂ x = 1 by linarith]; simp
  -- Show ∫_{Q_L} ℓ² = 0 by taking ε → 0
  have hint_ℓ2_zero : ∫ x in boxSetND b3 L, (ℓ x) ^ 2 = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_)
      (setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _)
    rw [zero_add]
    set L_log : ℝ := max |Real.log c_min| |Real.log C_max|
    have hLlog_nn : 0 ≤ L_log := (abs_nonneg _).trans (le_max_left _ _)
    set B_φ : ℝ := C_max * L_log
    set B_dφ : ℝ := (K * C_max / c_min) * L_log + C_max * (K / c_min)
    have hBφ_nn : 0 ≤ B_φ := by dsimp only [B_φ]; positivity
    have hBdφ_nn : 0 ≤ B_dφ := by dsimp only [B_dφ]; positivity
    set C_poin : ℝ := (L ^ 2 / (6 * c_min)) * 6 * (B_dφ + B_φ * (K / c_min)) *
      Real.sqrt ((2 * L) ^ 3) + 1
    have hCpoin_pos : 0 < C_poin := by dsimp only [C_poin]; positivity
    set δ_L2 : ℝ := η / (2 * C_poin)
    have hδL2_pos : 0 < δ_L2 := by positivity
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_b3GradLog_mollify3D_L2_sub_le hR hK hc_min hγ₁_cont
      hbnd₁ hlip₁ hsupp₁ hg₁_mem hg₁_bd hg₁_supp hg₁_comm (sq_pos_of_pos hδL2_pos)
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_b3GradLog_mollify3D_L2_sub_le hR hK hc_min hγ₂_cont
      hbnd₂ hlip₂ hsupp₂ hg₂_mem hg₂_bd hg₂_supp hg₂_comm (sq_pos_of_pos hδL2_pos)
    set C_unif : ℝ := 2 * (2 * L) ^ 3 * (K * Real.sqrt 3 / c_min) ^ 2 + 1
    have hCunif_pos : 0 < C_unif := by dsimp only [C_unif]; positivity
    set r_geom : ℝ := (L / 2 - R) / (4 * Real.sqrt 3)
    have hr_geom_pos : 0 < r_geom := by
      have : 0 < L / 2 - R := by linarith
      dsimp only [r_geom]; positivity
    set ε : ℝ := min (min r_geom (Real.sqrt (η / (2 * C_unif)))) (min ε₁ ε₂)
    have hε_pos : 0 < ε :=
      lt_min (lt_min hr_geom_pos (Real.sqrt_pos.mpr (by positivity))) (lt_min hε₁_pos hε₂_pos)
    have hRL_ε : 2 * (R + Real.sqrt 3 * ε) < L := by
      have hle : ε ≤ r_geom := (min_le_left _ _).trans (min_le_left _ _)
      have hmul := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 3)
      have hc : Real.sqrt 3 * r_geom = (L / 2 - R) / 4 := by
        dsimp only [r_geom]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      linarith [hmul.trans_eq hc]
    set γ₁_ε := mollify3D ε γ₁
    set γ₂_ε := mollify3D ε γ₂
    have hγ₁ε_c1 : ContDiff ℝ 1 γ₁_ε :=
      (contDiff_mollify3D_two hε_pos hCmax.le hγ₁_cont.aestronglyMeasurable hγ₁_bd).1.of_le
        (by norm_num)
    have hγ₂ε_c1 : ContDiff ℝ 1 γ₂_ε :=
      (contDiff_mollify3D_two hε_pos hCmax.le hγ₂_cont.aestronglyMeasurable hγ₂_bd).1.of_le
        (by norm_num)
    have hm₁_b : ∀ x, c_min ≤ γ₁_ε x ∧ γ₁_ε x ≤ C_max :=
      mollify3D_bounds hε_pos hγ₁_cont.aestronglyMeasurable hbnd₁
    have hm₂_b : ∀ x, c_min ≤ γ₂_ε x ∧ γ₂_ε x ≤ C_max :=
      mollify3D_bounds hε_pos hγ₂_cont.aestronglyMeasurable hbnd₂
    have hm₁_pos : ∀ x, 0 < γ₁_ε x := fun x => lt_of_lt_of_le hc_min (hm₁_b x).1
    have hm₂_pos : ∀ x, 0 < γ₂_ε x := fun x => lt_of_lt_of_le hc_min (hm₂_b x).1
    have hsupp₁_ε : tsupport (fun x => γ₁_ε x - 1) ⊆
        Metric.closedBall (0 : R3) (R + Real.sqrt 3 * ε) :=
      tsupport_mollify3D_sub_one_subset hε_pos Set.Subset.rfl hsupp₁
    have hsupp₂_ε : tsupport (fun x => γ₂_ε x - 1) ⊆
        Metric.closedBall (0 : R3) (R + Real.sqrt 3 * ε) :=
      tsupport_mollify3D_sub_one_subset hε_pos Set.Subset.rfl hsupp₂
    let ℓ_ε : R3 → ℝ := fun x => (1 / 2) * (Real.log (γ₁_ε x) - Real.log (γ₂_ε x))
    let σ_ε : R3 → ℝ := fun x => Real.sqrt (γ₁_ε x * γ₂_ε x)
    let φ_ε : R3 → ℂ := fun x => ((σ_ε x * ℓ_ε x : ℝ) : ℂ)
    have hℓε_c1 : ContDiff ℝ 1 ℓ_ε :=
      contDiff_const.mul ((hγ₁ε_c1.log fun x => (hm₁_pos x).ne').sub
        (hγ₂ε_c1.log fun x => (hm₂_pos x).ne'))
    have hσε_c1 : ContDiff ℝ 1 σ_ε := by
      rw [contDiff_iff_contDiffAt]; intro x
      exact (Real.contDiffAt_sqrt (mul_pos (hm₁_pos x) (hm₂_pos x)).ne').comp x
        (hγ₁ε_c1.mul hγ₂ε_c1).contDiffAt
    have hφε_c1 : ContDiff ℝ 1 φ_ε := Complex.ofRealCLM.contDiff.comp (hσε_c1.mul hℓε_c1)
    have hφε_supp : tsupport φ_ε ⊆ Metric.closedBall (0 : R3) (R + Real.sqrt 3 * ε) := by
      refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
      by_contra hnot
      have h1 : x ∉ tsupport (fun z => γ₁_ε z - 1) := fun h => hnot (hsupp₁_ε h)
      have h2 : x ∉ tsupport (fun z => γ₂_ε z - 1) := fun h => hnot (hsupp₂_ε h)
      have e1 : γ₁_ε x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => γ₁_ε z - 1) h1
      have e2 : γ₂_ε x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => γ₂_ε z - 1) h2
      exact hx (by
        dsimp only [φ_ε, ℓ_ε]; rw [show γ₁_ε x = 1 by linarith, show γ₂_ε x = 1 by linarith]; simp)
    have hlog_bd : ∀ {y : ℝ}, c_min ≤ y → y ≤ C_max → |Real.log y| ≤ L_log := fun {y} hlo hhi => by
      have h1 : Real.log c_min ≤ Real.log y := Real.log_le_log hc_min hlo
      have h2 : Real.log y ≤ Real.log C_max := Real.log_le_log (lt_of_lt_of_le hc_min hlo) hhi
      exact abs_le.mpr ⟨by
          linarith [neg_abs_le (Real.log c_min), le_max_left |Real.log c_min| |Real.log C_max|],
        by linarith [le_abs_self (Real.log C_max), le_max_right |Real.log c_min| |Real.log C_max|]⟩
    have hℓε_bd : ∀ x, |ℓ_ε x| ≤ L_log := fun x => by
      dsimp only [ℓ_ε]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := hlog_bd (hm₁_b x).1 (hm₁_b x).2
      have h2 := hlog_bd (hm₂_b x).1 (hm₂_b x).2
      linarith [abs_sub (Real.log (γ₁_ε x)) (Real.log (γ₂_ε x))]
    have hσε_bd : ∀ x, c_min ≤ σ_ε x ∧ σ_ε x ≤ C_max := fun x => by
      dsimp only [σ_ε]; constructor
      · calc c_min = Real.sqrt (c_min ^ 2) := (Real.sqrt_sq hc_min.le).symm
          _ ≤ Real.sqrt (γ₁_ε x * γ₂_ε x) := Real.sqrt_le_sqrt (by
              rw [sq]; exact mul_le_mul (hm₁_b x).1 (hm₂_b x).1 hc_min.le (hm₁_pos x).le)
      · calc Real.sqrt (γ₁_ε x * γ₂_ε x) ≤ Real.sqrt (C_max ^ 2) := Real.sqrt_le_sqrt (by
              rw [sq]; exact mul_le_mul (hm₁_b x).2 (hm₂_b x).2 (hm₂_pos x).le hCmax.le)
          _ = C_max := Real.sqrt_sq hCmax.le
    have hφε_bd : ∀ x, ‖φ_ε x‖ ≤ B_φ := fun x => by
      dsimp only [φ_ε]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (lt_of_lt_of_le hc_min (hσε_bd x).1)]
      exact mul_le_mul (hσε_bd x).2 (hℓε_bd x) (abs_nonneg _) hCmax.le
    have hdφε_bd : ∀ (k : Fin 3) (x : R3), ‖dirDeriv b3 k φ_ε x‖ ≤ B_dφ := fun k x => by
      have hd1 := abs_fderiv_mollify3D_le_lip hε_pos hK hCmax.le hγ₁_cont.aestronglyMeasurable
        hγ₁_bd hlip₁ k x
      have hd2 := abs_fderiv_mollify3D_le_lip hε_pos hK hCmax.le hγ₂_cont.aestronglyMeasurable
        hγ₂_bd hlip₂ k x
      have hd_prod : HasFDerivAt (fun z => σ_ε z * ℓ_ε z)
          (σ_ε x • fderiv ℝ ℓ_ε x + ℓ_ε x • fderiv ℝ σ_ε x) x :=
        ((hσε_c1.differentiable one_ne_zero x).hasFDerivAt.mul
          (hℓε_c1.differentiable one_ne_zero x).hasFDerivAt)
      have hfd_φ : fderiv ℝ φ_ε x (b3 k) =
          ((σ_ε x * fderiv ℝ ℓ_ε x (b3 k) + ℓ_ε x * fderiv ℝ σ_ε x (b3 k) : ℝ) : ℂ) := by
        have hcomp : HasFDerivAt φ_ε
            (Complex.ofRealCLM.comp (σ_ε x • fderiv ℝ ℓ_ε x + ℓ_ε x • fderiv ℝ σ_ε x)) x :=
          Complex.ofRealCLM.hasFDerivAt.comp x hd_prod
        rw [hcomp.fderiv]; simp
      have hd_ℓ : |fderiv ℝ ℓ_ε x (b3 k)| ≤ K / c_min := by
        have h1 : HasFDerivAt (fun z => Real.log (γ₁_ε z))
            ((γ₁_ε x)⁻¹ • fderiv ℝ γ₁_ε x) x :=
          (Real.hasDerivAt_log (hm₁_pos x).ne').comp_hasFDerivAt x
            (hγ₁ε_c1.differentiable one_ne_zero x).hasFDerivAt
        have h2 : HasFDerivAt (fun z => Real.log (γ₂_ε z))
            ((γ₂_ε x)⁻¹ • fderiv ℝ γ₂_ε x) x :=
          (Real.hasDerivAt_log (hm₂_pos x).ne').comp_hasFDerivAt x
            (hγ₂ε_c1.differentiable one_ne_zero x).hasFDerivAt
        have hℓ_fd : HasFDerivAt ℓ_ε
            ((1 / 2 : ℝ) • ((γ₁_ε x)⁻¹ • fderiv ℝ γ₁_ε x - (γ₂_ε x)⁻¹ • fderiv ℝ γ₂_ε x)) x :=
          (h1.sub h2).const_mul (1 / 2 : ℝ)
        have hfd : fderiv ℝ ℓ_ε x (b3 k) =
            (1 / 2) * ((γ₁_ε x)⁻¹ * fderiv ℝ γ₁_ε x (b3 k) -
              (γ₂_ε x)⁻¹ * fderiv ℝ γ₂_ε x (b3 k)) := by
          rw [hℓ_fd.fderiv]; simp [smul_eq_mul]
        rw [hfd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hb1 : |(γ₁_ε x)⁻¹ * fderiv ℝ γ₁_ε x (b3 k)| ≤ K / c_min := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hm₁_pos x)), inv_mul_eq_div]
          exact div_le_div₀ hK hd1 hc_min (hm₁_b x).1
        have hb2 : |(γ₂_ε x)⁻¹ * fderiv ℝ γ₂_ε x (b3 k)| ≤ K / c_min := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hm₂_pos x)), inv_mul_eq_div]
          exact div_le_div₀ hK hd2 hc_min (hm₂_b x).1
        linarith [abs_sub ((γ₁_ε x)⁻¹ * fderiv ℝ γ₁_ε x (b3 k))
          ((γ₂_ε x)⁻¹ * fderiv ℝ γ₂_ε x (b3 k))]
      have hd_σ : |fderiv ℝ σ_ε x (b3 k)| ≤ K * C_max / c_min := by
        have hprod := (hγ₁ε_c1.differentiable one_ne_zero x).hasFDerivAt.mul
          (hγ₂ε_c1.differentiable one_ne_zero x).hasFDerivAt
        have hsq : HasFDerivAt σ_ε
            ((1 / (2 * Real.sqrt (γ₁_ε x * γ₂_ε x))) •
              (γ₁_ε x • fderiv ℝ γ₂_ε x + γ₂_ε x • fderiv ℝ γ₁_ε x)) x :=
          (Real.hasDerivAt_sqrt (mul_pos (hm₁_pos x) (hm₂_pos x)).ne').comp_hasFDerivAt x hprod
        have hfd : fderiv ℝ σ_ε x (b3 k) =
            (γ₁_ε x * fderiv ℝ γ₂_ε x (b3 k) + γ₂_ε x * fderiv ℝ γ₁_ε x (b3 k)) /
              (2 * σ_ε x) := by
          rw [hsq.fderiv]; simp [σ_ε, smul_eq_mul]; ring
        rw [hfd, abs_div, abs_of_pos (mul_pos two_pos (lt_of_lt_of_le hc_min (hσε_bd x).1))]
        have hnum : |γ₁_ε x * fderiv ℝ γ₂_ε x (b3 k) + γ₂_ε x * fderiv ℝ γ₁_ε x (b3 k)| ≤
            2 * K * C_max := by
          have ha1 : |γ₁_ε x * fderiv ℝ γ₂_ε x (b3 k)| ≤ C_max * K := by
            rw [abs_mul, abs_of_pos (hm₁_pos x)]
            exact mul_le_mul (hm₁_b x).2 hd2 (abs_nonneg _) hCmax.le
          have ha2 : |γ₂_ε x * fderiv ℝ γ₁_ε x (b3 k)| ≤ C_max * K := by
            rw [abs_mul, abs_of_pos (hm₂_pos x)]
            exact mul_le_mul (hm₂_b x).2 hd1 (abs_nonneg _) hCmax.le
          linarith [abs_add_le (γ₁_ε x * fderiv ℝ γ₂_ε x (b3 k))
            (γ₂_ε x * fderiv ℝ γ₁_ε x (b3 k))]
        calc _ ≤ (2 * K * C_max) / (2 * c_min) :=
              div_le_div₀ (by positivity) hnum (by positivity)
                (mul_le_mul_of_nonneg_left (hσε_bd x).1 zero_le_two)
          _ = K * C_max / c_min := by field_simp [hc_min.ne']
      unfold dirDeriv; rw [hfd_φ, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ |σ_ε x * fderiv ℝ ℓ_ε x (b3 k)| + |ℓ_ε x * fderiv ℝ σ_ε x (b3 k)| := abs_add_le _ _
        _ = σ_ε x * |fderiv ℝ ℓ_ε x (b3 k)| + |ℓ_ε x| * |fderiv ℝ σ_ε x (b3 k)| := by
            rw [abs_mul, abs_mul, abs_of_pos (lt_of_lt_of_le hc_min (hσε_bd x).1)]
        _ ≤ C_max * (K / c_min) + L_log * (K * C_max / c_min) :=
            add_le_add (mul_le_mul (hσε_bd x).2 hd_ℓ (abs_nonneg _) hCmax.le)
              (mul_le_mul (hℓε_bd x) hd_σ (abs_nonneg _) hLlog_nn)
        _ = B_dφ := by dsimp only [B_dφ]; ring
    -- Apply AH55 Plancherel energy identity + pl_weak_diff_pairing_bound_3D to γ₁, γ₂
    obtain ⟨_, hpl_id⟩ := dist_liouville_plancherel_energy_identity_C1 hL hRL_ε hc_min
      hγ₁ε_c1 hγ₂ε_c1 hsupp₁_ε hsupp₂_ε hm₁_b hm₂_b
    dsimp only at hpl_id
    have hL2_1 := hε₁ ε hε_pos ((min_le_right _ _).trans (min_le_left _ _))
    have hL2_2 := hε₂ ε hε_pos ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hi1, hbd1⟩ := pl_weak_diff_pairing_bound_3D hL hRL_ε hK hc_min hε_pos hδL2_pos.le
      hBφ_nn hBdφ_nn hγ₁_cont hbnd₁ hlip₁ hsupp₁ hg₁_mem hg₁_bd hg₁_supp hg₁_comm hL2_1
      hφε_c1 hφε_supp hφε_bd hdφε_bd
    obtain ⟨hi2, hbd2⟩ := pl_weak_diff_pairing_bound_3D hL hRL_ε hK hc_min hε_pos hδL2_pos.le
      hBφ_nn hBdφ_nn hγ₂_cont hbnd₂ hlip₂ hsupp₂ hg₂_mem hg₂_bd hg₂_supp hg₂_comm hL2_2
      hφε_c1 hφε_supp hφε_bd hdφε_bd
    have hdiff_eq : (fun ζ : R3 => conj (𝓕 φ_ε ζ) *
        (distLiouvilleFourier3D L γ₁_ε ζ - distLiouvilleFourier3D L γ₂_ε ζ)) =
        fun ζ => conj (𝓕 φ_ε ζ) *
          (distLiouvilleFourier3D L γ₁_ε ζ - distLiouvilleFourier3D_weak L γ₁ g₁ ζ) -
        conj (𝓕 φ_ε ζ) *
          (distLiouvilleFourier3D L γ₂_ε ζ - distLiouvilleFourier3D_weak L γ₂ g₂ ζ) :=
      funext fun ζ => by rw [hF_eq ζ]; ring
    have henergy_bd : ∫ x in boxSetND b3 L,
        σ_ε x * ∑ k : Fin 3, (fderiv ℝ ℓ_ε x (b3 k)) ^ 2 ≤
        6 * (B_dφ + B_φ * (K / c_min)) * Real.sqrt ((2 * L) ^ 3) * δ_L2 := by
      have hnn : 0 ≤ ∫ x in boxSetND b3 L, σ_ε x * ∑ k : Fin 3, (fderiv ℝ ℓ_ε x (b3 k)) ^ 2 :=
        setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ =>
          mul_nonneg (lt_of_lt_of_le hc_min (hσε_bd x).1).le
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc _ = ‖-((∫ x in boxSetND b3 L, σ_ε x * ∑ k : Fin 3, (fderiv ℝ ℓ_ε x (b3 k)) ^ 2 : ℝ) :
              ℂ)‖ := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hnn]
        _ = ‖∫ ζ : R3, conj (𝓕 φ_ε ζ) *
              (distLiouvilleFourier3D L γ₁_ε ζ - distLiouvilleFourier3D L γ₂_ε ζ)‖ := by
            rw [← hpl_id]
        _ = ‖(∫ ζ : R3, conj (𝓕 φ_ε ζ) *
              (distLiouvilleFourier3D L γ₁_ε ζ - distLiouvilleFourier3D_weak L γ₁ g₁ ζ)) -
            (∫ ζ : R3, conj (𝓕 φ_ε ζ) *
              (distLiouvilleFourier3D L γ₂_ε ζ - distLiouvilleFourier3D_weak L γ₂ g₂ ζ))‖ := by
            rw [hdiff_eq, integral_sub hi1 hi2]
        _ ≤ _ + _ := norm_sub_le _ _
        _ ≤ _ := by linarith only [hbd1, hbd2]
    have hgrad_bd : ∫ x in boxSetND b3 L, ∑ k : Fin 3, (fderiv ℝ ℓ_ε x (b3 k)) ^ 2 ≤
        (6 * (B_dφ + B_φ * (K / c_min)) * Real.sqrt ((2 * L) ^ 3) * δ_L2) / c_min := by
      have hgrad_c : Continuous (fun x => ∑ k : Fin 3, (fderiv ℝ ℓ_ε x (b3 k)) ^ 2) :=
        continuous_finsetSum _ fun k _ =>
          ((ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
            (hℓε_c1.continuous_fderiv one_ne_zero)).pow 2
      have hi_cmin : IntegrableOn (fun x => c_min * ∑ k : Fin 3, (fderiv ℝ ℓ_ε x (b3 k)) ^ 2)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_of_continuous b3 L (continuous_const.mul hgrad_c)
      have hi_sig : IntegrableOn (fun x => σ_ε x * ∑ k : Fin 3, (fderiv ℝ ℓ_ε x (b3 k)) ^ 2)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_of_continuous b3 L (hσε_c1.continuous.mul hgrad_c)
      have hmono := setIntegral_mono_on hi_cmin hi_sig
        (measurableSet_boxSetND b3 L) fun x _ =>
        mul_le_mul_of_nonneg_right (hσε_bd x).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [integral_const_mul] at hmono
      rw [le_div_iff₀ hc_min]; linarith only [hmono, henergy_bd]
    -- Box Poincaré on ℓ_ε
    have hℓε_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        ℓ_ε (boxPoint b3 j (L / 2) y) = 0 ∧ ℓ_ε (boxPoint b3 j (-L / 2) y) = 0 := fun j y _ => by
      have hface : ∀ s : ℝ, |s| = L / 2 → ℓ_ε (boxPoint b3 j s y) = 0 := fun s hs => by
        have hgt : R + Real.sqrt 3 * ε < ‖boxPoint b3 j s y‖ := by
          have h1 : L / 2 = |⟪boxPoint b3 j s y, b3 j⟫| := by
            rw [real_inner_comm, boxPoint_inner_same, hs]
          have h2 : |⟪boxPoint b3 j s y, b3 j⟫| ≤ ‖boxPoint b3 j s y‖ := by
            calc _ ≤ ‖boxPoint b3 j s y‖ * ‖b3 j‖ := abs_real_inner_le_norm _ _
              _ = ‖boxPoint b3 j s y‖ := by rw [b3.orthonormal.1 j, mul_one]
          linarith only [hRL_ε, h1, h2]
        have hnot1 : boxPoint b3 j s y ∉ tsupport (fun z => γ₁_ε z - 1) := fun h => by
          have := hsupp₁_ε h; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
        have hnot2 : boxPoint b3 j s y ∉ tsupport (fun z => γ₂_ε z - 1) := fun h => by
          have := hsupp₂_ε h; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
        have e1 : γ₁_ε (boxPoint b3 j s y) - 1 = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun z => γ₁_ε z - 1) hnot1
        have e2 : γ₂_ε (boxPoint b3 j s y) - 1 = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun z => γ₂_ε z - 1) hnot2
        dsimp only [ℓ_ε]; rw [show γ₁_ε _ = 1 by linarith, show γ₂_ε _ = 1 by linarith]; simp
      exact ⟨hface (L / 2) (abs_of_pos (by positivity)),
        hface (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by positivity)])⟩
    have hpoin := box_poincare_ineq_C1_3D hL hℓε_c1 hℓε_bdry
    have hℓε_L2 : 2 * ∫ x in boxSetND b3 L, (ℓ_ε x) ^ 2 ≤ η / 2 := by
      have hstep : 2 * ∫ x in boxSetND b3 L, (ℓ_ε x) ^ 2 ≤
          (L ^ 2 / (6 * c_min)) * 6 * (B_dφ + B_φ * (K / c_min)) *
            Real.sqrt ((2 * L) ^ 3) * δ_L2 := by
        have hmul := mul_le_mul_of_nonneg_left hgrad_bd (by positivity : (0 : ℝ) ≤ L ^ 2 / 12)
        have hcomb := hpoin.trans hmul
        have hrew : 2 * ((L ^ 2 / 12) * ((6 * (B_dφ + B_φ * (K / c_min)) *
            Real.sqrt ((2 * L) ^ 3) * δ_L2) / c_min)) =
            (L ^ 2 / (6 * c_min)) * 6 * (B_dφ + B_φ * (K / c_min)) *
              Real.sqrt ((2 * L) ^ 3) * δ_L2 := by field_simp [hc_min.ne']; ring
        linarith only [hcomb, hrew]
      refine hstep.trans ?_
      calc _ ≤ C_poin * δ_L2 :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδL2_pos.le
        _ = η / 2 := by dsimp only [δ_L2]; field_simp [hCpoin_pos.ne']
    -- Pointwise uniform error |ℓ x - ℓ_ε x| ≤ (K * √3 * ε) / c_min
    have hpt_ℓ : ∀ x : R3, (ℓ x) ^ 2 ≤
        2 * ((K * Real.sqrt 3 / c_min) * ε) ^ 2 + 2 * (ℓ_ε x) ^ 2 := fun x => by
      have hhol1 : ∀ u v : R3, |γ₁ u - γ₁ v| ≤ K * ‖u - v‖ ^ (1 : ℝ) := fun u v => by
        simpa using hlip₁ u v
      have hhol2 : ∀ u v : R3, |γ₂ u - γ₂ v| ≤ K * ‖u - v‖ ^ (1 : ℝ) := fun u v => by
        simpa using hlip₂ u v
      have hm1 := abs_mollify3D_sub_le_holder hε_pos zero_lt_one hK
        hγ₁_cont.aestronglyMeasurable hhol1 x
      have hm2 := abs_mollify3D_sub_le_holder hε_pos zero_lt_one hK
        hγ₂_cont.aestronglyMeasurable hhol2 x
      rw [Real.rpow_one] at hm1 hm2
      have hlg1 := (abs_log_sub_log_le_div hc_min (hm₁_b x).1 (hbnd₁ x).1).trans
        (div_le_div_of_nonneg_right hm1 hc_min.le)
      have hlg2 := (abs_log_sub_log_le_div hc_min (hm₂_b x).1 (hbnd₂ x).1).trans
        (div_le_div_of_nonneg_right hm2 hc_min.le)
      have hdiff : |ℓ x - ℓ_ε x| ≤ (K * Real.sqrt 3 / c_min) * ε := by
        have hrew : ℓ x - ℓ_ε x = (1 / 2) * ((Real.log (γ₁ x) - Real.log (γ₁_ε x)) -
            (Real.log (γ₂ x) - Real.log (γ₂_ε x))) := by dsimp only [ℓ, ℓ_ε]; ring
        rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1' : |Real.log (γ₁ x) - Real.log (γ₁_ε x)| ≤ K * (Real.sqrt 3 * ε) / c_min := by
          rwa [abs_sub_comm]
        have h2' : |Real.log (γ₂ x) - Real.log (γ₂_ε x)| ≤ K * (Real.sqrt 3 * ε) / c_min := by
          rwa [abs_sub_comm]
        have hsub := (abs_sub _ _).trans (add_le_add h1' h2')
        have heq : (1 / 2) * (K * (Real.sqrt 3 * ε) / c_min + K * (Real.sqrt 3 * ε) / c_min) =
            (K * Real.sqrt 3 / c_min) * ε := by ring
        linarith only [hsub, heq]
      have hsq : (ℓ x - ℓ_ε x) ^ 2 ≤ ((K * Real.sqrt 3 / c_min) * ε) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      nlinarith [sq_nonneg (ℓ x - 2 * ℓ_ε x)]
    have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) ≤ (2 * L) ^ 3 := by
      have h1 := setIntegral_boxSetND_b3_le_torus_any b3 hL
        (continuous_const : Continuous fun _ : R3 => (1 : ℝ)) (fun _ => zero_le_one)
      simpa [Measure.real] using h1
    have hi1 := integrableOn_boxSetND_real_of_continuous b3 L (hℓ_c.pow 2)
    have hi_c := integrableOn_boxSetND_real_of_continuous b3 L
      (continuous_const :
        Continuous fun _ : R3 => 2 * ((K * Real.sqrt 3 / c_min) * ε) ^ 2 * (1 : ℝ))
    have hi_e : IntegrableOn (fun x => 2 * (ℓ_ε x) ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L
        (continuous_const.mul (hℓε_c1.continuous.pow 2))
    have hmono := setIntegral_mono_on hi1 (hi_c.add hi_e) (measurableSet_boxSetND b3 L)
      fun x _ => by dsimp only [Pi.add_apply]; rw [mul_one]; exact hpt_ℓ x
    dsimp only [Pi.add_apply, Pi.pow_apply] at hmono
    rw [integral_add hi_c hi_e, integral_const_mul, integral_const_mul] at hmono
    have hunif_le : 2 * ((K * Real.sqrt 3 / c_min) * ε) ^ 2 *
        (∫ _x in boxSetND b3 L, (1 : ℝ)) ≤ η / 2 := by
      have hε2 : ε ^ 2 ≤ η / (2 * C_unif) := by
        have hle : ε ≤ Real.sqrt (η / (2 * C_unif)) := (min_le_left _ _).trans (min_le_right _ _)
        calc ε ^ 2 ≤ (Real.sqrt (η / (2 * C_unif))) ^ 2 := pow_le_pow_left₀ hε_pos.le hle 2
          _ = η / (2 * C_unif) := Real.sq_sqrt (by positivity)
      calc _ ≤ 2 * ((K * Real.sqrt 3 / c_min) * ε) ^ 2 * (2 * L) ^ 3 :=
            mul_le_mul_of_nonneg_left hvol (by positivity)
        _ = (2 * (2 * L) ^ 3 * (K * Real.sqrt 3 / c_min) ^ 2) * ε ^ 2 := by ring
        _ ≤ C_unif * (η / (2 * C_unif)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hε2 (sq_nonneg _) hCunif_pos.le
        _ = η / 2 := by field_simp [hCunif_pos.ne']
    linarith only [hmono, hunif_le, hℓε_L2]
  -- Conclude ℓ = 0 everywhere, hence γ₁ = γ₂
  have hfull_zero : ∫ x : R3, (ℓ x) ^ 2 = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hℓ_zero_out x hx, zero_pow two_ne_zero]]
    exact hint_ℓ2_zero
  have hi_full : Integrable (fun x : R3 => (ℓ x) ^ 2) volume := by
    have hind : (fun x : R3 => (ℓ x) ^ 2) = (boxSetND b3 L).indicator (fun x => (ℓ x) ^ 2) :=
      funext fun x => by
        by_cases hx : x ∈ boxSetND b3 L
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hℓ_zero_out x hx, zero_pow two_ne_zero]
    rw [hind]
    exact (integrableOn_boxSetND_real_of_continuous b3 L (hℓ_c.pow 2)).integrable_indicator
      (measurableSet_boxSetND b3 L)
  have hae : (fun x : R3 => (ℓ x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi_full).mp hfull_zero
  have hall : ∀ x : R3, (ℓ x) ^ 2 = 0 :=
    congrFun ((hℓ_c.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae)
  funext x
  have hℓx : ℓ x = 0 := sq_eq_zero_iff.mp (hall x)
  have hlog_eq : Real.log (γ₁ x) = Real.log (γ₂ x) := by dsimp only [ℓ] at hℓx; linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (hγ₁_pos x)) (Set.mem_Ioi.mpr (hγ₂_pos x)) hlog_eq


/-- **Caro–Rogers (2016, *Forum Math. Pi* 4, e2, Theorem 1) Unrestricted Large-Lipschitz 3D
Calderón Global Uniqueness in Measurable Weak `H¹(Q_L)` (Zero `C¹` and Zero Smallness):**
let `γ₁, γ₂ : ℝ³ → ℝ` be raw `K`-Lipschitz conductivities with **ARBITRARY `K ≥ 0`** (NOT assumed
differentiable and NOT restricted by any small-Lipschitz contraction!) satisfying
`c_min ≤ γ_j ≤ C_max`, `tsupport (γ_j - 1) ⊆ closedBall 0 R`, and `2 * R < L`.
Assuming ONLY the `r`-independent adjoint a priori estimate `HasCaroRogersAdjointAPrioriEst`
(Caro–Rogers Prop. 2.4), if `γ₁` and `γ₂` have the same measurable weak `H¹(Q_L)` conormal DtN map
`HasEqualWeakH1MeasurableAnisoDtN`, then `γ₁ = γ₂` identically on `ℝ³`! -/
theorem caro_rogers_unrestricted_lipschitz_calderon_3D_H1
    {R L c_min C_max K C_CR S_CR : ℝ}
    (hL : 0 < L) (_hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hK : 0 ≤ K)
    (hCR : HasCaroRogersAdjointAPrioriEst L c_min C_max K hL hc_min hK C_CR S_CR)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlip₁ : ∀ x y : R3, |γ₁ x - γ₁ y| ≤ K * ‖x - y‖)
    (hlip₂ : ∀ x y : R3, |γ₂ x - γ₂ y| ≤ K * ‖x - y‖)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₁_cont)
        (isAnisoElliptic_isoMat3 hbnd₁))
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₂_cont)
        (isAnisoElliptic_isoMat3 hbnd₂))) :
    γ₁ = γ₂ := by
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hγ₁_bd : ∀ z, |γ₁ z| ≤ C_max := fun z => abs_le.mpr ⟨by linarith [(hbnd₁ z).1], (hbnd₁ z).2⟩
  have hγ₂_bd : ∀ z, |γ₂ z| ≤ C_max := fun z => abs_le.mpr ⟨by linarith [(hbnd₂ z).1], (hbnd₂ z).2⟩
  set R' : ℝ := max R (L / 4)
  have hR'_pos : 0 < R' := lt_of_lt_of_le (by positivity : (0 : ℝ) < L / 4) (le_max_right _ _)
  have hR'L : 2 * R' < L := by
    have h1 : 2 * R < L := hRL
    have h2 : 2 * (L / 4) < L := by linarith
    dsimp only [R']; rcases le_total R (L / 4) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hsupp₁' : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R' :=
    hsupp₁.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hsupp₂' : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R' :=
    hsupp₂.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hex₁ := fun k => exists_weak_L2_grad_of_lipschitz hR'_pos hK hCmax.le hγ₁_cont hγ₁_bd
    hlip₁ hsupp₁' k
  have hex₂ := fun k => exists_weak_L2_grad_of_lipschitz hR'_pos hK hCmax.le hγ₂_cont hγ₂_bd
    hlip₂ hsupp₂' k
  choose g₁ hg₁_mem hg₁_bd hg₁_supp hg₁_comm using hex₁
  choose g₂ hg₂_mem hg₂_bd hg₂_supp hg₂_comm using hex₂
  have hF_eq : ∀ ζ : R3, distLiouvilleFourier3D_weak L γ₁ g₁ ζ =
      distLiouvilleFourier3D_weak L γ₂ g₂ ζ :=
    distLiouvilleFourier3D_weak_eq_of_caro_rogers_dtn_3D hL hR'_pos hR'L hc_min hK hCR
      hγ₁_cont hγ₂_cont hsupp₁' hsupp₂' hbnd₁ hbnd₂ hlip₁ hlip₂
      hg₁_mem hg₂_mem hg₁_bd hg₂_bd hg₁_supp hg₂_supp hg₁_comm hg₂_comm hdtn
  exact pl_weak_energy_limit_3D hL hR'_pos hR'L hc_min hK hγ₁_cont hγ₂_cont hsupp₁' hsupp₂'
    hbnd₁ hbnd₂ hlip₁ hlip₂ hg₁_mem hg₂_mem hg₁_bd hg₂_bd hg₁_supp hg₂_supp hg₁_comm hg₂_comm hF_eq

/-- **Unconditional Small-Lipschitz Recovery via Caro–Rogers Spine:**
recovers Haberman–Tataru (`AH71`) global uniqueness in 3 lines by feeding
`hasCaroRogersAdjointAPrioriEst_of_small_lip` into
`caro_rogers_unrestricted_lipschitz_calderon_3D_H1`. -/
theorem small_lipschitz_recovery_via_caro_rogers_3D_H1
    {R L c_min C_max K : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hK : 0 ≤ K)
    (hsmall : (144 * L / Real.pi) * (K / c_min) ≤ 1 / 4)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlip₁ : ∀ x y : R3, |γ₁ x - γ₁ y| ≤ K * ‖x - y‖)
    (hlip₂ : ∀ x y : R3, |γ₂ x - γ₂ y| ≤ K * ‖x - y‖)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₁_cont)
        (isAnisoElliptic_isoMat3 hbnd₁))
      (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₂_cont)
        (isAnisoElliptic_isoMat3 hbnd₂))) :
    γ₁ = γ₂ := by
  obtain ⟨S_CR, hCR⟩ := hasCaroRogersAdjointAPrioriEst_of_small_lip (C_max := C_max) hL hc_min hK
    hsmall
  exact caro_rogers_unrestricted_lipschitz_calderon_3D_H1 hL hR hRL hc_min hK hCR
    hγ₁_cont hγ₂_cont hsupp₁ hsupp₂ hbnd₁ hbnd₂ hlip₁ hlip₂ hdtn

end CaroRogersTheorem1Uniqueness

/-! ## Section 5: Large-Lipschitz (`K = 10`) Non-`C¹` 3D Cone Witness & Capstone -/

section LargeLipschitzWitnessAndCapstone

/-- Explicit non-`C¹` **large-Lipschitz** 3D cone conductivity
`γ_L(x) = 1 + 10 * max 0 (1 - ‖x‖)`. It is globally `10`-Lipschitz, satisfies `1 ≤ γ_L ≤ 11`,
`tsupport (γ_L - 1) ⊆ closedBall 0 1`, is NOT differentiable at `0` (strictly outside `C¹` /
`AH60`), AND strictly violates the Haberman–Tataru small-Lipschitz threshold
`(144 * 3 / π) * (10 / 1) ≤ 1 / 4` of `AH71` by more than a factor of 5,000! -/
def largeLipschitzConeCond (x : R3) : ℝ :=
  1 + (10 : ℝ) * max 0 (1 - ‖x‖)

theorem largeLipschitzConeCond_lipschitz (x y : R3) :
    |largeLipschitzConeCond x - largeLipschitzConeCond y| ≤ (10 : ℝ) * ‖x - y‖ := by
  unfold largeLipschitzConeCond
  have hrew : (1 + (10 : ℝ) * max 0 (1 - ‖x‖)) - (1 + (10 : ℝ) * max 0 (1 - ‖y‖)) =
      (10 : ℝ) * (max 0 (1 - ‖x‖) - max 0 (1 - ‖y‖)) := by ring
  rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hmax : |max (0 : ℝ) (1 - ‖x‖) - max 0 (1 - ‖y‖)| ≤ |(1 - ‖x‖) - (1 - ‖y‖)| := by
    rw [max_comm (0 : ℝ) (1 - ‖x‖), max_comm (0 : ℝ) (1 - ‖y‖)]
    exact abs_max_sub_max_le_abs (1 - ‖x‖) (1 - ‖y‖) 0
  have hsub : |(1 - ‖x‖) - (1 - ‖y‖)| = |‖x‖ - ‖y‖| := by
    rw [show (1 - ‖x‖) - (1 - ‖y‖) = -(‖x‖ - ‖y‖) by ring, abs_neg]
  exact hmax.trans (hsub.trans_le (abs_norm_sub_norm_le x y))

theorem largeLipschitzConeCond_continuous : Continuous largeLipschitzConeCond := by
  unfold largeLipschitzConeCond
  exact continuous_const.add
    (continuous_const.mul (continuous_const.max (continuous_const.sub continuous_norm)))

theorem largeLipschitzConeCond_bounds (x : R3) :
    1 ≤ largeLipschitzConeCond x ∧ largeLipschitzConeCond x ≤ 11 := by
  unfold largeLipschitzConeCond
  have h0 : 0 ≤ max (0 : ℝ) (1 - ‖x‖) := le_max_left _ _
  have h1 : max (0 : ℝ) (1 - ‖x‖) ≤ 1 := max_le (by norm_num) (by linarith [norm_nonneg x])
  constructor <;> linarith

theorem largeLipschitzConeCond_tsupport :
    tsupport (fun x => largeLipschitzConeCond x - 1) ⊆ Metric.closedBall (0 : R3) 1 := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  have h0 : max (0 : ℝ) (1 - ‖x‖) = 0 := max_eq_left (by linarith)
  exact hx (by dsimp only [largeLipschitzConeCond]; rw [h0]; ring)

/-- **Strict Separation from `AH71` (`SmallLipschitzCalderon3D`):**
`largeLipschitzConeCond` (`K = 10, c_min = 1, L = 3`) strictly violates the small-Lipschitz
contraction threshold `(144 * 3 / π) * (10 / 1) ≤ 1 / 4`. -/
theorem largeLipschitzConeCond_violates_small_lip :
    (1 / 4 : ℝ) < (144 * (3 : ℝ) / Real.pi) * ((10 : ℝ) / 1) := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hrew : (144 * (3 : ℝ) / Real.pi) * ((10 : ℝ) / 1) = (4320 : ℝ) / Real.pi := by ring
  rw [hrew, lt_div_iff₀ Real.pi_pos]
  linarith

/-- **Strict Non-`C¹` Separation from `AH60`:**
`largeLipschitzConeCond` is NOT differentiable at `0` (one-sided slopes `±10` along `b3 0`). -/
theorem largeLipschitzConeCond_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ largeLipschitzConeCond (0 : R3) := by
  intro hd
  let g : ℝ → ℝ := fun t => largeLipschitzConeCond (t • b3 0)
  have hline : HasDerivAt (fun t : ℝ => t • b3 0) (b3 0) (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (b3 0)
  have hdg : HasDerivAt g (fderiv ℝ largeLipschitzConeCond 0 (b3 0)) (0 : ℝ) := by
    have h0 : (0 : ℝ) • b3 0 = (0 : R3) := zero_smul ℝ (b3 0)
    have hfd : HasFDerivAt largeLipschitzConeCond (fderiv ℝ largeLipschitzConeCond 0)
        ((0 : ℝ) • b3 0) := by rw [h0]; exact hd.hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) hline
  have hg_right : HasDerivWithinAt g (-10 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ) := by
    have hbase : HasDerivWithinAt (fun t : ℝ => 1 + (10 : ℝ) * (1 - t)) (-10 : ℝ)
        (Set.Ici (0 : ℝ)) (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + (10 : ℝ) * (1 - t)) (-10 : ℝ) (0 : ℝ) := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).const_sub 1
        exact ((hsub.const_mul (10 : ℝ)).const_add 1).congr_deriv (by norm_num)
      exact h1.hasDerivWithinAt
    refine hbase.congr_of_eventuallyEq ?_ (by
      dsimp only [g, largeLipschitzConeCond]; simp)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
      t ht1 ht0
    have ht_lt : t < 1 := ht1
    have ht_nn : 0 ≤ t := ht0
    have hnorm : ‖t • b3 0‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_nn, b3.orthonormal.1 0, mul_one]
    dsimp only [g, largeLipschitzConeCond]
    rw [hnorm, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t)]
  have hg_left : HasDerivWithinAt g (10 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ) := by
    have hbase : HasDerivWithinAt (fun t : ℝ => 1 + (10 : ℝ) * (1 + t)) (10 : ℝ)
        (Set.Iic (0 : ℝ)) (0 : ℝ) := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + (10 : ℝ) * (1 + t)) (10 : ℝ) (0 : ℝ) := by
        have hadd : HasDerivAt (fun t : ℝ => 1 + t) (1 : ℝ) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).const_add 1
        simpa using (hadd.const_mul (10 : ℝ)).const_add 1
      exact h1.hasDerivWithinAt
    refine hbase.congr_of_eventuallyEq ?_ (by
      dsimp only [g, largeLipschitzConeCond]; simp)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
      self_mem_nhdsWithin] with t ht1 ht0
    have ht_gt : -1 < t := ht1
    have ht_np : t ≤ 0 := ht0
    have hnorm : ‖t • b3 0‖ = -t := by
      rw [norm_smul, Real.norm_of_nonpos ht_np, b3.orthonormal.1 0, mul_one]
    dsimp only [g, largeLipschitzConeCond]
    rw [hnorm, show 1 - -t = 1 + t by ring, max_eq_right (by linarith : (0 : ℝ) ≤ 1 + t)]
  have heqR : fderiv ℝ largeLipschitzConeCond 0 (b3 0) = -10 :=
    (hdg.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      (hg_right.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  have heqL : fderiv ℝ largeLipschitzConeCond 0 (b3 0) = 10 :=
    (hdg.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))).symm.trans
      (hg_left.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ)))
  linarith

/-- **Caro–Rogers (2016) Unrestricted Large-Lipschitz 3D Calderón Grand Capstone (`AH76`):**
bundles:
1. Unrestricted large-Lipschitz 3D Calderón global uniqueness
   `caro_rogers_unrestricted_lipschitz_calderon_3D_H1` for arbitrary `K ≥ 0` directly from
   `HasEqualWeakH1MeasurableAnisoDtN` + `HasCaroRogersAdjointAPrioriEst` (ZERO smallness,
   ZERO `C¹` hypothesis).
2. Unconditional strict-generalization recovery of Haberman–Tataru (`AH71`)
   `small_lipschitz_recovery_via_caro_rogers_3D_H1` via
   `hasCaroRogersAdjointAPrioriEst_of_small_lip`.
3. Non-vacuity and strict separation from both `AH60` (`C¹`) and `AH71` (small-Lipschitz) via
   the explicit `K = 10` cone conductivity `largeLipschitzConeCond` on `Q_3`:
   - `1 ≤ γ₀ ≤ 11`, globally `10`-Lipschitz, `tsupport (γ₀ - 1) ⊆ closedBall 0 1`,
   - `¬ DifferentiableAt ℝ γ₀ 0` AND `(1 / 4 : ℝ) < (144 * 3 / π) * (10 / 1)`,
   - reflexive `HasEqualWeakH1MeasurableAnisoDtN`, and
   - unique weak `H¹(Q_3)` Dirichlet solvability on the sharp corner-obstruction trace
     `cornerSqTrace 3`. -/
theorem caro_rogers_unrestricted_lipschitz_3D_capstone :
    (∀ {R L c_min C_max K C_CR S_CR : ℝ} (hL : 0 < L) (_hR : 0 ≤ R) (hRL : 2 * R < L)
        (hc_min : 0 < c_min) (hK : 0 ≤ K)
        (_hCR : HasCaroRogersAdjointAPrioriEst L c_min C_max K hL hc_min hK C_CR S_CR)
        {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
        (_hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
        (_hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
        (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
        (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
        (_hlip₁ : ∀ x y : R3, |γ₁ x - γ₁ y| ≤ K * ‖x - y‖)
        (_hlip₂ : ∀ x y : R3, |γ₂ x - γ₂ y| ≤ K * ‖x - y‖),
        HasEqualWeakH1MeasurableAnisoDtN hL hc_min
          (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₁_cont)
            (isAnisoElliptic_isoMat3 hbnd₁))
          (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₂_cont)
            (isAnisoElliptic_isoMat3 hbnd₂)) →
        γ₁ = γ₂) ∧
    (∀ {R L c_min C_max K : ℝ} (hL : 0 < L) (_hR : 0 ≤ R) (hRL : 2 * R < L)
        (hc_min : 0 < c_min) (hK : 0 ≤ K)
        (_hsmall : (144 * L / Real.pi) * (K / c_min) ≤ 1 / 4)
        {γ₁ γ₂ : R3 → ℝ} (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
        (_hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
        (_hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
        (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
        (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
        (_hlip₁ : ∀ x y : R3, |γ₁ x - γ₁ y| ≤ K * ‖x - y‖)
        (_hlip₂ : ∀ x y : R3, |γ₂ x - γ₂ y| ≤ K * ‖x - y‖),
        HasEqualWeakH1MeasurableAnisoDtN hL hc_min
          (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₁_cont)
            (isAnisoElliptic_isoMat3 hbnd₁))
          (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₂_cont)
            (isAnisoElliptic_isoMat3 hbnd₂)) →
        γ₁ = γ₂) ∧
    (∃ (γ₀ : R3 → ℝ) (hγ₀_c : Continuous γ₀)
        (hbnd₀ : ∀ x, (1 : ℝ) ≤ γ₀ x ∧ γ₀ x ≤ 11),
      (∀ x y : R3, |γ₀ x - γ₀ y| ≤ (10 : ℝ) * ‖x - y‖) ∧
      tsupport (fun x => γ₀ x - 1) ⊆ Metric.closedBall (0 : R3) 1 ∧
      (1 / 4 : ℝ) < (144 * (3 : ℝ) / Real.pi) * ((10 : ℝ) / 1) ∧
      ¬ DifferentiableAt ℝ γ₀ (0 : R3) ∧
      HasEqualWeakH1MeasurableAnisoDtN (by norm_num : (0 : ℝ) < 3) zero_lt_one
        (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₀_c)
          (isAnisoElliptic_isoMat3 hbnd₀))
        (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₀_c)
          (isAnisoElliptic_isoMat3 hbnd₀)) ∧
      ∃! u : H1Box3 3,
        u - embH1 3 (by norm_num) (cornerSqTrace 3)
            ((contDiff_cornerSqTrace 3).of_le (by simp)) ∈
          H10Box3 3 (by norm_num) ∧
        ∀ e ∈ H10Box3 3 (by norm_num), h1AnisoBilin 3 (isoMat3 γ₀) u e = 0) := by
  refine ⟨@caro_rogers_unrestricted_lipschitz_calderon_3D_H1,
    @small_lipschitz_recovery_via_caro_rogers_3D_H1, ?_⟩
  refine ⟨largeLipschitzConeCond, largeLipschitzConeCond_continuous, largeLipschitzConeCond_bounds,
    largeLipschitzConeCond_lipschitz, largeLipschitzConeCond_tsupport,
    largeLipschitzConeCond_violates_small_lip, largeLipschitzConeCond_not_differentiableAt_zero,
    fun _ _ _ _ => rfl, ?_⟩
  exact exists_unique_weakAnisoDirichletLiftMeas (by norm_num : (0 : ℝ) < 3) zero_lt_one
    (isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 largeLipschitzConeCond_continuous)
      (isAnisoElliptic_isoMat3 largeLipschitzConeCond_bounds))
    (embH1 3 (by norm_num) (cornerSqTrace 3) ((contDiff_cornerSqTrace 3).of_le (by simp)))

end LargeLipschitzWitnessAndCapstone

end MathlibExt.Analysis.Scattering.CaroRogersUnrestrictedLipschitz3D
