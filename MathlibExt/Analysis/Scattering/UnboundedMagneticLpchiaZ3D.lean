/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaFrameBoundC3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsBad3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvgL23D
public import MathlibExt.Analysis.Scattering.HabermanLemmaH1Ball3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseRate3D

/-!
# Lemma lpchia (d5c, piece c): the first two terms of `lpchia_frame_le_c` and the frame average of `Z`

Frozen in `a2/d5c/c/D5C_C_FREEZE.md`. With `u = jKer r U · e^{−iΦ}`,
`Φ = cauchyPhase (rotFrameZ U) (gsOne ψ N U P)` and `Z = habZ ψ N U P Rχ = ‖∇Φ‖_{L²(B̄_{Rχ})}`:

* `lpchia_c_terms_le` (c1): `∫ |2πξ|² |𝓕(χu)|²` and `Σₗ ‖∂ₗ((∂̄ᶜχ) u)‖²` are at most
  `(C (1+ρ) (1+Z))²`, frame by frame.
* `habZ_avg_le_R` (c2): `∫_U Z² ≤ C` for both potentials of a pair in `HabMagClassR R`, and the
  frames where either `Z` exceeds `L` have mass `≤ C L⁻²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Set Metric Real
open scoped ENNReal FourierTransform ContDiff SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanLemmaH1 (h1Bound h1K)

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Derivatives of `∂ⱼχ` and `∂̄ᶜχ` -/

theorem norm_iteratedFDeriv_pd_le {χ : R3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (j : Fin 3) (i : ℕ)
    (x : R3) : ‖iteratedFDeriv ℝ i (pd j χ) x‖ ≤ ‖iteratedFDeriv ℝ (i + 1) χ x‖ := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (m := ∞) le_rfl
  calc ‖iteratedFDeriv ℝ i (pd j χ) x‖
      ≤ ‖(EuclideanSpace.single j (1 : ℝ) : R3)‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ χ) x‖ :=
        norm_iteratedFDeriv_clm_apply_const hfd.contDiffAt (by exact_mod_cast le_top)
    _ = ‖iteratedFDeriv ℝ (i + 1) χ x‖ := by
        rw [norm_iteratedFDeriv_fderiv]; simp

theorem norm_conj_dbarC_le (F : HabFrame) (j : Fin 3) : ‖(starRingEnd ℂ) (dbarC F j)‖ ≤ 2 := by
  rw [Complex.norm_conj, dbarC]
  have h1 : |F.e1 j| ≤ 1 := by
    have := PiLp.norm_apply_le (p := 2) F.e1 j; rw [F.norm_e1] at this
    simpa [Real.norm_eq_abs] using this
  have h2 : |F.e2 j| ≤ 1 := by
    have := PiLp.norm_apply_le (p := 2) F.e2 j; rw [F.norm_e2] at this
    simpa [Real.norm_eq_abs] using this
  calc ‖(F.e1 j : ℂ) + Complex.I * (F.e2 j : ℂ)‖ ≤ ‖(F.e1 j : ℂ)‖ + ‖Complex.I * (F.e2 j : ℂ)‖ :=
        norm_add_le _ _
    _ = |F.e1 j| + |F.e2 j| := by simp [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 := by linarith

theorem norm_iteratedFDeriv_dbarEc_le (F : HabFrame) {χ : R3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (i : ℕ)
    (x : R3) : ‖iteratedFDeriv ℝ i (dbarEc F χ) x‖ ≤ 6 * ‖iteratedFDeriv ℝ (i + 1) χ x‖ := by
  have hpd : ∀ j, ContDiff ℝ ∞ (pd j χ) := fun j => contDiff_pd_inf hχ j
  have e : dbarEc F χ = fun y => ∑ j ∈ Finset.univ, (starRingEnd ℂ) (dbarC F j) • pd j χ y := by
    funext y; simp [dbarEc, smul_eq_mul]
  rw [e, iteratedFDeriv_fun_sum_apply (fun j _ =>
    ((hpd j).const_smul ((starRingEnd ℂ) (dbarC F j))).contDiffAt.of_le
      (by exact_mod_cast le_top))]
  calc ‖∑ j, iteratedFDeriv ℝ i (fun y => (starRingEnd ℂ) (dbarC F j) • pd j χ y) x‖
      ≤ ∑ j : Fin 3, ‖iteratedFDeriv ℝ i (fun y => (starRingEnd ℂ) (dbarC F j) • pd j χ y) x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, 2 * ‖iteratedFDeriv ℝ (i + 1) χ x‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [iteratedFDeriv_const_smul_apply' ((hpd j).contDiffAt.of_le
          (by exact_mod_cast le_top)), norm_smul]
        exact mul_le_mul (norm_conj_dbarC_le F j) (norm_iteratedFDeriv_pd_le hχ j i x)
          (norm_nonneg _) zero_le_two
    _ = 6 * ‖iteratedFDeriv ℝ (i + 1) χ x‖ := by simp; ring

/-! ### One derivative of an amplitude, in `L²` -/

/-- `ν(B̄_R)^{1/2}`, the constant of `eLpNorm_two_le_affine` on the ball. -/
def cBall (R : ℝ) : ℝ :=
  ((volume.restrict (closedBall (0 : R3) R)) Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹).toReal

theorem cBall_nonneg (R : ℝ) : 0 ≤ cBall R := ENNReal.toReal_nonneg

/-- `‖∂ₖ(χ' jKer e^{−iΦ})‖₂ ≤ 64 Sχ e (1 + 2πρ) (ν(B̄_R)^{1/2} + Z)` for any smooth `χ'`
supported in `B̄_R` with `|χ'|, |∇χ'| ≤ Sχ`. -/
theorem eLpNorm_pd_habAmpF_le {χ' ψ : R3 → ℂ} (hχ' : ContDiff ℝ ∞ χ') {R : ℝ}
    (hsχ : tsupport χ' ⊆ closedBall 0 R) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {N : ℝ} (hN : 0 < N) (U : Rot) {P : MagPot} (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ)))
    {r ρ : ℝ} (hr : |r| ≤ ρ) {e Sχ : ℝ}
    (he : ∀ x, ‖Complex.exp (-Complex.I * UnboundedMagneticA2AmpNorms3D.habPhase ψ N U P x)‖ ≤ e)
    (hS : ∀ i ≤ 1, ∀ x, ‖iteratedFDeriv ℝ i χ' x‖ ≤ Sχ) (k : Fin 3) :
    eLpNorm (pd k (habAmpF χ' ψ N U P r)) 2 volume ≤
      ENNReal.ofReal (64 * Sχ * e * (1 + 2 * Real.pi * ρ) * (cBall R + habZ ψ N U P R)) := by
  have hρ : 0 ≤ ρ := (abs_nonneg r).trans hr
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he 0)
  have hS0 : 0 ≤ Sχ := by
    have := (norm_nonneg _).trans (hS 0 (Nat.zero_le _) 0); simpa using this
  have hΦc := contDiff_habPhase hψ hψc hN U hA
  have hFc := contDiff_habAmpF hχ' hψ hψc hN U hA r
  set K1 := 64 * Sχ * e * (1 + 2 * Real.pi * ρ) with hK1_def
  have hK1 : 0 ≤ K1 := by positivity
  have hpt1 : ∀ x, ‖fderiv ℝ (habAmpF χ' ψ N U P r) x‖ ≤
      K1 * (1 + ‖fderiv ℝ (habPhase ψ N U P) x‖) := fun x => by
    have := norm_iteratedFDeriv_habAmpF_le hχ' hψ hψc hN U hA hr x
      (n := 1) (by norm_num) (norm_nonneg (fderiv ℝ (habPhase ψ N U P) x)) (he x)
      (fun i h1 h2 => by
        obtain rfl : i = 1 := by omega
        rw [norm_iteratedFDeriv_one, pow_one])
      (fun i hi => hS i hi x)
    rw [norm_iteratedFDeriv_one, pow_one] at this
    calc _ ≤ _ := this
      _ = _ := by rw [hK1_def]; ring
  have hpd : ∀ x, ‖pd k (habAmpF χ' ψ N U P r) x‖ ≤
      K1 * (1 + ‖fderiv ℝ (habPhase ψ N U P) x‖) := fun x => by
    refine ((fderiv ℝ (habAmpF χ' ψ N U P r) x).le_opNorm _).trans ?_
    rw [show ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 by simp, mul_one]
    exact hpt1 x
  have hpdc : Continuous (pd k (habAmpF χ' ψ N U P r)) :=
    (hFc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgc : Continuous (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) :=
    (hΦc.continuous_fderiv (by simp)).norm
  set ν : Measure R3 := volume.restrict (closedBall (0 : R3) R) with hν_def
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hZt : eLpNorm (fun x => ‖fderiv ℝ (habPhase ψ N U P) x‖) 2 ν ≠ ⊤ := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
      hgc.continuousOn
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (measure_ne_top ν _)) ENNReal.ofReal_ne_top)
      (eLpNorm_le_of_ae_bound (C := M) hgc.aestronglyMeasurable ?_)
    exact ae_restrict_of_forall_mem measurableSet_closedBall hM
  have hpdν := eLpNorm_two_le_affine (ν := ν) hpdc.aestronglyMeasurable (fun x => norm_nonneg _)
    hgc.aestronglyMeasurable hZt hK1 hpd
  have hsF : Function.support (habAmpF χ' ψ N U P r) ⊆ closedBall 0 R :=
    (support_habAmpF_subset χ' ψ N U P r).trans ((subset_tsupport _).trans hsχ)
  have htF : tsupport (habAmpF χ' ψ N U P r) ⊆ closedBall 0 R :=
    closure_minimal hsF isClosed_closedBall
  have hspd : Function.support (pd k (habAmpF χ' ψ N U P r)) ⊆ closedBall 0 R := fun x hx =>
    htF (support_fderiv_subset (𝕜 := ℝ) fun h => hx (by simp [pd, h]))
  rw [← eLpNorm_restrict_eq_of_support_subset hpdc.aestronglyMeasurable hspd]
  exact hpdν

/-- Squared and summed: `Σₖ ∫ |∂ₖ(χ' jKer e^{−iΦ})|² ≤ (2 K₁ (ν^{1/2} + Z))²`. -/
theorem sum_lintegral_pd_habAmpF_le {χ' ψ : R3 → ℂ} (hχ' : ContDiff ℝ ∞ χ') {R : ℝ}
    (hsχ : tsupport χ' ⊆ closedBall 0 R) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {N : ℝ} (hN : 0 < N) (U : Rot) {P : MagPot} (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ)))
    {r ρ : ℝ} (hr : |r| ≤ ρ) {e Sχ : ℝ}
    (he : ∀ x, ‖Complex.exp (-Complex.I * UnboundedMagneticA2AmpNorms3D.habPhase ψ N U P x)‖ ≤ e)
    (hS : ∀ i ≤ 1, ∀ x, ‖iteratedFDeriv ℝ i χ' x‖ ≤ Sχ) :
    ∑ k, ∫⁻ x, ‖pd k (habAmpF χ' ψ N U P r) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * (64 * Sχ * e * (1 + 2 * Real.pi * ρ) *
        (cBall R + habZ ψ N U P R))) ^ 2) := by
  have hρ : 0 ≤ ρ := (abs_nonneg r).trans hr
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he 0)
  have hS0 : 0 ≤ Sχ := by
    have := (norm_nonneg _).trans (hS 0 (Nat.zero_le _) 0); simpa using this
  have hFc := contDiff_habAmpF hχ' hψ hψc hN U hA r
  set X := 64 * Sχ * e * (1 + 2 * Real.pi * ρ) * (cBall R + habZ ψ N U P R) with hX
  have hX0 : 0 ≤ X := by
    have := cBall_nonneg R
    have : 0 ≤ habZ ψ N U P R := ENNReal.toReal_nonneg
    positivity
  have hk : ∀ k : Fin 3, ∫⁻ x, ‖pd k (habAmpF χ' ψ N U P r) x‖ₑ ^ 2 ≤ ENNReal.ofReal (X ^ 2) :=
    fun k => by
      have hpdc : Continuous (pd k (habAmpF χ' ψ N U P r)) :=
        (hFc.continuous_fderiv (by simp)).clm_apply continuous_const
      rw [← HabermanAveragedBourgain3D.eLpNorm_two_pow hpdc.aestronglyMeasurable,
        ENNReal.ofReal_pow hX0]
      gcongr
      exact eLpNorm_pd_habAmpF_le hχ' hsχ hψ hψc hN U hA hr he hS k
  calc ∑ k, ∫⁻ x, ‖pd k (habAmpF χ' ψ N U P r) x‖ₑ ^ 2 ≤ ∑ _k : Fin 3, ENNReal.ofReal (X ^ 2) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = ENNReal.ofReal (3 * X ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal ((2 * X) ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ### (c1): the two terms in one frame -/

theorem habAmpF_eq_mul (χ ψ : R3 → ℂ) (N : ℝ) (U : Rot) (P : MagPot) (r : ℝ) :
    (fun x => χ x * (jKer r U x *
      Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) =
      habAmpF χ ψ N U P r := by
  funext x; simp only [habAmpF, UnboundedMagneticA2AmpNorms3D.habPhase]; ring

theorem norm_freq_sq_rpow (ξ : R3) : ‖freq ξ‖ ^ 2 = 4 * Real.pi ^ 2 * ‖ξ‖ ^ (2 * (1 : ℝ)) := by
  rw [freq, norm_smul, Real.norm_of_nonneg (by positivity), mul_one, Real.rpow_two]; ring

/-- (c1) **The first two terms of `lpchia_frame_le_c`, frame by frame.** -/
theorem lpchia_c_terms_le {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (D₀ : ℝ) {χ ψ : 𝓢(R3, ℂ)}
    (hχc : HasCompactSupport (χ : R3 → ℂ)) {Rχ : ℝ} (_hRχ : 1 ≤ Rχ)
    (hχs : tsupport (χ : R3 → ℂ) ⊆ closedBall 0 Rχ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀ →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (ρ r : ℝ), |r| ≤ ρ →
        (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 (fun x => (χ : R3 → ℂ) x * (jKer r U x *
            Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) ξ‖ₑ ^ 2) ≤
          ENNReal.ofReal ((C * (1 + ρ) * (1 + habZ ψ N U P Rχ)) ^ 2) ∧
        (∑ l, ∫⁻ ξ, ‖𝓕 (pd l fun y => dbarEc (rotHabFrame U) (χ : R3 → ℂ) y * (jKer r U y *
            Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) y))) ξ‖ₑ ^ 2) ≤
          ENNReal.ofReal ((C * (1 + ρ) * (1 + habZ ψ N U P Rχ)) ^ 2) := by
  obtain ⟨Cg, hCg, hex⟩ := norm_exp_habPhase_le hs hs1
  set e := Real.exp (Cg * D₀) with he_def
  set S0 := ∑ i ∈ Finset.range 3, SchwartzMap.seminorm ℝ 0 i χ with hS0_def
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun k _ => apply_nonneg _ _
  have hSχ : ∀ i ≤ 2, ∀ x, ‖iteratedFDeriv ℝ i (χ : R3 → ℂ) x‖ ≤ S0 := fun i hi x =>
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ χ i x).trans
      (Finset.single_le_sum (f := fun k => SchwartzMap.seminorm ℝ 0 k χ)
        (fun k _ => apply_nonneg _ _) (Finset.mem_range.2 (by omega)))
  set Sχ := 6 * S0 with hSχ_def
  set A := 2 * (64 * Sχ * e * 7 * (cBall Rχ + 1)) with hA_def
  have hA0 : 0 ≤ A := by have := cBall_nonneg Rχ; positivity
  refine ⟨A, hA0, fun P hA hm ht hD U N hN ρ r hr => ?_⟩
  have hN0 : 0 < N := by linarith
  have hρ : 0 ≤ ρ := (abs_nonneg r).trans hr
  have hψc : HasCompactSupport (ψ : R3 → ℂ) :=
    HasCompactSupport.intro' (isCompact_closedBall 0 1) isClosed_closedBall
      fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hψs hm)
  have hψ0 : ∀ x, 1 < ‖x‖ → ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => by
    have := hψs h; rw [mem_closedBall, dist_zero_right] at this; linarith
  have he : ∀ x, ‖Complex.exp (-Complex.I * UnboundedMagneticA2AmpNorms3D.habPhase ψ N U P x)‖ ≤ e := fun x =>
    (hex ψ ψ.continuous.measurable hψ1 hψ0 U N hN P hA hm ht x).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hD hCg))
  have hχ : ContDiff ℝ ∞ (χ : R3 → ℂ) := χ.smooth ⊤
  have hψs' : ContDiff ℝ ∞ (ψ : R3 → ℂ) := ψ.smooth ⊤
  set F := rotHabFrame U
  have hdχ : ContDiff ℝ ∞ (dbarEc F (χ : R3 → ℂ)) := contDiff_dbarEc F hχ
  have hdχs : tsupport (dbarEc F (χ : R3 → ℂ)) ⊆ closedBall 0 Rχ := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    refine hχs (support_fderiv_subset (𝕜 := ℝ) fun h => hx ?_)
    simp [dbarEc, pd, h]
  have hS1 : ∀ i ≤ 1, ∀ x, ‖iteratedFDeriv ℝ i (χ : R3 → ℂ) x‖ ≤ Sχ := fun i hi x =>
    (hSχ i (by omega) x).trans (by rw [hSχ_def]; linarith)
  have hS2 : ∀ i ≤ 1, ∀ x, ‖iteratedFDeriv ℝ i (dbarEc F (χ : R3 → ℂ)) x‖ ≤ Sχ := fun i hi x =>
    (norm_iteratedFDeriv_dbarEc_le F hχ i x).trans (by
      rw [hSχ_def]; exact mul_le_mul_of_nonneg_left (hSχ (i + 1) (by omega) x) (by norm_num))
  set Z := habZ ψ N U P Rχ with hZ
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hfin : (2 * (64 * Sχ * e * (1 + 2 * Real.pi * ρ) * (cBall Rχ + Z))) ^ 2 ≤
      (A * (1 + ρ) * (1 + Z)) ^ 2 := by
    have he0 : 0 ≤ e := Real.exp_nonneg _
    have hc := cBall_nonneg Rχ
    have h2π : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    have h1 : 1 + 2 * Real.pi * ρ ≤ 7 * (1 + ρ) := by nlinarith
    have h2 : cBall Rχ + Z ≤ (cBall Rχ + 1) * (1 + Z) := by nlinarith
    have hK : 0 ≤ 64 * Sχ * e := by positivity
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc 2 * (64 * Sχ * e * (1 + 2 * Real.pi * ρ) * (cBall Rχ + Z))
        ≤ 2 * (64 * Sχ * e * (7 * (1 + ρ)) * ((cBall Rχ + 1) * (1 + Z))) := by gcongr
      _ = A * (1 + ρ) * (1 + Z) := by rw [hA_def]; ring
  refine ⟨?_, ?_⟩
  · -- the gradient term, by Plancherel
    have hFc := contDiff_habAmpF hχ hψs' hψc hN0 U hA r
    have hFcs := hasCompactSupport_habAmpF hχc ψ N U P r
    rw [habAmpF_eq_mul]
    simp_rw [norm_freq_sq_rpow]
    have hmeas : Measurable fun ξ : R3 => ENNReal.ofReal (‖ξ‖ ^ (2 * (1 : ℝ))) *
        ‖𝓕 (habAmpF (χ : R3 → ℂ) ψ N U P r) ξ‖ₑ ^ 2 := by
      have hFF : Continuous (𝓕 (habAmpF (χ : R3 → ℂ) ψ N U P r)) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ (hFc.continuous.integrable_of_hasCompactSupport hFcs)
      exact (measurable_norm.pow_const _).ennreal_ofReal.mul (hFF.measurable.eNorm.pow_const _)
    calc ∫⁻ ξ, ENNReal.ofReal (4 * Real.pi ^ 2 * ‖ξ‖ ^ (2 * (1 : ℝ))) *
          ‖𝓕 (habAmpF (χ : R3 → ℂ) ψ N U P r) ξ‖ₑ ^ 2
        = ENNReal.ofReal (4 * Real.pi ^ 2) * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * (1 : ℝ))) *
            ‖𝓕 (habAmpF (χ : R3 → ℂ) ψ N U P r) ξ‖ₑ ^ 2 := by
          rw [← lintegral_const_mul _ hmeas]
          refine lintegral_congr fun ξ => ?_
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ = ∑ k, ∫⁻ x, ‖pd k (habAmpF (χ : R3 → ℂ) ψ N U P r) x‖ₑ ^ 2 := by
          rw [UnboundedMagneticQPhaseAvgL23D.lintegral_norm_sq_fourier_sq_eq hFc hFcs,
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
      _ ≤ _ := (sum_lintegral_pd_habAmpF_le hχ hχs hψs' hψc hN0 U hA hr he hS1).trans (ENNReal.ofReal_le_ofReal hfin)
  · -- the `T₁` term, by Plancherel
    have hFc := contDiff_habAmpF hdχ hψs' hψc hN0 U hA r
    have hFcs := hasCompactSupport_habAmpF (hasCompactSupport_dbarEc F hχc) ψ N U P r
    rw [habAmpF_eq_mul (dbarEc F (χ : R3 → ℂ))]
    have hpl : ∀ l, ∫⁻ ξ, ‖𝓕 (pd l (habAmpF (dbarEc F (χ : R3 → ℂ)) ψ N U P r)) ξ‖ₑ ^ 2 =
        ∫⁻ x, ‖pd l (habAmpF (dbarEc F (χ : R3 → ℂ)) ψ N U P r) x‖ₑ ^ 2 := fun l =>
      UnboundedMagneticQPhaseAvgL23D.lintegral_fourier_sq_eq
        ((hFc.continuous_fderiv (by simp)).clm_apply continuous_const)
        ((hFcs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : R3 →L[ℝ] ℂ =>
          L (EuclideanSpace.single l 1)) (by simp))
    simp_rw [hpl]
    exact (sum_lintegral_pd_habAmpF_le hdχ hdχs hψs' hψc hN0 U hA hr he hS2).trans
      (ENNReal.ofReal_le_ofReal hfin)

/-! ### (c2): the frame average of `Z²` -/

theorem fderiv_apply_eq_sum_pd {f : R3 → ℂ} (x v : R3) :
    fderiv ℝ f x v = ∑ i, (v i : ℂ) * pd i f x := by
  have hv : v = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : R3) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Complex.real_smul, pd]

theorem norm_fderiv_le_sum_pd (f : R3 → ℂ) (x : R3) :
    ‖fderiv ℝ f x‖ ≤ ∑ i, ‖pd i f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  rw [fderiv_apply_eq_sum_pd, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (p := 2) v i) (norm_nonneg _)

theorem enorm_fderiv_sq_le (f : R3 → ℂ) (x : R3) :
    ‖fderiv ℝ f x‖ₑ ^ 2 ≤ 3 * ∑ i, ‖pd i f x‖ₑ ^ 2 := by
  have hr : ‖fderiv ℝ f x‖ ^ 2 ≤ 3 * ∑ i, ‖pd i f x‖ ^ 2 := by
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin 3 => ‖pd i f x‖)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_sum_pd f x) 2).trans h2
  have e1 : ‖fderiv ℝ f x‖ₑ ^ 2 = ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have e2 : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [e1]
  simp only [e2]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hr

/-- **Lemma h1 for a frame sum on the ball of radius `R ≥ 1`.** -/
theorem lintegral_pd_frameSum_ball_le {G : Fin 3 → R3 → ℂ} (hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j))
    (hGs : ∀ j z, 1 < ‖z‖ → G j z = 0) (i : Fin 3) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ U, (∫⁻ x in closedBall (0 : R3) R, ‖pd i (cauchyPhase (rotFrameZ U)
        (fun y => ∑ j, rotFrameZ U j * G j y)) x‖ₑ ^ 2) ∂rotRho ≤
      12 * ∑ j, ∫⁻ ξ, ENNReal.ofReal (h1Bound (R * ‖ξ‖)) * ‖𝓕 (G j) ξ‖ₑ ^ 2 := by
  open UnboundedMagneticQPhaseAvg3D in
  have hm : ∀ j, Measurable fun U : Rot => ∫⁻ x in closedBall (0 : R3) R,
      ‖pd i (cauchyPhase (rotFrameZ U) (G j)) x‖ₑ ^ 2 := fun j =>
    measurable_lintegral_pd_cauchyPhase (hG j) (hGs j) i R
  open UnboundedMagneticQPhaseAvg3D in
  have hx : ∀ (U : Rot) j, AEMeasurable (fun x =>
      ‖pd i (cauchyPhase (rotFrameZ U) (G j)) x‖ₑ ^ 2) (volume.restrict (closedBall (0 : R3) R)) :=
    fun U j => by
      have hc := (continuous_cauchyPhase_rot (UnboundedMagneticQPhaseAvg3D.continuous_pd (hG j) i)
        (pd_eq_zero_of_radius (hGs j) i)).comp (Continuous.prodMk_right U)
      rw [show (fun x => ‖pd i (cauchyPhase (rotFrameZ U) (G j)) x‖ₑ ^ 2) =
          fun x => ‖cauchyPhase (rotFrameZ U) (pd i (G j)) x‖ₑ ^ 2 from by
        rw [pd_cauchyPhase (isUnitCR_rotFrameZ U) (hG j)
          (hasCompactSupport_of_radius (hGs j)) i]]
      exact (hc.measurable.eNorm.pow_const 2).aemeasurable
  open UnboundedMagneticQPhaseAvg3D in
  calc ∫⁻ U, (∫⁻ x in closedBall (0 : R3) R, ‖pd i (cauchyPhase (rotFrameZ U)
          (fun y => ∑ j, rotFrameZ U j * G j y)) x‖ₑ ^ 2) ∂rotRho
      ≤ ∫⁻ U, (12 * ∑ j, ∫⁻ x in closedBall (0 : R3) R,
          ‖pd i (cauchyPhase (rotFrameZ U) (G j)) x‖ₑ ^ 2) ∂rotRho := by
        refine lintegral_mono fun U => ?_
        rw [← lintegral_finsetSum' _ fun j _ => hx U j, ← lintegral_const_mul' _ _ (by simp)]
        refine lintegral_mono fun x => ?_
        rw [pd_cauchyPhase_frameSum hG hGs U i x]
        exact enorm_sq_frameSum_le _ _ fun j => rotFrameZ_norm_le U j
    _ = 12 * ∑ j, ∫⁻ U, (∫⁻ x in closedBall (0 : R3) R,
          ‖pd i (cauchyPhase (rotFrameZ U) (G j)) x‖ₑ ^ 2) ∂rotRho := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hm j),
          lintegral_finsetSum _ fun j _ => hm j]
    _ ≤ 12 * ∑ j, ∫⁻ ξ, ENNReal.ofReal (h1Bound (R * ‖ξ‖)) * ‖𝓕 (G j) ξ‖ₑ ^ 2 := by
        gcongr with j
        exact HabermanLemmaH1.lemma_h1_ball (hG j) (hasCompactSupport_of_radius (hGs j))
          (hGs j) i hR

/-- `h1Bound (R r) ≤ K (r^{2a} + 1)`. -/
theorem h1Bound_mul_le {R a : ℝ} (hR : 0 ≤ R) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → h1Bound (R * r) ≤ K * (r ^ (2 * a) + 1) := by
  have hK := HabermanLemmaH1.h1K_pos
  have h0 : 0 ≤ h1Bound 1 := UnboundedMagneticQPhaseRate3D.h1Bound_nonneg' 1
  refine ⟨h1Bound 1 + HabermanLemmaH1.h1K * (R ^ (2 * a) / a), by positivity, fun r hr => ?_⟩
  have h := HabermanLemmaH1.h1Bound_le_split (Λ := 1) (a := a) (r := R * r) one_pos ha
    (mul_nonneg hR hr)
  rw [div_one, Real.mul_rpow hR hr] at h
  have hr0 : 0 ≤ r ^ (2 * a) := Real.rpow_nonneg hr _
  have hRa : 0 ≤ R ^ (2 * a) / a := by positivity
  calc h1Bound (R * r) ≤ h1Bound 1 + HabermanLemmaH1.h1K * (R ^ (2 * a) * r ^ (2 * a) / a) := h
    _ = h1Bound 1 + HabermanLemmaH1.h1K * (R ^ (2 * a) / a) * r ^ (2 * a) := by ring
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hK.le hRa) hr0]

theorem contDiff_nsH {ψ : R3 → ℂ} (hψ : ContDiff ℝ ∞ ψ) {N : ℝ} (hN : 0 < N) {P : MagPot}
    (hA : ∀ j, Integrable (fun y => (P.A j y : ℂ))) (j : Fin 3) : ContDiff ℝ ∞ (nsH ψ N P j) := by
  have e : nsH ψ N P j = fun a => ψ a * HabermanDyadicSlob3D.lpLow N (fun y => (P.A j y : ℂ)) a := by
    funext a; rw [nsH, nsLow_eq_convK hN (hA j)]
  rw [e]; exact hψ.mul (contDiff_lpLow hN (hA j))

/-- **Frame average of `Z²` for one potential**, with measurability in the frame. -/
theorem habZ_avg_le_one (R ε₀ s t M : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) {Rχ : ℝ} (hRχ : 1 ≤ Rχ) :
    ∃ T : ℝ≥0∞, T ≠ ⊤ ∧ ∀ P : MagPot, UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P →
      (∀ j, Measurable (P.A j)) → (∀ j x, R < ‖x‖ → P.A j x = 0) → ∀ N : ℝ, 1 ≤ N →
        Measurable (fun U => habZ ψ N U P Rχ) ∧
        ∫⁻ U, ENNReal.ofReal (habZ ψ N U P Rχ ^ 2) ∂rotRho ≤ T := by
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (ψ : R3 → ℂ) := ψ.smooth ⊤
  have hψc : HasCompactSupport (ψ : R3 → ℂ) :=
    HasCompactSupport.intro' (isCompact_closedBall 0 1) isClosed_closedBall
      fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hψs hm)
  have hψ0 : ∀ z : R3, 1 < ‖z‖ → (ψ : R3 → ℂ) z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hm => by
      have := hψs hm
      rw [mem_closedBall_zero_iff] at this
      linarith
  obtain ⟨L, hL⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc (by simp)
  have hψL : ∀ a b, ‖(ψ : R3 → ℂ) a - ψ b‖ ≤ L * ‖a - b‖ := fun a b => by
    have := hL.dist_le_mul a b
    rwa [dist_eq_norm, dist_eq_norm] at this
  set a := s / 2 with ha_def
  have ha0 : 0 < a := by positivity
  obtain ⟨W, hW, hw⟩ := lintegral_weight_le (r := a) (s := s) ha0 (by rw [ha_def]; linarith)
  obtain ⟨K, hK0, hK⟩ := h1Bound_mul_le (R := Rχ) (by linarith) ha0
  set B : ℝ≥0∞ := cutC 1 L s * (ENNReal.ofReal (∫ z, ‖nsKer z‖) ^ (3 : ℝ) *
    (2 * ENNReal.ofReal ε₀ ^ (3 : ℝ)))
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top (cutC_ne_top hs hs1)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)))
  set T : ℝ≥0∞ := 3 * ∑ _i : Fin 3, 12 * ∑ _j : Fin 3, ENNReal.ofReal K * (W * (1 + B))
  have hT : T ≠ ⊤ := by
    have h1 : (1 : ℝ≥0∞) + B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hB⟩
    have : ENNReal.ofReal K * (W * (1 + B)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hW h1)
    simp only [T, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by norm_num) this)))
  refine ⟨T, hT, fun P hP hm hv N hN => ?_⟩
  have hN0 : 0 < N := by linarith
  have hv' : ∀ j x, x ∉ closedBall (0 : R3) R → P.A j x = 0 := fun j x hx =>
    hv j x (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx)
  have hA := integrable_A_of_classR hP hv'
  set G : Fin 3 → R3 → ℂ := nsH ψ N P with hGdef
  have hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j) := fun j => contDiff_nsH hψ hN0 hA j
  have hGs : ∀ j z, 1 < ‖z‖ → G j z = 0 := fun j z hz => by simp [hGdef, nsH, hψ0 z hz]
  have hGc : ∀ j, Continuous (G j) := fun j => (hG j).continuous
  have hGcs : ∀ j, HasCompactSupport (G j) := fun j =>
    UnboundedMagneticQPhaseAvg3D.hasCompactSupport_of_radius (hGs j)
  -- the class bound on each piece
  have hQ : ∀ j, Qf s (G j) ≤ B := fun j => by
    have h1 := Qf_term_le (χ := (ψ : R3 → ℂ)) ψ.continuous.measurable hs zero_le_one L.2 hψ1 hψL
      nsKer hN0 (hA j) (Complex.measurable_ofReal.comp (hm j))
    refine le_trans h1 (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
    calc Qf s (fun y => (P.A j y : ℂ))
        ≤ 2 * slobNorm s (fun y => (P.A j y : ℂ)) ^ (3 : ℝ) :=
          add_le_two_slobNorm s (Complex.measurable_ofReal.comp (hm j)).aestronglyMeasurable
      _ ≤ 2 * ENNReal.ofReal ε₀ ^ (3 : ℝ) := by
          gcongr
          exact (Finset.single_le_sum (f := fun j => slobNorm s (fun y => (P.A j y : ℂ)))
            (fun _ _ => zero_le) (Finset.mem_univ j)).trans hP.2.2.1
  -- the Fourier side
  have hF : ∀ j, ∫⁻ ξ, ENNReal.ofReal (h1Bound (Rχ * ‖ξ‖)) * ‖𝓕 (G j) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal K * (W * (1 + B)) := fun j => by
    calc ∫⁻ ξ, ENNReal.ofReal (h1Bound (Rχ * ‖ξ‖)) * ‖𝓕 (G j) ξ‖ₑ ^ 2
        ≤ ∫⁻ ξ, ENNReal.ofReal K * (ENNReal.ofReal (‖ξ‖ ^ (2 * a) + 1) * ‖𝓕 (G j) ξ‖ₑ ^ (2 : ℝ)) := by
          refine lintegral_mono fun ξ => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK0, ENNReal.rpow_two]
          gcongr
          exact hK _ (norm_nonneg _)
      _ = ENNReal.ofReal K * ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * a) + 1) * ‖𝓕 (G j) ξ‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal K * (W * (1 + B)) := by
          gcongr
          exact (hw (G j) (hGc j) (hGcs j) (hGs j)).trans (by gcongr; exact hQ j)
  -- the phase as a frame sum, and joint continuity of its derivatives
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : Rot → R3 → ℂ,
      Φ = fun U => cauchyPhase (rotFrameZ U) (gsOne ψ N U P) := ⟨_, rfl⟩
  have hΦe : ∀ U, Φ U = cauchyPhase (rotFrameZ U) (fun y => ∑ j, rotFrameZ U j * G j y) :=
    fun U => by rw [hΦdef]; dsimp only; rw [gsOne_eq_sum hN0 (ψ : R3 → ℂ) U hA]
  have hpdc : ∀ i, Continuous fun p : Rot × R3 => pd i (Φ p.1) p.2 := fun i => by
    have e : (fun p : Rot × R3 => pd i (Φ p.1) p.2) = fun p => ∑ j, rotFrameZ p.1 j *
        cauchyPhase (rotFrameZ p.1) (pd i (G j)) p.2 := by
      funext p
      rw [hΦe, UnboundedMagneticQPhaseAvg3D.pd_cauchyPhase_frameSum hG hGs p.1 i p.2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pd_cauchyPhase (isUnitCR_rotFrameZ p.1) (hG j) (hGcs j) i]
    rw [e]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_rotFrameZ j).comp continuous_fst).mul
        (UnboundedMagneticQPhaseAvg3D.continuous_cauchyPhase_rot
          (UnboundedMagneticQPhaseAvg3D.continuous_pd (hG j) i)
          (UnboundedMagneticQPhaseAvg3D.pd_eq_zero_of_radius (hGs j) i))
  have hfc : Continuous fun p : Rot × R3 => fderiv ℝ (Φ p.1) p.2 := by
    refine continuous_clm_apply.2 fun v => ?_
    simp only [fderiv_apply_eq_sum_pd]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hpdc i)
  set ν : Measure R3 := volume.restrict (closedBall (0 : R3) Rχ) with hν
  have hZe : ∀ U, habZ ψ N U P Rχ =
      ((∫⁻ x, ‖fderiv ℝ (Φ U) x‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))).toReal := fun U => by
    have hcU : Continuous fun x => fderiv ℝ (Φ U) x := hfc.comp (Continuous.prodMk_right U)
    have e : habZ ψ N U P Rχ = (eLpNorm (fun x => ‖fderiv ℝ (Φ U) x‖) 2 ν).toReal := by
      rw [habZ, hΦdef]
    rw [e, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hcU.norm.aestronglyMeasurable]
    simp only [eNorm_norm, ENNReal.toReal_ofNat]
  have hmeasZ : Measurable fun U => habZ ψ N U P Rχ := by
    simp only [hZe]
    exact ((hfc.measurable.eNorm.pow_const _).lintegral_prod_right'.pow_const _).ennreal_toReal
  refine ⟨hmeasZ, ?_⟩
  -- per frame: `Z² ≤ 3 Σᵢ ∫_B |∂ᵢ Φ|²`
  have hmi : ∀ i, Measurable fun U : Rot => ∫⁻ x, ‖pd i (Φ U) x‖ₑ ^ 2 ∂ν := fun i =>
    ((hpdc i).measurable.eNorm.pow_const 2).lintegral_prod_right'
  have hZ2 : ∀ U, ENNReal.ofReal (habZ ψ N U P Rχ ^ 2) ≤
      3 * ∑ i, ∫⁻ x, ‖pd i (Φ U) x‖ₑ ^ 2 ∂ν := fun U => by
    have hcU : Continuous fun x => fderiv ℝ (Φ U) x := hfc.comp (Continuous.prodMk_right U)
    have e : habZ ψ N U P Rχ = (eLpNorm (fun x => ‖fderiv ℝ (Φ U) x‖) 2 ν).toReal := by
      rw [habZ, hΦdef]
    rw [e, ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    refine (pow_le_pow_left₀ (zero_le) ENNReal.ofReal_toReal_le 2).trans ?_
    rw [HabermanAveragedBourgain3D.eLpNorm_two_pow_gen hcU.norm.aestronglyMeasurable]
    simp only [eNorm_norm]
    have hai : ∀ i, AEMeasurable (fun x => ‖pd i (Φ U) x‖ₑ ^ 2) ν := fun i =>
      (((hpdc i).comp (Continuous.prodMk_right U)).measurable.eNorm.pow_const 2).aemeasurable
    rw [← lintegral_finsetSum' _ fun i _ => hai i, ← lintegral_const_mul' _ _ (by simp)]
    exact lintegral_mono fun x => enorm_fderiv_sq_le (Φ U) x
  calc ∫⁻ U, ENNReal.ofReal (habZ ψ N U P Rχ ^ 2) ∂rotRho
      ≤ ∫⁻ U, 3 * ∑ i, ∫⁻ x, ‖pd i (Φ U) x‖ₑ ^ 2 ∂ν ∂rotRho := lintegral_mono hZ2
    _ = 3 * ∑ i, ∫⁻ U, ∫⁻ x, ‖pd i (Φ U) x‖ₑ ^ 2 ∂ν ∂rotRho := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmi i),
          lintegral_finsetSum _ fun i _ => hmi i]
    _ ≤ T := by
        refine mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => ?_)
        simp only [hΦe, hν]
        refine (lintegral_pd_frameSum_ball_le hG hGs i hRχ).trans ?_
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => hF j)

/-- The frames where `Z` of either potential exceeds `L`. -/
def zBad (ψ : R3 → ℂ) (N Rχ L : ℝ) (P₁ P₂ : MagPot) : Set Rot :=
  {U | L < habZ ψ N U P₁ Rχ ∨ L < habZ ψ N U P₂ Rχ}

/-- (c2) **Frame average of `Z²` and the bad set**, for the class at any radius `R`. -/
theorem habZ_avg_le_R (R ε₀ s t M : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) {Rχ : ℝ} (hRχ : 1 ≤ Rχ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P₁ P₂ : MagPot,
      UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P₁ →
      UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P₂ →
      (∀ j, Measurable (P₁.A j)) → (∀ j x, R < ‖x‖ → P₁.A j x = 0) →
      (∀ j, Measurable (P₂.A j)) → (∀ j x, R < ‖x‖ → P₂.A j x = 0) →
      ∀ N : ℝ, 1 ≤ N →
        (∀ i : Fin 2, Measurable (fun U => habZ ψ N U (![P₁, P₂] i) Rχ) ∧
          ∫⁻ U, ENNReal.ofReal (habZ ψ N U (![P₁, P₂] i) Rχ ^ 2) ∂rotRho ≤ ENNReal.ofReal C) ∧
        ∀ L : ℝ, 0 < L → MeasurableSet (zBad ψ N Rχ L P₁ P₂) ∧
          rotRho (zBad ψ N Rχ L P₁ P₂) ≤ ENNReal.ofReal (C * L ^ (-(2 : ℝ))) := by
  obtain ⟨T, hT, H⟩ := habZ_avg_le_one R ε₀ s t M hs hs1 ψ hψ1 hψs hRχ
  refine ⟨2 * T.toReal, by positivity, fun P₁ P₂ hP₁ hP₂ hm₁ hs₁ hm₂ hs₂ N hN => ?_⟩
  obtain ⟨hZm₁, hZi₁⟩ := H P₁ hP₁ hm₁ hs₁ N hN
  obtain ⟨hZm₂, hZi₂⟩ := H P₂ hP₂ hm₂ hs₂ N hN
  have hTle : T ≤ ENNReal.ofReal (2 * T.toReal) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hT]
    exact le_mul_of_one_le_left (zero_le) (by norm_num)
  refine ⟨fun i => ?_, fun L hL => ?_⟩
  · fin_cases i
    · exact ⟨hZm₁, hZi₁.trans hTle⟩
    · exact ⟨hZm₂, hZi₂.trans hTle⟩
  have hL2 : 0 < L ^ 2 := by positivity
  refine ⟨(measurableSet_lt measurable_const hZm₁).union (measurableSet_lt measurable_const hZm₂),
    ?_⟩
  have hcheb : ∀ f : Rot → ℝ, Measurable f →
      ∫⁻ U, ENNReal.ofReal (f U ^ 2) ∂rotRho ≤ T →
      rotRho {U | L < f U} ≤ T / ENNReal.ofReal (L ^ 2) := fun f hf hi => by
    have hsub : {U | L < f U} ⊆ {U | ENNReal.ofReal (L ^ 2) ≤ ENNReal.ofReal (f U ^ 2)} :=
      fun U hU => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hL.le (le_of_lt hU) 2)
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div (μ := rotRho)
      ((hf.pow_const 2).ennreal_ofReal.aemeasurable) (ENNReal.ofReal_pos.2 hL2).ne'
      ENNReal.ofReal_ne_top).trans ?_)
    gcongr
  calc rotRho (zBad ψ N Rχ L P₁ P₂)
      ≤ rotRho {U | L < habZ ψ N U P₁ Rχ} + rotRho {U | L < habZ ψ N U P₂ Rχ} :=
        measure_union_le (μ := rotRho) {U | L < habZ ψ N U P₁ Rχ} {U | L < habZ ψ N U P₂ Rχ}
    _ ≤ T / ENNReal.ofReal (L ^ 2) + T / ENNReal.ofReal (L ^ 2) :=
        add_le_add (hcheb _ hZm₁ hZi₁) (hcheb _ hZm₂ hZi₂)
    _ = ENNReal.ofReal (2 * T.toReal * L ^ (-(2 : ℝ))) := by
        rw [← two_mul, ← ENNReal.ofReal_toReal hT, ← ENNReal.ofReal_div_of_pos hL2,
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), Real.rpow_neg hL.le,
          div_eq_mul_inv, mul_assoc, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        norm_cast

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
