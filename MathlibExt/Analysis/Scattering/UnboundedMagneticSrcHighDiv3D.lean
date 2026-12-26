/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQPair3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeKernel3D

/-!
# The high part `τ A_{>N}` of the source in divergence form (assembly rung A2-3c-1)

Rung A2-3c of `haberman-mag-stab-3d/a2/HANDOFF_A2.md`. Wording: Theorem A is **possibly new**;
this file is bookkeeping for one term of the source, it does not prove the theorem.

A dyadic piece `P_c A = mcut lpPhiS c A` (symbol `φ(ξ/c)`, `φ` the gauge annulus bump) is a
divergence: `P_c A = Σⱼ ∂ⱼ hⱼ`, `hⱼ = hPiece c A j` with symbol `c⁻¹ lpSym j (ξ/c)` (so `hⱼ` costs
`c⁻¹`). Localised by a cutoff `ψ`, the pairing of `ψ P_c A` against an amplitude is a Lemma aq
pairing with data `g₀ = −Σⱼ ∂ⱼψ hⱼ`, `g = ψ h` (`tri_piece_eq_qPair`), which is what
`habAqGood` bounds.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

open MeasureTheory LineDeriv Real
open scoped SchwartzMap ENNReal ComplexConjugate FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D

/-- The annulus symbol as `Σᵢ mDer eᵢ (lpSym i)` (`= φ`, `lpPhiS_apply`). -/
def lpPhiS : 𝓢(R3, ℂ) := ∑ i, mDer (habE i) (lpSym i)

theorem lpPhiS_apply (η : R3) : lpPhiS η = (lpPhi η : ℂ) := by
  simp only [lpPhiS, sum_apply, mDer_apply]
  rcases eq_or_ne η 0 with rfl | hη
  · simp [lpPhi_eq_zero (by simp : ‖(0 : R3)‖ ≤ 1 / 2)]
  have hn : (‖η‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hη)
  have hsq : ‖η‖ ^ 2 = ∑ i, η i ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [sq_abs]
  have hin : ∀ i, (inner ℝ η (habE i) : ℝ) = η i := fun i => by
    simp [habE, EuclideanSpace.inner_single_right]
  simp only [hin]
  change ∑ i, (2 * π * Complex.I) * (η i : ℂ) *
    ((2 * π * Complex.I)⁻¹ * ((η i / ‖η‖ ^ 2 * lpPhi η : ℝ) : ℂ)) = _
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : ∀ i, (2 * π * Complex.I) * (η i : ℂ) *
      ((2 * π * Complex.I)⁻¹ * ((η i / ‖η‖ ^ 2 * lpPhi η : ℝ) : ℂ)) =
      ((η i ^ 2 / ‖η‖ ^ 2 * lpPhi η : ℝ) : ℂ) := fun i => by
    field_simp; push_cast; ring
  simp only [this]
  rw [← Complex.ofReal_sum, ← Finset.sum_mul, ← Finset.sum_div, ← hsq, div_self hn, one_mul]

/-- The divergence potential of a dyadic piece: `𝓕 hⱼ = c⁻¹ lpSym j (ξ/c) Â`. -/
def hPiece (c : ℝ) (A : R3 → ℂ) (j : Fin 3) : R3 → ℂ :=
  mcut (lpSym j) c (fun y => (c : ℂ)⁻¹ * A y)

/-- `aqW_ibp_amp` with a different symbol `mᵢ` in each component. -/
theorem aqW_ibp_amp' {cq : ℝ} (hcq : 0 < cq) (mq : Fin 3 → 𝓢(R3, ℂ)) (f0 : R3 → ℂ)
    {g : Fin 3 → R3 → ℂ} (hg : ∀ i, Integrable (g i)) {b : R3 → ℂ} (hbd : Differentiable ℝ b)
    {B B' : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) (hB' : ∀ x, ‖fderiv ℝ b x‖ ≤ B') {S : Set R3}
    (hS : MeasurableSet S) (v : 𝓢(R3, ℂ)) :
    aqW f0 (fun i => mcut (mq i) cq (g i)) b (fun i x => fderiv ℝ b x (habE i)) (vCut S v)
      (vCutD S v) =
      tri f0 b (vCut S v) + ∑ i, tri (mcutD (mq i) cq (g i) i) b (vCut S v) := by
  have hbt : MemLp b ⊤ volume :=
    memLp_top_of_bound hbd.continuous.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hdbt : ∀ i, MemLp (fun x => fderiv ℝ b x (habE i)) ⊤ volume := fun i =>
    memLp_top_of_bound (measurable_fderiv_apply_const ℝ b (habE i)).aestronglyMeasurable
      B' (Filter.Eventually.of_forall fun x => by
        refine ((fderiv ℝ b x).le_opNorm _).trans ?_
        rw [norm_habE, mul_one]; exact hB' x)
  refine aqW_ibp (fun i => integrable_mcut hcq (mq i) (hg i))
    (fun i => integrable_fourierInv_dMul_piece _ hcq (mq i) (hg i)) hbt hdbt (fun i ξ => ?_) hS v
  exact fourier_deriv_mul_gen (integrable_piece hcq (mq i) (hg i))
    (moment_piece hcq (mq i) (hg i)) (integrable_mcut hcq (mq i) (hg i))
    (fun e => integrable_fourierInv_dMul_piece e hcq (mq i) (hg i)) hbd hB hB' (habE i) ξ

theorem fourier_const_mul' (a : ℂ) (A : R3 → ℂ) :
    𝓕 (fun y => a * A y) = fun ξ => a * 𝓕 A ξ := by
  funext ξ
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Circle.smul_def, smul_eq_mul]; ring

theorem mcut_const_mul (m : 𝓢(R3, ℂ)) (c : ℝ) (a : ℂ) (A : R3 → ℂ) :
    mcut m c (fun y => a * A y) = fun x => a * mcut m c A x := by
  unfold mcut
  rw [fourier_const_mul', ← UnboundedMagneticAqPieces3D.fourierInv_const_mul]
  congr 1; funext ξ; ring

theorem mcut_sum (m : Fin 3 → 𝓢(R3, ℂ)) {c : ℝ} (hc : 0 < c) {A : R3 → ℂ} (hA : Integrable A)
    (x : R3) : mcut (∑ i, m i) c A x = ∑ i, mcut (m i) c A x := by
  unfold mcut
  simp_rw [Real.fourierInv_eq]
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Integrable (fun v : R3 =>
      𝐞 (inner ℝ v x) • ((m i) (c⁻¹ • v) * 𝓕 A v)) := fun i _ => by
    have h := (Real.fourierIntegral_convergent_iff (-x)).2 (integrable_piece hc (m i) hA)
    simpa [inner_neg_right] using h
  rw [← integral_finsetSum _ hi]
  congr 1; funext v
  simp only [sum_apply, Finset.sum_mul, Finset.smul_sum]

/-- **Divergence identity.** `Σⱼ ∂ⱼ hⱼ = P_c A`, i.e.
`Σⱼ mcutD (lpSym j) c (c⁻¹A) j = mcut lpPhiS c A`. -/
theorem sum_mcutD_hPiece {c : ℝ} (hc : 0 < c) {A : R3 → ℂ} (hA : Integrable A) (x : R3) :
    ∑ j, mcutD (lpSym j) c (fun y => (c : ℂ)⁻¹ * A y) j x = mcut lpPhiS c A x := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  simp only [mcutD_eq hc, mcut_const_mul, Pi.smul_apply, smul_eq_mul]
  rw [lpPhiS, mcut_sum _ hc hA]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem integrable_mul_bdd' {h k : R3 → ℂ} (hh : Integrable h) (hk : AEStronglyMeasurable k volume)
    {C : ℝ} (hC : ∀ x, ‖k x‖ ≤ C) : Integrable fun x => h x * k x :=
  hh.mul_bdd hk (Filter.Eventually.of_forall hC)

/-- **The localized dyadic piece as a Lemma aq pairing.** For a Schwartz cutoff `ψ` and a `C¹`
amplitude `b` with `b, ∇b` bounded: `∫ (P_c A) ψ b v̄ = qPair g₀ g b v` with
`g₀ = −Σⱼ ∂ⱼψ hⱼ`, `gⱼ = ψ hⱼ`, `hⱼ = hPiece c A j`. -/
theorem tri_piece_eq_qPair {c : ℝ} (hc : 0 < c) {A : R3 → ℂ} (hA : Integrable A) (ψ : 𝓢(R3, ℂ))
    {b : R3 → ℂ} (hbd : Differentiable ℝ b) {B B' : ℝ} (hB : ∀ x, ‖b x‖ ≤ B)
    (hB' : ∀ x, ‖fderiv ℝ b x‖ ≤ B') (v : 𝓢(R3, ℂ)) :
    tri (fun x => ψ x * mcut lpPhiS c A x) b v =
      qPair (fun x => -∑ j, pd j ψ x * hPiece c A j x) (fun j x => ψ x * hPiece c A j x) b v := by
  set h := hPiece c A
  set g : Fin 3 → R3 → ℂ := fun _ y => (c : ℂ)⁻¹ * A y
  have hg : ∀ i, Integrable (g i) := fun _ => hA.const_mul _
  have hh : ∀ j, Integrable (h j) := fun j => integrable_mcut hc (lpSym j) (hg j)
  -- bounds
  obtain ⟨Cψ, hCψ⟩ : ∃ C, ∀ x, ‖ψ x‖ ≤ C := ⟨_, fun x => ψ.norm_le_seminorm ℝ x⟩
  obtain ⟨Cψ', hCψ'⟩ : ∃ C, ∀ x, ‖fderiv ℝ ψ x‖ ≤ C := ⟨SchwartzMap.seminorm ℝ 0 1 ψ, fun x => by
    simpa using ψ.le_seminorm ℝ 0 1 x⟩
  obtain ⟨Cv, hCv⟩ : ∃ C, ∀ x, ‖v x‖ ≤ C := ⟨_, fun x => v.norm_le_seminorm ℝ x⟩
  have hβd : Differentiable ℝ (fun x => ψ x * b x) := ψ.differentiable.mul hbd
  have hβB : ∀ x, ‖ψ x * b x‖ ≤ Cψ * B := fun x => by
    rw [norm_mul]; exact mul_le_mul (hCψ x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hCψ x))
  have hβB' : ∀ x, ‖fderiv ℝ (fun x => ψ x * b x) x‖ ≤ Cψ * B' + B * Cψ' := fun x => by
    rw [fderiv_fun_mul (ψ.differentiableAt) (hbd x)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul (hCψ x) (hB' x) (norm_nonneg _) ((norm_nonneg _).trans (hCψ x))
    · rw [norm_smul]
      exact mul_le_mul (hB x) (hCψ' x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))
  have key := aqW_ibp_amp' hc lpSym 0 hg hβd hβB hβB' MeasurableSet.univ v
  have hvd : vCutD Set.univ v = fun j => ⇑(∂_{habE j} v : 𝓢(R3, ℂ)) :=
    funext fun j => by simp only [vCutD, vCut_univ]
  rw [vCut_univ, hvd] at key
  have htri0 : ∀ β w : R3 → ℂ, tri 0 β w = 0 := fun β w => by simp [tri]
  rw [htri0, zero_add] at key
  -- integrability helpers
  have hmD : ∀ j, Integrable (mcutD (lpSym j) c (g j) j) := fun j =>
    integrable_fourierInv_dMul_piece _ hc (lpSym j) (hg j)
  have hbm : Continuous b := hbd.continuous
  have hI : ∀ {f k : R3 → ℂ}, Integrable f → Continuous k → (∀ x, ‖k x‖ ≤ Cψ * B * Cv) →
      Integrable fun x => f x * k x := fun hf hk hkb => integrable_mul_bdd' hf
        hk.aestronglyMeasurable hkb
  -- step 1: the left side is Σⱼ tri (mcutD) (ψ b) v
  have step1 : tri (fun x => ψ x * mcut lpPhiS c A x) b v =
      ∑ j, tri (mcutD (lpSym j) c (g j) j) (fun x => ψ x * b x) v := by
    have hk : ∀ x, ‖ψ x * b x * conj (v x)‖ ≤ Cψ * B * Cv := fun x => by
      rw [norm_mul (ψ x * b x), Complex.norm_conj]
      exact mul_le_mul (hβB x) (hCv x) (norm_nonneg _) ((norm_nonneg _).trans (hβB x))
    have hkc : Continuous fun x => ψ x * b x * conj (v x) :=
      (ψ.continuous.mul hbm).mul (Complex.continuous_conj.comp v.continuous)
    simp only [tri]
    rw [← integral_finsetSum _ fun j _ => ((hI (hmD j) hkc hk).congr
      (Filter.Eventually.of_forall fun x => by ring))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [← sum_mcutD_hPiece hc hA x, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [g]; ring
  rw [step1, ← key]
  -- step 2: expand both sides componentwise
  have hfd : ∀ (f : R3 → ℂ) (j : Fin 3), Measurable fun x => fderiv ℝ f x (habE j) :=
    fun f j => measurable_fderiv_apply_const ℝ f (habE j)
  have hpdb : ∀ x j, ‖pd j b x‖ ≤ B' := fun x j => by
    simp only [pd]; refine ((fderiv ℝ b x).le_opNorm _).trans ?_
    rw [show EuclideanSpace.single j (1 : ℝ) = habE j from rfl, norm_habE, mul_one]; exact hB' x
  have hpdψ : ∀ x j, ‖pd j ψ x‖ ≤ Cψ' := fun x j => by
    simp only [pd]; refine ((fderiv ℝ ψ x).le_opNorm _).trans ?_
    rw [show EuclideanSpace.single j (1 : ℝ) = habE j from rfl, norm_habE, mul_one]; exact hCψ' x
  obtain ⟨Cv', hCv'⟩ : ∃ C, ∀ x j, ‖(∂_{habE j} v : 𝓢(R3, ℂ)) x‖ ≤ C :=
    ⟨∑ j, SchwartzMap.seminorm ℝ 0 0 (∂_{habE j} v), fun x j =>
      ((∂_{habE j} v).norm_le_seminorm ℝ x).trans
        (Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℝ 0 0 (∂_{habE j} v))
          (fun _ _ => apply_nonneg _ _) (Finset.mem_univ j))⟩
  have hmv : Measurable fun x => conj (v x) :=
    (Complex.continuous_conj.comp v.continuous).measurable
  have hmv' : ∀ j, Measurable fun x => conj ((∂_{habE j} v : 𝓢(R3, ℂ)) x) := fun j =>
    (Complex.continuous_conj.comp (∂_{habE j} v).continuous).measurable
  have hI : ∀ (j : Fin 3) {k : R3 → ℂ}, Measurable k → (∃ C, ∀ x, ‖k x‖ ≤ C) →
      Integrable fun x => h j x * k x := fun j k hk ⟨C, hC⟩ =>
    integrable_mul_bdd' (hh j) hk.aestronglyMeasurable hC
  have hdβ : ∀ x j, fderiv ℝ (fun x => ψ x * b x) x (habE j) = ψ x * pd j b x + b x * pd j ψ x :=
    fun x j => by
      rw [fderiv_fun_mul (ψ.differentiableAt) (hbd x)]
      simp only [add_apply, smul_apply, smul_eq_mul, pd]
      rfl
  have hper : ∀ j, tri (mcut (lpSym j) c (g j)) (fun x => fderiv ℝ (fun x => ψ x * b x) x (habE j))
      v + tri (mcut (lpSym j) c (g j)) (fun x => ψ x * b x) ⇑(∂_{habE j} v : 𝓢(R3, ℂ)) =
      (∫ x, pd j ψ x * h j x * b x * conj (v x)) +
        ∫ x, ψ x * h j x * pd j (fun y => b y * conj (v y)) x := by
    intro j
    have I1 := hI j (k := fun x => fderiv ℝ (fun x => ψ x * b x) x (habE j) * conj (v x))
      ((hfd _ j).mul hmv) ⟨(Cψ * B' + B * Cψ') * Cv, fun x => by
        rw [norm_mul, Complex.norm_conj]
        refine mul_le_mul (((fderiv ℝ _ x).le_opNorm _).trans ?_) (hCv x) (norm_nonneg _)
          ((norm_nonneg _).trans (hβB' x))
        rw [norm_habE, mul_one]; exact hβB' x⟩
    have I2 := hI j (k := fun x => ψ x * b x * conj ((∂_{habE j} v : 𝓢(R3, ℂ)) x))
      ((ψ.continuous.mul hbm).measurable.mul (hmv' j)) ⟨Cψ * B * Cv', fun x => by
        rw [norm_mul (ψ x * b x), Complex.norm_conj]
        exact mul_le_mul (hβB x) (hCv' x j) (norm_nonneg _) ((norm_nonneg _).trans (hβB x))⟩
    have I3 := hI j (k := fun x => pd j ψ x * b x * conj (v x))
      (((hfd ψ j).mul hbm.measurable).mul hmv) ⟨Cψ' * B * Cv, fun x => by
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul (mul_le_mul (hpdψ x j) (hB x) (norm_nonneg _)
          ((norm_nonneg _).trans (hpdψ x j))) (hCv x) (norm_nonneg _)
          (mul_nonneg ((norm_nonneg _).trans (hpdψ x j)) ((norm_nonneg _).trans (hB x)))⟩
    have I4 := hI j (k := fun x => ψ x * pd j (fun y => b y * conj (v y)) x)
      (ψ.continuous.measurable.mul (hfd _ j)) ⟨Cψ * (B' * Cv + B * Cv'), fun x => by
        rw [norm_mul, pd_bmul_conj j hbd v x]
        refine mul_le_mul (hCψ x) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
          ((norm_nonneg _).trans (hCψ x))
        · rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (hpdb x j) (hCv x) (norm_nonneg _) ((norm_nonneg _).trans (hpdb x j))
        · rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (hB x) (hCv' x j) (norm_nonneg _) ((norm_nonneg _).trans (hB x))⟩
    simp only [tri]
    rw [← integral_add
        (I1.congr (Filter.Eventually.of_forall fun x => by simp only [h, hPiece]; ring))
        (I2.congr (Filter.Eventually.of_forall fun x => by simp only [h, hPiece]; ring)),
      ← integral_add (I3.congr (Filter.Eventually.of_forall fun x => by ring))
        (I4.congr (Filter.Eventually.of_forall fun x => by ring))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hdβ, pd_bmul_conj j hbd v x, h, hPiece]
    ring
  have hG0 : ∫ x, (-∑ j, pd j ψ x * h j x) * b x * conj (v x) =
      -∑ j, ∫ x, pd j ψ x * h j x * b x * conj (v x) := by
    rw [← integral_finsetSum _ fun j _ => (hI j (k := fun x => pd j ψ x * b x * conj (v x))
      (((hfd ψ j).mul hbm.measurable).mul hmv) ⟨Cψ' * B * Cv, fun x => by
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul (mul_le_mul (hpdψ x j) (hB x) (norm_nonneg _)
          ((norm_nonneg _).trans (hpdψ x j))) (hCv x) (norm_nonneg _)
          (mul_nonneg ((norm_nonneg _).trans (hpdψ x j)) ((norm_nonneg _).trans (hB x)))⟩).congr
        (Filter.Eventually.of_forall fun x => by ring), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_mul, neg_mul]
  simp only [aqW, htri0, zero_sub, qPair]
  rw [hG0, Finset.sum_congr rfl fun j _ => hper j, Finset.sum_add_distrib]
  simp only [mul_assoc]
  ring


end MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
