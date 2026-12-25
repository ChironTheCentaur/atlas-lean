/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzCGOWeakBox3D
public import MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D

/-!
# Weak derivatives of the torus CGO wave on the box (3D)

Rung R1a of the k-explicit Helmholtz stability line (plan: `helmholtz-incr-stab-3d/PLAN.md` §5).

`HelmholtzCGOWeakBox3D` shows that Hähner's periodic CGO wave
`w(x) = e^{iζ·x} (1 + e^{iπ⟨b₂,x⟩/L} r(Q_L⁻¹ x))` is a distributional Helmholtz solution on the
box `Q_L(b)`, with `w` only in `L²`. This file gives `w` **weak first derivatives in `L²(Q_L(b))`**,
so `w ∈ H¹(Q_L(b))`, with an explicit size.

* `integral_halfPhase_comp_mul_fderiv`: if `D, r ∈ L²(𝕋³)` have Fourier coefficients
  `D̂_n = i ν_L(n)ⱼ r̂_n`, then `x ↦ e^{iπ⟨b₂,x⟩/L} D(Q_L⁻¹ x)` is the weak derivative in the
  direction `b j` of `x ↦ e^{iπ⟨b₂,x⟩/L} r(Q_L⁻¹ x)`, tested against every `C¹` function supported
  in the box. Proof: integrate each Hähner mode by parts on `ℝ³` and pass to the `ℓ²` limit by
  Parseval (`integral_mul_eq_of_fourierCoeff`).
* `cgoWaveR_weakDeriv`: the weak derivative of the CGO wave in the direction `b j` is
  `cgoWaveRDeriv = i (ζ · b j) w + e^{iζ·x} e^{iπ⟨b₂,x⟩/L} D(Q_L⁻¹ x)`.
* `memLp_cgoWaveRDeriv`: this derivative is in `L²(Q_L(b))`.
* `cgoGradField`, `cgoWaveR_hasWeakDeriv_box`: for the Neumann remainder `r = cgoRemainderG`, the
  field `D` exists, is given by the gradient multiplier of `HelmholtzCGOGradient3D` applied to
  `f₀ = M_{k²η} r + source` (`r = G_{ζ,b} f₀`), and
  `‖D‖₂ ≤ √(gradMult L k β c) (k² ‖η‖ ‖r‖₂ + ‖source‖₂)`: polynomial in `k`, no `k⁻¹`.

Directions are those of the box frame `b`; since `b` is an orthonormal basis, the three weak
derivatives `∂_{b j} w` determine the weak gradient.

## Not proved here

The gradient (`H¹`) form of the equation, `∫ ∇w·∇φ = ∫ (k² + q) w φ` (R1d), the extension to
`H¹₀` tests by density, and any trace of `w`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D

/-! ### Section 1: directional derivatives of exponentials of linear maps -/

section Exp

theorem hasFDerivAt_cexp_clm' (M : R3 →L[ℝ] ℂ) (x : R3) :
    HasFDerivAt (fun y => Complex.exp (M y)) (Complex.exp (M x) • M) x :=
  M.hasFDerivAt.cexp

theorem contDiff_cexp_clm (M : R3 →L[ℝ] ℂ) : ContDiff ℝ 1 (fun y => Complex.exp (M y)) :=
  Complex.contDiff_exp.comp M.contDiff

theorem fderiv_cexp_clm_apply (M : R3 →L[ℝ] ℂ) (x v : R3) :
    fderiv ℝ (fun y => Complex.exp (M y)) x v = M v * Complex.exp (M x) := by
  rw [(hasFDerivAt_cexp_clm' M x).fderiv, smul_apply, smul_eq_mul, mul_comm]

/-- The linear phase of the Hähner mode `φ_n`. -/
def shiftedModeLin (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) :
    R3 →L[ℝ] ℂ :=
  ∑ j : Fin 3, (Complex.I * (shiftedFreq L n j : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ (b j)))

theorem shiftedModeLin_apply (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ)
    (x : R3) :
    shiftedModeLin b L n x = Complex.I * ∑ j : Fin 3, ((shiftedFreq L n j * ⟪b j, x⟫ : ℝ) : ℂ) := by
  simp only [shiftedModeLin, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem shiftedModeLin_basis (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ)
    (j : Fin 3) : shiftedModeLin b L n (b j) = Complex.I * (shiftedFreq L n j : ℂ) := by
  rw [shiftedModeLin_apply]
  have hinner : ∀ m : Fin 3, ⟪b m, b j⟫ = if m = j then 1 else 0 := fun m =>
    (orthonormal_iff_ite.mp b.orthonormal) m j
  simp_rw [hinner, mul_ite, mul_one, mul_zero, apply_ite Complex.ofReal, Complex.ofReal_zero,
    Finset.sum_ite_eq', Finset.mem_univ]
  simp only [ite_true]

theorem shiftedMode_eq_cexp (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) :
    shiftedMode b L n = fun y => Complex.exp (shiftedModeLin b L n y) := by
  funext y; simp [shiftedMode, shiftedModeLin_apply]

/-- The linear phase `x ↦ i ζ · x` of the complex plane wave. -/
def planeWaveLin (ζ : ComplexVec3) : R3 →L[ℝ] ℂ := Complex.I • evalRCLM ζ

theorem cgoPlaneWave_eq_cexp (ζ : ComplexVec3) :
    cgoPlaneWave ζ = fun y => Complex.exp (planeWaveLin ζ y) := by
  funext y; simp [cgoPlaneWave, planeWaveLin]

theorem fderiv_cgoPlaneWave_apply (ζ : ComplexVec3) (x v : R3) :
    fderiv ℝ (cgoPlaneWave ζ) x v = Complex.I * evalR ζ v * cgoPlaneWave ζ x := by
  rw [cgoPlaneWave_eq_cexp, fderiv_cexp_clm_apply]
  simp [planeWaveLin]

theorem fderiv_shiftedMode_apply (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ)
    (j : Fin 3) (x : R3) :
    fderiv ℝ (shiftedMode b L n) x (b j) =
      Complex.I * (shiftedFreq L n j : ℂ) * shiftedMode b L n x := by
  rw [shiftedMode_eq_cexp, fderiv_cexp_clm_apply, shiftedModeLin_basis]

theorem contDiff_one_cgoPlaneWave (ζ : ComplexVec3) : ContDiff ℝ 1 (cgoPlaneWave ζ) := by
  rw [cgoPlaneWave_eq_cexp]; exact contDiff_cexp_clm _

theorem contDiff_one_shiftedMode (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) :
    ContDiff ℝ 1 (shiftedMode b L n) := by
  rw [shiftedMode_eq_cexp]; exact contDiff_cexp_clm _

end Exp

/-! ### Section 2: first-order integration by parts against an exponential eigenfunction -/

section IBP1

theorem continuous_fderiv_apply' {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) (v : R3) :
    Continuous (fun x => fderiv ℝ φ x v) :=
  (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- **First-order integration by parts against a directional eigenfunction:** if
`∂_v E = c E` then `∫ E ∂_v φ = -c ∫ E φ` for every compactly supported `C¹` test function. -/
theorem integral_mul_fderiv_of_eig {E φ : R3 → ℂ} (hE : ContDiff ℝ 1 E) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (v : R3) (c : ℂ) (hEv : ∀ x, fderiv ℝ E x v = c * E x) :
    ∫ x, E x * fderiv ℝ φ x v = -c * ∫ x, E x * φ x := by
  have hdφ := continuous_fderiv_apply' hφ v
  have hdφc : HasCompactSupport (fun x => fderiv ℝ φ x v) := hφc.fderiv_apply (𝕜 := ℝ) v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := E) (g := φ)
    (by
      simp_rw [hEv]
      exact ((continuous_const.mul hE.continuous).mul hφ.continuous).integrable_of_hasCompactSupport
        hφc.mul_left)
    ((hE.continuous.mul hdφ).integrable_of_hasCompactSupport hdφc.mul_left)
    ((hE.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ => (hE.differentiable (by norm_num)) x)
    (fun x _ => (hφ.differentiable (by norm_num)) x)
  rw [h, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hEv]; ring

end IBP1

/-! ### Section 3: Parseval transfer for a general Fourier multiplier relation -/

section Parseval

/-- **Parseval transfer:** if `A, K ∈ L²(𝕋³)` and `r, D ∈ L²(𝕋³)` satisfy
`(∫ e_n A) r̂_n = (∫ e_n K) D̂_n` for every mode `n`, then `∫ A r = ∫ K D`. -/
theorem integral_mul_eq_of_fourierCoeff {A K : UnitAddTorus (Fin 3) → ℂ}
    (hA : MemLp A 2 torusMeasure3) (hK : MemLp K 2 torusMeasure3) {r D : L2Torus3}
    (hcoef : ∀ n, (∫ τ, UnitAddTorus.mFourier n τ * A τ ∂torusMeasure3) *
        UnitAddTorus.mFourierCoeff (r : UnitAddTorus (Fin 3) → ℂ) n =
      (∫ τ, UnitAddTorus.mFourier n τ * K τ ∂torusMeasure3) *
        UnitAddTorus.mFourierCoeff (D : UnitAddTorus (Fin 3) → ℂ) n) :
    ∫ τ, A τ * r τ ∂torusMeasure3 = ∫ τ, K τ * D τ ∂torusMeasure3 := by
  set A2 : L2Torus3 := hA.star.toLp (star A)
  set K2 : L2Torus3 := hK.star.toLp (star K)
  have hA2 : ∀ᵐ τ ∂torusMeasure3, A2 τ = conj (A τ) := hA.star.coeFn_toLp
  have hK2 : ∀ᵐ τ ∂torusMeasure3, K2 τ = conj (K τ) := hK.star.coeFn_toLp
  have hcoefc : ∀ (F : UnitAddTorus (Fin 3) → ℂ) (F2 : L2Torus3),
      (∀ᵐ τ ∂torusMeasure3, F2 τ = conj (F τ)) → ∀ n,
      conj (UnitAddTorus.mFourierCoeff (F2 : UnitAddTorus (Fin 3) → ℂ) n) =
        ∫ τ, UnitAddTorus.mFourier n τ * F τ ∂torusMeasure3 := by
    intro F F2 hF2 n
    unfold UnitAddTorus.mFourierCoeff
    rw [← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hF2] with τ hτ
    rw [hτ, smul_eq_mul, UnitAddTorus.mFourier_neg, map_mul, Complex.conj_conj,
      Complex.conj_conj]
  have hP1 := UnitAddTorus.hasSum_prod_mFourierCoeff (d := Fin 3) A2 r
  have hP2 := UnitAddTorus.hasSum_prod_mFourierCoeff (d := Fin 3) K2 D
  have hterm : (fun n => conj (UnitAddTorus.mFourierCoeff (A2 : UnitAddTorus (Fin 3) → ℂ) n) *
      UnitAddTorus.mFourierCoeff (r : UnitAddTorus (Fin 3) → ℂ) n) =
      fun n => conj (UnitAddTorus.mFourierCoeff (K2 : UnitAddTorus (Fin 3) → ℂ) n) *
        UnitAddTorus.mFourierCoeff (D : UnitAddTorus (Fin 3) → ℂ) n := by
    funext n
    rw [hcoefc A A2 hA2 n, hcoefc K K2 hK2 n, hcoef n]
  rw [hterm] at hP1
  have huniq := hP1.unique hP2
  have hl : ∫ τ, A τ * r τ ∂torusMeasure3 = ∫ τ, conj (A2 τ) * r τ ∂torusMeasure3 := by
    refine integral_congr_ae ?_
    filter_upwards [hA2] with τ hτ
    rw [hτ, Complex.conj_conj]
  have hr : ∫ τ, K τ * D τ ∂torusMeasure3 = ∫ τ, conj (K2 τ) * D τ ∂torusMeasure3 := by
    refine integral_congr_ae ?_
    filter_upwards [hK2] with τ hτ
    rw [hτ, Complex.conj_conj]
  rw [hl, hr]
  exact huniq

end Parseval

/-! ### Section 4: weak derivative of a torus pull-back in a frame direction -/

section TorusWeakDeriv

variable {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ}

/-- An integral over `ℝ³` of a function vanishing off the box, as `L³` times a torus integral. -/
theorem integral_eq_mul_integral_torus (hL : 0 < L) {F : R3 → ℂ}
    (hF0 : ∀ x, x ∉ boxSet b L → F x = 0)
    (hFm : AEStronglyMeasurable F ((volume : Measure R3).restrict (boxSet b L))) :
    ∫ x, F x = ((L ^ 3 : ℝ) : ℂ) * ∫ τ, F (torusToBox b L τ) ∂torusMeasure3 := by
  have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
  rw [integral_torusToBox b hL hFm, ← integral_eq_setIntegral_box hF0, Complex.real_smul,
    ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul]

theorem fderiv_apply_eq_zero_of_notMem_box {φ : R3 → ℂ} (hφb : tsupport φ ⊆ boxSet b L)
    {x : R3} (hx : x ∉ boxSet b L) (v : R3) : fderiv ℝ φ x v = 0 := by
  have h : fderiv ℝ φ x = 0 := by
    by_contra hne
    exact hx (hφb (support_fderiv_subset ℝ hne))
  simp [h]

theorem eq_zero_of_notMem_box {φ : R3 → ℂ} (hφb : tsupport φ ⊆ boxSet b L) {x : R3}
    (hx : x ∉ boxSet b L) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hφb h)

/-- `x ↦ e^{iπ⟨b₂,x⟩/L} r(Q_L⁻¹ x) ψ(x)` is integrable for `r ∈ L²(𝕋³)` and `ψ` continuous,
compactly supported in the box. -/
theorem integrable_halfPhase_comp_mul (hL : 0 < L) (r : L2Torus3) {ψ : R3 → ℂ}
    (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) (hψb : tsupport ψ ⊆ boxSet b L) :
    Integrable (fun x => halfPhase b L x * r (boxToTorus b L x) * ψ x) := by
  set T := tsupport ψ
  have hT : IsCompact T := hψcs
  have : IsFiniteMeasure ((volume : Measure R3).restrict T) :=
    isFiniteMeasure_restrict.mpr hT.measure_lt_top.ne
  have hr2 : MemLp (fun x => r (boxToTorus b L x)) 2 ((volume : Measure R3).restrict T) :=
    (memLp_comp_boxToTorus hL (Lp.memLp r)).mono_measure (Measure.restrict_mono hψb le_rfl)
  obtain ⟨C, hC⟩ := hψc.bounded_above_of_compact_support hψcs
  have hint : IntegrableOn (fun x => halfPhase b L x * r (boxToTorus b L x) * ψ x) T := by
    have h2 := (hr2.integrable (by norm_num)).bdd_mul (c := C)
      (f := fun x => halfPhase b L x * ψ x)
      ((measurable_halfPhase b L).mul hψc.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_mul, norm_halfPhase, one_mul]; exact hC x)
    refine h2.congr (Eventually.of_forall fun x => ?_)
    simp only; ring
  exact hint.integrable_of_forall_notMem_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- **Weak derivative of a torus pull-back.** Let `r, D ∈ L²(𝕋³)` with Fourier coefficients
`D̂_n = i ν_L(n)ⱼ r̂_n`. Then for every `C¹` test function `φ` supported in the box `Q_L(b)`,
$$\int e^{i\pi\langle b_2,x\rangle/L}\, r(Q_L^{-1}x)\, \partial_{b_j}\varphi(x)\,dx =
  -\int e^{i\pi\langle b_2,x\rangle/L}\, D(Q_L^{-1}x)\, \varphi(x)\,dx.$$ -/
theorem integral_halfPhase_comp_mul_fderiv (hL : 0 < L) (j : Fin 3) {r D : L2Torus3}
    (hD : ∀ n, UnitAddTorus.mFourierCoeff (D : UnitAddTorus (Fin 3) → ℂ) n =
      Complex.I * (shiftedFreq L n j : ℂ) *
        UnitAddTorus.mFourierCoeff (r : UnitAddTorus (Fin 3) → ℂ) n)
    {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφb : tsupport φ ⊆ boxSet b L) :
    ∫ x, halfPhase b L x * r (boxToTorus b L x) * fderiv ℝ φ x (b j) =
      -∫ x, halfPhase b L x * D (boxToTorus b L x) * φ x := by
  set μ := torusMeasure3 with hμ
  have hdφ := continuous_fderiv_apply' hφ (b j)
  have hdφc : HasCompactSupport (fun x => fderiv ℝ φ x (b j)) := hφc.fderiv_apply (𝕜 := ℝ) (b j)
  obtain ⟨Cd, hCd⟩ := hdφ.bounded_above_of_compact_support hdφc
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨A, hA⟩ : ∃ A : UnitAddTorus (Fin 3) → ℂ, A = fun τ =>
      halfPhase b L (torusToBox b L τ) * fderiv ℝ φ (torusToBox b L τ) (b j) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : UnitAddTorus (Fin 3) → ℂ, K = fun τ =>
      -(halfPhase b L (torusToBox b L τ) * φ (torusToBox b L τ)) := ⟨_, rfl⟩
  have hAmem : MemLp A 2 μ := by
    refine MemLp.of_bound ?_ Cd (Eventually.of_forall fun τ => ?_)
    · rw [hA]
      exact (((measurable_halfPhase b L).mul hdφ.measurable).comp
        (measurable_torusToBox b L)).aestronglyMeasurable
    · simp only [hA]
      rw [norm_mul, norm_halfPhase, one_mul]; exact hCd _
  have hKmem : MemLp K 2 μ := by
    refine MemLp.of_bound ?_ Cφ (Eventually.of_forall fun τ => ?_)
    · rw [hK]
      exact (((measurable_halfPhase b L).mul hφ.continuous.measurable).comp
        (measurable_torusToBox b L)).neg.aestronglyMeasurable
    · simp only [hK]
      rw [norm_neg, norm_mul, norm_halfPhase, one_mul]; exact hCφ _
  have hcoef : ∀ n, (∫ τ, UnitAddTorus.mFourier n τ * A τ ∂μ) *
        UnitAddTorus.mFourierCoeff (r : UnitAddTorus (Fin 3) → ℂ) n =
      (∫ τ, UnitAddTorus.mFourier n τ * K τ ∂μ) *
        UnitAddTorus.mFourierCoeff (D : UnitAddTorus (Fin 3) → ℂ) n := by
    intro n
    have hEc : Continuous (shiftedMode b L n) := (contDiff_one_shiftedMode b L n).continuous
    have hAn : ∫ τ, UnitAddTorus.mFourier n τ * A τ ∂μ =
        (L ^ 3)⁻¹ • ∫ y, shiftedMode b L n y * fderiv ℝ φ y (b j) := by
      have hpt : ∀ τ, UnitAddTorus.mFourier n τ * A τ =
          (fun y => shiftedMode b L n y * fderiv ℝ φ y (b j)) (torusToBox b L τ) := by
        intro τ
        simp only [hA, shiftedMode_torusToBox hL]
        ring
      simp_rw [hpt]
      rw [integral_torusToBox b hL (f := fun y => shiftedMode b L n y * fderiv ℝ φ y (b j))
          (hEc.mul hdφ).aestronglyMeasurable,
        ← integral_eq_setIntegral_box (fun x hx => by
          simp only [fderiv_apply_eq_zero_of_notMem_box hφb hx, mul_zero])]
    have hKn : ∫ τ, UnitAddTorus.mFourier n τ * K τ ∂μ =
        (L ^ 3)⁻¹ • -∫ y, shiftedMode b L n y * φ y := by
      have hpt : ∀ τ, UnitAddTorus.mFourier n τ * K τ =
          (fun y => -(shiftedMode b L n y * φ y)) (torusToBox b L τ) := by
        intro τ
        simp only [hK, shiftedMode_torusToBox hL]
        ring
      simp_rw [hpt]
      rw [integral_torusToBox b hL (f := fun y => -(shiftedMode b L n y * φ y))
          (hEc.mul hφ.continuous).neg.aestronglyMeasurable,
        ← integral_eq_setIntegral_box (f := fun y => -(shiftedMode b L n y * φ y))
          (fun x hx => by simp only [eq_zero_of_notMem_box hφb hx, mul_zero, neg_zero]),
        integral_neg]
    have hIBP := integral_mul_fderiv_of_eig (contDiff_one_shiftedMode b L n) hφ hφc (b j)
      (Complex.I * (shiftedFreq L n j : ℂ)) (fderiv_shiftedMode_apply b L n j)
    rw [hAn, hKn, hIBP, hD n, Complex.real_smul, Complex.real_smul]
    ring
  have hPars := integral_mul_eq_of_fourierCoeff hAmem hKmem hcoef
  have hrbox : AEStronglyMeasurable (fun x => r (boxToTorus b L x))
      ((volume : Measure R3).restrict (boxSet b L)) :=
    (memLp_comp_boxToTorus hL (Lp.memLp r)).aestronglyMeasurable
  have hDbox : AEStronglyMeasurable (fun x => D (boxToTorus b L x))
      ((volume : Measure R3).restrict (boxSet b L)) :=
    (memLp_comp_boxToTorus hL (Lp.memLp D)).aestronglyMeasurable
  have hLHS := integral_eq_mul_integral_torus (b := b) hL
    (F := fun x => halfPhase b L x * r (boxToTorus b L x) * fderiv ℝ φ x (b j))
    (fun x hx => by simp only [fderiv_apply_eq_zero_of_notMem_box hφb hx, mul_zero])
    (((measurable_halfPhase b L).aestronglyMeasurable.restrict.mul hrbox).mul
      hdφ.aestronglyMeasurable.restrict)
  have hRHS := integral_eq_mul_integral_torus (b := b) hL
    (F := fun x => halfPhase b L x * D (boxToTorus b L x) * φ x)
    (fun x hx => by simp only [eq_zero_of_notMem_box hφb hx, mul_zero])
    (((measurable_halfPhase b L).aestronglyMeasurable.restrict.mul hDbox).mul
      hφ.continuous.aestronglyMeasurable.restrict)
  have hl : ∫ τ, (fun x => halfPhase b L x * r (boxToTorus b L x) * fderiv ℝ φ x (b j))
      (torusToBox b L τ) ∂μ = ∫ τ, A τ * r τ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [hA, boxToTorus_torusToBox hL]; ring
  have hr : ∫ τ, (fun x => halfPhase b L x * D (boxToTorus b L x) * φ x)
      (torusToBox b L τ) ∂μ = -∫ τ, K τ * D τ ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [hK, boxToTorus_torusToBox hL]; ring
  rw [hLHS, hRHS, hl, hr, hPars]
  ring

end TorusWeakDeriv

/-! ### Section 5: weak derivative of the CGO wave -/

section CGOWave

variable {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ}

/-- The weak derivative of the CGO wave `w = cgoWaveR ζ b L r` in the direction `b j`, given the
torus field `D` with `D̂_n = i ν_L(n)ⱼ r̂_n`:
`∂_{b j} w = i (ζ · b j) w + e^{iζ·x} e^{iπ⟨b₂,x⟩/L} D(Q_L⁻¹ x)`. -/
def cgoWaveRDeriv (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (r D : L2Torus3)
    (j : Fin 3) (x : R3) : ℂ :=
  Complex.I * evalR ζ (b j) * cgoWaveR ζ b L r x +
    cgoPlaneWave ζ x * (halfPhase b L x * D (boxToTorus b L x))

/-- **Weak derivative of the torus CGO wave on the box.** If `D̂_n = i ν_L(n)ⱼ r̂_n`, then for
every `C¹` test function `φ` supported in `Q_L(b)`,
`∫ w ∂_{b j} φ = -∫ (∂_{b j} w) φ` with `∂_{b j} w = cgoWaveRDeriv ζ b L r D j`. -/
theorem cgoWaveR_weakDeriv (ζ : ComplexVec3) (hL : 0 < L) (j : Fin 3) {r D : L2Torus3}
    (hD : ∀ n, UnitAddTorus.mFourierCoeff (D : UnitAddTorus (Fin 3) → ℂ) n =
      Complex.I * (shiftedFreq L n j : ℂ) *
        UnitAddTorus.mFourierCoeff (r : UnitAddTorus (Fin 3) → ℂ) n)
    {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφb : tsupport φ ⊆ boxSet b L) :
    ∫ x, cgoWaveR ζ b L r x * fderiv ℝ φ x (b j) =
      -∫ x, cgoWaveRDeriv ζ b L r D j x * φ x := by
  set E := cgoPlaneWave ζ with hEdef
  set c : ℂ := Complex.I * evalR ζ (b j) with hc
  have hE1 : ContDiff ℝ 1 E := contDiff_one_cgoPlaneWave ζ
  have hEv : ∀ x, fderiv ℝ E x (b j) = c * E x := fun x => fderiv_cgoPlaneWave_apply ζ x (b j)
  -- the test function `ψ = E φ`
  set ψ : R3 → ℂ := fun x => E x * φ x with hψ
  have hψ1 : ContDiff ℝ 1 ψ := hE1.mul hφ
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hψb : tsupport ψ ⊆ boxSet b L :=
    (tsupport_mul_subset_right (f := E) (g := φ)).trans hφb
  have hdψ : ∀ x, fderiv ℝ ψ x (b j) = E x * fderiv ℝ φ x (b j) + c * (E x * φ x) := by
    intro x
    rw [hψ, fderiv_fun_mul ((hE1.differentiable (by norm_num)) x)
      ((hφ.differentiable (by norm_num)) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, hEv]
    ring
  have hdφ := continuous_fderiv_apply' hφ (b j)
  have hdφc : HasCompactSupport (fun x => fderiv ℝ φ x (b j)) := hφc.fderiv_apply (𝕜 := ℝ) (b j)
  have hdψc : HasCompactSupport (fun x => fderiv ℝ ψ x (b j)) := hψc.fderiv_apply (𝕜 := ℝ) (b j)
  have htsd : ∀ {g : R3 → ℂ} (v : R3), tsupport (fun x => fderiv ℝ g x v) ⊆ tsupport g :=
    fun {g} v => closure_minimal (fun x hx => support_fderiv_subset ℝ (fun h => hx (by
      simp [h]))) (isClosed_tsupport g)
  set hr : R3 → ℂ := fun x => halfPhase b L x * r (boxToTorus b L x) with hhr
  set hD' : R3 → ℂ := fun x => halfPhase b L x * D (boxToTorus b L x) with hhD
  have i1 : Integrable (fun x => E x * fderiv ℝ φ x (b j)) :=
    (hE1.continuous.mul hdφ).integrable_of_hasCompactSupport hdφc.mul_left
  have i2 : Integrable (fun x => hr x * fderiv ℝ ψ x (b j)) :=
    integrable_halfPhase_comp_mul hL r (continuous_fderiv_apply' hψ1 (b j)) hdψc
      ((htsd (b j)).trans hψb)
  have i3 : Integrable (fun x => hr x * ψ x) :=
    integrable_halfPhase_comp_mul hL r hψ1.continuous hψc hψb
  have i4 : Integrable (fun x => E x * φ x) :=
    (hE1.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have i5 : Integrable (fun x => hD' x * ψ x) :=
    integrable_halfPhase_comp_mul hL D hψ1.continuous hψc hψb
  have I1 : ∫ x, hr x * fderiv ℝ ψ x (b j) = -∫ x, hD' x * ψ x :=
    integral_halfPhase_comp_mul_fderiv hL j hD hψ1 hψc hψb
  have I2 : ∫ x, E x * fderiv ℝ φ x (b j) = -c * ∫ x, E x * φ x :=
    integral_mul_fderiv_of_eig hE1 hφ hφc (b j) c hEv
  have hlhs : ∫ x, cgoWaveR ζ b L r x * fderiv ℝ φ x (b j) =
      (∫ x, E x * fderiv ℝ φ x (b j)) + (∫ x, hr x * fderiv ℝ ψ x (b j)) -
        c * ∫ x, hr x * ψ x := by
    have h1 : ∫ x, cgoWaveR ζ b L r x * fderiv ℝ φ x (b j) =
        ∫ x, ((E x * fderiv ℝ φ x (b j) + hr x * fderiv ℝ ψ x (b j)) - c * (hr x * ψ x)) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [hdψ x]
      simp only [cgoWaveR, hhr, hψ, ← hEdef]
      ring
    rw [h1, integral_sub (f := fun x => E x * fderiv ℝ φ x (b j) + hr x * fderiv ℝ ψ x (b j))
      (i1.add i2) (i3.const_mul c), integral_add i1 i2, integral_const_mul]
  have hrhs : ∫ x, cgoWaveRDeriv ζ b L r D j x * φ x =
      c * (∫ x, E x * φ x) + c * (∫ x, hr x * ψ x) + ∫ x, hD' x * ψ x := by
    have h1 : ∫ x, cgoWaveRDeriv ζ b L r D j x * φ x =
        ∫ x, ((c * (E x * φ x) + c * (hr x * ψ x)) + hD' x * ψ x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [cgoWaveRDeriv, cgoWaveR, hhr, hhD, hψ, hc, ← hEdef]
      ring
    rw [h1, integral_add (f := fun x => c * (E x * φ x) + c * (hr x * ψ x))
      ((i4.const_mul c).add (i3.const_mul c)) i5,
      integral_add (i4.const_mul c) (i3.const_mul c), integral_const_mul, integral_const_mul]
  rw [hlhs, hrhs, I1, I2]
  ring

/-- The box `Q_L(b)` lies in the closed ball of radius `L`. -/
theorem boxSet_subset_closedBall (hL : 0 < L) : boxSet b L ⊆ closedBall (0 : R3) L := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 ≤ L ^ 2 := by
    rw [← b.sum_sq_inner_right x, Fin.sum_univ_three]
    have h : ∀ i : Fin 3, ⟪b i, x⟫ ^ 2 ≤ (L / 2) ^ 2 := fun i => by
      obtain ⟨h1, h2⟩ := hx i
      nlinarith
    nlinarith [h 0, h 1, h 2]
  by_contra hlt
  nlinarith [norm_nonneg x, not_le.mp hlt]

/-- **The weak derivative is square integrable on the box.** -/
theorem memLp_cgoWaveRDeriv (ζ : ComplexVec3) (hL : 0 < L) (r D : L2Torus3) (j : Fin 3) :
    MemLp (cgoWaveRDeriv ζ b L r D j) 2 ((volume : Measure R3).restrict (boxSet b L)) := by
  have hsub := boxSet_subset_closedBall (b := b) hL
  have : IsFiniteMeasure ((volume : Measure R3).restrict (boxSet b L)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  have hEb : ∀ᵐ y ∂((volume : Measure R3).restrict (boxSet b L)),
      ‖cgoPlaneWave ζ y‖ ≤ Real.exp (‖ζ.im‖ * L) := by
    filter_upwards [ae_restrict_mem (measurableSet_boxSet b L)] with y hy
    exact norm_cgoPlaneWave_le_of_mem hsub ζ hy
  have hpt : ∀ F : L2Torus3, MemLp (fun x => halfPhase b L x * F (boxToTorus b L x)) 2
      ((volume : Measure R3).restrict (boxSet b L)) := fun F =>
    memLp_mul_of_bound (memLp_comp_boxToTorus hL (Lp.memLp F))
      (measurable_halfPhase b L).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_halfPhase b L x).le)
  have h2 : MemLp (fun x => 1 + halfPhase b L x * r (boxToTorus b L x)) 2
      ((volume : Measure R3).restrict (boxSet b L)) :=
    (memLp_const 1).add (hpt r)
  have hw : MemLp (cgoWaveR ζ b L r) 2 ((volume : Measure R3).restrict (boxSet b L)) :=
    memLp_mul_of_bound h2 (continuous_cgoPlaneWave ζ).aestronglyMeasurable hEb
  have hD2 : MemLp (fun x => cgoPlaneWave ζ x * (halfPhase b L x * D (boxToTorus b L x))) 2
      ((volume : Measure R3).restrict (boxSet b L)) :=
    memLp_mul_of_bound (hpt D) (continuous_cgoPlaneWave ζ).aestronglyMeasurable hEb
  exact (hw.const_mul (Complex.I * evalR ζ (b j))).add hD2

end CGOWave

/-! ### Section 6: the gradient field of the Neumann remainder -/

section Remainder

variable {X : Set R3}

/-- The Neumann remainder is the resolvent of its own right-hand side:
`r = G_{ζ,b}(M_{k²η} r + source)`. -/
theorem cgoRemainderG_eq_resolvent (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (k : ℝ) (hX : MeasurableSet X) (η : LInfR3 X) {c : ℝ} (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) :
    cgoRemainderG ζ b k hX η h hL =
      faddeevTorusOpG ζ b h hL (torusContrastMulCLM k hX η b hL (cgoRemainderG ζ b k hX η h hL) +
        torusSource k hX η b hL) := by
  rw [map_add, ← cgoRemainderG_solves ζ b k hX η h hL hc_big]
  abel

/-- The right-hand side `f₀ = M_{k²η} r + source` of the remainder equation. -/
def cgoRemainderRHS (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ)
    (hX : MeasurableSet X) (η : LInfR3 X) {c : ℝ} (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) : L2Torus3 :=
  torusContrastMulCLM k hX η b hL (cgoRemainderG ζ b k hX η h hL) + torusSource k hX η b hL

theorem norm_cgoRemainderRHS_le (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ)
    (hX : MeasurableSet X) (η : LInfR3 X) {c : ℝ} (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) :
    ‖cgoRemainderRHS ζ b k hX η h hL‖ ≤
      k ^ 2 * ‖η‖ * ‖cgoRemainderG ζ b k hX η h hL‖ + ‖torusSource k hX η b hL‖ := by
  unfold cgoRemainderRHS
  refine (norm_add_le _ _).trans ?_
  gcongr
  exact ((torusContrastMulCLM k hX η b hL).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_torusContrastMulCLM_le k hX η b hL) (norm_nonneg _))

/-- **The gradient field of the CGO remainder in the direction `b j`:** the torus function with
Fourier coefficients `i ν_L(n)ⱼ r̂_n`, built from the gradient multiplier `gradCoeffOp` applied to
the right-hand side `f₀` (`r = G_{ζ,b} f₀`). -/
def cgoGradField {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {k β c : ℝ}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im = β • b 2) (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) (hX : MeasurableSet X) (η : LInfR3 X) (j : Fin 3) : L2Torus3 :=
  (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm
    (gradCoeffOp hζ him h hL j
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr (cgoRemainderRHS ζ b k hX η h hL)))

theorem mFourierCoeff_cgoGradField {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {k β c : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im = β • b 2)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hX : MeasurableSet X) (η : LInfR3 X)
    (hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) (j : Fin 3) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (cgoGradField hζ him h hL hX η j : UnitAddTorus (Fin 3) → ℂ) n =
      Complex.I * (shiftedFreq L n j : ℂ) *
        UnitAddTorus.mFourierCoeff
          (cgoRemainderG ζ b k hX η h hL : UnitAddTorus (Fin 3) → ℂ) n := by
  rw [← UnitAddTorus.mFourierBasis_repr, ← UnitAddTorus.mFourierBasis_repr]
  unfold cgoGradField
  rw [LinearIsometryEquiv.apply_symm_apply,
    (gradCoeffOp_apply_and_norm_le hζ him h hL j (cgoRemainderRHS ζ b k hX η h hL)).1 n]
  unfold cgoRemainderRHS
  rw [← cgoRemainderG_eq_resolvent ζ b k hX η h hL hc_big]

theorem norm_cgoGradField_le {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {k β c : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im = β • b 2)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hX : MeasurableSet X) (η : LInfR3 X)
    (j : Fin 3) :
    ‖cgoGradField hζ him h hL hX η j‖ ≤
      Real.sqrt (gradMult L k β c) *
        (k ^ 2 * ‖η‖ * ‖cgoRemainderG ζ b k hX η h hL‖ + ‖torusSource k hX η b hL‖) := by
  unfold cgoGradField
  rw [LinearIsometryEquiv.norm_map]
  exact (gradCoeffOp_apply_and_norm_le hζ him h hL j (cgoRemainderRHS ζ b k hX η h hL)).2.trans
    (mul_le_mul_of_nonneg_left (norm_cgoRemainderRHS_le ζ b k hX η h hL) (Real.sqrt_nonneg _))

/-- **The torus CGO wave is in `H¹` of the box, with explicit gradient size.** For `ζ · ζ = k²`,
`Im ζ = β b₂`, `ζ` admissible at level `c > L k² ‖η‖ / 2π`, the CGO wave
`w = cgoWaveR ζ b L r`, `r = cgoRemainderG`, has in each frame direction `b j` the weak
derivative `cgoWaveRDeriv ζ b L r D_j j ∈ L²(Q_L(b))`, `D_j = cgoGradField`, i.e.
`∫ w ∂_{b j} φ = -∫ (∂_{b j} w) φ` for every `C¹` test function supported in the box, and
`‖D_j‖₂ ≤ √(gradMult L k β c) (k² ‖η‖ ‖r‖₂ + ‖source‖₂)`. -/
theorem cgoWaveR_hasWeakDeriv_box {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {k β c : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im = β • b 2)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hX : MeasurableSet X) (η : LInfR3 X)
    (hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) (j : Fin 3) :
    (∀ {φ : R3 → ℂ}, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ boxSet b L →
      ∫ x, cgoWaveR ζ b L (cgoRemainderG ζ b k hX η h hL) x * fderiv ℝ φ x (b j) =
        -∫ x, cgoWaveRDeriv ζ b L (cgoRemainderG ζ b k hX η h hL)
          (cgoGradField hζ him h hL hX η j) j x * φ x) ∧
    MemLp (cgoWaveRDeriv ζ b L (cgoRemainderG ζ b k hX η h hL)
      (cgoGradField hζ him h hL hX η j) j) 2 ((volume : Measure R3).restrict (boxSet b L)) ∧
    ‖cgoGradField hζ him h hL hX η j‖ ≤
      Real.sqrt (gradMult L k β c) *
        (k ^ 2 * ‖η‖ * ‖cgoRemainderG ζ b k hX η h hL‖ + ‖torusSource k hX η b hL‖) :=
  ⟨fun hφ hφc hφb => cgoWaveR_weakDeriv ζ hL j
      (mFourierCoeff_cgoGradField hζ him h hL hX η hc_big j) hφ hφc hφb,
    memLp_cgoWaveRDeriv ζ hL _ _ j, norm_cgoGradField_le hζ him h hL hX η j⟩

end Remainder

end MathlibExt.Analysis.Scattering.HelmholtzCGOWeakGradient3D
