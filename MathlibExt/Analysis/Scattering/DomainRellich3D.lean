/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
public import MathlibExt.Analysis.InnerProductSpace.CompactOfHilbertBasisTail
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Rellich compactness `H¹₀ ⊂ L²` on bounded domains in `ℝ³` (`AH94-WP`, rungs R2–R3)

For a measurable `Ω ⊆ openCube3 L`, the inclusion `H10Dom hΩ → L²(Ω)` is a compact operator
(`isCompactOperator_h10DomVal`). This is the compactness that the Fredholm reduction of the weak
Schrödinger Dirichlet problem to "0 is not a Dirichlet eigenvalue" needs.

## Route (Fourier, on the cube `Q_L`)

* `boxToTorus hL : L²(Q_L; ℝ) →L[ℝ] L²(𝕋³; ℂ)`, `f ↦ f ∘ torusToBoxND b3 L`, with
  `‖boxToTorus f‖² = L⁻³ ‖f‖²`. Its `n`-th coefficient against Mathlib's `mFourierBasis` is
  `L⁻³ ∫_{Q_L} e^{-2πi n·x/L} f(x) dx` (`inner_mFourierBasis_boxToTorus`).
* For `U ∈ H¹₀(Q_L)`: `ĉ_n(∂_j U) = (2πi n_j / L) ĉ_n(U)` (`coeff_partial_eq`): by integration by
  parts on the box for `C²` functions vanishing on `∂Q_L` (no boundary term, the vanishing factor
  is `U`), then on the closure by continuity.
* Bessel per direction gives `∑ₙ (2π/L)² |n|² |ĉ_n(U)|² ≤ L⁻³ ‖∇U‖²`, so the coefficients off the
  cube `|n_j| ≤ N` carry at most `(L / 2π(N+1))² L⁻³ ‖U‖²`; the abstract criterion
  `isCompactOperator_of_hilbertBasis_tail` makes `H¹₀(Q_L) → L²(Q_L)` compact
  (`isCompactOperator_h10BoxVal`).
* On `Ω`: zero extension `H10Dom hΩ → H10Box3` is a linear isometry commuting with the value maps.

No weighted `ℓ²(ℤ³)` ball is needed (the handoff's rung R1): the finite-rank truncations are
built directly from the Hilbert basis.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped _root_.InnerProductSpace

namespace MathlibExt.Analysis.Scattering.DomainRellich3D

open MeasureTheory Filter Topology Real Function
open scoped BigOperators RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.InnerProductSpace.CompactOfHilbertBasisTail

/-! ## Section 1: compactness through a scaled isometry -/

/-- If `J ∘ T` is compact and `J` is bounded below (`‖y‖ ≤ c ‖J y‖`) on a complete space, then
`T` is compact. -/
theorem isCompactOperator_of_comp_boundedBelow {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] F) (J : F →L[ℝ] G) (c : NNReal)
    (hJ : ∀ y, ‖y‖ ≤ c * ‖J y‖) (h : IsCompactOperator (J.comp T)) : IsCompactOperator T := by
  obtain ⟨K, hK, hKT⟩ := h
  have hemb : Topology.IsClosedEmbedding J :=
    (J.antilipschitz_of_bound hJ).isClosedEmbedding J.uniformContinuous
  exact ⟨J ⁻¹' K, hemb.isCompact_preimage hK, hKT⟩

/-! ## Section 2: the box-to-torus transfer -/

/-- `L²` norm squared as an integral (any `ℝ`-inner-product target). -/
theorem norm_sq_eq_integral_L2 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : Lp E 2 μ) :
    ‖F‖ ^ 2 = ∫ x, ‖(F : α → E) x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

/-- `L²` norm squared as an integral, for any `RCLike` inner-product target. -/
theorem norm_sq_eq_integral_L2C (𝕜 : Type*) [RCLike 𝕜] {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (F : Lp E 2 μ) :
    ‖F‖ ^ 2 = ∫ x, ‖(F : α → E) x‖ ^ 2 ∂μ := by
  have h := (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) F).symm
  rw [MeasureTheory.L2.inner_def] at h
  have h2 : ∫ x, ⟪(F : α → E) x, (F : α → E) x⟫_𝕜 ∂μ = ((∫ x, ‖(F : α → E) x‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
    rw [← integral_ofReal]
    congr 1
    ext x
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h2] at h
  exact_mod_cast h

theorem map_torusToBox (L : ℝ) (hL : 0 < L) :
    Measure.map (torusToBoxND b3 L) (torusMeasureND 3) =
      ENNReal.ofReal ((L ^ 3)⁻¹) • μBox3 L :=
  map_torusToBoxND_eq b3 hL

theorem quasiMeasurePreserving_torusToBox (L : ℝ) (hL : 0 < L) :
    QuasiMeasurePreserving (torusToBoxND b3 L)
      (torusMeasureND 3) (μBox3 L) :=
  ⟨(measurable_torusToBoxND b3 L).aemeasurable, by
    rw [map_torusToBox L hL]; exact Measure.smul_absolutelyContinuous⟩

/-- Pullback of a real function on the box to a complex function on `𝕋³`. -/
def boxToTorusFun (L : ℝ) (f : R3 → ℝ) (τ : UnitAddTorus (Fin 3)) : ℂ :=
  (f (torusToBoxND b3 L τ) : ℂ)

theorem memLp_boxToTorusFun (L : ℝ) (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    MemLp (boxToTorusFun L f) 2 (torusMeasureND 3) := by
  have h1 : MemLp (fun x => (((f : R3 → ℝ) x : ℝ) : ℂ)) 2 (μBox3 L) := (Lp.memLp f).ofReal
  have h2 : MemLp (fun x => (((f : R3 → ℝ) x : ℝ) : ℂ)) 2
      (Measure.map (torusToBoxND b3 L) (torusMeasureND 3)) := by
    rw [map_torusToBox L hL]; exact h1.smul_measure ENNReal.ofReal_ne_top
  exact h2.comp_of_map (measurable_torusToBoxND b3 L).aemeasurable

/-- The pullback as an element of `L²(𝕋³)`. -/
def boxToTorusLp (L : ℝ) (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) : L2TorusND 3 :=
  (memLp_boxToTorusFun L hL f).toLp _

theorem boxToTorusLp_coeFn (L : ℝ) (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    boxToTorusLp L hL f =ᵐ[torusMeasureND 3] boxToTorusFun L f :=
  (memLp_boxToTorusFun L hL f).coeFn_toLp

theorem norm_boxToTorusLp_sq (L : ℝ) (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    ‖boxToTorusLp L hL f‖ ^ 2 = (L ^ 3)⁻¹ * ‖f‖ ^ 2 := by
  have hT : ‖boxToTorusLp L hL f‖ ^ 2 =
      ∫ τ, ‖boxToTorusFun L f τ‖ ^ 2 ∂(torusMeasureND 3) := by
    rw [norm_sq_eq_integral_L2C ℂ]
    refine integral_congr_ae ?_
    filter_upwards [boxToTorusLp_coeFn L hL f] with τ hτ
    rw [hτ]
  have hB := integral_torusToBoxND b3 hL (E := ℝ)
    (f := fun x => ‖(((f : R3 → ℝ) x : ℝ) : ℂ)‖ ^ 2)
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).norm.pow 2)
  rw [hT, norm_sq_eq_integral_L2 f]
  simp only [boxToTorusFun, Complex.norm_real] at hB ⊢
  rw [hB, smul_eq_mul]

theorem norm_boxToTorusLp (L : ℝ) (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    ‖boxToTorusLp L hL f‖ = Real.sqrt ((L ^ 3)⁻¹) * ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_boxToTorusLp_sq, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)]

/-- `boxToTorus hL : L²(Q_L; ℝ) →L[ℝ] L²(𝕋³; ℂ)`. -/
def boxToTorus (L : ℝ) (hL : 0 < L) : Lp ℝ 2 (μBox3 L) →L[ℝ] L2TorusND 3 :=
  LinearMap.mkContinuous
    { toFun := boxToTorusLp L hL
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [boxToTorusLp_coeFn L hL (f + g), boxToTorusLp_coeFn L hL f,
          boxToTorusLp_coeFn L hL g, Lp.coeFn_add (boxToTorusLp L hL f) (boxToTorusLp L hL g),
          (quasiMeasurePreserving_torusToBox L hL).ae (Lp.coeFn_add f g)] with τ h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]
        simp only [boxToTorusFun, h5, Pi.add_apply, Complex.ofReal_add]
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [boxToTorusLp_coeFn L hL (c • f), boxToTorusLp_coeFn L hL f,
          Lp.coeFn_smul c (boxToTorusLp L hL f),
          (quasiMeasurePreserving_torusToBox L hL).ae (Lp.coeFn_smul c f)] with τ h1 h2 h3 h5
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, h2]
        simp only [boxToTorusFun, h5, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, Complex.real_smul] }
    (Real.sqrt ((L ^ 3)⁻¹)) fun f => (norm_boxToTorusLp L hL f).le

theorem boxToTorus_apply (L : ℝ) (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    boxToTorus L hL f = boxToTorusLp L hL f := rfl

theorem norm_le_boxToTorus (L : ℝ) (hL : 0 < L) (f : Lp ℝ 2 (μBox3 L)) :
    ‖f‖ ≤ (⟨Real.sqrt (L ^ 3), Real.sqrt_nonneg _⟩ : NNReal) * ‖boxToTorus L hL f‖ := by
  change ‖f‖ ≤ Real.sqrt (L ^ 3) * ‖boxToTorus L hL f‖
  rw [boxToTorus_apply, norm_boxToTorusLp, ← mul_assoc, ← Real.sqrt_mul
    (by positivity), mul_inv_cancel₀ (by positivity), Real.sqrt_one, one_mul]

/-! ## Section 3: Fourier coefficients on the box -/

/-- The real-linear phase `x ↦ -(2πi/L) n·x`. -/
def boxPhase (L : ℝ) (n : Fin 3 → ℤ) : R3 →L[ℝ] ℂ :=
  ∑ j : Fin 3, (-(2 * π * Complex.I / L) * (n j : ℂ)) •
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ))

theorem boxPhase_apply (L : ℝ) (n : Fin 3 → ℤ) (x : R3) :
    boxPhase L n x = ∑ j : Fin 3, -(2 * π * Complex.I / L) * (n j : ℂ) * (x j : ℂ) := by
  simp [boxPhase]

theorem boxPhase_single (L : ℝ) (n : Fin 3 → ℤ) (j : Fin 3) :
    boxPhase L n (EuclideanSpace.single j 1) = -(2 * π * Complex.I / L) * (n j : ℂ) := by
  rw [boxPhase_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- The box mode `e_{-n}(x) = exp(-2πi n·x / L)`. -/
def boxMode (L : ℝ) (n : Fin 3 → ℤ) (x : R3) : ℂ := Complex.exp (boxPhase L n x)

theorem contDiff_boxMode (L : ℝ) (n : Fin 3 → ℤ) : ContDiff ℝ 1 (boxMode L n) :=
  Complex.contDiff_exp.comp (boxPhase L n).contDiff

theorem continuous_boxMode (L : ℝ) (n : Fin 3 → ℤ) : Continuous (boxMode L n) :=
  (contDiff_boxMode L n).continuous

theorem fderiv_boxMode_single (L : ℝ) (n : Fin 3 → ℤ) (x : R3) (j : Fin 3) :
    fderiv ℝ (boxMode L n) x (EuclideanSpace.single j 1) =
      -(2 * π * Complex.I / L) * (n j : ℂ) * boxMode L n x := by
  have h : HasFDerivAt (boxMode L n) (Complex.exp (boxPhase L n x) • boxPhase L n) x :=
    (boxPhase L n).hasFDerivAt.cexp
  rw [h.fderiv, FunLike.coe_smul, Pi.smul_apply, boxPhase_single, smul_eq_mul, boxMode]
  ring

theorem torusToBox_coord (L : ℝ) (τ : UnitAddTorus (Fin 3)) (j : Fin 3) :
    (torusToBoxND b3 L τ) j =
      L * ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j) := by
  simp only [torusToBoxND]
  rfl

theorem boxMode_torusToBox (L : ℝ) (hL : 0 < L) (n : Fin 3 → ℤ) (τ : UnitAddTorus (Fin 3)) :
    boxMode L n (torusToBoxND b3 L τ) = UnitAddTorus.mFourier (-n) τ := by
  set t := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 with ht
  have hτ : τ = fun j => ((t j : ℝ) : UnitAddCircle) := by
    have h := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ))).symm_apply_apply τ
    rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] at h
    exact h.symm
  have hR : UnitAddTorus.mFourier (-n) τ = ∏ j : Fin 3, fourier ((-n) j) (τ j) := rfl
  rw [hR, boxMode, boxPhase_apply]
  conv_rhs => rw [hτ]
  simp only [fourier_coe_apply, torusToBox_coord, ← ht, ← Complex.exp_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [Pi.neg_apply, Int.cast_neg]
  push_cast
  field_simp

/-- Coefficient of `boxToTorus f` against `mFourierBasis n`: `L⁻³ ∫_{Q_L} e_{-n} f`. -/
theorem inner_mFourierBasis_boxToTorus (L : ℝ) (hL : 0 < L) (n : Fin 3 → ℤ)
    (f : Lp ℝ 2 (μBox3 L)) :
    ⟪UnitAddTorus.mFourierBasis (d := Fin 3) n, boxToTorus L hL f⟫_ℂ =
      ((L ^ 3)⁻¹ : ℝ) • ∫ x in boxSetND b3 L, boxMode L n x * (((f : R3 → ℝ) x : ℝ) : ℂ) := by
  rw [← UnitAddTorus.mFourierBasis.repr_apply_apply, UnitAddTorus.mFourierBasis_repr,
    UnitAddTorus.mFourierCoeff, boxToTorus_apply]
  have hcongr : ∫ τ, UnitAddTorus.mFourier (-n) τ • (boxToTorusLp L hL f : _ → ℂ) τ
        ∂(torusMeasureND 3) =
      ∫ τ, (fun x => boxMode L n x * (((f : R3 → ℝ) x : ℝ) : ℂ)) (torusToBoxND b3 L τ)
        ∂(torusMeasureND 3) := by
    refine integral_congr_ae ?_
    filter_upwards [boxToTorusLp_coeFn L hL f] with τ hτ
    rw [hτ, boxToTorusFun, boxMode_torusToBox L hL, smul_eq_mul]
  refine hcongr.trans ?_
  exact integral_torusToBoxND b3 hL
    ((continuous_boxMode L n).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)))

/-! ## Section 4: integration by parts against a mode -/

/-- Integration by parts on `Q_L` for a complex `C¹` `u` and a real `C¹` `φ` vanishing on
`∂Q_L`. -/
theorem box_ibp_complex {L : ℝ} (hL : 0 < L) (j : Fin 3) {u : R3 → ℂ} (hu : ContDiff ℝ 1 u)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_bdry : VanishesBoxBdryR L φ) :
    ∫ x in boxSetND b3 L,
      (u x * (gradVec φ x j : ℂ) + fderiv ℝ u x (EuclideanSpace.single j 1) * (φ x : ℂ)) = 0 := by
  have hcont : Continuous (fun x : R3 =>
      u x * (gradVec φ x j : ℂ) + fderiv ℝ u x (EuclideanSpace.single j 1) * (φ x : ℂ)) :=
    (hu.continuous.mul (Complex.continuous_ofReal.comp (continuous_gradVec_coord_h1 hφ j))).add
      (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        (Complex.continuous_ofReal.comp hφ.continuous))
  rw [integral_boxSetND_eq_iterated b3 hL j hcont]
  have hb3_eq : b3 j = EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [b3, EuclideanSpace.basisFun_apply]
  have hφc : ContDiff ℝ 1 (fun p => (φ p : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hdir_c : ∀ z, fderiv ℝ (fun p => (φ p : ℂ)) z (b3 j) = (gradVec φ z j : ℂ) := fun z => by
    unfold gradVec
    have hd := (hφ.differentiable one_ne_zero z).hasFDerivAt
    have hc := Complex.ofRealCLM.hasFDerivAt.comp z hd
    change (fderiv ℝ (Complex.ofRealCLM ∘ φ) z) (b3 j) = _
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, hd.fderiv, hb3_eq]; rfl
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  let F : ℝ → ℂ := fun t => u (boxPoint b3 j t y) * (φ (boxPoint b3 j t y) : ℂ)
  let F' : ℝ → ℂ := fun t =>
    u (boxPoint b3 j t y) * (gradVec φ (boxPoint b3 j t y) j : ℂ) +
      fderiv ℝ u (boxPoint b3 j t y) (EuclideanSpace.single j 1) * (φ (boxPoint b3 j t y) : ℂ)
  have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt F (F' t) t := fun t _ => by
    have hu_d := (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_boxPoint b3 j y t)
    have hφ_d := ((hφc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_boxPoint b3 j y t)).congr_deriv (hdir_c _)
    refine (hu_d.mul hφ_d).congr_deriv ?_
    simp only [F', Function.comp_apply, hb3_eq]
    ring
  have hF'_cont : Continuous F' := by
    have hbp : Continuous (fun t : ℝ => boxPoint b3 j t y) := by
      have hfun : (fun t : ℝ => boxPoint b3 j t y) = fun t => boxPoint b3 j 0 y + t • b3 j :=
        funext fun t => boxPoint_eq_add_smul b3 j t y
      rw [hfun]; fun_prop
    exact hcont.comp hbp
  have hintC : ∫ t in (-L / 2)..(L / 2), F' t = F (L / 2) - F (-L / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hF'_cont.intervalIntegrable _ _)
  obtain ⟨hp, hn⟩ := hφ_bdry j y hy
  simpa [F, F', hp, hn] using hintC

theorem integrable_box_of_continuous (L : ℝ) {g : R3 → ℂ} (hg : Continuous g) :
    Integrable g (μBox3 L) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
    (boxSetND_subset_closedBox3 L)

/-- For `w ∈ C¹` vanishing on `∂Q_L`: `∫ e_{-n} ∂_j w = (2πi n_j / L) ∫ e_{-n} w`. -/
theorem integral_boxMode_mul_grad {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℤ) (j : Fin 3) {w : R3 → ℝ}
    (hw : ContDiff ℝ 1 w) (hb : VanishesBoxBdryR L w) :
    ∫ x in boxSetND b3 L, boxMode L n x * (gradVec w x j : ℂ) =
      (2 * π * Complex.I / L * (n j : ℂ)) * ∫ x in boxSetND b3 L, boxMode L n x * (w x : ℂ) := by
  have h := box_ibp_complex hL j (contDiff_boxMode L n) hw hb
  simp_rw [fderiv_boxMode_single] at h
  have hi1 : Integrable (fun x => boxMode L n x * (gradVec w x j : ℂ)) (μBox3 L) :=
    integrable_box_of_continuous L ((continuous_boxMode L n).mul
      (Complex.continuous_ofReal.comp (continuous_gradVec_coord_h1 hw j)))
  have hi2 : Integrable (fun x => -(2 * π * Complex.I / L) * (n j : ℂ) * boxMode L n x *
      (w x : ℂ)) (μBox3 L) :=
    integrable_box_of_continuous L (((continuous_const.mul (continuous_boxMode L n))).mul
      (Complex.continuous_ofReal.comp hw.continuous))
  rw [integral_add hi1 hi2] at h
  have h2 : ∫ x in boxSetND b3 L, -(2 * π * Complex.I / L) * (n j : ℂ) * boxMode L n x *
      (w x : ℂ) = -(2 * π * Complex.I / L * (n j : ℂ)) *
        ∫ x in boxSetND b3 L, boxMode L n x * (w x : ℂ) := by
    rw [← integral_const_mul]; congr 1; ext x; ring
  rw [h2] at h
  linear_combination h

/-! ## Section 5: the derivative coefficient identity on `H¹₀(Q_L)` -/

/-- The `j`-th weak partial derivative `∂_j U ∈ L²(Q_L)`. -/
def partialLp (L : ℝ) (j : Fin 3) : H1Box3 L →L[ℝ] Lp ℝ 2 (μBox3 L) :=
  ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).compLpL 2 (μBox3 L)).comp
    (h1GradLp L)

theorem embH1_coeFn {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : ContDiff ℝ 1 e) :
    ((embH1 L hL e he : H1Box3 L) : H1Ambient L) =ᵐ[μBox3 L] jet4 e :=
  (memLp_two_μBox3_of_continuous L (continuous_jet4 he)).coeFn_toLp

theorem h1ValLp_embH1_coeFn {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : ContDiff ℝ 1 e) :
    h1ValLp L (embH1 L hL e he) =ᵐ[μBox3 L] e := by
  filter_upwards [valProjCLM.coeFn_compLp ((embH1 L hL e he : H1Box3 L) : H1Ambient L),
    embH1_coeFn hL he] with x h1 h2
  change (valProjCLM.compLp ((embH1 L hL e he : H1Box3 L) : H1Ambient L) : R3 → ℝ) x = e x
  rw [h1, h2]
  simp [valProjCLM, jet4]

theorem partialLp_embH1_coeFn {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : ContDiff ℝ 1 e)
    (j : Fin 3) : partialLp L j (embH1 L hL e he) =ᵐ[μBox3 L] fun x => gradVec e x j := by
  filter_upwards [(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).coeFn_compLp
      (h1GradLp L (embH1 L hL e he)),
    gradProjCLM.coeFn_compLp ((embH1 L hL e he : H1Box3 L) : H1Ambient L),
    embH1_coeFn hL he] with x h1 h2 h3
  change ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).compLp
    (h1GradLp L (embH1 L hL e he)) : R3 → ℝ) x = gradVec e x j
  rw [h1]
  change (EuclideanSpace.proj j)
    ((gradProjCLM.compLp ((embH1 L hL e he : H1Box3 L) : H1Ambient L) : R3 → _) x) = _
  rw [h2, h3]
  simp [gradProjCLM, jet4]

/-- **Derivative coefficients on `H¹₀(Q_L)`:** `ĉ_n(∂_j U) = (2πi n_j / L) ĉ_n(U)`. -/
theorem coeff_partial_eq {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℤ) (j : Fin 3) {U : H1Box3 L}
    (hU : U ∈ H10Box3 L hL) :
    ⟪UnitAddTorus.mFourierBasis (d := Fin 3) n, boxToTorus L hL (partialLp L j U)⟫_ℂ =
      (2 * π * Complex.I / L * (n j : ℂ)) *
        ⟪UnitAddTorus.mFourierBasis (d := Fin 3) n, boxToTorus L hL (h1ValLp L U)⟫_ℂ := by
  refine H10Box3_closed_prop hL (P := fun U =>
    ⟪UnitAddTorus.mFourierBasis (d := Fin 3) n, boxToTorus L hL (partialLp L j U)⟫_ℂ =
      (2 * π * Complex.I / L * (n j : ℂ)) *
        ⟪UnitAddTorus.mFourierBasis (d := Fin 3) n, boxToTorus L hL (h1ValLp L U)⟫_ℂ) ?_
    (fun e he hb => ?_) U hU
  · refine isClosed_eq ?_ ?_
    · exact continuous_const.inner ((boxToTorus L hL).continuous.comp (partialLp L j).continuous)
    · exact continuous_const.mul
        (continuous_const.inner ((boxToTorus L hL).continuous.comp (h1ValLp L).continuous))
  · rw [inner_mFourierBasis_boxToTorus, inner_mFourierBasis_boxToTorus]
    have hg : ∫ x in boxSetND b3 L, boxMode L n x *
          ((((partialLp L j (embH1 L hL e (he.of_le (by norm_num)))) : R3 → ℝ) x : ℝ) : ℂ) =
        ∫ x in boxSetND b3 L, boxMode L n x * (gradVec e x j : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [partialLp_embH1_coeFn hL (he.of_le (by norm_num)) j] with x hx
      rw [hx]
    have hv : ∫ x in boxSetND b3 L, boxMode L n x *
          ((((h1ValLp L (embH1 L hL e (he.of_le (by norm_num)))) : R3 → ℝ) x : ℝ) : ℂ) =
        ∫ x in boxSetND b3 L, boxMode L n x * (e x : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [h1ValLp_embH1_coeFn hL (he.of_le (by norm_num))] with x hx
      rw [hx]
    rw [hg, hv, integral_boxMode_mul_grad hL n j (he.of_le (by norm_num)) hb, Complex.real_smul,
      Complex.real_smul]
    ring

/-! ## Section 6: Bessel per direction and the Rellich tail on the box -/

/-- Coordinate projection `ℝ³ → ℝ` as a continuous linear map. -/
abbrev projR3 (j : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj j

theorem sum_norm_proj_sq {μ : Measure R3} (g : Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) :
    ∑ j : Fin 3, ‖(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).compLp g‖ ^ 2 =
      ‖g‖ ^ 2 := by
  simp_rw [norm_sq_eq_integral_L2]
  rw [← integral_finsetSum _ fun j _ => ?_]
  · refine integral_congr_ae ?_
    filter_upwards [(projR3 0).coeFn_compLp g, (projR3 1).coeFn_compLp g,
      (projR3 2).coeFn_compLp g]
      with x h0 h1 h2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]
    simp
  · exact ((Lp.memLp ((projR3 j).compLp g)).integrable_norm_pow two_ne_zero).congr
      (Eventually.of_forall fun x => by simp [Real.norm_eq_abs, sq_abs])

theorem sum_norm_partialLp_sq_le (L : ℝ) (U : H1Box3 L) :
    ∑ j : Fin 3, ‖partialLp L j U‖ ^ 2 ≤ ‖U‖ ^ 2 := by
  have h := h1_norm_sq_eq L U
  have hv : 0 ≤ h1ValNormSq L U := by unfold h1ValNormSq; positivity
  have hs := sum_norm_proj_sq (h1GradLp L U)
  change ∑ j : Fin 3, ‖(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).compLp
    (h1GradLp L U)‖ ^ 2 ≤ _
  rw [hs]
  unfold h1GradNormSq at h
  linarith

/-- **Rellich on the box:** `H¹₀(Q_L) → L²(Q_L)` is a compact operator. -/
theorem isCompactOperator_h10BoxVal (L : ℝ) (hL : 0 < L) :
    IsCompactOperator ((h1ValLp L).comp (H10Box3 L hL).subtypeL) := by
  refine isCompactOperator_of_comp_boundedBelow _ (boxToTorus L hL) _
    (norm_le_boxToTorus L hL) ?_
  refine isCompactOperator_of_hilbertBasis_tail (UnitAddTorus.mFourierBasis (d := Fin 3)) _ ?_
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (L ^ 2 * (L ^ 3)⁻¹ / (4 * π ^ 2 * ε ^ 2))
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N, fun U G hG => ?_⟩
  set b := UnitAddTorus.mFourierBasis (d := Fin 3)
  set c : (Fin 3 → ℤ) → ℂ := fun n =>
    ⟪b n, boxToTorus L hL (h1ValLp L (U : H1Box3 L))⟫_ℂ with hc
  have hT : ∀ n, ⟪b n, ((boxToTorus L hL).comp ((h1ValLp L).comp (H10Box3 L hL).subtypeL)) U⟫_ℂ
      = c n := fun n => rfl
  simp_rw [hT]
  have hpos : (0 : ℝ) < 2 * π / L := by positivity
  -- each off-cube index has |n|² ≥ (N+1)²
  have hfar : ∀ n ∈ G, ((N : ℝ) + 1) ^ 2 ≤ ∑ j : Fin 3, ((n j : ℝ)) ^ 2 := by
    intro n hn
    have hnS : n ∉ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N :=
      Finset.disjoint_left.mp hG hn
    rw [Fintype.mem_piFinset] at hnS
    push Not at hnS
    obtain ⟨j, hj⟩ := hnS
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    have hj' : (N : ℝ) + 1 ≤ |(n j : ℝ)| := by
      rcases hj with h | h
      · have : (n j : ℤ) ≤ -(N : ℤ) - 1 := by omega
        rw [abs_of_neg (by exact_mod_cast (show (n j : ℤ) < 0 by omega))]
        have : ((n j : ℤ) : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast this
        linarith
      · have : (N : ℤ) + 1 ≤ n j := by omega
        rw [abs_of_pos (by exact_mod_cast (show (0 : ℤ) < n j by omega))]
        exact_mod_cast this
    calc ((N : ℝ) + 1) ^ 2 ≤ |(n j : ℝ)| ^ 2 := pow_le_pow_left₀ (by positivity) hj' 2
      _ = (n j : ℝ) ^ 2 := sq_abs _
      _ ≤ ∑ k : Fin 3, ((n k : ℝ)) ^ 2 :=
        Finset.single_le_sum (f := fun k => ((n k : ℝ)) ^ 2) (fun k _ => sq_nonneg _)
          (Finset.mem_univ j)
  -- coefficients of the partials
  have hd : ∀ n j, ‖⟪b n, boxToTorus L hL (partialLp L j (U : H1Box3 L))⟫_ℂ‖ ^ 2 =
      (2 * π / L) ^ 2 * (n j : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
    intro n j
    rw [coeff_partial_eq hL n j U.2, norm_mul, mul_pow]
    congr 1
    have : ‖(2 * π * Complex.I / L * (n j : ℂ))‖ = 2 * π / L * |(n j : ℝ)| := by
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Complex.norm_real, Complex.norm_two, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hL, abs_of_pos Real.pi_pos, Complex.norm_intCast]
      ring
    rw [this, mul_pow, sq_abs]
  -- Bessel per direction
  have hbes : ∀ j, ∑ n ∈ G, ‖⟪b n, boxToTorus L hL (partialLp L j (U : H1Box3 L))⟫_ℂ‖ ^ 2 ≤
      (L ^ 3)⁻¹ * ‖partialLp L j (U : H1Box3 L)‖ ^ 2 := fun j => by
    rw [← norm_boxToTorusLp_sq L hL, ← boxToTorus_apply]
    exact b.orthonormal.sum_inner_products_le _
  have hsum : ((N : ℝ) + 1) ^ 2 * (2 * π / L) ^ 2 * ∑ n ∈ G, ‖c n‖ ^ 2 ≤
      (L ^ 3)⁻¹ * ‖(U : H1Box3 L)‖ ^ 2 := by
    calc ((N : ℝ) + 1) ^ 2 * (2 * π / L) ^ 2 * ∑ n ∈ G, ‖c n‖ ^ 2
        = ∑ n ∈ G, (2 * π / L) ^ 2 * ((N : ℝ) + 1) ^ 2 * ‖c n‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ ∑ n ∈ G, (2 * π / L) ^ 2 * (∑ j : Fin 3, ((n j : ℝ)) ^ 2) * ‖c n‖ ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          gcongr
          exact hfar n hn
      _ = ∑ j : Fin 3, ∑ n ∈ G,
            ‖⟪b n, boxToTorus L hL (partialLp L j (U : H1Box3 L))⟫_ℂ‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp_rw [hd]
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ j : Fin 3, (L ^ 3)⁻¹ * ‖partialLp L j (U : H1Box3 L)‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => hbes j
      _ = (L ^ 3)⁻¹ * ∑ j : Fin 3, ‖partialLp L j (U : H1Box3 L)‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (L ^ 3)⁻¹ * ‖(U : H1Box3 L)‖ ^ 2 := by
          gcongr; exact sum_norm_partialLp_sq_le L U
  -- choose N
  have hK : (L ^ 3)⁻¹ ≤ ε ^ 2 * (((N : ℝ) + 1) ^ 2 * (2 * π / L) ^ 2) := by
    have hN1 : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
    have h1 : L ^ 2 * (L ^ 3)⁻¹ / (4 * π ^ 2 * ε ^ 2) ≤ ((N : ℝ) + 1) ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have : (2 * π / L) ^ 2 = 4 * π ^ 2 / L ^ 2 := by ring
    rw [this]
    rw [show ε ^ 2 * (((N : ℝ) + 1) ^ 2 * (4 * π ^ 2 / L ^ 2)) =
      (((N : ℝ) + 1) ^ 2 * (4 * π ^ 2 * ε ^ 2)) / L ^ 2 by ring, le_div_iff₀ (by positivity)]
    linarith
  have hA : 0 < ((N : ℝ) + 1) ^ 2 * (2 * π / L) ^ 2 := by positivity
  have hG0 : 0 ≤ ∑ n ∈ G, ‖c n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU0 : 0 ≤ ‖(U : H1Box3 L)‖ ^ 2 := sq_nonneg _
  have hfin : ∑ n ∈ G, ‖c n‖ ^ 2 ≤ ε ^ 2 * ‖(U : H1Box3 L)‖ ^ 2 := by
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_left hcon hA
    nlinarith
  simpa using hfin

/-! ## Section 7: Rellich on `Ω` by zero extension -/

section Domain

variable {Ω : Set R3} (hΩ : MeasurableSet Ω) {L : ℝ}
include hΩ

theorem memLp_indicator_zeroExtVal (hΩB : Ω ⊆ boxSetND b3 L) (f : Lp ℝ 2 (μDom Ω)) :
    MemLp (Ω.indicator f) 2 (μBox3 L) :=
  (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr
    (by rw [restrict_μBox3_eq_μDom hΩ hΩB]; exact Lp.memLp f)

/-- Scalar zero extension `L²(Ω) → L²(Q_L)`. -/
def zeroExtValLp (hΩB : Ω ⊆ boxSetND b3 L) (f : Lp ℝ 2 (μDom Ω)) : Lp ℝ 2 (μBox3 L) :=
  (memLp_indicator_zeroExtVal hΩ hΩB f).toLp _

theorem zeroExtValLp_coeFn (hΩB : Ω ⊆ boxSetND b3 L) (f : Lp ℝ 2 (μDom Ω)) :
    zeroExtValLp hΩ hΩB f =ᵐ[μBox3 L] Ω.indicator f :=
  MemLp.coeFn_toLp _

theorem indicator_ae_of_dom (hΩB : Ω ⊆ boxSetND b3 L) {f g : R3 → ℝ} (h : f =ᵐ[μDom Ω] g) :
    Ω.indicator f =ᵐ[μBox3 L] Ω.indicator g := by
  have h' : f =ᵐ[(μBox3 L).restrict Ω] g := by rw [restrict_μBox3_eq_μDom hΩ hΩB]; exact h
  exact (ae_eq_restrict_iff_indicator_ae_eq hΩ).mp h'

theorem norm_zeroExtValLp (hΩB : Ω ⊆ boxSetND b3 L) (f : Lp ℝ 2 (μDom Ω)) :
    ‖zeroExtValLp hΩ hΩB f‖ = ‖f‖ := by
  rw [zeroExtValLp, Lp.norm_toLp, Lp.norm_def,
    eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet, restrict_μBox3_eq_μDom hΩ hΩB]

/-- Scalar zero extension as a linear isometry. -/
def zeroExtValLI (hΩB : Ω ⊆ boxSetND b3 L) : Lp ℝ 2 (μDom Ω) →ₗᵢ[ℝ] Lp ℝ 2 (μBox3 L) where
  toFun := zeroExtValLp hΩ hΩB
  map_add' f g := by
    apply Lp.ext
    filter_upwards [zeroExtValLp_coeFn hΩ hΩB (f + g), zeroExtValLp_coeFn hΩ hΩB f,
      zeroExtValLp_coeFn hΩ hΩB g, Lp.coeFn_add (zeroExtValLp hΩ hΩB f) (zeroExtValLp hΩ hΩB g),
      indicator_ae_of_dom hΩ hΩB (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [h4, Pi.add_apply, h1, h2, h3, h5]
    by_cases hx : x ∈ Ω <;> simp [hx]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [zeroExtValLp_coeFn hΩ hΩB (c • f), zeroExtValLp_coeFn hΩ hΩB f,
      Lp.coeFn_smul c (zeroExtValLp hΩ hΩB f),
      indicator_ae_of_dom hΩ hΩB (Lp.coeFn_smul c f)] with x h1 h2 h3 h5
    simp only [RingHom.id_apply]
    rw [h3, Pi.smul_apply, h1, h2, h5]
    by_cases hx : x ∈ Ω <;> simp [hx]
  norm_map' := norm_zeroExtValLp hΩ hΩB

/-- The zero extension `H10Dom hΩ → H10Box3` as a continuous linear map. -/
def zeroExtH10L (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) : H10Dom hΩ →L[ℝ] H10Box3 L hL :=
  LinearMap.mkContinuous
    { toFun := zeroExtH10 hΩ hL hΩL
      map_add' := fun U V => by
        refine Subtype.ext (Subtype.ext ?_)
        change ((zeroExtH10 hΩ hL hΩL (U + V) : H1Box3 L) : H1Ambient L) =
          ((zeroExtH10 hΩ hL hΩL U : H1Box3 L) : H1Ambient L) +
            ((zeroExtH10 hΩ hL hΩL V : H1Box3 L) : H1Ambient L)
        rw [zeroExtH10_val, zeroExtH10_val, zeroExtH10_val]
        exact zeroExtLp_add hΩ _ _ _
      map_smul' := fun c U => by
        refine Subtype.ext (Subtype.ext ?_)
        change ((zeroExtH10 hΩ hL hΩL (c • U) : H1Box3 L) : H1Ambient L) =
          c • ((zeroExtH10 hΩ hL hΩL U : H1Box3 L) : H1Ambient L)
        rw [zeroExtH10_val, zeroExtH10_val]
        exact zeroExtLp_smul hΩ _ _ _ }
    1 fun U => by
      rw [one_mul]
      exact (norm_zeroExtH10 hΩ hL hΩL U).le

theorem zeroExtVal_h1ValLpDom (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) (U : H10Dom hΩ) :
    zeroExtValLI hΩ (hΩL.trans (openCube3_subset_boxSetND L)) (h1ValLpDom Ω (U : H1Dom Ω)) =
      h1ValLp L (zeroExtH10 hΩ hL hΩL U : H1Box3 L) := by
  have hΩB := hΩL.trans (openCube3_subset_boxSetND L)
  apply Lp.ext
  have hdom : (h1ValLpDom Ω (U : H1Dom Ω) : R3 → ℝ) =ᵐ[μDom Ω]
      fun x => valProjCLM (((U : H1Dom Ω) : H1DomAmbient Ω) x) :=
    valProjCLM.coeFn_compLp _
  filter_upwards [zeroExtValLp_coeFn hΩ hΩB (h1ValLpDom Ω (U : H1Dom Ω)),
    indicator_ae_of_dom hΩ hΩB hdom,
    valProjCLM.coeFn_compLp ((zeroExtH10 hΩ hL hΩL U : H1Box3 L) : H1Ambient L),
    zeroExtLp_coeFn hΩ hΩB ((U : H1Dom Ω) : H1DomAmbient Ω)] with x h1 h2 h3 h4
  change zeroExtValLp hΩ hΩB (h1ValLpDom Ω (U : H1Dom Ω)) x =
    (valProjCLM.compLp ((zeroExtH10 hΩ hL hΩL U : H1Box3 L) : H1Ambient L) : R3 → ℝ) x
  rw [h1, h2, h3, zeroExtH10_val, h4]
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- **Rellich compactness on `Ω`:** for measurable `Ω ⊆ (-L/2, L/2)³`, the inclusion
`H10Dom hΩ → L²(Ω)` is a compact operator. -/
theorem isCompactOperator_h10DomVal (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) :
    IsCompactOperator ((h1ValLpDom Ω).comp (H10Dom hΩ).subtypeL) := by
  have hΩB := hΩL.trans (openCube3_subset_boxSetND L)
  refine isCompactOperator_of_comp_boundedBelow _
    (zeroExtValLI hΩ hΩB).toContinuousLinearMap 1 (fun y => by simp) ?_
  have hg := (isCompactOperator_h10BoxVal L hL).comp_clm (zeroExtH10L hΩ hL hΩL)
  have heq : (((zeroExtValLI hΩ hΩB).toContinuousLinearMap.comp
      ((h1ValLpDom Ω).comp (H10Dom hΩ).subtypeL)) : H10Dom hΩ → Lp ℝ 2 (μBox3 L)) =
      (((h1ValLp L).comp (H10Box3 L hL).subtypeL) ∘ (zeroExtH10L hΩ hL hΩL)) := by
    funext U
    exact zeroExtVal_h1ValLpDom hΩ hL hΩL U
  rw [heq]
  exact hg

end Domain

end MathlibExt.Analysis.Scattering.DomainRellich3D
