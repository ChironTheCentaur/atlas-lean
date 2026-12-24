/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
public import MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D

/-!
# The extension operator `ℰ_a` and the sources `𝒞_j^±` (RC1 rung 1c, part 2)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, Definition 2.4 and Section 2.4. The weights `g` live in
`L²` of the circle `S(a^⊥)`, here parametrised as `b(θ) = cos θ e₂ + sin θ e₃` with the
normalised measure `dθ/2π` on `(0, 2π]` (`circleMeasure`), and

  `(ℰ_a g)(x) = ∫ e^{iτ b·x} g(b) dσ_a(b)`, `𝒞_j^± = 𝒜 ℛ_j^± ℰ_a`.

In Haberman's frame (`W12PartialInverseOps3D`) the harmonic test `e^{τa·x} ℰ_a g` is
`e^{x·ζ} φ_g` with `φ_g(x) = ∫ e^{iτ (b + e₂)·x} g dσ`.

* `kerOp`: a kernel `K(x, θ)` that is continuous in `x`, measurable in `θ`, with
  `|K(x, θ)| ≤ κ(x) ≤ B` and `κ ∈ L²(ℝ³)`, defines a bounded `L²(ν) → L²(ℝ³)` for a probability
  measure `ν`, `g ↦ ∫ K(·, θ) g(θ) dν`, with `‖kerOp‖ ≤ ‖κ‖₂` (`norm_kerOp_apply_le`).
* `planeKer`, `extOp`, `extDOp`: the cut-off extension `χ φ_g` and its derivatives
  `χ ∂_v φ_g = χ ∫ iτ ((b + e₂)·v) e^{iτ(b+e₂)·x} g dσ`, as such kernel operators.
* `coefForm₂`, `opOfForm₂`: forms and operators between two Hilbert spaces
  (`⟪v, opOfForm₂ S g⟫ = S v g`).
* `formRSrc`: the perturbation form (2.5) with the input in another space (the weights), and
  `opSrc hτ F S = 𝒜⁻¹ ∘ opOfForm₂ S` with `⟪w, opSrc S g⟫ = S(𝒜 w, g)` (`inner_opSrc`):
  `𝒞⁺ = opSrc (formRSrc ... (extOp ...) (extDOp ...))` is the paper's `𝒜 ℛ⁺ ℰ_a`.
* `exists_realiseMaps`, `coefForm₂_eq_integral_of_ae`: the realisation maps `χ Φ`, `χ ∂_v Φ` of
  `Ẋ^{1/2}_ζ` (`HabRealise6`) as the test maps, and the form as an integral of the realised
  functions.

## Status

PARTIAL (RC1 rung 1c, part 2). Not yet done: that `extDOp` is the weak derivative of the
realised `φ_g` (needed for the realisation, part 3), the second-medium sources `𝒞⁻` (same
construction in the frame `F.neg`), the realisation as `IsConjSol` and the pairing `hpair`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12SourceOps3D

open MeasureTheory Real
open scoped ENNReal InnerProductSpace

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: kernel operators `L²(ν) → L²(ℝ³)` -/

section Kernel

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- `∫ |g| dν ≤ ‖g‖_{L²(ν)}` on a probability space. -/
theorem integral_norm_le_norm (g : Lp ℂ 2 ν) : ∫ θ, ‖g θ‖ ∂ν ≤ ‖g‖ := by
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g), Lp.norm_def,
    ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

theorem integrable_of_L2 (g : Lp ℂ 2 ν) : Integrable (fun θ => g θ) ν :=
  (Lp.memLp g).integrable (by norm_num)

/-- Hypotheses on a kernel: measurable in `θ`, continuous in `x`, `|K(x,θ)| ≤ κ(x) ≤ B`,
`κ ∈ L²`. -/
structure IsL2Kernel (K : R3 → Θ → ℂ) (κ : R3 → ℝ) (B : ℝ) (ν : Measure Θ) : Prop where
  meas : ∀ x, AEStronglyMeasurable (K x) ν
  cont : ∀ θ, Continuous fun x => K x θ
  le : ∀ x θ, ‖K x θ‖ ≤ κ x
  leB : ∀ x, κ x ≤ B
  nonneg : ∀ x, 0 ≤ κ x
  memLp : MemLp κ 2 volume

/-- `(K g)(x) = ∫ K(x, θ) g(θ) dν`. -/
def kerFun (K : R3 → Θ → ℂ) (ν : Measure Θ) (g : Θ → ℂ) (x : R3) : ℂ := ∫ θ, K x θ * g θ ∂ν

variable {K : R3 → Θ → ℂ} {κ : R3 → ℝ} {B : ℝ}

theorem integrable_ker (hK : IsL2Kernel K κ B ν) (g : Lp ℂ 2 ν) (x : R3) :
    Integrable (fun θ => K x θ * g θ) ν := by
  refine Integrable.mono' ((integrable_of_L2 g).norm.const_mul (κ x))
    ((hK.meas x).mul (Lp.aestronglyMeasurable g)) (Filter.Eventually.of_forall fun θ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK.le x θ) (norm_nonneg _)

theorem continuous_kerFun (hK : IsL2Kernel K κ B ν) (g : Lp ℂ 2 ν) :
    Continuous (kerFun K ν g) := by
  refine continuous_of_dominated (bound := fun θ => B * ‖g θ‖)
    (fun x => (hK.meas x).mul (Lp.aestronglyMeasurable g))
    (fun x => Filter.Eventually.of_forall fun θ => ?_) ((integrable_of_L2 g).norm.const_mul B)
    (Filter.Eventually.of_forall fun θ => (hK.cont θ).mul continuous_const)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hK.le x θ).trans (hK.leB x)) (norm_nonneg _)

theorem norm_kerFun_le (hK : IsL2Kernel K κ B ν) (g : Lp ℂ 2 ν) (x : R3) :
    ‖kerFun K ν g x‖ ≤ κ x * ‖g‖ := by
  have hκ : 0 ≤ κ x := hK.nonneg x
  calc ‖kerFun K ν g x‖ ≤ ∫ θ, κ x * ‖g θ‖ ∂ν := by
        refine norm_integral_le_of_norm_le ((integrable_of_L2 g).norm.const_mul (κ x))
          (Filter.Eventually.of_forall fun θ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hK.le x θ) (norm_nonneg _)
    _ = κ x * ∫ θ, ‖g θ‖ ∂ν := integral_const_mul _ _
    _ ≤ κ x * ‖g‖ := mul_le_mul_of_nonneg_left (integral_norm_le_norm g) hκ

theorem memLp_kerFun (hK : IsL2Kernel K κ B ν) (g : Lp ℂ 2 ν) :
    MemLp (kerFun K ν g) 2 volume :=
  (hK.memLp.mul_const ‖g‖).of_le (continuous_kerFun hK g).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_norm]
      exact (norm_kerFun_le hK g x).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))

theorem eLpNorm_kerFun_le (hK : IsL2Kernel K κ B ν) (g : Lp ℂ 2 ν) :
    eLpNorm (kerFun K ν g) 2 volume ≤ eLpNorm κ 2 volume * ‖g‖ₑ := by
  calc eLpNorm (kerFun K ν g) 2 volume ≤ eLpNorm (fun x => κ x * ‖g‖) 2 volume := by
        refine eLpNorm_mono_ae (continuous_kerFun hK g).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_norm]
        exact (norm_kerFun_le hK g x).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    _ = eLpNorm κ 2 volume * ‖g‖ₑ := by
        have h : (fun x => κ x * ‖g‖) = ‖g‖ • κ := by
          ext x; simp [mul_comm]
        rw [h, eLpNorm_const_smul, mul_comm, Real.eNorm_eq_ofReal (norm_nonneg _), ofReal_norm]

/-- The kernel operator as a linear map `L²(ν) → L²(ℝ³)`. -/
def kerLin (hK : IsL2Kernel K κ B ν) : Lp ℂ 2 ν →ₗ[ℂ] L2 where
  toFun g := (memLp_kerFun hK g).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_kerFun hK (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_kerFun hK f).toLp _) ((memLp_kerFun hK g).toLp _),
      (memLp_kerFun hK f).coeFn_toLp, (memLp_kerFun hK g).coeFn_toLp] with x e1 e2 e3 e4
    rw [e1, e2, Pi.add_apply, e3, e4, kerFun, kerFun, kerFun,
      ← integral_add (integrable_ker hK f x) (integrable_ker hK g x)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with θ hθ
    rw [hθ, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_kerFun hK (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_kerFun hK f).toLp _), (memLp_kerFun hK f).coeFn_toLp]
      with x e1 e2 e3
    rw [e1, RingHom.id_apply, e2, Pi.smul_apply, e3, kerFun, kerFun, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with θ hθ
    rw [hθ, Pi.smul_apply, smul_eq_mul]
    ring

theorem norm_kerLin_le (hK : IsL2Kernel K κ B ν) (g : Lp ℂ 2 ν) :
    ‖kerLin hK g‖ ≤ (eLpNorm κ 2 volume).toReal * ‖g‖ := by
  change ‖(memLp_kerFun hK g).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hK.memLp.eLpNorm_ne_top eNorm_ne_top)
    (eLpNorm_kerFun_le hK g)
  rwa [ENNReal.toReal_mul, toReal_eNorm] at h

/-- **The kernel operator** `g ↦ ∫ K(·, θ) g(θ) dν`, bounded `L²(ν) → L²(ℝ³)`. -/
def kerOp (hK : IsL2Kernel K κ B ν) : Lp ℂ 2 ν →L[ℂ] L2 :=
  (kerLin hK).mkContinuous _ (norm_kerLin_le hK)

theorem coeFn_kerOp (hK : IsL2Kernel K κ B ν) (g : Lp ℂ 2 ν) :
    (kerOp hK g : R3 → ℂ) =ᵐ[volume] kerFun K ν g :=
  (memLp_kerFun hK g).coeFn_toLp

theorem norm_kerOp_apply_le (hK : IsL2Kernel K κ B ν) (g : Lp ℂ 2 ν) :
    ‖kerOp hK g‖ ≤ (eLpNorm κ 2 volume).toReal * ‖g‖ :=
  norm_kerLin_le hK g

end Kernel

/-! ## Section 2: the circle `S(a^⊥)` and the extension operator -/

section Extension

/-- Normalised arc length `dθ/2π` on `(0, 2π]`. -/
def circleMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * π)) • volume.restrict (Set.Ioc 0 (2 * π))

instance : IsProbabilityMeasure circleMeasure := by
  constructor
  rw [circleMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  rw [one_div, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- The weight space `L²(S(a^⊥), dσ_a)`, in the angle `θ`. -/
abbrev Weights : Type := Lp ℂ 2 circleMeasure

/-- The plane-wave kernel `χ(x) c(θ) e^{i ⟪k(θ), x⟫}`. -/
def planeKer (χ : R3 → ℂ) (k : ℝ → R3) (c : ℝ → ℂ) (x : R3) (θ : ℝ) : ℂ :=
  χ x * c θ * Complex.exp (Complex.I * (inner ℝ (k θ) x : ℝ))

theorem norm_planeKer (χ : R3 → ℂ) (k : ℝ → R3) (c : ℝ → ℂ) (x : R3) (θ : ℝ) :
    ‖planeKer χ k c x θ‖ = ‖χ x‖ * ‖c θ‖ := by
  rw [planeKer, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem isL2Kernel_planeKer {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    {k : ℝ → R3} (hk : Continuous k) {c : ℝ → ℂ} (hc : Continuous c) {C : ℝ}
    (hC : ∀ θ, ‖c θ‖ ≤ C) :
    ∃ B, IsL2Kernel (planeKer χ k c) (fun x => ‖χ x‖ * C) B circleMeasure := by
  obtain ⟨M, hM⟩ := hχ.norm.bounded_above_of_compact_support hχc.norm
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨M * C, ⟨fun x => ?_, fun θ => ?_, fun x θ => ?_, fun x => ?_,
    fun x => mul_nonneg (norm_nonneg _) hC0, ?_⟩⟩
  · unfold planeKer
    exact (continuous_const.mul hc |>.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((hk.inner continuous_const)))))).aestronglyMeasurable
  · unfold planeKer
    exact (hχ.mul continuous_const).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id))))
  · rw [norm_planeKer]
    exact mul_le_mul_of_nonneg_left (hC θ) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by simpa using hM x) hC0
  · exact ((hχ.memLp_of_hasCompactSupport (p := 2) hχc).norm).mul_const C

/-- The Haberman-frame frequencies `τ (b(θ) + e₂)`, `b(θ) = cos θ e₂ + sin θ e₃`. -/
def circleFreq (τ : ℝ) (F : HabFrame) (e3 : R3) (θ : ℝ) : R3 :=
  τ • ((Real.cos θ • F.e2 + Real.sin θ • e3) + F.e2)

theorem continuous_circleFreq (τ : ℝ) (F : HabFrame) (e3 : R3) :
    Continuous (circleFreq τ F e3) := by
  unfold circleFreq
  fun_prop

/-- `|⟪k(θ), v⟫| ≤ 2|τ|‖v‖` for a unit `e₃`. -/
theorem norm_inner_circleFreq_le (τ : ℝ) (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1)
    (v : R3) (θ : ℝ) : ‖inner ℝ (circleFreq τ F e3 θ) v‖ ≤ 3 * |τ| * ‖v‖ := by
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  unfold circleFreq
  rw [norm_smul, Real.norm_eq_abs, mul_comm 3]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ‖Real.cos θ • F.e2 + Real.sin θ • e3 + F.e2‖
      ≤ ‖Real.cos θ • F.e2‖ + ‖Real.sin θ • e3‖ + ‖F.e2‖ := norm_add₃_le
    _ ≤ 1 + 1 + 1 := by
        rw [norm_smul, norm_smul, F.norm_e2, he3, mul_one, mul_one, Real.norm_eq_abs,
          Real.norm_eq_abs]
        gcongr
        · exact Real.abs_cos_le_one θ
        · exact Real.abs_sin_le_one θ
    _ = 3 := by norm_num

/-- **The cut-off extension operator** `g ↦ χ φ_g`, `φ_g(x) = ∫ e^{iτ(b+e₂)·x} g dσ`. -/
def extOp {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (τ : ℝ) (F : HabFrame)
    (e3 : R3) : Weights →L[ℂ] L2 :=
  kerOp (isL2Kernel_planeKer hχ hχc (continuous_circleFreq τ F e3) (c := fun _ => (1 : ℂ))
    continuous_const (C := 1) (fun _ => by simp)).choose_spec

/-- The direction-`v` derivative `χ ∂_v φ_g = χ ∫ i⟪k(θ), v⟫ e^{i⟪k(θ), x⟫} g dσ`. -/
def extDOp {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (τ : ℝ) (F : HabFrame)
    {e3 : R3} (he3 : ‖e3‖ = 1) (v : R3) : Weights →L[ℂ] L2 :=
  kerOp (isL2Kernel_planeKer hχ hχc (continuous_circleFreq τ F e3)
    (c := fun θ => Complex.I * (inner ℝ (circleFreq τ F e3 θ) v : ℝ))
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_circleFreq τ F e3).inner continuous_const)))
    (C := 3 * |τ| * ‖v‖) (fun θ => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact norm_inner_circleFreq_le τ F he3 v θ)).choose_spec

theorem coeFn_extOp {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (τ : ℝ)
    (F : HabFrame) (e3 : R3) (g : Weights) :
    (extOp hχ hχc τ F e3 g : R3 → ℂ) =ᵐ[volume] fun x =>
      ∫ θ, χ x * 1 * Complex.exp (Complex.I * (inner ℝ (circleFreq τ F e3 θ) x : ℝ)) * g θ
        ∂circleMeasure :=
  coeFn_kerOp _ g

theorem coeFn_extDOp {χ : R3 → ℂ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (τ : ℝ)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (v : R3) (g : Weights) :
    (extDOp hχ hχc τ F he3 v g : R3 → ℂ) =ᵐ[volume] fun x =>
      ∫ θ, χ x * (Complex.I * (inner ℝ (circleFreq τ F e3 θ) v : ℝ)) *
        Complex.exp (Complex.I * (inner ℝ (circleFreq τ F e3 θ) x : ℝ)) * g θ ∂circleMeasure :=
  coeFn_kerOp _ g

end Extension

/-! ## Section 3: forms and operators between two spaces; the sources `𝒞 = 𝒜 ℛ ℰ` -/

section TwoSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- The operator `Y → X` of a bounded form `S(v, g)`, conjugate-linear in `v ∈ X`:
`⟪v, opOfForm₂ S g⟫ = S v g`. -/
def opOfForm₂ (S : X →L⋆[ℂ] Y →L[ℂ] ℂ) : Y →L[ℂ] X :=
  ContinuousLinearMap.adjoint
    ((InnerProductSpace.toDual ℂ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp S)

theorem inner_opOfForm₂ (S : X →L⋆[ℂ] Y →L[ℂ] ℂ) (v : X) (g : Y) :
    ⟪v, opOfForm₂ S g⟫_ℂ = S v g := by
  rw [opOfForm₂, ContinuousLinearMap.adjoint_inner_right]
  change ⟪(InnerProductSpace.toDual ℂ Y).symm (S v), g⟫_ℂ = S v g
  rw [InnerProductSpace.toDual_symm_apply]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The coefficient form with input in `Y`: `(v, g) ↦ ∫ conj(L₂ v) c (L₁ g)`. -/
def coefForm₂ (c : Lp ℂ ∞ (volume : Measure R3)) (L₁ : Y →L[ℂ] L2) (L₂ : X →L[ℂ] L2) :
    X →L⋆[ℂ] Y →L[ℂ] ℂ :=
  ((ContinuousLinearMap.compL ℂ Y L2 ℂ).flip (mulCoef c ∘L L₁)).comp
    ((innerSL ℂ (E := L2)).comp L₂)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem coefForm₂_apply (c : Lp ℂ ∞ (volume : Measure R3)) (L₁ : Y →L[ℂ] L2) (L₂ : X →L[ℂ] L2)
    (v : X) (g : Y) : coefForm₂ c L₁ L₂ v g = ⟪L₂ v, mulCoef c (L₁ g)⟫_ℂ := rfl

omit [CompleteSpace X] [CompleteSpace Y] in
/-- `coefForm₂ c L₁ L₂ v g = ∫ conj(f₂) · c · f₁` for any representatives `f₁ =ᵐ L₁ g`,
`f₂ =ᵐ L₂ v` (e.g. the realised functions `χ Φ v`, `χ φ_g`). -/
theorem coefForm₂_eq_integral_of_ae (c : Lp ℂ ∞ (volume : Measure R3)) (L₁ : Y →L[ℂ] L2)
    (L₂ : X →L[ℂ] L2) {v : X} {g : Y} {f₁ f₂ : R3 → ℂ} (h₁ : (L₁ g : R3 → ℂ) =ᵐ[volume] f₁)
    (h₂ : (L₂ v : R3 → ℂ) =ᵐ[volume] f₂) :
    coefForm₂ c L₁ L₂ v g = ∫ x, (starRingEnd ℂ) (f₂ x) * (c x * f₁ x) := by
  rw [coefForm₂_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulCoef c (L₁ g), h₁, h₂] with x hx e1 e2
  rw [hx, RCLike.inner_apply, e1, e2, mul_comm]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- **The perturbation form (2.5) with input in `Y`**: test maps `Lφ, Ld` on `X`, input maps
`Mφ, Md` on `Y` (the extension `χ φ_g`, `χ ∂_m φ_g`). -/
def formRSrc (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : X →L[ℂ] L2) (Ld : Fin 3 → X →L[ℂ] L2)
    (Mφ : Y →L[ℂ] L2) (Md : Fin 3 → Y →L[ℂ] L2) : X →L⋆[ℂ] Y →L[ℂ] ℂ :=
  (∑ m, coefForm₂ r (Md m + ζ m • Mφ) (Ld m - (starRingEnd ℂ) (ζ m) • Lφ))
    - (∑ m, (coefForm₂ (G m) (Md m) Lφ + coefForm₂ (G m) Mφ (Ld m)))
    + coefForm₂ V Mφ Lφ

omit [CompleteSpace X] [CompleteSpace Y] in
/-- `formRSrc` with `Y = X`, `M = L` is the form `formR` of part 1. -/
theorem formRSrc_self (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : X →L[ℂ] L2) (Ld : Fin 3 → X →L[ℂ] L2) :
    formRSrc ζ r V G Lφ Ld Lφ Ld = formR ζ r V G Lφ Ld := rfl

end TwoSpace

section Source

variable {τ : ℝ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- **The source operator** `𝒞 = 𝒜⁻¹ ∘ S♯ : Y → L²(ℝ³)` of a form `S` on `Ẋ^{1/2}_ζ × Y`.
With `S = formRSrc` and `Y = Weights` this is the paper's `𝒞⁺ = 𝒜 ℛ⁺ ℰ_a`. -/
def opSrc (hτ : τ ≠ 0) (F : HabFrame) (S : HabXDotSp τ F →L⋆[ℂ] Y →L[ℂ] ℂ) : Y →L[ℂ] L2 :=
  (opA hτ F).symm.toLinearIsometry.toContinuousLinearMap ∘L opOfForm₂ S

/-- `⟪w, 𝒞 g⟫ = S(𝒜 w, g)`. -/
theorem inner_opSrc (hτ : τ ≠ 0) (F : HabFrame) (S : HabXDotSp τ F →L⋆[ℂ] Y →L[ℂ] ℂ)
    (w : L2) (g : Y) : ⟪w, opSrc hτ F S g⟫_ℂ = S (opA hτ F w) g := by
  have : opSrc hτ F S g = (opA hτ F).symm (opOfForm₂ S g) := rfl
  rw [this, ← LinearIsometryEquiv.inner_map_map (opA hτ F),
    LinearIsometryEquiv.apply_symm_apply, inner_opOfForm₂]

/-- **`𝒯 z = 𝒞 g` is the weak conjugated equation with the source.** `-⟪v, σ𝒜z⟫ + R(v, 𝒜z) =
S(v, g)` for every `v ∈ Ẋ^{1/2}_ζ`. -/
theorem opT_eq_opSrc_iff (hτ : τ ≠ 0) (F : HabFrame)
    (R : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) (S : HabXDotSp τ F →L⋆[ℂ] Y →L[ℂ] ℂ)
    (z : L2) (g : Y) :
    opT hτ F R z = opSrc hτ F S g ↔ ∀ v : HabXDotSp τ F,
      -⟪v, habPhaseDot τ F (opA hτ F z)⟫_ℂ + R v (opA hτ F z) = S v g := by
  rw [opT_apply_eq_iff]
  refine forall_congr' fun v => ?_
  rw [inner_opSrc, LinearIsometryEquiv.apply_symm_apply]

end Source

/-! ## Section 4: the realisation maps of `Ẋ^{1/2}_ζ` as test maps -/

section Realise

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ}
  {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- The cut-off realisation maps `ψ ↦ χ Φ ψ`, `ψ ↦ χ ∂_{v_m} Φ ψ` as bounded maps into `L²`. -/
theorem exists_realiseMaps (hR : HabRealise6 τ F Φ DΦ) {χ : R3 → ℂ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (vs : Fin 3 → R3) :
    ∃ (Lφ : HabXDotSp τ F →L[ℂ] L2) (Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2),
      (∀ ψ, (Lφ ψ : R3 → ℂ) =ᵐ[volume] fun x => χ x * Φ ψ x) ∧
      ∀ m ψ, (Ld m ψ : R3 → ℂ) =ᵐ[volume] fun x => χ x * DΦ (vs m) ψ x := by
  obtain ⟨-, -, hL, hDL, -, -⟩ := hR
  obtain ⟨Lφ, hLφ⟩ := hL χ hχ hχc
  choose Ld hLd using fun m : Fin 3 => hDL (vs m) χ hχ hχc
  exact ⟨Lφ, Ld, hLφ, hLd⟩

end Realise

end MathlibExt.Analysis.Scattering.W12SourceOps3D
