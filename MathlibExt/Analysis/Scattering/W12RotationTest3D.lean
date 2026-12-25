/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12TraceDiagonal3D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The rotation test operators (RC1 rung R3c, part 2)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Lemma 3.4: the test operators
`(Z g)(θ) = m(θ) g(ρ θ)` with `ρ` a measure-preserving map of the circle.

The weight space is `L²` of `circleMeasure` (`dθ/2π` on `(0, 2π]`). In the frame `F.neg` the
circle is `b_{F.neg}(θ) = -b_F(-θ)`, so the test map is a reflection-rotation of the circle:

* `circMap s θ ∈ (0, 2π]` is the representative of `s - θ` (`circMap_mem`, `cos_circMap`,
  `sin_circMap`); it preserves `circleMeasure` (`measurePreserving_circMap`, via `AddCircle`).
* `rotTest m s = (multiplication by m) ∘ (g ↦ g ∘ circMap s)`, for bounded continuous `m`
  (`norm_rotTest_le : ‖rotTest m s‖ ≤ M` when `|m| ≤ M`), and `coeFn_rotTest`.
* `trW_rotTest_freeQ`: `trW (rotTest m s ∘ freeQ) = ∫ m(θ) K(circMap s θ, θ) dσ(θ)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12RotationTest3D

open MeasureTheory Filter Set Real
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RealiseSol3D
open MathlibExt.Analysis.Scattering.W12FixedPointWeakEq3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.W12PairingOps3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12FreeQRankOne3D
open MathlibExt.Analysis.Scattering.W12TraceDiagonal3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ## Section 1: the circle map `θ ↦ s - θ mod 2π` -/

/-- The representative in `(0, 2π]` of `s - θ`. -/
def circMap (s θ : ℝ) : ℝ :=
  (AddCircle.equivIoc (2 * π) 0 ((s : AddCircle (2 * π)) - (θ : AddCircle (2 * π))) : ℝ)

theorem circMap_mem (s θ : ℝ) : circMap s θ ∈ Ioc 0 (2 * π) := by
  have := (AddCircle.equivIoc (2 * π) 0 ((s : AddCircle (2 * π)) - (θ : AddCircle (2 * π)))).2
  have e : (0 : ℝ) + 2 * π = 2 * π := zero_add _
  exact e ▸ this

theorem exists_circMap_eq (s θ : ℝ) : ∃ n : ℤ, circMap s θ = s - θ + n * (2 * π) := by
  have h : ((circMap s θ : ℝ) : AddCircle (2 * π)) = ((s - θ : ℝ) : AddCircle (2 * π)) := by
    rw [circMap, AddCircle.coe_equivIoc, AddCircle.coe_sub]
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [zsmul_eq_mul] at hn; linarith⟩

theorem cos_circMap (s θ : ℝ) : Real.cos (circMap s θ) = Real.cos (s - θ) := by
  obtain ⟨n, hn⟩ := exists_circMap_eq s θ
  rw [hn, Real.cos_add_int_mul_two_pi]

theorem sin_circMap (s θ : ℝ) : Real.sin (circMap s θ) = Real.sin (s - θ) := by
  obtain ⟨n, hn⟩ := exists_circMap_eq s θ
  rw [hn, Real.sin_add_int_mul_two_pi]

theorem measurePreserving_circMap_restrict (s : ℝ) :
    MeasurePreserving (circMap s) (volume.restrict (Ioc 0 (2 * π)))
      (volume.restrict (Ioc 0 (2 * π))) := by
  have h1 := AddCircle.measurePreserving_mk (2 * π) 0
  have h2 := Measure.measurePreserving_sub_left (volume : Measure (AddCircle (2 * π)))
    ((s : ℝ) : AddCircle (2 * π))
  have h3 := AddCircle.measurePreserving_equivIoc (2 * π) (a := 0)
  have h4 : MeasurePreserving (Subtype.val : Ioc (0 : ℝ) (0 + 2 * π) → ℝ)
      (Measure.comap Subtype.val volume) (volume.restrict (Ioc 0 (0 + 2 * π))) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Ioc _⟩
  have h := h4.comp (h3.comp (h2.comp h1))
  simp only [zero_add] at h
  exact h

/-- **The circle map preserves `circleMeasure`.** -/
theorem measurePreserving_circMap (s : ℝ) :
    MeasurePreserving (circMap s) circleMeasure circleMeasure := by
  have h := measurePreserving_circMap_restrict s
  refine ⟨h.measurable, ?_⟩
  rw [circleMeasure, Measure.map_smul, h.map_eq]
  exact h.measurable.aemeasurable

theorem measurable_circMap (s : ℝ) : Measurable (circMap s) :=
  (measurePreserving_circMap s).measurable

/-! ## Section 2: the test operators -/

variable {m : ℝ → ℂ} {M : ℝ}

theorem memLp_top_mult (hm : Continuous m) (hM : ∀ θ, ‖m θ‖ ≤ M) : MemLp m ∞ circleMeasure :=
  memLp_top_of_bound hm.aestronglyMeasurable M (Eventually.of_forall hM)

/-- The multiplier `m` as an `L^∞(circleMeasure)` class (zero if `m` is not essentially bounded). -/
def multW (m : ℝ → ℂ) : Lp ℂ ∞ circleMeasure :=
  open Classical in if hm : MemLp m ∞ circleMeasure then hm.toLp m else 0

theorem coeFn_multW (hm : Continuous m) (hM : ∀ θ, ‖m θ‖ ≤ M) :
    (multW m : ℝ → ℂ) =ᵐ[circleMeasure] m := by
  have h := memLp_top_mult hm hM
  simp only [multW, h, dite_true]
  exact h.coeFn_toLp

/-- Composition with the circle map, `g ↦ g ∘ circMap s`, an isometry of `Weights`. -/
def circComp (s : ℝ) : Weights →ₗᵢ[ℂ] Weights :=
  Lp.compMeasurePreservingₗᵢ ℂ (circMap s) (measurePreserving_circMap s)

theorem circComp_apply (s : ℝ) (g : Weights) :
    circComp s g = Lp.compMeasurePreserving (circMap s) (measurePreserving_circMap s) g := rfl

/-- **The rotation test operator** `(Z g)(θ) = m(θ) g(circMap s θ)`. -/
def rotTest (m : ℝ → ℂ) (s : ℝ) : Weights →L[ℂ] Weights :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL circleMeasure ∞ 2 2 (multW m)).comp
    (circComp s).toContinuousLinearMap

theorem norm_rotTest_le (hm : Continuous m) (hM : ∀ θ, ‖m θ‖ ≤ M) (s : ℝ) :
    ‖rotTest m s‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hmult : ‖multW m‖ ≤ M := by
    have h := Lp.norm_le_of_ae_bound (f := multW m) hM0
      (by filter_upwards [coeFn_multW hm hM] with θ hθ; rw [hθ]; exact hM θ)
    simpa [measureUnivNNReal] using h
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hc : ‖(circComp s).toContinuousLinearMap‖ ≤ 1 :=
    LinearIsometry.norm_toContinuousLinearMap_le _
  set X : Lp ℂ ∞ circleMeasure →L[ℂ] Weights →L[ℂ] Weights :=
    (ContinuousLinearMap.mul ℂ ℂ).holderL circleMeasure ∞ 2 2 with hXdef
  have hX : ‖X‖ ≤ 1 :=
    (ContinuousLinearMap.norm_holderL_le _).trans (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  have hh : ‖X (multW m)‖ ≤ M := by
    refine (X.le_opNorm_of_le hmult).trans ?_
    nlinarith [norm_nonneg X]
  calc _ ≤ M * 1 := mul_le_mul hh hc (norm_nonneg _) hM0
    _ = M := mul_one _

/-- **Action of the test operator**: if `g = f` a.e., then `Z g = m · (f ∘ circMap s)` a.e. -/
theorem coeFn_rotTest (hm : Continuous m) (hM : ∀ θ, ‖m θ‖ ≤ M) (s : ℝ) {g : Weights}
    {f : ℝ → ℂ} (hgf : (g : ℝ → ℂ) =ᵐ[circleMeasure] f) :
    (rotTest m s g : ℝ → ℂ) =ᵐ[circleMeasure] fun θ => m θ * f (circMap s θ) := by
  have h1 := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (multW m)
    (circComp s g)
  have h2 := Lp.coeFn_compMeasurePreserving g (measurePreserving_circMap s)
  have h3 := (measurePreserving_circMap s).quasiMeasurePreserving.ae_eq_comp hgf
  filter_upwards [h1, h2, h3, coeFn_multW hm hM] with θ e1 e2 e3 e4
  simp only [rotTest, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [ContinuousLinearMap.holderL_apply_apply, e1]
  simp only [ContinuousLinearMap.mul_apply']
  rw [e4]
  congr 1
  rw [circComp_apply, e2]
  exact e3

/-! ## Section 3: the trace of the tested response -/

section FreeQ

variable {τ : ℝ} (F : HabFrame) {η : R3 → ℂ} (hη : Continuous η)
  (hηc : HasCompactSupport η) {e3 : R3} (he3 : ‖e3‖ = 1)
  (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
  (hηr : ∀ᵐ x ∂(volume : Measure R3),
      conj (η x) * η x = 1 ∨ (r x = 0 ∧ V x = 0 ∧ ∀ m, G m x = 0))
  (hr : Integrable (fun x => r x)) (hV : Integrable (fun x => V x))
  (hG : ∀ m, Integrable (fun x => G m x))

include hηr hr hV hG in
/-- **The tested trace**: `trW (rotTest m s ∘ freeQ) = ∫ m(θ) K(circMap s θ, θ) dσ(θ)`. -/
theorem trW_rotTest_freeQ (hm : Continuous m) (hM : ∀ θ, ‖m θ‖ ≤ M) (s : ℝ) :
    Integrable (fun θ => m θ * freeKerQ τ F e3 (fun x => r x) (fun x => V x)
        (fun m x => G m x) (circMap s θ) θ) circleMeasure ∧
      trW (rotTest m s ∘L freeQ (τ := τ) F hη hηc he3 r V G) =
        ∫ θ, m θ * freeKerQ τ F e3 (fun x => r x) (fun x => V x) (fun m x => G m x)
          (circMap s θ) θ ∂circleMeasure := by
  refine trW_freeQ_graph F hη hηc he3 r V G hηr hr hV hG hm.aestronglyMeasurable hM
    (measurable_circMap s) (rotTest m s) fun j x => ?_
  have hk₂ := continuous_circleFreq τ F.neg e3
  exact coeFn_rotTest hm hM s (coeFn_toW (f := fun θ => bJ (habZeta τ F) (circleFreq τ F.neg e3) j θ *
    pw (circleFreq τ F.neg e3 θ) x) ((continuous_bJ hk₂ j).mul (continuous_pw_comp hk₂ x))
    (bound_wave (norm_bJ_free_le F he3 j) x))

end FreeQ

end MathlibExt.Analysis.Scattering.W12RotationTest3D
