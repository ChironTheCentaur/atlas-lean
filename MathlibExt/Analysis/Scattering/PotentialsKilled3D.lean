/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.ScatTensorDefs3D

/-!
# The X-ray transform kills potentials (rung 3e)

Let `fam` be a geodesic curve family of a `ScatChart`, `v` a one-form whose conjugated field
`w = e^{F/x} v` is `C¹`, and `f(t) = ⟨γ̇(t), w(γ t)⟩`. Along a curve that is in the region
exactly for `t ∈ (a, b)`, the base-point-weighted ray transform of the potential `dsF v` is the
boundary term `BF (dsF v) = e^{-F/x(z)} (f b - f a)`, by the fundamental theorem of calculus.

`ScatChart` has no named interior boundary, so `∂_int Ω` is represented here by the two exit
points `γ a`, `γ b` of the curve: the hypothesis that the curve leaves the region only through
`∂_int Ω` is that it is in the region exactly on `(a, b)`, and `w = 0` on `∂_int Ω` enters as
`v (γ a) = v (γ b) = 0`.

Main results:
* `BF_dsF_eq_sub`: the boundary-term formula.
* `BF_dsF_eq_zero_of_exit`: if `v` vanishes at both exit points, `BF (dsF v) = 0`.
* `control_BF_ne_zero`: the boundary condition is needed. On the model chart with
  `a₁ = a₂ = 1, b = 0`, the constant field `v = e₀` (nonzero at the exits) has
  `BF (dsF v) = 4 e^{-F} ≠ 0` along the parabolic ray from `-e₀` with `lam = θ = 0`, which is in
  the region exactly for `t ∈ (-1, 1)`.
* `potSpace_killed`: every continuous linear map `I` on `L2F r` that extends `BF` on the test
  potentials (it vanishes on a class `dsF v` whenever `BF (dsF v)` vanishes identically) kills
  all of `potSpace`, for a geodesic family whose curves leave each compact subset of the region.
  The continuity of `I` (the `L²` bound of the ray transform) is a hypothesis.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145) and G. Uhlmann, A. Vasy (Invent. Math. 205 (2016))
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate InnerProductSpace
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D (parabolicRay parabolicShift)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)

namespace MathlibExt.Analysis.Scattering.PotentialsKilled3D

/-- The conjugated field `e^{F/x} v`. -/
def conjF (ch : ScatChart) (F : ℝ) (v : E3 → Vec3C) (y : E3) : Vec3C :=
  ((rexp (F / ch.x y) : ℝ) : ℂ) • v y

variable {ch : ScatChart} (fam : CurveFamily ch)

/-- The primitive `f(t) = ⟨γ̇(t), e^{F/x} v (γ t)⟩` along a curve. -/
def prim (F : ℝ) (v : E3 → Vec3C) (z : E3) (lam θ t : ℝ) : ℂ :=
  ∑ k, ((fam.vel z lam θ t k : ℝ) : ℂ) * conjF ch F v (fam.γ z lam θ t) k

/-- **The boundary-term formula.** Along a geodesic that is in the region exactly for
`t ∈ (a, b)`, `BF (dsF v) = e^{-F/x(z)} (f b - f a)`, for any `v` with `e^{F/x} v` of class
`C¹`. -/
theorem BF_dsF_eq_sub (hg : fam.IsGeodesic) (F : ℝ) {v : E3 → Vec3C}
    (hw : ∀ k, ContDiff ℝ 1 fun y => conjF ch F v y k) {z : E3} {lam θ a b : ℝ} (hab : a ≤ b)
    (hin : ∀ t, fam.γ z lam θ t ∈ ch.region ↔ t ∈ Ioo a b) :
    fam.BF F (ch.dsF F v) z lam θ =
      ((rexp (-F / ch.x z) : ℝ) : ℂ) * (prim fam F v z lam θ b - prim fam F v z lam θ a) := by
  set γ := fam.γ z lam θ with hγ
  set vel := fam.vel z lam θ with hvel
  set w : E3 → Vec3C := conjF ch F v with hw'
  have hwd : ∀ k, Differentiable ℝ fun y => w y k := fun k => (hw k).differentiable one_ne_zero
  have hγd : ∀ t, HasDerivAt γ (∑ i, vel t i • ch.frame (γ t) i) t := fam.hasDerivAt_γ z lam θ
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγd t).continuousAt
  have hvc : Continuous vel := continuous_iff_continuousAt.2 fun t => (hg z lam θ t).continuousAt
  have hvk : ∀ i, Continuous fun t => vel t i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hvc
  set acc : Fin 3 → ℝ → ℝ := fun k t => -∑ i, ∑ j, ch.Γ (γ t) k i j * vel t i * vel t j with hacc
  set f : ℝ → ℂ := fun t => ∑ k, ((vel t k : ℝ) : ℂ) * w (γ t) k with hf
  set f' : ℝ → ℂ := fun t => ∑ k, (((acc k t : ℝ) : ℂ) * w (γ t) k +
    ((vel t k : ℝ) : ℂ) * fderiv ℝ (fun y => w y k) (γ t) (∑ i, vel t i • ch.frame (γ t) i))
    with hf'
  have hderiv : ∀ t, HasDerivAt f (f' t) t := fun t => by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 : HasDerivAt (fun t => vel t k) (acc k t) t := by
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t (hg z lam θ t)
    exact h1.ofReal_comp.mul ((hwd k (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t))
  have hwc : ∀ k, Continuous fun t => w (γ t) k := fun k => (hw k).continuous.comp hγc
  have hf'c : Continuous f' := by
    refine continuous_finsetSum _ fun k _ => ?_
    have hΓ : ∀ i j, Continuous fun t => ch.Γ (γ t) k i j := fun i j =>
      (ch.contDiff_Γ k i j).continuous.comp hγc
    have hacc_c : Continuous (acc k) := (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((hΓ i j).mul (hvk i)).mul (hvk j)).neg
    have hdir : Continuous fun t => ∑ i, vel t i • ch.frame (γ t) i :=
      continuous_finsetSum _ fun i _ =>
        (hvk i).smul (((ch.contDiff_frame i).continuous).comp hγc)
    exact ((Complex.continuous_ofReal.comp hacc_c).mul (hwc k)).add
      ((Complex.continuous_ofReal.comp (hvk k)).mul
        ((((hw k).continuous_fderiv one_ne_zero).comp hγc).clm_apply hdir))
  -- the integrand is `e^{-F/x(z)} f'` on `(a, b)` and `0` elsewhere
  have hpt : ∀ t, ch.region.indicator (fun _ => (1 : ℂ)) (γ t) *
      ((rexp (F / ch.x (γ t) - F / ch.x z) : ℝ) : ℂ) *
      ⟪symPair (vel t), ch.dsF F v (γ t)⟫_ℂ =
      (Ioo a b).indicator (fun t => ((rexp (-F / ch.x z) : ℝ) : ℂ) * f' t) t := by
    intro t
    by_cases ht : t ∈ Ioo a b
    swap
    · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht ((hin t).1 h))]; simp
    rw [indicator_of_mem ht, indicator_of_mem ((hin t).2 ht), one_mul]
    have hsym := ch.dsym_symm w (γ t)
    simp only [ScatChart.dsF, inner_smul_right, symPair]
    rw [show (fun z => ((rexp (F / ch.x z) : ℝ) : ℂ) • v z) = w from rfl]
    rw [inner_toSym6 (fun i j => ((vel t i * vel t j : ℝ) : ℂ)) (fun i j => by rw [mul_comm])]
    simp only [unsym_toSym6 hsym, Complex.conj_ofReal]
    have hex : rexp (F / ch.x (γ t) - F / ch.x z) * rexp (-F / ch.x (γ t)) =
        rexp (-F / ch.x z) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hf', map_sum, map_smul, Complex.real_smul]
    simp only [hacc, ScatChart.dsym, ScatChart.frameD, ScatChart.Γs, Fin.sum_univ_three]
    rw [← hex]
    push_cast
    ring
  have hFTC : ∫ t in a..b, f' t = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hf'c.intervalIntegrable a b)
  unfold CurveFamily.BF
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_indicator measurableSet_Ioo,
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    hFTC]
  rfl

/-- **Potentials are killed on curves leaving through `∂_int Ω`.** If `e^{F/x} v` is `C¹` and
`v` vanishes at the two exit points of a geodesic that is in the region exactly on `(a, b)`, then
`BF (dsF v) = 0` there. -/
theorem BF_dsF_eq_zero_of_exit (hg : fam.IsGeodesic) (F : ℝ) {v : E3 → Vec3C}
    (hw : ∀ k, ContDiff ℝ 1 fun y => conjF ch F v y k) {z : E3} {lam θ a b : ℝ} (hab : a ≤ b)
    (hin : ∀ t, fam.γ z lam θ t ∈ ch.region ↔ t ∈ Ioo a b)
    (ha : v (fam.γ z lam θ a) = 0) (hb : v (fam.γ z lam θ b) = 0) :
    fam.BF F (ch.dsF F v) z lam θ = 0 := by
  rw [BF_dsF_eq_sub fam hg F hw hab hin]
  simp [prim, conjF, ha, hb]

/-! ## The control: a field that is nonzero at `∂_int Ω` -/

/-- The control field: the constant one-form `e₀`, nonzero at every exit point. -/
def ctrlV (_ : E3) : Vec3C := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)

/-- The base point `-e₀` of the control curve. -/
def ctrlZ : E3 := (-1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

lemma conjF_ctrl (F : ℝ) (y : E3) (k : Fin 3) :
    conjF (modelChart 1 1 0) F ctrlV y k =
      ((rexp (-(F * y 0)) : ℝ) : ℂ) * (EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : Vec3C) k := by
  simp [conjF, ctrlV, modelChart_div_x]

lemma contDiff_conjF_ctrl (F : ℝ) (k : Fin 3) :
    ContDiff ℝ 1 fun y => conjF (modelChart 1 1 0) F ctrlV y k := by
  simp only [conjF_ctrl]
  refine ContDiff.mul ?_ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).neg.exp)

lemma ctrl_γ0 (χ : ℝ → ℝ) (t : ℝ) :
    ((modelFamily 1 1 0 χ).γ ctrlZ 0 0 t) 0 = t ^ 2 - 1 := by
  simp [modelFamily, parabolicRay, parabolicShift, ctrlZ, bendForm]
  ring

lemma ctrl_in (χ : ℝ → ℝ) (t : ℝ) :
    (modelFamily 1 1 0 χ).γ ctrlZ 0 0 t ∈ (modelChart 1 1 0).region ↔ t ∈ Ioo (-1) 1 := by
  change ((modelFamily 1 1 0 χ).γ ctrlZ 0 0 t) 0 < 0 ↔ _
  rw [ctrl_γ0, mem_Ioo, sub_neg, ← abs_lt, sq_lt_one_iff_abs_lt_one]

lemma ctrl_prim (χ : ℝ → ℝ) (F t : ℝ) :
    prim (modelFamily 1 1 0 χ) F ctrlV ctrlZ 0 0 t =
      2 * t * ((rexp (-(F * (t ^ 2 - 1))) : ℝ) : ℂ) := by
  simp only [prim, conjF_ctrl, ctrl_γ0, Fin.sum_univ_three]
  simp [modelFamily, parabolicVel, bendForm]

/-- **The control.** Without the boundary condition the conclusion fails: the constant field
`e₀` has `BF (dsF e₀) = 4 e^{-F} ≠ 0` along the model ray from `-e₀` (`lam = θ = 0`), which
leaves the region only through `{z₀ = 0}`. -/
theorem control_BF (χ : ℝ → ℝ) (F : ℝ) :
    (modelFamily 1 1 0 χ).BF F ((modelChart 1 1 0).dsF F ctrlV) ctrlZ 0 0 =
      4 * ((rexp (-F) : ℝ) : ℂ) := by
  rw [BF_dsF_eq_sub (modelFamily 1 1 0 χ) (modelFamily_isGeodesic 1 1 0 χ) F
    (contDiff_conjF_ctrl F) (by norm_num) (ctrl_in χ), ctrl_prim, ctrl_prim]
  have hz : -F / (modelChart 1 1 0).x ctrlZ = -F := by
    rw [modelChart_div_x]; simp [ctrlZ]
  rw [hz]
  norm_num
  ring

theorem control_BF_ne_zero (χ : ℝ → ℝ) (F : ℝ) :
    (modelFamily 1 1 0 χ).BF F ((modelChart 1 1 0).dsF F ctrlV) ctrlZ 0 0 ≠ 0 := by
  rw [control_BF]
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

/-- The control field is nonzero at the exit points, so `BF_dsF_eq_zero_of_exit` does not
apply to it. -/
theorem ctrlV_ne_zero (y : E3) : ctrlV y ≠ 0 := by
  intro h
  have := congrArg (fun u : Vec3C => u 0) h
  simp [ctrlV] at this

/-! ## Extension to `potSpace` -/

/-- **The extended transform kills `potSpace`.** Let `fam` be a geodesic family whose curves
leave every compact subset of the region, and `I` a continuous linear map on `L2F r` that
extends `BF` on the test potentials: `I f = 0` for a class `f` of `dsF v` (`v` a test one-form)
whenever `BF (dsF v)` vanishes identically. Then `I` vanishes on `potSpace`. -/
theorem potSpace_killed (hg : fam.IsGeodesic) (F r : ℝ)
    (hesc : ∀ K : Set E3, IsCompact K → K ⊆ ch.region → ∀ z lam θ,
      ∃ T, ∀ t, T < |t| → fam.γ z lam θ t ∉ K)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (I : ch.L2F r →L[ℂ] Y)
    (hI : ∀ v, ch.IsTestField v → ∀ f : ch.L2F r,
      (f : E3 → Sym6) =ᵐ[ch.measureF r] ch.dsF F v →
      (∀ z lam θ, fam.BF F (ch.dsF F v) z lam θ = 0) → I f = 0)
    {p : ch.L2F r} (hp : p ∈ ch.potSpace F r) : I p = 0 := by
  have hle : ch.potSpace F r ≤ LinearMap.ker (I : ch.L2F r →ₗ[ℂ] Y) := by
    refine Submodule.topologicalClosure_minimal _ ?_ I.isClosed_ker
    refine Submodule.span_le.2 ?_
    rintro f ⟨v, hv, hf⟩
    exact hI v hv f hf fun z lam θ =>
      fam.BF_dsF_eq_zero hg F hv (hesc _ hv.2.1 hv.2.2 z lam θ)
  exact hle hp

end MathlibExt.Analysis.Scattering.PotentialsKilled3D
