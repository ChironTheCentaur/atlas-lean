/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
public import MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D

/-!
# Separation of sources by their far field: the frozen statement (3D)

This is the kill test of the plan "phase retrieval from one sphere" (refining Novikov,
arXiv 1502.02282, Theorem 2.3). The step that plan cannot do without is a **separation lemma**:

> if `s₁` and `s₂` are sources supported in two **disjoint** closed balls and the far field of
> `s₁ + s₂` vanishes on the unit sphere at one wavenumber `k > 0`, then the far field of `s₁`
> alone vanishes (and so does that of `s₂`).

The far field here is the plain Fourier restriction `ω ↦ ∫ e^{-ik⟨y,ω⟩} s(y) dy`, the same
integral as the hypothesis of `rellich_volumePotential3D` on main.

## Contents

* `farFieldInt k s ω`: the far-field integral.
* `PhaselessSeparation`: the frozen statement (a `Prop`), proved elsewhere.
* `phaselessSeparation_hyp_nonempty`: **non-emptiness**: the hypotheses hold for a pair of
  sources that are both nonzero (two non-radiating bumps `(Δ + k²) ψ`), so the statement is not
  about the zero source only.
* `not_phaselessSeparation_of_overlap`: the disjointness hypothesis carries weight: with the two
  balls equal, the statement is false (`s₂ = -s₁`, `s₁` a plane wave on a ball).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessSeparation3D

open MeasureTheory Filter Topology Metric Set
open scoped Laplacian RealInnerProductSpace
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering (R3)

/-- The far-field integral `∫ e^{-ik⟨y,ω⟩} s(y) dy` of a source `s` in direction `ω`. -/
def farFieldInt (k : ℝ) (s : R3 → ℂ) (ω : R3) : ℂ :=
  ∫ y, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * s y

/-- **Frozen statement (separation lemma).** Sources `s₁`, `s₂` (integrable and square
integrable), with `s_j = 0` outside `closedBall c_j r_j` and the two balls disjoint
(`r₁ + r₂ < ‖c₁ - c₂‖`): if the far field of `s₁ + s₂` vanishes on the unit sphere at one
`k > 0`, then so does the far field of `s₁`. -/
def PhaselessSeparation : Prop :=
  ∀ (k : ℝ) (s₁ s₂ : R3 → ℂ) (c₁ c₂ : R3) (r₁ r₂ : ℝ), 0 < k →
    Integrable s₁ → Integrable s₂ → MemLp s₁ 2 → MemLp s₂ 2 →
    (∀ y : R3, r₁ < ‖y - c₁‖ → s₁ y = 0) → (∀ y : R3, r₂ < ‖y - c₂‖ → s₂ y = 0) →
    r₁ + r₂ < ‖c₁ - c₂‖ →
    (∀ ω : R3, ‖ω‖ = 1 → farFieldInt k (s₁ + s₂) ω = 0) →
    ∀ ω : R3, ‖ω‖ = 1 → farFieldInt k s₁ ω = 0

/-! ### Plane waves -/

/-- The plane wave `y ↦ e^{-ik⟨y,ω⟩}` as `exp ∘ L` with `L` continuous `ℝ`-linear. -/
def pwCLM (k : ℝ) (ω : R3) : R3 →L[ℝ] ℂ :=
  (-(Complex.I * (k : ℂ))) • (Complex.ofRealCLM.comp (innerSL ℝ ω))

theorem pwCLM_apply (k : ℝ) (ω y : R3) :
    pwCLM k ω y = -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) := by
  simp [pwCLM, real_inner_comm]

theorem contDiff_planeWave (k : ℝ) (ω : R3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) := by
  have h : (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) =
      fun y => Complex.exp (pwCLM k ω y) := funext fun y => by rw [pwCLM_apply]
  rw [h]
  exact Complex.contDiff_exp.comp (pwCLM k ω).contDiff

/-- `(Δ + k²) e^{-ik⟨·,ω⟩} = 0` for a unit vector `ω`. -/
theorem helmholtz_planeWave (k : ℝ) {ω : R3} (hω : ‖ω‖ = 1) (x : R3) :
    Δ (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) x +
      (k : ℂ) ^ 2 * Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, ω⟫ : ℂ))) = 0 := by
  have h : (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) =
      fun y => Complex.exp (pwCLM k ω y) := funext fun y => by rw [pwCLM_apply]
  rw [h, FaddeevCGOInversion3D.laplacian_cexp_clm (pwCLM k ω) (EuclideanSpace.basisFun (Fin 3) ℝ)
    x, pwCLM_apply]
  have hsum : ∑ j : Fin 3, (pwCLM k ω (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 =
      -((k : ℂ) ^ 2) := by
    have hterm : ∀ j : Fin 3, (pwCLM k ω (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 =
        -((k : ℂ) ^ 2) * ((⟪ω, EuclideanSpace.basisFun (Fin 3) ℝ j⟫ *
          ⟪EuclideanSpace.basisFun (Fin 3) ℝ j, ω⟫ : ℝ) : ℂ) := by
      intro j
      rw [pwCLM_apply, real_inner_comm ω]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum,
      OrthonormalBasis.sum_inner_mul_inner, real_inner_self_eq_norm_sq, hω]
    simp
  rw [hsum]
  ring

/-! ### Non-radiating bumps -/

/-- A real bump centred at `c`, as a complex function. -/
def bumpC {c : R3} (f : ContDiffBump c) : R3 → ℂ := fun x => ((f x : ℝ) : ℂ)

theorem contDiff_bumpC {c : R3} (f : ContDiffBump c) {n : ℕ∞} :
    ContDiff ℝ n (bumpC f) :=
  Complex.ofRealCLM.contDiff.comp (f.contDiff (n := n))

theorem contDiff_two_bumpC {c : R3} (f : ContDiffBump c) : ContDiff ℝ 2 (bumpC f) :=
  contDiff_two_of_top (contDiff_bumpC f)

theorem tsupport_bumpC {c : R3} (f : ContDiffBump c) : tsupport (bumpC f) = closedBall c f.rOut := by
  have : Function.support (bumpC f) = Function.support f := by
    ext x; simp [bumpC]
  rw [tsupport, this, ← tsupport, f.tsupport_eq]

theorem hasCompactSupport_bumpC {c : R3} (f : ContDiffBump c) : HasCompactSupport (bumpC f) := by
  rw [HasCompactSupport, tsupport_bumpC]
  exact isCompact_closedBall c f.rOut

/-- The non-radiating source `(Δ + k²) ψ` of a bump `ψ`. -/
def nrSource (k : ℝ) {c : R3} (f : ContDiffBump c) : R3 → ℂ :=
  fun x => Δ (bumpC f) x + (k : ℂ) ^ 2 * bumpC f x

theorem continuous_nrSource (k : ℝ) {c : R3} (f : ContDiffBump c) : Continuous (nrSource k f) :=
  (continuous_laplacian (contDiff_two_bumpC f)).add
    (continuous_const.mul (contDiff_two_bumpC f).continuous)

theorem nrSource_eq_zero (k : ℝ) {c : R3} (f : ContDiffBump c) {y : R3} (hy : f.rOut < ‖y - c‖) :
    nrSource k f y = 0 := by
  have hy' : y ∉ tsupport (bumpC f) := by
    rw [tsupport_bumpC, mem_closedBall, dist_eq_norm, not_le]; exact hy
  rw [nrSource, laplacian_eq_zero_of_notMem_tsupport hy', image_eq_zero_of_notMem_tsupport hy',
    mul_zero, add_zero]

theorem hasCompactSupport_nrSource (k : ℝ) {c : R3} (f : ContDiffBump c) :
    HasCompactSupport (nrSource k f) := by
  refine HasCompactSupport.intro (isCompact_closedBall c f.rOut) fun y hy => ?_
  rw [mem_closedBall, dist_eq_norm, not_le] at hy
  exact nrSource_eq_zero k f hy

theorem integrable_nrSource (k : ℝ) {c : R3} (f : ContDiffBump c) : Integrable (nrSource k f) :=
  (continuous_nrSource k f).integrable_of_hasCompactSupport (hasCompactSupport_nrSource k f)

theorem memLp_nrSource (k : ℝ) {c : R3} (f : ContDiffBump c) : MemLp (nrSource k f) 2 :=
  (continuous_nrSource k f).memLp_of_hasCompactSupport (hasCompactSupport_nrSource k f)

/-- A bump source `(Δ + k²) ψ` radiates nothing. -/
theorem farFieldInt_nrSource (k : ℝ) {c : R3} (f : ContDiffBump c) {ω : R3} (hω : ‖ω‖ = 1) :
    farFieldInt k (nrSource k f) ω = 0 := by
  have h := integral_mul_helmholtz_of_eig (contDiff_planeWave k ω) (contDiff_two_bumpC f)
    (hasCompactSupport_bumpC f) k 0 fun x => by rw [helmholtz_planeWave k hω x]; ring
  rw [neg_zero, zero_mul] at h
  simpa [farFieldInt, nrSource] using h

/-- The bump source is not the zero function: its integral is `k² ∫ ψ > 0`. -/
theorem nrSource_ne_zero {k : ℝ} (hk : 0 < k) {c : R3} (f : ContDiffBump c) :
    nrSource k f ≠ 0 := by
  intro h0
  have hΔ : ∫ x, Δ (bumpC f) x = 0 := by
    have h := integral_mul_laplacian_eq (E := fun _ : R3 => (1 : ℂ)) contDiff_const
      (contDiff_two_bumpC f) (hasCompactSupport_bumpC f)
    simpa using h
  have hi1 : Integrable (Δ (bumpC f)) :=
    (continuous_laplacian (contDiff_two_bumpC f)).integrable_of_hasCompactSupport
      (hasCompactSupport_laplacian (hasCompactSupport_bumpC f))
  have hi2 : Integrable (fun x => (k : ℂ) ^ 2 * bumpC f x) :=
    ((contDiff_two_bumpC f).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_bumpC f)).const_mul _
  have hint : ∫ x, nrSource k f x = (k : ℂ) ^ 2 * ((∫ x, f x : ℝ) : ℂ) := by
    rw [show (∫ x, nrSource k f x) = ∫ x, (Δ (bumpC f) x + (k : ℂ) ^ 2 * bumpC f x) from rfl,
      integral_add hi1 hi2, hΔ, zero_add, integral_const_mul]
    congr 1
    exact integral_ofReal
  have hpos : 0 < ∫ x, f x := f.integral_pos
  have h1 : ∫ x, nrSource k f x = 0 := by rw [h0]; simp
  rw [hint] at h1
  have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hk.ne')
  have := (mul_eq_zero.1 h1).resolve_left hk2
  exact hpos.ne' (Complex.ofReal_eq_zero.1 this)

/-! ### Non-emptiness and the role of disjointness -/

/-- **Non-emptiness:** at every `k > 0` there are two nonzero sources, in disjoint balls, whose
summed far field vanishes; every hypothesis of `PhaselessSeparation` holds for them. -/
theorem phaselessSeparation_hyp_nonempty {k : ℝ} (hk : 0 < k) :
    ∃ (s₁ s₂ : R3 → ℂ) (c₁ c₂ : R3) (r₁ r₂ : ℝ),
      s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ Integrable s₁ ∧ Integrable s₂ ∧ MemLp s₁ 2 ∧ MemLp s₂ 2 ∧
      (∀ y : R3, r₁ < ‖y - c₁‖ → s₁ y = 0) ∧ (∀ y : R3, r₂ < ‖y - c₂‖ → s₂ y = 0) ∧
      r₁ + r₂ < ‖c₁ - c₂‖ ∧
      (∀ ω : R3, ‖ω‖ = 1 → farFieldInt k (s₁ + s₂) ω = 0) := by
  set c₂ : R3 := (3 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0
  let f₁ : ContDiffBump (0 : R3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f₂ : ContDiffBump c₂ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨nrSource k f₁, nrSource k f₂, 0, c₂, 1, 1, nrSource_ne_zero hk f₁,
    nrSource_ne_zero hk f₂, integrable_nrSource k f₁, integrable_nrSource k f₂,
    memLp_nrSource k f₁, memLp_nrSource k f₂, fun y hy => nrSource_eq_zero k f₁ hy,
    fun y hy => nrSource_eq_zero k f₂ hy, ?_, fun ω hω => ?_⟩
  · rw [zero_sub, norm_neg, norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0]
    norm_num
  · have hpw : ∀ {c : R3} (f : ContDiffBump c), Integrable (fun y : R3 =>
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * nrSource k f y) := fun f =>
      ((contDiff_planeWave k ω (n := 0)).continuous.mul
        (continuous_nrSource k f)).integrable_of_hasCompactSupport
        (hasCompactSupport_nrSource k f).mul_left
    rw [farFieldInt]
    simp only [Pi.add_apply, mul_add]
    rw [integral_add (hpw f₁) (hpw f₂)]
    have h1 := farFieldInt_nrSource k f₁ hω
    have h2 := farFieldInt_nrSource k f₂ hω
    rw [farFieldInt] at h1 h2
    rw [h1, h2, add_zero]

/-- A plane wave on the closed unit ball. -/
def pwBall (k : ℝ) (ω₀ : R3) : R3 → ℂ :=
  (closedBall (0 : R3) 1).indicator fun y => Complex.exp (Complex.I * (k : ℂ) * (⟪y, ω₀⟫ : ℂ))

/-- **Disjointness carries weight.** Without `r₁ + r₂ < ‖c₁ - c₂‖` the statement is false: take
`c₁ = c₂ = 0`, `r₁ = r₂ = 1`, `s₁` a plane wave on the unit ball and `s₂ = -s₁`. -/
theorem not_phaselessSeparation_of_overlap (k : ℝ) :
    ¬ ∀ (s₁ s₂ : R3 → ℂ) (c₁ c₂ : R3) (r₁ r₂ : ℝ),
      Integrable s₁ → Integrable s₂ → MemLp s₁ 2 → MemLp s₂ 2 →
      (∀ y : R3, r₁ < ‖y - c₁‖ → s₁ y = 0) → (∀ y : R3, r₂ < ‖y - c₂‖ → s₂ y = 0) →
      (∀ ω : R3, ‖ω‖ = 1 → farFieldInt k (s₁ + s₂) ω = 0) →
      ∀ ω : R3, ‖ω‖ = 1 → farFieldInt k s₁ ω = 0 := by
  intro H
  set ω₀ : R3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hω₀ : ‖ω₀‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  set s := pwBall k ω₀
  have hcont : Continuous fun y : R3 => Complex.exp (Complex.I * (k : ℂ) * (⟪y, ω₀⟫ : ℂ)) := by
    fun_prop
  have hs1 : IntegrableOn (fun y : R3 => Complex.exp (Complex.I * (k : ℂ) * (⟪y, ω₀⟫ : ℂ)))
      (closedBall (0 : R3) 1) :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hint : Integrable s := (integrable_indicator_iff measurableSet_closedBall).2 hs1
  have hbd : ∀ y, ‖s y‖ ≤ 1 := fun y => by
    rw [show s y = pwBall k ω₀ y from rfl, pwBall]
    by_cases hy : y ∈ closedBall (0 : R3) 1
    · rw [indicator_of_mem hy, show Complex.I * (k : ℂ) * (⟪y, ω₀⟫ : ℂ) =
          ((k * ⟪y, ω₀⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    · rw [indicator_of_notMem hy, norm_zero]; norm_num
  have hL2 : MemLp s 2 := by
    have hm : MeasurableSet (closedBall (0 : R3) 1) := measurableSet_closedBall
    have : IsFiniteMeasure ((volume : Measure R3).restrict (closedBall (0 : R3) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    refine (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 ?_
    refine MemLp.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
    rw [show Complex.I * (k : ℂ) * (⟪y, ω₀⟫ : ℂ) = ((k * ⟪y, ω₀⟫ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hsupp : ∀ y : R3, (1 : ℝ) < ‖y - 0‖ → s y = 0 := fun y hy => by
    rw [sub_zero] at hy
    exact indicator_of_notMem (by rw [mem_closedBall, dist_zero_right]; exact not_le.2 hy) _
  have hconc := H s (-s) 0 0 1 1 hint hint.neg hL2 hL2.neg hsupp
    (fun y hy => by rw [Pi.neg_apply, hsupp y hy, neg_zero])
    (fun ω _ => by simp [farFieldInt]) ω₀ hω₀
  have hpt : (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω₀⟫ : ℂ))) * s y) =
      (closedBall (0 : R3) 1).indicator fun _ => (1 : ℂ) := by
    funext y
    by_cases hy : y ∈ closedBall (0 : R3) 1
    · rw [show s y = pwBall k ω₀ y from rfl, pwBall, indicator_of_mem hy, indicator_of_mem hy,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    · rw [show s y = pwBall k ω₀ y from rfl, pwBall, indicator_of_notMem hy,
        indicator_of_notMem hy, mul_zero]
  rw [farFieldInt, hpt, integral_indicator_const _ (measurableSet_closedBall : MeasurableSet (closedBall (0 : R3) 1))] at hconc
  have hpos : 0 < (volume (closedBall (0 : R3) 1)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne
  rw [measureReal_def] at hconc
  have : ((volume (closedBall (0 : R3) 1)).toReal : ℂ) = 0 := by simpa using hconc
  exact hpos.ne' (Complex.ofReal_eq_zero.1 this)

end MathlibExt.Analysis.Scattering.PhaselessSeparation3D
