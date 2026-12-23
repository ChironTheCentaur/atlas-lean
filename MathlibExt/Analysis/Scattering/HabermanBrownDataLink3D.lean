/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
public import MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D

/-!
# AH93 data link D2: Brown's `u = γ^{-1/2} v` in `H¹(Q_L)` and the box Alessandrini zero

Haberman 2015 Lemma 7.1 (after Brown 2003) compares the two potentials through the solutions
`u_i = γ_i^{-1/2} v_i` of the conductivity equations. This file supplies the box half:

* `hasWeakGrad_indicator_box`: for `e ∈ C²` vanishing on `∂Q_L`, `1_Q e` has weak gradient
  `1_Q ∇e` on `ℝ³` (box integration by parts from `embH1`).
* `toH1Box3` (P3c): a function with `u, ∇u ∈ L²_loc` and a weak gradient on `ℝ³` restricts to an
  element of `H1Box3 L` with jet `(u, ∇u)`; `box_ibp_of_hasWeakGrad` is the identity it needs
  (weak product rule with `1_Q φ`, then a smooth cutoff equal to `1` near the box).
* `isWeakHarmonicMeas_toH1Box3` (P4a): `∫_Q γ ⟪∇u, ∇e⟫ = 0` on the `C²` generators of `H¹₀`
  gives weak harmonicity (closure by continuity of the energy form).
* `HabCond.brownU`, `box_conductivity`: for `g = c₀ + g₀` (`HabCond`, D1) and a solution
  `v` of `Δv = q_a v`, `u = g⁻¹ v` has gradient `g⁻¹(∇v - v a)` and is weakly `g²`-harmonic in
  the box (D1's `habWeakSolR_conductivity` with the test `1_Q e`).
* `habermanCollarWronskianZero_of_boxZero`: with `g₀₁ = g₀₂` and `a₁ = a₂ = 0` off a compact
  `K ⊆ Q_L`, `HabermanBoxAlessandriniZero` (#1078) gives `HabermanCollarWronskianZero` (#1112),
  through D1's `habWronskian_eq_neg_conductivity`.
* `habermanCollarWronskianZero_of_equalDtN`, `habermanCGOModel_of_equalDtN`: the same from equal
  weak `H¹(Q_L)` DtN data, conditional only on `BoxC2Dense` (#1078) and, for the CGO model,
  `HabermanCGOSolutionsX`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D

open MeasureTheory Filter Topology Metric
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D

/-! ## Section 1: the box indicator of a `C²` function vanishing on `∂Q_L` -/

/-- Pointwise inner product of `jet4 u x` with `ibpTestVec φ j x` (public copy). -/
theorem inner_jet4_ibpTestVec' (u φ : R3 → ℝ) (j : Fin 3) (x : R3) :
    inner ℝ (jet4 u x) (ibpTestVec φ j x) = u x * gradVec φ x j + gradVec u x j * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, jet4, ibpTestVec,
    WithLp.ofLp_toLp, h1, h2, h3, Fin.cases_zero, Fin.cases_succ]
  fin_cases j <;> simp [Fin.succ] <;> ring

/-- Box integration by parts, any `C¹` `φ` against a `C²` `e` vanishing on `∂Q_L`. -/
theorem box_ibp_of_vanishes {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : ContDiff ℝ 2 e)
    (hb : VanishesBoxBdryR L e) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (j : Fin 3) :
    ∫ x in boxSetND b3 L, (φ x * gradVec e x j + gradVec φ x j * e x) = 0 := by
  have h := (embH1 L hL φ hφ).2 e he hb j
  rw [MeasureTheory.L2.inner_def] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L
      (continuous_ibpTestVec (he.of_le (by norm_num)) j)).coeFn_toLp] with x hx1 hx2
  change _ = inner ℝ (((memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).toLp (jet4 φ)) x)
    ((ibpTestLp L e (he.of_le (by norm_num)) j) x)
  dsimp only [ibpTestLp]
  rw [hx1, hx2, inner_jet4_ibpTestVec']

/-- A linear functional on `ℝ³` in coordinates. -/
theorem clm_apply_eq_sum (f : R3 →L[ℝ] ℝ) (v : R3) :
    f v = ∑ j : Fin 3, v j * f (EuclideanSpace.single j 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp [map_sum]

theorem integrable_on_box_of_continuous {L : ℝ} {f : R3 → ℝ} (hf : Continuous f) :
    Integrable f (μBox3 L) :=
  (memLp_two_μBox3_of_continuous L hf).integrable (by norm_num)

/-- The box indicator `1_Q e` of a `C²` function vanishing on `∂Q_L` has weak gradient
`1_Q ∇e` on all of `ℝ³`. -/
theorem hasWeakGrad_indicator_box {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : ContDiff ℝ 2 e)
    (hb : VanishesBoxBdryR L e) :
    HasWeakGrad ((boxSetND b3 L).indicator e) ((boxSetND b3 L).indicator (gradient e)) := by
  intro φ hφ hφc v
  have hQ := measurableSet_boxSetND b3 L
  have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hce : ∀ j : Fin 3, Continuous fun x => gradVec e x j := fun j =>
    continuous_gradVec_coord_h1 he1 j
  have hcφ : ∀ j : Fin 3, Continuous fun x => gradVec φ x j := fun j =>
    continuous_gradVec_coord_h1 hφ1 j
  have key : ∀ j : Fin 3, ∫ x in boxSetND b3 L, e x * gradVec φ x j =
      -∫ x in boxSetND b3 L, gradVec e x j * φ x := by
    intro j
    have h := box_ibp_of_vanishes hL he hb hφ1 j
    rw [integral_add (f := fun x => φ x * gradVec e x j) (g := fun x => gradVec φ x j * e x)
      (integrable_on_box_of_continuous (hφ.continuous.mul (hce j)))
      (integrable_on_box_of_continuous ((hcφ j).mul he.continuous))] at h
    have e1 : ∫ x in boxSetND b3 L, e x * gradVec φ x j =
        ∫ x in boxSetND b3 L, gradVec φ x j * e x := by
      congr 1; funext x; ring
    have e2 : ∫ x in boxSetND b3 L, gradVec e x j * φ x =
        ∫ x in boxSetND b3 L, φ x * gradVec e x j := by
      congr 1; funext x; ring
    rw [e1, e2]; linarith
  have hL1 : (fun x => (boxSetND b3 L).indicator e x * fderiv ℝ φ x v) =
      (boxSetND b3 L).indicator fun x => ∑ j : Fin 3, v j * (e x * gradVec φ x j) := by
    funext x
    by_cases hx : x ∈ boxSetND b3 L
    · simp only [Set.indicator_of_mem hx]
      rw [clm_apply_eq_sum (fderiv ℝ φ x) v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold gradVec; ring
    · simp [Set.indicator_of_notMem hx]
  have hR1 : (fun x => inner ℝ ((boxSetND b3 L).indicator (gradient e) x) v * φ x) =
      (boxSetND b3 L).indicator fun x => ∑ j : Fin 3, v j * (gradVec e x j * φ x) := by
    funext x
    by_cases hx : x ∈ boxSetND b3 L
    · simp only [Set.indicator_of_mem hx]
      rw [inner_gradient_eq_fderiv, clm_apply_eq_sum (fderiv ℝ e x) v, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold gradVec; ring
    · simp [Set.indicator_of_notMem hx]
  rw [hL1, hR1, integral_indicator hQ, integral_indicator hQ,
    integral_finsetSum _ fun j _ =>
      (integrable_on_box_of_continuous (L := L) (f := fun x => e x * gradVec φ x j)
        (he.continuous.mul (hcφ j))).const_mul (v j),
    integral_finsetSum _ fun j _ =>
      (integrable_on_box_of_continuous (L := L) (f := fun x => gradVec e x j * φ x)
        ((hce j).mul hφ.continuous)).const_mul (v j),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_const_mul, key j]; ring

theorem continuous_gradient_of_C1 {e : R3 → ℝ} (he : ContDiff ℝ 1 e) : Continuous (gradient e) :=
  (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (he.continuous_fderiv one_ne_zero)

theorem hasCompactSupport_indicator_box (L : ℝ) {E : Type*} [NormedAddCommGroup E]
    (f : R3 → E) : HasCompactSupport ((boxSetND b3 L).indicator f) :=
  HasCompactSupport.intro (isCompact_closedBox3 L) fun _ hx =>
    Set.indicator_of_notMem (fun h => hx (boxSetND_subset_closedBox3 L h)) f

theorem memLp_indicator_box (L : ℝ) {E : Type*} [NormedAddCommGroup E] {f : R3 → E}
    (hf : Continuous f) : MemLp ((boxSetND b3 L).indicator f) 2 volume :=
  (memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet).2
    (memLp_two_μBox3_of_continuous L hf)

theorem exists_bound_indicator_box (L : ℝ) {f : R3 → ℝ} (hf : Continuous f) :
    ∃ M, ∀ x, |(boxSetND b3 L).indicator f x| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ boxSetND b3 L
  · rw [Set.indicator_of_mem hx, ← Real.norm_eq_abs]
    exact (hC x (boxSetND_subset_closedBox3 L hx)).trans (le_max_left _ _)
  · rw [Set.indicator_of_notMem hx, abs_zero]; exact le_max_right _ _

/-- The test-function package for `1_Q e`, as `HabWeakSolR.apply_weak` and the conductivity
form take it. -/
theorem indicator_box_test {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : ContDiff ℝ 2 e)
    (hb : VanishesBoxBdryR L e) :
    Integrable ((boxSetND b3 L).indicator e) volume ∧
      (∃ M, ∀ x, |(boxSetND b3 L).indicator e x| ≤ M) ∧
      HasCompactSupport ((boxSetND b3 L).indicator e) ∧
      MemLp ((boxSetND b3 L).indicator (gradient e)) 2 volume ∧
      HasCompactSupport ((boxSetND b3 L).indicator (gradient e)) ∧
      HasWeakGrad ((boxSetND b3 L).indicator e) ((boxSetND b3 L).indicator (gradient e)) := by
  have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  refine ⟨(integrable_indicator_iff (measurableSet_boxSetND b3 L)).2
      (integrable_on_box_of_continuous he.continuous),
    exists_bound_indicator_box L he.continuous, hasCompactSupport_indicator_box L e,
    memLp_indicator_box L (continuous_gradient_of_C1 he1),
    hasCompactSupport_indicator_box L _, hasWeakGrad_indicator_box hL he hb⟩

/-! ## Section 2: an element of `H¹(Q_L)` from a weak gradient on `ℝ³` (P3c) -/

/-- The jet `(u, ∂₀u, ∂₁u, ∂₂u)` of a function with a given gradient field. -/
noncomputable def jetW (u : R3 → ℝ) (du : R3 → R3) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => du x j) k)

theorem inner_jetW_ibpTestVec (u : R3 → ℝ) (du : R3 → R3) (φ : R3 → ℝ) (j : Fin 3) (x : R3) :
    inner ℝ (jetW u du x) (ibpTestVec φ j x) = u x * gradVec φ x j + du x j * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, jetW, ibpTestVec,
    WithLp.ofLp_toLp, h1, h2, h3, Fin.cases_zero, Fin.cases_succ]
  fin_cases j <;> simp [Fin.succ] <;> ring

theorem norm_jetW_le (u : R3 → ℝ) (du : R3 → R3) (x : R3) :
    ‖jetW u du x‖ ≤ |u x| + ‖du x‖ := by
  have hsq : ‖jetW u du x‖ ^ 2 = u x ^ 2 + ‖du x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [jetW]
  have h0 : 0 ≤ |u x| + ‖du x‖ := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [hsq, add_sq, sq_abs]
  nlinarith [abs_nonneg (u x), norm_nonneg (du x)]

theorem aestronglyMeasurable_jetW {μ : Measure R3} {u : R3 → ℝ} {du : R3 → R3}
    (hu : AEStronglyMeasurable u μ) (hdu : AEStronglyMeasurable du μ) :
    AEStronglyMeasurable (jetW u du) μ := by
  have hc : Continuous fun p : ℝ × R3 =>
      (WithLp.toLp 2 (fun k : Fin 4 => Fin.cases p.1 (fun j : Fin 3 => p.2 j) k) :
        EuclideanSpace ℝ (Fin 4)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    refine Fin.cases continuous_fst (fun j => ?_) k
    exact (PiLp.continuous_apply 2 _ j).comp continuous_snd
  exact hc.comp_aestronglyMeasurable (hu.prodMk hdu)

/-- `L²_loc` on `ℝ³` gives `L²` on the box. -/
theorem memLp_box_of_memL2Loc {L : ℝ} {u : R3 → ℝ} (hu : MemL2Loc u) :
    MemLp u 2 (μBox3 L) := by
  obtain ⟨χ, hχ, hχc, hχK⟩ := exists_cutoff (isCompact_closedBox3 L)
  refine ((hu χ hχ hχc).restrict (boxSetND b3 L)).ae_eq ?_
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  exact Eventually.of_forall fun x hx => by
    simp [hχK x (boxSetND_subset_closedBox3 L hx)]

theorem memLp_box_of_memL2LocV {L : ℝ} {w : R3 → R3} (hw : MemL2LocV w) :
    MemLp w 2 (μBox3 L) := by
  obtain ⟨χ, hχ, hχc, hχK⟩ := exists_cutoff (isCompact_closedBox3 L)
  refine ((hw χ hχ hχc).restrict (boxSetND b3 L)).ae_eq ?_
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  exact Eventually.of_forall fun x hx => by
    simp [hχK x (boxSetND_subset_closedBox3 L hx)]

theorem memLp_jetW {L : ℝ} {u : R3 → ℝ} {du : R3 → R3} (hu : MemL2Loc u) (hdu : MemL2LocV du)
    (hum : AEStronglyMeasurable u volume) (hdum : AEStronglyMeasurable du volume) :
    MemLp (jetW u du) 2 (μBox3 L) := by
  have h1 := (memLp_box_of_memL2Loc (L := L) hu).norm
  have h2 := (memLp_box_of_memL2LocV (L := L) hdu).norm
  refine (h1.add h2).of_le (aestronglyMeasurable_jetW hum.restrict hdum.restrict)
    (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |u x| + ‖du x‖)]
  exact norm_jetW_le u du x

theorem memL2Loc_inner_of_memL2LocV {w : R3 → R3} (hw : MemL2LocV w) (e : R3) :
    MemL2Loc fun x => inner ℝ (w x) e := by
  intro ψ hψ hψc
  have := memLp_inner_const (hw ψ hψ hψc) e
  refine this.congr_norm (this.aestronglyMeasurable.congr (Eventually.of_forall fun x => by
    simp [real_inner_smul_left, mul_comm])) (Eventually.of_forall fun x => ?_)
  simp [real_inner_smul_left, mul_comm]

/-- **P3c core.** For `u, ∇u ∈ L²_loc` with weak gradient `du` on `ℝ³`, the box integration by
parts identity holds against every `C²` test vanishing on `∂Q_L`. -/
theorem box_ibp_of_hasWeakGrad {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} {du : R3 → R3}
    (hu : MemL2Loc u) (hdu : MemL2LocV du) (hw : HasWeakGrad u du)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hb : VanishesBoxBdryR L φ) (j : Fin 3) :
    ∫ x in boxSetND b3 L, (u x * gradVec φ x j + du x j * φ x) = 0 := by
  set Q := boxSetND b3 L with hQ_def
  have hQ : MeasurableSet Q := measurableSet_boxSetND b3 L
  obtain ⟨hψi, ⟨M, hM⟩, hψc, hdψ, hdψc, hψw⟩ := indicator_box_test hL hφ hb
  have hψ2 : MemLp (Q.indicator φ) 2 volume := memLp_indicator_box L hφ.continuous
  have hdu' := memL2Loc_inner_of_memL2LocV hdu
  have hP := hasWeakGrad_mul hψ2 hdψ hψw hu hdu' hw
  obtain ⟨χ, hχ, hχc, U, hU, hKU, hχU⟩ := exists_smooth_cutoff (isCompact_closedBox3 L)
  have h := hP χ hχ hχc (EuclideanSpace.single j 1)
  have hl : (fun x => Q.indicator φ x * u x * fderiv ℝ χ x (EuclideanSpace.single j 1)) =
      fun _ => 0 := by
    funext x
    by_cases hx : x ∈ Q
    · have hxU : x ∈ U := hKU (boxSetND_subset_closedBox3 L hx)
      rw [← inner_gradient_eq_fderiv, gradient_eq_zero_of_eqOn_one hU hχU hxU, inner_zero_left,
        mul_zero]
    · simp [Set.indicator_of_notMem hx]
  have hr : (fun x => inner ℝ (Q.indicator φ x • du x + u x • Q.indicator (gradient φ) x)
        (EuclideanSpace.single j 1) * χ x) =
      Q.indicator fun x => u x * gradVec φ x j + du x j * φ x := by
    funext x
    by_cases hx : x ∈ Q
    · have hxU : x ∈ U := hKU (boxSetND_subset_closedBox3 L hx)
      simp only [Set.indicator_of_mem hx, hχU x hxU, mul_one, inner_add_left,
        real_inner_smul_left, inner_gradient_eq_fderiv]
      simp [gradVec, EuclideanSpace.inner_single_right]
      ring
    · simp [Set.indicator_of_notMem hx]
  rw [hl, hr, integral_zero, integral_indicator hQ] at h
  linarith

/-- **P3c.** The `H¹(Q_L)` element with jet `(u, ∇u)`, for `u, ∇u ∈ L²_loc` with a weak
gradient on `ℝ³`. -/
noncomputable def toH1Box3 (L : ℝ) (hL : 0 < L) {u : R3 → ℝ} {du : R3 → R3}
    (hu : MemL2Loc u) (hdu : MemL2LocV du) (hw : HasWeakGrad u du)
    (hum : AEStronglyMeasurable u volume) (hdum : AEStronglyMeasurable du volume) : H1Box3 L :=
  ⟨(memLp_jetW (L := L) hu hdu hum hdum).toLp (jetW u du), by
    intro φ hφ hb j
    rw [MeasureTheory.L2.inner_def, ← box_ibp_of_hasWeakGrad hL hu hdu hw hφ hb j]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_jetW (L := L) hu hdu hum hdum).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L
        (continuous_ibpTestVec (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx1 hx2
    dsimp only [ibpTestLp]
    rw [hx1, hx2, inner_jetW_ibpTestVec]⟩

theorem toH1Box3_ae {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} {du : R3 → R3}
    (hu : MemL2Loc u) (hdu : MemL2LocV du) (hw : HasWeakGrad u du)
    (hum : AEStronglyMeasurable u volume) (hdum : AEStronglyMeasurable du volume) :
    ∀ᵐ x ∂(μBox3 L), ((toH1Box3 L hL hu hdu hw hum hdum).1 x : EuclideanSpace ℝ (Fin 4)) =
      jetW u du x :=
  (memLp_jetW (L := L) hu hdu hum hdum).coeFn_toLp

/-- The gradient components of `toH1Box3`. -/
theorem toH1Box3_grad_ae {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} {du : R3 → R3}
    (hu : MemL2Loc u) (hdu : MemL2LocV du) (hw : HasWeakGrad u du)
    (hum : AEStronglyMeasurable u volume) (hdum : AEStronglyMeasurable du volume) :
    ∀ᵐ x ∂(μBox3 L), ∀ i : Fin 3,
      ((toH1Box3 L hL hu hdu hw hum hdum).1 x : EuclideanSpace ℝ (Fin 4)) i.succ = du x i := by
  filter_upwards [toH1Box3_ae hL hu hdu hw hum hdum] with x hx i
  rw [hx]; simp [jetW]

/-! ## Section 3: weak harmonicity in `H¹(Q_L)` from a conductivity identity on `ℝ³` -/

theorem dot_iso_mulVec (γ : ℝ) (p q : Fin 3 → ℝ) :
    dotProduct p ((γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec q) = γ * ∑ i, p i * q i := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]; rfl

theorem inner_eq_sum_gradVec (w : R3) (e : R3 → ℝ) (x : R3) :
    inner ℝ w (gradient e x) = ∑ i : Fin 3, w i * gradVec e x i := by
  rw [real_inner_comm, inner_gradient_eq_fderiv, clm_apply_eq_sum]; rfl

theorem embH1_grad_ae {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : ContDiff ℝ 1 e) :
    ∀ᵐ x ∂(μBox3 L), ∀ i : Fin 3,
      ((embH1 L hL e he).1 x : EuclideanSpace ℝ (Fin 4)) i.succ = gradVec e x i := by
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 he)).coeFn_toLp] with x hx i
  change ((memLp_two_μBox3_of_continuous L (continuous_jet4 he)).toLp (jet4 e) x) i.succ = _
  rw [hx]; simp [jet4]

/-- **Weak harmonicity (P4a).** If `∫_Q γ ⟪∇u, ∇e⟫ = 0` for every `C²` `e` vanishing on `∂Q_L`,
the `H¹(Q_L)` element of `u` is weakly `γ`-harmonic (closure step by continuity). -/
theorem isWeakHarmonicMeas_toH1Box3 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hE : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ))
    {u : R3 → ℝ} {du : R3 → R3}
    (hu : MemL2Loc u) (hdu : MemL2LocV du) (hw : HasWeakGrad u du)
    (hum : AEStronglyMeasurable u volume) (hdum : AEStronglyMeasurable du volume)
    (hcond : ∀ e : R3 → ℝ, ContDiff ℝ 2 e → VanishesBoxBdryR L e →
      ∫ x in boxSetND b3 L, γ x * inner ℝ (du x) (gradient e x) = 0) :
    IsWeakHarmonicMeas L hL (isoMat3 γ) (toH1Box3 L hL hu hdu hw hum hdum) := by
  have hpre : ∀ E ∈ h10Pre L hL,
      h1AnisoBilin L (isoMat3 γ) (toH1Box3 L hL hu hdu hw hum hdum) E = 0 := by
    rintro _ ⟨e, he, hb, rfl⟩
    rw [← hcond e he hb]
    unfold h1AnisoBilin
    refine integral_congr_ae ?_
    filter_upwards [toH1Box3_grad_ae hL hu hdu hw hum hdum,
      embH1_grad_ae hL (he.of_le (by norm_num))] with x h1 h2
    change dotProduct _ ((γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec _) = _
    rw [dot_iso_mulVec, inner_eq_sum_gradVec]
    simp only [h1, h2]
  have hcl : IsClosed
      {E : H1Box3 L | h1AnisoBilin L (isoMat3 γ) (toH1Box3 L hL hu hdu hw hum hdum) E = 0} :=
    isClosed_eq (continuous_h1AnisoBilin_right_meas hL hc_min hE _) continuous_const
  intro E hEm
  have hsub : (h10Pre L hL : Set (H1Box3 L)) ⊆
      {E : H1Box3 L | h1AnisoBilin L (isoMat3 γ) (toH1Box3 L hL hu hdu hw hum hdum) E = 0} :=
    fun E hE' => hpre E hE'
  have hmem : E ∈ closure (h10Pre L hL : Set (H1Box3 L)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hEm
  exact hcl.closure_subset_iff.2 hsub hmem

/-! ## Section 4: Brown's `u = g⁻¹ v` -/

section BrownU

variable {c₀ c C : ℝ} {g₀ : R3 → ℝ} {dg₀ : R3 → R3} {a : R3 → R3}

theorem _root_.MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.g_pos
    (hG : HabCond c₀ c C g₀ dg₀ a) (x : R3) : 0 < c₀ + g₀ x :=
  lt_of_lt_of_le hG.pos (hG.low x)

theorem _root_.MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.abs_inv_le
    (hG : HabCond c₀ c C g₀ dg₀ a) (x : R3) :
    ‖(c₀ + g₀ x)⁻¹‖ ≤ c⁻¹ := by
  rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hG.g_pos x)]
  exact inv_anti₀ hG.pos (hG.low x)

theorem _root_.MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.aesm_g
    (hG : HabCond c₀ c C g₀ dg₀ a) :
    AEStronglyMeasurable (fun x => c₀ + g₀ x) volume :=
  aestronglyMeasurable_const.add hG.mem.aestronglyMeasurable

theorem _root_.MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.aesm_inv
    (hG : HabCond c₀ c C g₀ dg₀ a) :
    AEStronglyMeasurable (fun x => (c₀ + g₀ x)⁻¹) volume :=
  hG.aesm_g.inv₀

/-- `D = ∇v - v a`. -/
noncomputable def brownD (a : R3 → R3) (v : R3 → ℝ) (dv : R3 → R3) (x : R3) : R3 :=
  dv x - v x • a x

/-- The gradient of `g⁻¹ v` is `g⁻¹ (∇v - v a)`. -/
theorem _root_.MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.grad_inv_mul_eq
    (hG : HabCond c₀ c C g₀ dg₀ a) (v : R3 → ℝ) (dv : R3 → R3)
    (x : R3) :
    (c₀ + g₀ x)⁻¹ • dv x - (v x * ((c₀ + g₀ x) ^ 2)⁻¹) • dg₀ x =
      (c₀ + g₀ x)⁻¹ • brownD a v dv x := by
  have hg := (hG.g_pos x).ne'
  rw [brownD, hG.ha x, smul_sub, smul_smul, smul_smul]
  congr 2
  field_simp

theorem _root_.MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.memL2Loc_inv_mul
    (hG : HabCond c₀ c C g₀ dg₀ a) {v : R3 → ℝ}
    (hv : MemL2Loc v) : MemL2Loc fun x => (c₀ + g₀ x)⁻¹ * v x := by
  intro ψ hψ hψc
  refine (hv ψ hψ hψc).of_le_mul (c := c⁻¹)
    ((hG.aesm_inv.mul (hv ψ hψ hψc).aestronglyMeasurable).congr
      (Eventually.of_forall fun x => by simp [mul_assoc]))
    (Eventually.of_forall fun x => ?_)
  rw [show (c₀ + g₀ x)⁻¹ * v x * ψ x = (c₀ + g₀ x)⁻¹ * (v x * ψ x) by ring, norm_mul]
  exact mul_le_mul_of_nonneg_right (hG.abs_inv_le x) (norm_nonneg _)

theorem _root_.MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.memL2LocV_D
    (hG : HabCond c₀ c C g₀ dg₀ a) {v : R3 → ℝ} {dv : R3 → R3}
    (hdv : MemL2LocV dv) (hva : MemL2LocV fun x => v x • a x) :
    MemL2LocV fun x => (c₀ + g₀ x)⁻¹ • brownD a v dv x := by
  intro ψ hψ hψc
  have h := (hdv ψ hψ hψc).sub (hva ψ hψ hψc)
  refine h.of_le_mul (c := c⁻¹)
    ((hG.aesm_inv.smul h.aestronglyMeasurable).congr
      (Eventually.of_forall fun x => by
        simp only [Pi.sub_apply, Pi.smul_apply', brownD, smul_sub]
        rw [smul_comm (ψ x) (c₀ + g₀ x)⁻¹ (dv x), smul_comm (ψ x) (c₀ + g₀ x)⁻¹ (v x • a x)]))
    (Eventually.of_forall fun x => ?_)
  rw [show ψ x • (c₀ + g₀ x)⁻¹ • brownD a v dv x =
      (c₀ + g₀ x)⁻¹ • (ψ x • dv x - ψ x • (v x • a x)) by
    rw [brownD, smul_comm, smul_sub], norm_smul]
  exact mul_le_mul_of_nonneg_right (hG.abs_inv_le x) (norm_nonneg _)

/-- The ingredients of `toH1Box3` for Brown's `u = g⁻¹ v`. -/
theorem _root_.MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.brownU
    (hG : HabCond c₀ c C g₀ dg₀ a) {v : R3 → ℝ} {dv : R3 → R3}
    (hs : HabWeakSolL2 a v dv) :
    MemL2Loc (fun x => (c₀ + g₀ x)⁻¹ * v x) ∧
      MemL2LocV (fun x => (c₀ + g₀ x)⁻¹ • brownD a v dv x) ∧
      HasWeakGrad (fun x => (c₀ + g₀ x)⁻¹ * v x)
        (fun x => (c₀ + g₀ x)⁻¹ • brownD a v dv x) ∧
      AEStronglyMeasurable (fun x => (c₀ + g₀ x)⁻¹ * v x) volume ∧
      AEStronglyMeasurable (fun x => (c₀ + g₀ x)⁻¹ • brownD a v dv x) volume := by
  obtain ⟨hsR, hv2, hdv2, hva⟩ := hs
  have hvw : HasWeakGrad v dv := hsR.2.2.2.2.2.2.2.1
  have hw := hasWeakGrad_inv_mul hG.c0 hG.pos hG.mem hG.dmem hG.wg hG.low hv2
    (memL2Loc_inner_of_memL2LocV hdv2) hvw
  have hvm : AEStronglyMeasurable v volume := hsR.1.aestronglyMeasurable
  have hdvm : AEStronglyMeasurable dv volume := hsR.2.1.aestronglyMeasurable
  have hdm : AEStronglyMeasurable (fun x => (c₀ + g₀ x)⁻¹ • dv x -
      (v x * ((c₀ + g₀ x) ^ 2)⁻¹) • dg₀ x) volume :=
    (hG.aesm_inv.smul hdvm).sub ((hvm.mul (hG.aesm_g.pow 2).inv₀).smul
      hG.dmem.aestronglyMeasurable)
  refine ⟨hG.memL2Loc_inv_mul hv2, hG.memL2LocV_D hdv2 hva, ?_, hG.aesm_inv.mul hvm,
    hdm.congr (Eventually.of_forall fun x => hG.grad_inv_mul_eq v dv x)⟩
  intro φ hφ hφc e
  rw [hw φ hφ hφc e]
  congr 2; funext x; dsimp only; rw [hG.grad_inv_mul_eq v dv x]

/-- `γ = g²` is a bounded measurable elliptic conductivity on the box. -/
theorem _root_.MathlibExt.Analysis.Scattering.HabermanBrownConductivity3D.HabCond.elliptic
    (hG : HabCond c₀ c C g₀ dg₀ a) (L : ℝ) :
    IsMeasurableAnisoElliptic L (c ^ 2) (C ^ 2) (isoMat3 fun x => (c₀ + g₀ x) ^ 2) := by
  refine ⟨fun i j => ?_, Eventually.of_forall fun x => ⟨?_, fun w => ⟨?_, ?_⟩⟩⟩
  · simp only [isoMat3_apply]
    split_ifs
    · exact (hG.aesm_g.pow 2).restrict
    · exact aestronglyMeasurable_const
  · simp [isoMat3, Matrix.IsSymm, Matrix.transpose_smul]
  · change _ ≤ dotProduct w (((c₀ + g₀ x) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec w)
    rw [dot_iso_mulVec]
    have h1 : c ^ 2 ≤ (c₀ + g₀ x) ^ 2 := pow_le_pow_left₀ hG.pos.le (hG.low x) 2
    have h2 : 0 ≤ ∑ i : Fin 3, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [← sq]
    exact mul_le_mul_of_nonneg_right h1 h2
  · change dotProduct w (((c₀ + g₀ x) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec w) ≤ _
    rw [dot_iso_mulVec]
    have h1 : (c₀ + g₀ x) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (hG.g_pos x).le (hG.up x) 2
    have h2 : 0 ≤ ∑ i : Fin 3, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [← sq]
    exact mul_le_mul_of_nonneg_right h1 h2

end BrownU

/-! ## Section 5: the data link -/

section DataLink

variable {c₀ c C : ℝ}

/-- The conductivity identity on the box for `u = g⁻¹ v`. -/
theorem box_conductivity {L : ℝ} (hL : 0 < L) {g₀ : R3 → ℝ}
    {dg₀ a : R3 → R3} (hG : HabCond c₀ c C g₀ dg₀ a) {v : R3 → ℝ} {dv : R3 → R3}
    (hs : HabWeakSolL2 a v dv) (e : R3 → ℝ) (he : ContDiff ℝ 2 e) (hb : VanishesBoxBdryR L e) :
    ∫ x in boxSetND b3 L, (c₀ + g₀ x) ^ 2 *
      inner ℝ ((c₀ + g₀ x)⁻¹ • brownD a v dv x) (gradient e x) = 0 := by
  obtain ⟨hψi, ⟨M, hM⟩, hψc, hdψ, hdψc, hψw⟩ := indicator_box_test hL he hb
  have h := habWeakSolR_conductivity hs.1 hs.2.2.1 hs.2.2.2 hG hψi hM hψc hdψ hdψc hψw
  rw [← h, ← integral_indicator (measurableSet_boxSetND b3 L)]
  congr 1; funext x
  by_cases hx : x ∈ boxSetND b3 L
  · have hg := (hG.g_pos x).ne'
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, real_inner_smul_left, brownD]
    field_simp
  · simp [Set.indicator_of_notMem hx]

/-- The pointwise Brown integrand. -/
noncomputable def brownF (c₀ : ℝ) (g₀₁ g₀₂ : R3 → ℝ) (a₁ a₂ : R3 → R3) (v₁ : R3 → ℝ) (dv₁ : R3 → R3)
    (v₂ : R3 → ℝ) (dv₂ : R3 → R3) (x : R3) : ℝ :=
  ((c₀ + g₀₁ x) / (c₀ + g₀₂ x) - (c₀ + g₀₂ x) / (c₀ + g₀₁ x)) *
    inner ℝ (dv₁ x - v₁ x • a₁ x) (dv₂ x - v₂ x • a₂ x)

theorem sum_mul_eq_inner (w z : R3) : ∑ i : Fin 3, w i * z i = inner ℝ w z := by
  simp [PiLp.inner_apply, mul_comm]

/-- **AH93 data link D2.** Brown's `u_i = g_i⁻¹ v_i` are weakly `γ_i`-harmonic elements of
`H¹(Q_L)` (`γ_i = g_i²`), so the box Alessandrini zero kills the collar Wronskian. -/
theorem habermanCollarWronskianZero_of_boxZero {L : ℝ} (hL : 0 < L)
    {g₀₁ g₀₂ : R3 → ℝ} {dg₀₁ dg₀₂ a₁ a₂ : R3 → R3}
    (hG₁ : HabCond c₀ c C g₀₁ dg₀₁ a₁) (hG₂ : HabCond c₀ c C g₀₂ dg₀₂ a₂)
    {K : Set R3} (hK : IsCompact K) (hKQ : K ⊆ boxSetND b3 L)
    (h₁ : tsupport a₁ ⊆ K) (h₂ : tsupport a₂ ⊆ K) (hg : ∀ x ∉ K, g₀₁ x = g₀₂ x)
    (hZ : HabermanBoxAlessandriniZero L hL (fun x => (c₀ + g₀₁ x) ^ 2)
      (fun x => (c₀ + g₀₂ x) ^ 2)) :
    HabermanCollarWronskianZero a₁ a₂ := by
  obtain ⟨χ, hχ, hχc, U, hU, hKU, hχU⟩ := exists_smooth_cutoff hK
  refine ⟨χ, hχ, hχc, U, hU, h₁.trans hKU, h₂.trans hKU, hχU, ?_⟩
  intro v₁ dv₁ v₂ dv₂ hp
  have hs₁ : HabWeakSolL2 a₁ v₁ dv₁ := hp.1.2.1
  have hs₂ : HabWeakSolL2 a₂ v₂ dv₂ := hp.1.2.2
  obtain ⟨hu₁, hdu₁, hw₁, hum₁, hdum₁⟩ := hG₁.brownU hs₁
  obtain ⟨hu₂, hdu₂, hw₂, hum₂, hdum₂⟩ := hG₂.brownU hs₂
  have hc2 : 0 < c ^ 2 := pow_pos hG₁.pos 2
  have H₁ := isWeakHarmonicMeas_toH1Box3 hL hc2 (hG₁.elliptic L) hu₁ hdu₁ hw₁ hum₁ hdum₁
    (box_conductivity hL hG₁ hs₁)
  have H₂ := isWeakHarmonicMeas_toH1Box3 hL hc2 (hG₂.elliptic L) hu₂ hdu₂ hw₂ hum₂ hdum₂
    (box_conductivity hL hG₂ hs₂)
  have hZ' := hZ _ _ H₁ H₂
  rw [h1AnisoBilin_isoMat3_sub] at hZ'
  have hbox : ∫ x in boxSetND b3 L, brownF c₀ g₀₁ g₀₂ a₁ a₂ v₁ dv₁ v₂ dv₂ x = 0 := by
    rw [← hZ']
    refine integral_congr_ae ?_
    filter_upwards [toH1Box3_grad_ae hL hu₁ hdu₁ hw₁ hum₁ hdum₁,
      toH1Box3_grad_ae hL hu₂ hdu₂ hw₂ hum₂ hdum₂] with x e1 e2
    simp only [e1, e2]
    rw [sum_mul_eq_inner]
    have g1 := (hG₁.g_pos x).ne'
    have g2 := (hG₂.g_pos x).ne'
    rw [brownF, real_inner_smul_left, real_inner_smul_right, brownD, brownD, real_inner_comm]
    field_simp
  have hall : ∫ x, brownF c₀ g₀₁ g₀₂ a₁ a₂ v₁ dv₁ v₂ dv₂ x = 0 := by
    rw [← hbox, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    have hxK : x ∉ K := fun h => hx (hKQ h)
    rw [brownF, hg x hxK, sub_self, zero_mul]
  have := habWronskian_eq_neg_conductivity hp hG₁ hG₂ hχ hχc hU (h₁.trans hKU)
    (h₂.trans hKU) hχU (fun x hx => hg x fun h => hx (hKU h))
  unfold brownF at hall
  linarith

/-- **AH93 data link from equal DtN data** (conditional on `BoxC2Dense` from #1078 and D1's two
identities). -/
theorem habermanCollarWronskianZero_of_equalDtN {L : ℝ} (hL : 0 < L)
    {g₀₁ g₀₂ : R3 → ℝ} {dg₀₁ dg₀₂ a₁ a₂ : R3 → R3}
    (hG₁ : HabCond c₀ c C g₀₁ dg₀₁ a₁) (hG₂ : HabCond c₀ c C g₀₂ dg₀₂ a₂)
    {K : Set R3} (hK : IsCompact K) (hKQ : K ⊆ boxSetND b3 L)
    (h₁ : tsupport a₁ ⊆ K) (h₂ : tsupport a₂ ⊆ K) (hg : ∀ x ∉ K, g₀₁ x = g₀₂ x)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL (pow_pos hG₁.pos 2) (hG₁.elliptic L)
      (hG₂.elliptic L))
    (hD : BoxC2Dense L hL) : HabermanCollarWronskianZero a₁ a₂ :=
  habermanCollarWronskianZero_of_boxZero hL hG₁ hG₂ hK hKQ h₁ h₂ hg
    (habermanBoxAlessandriniZero_of_equalDtN hL (pow_pos hG₁.pos 2) hdtn hD)

/-- **AH93: `HabermanCGOModel` from equal DtN data and the CGO solutions.** -/
theorem habermanCGOModel_of_equalDtN {L : ℝ} (hL : 0 < L)
    {g₀₁ g₀₂ : R3 → ℝ} {dg₀₁ dg₀₂ a₁ a₂ : R3 → R3}
    (hG₁ : HabCond c₀ c C g₀₁ dg₀₁ a₁) (hG₂ : HabCond c₀ c C g₀₂ dg₀₂ a₂)
    {K : Set R3} (hK : IsCompact K) (hKQ : K ⊆ boxSetND b3 L)
    (h₁ : tsupport a₁ ⊆ K) (h₂ : tsupport a₂ ⊆ K) (hg : ∀ x ∉ K, g₀₁ x = g₀₂ x)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL (pow_pos hG₁.pos 2) (hG₁.elliptic L)
      (hG₂.elliptic L))
    (hD : BoxC2Dense L hL) (hS : HabermanCGOSolutionsX a₁ a₂) :
    MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.HabermanCGOModel a₁ a₂ :=
  habermanCGOModel_of_wronskian hS
    (habermanCollarWronskianZero_of_equalDtN hL hG₁ hG₂ hK hKQ h₁ h₂ hg hdtn hD)

/-- Non-vacuity: the constant conductivity `g = 1` satisfies `HabCond`. -/
theorem habCond_one : HabCond 1 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  c0 := one_ne_zero
  pos := one_pos
  mem := MemLp.zero
  dmem := MemLp.zero
  wg := fun _ _ _ _ => by simp
  low := fun _ => by norm_num
  up := fun _ => by norm_num
  ha := fun _ => by simp

end DataLink

end MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
