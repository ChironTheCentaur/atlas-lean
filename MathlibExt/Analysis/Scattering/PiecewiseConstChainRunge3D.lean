/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PiecewiseConstAnyFaceDefinite3D
public import MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation

/-!
# Lipschitz Stability for Interior Blocks Surrounded by Several Blocks (AH68S, rung R3b-general)

`PiecewiseConstAnyFaceDefinite3D` peels a shell `Q_L \ Q_{L₂}` that lies in **one** piece of a
piecewise-constant conductivity. Here the shell may be made of **several** pieces with different,
unknown values.

1. **Interface step** (`ae_zext_zero_spread`). Let `Φ ∈ H¹₀(Q_L)` satisfy `∫ A∇Φ·∇φ = 0` for tests
   `φ` supported in an open preconnected `O`, let the zero extension of `Φ` vanish a.e. on an open
   `Z` meeting `O`, and let `A = c·I` on `O \ Z`. Then the zero extension vanishes a.e. on `O`. No
   traces are used: on `Z` the weak gradient vanishes, so on `O` the equation is `c·Δ`, the zero
   extension to `ℝ³` is weakly harmonic on `O` (integration by parts against `H¹₀`), and unique
   continuation for weakly harmonic `L²` functions (`ae_eq_zero_of_weaklyHarmonic`) applies.
2. **Chains** (`ChainReach`, `PcChainReach`). Starting from the exterior of the closed cube, add
   open preconnected sets that miss `Q_{L₂}`, meet what is already reached, and on which the
   coefficient is constant off what is already reached.
3. **Runge density through a chain** (`runge_density_chain_3D_H1`): `AH68`'s
   `runge_density_harm_inner_cube_3D_H1` with the constant shell replaced by any shell covered by a
   chain.
4. **Peeling with outermost selection** (`harrachDefiniteOn_of_chainShell`): if every piece meeting
   the shell reaches a face of `Q_L`, a direction that is nonzero on a shell piece is definite at
   once; otherwise it vanishes on the shell and the inner cube decides. Iterating gives onions whose
   layers are cut into several face-touching pieces.
5. **Witness** (`coreHalves_lipschitz_stability_3D_H1`): an interior core `Q_{L/2}` surrounded by
   two half-shells `{x₀ < 0}` and `{x₀ ≥ 0}` with independent values.

**Attribution.** B. Harrach, *Uniqueness and Lipschitz stability in electrical impedance tomography
with finitely many electrodes*, Inverse Problems 35 (2019) 024005 (Lemma 2.11 via localized
potentials; here peeling with Runge approximation and unique continuation replaces localized
potentials for layered geometries).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D (h10_ibp_free_test)
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D (ae_coord_ne_μBox3)
open MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D
open MathlibExt.Analysis.Scattering.PiecewiseConstLipschitzStability3D
open MathlibExt.Analysis.Scattering.PiecewiseConstAnyFaceDefinite3D
open MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D
  (IsWeaklyHarmonicOnReal secondDeriv laplacian_eq_sum_secondDeriv contDiff_two_of_top)
open MathlibExt.Analysis.Scattering.WeakHarmonicUniqueContinuation (ae_eq_zero_of_weaklyHarmonic)
open _root_.InnerProductSpace Laplacian

/-! ## Section 1: Zero extension, the exterior and the open cube -/

section ZeroExt

theorem continuous_coord (k : Fin 3) : Continuous fun x : R3 => x k :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).continuous

/-- Zero extension to `ℝ³` of the value component of `U ∈ H¹(Q_L)`. -/
noncomputable def zext {L : ℝ} (U : H1Box3 L) : R3 → ℝ :=
  (boxSetND b3 L).indicator fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) 0

theorem memLp_zext {L : ℝ} (U : H1Box3 L) : MemLp (zext U) 2 volume :=
  (memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet).2
    (memLp_coord U.1 0)

theorem zext_of_mem {L : ℝ} (U : H1Box3 L) {x : R3} (hx : x ∈ boxSetND b3 L) :
    zext U x = (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 :=
  Set.indicator_of_mem hx _

theorem zext_of_notMem {L : ℝ} (U : H1Box3 L) {x : R3} (hx : x ∉ boxSetND b3 L) :
    zext U x = 0 :=
  Set.indicator_of_notMem hx _

/-- The exterior of the closed cube `[-L/2, L/2]³`. -/
def outerSet (L : ℝ) : Set R3 := ⋃ k : Fin 3, {x : R3 | L / 2 < |x k|}

theorem isOpen_outerSet (L : ℝ) : IsOpen (outerSet L) :=
  isOpen_iUnion fun k => isOpen_lt continuous_const (continuous_coord k).abs

theorem notMem_box_of_outer {L : ℝ} {x : R3} (hx : x ∈ outerSet L) : x ∉ boxSetND b3 L := by
  intro hb
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
  have := mem_boxSetND_b3.1 hb k
  exact absurd hk (not_lt.mpr (abs_le.mpr ⟨by linarith [this.1], this.2⟩))

theorem zext_ae_zero_outer {L : ℝ} (U : H1Box3 L) :
    ∀ᵐ x ∂(volume.restrict (outerSet L)), zext U x = 0 :=
  (ae_restrict_iff' (isOpen_outerSet L).measurableSet).2
    (Eventually.of_forall fun _ hx => zext_of_notMem U (notMem_box_of_outer hx))

/-- The open cube `(-L/2, L/2)³`. -/
def intCube (L : ℝ) : Set R3 := ⋂ k : Fin 3, {x : R3 | -L / 2 < x k} ∩ {x : R3 | x k < L / 2}

theorem mem_intCube {L : ℝ} {x : R3} :
    x ∈ intCube L ↔ ∀ k : Fin 3, -L / 2 < x k ∧ x k < L / 2 := by
  simp only [intCube, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]

theorem isOpen_intCube (L : ℝ) : IsOpen (intCube L) :=
  isOpen_iInter_of_finite fun k =>
    (isOpen_lt continuous_const (continuous_coord k)).inter
      (isOpen_lt (continuous_coord k) continuous_const)

theorem ae_mem_intCube (L : ℝ) : ∀ᵐ x ∂(μBox3 L), x ∈ intCube L := by
  have hne : ∀ᵐ x ∂(μBox3 L), ∀ k : Fin 3, x k ≠ L / 2 :=
    ae_all_iff.2 fun k => ae_coord_ne_μBox3 k _
  filter_upwards [hne, ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx hxb
  exact mem_intCube.2 fun k =>
    ⟨(mem_boxSetND_b3.1 hxb k).1, lt_of_le_of_ne (mem_boxSetND_b3.1 hxb k).2 (hx k)⟩

end ZeroExt

/-! ## Section 2: Integration by parts against `H¹₀` and the interface step -/

section Interface

/-- `∫_{Q_L} w Δφ = -∫_{Q_L} ∇w · ∇φ` for `w ∈ H¹₀(Q_L)` and `φ ∈ C²`. -/
theorem setIntegral_val_mul_laplacian {L : ℝ} (hL : 0 < L) {w : H1Box3 L}
    (hw : w ∈ H10Box3 L hL) {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * Δ φ x =
      -h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) := by
  have hsd : ∀ (j : Fin 3) (x : R3),
      gradVec (fun z => gradVec φ z j) x j = secondDeriv j φ x := fun j x => by
    simp only [gradVec, secondDeriv, EuclideanSpace.basisFun_apply]
  have hsdc : ∀ j : Fin 3, Continuous fun x => secondDeriv j φ x := fun j => by
    have hc := ((contDiff_gradVec_coord hφ j).continuous_fderiv one_ne_zero).clm_apply
      (continuous_const : Continuous fun _ : R3 => (EuclideanSpace.single j (1 : ℝ) : R3))
    exact hc.congr fun x => hsd j x
  have hi1 : ∀ j : Fin 3, Integrable
      (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec φ x j) (μBox3 L) := fun j =>
    integrable_coord_mul w.1 j.succ
      (memLp_two_μBox3_of_continuous L (contDiff_gradVec_coord hφ j).continuous)
  have hi2 : ∀ j : Fin 3, Integrable
      (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * secondDeriv j φ x) (μBox3 L) := fun j =>
    integrable_coord_mul w.1 0 (memLp_two_μBox3_of_continuous L (hsdc j))
  have hdir : ∀ j : Fin 3,
      ∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * secondDeriv j φ x =
        -∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec φ x j := by
    intro j
    have h := h10_ibp_free_test hL hw (contDiff_gradVec_coord hφ j) j
    simp only [hsd] at h
    rw [integral_add (hi1 j) (hi2 j)] at h
    linarith
  calc ∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * Δ φ x
      = ∑ j : Fin 3, ∫ x in boxSetND b3 L,
          (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * secondDeriv j φ x := by
        rw [← integral_finsetSum Finset.univ fun j _ => hi2 j]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [laplacian_eq_sum_secondDeriv hφ x, Finset.mul_sum]
    _ = ∑ j : Fin 3, -∫ x in boxSetND b3 L,
          (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec φ x j :=
        Finset.sum_congr rfl fun j _ => hdir j
    _ = -h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) := by
        rw [Finset.sum_neg_distrib, neg_inj]
        unfold h1AnisoBilin
        rw [← integral_finsetSum Finset.univ fun j _ => hi1 j]
        refine integral_congr_ae ?_
        filter_upwards [embH1_coeFn hL (hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))]
          with x hx
        simp only [hx, Matrix.one_mulVec, dotProduct, jet4_succ_apply]

theorem integral_laplacian_mul_zext {L : ℝ} (U : H1Box3 L) (φ : R3 → ℝ) :
    ∫ y, Δ φ y * zext U y =
      ∫ y in boxSetND b3 L, (U.1 y : EuclideanSpace ℝ (Fin 4)) 0 * Δ φ y := by
  rw [← integral_indicator (measurableSet_boxSetND b3 L)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ boxSetND b3 L
  · simp only [zext_of_mem U hy, Set.indicator_of_mem hy, mul_comm]
  · simp only [zext_of_notMem U hy, Set.indicator_of_notMem hy, mul_zero]

/-- **Interface step.** Let `Φ ∈ H¹₀(Q_L)` be `A`-harmonic against tests supported in the open
preconnected set `O`, let the zero extension of `Φ` vanish a.e. on an open set `Z` meeting `O`, and
let `A = c • 1` a.e. on `O \ Z`. Then the zero extension of `Φ` vanishes a.e. on `O`. -/
theorem ae_zext_zero_spread {L c : ℝ} (hL : 0 < L) {A : AnisoMatR 3} (hc : c ≠ 0)
    {Φ : H1Box3 L} (hΦ : Φ ∈ H10Box3 L hL) {Z O : Set R3} (hZo : IsOpen Z) (hOo : IsOpen O)
    (hOc : IsPreconnected O) (hOZ : (O ∩ Z).Nonempty)
    (hZ : ∀ᵐ x ∂(volume.restrict Z), zext Φ x = 0)
    (hA : ∀ᵐ x ∂(μBox3 L), x ∈ O → x ∉ Z → A x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hB : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), tsupport φ ⊆ O →
      h1AnisoBilin L A Φ (embH1 L hL φ (hφ.of_le (by norm_num))) = 0) :
    ∀ᵐ x ∂(volume.restrict O), zext Φ x = 0 := by
  have hZ' : ∀ᵐ x ∂volume, x ∈ Z → zext Φ x = 0 := (ae_restrict_iff' hZo.measurableSet).1 hZ
  have hval : ∀ᵐ x ∂(μBox3 L), x ∈ Z ∩ intCube L →
      (Φ.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    filter_upwards [ae_restrict_of_ae hZ', ae_restrict_mem (measurableSet_boxSetND b3 L)]
      with x hx hxb hxZ
    rw [← zext_of_mem Φ hxb]
    exact hx hxZ.1
  have hgrad : ∀ᵐ x ∂(μBox3 L), ∀ j : Fin 3, x ∈ Z ∩ intCube L →
      (Φ.1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0 :=
    ae_all_iff.2 fun j => ae_grad_zero_of_val_zero Φ (hZo.inter (isOpen_intCube L))
      (fun x hx => mem_intCube.1 hx.2) hval j
  have hweak : IsWeaklyHarmonicOnReal O (zext Φ) := by
    intro φ hφ _ hsupp
    have hφ2 : ContDiff ℝ 2 φ := contDiff_two_of_top hφ
    rw [integral_laplacian_mul_zext, setIntegral_val_mul_laplacian hL hΦ hφ2]
    have hscale : h1AnisoBilin L A Φ (embH1 L hL φ (hφ2.of_le (by norm_num))) =
        c * h1AnisoBilin L (fun _ => 1) Φ (embH1 L hL φ (hφ2.of_le (by norm_num))) := by
      unfold h1AnisoBilin
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hA, hgrad, ae_mem_intCube L,
        embH1_coeFn hL (hφ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))]
        with x hAx hgx hix hex
      by_cases hxO : x ∈ O
      · by_cases hxZ : x ∈ Z
        · have h0 : (fun i : Fin 3 => (Φ.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) = 0 :=
            funext fun i => hgx i ⟨hxZ, hix⟩
          rw [h0]; simp
        · rw [hAx hxO hxZ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      · have hns : x ∉ tsupport φ := fun h => hxO (hsupp h)
        have h0 : (fun j : Fin 3 => ((embH1 L hL φ (hφ2.of_le (by norm_num))).1 x :
            EuclideanSpace ℝ (Fin 4)) j.succ) = 0 := by
          funext j
          rw [hex, jet4_succ_apply]
          unfold gradVec
          rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hns]; rfl
        rw [h0]; simp
    have h0 := hB φ hφ2 hsupp
    rw [hscale] at h0
    rw [(mul_eq_zero.mp h0).resolve_left hc, neg_zero]
  exact ae_eq_zero_of_weaklyHarmonic hOo hOc (memLp_zext Φ) hweak (hOo.inter hZo)
    Set.inter_subset_left hOZ (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hZ)

end Interface

/-! ## Section 3: Chains and Runge density through a shell of several pieces -/

section Chain

/-- Sets reached from the exterior of `Q_{L₁}` by a chain of open preconnected sets missing
`Q_{L₂}`, each meeting what is already reached, on which `A` is a nonzero constant multiple of the
identity off what is already reached. -/
inductive ChainReach (L₁ L₂ : ℝ) (A : AnisoMatR 3) : Set R3 → Prop
  | base : ChainReach L₁ L₂ A (outerSet L₁)
  | step {Z O : Set R3} (c : ℝ) (hZ : ChainReach L₁ L₂ A Z) (hO : IsOpen O)
      (hOc : IsPreconnected O) (hOd : Disjoint O (boxSetND b3 L₂)) (hOZ : (O ∩ Z).Nonempty)
      (hc : c ≠ 0)
      (hA : ∀ᵐ x ∂(μBox3 L₁), x ∈ O → x ∉ Z → A x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
      ChainReach L₁ L₂ A (Z ∪ O)

/-- **Runge orthogonality through a chain.** As `runge_orthogonality_3D_H1`, with the constant
shell replaced by a shell `Q_{L₁} \ Q_{L₂}` covered (a.e.) by a chain. -/
theorem runge_orthogonality_chain_3D_H1 {L₁ L₂ c_min C_max : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h : L₂ ≤ L₁) (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L₁ c_min C_max A) {Z : Set R3} (hZ : ChainReach L₁ L₂ A Z)
    (hcov : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → x ∈ Z)
    (r : H1Box3 L₂)
    (hr : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ⟪r, restrH1 hL₂ h (weakAnisoDirichletLiftMeas hL₁ hc_min hE
        (embH1 L₁ hL₁ g (hg.of_le (by norm_num))))⟫ = 0)
    (G : R3 → ℝ) (hG : ContDiff ℝ 2 G) :
    ⟪r, weakAnisoDirichletLiftMeas hL₂ hc_min (isMeasurableAnisoElliptic_restrict hE h)
      (embH1 L₂ hL₂ G (hG.of_le (by norm_num)))⟫ = 0 := by
  have hE₂ := isMeasurableAnisoElliptic_restrict hE h
  obtain ⟨Φ, hΦ, hΦs⟩ := exists_h10_weak_solution hL₁ hc_min hE (zeroExtLp L₁ r.1)
  -- `Φ` represents `⟪r, ·⟫` on every `C²` function, with no boundary condition.
  have hfree : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      h1AnisoBilin L₁ A Φ (embH1 L₁ hL₁ g (hg.of_le (by norm_num))) =
        ⟪zeroExtLp L₁ r.1, (embH1 L₁ hL₁ g (hg.of_le (by norm_num))).1⟫ := fun g hg => by
    let eg := embH1 L₁ hL₁ g (hg.of_le (by norm_num))
    let ug := weakAnisoDirichletLiftMeas hL₁ hc_min hE eg
    have h1 := hΦs (ug - eg) (weakAnisoDirichletLiftMeas_sub_mem hL₁ hc_min hE eg)
    have h2 : h1AnisoBilin L₁ A Φ ug = 0 := by
      rw [h1AnisoBilin_symm_meas (hE.2.mono fun x hx => hx.1)]
      exact weakAnisoDirichletLiftMeas_harmonic hL₁ hc_min hE eg Φ hΦ
    have h3 : ⟪zeroExtLp L₁ r.1, ug.1⟫ = 0 := by
      rw [inner_zeroExtLp h r.1 ug.1 (v := (restrH1 hL₂ h ug).1)
        ((restrH1_coeFn hL₂ h ug).mono fun x hx => hx.symm)]
      exact hr g hg
    rw [h1AnisoBilin_sub_right_meas hL₁ hc_min hE, h2] at h1
    have h4 : ⟪zeroExtLp L₁ r.1, (ug - eg).1⟫ =
        ⟪zeroExtLp L₁ r.1, ug.1⟫ - ⟪zeroExtLp L₁ r.1, eg.1⟫ := inner_sub_right _ _ _
    rw [h4, h3] at h1
    linarith
  -- Tests supported away from the inner cube see no source.
  have hB : ∀ O : Set R3, Disjoint O (boxSetND b3 L₂) → ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      tsupport φ ⊆ O → h1AnisoBilin L₁ A Φ (embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))) = 0 := by
    intro O hOd φ hφ hsupp
    have hjet : ∀ x ∈ boxSetND b3 L₂, jet4 φ x = 0 := fun x hx => by
      have hns : x ∉ tsupport φ := fun h' => Set.disjoint_left.1 hOd (hsupp h') hx
      ext k
      refine Fin.cases ?_ (fun i => ?_) k
      · exact (image_eq_zero_of_notMem_tsupport hns : φ x = 0)
      · change gradVec φ x i = 0
        unfold gradVec
        rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hns]; rfl
    have hcoe := embH1_coeFn hL₁ (hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    rw [hfree φ hφ, MeasureTheory.L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hcoe, zeroExtLp_off L₁ r.1] with x h2 h3
    by_cases hx : x ∈ boxSetND b3 L₂
    · rw [h2, hjet x hx, inner_zero_right]; rfl
    · rw [h3 hx, inner_zero_left]; rfl
  -- Along the chain the zero extension of `Φ` vanishes.
  have hreach : ∀ {Z : Set R3}, ChainReach L₁ L₂ A Z →
      IsOpen Z ∧ ∀ᵐ x ∂(volume.restrict Z), zext Φ x = 0 := by
    intro Z hZ
    induction hZ with
    | base => exact ⟨isOpen_outerSet L₁, zext_ae_zero_outer Φ⟩
    | step c _ hO hOc hOd hOZ hc hA ih =>
      refine ⟨ih.1.union hO, (ae_restrict_union_iff _ _ _).2 ⟨ih.2, ?_⟩⟩
      exact ae_zext_zero_spread hL₁ hc hΦ ih.1 hO hOc hOZ ih.2 hA (hB _ hOd)
  obtain ⟨hZo, hZ0⟩ := hreach hZ
  have hZ0' := (ae_restrict_iff' hZo.measurableSet).1 hZ0
  have hval : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ →
      (Φ.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    filter_upwards [hcov, ae_restrict_of_ae hZ0', ae_restrict_mem (measurableSet_boxSetND b3 L₁)]
      with x hcx hzx hbx hxn
    rw [← zext_of_mem Φ hbx]
    exact hzx (hcx hxn)
  have hgrad := ae_jet_zero_shell hL₂ Φ hval
  -- The restriction of `Φ` to the inner cube has zero trace.
  let φ₂ : H1Box3 L₂ := restrH1 hL₂ h Φ
  have hφ₂ : ∀ᵐ x ∂(μBox3 L₂), Φ.1 x = φ₂.1 x :=
    (restrH1_coeFn hL₂ h Φ).mono fun x hx => hx.symm
  have hφ₂_mem : φ₂ ∈ H10Box3 L₂ hL₂ := by
    refine mem_H10Box3_of_free_ibp hL₂ fun Ψ hΨ j => ?_
    rw [← h10_ibp_free_test hL₁ hΦ hΨ j, setIntegral_box_eq_of_zero_off h]
    · refine integral_congr_ae ?_
      filter_upwards [hφ₂] with x hx
      rw [hx]
    · filter_upwards [hval, hgrad] with x h1 h2 hxn
      rw [h1 hxn, h2 hxn j, zero_mul, zero_mul, add_zero]
  -- `⟪r, v⟫ = B(Φ, v)` for the inner lift `v`, which is zero by harmonicity.
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  let eG := embH1 L₂ hL₂ G hG1
  let v := weakAnisoDirichletLiftMeas hL₂ hc_min hE₂ eG
  have he : v - eG ∈ H10Box3 L₂ hL₂ := weakAnisoDirichletLiftMeas_sub_mem hL₂ hc_min hE₂ eG
  obtain ⟨e', he'_eq, he'⟩ := zeroExt_mem hL₁ hL₂ h he
  have he'_on : ∀ᵐ x ∂(μBox3 L₂), e'.1 x = (v - eG).1 x := by
    rw [he'_eq]; exact zeroExtLp_on h (v - eG).1
  have h1 : ⟪r.1, (v - eG).1⟫ = h1AnisoBilin L₂ A φ₂ (v - eG) := by
    rw [← inner_zeroExtLp h r.1 e'.1 he'_on, ← hΦs e' he',
      h1AnisoBilin_localize h A hgrad hφ₂ he'_on]
  have hG_on : ∀ᵐ x ∂(μBox3 L₂), (embH1 L₁ hL₁ G hG1).1 x = eG.1 x := by
    filter_upwards [ae_mono (μBox3_mono h) (embH1_coeFn hL₁ hG1), embH1_coeFn hL₂ hG1]
      with x h1 h2
    rw [h1, h2]
  have h2 : ⟪r.1, eG.1⟫ = h1AnisoBilin L₂ A φ₂ eG := by
    rw [← inner_zeroExtLp h r.1 (embH1 L₁ hL₁ G hG1).1 hG_on, ← hfree G hG,
      h1AnisoBilin_localize h A hgrad hφ₂ hG_on]
  have h3 : h1AnisoBilin L₂ A φ₂ v = 0 := by
    rw [h1AnisoBilin_symm_meas (hE₂.2.mono fun x hx => hx.1)]
    exact weakAnisoDirichletLiftMeas_harmonic hL₂ hc_min hE₂ eG φ₂ hφ₂_mem
  have h4 : ⟪r.1, (v - eG).1⟫ = ⟪r.1, v.1⟫ - ⟪r.1, eG.1⟫ := inner_sub_right _ _ _
  rw [h1AnisoBilin_sub_right_meas hL₂ hc_min hE₂, h3] at h1
  change ⟪r.1, v.1⟫ = 0
  linarith

/-- **Runge density through a chain**, in the full `H¹(Q_{L₂})` norm. -/
theorem runge_density_chain_3D_H1 {L₁ L₂ c_min C_max : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h : L₂ ≤ L₁) (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L₁ c_min C_max A) {Z : Set R3} (hZ : ChainReach L₁ L₂ A Z)
    (hcov : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → x ∈ Z) (G : R3 → ℝ) (hG : ContDiff ℝ 2 G) :
    weakAnisoDirichletLiftMeas hL₂ hc_min (isMeasurableAnisoElliptic_restrict hE h)
        (embH1 L₂ hL₂ G (hG.of_le (by norm_num))) ∈
      (rungeSpace hL₁ hL₂ h hc_min hE).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro r hr
  exact runge_orthogonality_chain_3D_H1 hL₁ hL₂ h hc_min hE hZ hcov r
    (fun g hg => by rw [real_inner_comm]; exact hr _ ⟨g, hg, rfl⟩) G hG

variable {n : ℕ}

/-- Chains for a piecewise-constant field, stated through the partition only. -/
inductive PcChainReach (L₁ L₂ : ℝ) (lab : R3 → Fin n) : Set R3 → Prop
  | base : PcChainReach L₁ L₂ lab (outerSet L₁)
  | step {Z O : Set R3} (j : Fin n) (hZ : PcChainReach L₁ L₂ lab Z) (hO : IsOpen O)
      (hOc : IsPreconnected O) (hOd : Disjoint O (boxSetND b3 L₂)) (hOZ : (O ∩ Z).Nonempty)
      (hlab : ∀ᵐ x ∂(μBox3 L₁), x ∈ O → x ∉ Z → lab x = j) :
      PcChainReach L₁ L₂ lab (Z ∪ O)

theorem PcChainReach.chainReach {L₁ L₂ : ℝ} {lab : R3 → Fin n} {Z : Set R3}
    (hZ : PcChainReach L₁ L₂ lab Z) {σ : Fin n → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    ChainReach L₁ L₂ (pcField lab σ) Z := by
  induction hZ with
  | base => exact ChainReach.base
  | step j _ hO hOc hOd hOZ hlab ih =>
    exact ChainReach.step (σ j) ih hO hOc hOd hOZ (hσ j)
      (hlab.mono fun x hx hxO hxZ => by simp [pcField, isoMat3, hx hxO hxZ])

theorem PcChainReach.outer_subset {L₁ L₂ : ℝ} {lab : R3 → Fin n} {Z : Set R3}
    (hZ : PcChainReach L₁ L₂ lab Z) : outerSet L₁ ⊆ Z := by
  induction hZ with
  | base => exact le_rfl
  | step _ _ _ _ _ _ _ ih => exact ih.trans Set.subset_union_left

end Chain

/-! ## Section 4: Peeling a shell of several pieces, outermost selection -/

section Peeling

variable {n : ℕ}

/-- **Peeling through a chain.** If the shell `Q_L \ Q_{L₂}` is covered by a chain and `κ` vanishes
on every piece met by the shell, a probe on `Q_{L₂}` with positive sandwich form gives a probe on
`Q_L` with positive sandwich form. -/
theorem exists_pos_pcLinForm_of_inner_chain {L L₂ a b : ℝ} (hL : 0 < L) (hL₂ : 0 < L₂)
    (h : L₂ ≤ L) (ha : 0 < a) (hab : a ≤ b) {lab : R3 → Fin n} (hlab : Measurable lab)
    {Z : Set R3} (hZ : PcChainReach L L₂ lab Z)
    (hcov : ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L₂ → x ∈ Z) {κ σ : Fin n → ℝ}
    (hoff : ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L₂ → κ (lab x) = 0) {G : C2Fun}
    (hG : 0 < pcLinForm hL₂ ha hab hlab σ κ G) :
    ∃ g, 0 < pcLinForm hL ha hab hlab σ κ g := by
  have hE := isMeasurableAnisoElliptic_pcField (L := L) hlab (clampVec_mem hab σ)
  have hσ0 : ∀ j, clampVec a b σ j ≠ 0 := fun j => (ha.trans_le (clampVec_mem hab σ j).1).ne'
  have hdens := runge_density_chain_3D_H1 hL hL₂ h ha hE (hZ.chainReach hσ0) hcov G.1 G.2
  set Φ : H1Box3 L₂ → ℝ := fun w => ∑ i, κ i * pieceEnergy L₂ lab i w
  have hΦc : Continuous Φ :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pieceEnergy hL₂ hlab i)
  have hmem : weakAnisoDirichletLiftMeas hL₂ ha (isMeasurableAnisoElliptic_restrict hE h)
      (embH1 L₂ hL₂ G.1 (G.2.of_le (by norm_num))) ∈
      closure (rungeSpace hL hL₂ h ha hE : Set (H1Box3 L₂)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hdens
  obtain ⟨w, hw, ⟨g, hg, rfl⟩⟩ := mem_closure_iff.mp hmem {w | 0 < Φ w}
    (isOpen_lt continuous_const hΦc) hG
  refine ⟨⟨g, hg⟩, ?_⟩
  refine lt_of_lt_of_eq hw (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : κ i = 0
  · rw [hi, zero_mul, zero_mul]
  · congr 1
    have hoffi : ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L₂ → lab x ≠ i :=
      hoff.mono fun x hx hxn hlx => hi (by rw [← hlx]; exact hx hxn)
    exact (pieceEnergy_restrH1 hL₂ h hoffi _).symm

/-- **Definiteness through a shell of several pieces (outermost selection).** Let the shell
`Q_L \ Q_{L₂}` be covered by a chain, let its pieces have labels in `T`, and let every piece in `T`
reach a face of `Q_L`. If the pieces are definite on `Q_{L₂}` for directions supported in `S \ T`,
they are definite on `Q_L` for directions supported in `S`. -/
theorem harrachDefiniteOn_of_chainShell {L L₂ a b : ℝ} (hL : 0 < L) (hL₂ : 0 < L₂) (h : L₂ ≤ L)
    (ha : 0 < a) (hab : a ≤ b) {lab : R3 → Fin n} (hlab : Measurable lab) {Z : Set R3}
    (hZ : PcChainReach L L₂ lab Z) (hcov : ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L₂ → x ∈ Z)
    {S T : Set (Fin n)} (hT : ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L₂ → lab x ∈ T)
    (hpatch : ∀ j ∈ T, HasFacePatch L lab j) (hin : HarrachDefiniteOn hL₂ ha hab hlab (S \ T)) :
    HarrachDefiniteOn hL ha hab hlab S := by
  intro κ hκ hS
  by_cases hTk : ∃ j ∈ T, κ j ≠ 0
  · obtain ⟨j, hjT, hj⟩ := hTk
    exact definite_dir_of_facePatch hL ha hab hlab (hpatch j hjT) hj
  · push Not at hTk
    have hS' : ∀ i, i ∉ S \ T → κ i = 0 := fun i hi => by
      by_cases hiT : i ∈ T
      · exact hTk i hiT
      · exact hS i fun hiS => hi ⟨hiS, hiT⟩
    have hoff : ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L₂ → κ (lab x) = 0 :=
      hT.mono fun x hx hxn => hTk _ (hx hxn)
    rcases hin κ hκ hS' with hpos | hneg
    · left
      intro σ hσ
      obtain ⟨G, hG⟩ := hpos σ hσ
      exact exists_pos_pcLinForm_of_inner_chain hL hL₂ h ha hab hlab hZ hcov hoff hG
    · right
      intro σ hσ
      obtain ⟨G, hG⟩ := hneg σ hσ
      have hG' : 0 < pcLinForm hL₂ ha hab hlab σ (-κ) G := by
        rw [pcLinForm_neg]; linarith
      obtain ⟨g, hg⟩ := exists_pos_pcLinForm_of_inner_chain hL hL₂ h ha hab hlab hZ hcov
        (κ := -κ) (hoff.mono fun x hx hxn => by simp [hx hxn]) hG'
      refine ⟨g, ?_⟩
      rw [pcLinForm_neg] at hg; linarith

end Peeling

/-! ## Section 5: Witness: a core cube inside two half-shells -/

section Witness

open Classical in
/-- Three pieces: the core cube `Q_{L/2}` (label `0`) and the two halves `{x₀ < 0}` (label `1`)
and `{x₀ ≥ 0}` (label `2`) of the shell `Q_L \ Q_{L/2}`. -/
noncomputable def coreHalvesLabel (L : ℝ) (x : R3) : Fin 3 :=
  if x ∈ boxSetND b3 (L / 2) then 0 else if x 0 < 0 then 1 else 2

theorem measurable_coreHalvesLabel (L : ℝ) : Measurable (coreHalvesLabel L) := by
  unfold coreHalvesLabel
  refine Measurable.ite (measurableSet_boxSetND b3 (L / 2)) measurable_const
    (Measurable.ite ?_ measurable_const measurable_const)
  exact (isOpen_lt (continuous_coord 0) continuous_const).measurableSet

theorem coreHalvesLabel_of_notMem {L : ℝ} {x : R3} (hx : x ∉ boxSetND b3 (L / 2)) :
    coreHalvesLabel L x = if x 0 < 0 then 1 else 2 := by
  rw [coreHalvesLabel, ite_eq_right hx]

/-- The open slab `{L/4 < s xⱼ}`. -/
def slabSet (L s : ℝ) (j : Fin 3) : Set R3 := {x : R3 | L / 4 < s * x j}

/-- The open half-space `{x₀ < 0}`. -/
def negHalf : Set R3 := {x : R3 | x 0 < 0}

/-- The open half-space `{-L/4 < x₀}`. -/
def posHalf (L : ℝ) : Set R3 := {x : R3 | -(L / 4) < x 0}

theorem isLinearMap_smul_coord (s : ℝ) (j : Fin 3) : IsLinearMap ℝ fun x : R3 => s * x j :=
  ⟨fun x y => by simp only [PiLp.add_apply]; ring,
    fun c x => by simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩

theorem isLinearMap_coord (j : Fin 3) : IsLinearMap ℝ fun x : R3 => x j :=
  ⟨fun x y => by simp only [PiLp.add_apply],
    fun c x => by simp only [PiLp.smul_apply, smul_eq_mul]⟩

theorem isOpen_slabSet (L s : ℝ) (j : Fin 3) : IsOpen (slabSet L s j) :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_coord j))

theorem convex_slabSet (L s : ℝ) (j : Fin 3) : Convex ℝ (slabSet L s j) :=
  convex_halfSpace_gt (isLinearMap_smul_coord s j) _

theorem isOpen_negHalf : IsOpen negHalf := isOpen_lt (continuous_coord 0) continuous_const

theorem convex_negHalf : Convex ℝ negHalf := convex_halfSpace_lt (isLinearMap_coord 0) _

theorem isOpen_posHalf (L : ℝ) : IsOpen (posHalf L) :=
  isOpen_lt continuous_const (continuous_coord 0)

theorem convex_posHalf (L : ℝ) : Convex ℝ (posHalf L) :=
  convex_halfSpace_gt (isLinearMap_coord 0) _

theorem notMem_box_of_slab {L s : ℝ} (hs : s = 1 ∨ s = -1) {j : Fin 3} {x : R3}
    (hx : x ∈ slabSet L s j) : x ∉ boxSetND b3 (L / 2) := by
  intro hb
  have := mem_boxSetND_b3.1 hb j
  simp only [slabSet, Set.mem_ofPred_eq] at hx
  rcases hs with rfl | rfl <;> linarith [this.1, this.2]

/-- A point of `ℝ³` from its coordinates. -/
def mkPt (f : Fin 3 → ℝ) : R3 := WithLp.toLp 2 f

@[simp] theorem mkPt_apply (f : Fin 3 → ℝ) (k : Fin 3) : mkPt f k = f k := rfl

/-- One chain step for the witness: an open convex set inside a slab, meeting the exterior. -/
theorem coreHalves_step {L s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin 3) {Z O : Set R3} (i : Fin 3)
    (hZ : PcChainReach L (L / 2) (coreHalvesLabel L) Z) (hOsub : O ⊆ slabSet L s j)
    (hO : IsOpen O) (hOc : Convex ℝ O) {p : R3} (hp : p ∈ O) (hpo : p ∈ outerSet L)
    (hlab : ∀ x ∈ O, x ∉ Z → coreHalvesLabel L x = i) :
    PcChainReach L (L / 2) (coreHalvesLabel L) (Z ∪ O) :=
  PcChainReach.step i hZ hO hOc.isPreconnected
    (Set.disjoint_left.2 fun _ hx => notMem_box_of_slab hs (hOsub hx)) ⟨p, hp, hZ.outer_subset hpo⟩
    (Eventually.of_forall fun x hx hxZ => hlab x hx hxZ)

/-- The two chain steps through the slab `{L/4 < s xⱼ}`, `j ≠ 0`: first its part in `{x₀ < 0}`
(label `1`), then its part in `{-L/4 < x₀}` (label `2` off the first part). -/
theorem coreHalves_pair {L s : ℝ} (hL : 0 < L) (hs : s = 1 ∨ s = -1) {j : Fin 3} (hj : j ≠ 0)
    {Z : Set R3} (hZ : PcChainReach L (L / 2) (coreHalvesLabel L) Z) :
    PcChainReach L (L / 2) (coreHalvesLabel L)
      ((Z ∪ (slabSet L s j ∩ negHalf)) ∪ (slabSet L s j ∩ posHalf L)) := by
  have hsL : s * (s * L) = L := by rcases hs with rfl | rfl <;> ring
  have habs : L / 2 < |s * L| := by
    rcases hs with rfl | rfl <;> simp [abs_of_pos hL] <;> linarith
  have h0j : (0 : Fin 3) ≠ j := Ne.symm hj
  have hZ1 := coreHalves_step hs j 1 hZ Set.inter_subset_left
    ((isOpen_slabSet L s j).inter isOpen_negHalf) ((convex_slabSet L s j).inter convex_negHalf)
    (p := mkPt fun k => if k = j then s * L else if k = 0 then -(L / 8) else 0)
    ⟨by simp only [slabSet, Set.mem_ofPred_eq, mkPt_apply, ↓reduceIte, hsL]; linarith,
      by simp only [negHalf, Set.mem_ofPred_eq, mkPt_apply, ite_eq_right h0j, ↓reduceIte]; linarith⟩
    (Set.mem_iUnion.2 ⟨j, by simp only [Set.mem_ofPred_eq, mkPt_apply, ↓reduceIte]; exact habs⟩)
    fun x hx _ => by
      rw [coreHalvesLabel_of_notMem (notMem_box_of_slab hs hx.1),
        ite_eq_left (show x 0 < 0 from hx.2)]
  refine coreHalves_step hs j 2 hZ1 Set.inter_subset_left
    ((isOpen_slabSet L s j).inter (isOpen_posHalf L))
    ((convex_slabSet L s j).inter (convex_posHalf L))
    (p := mkPt fun k => if k = j then s * L else 0)
    ⟨by simp only [slabSet, Set.mem_ofPred_eq, mkPt_apply, ↓reduceIte, hsL]; linarith,
      by simp only [posHalf, Set.mem_ofPred_eq, mkPt_apply, ite_eq_right h0j]; linarith⟩
    (Set.mem_iUnion.2 ⟨j, by simp only [Set.mem_ofPred_eq, mkPt_apply, ↓reduceIte]; exact habs⟩)
    fun x hx hxZ => ?_
  have hx0 : ¬ x 0 < 0 := fun hneg => hxZ (Or.inr ⟨hx.1, hneg⟩)
  rw [coreHalvesLabel_of_notMem (notMem_box_of_slab hs hx.1), ite_eq_right hx0]

/-- The full slab `{L/4 < s x₀}` (label `1` for `s = -1`, `2` for `s = 1`). -/
theorem coreHalves_slab0 {L s : ℝ} (hL : 0 < L) (hs : s = 1 ∨ s = -1) {Z : Set R3}
    (hZ : PcChainReach L (L / 2) (coreHalvesLabel L) Z) :
    PcChainReach L (L / 2) (coreHalvesLabel L) (Z ∪ slabSet L s 0) := by
  have hsL : s * (s * L) = L := by rcases hs with rfl | rfl <;> ring
  have habs : L / 2 < |s * L| := by
    rcases hs with rfl | rfl <;> simp [abs_of_pos hL] <;> linarith
  refine coreHalves_step hs 0 (if s = 1 then 2 else 1) hZ le_rfl (isOpen_slabSet L s 0)
    (convex_slabSet L s 0) (p := mkPt fun k => if k = 0 then s * L else 0)
    (by simp only [slabSet, Set.mem_ofPred_eq, mkPt_apply, ↓reduceIte, hsL]; linarith)
    (Set.mem_iUnion.2 ⟨0, by simp only [Set.mem_ofPred_eq, mkPt_apply, ↓reduceIte]; exact habs⟩)
    fun x hx _ => ?_
  rw [coreHalvesLabel_of_notMem (notMem_box_of_slab hs hx)]
  simp only [slabSet, Set.mem_ofPred_eq] at hx
  rcases hs with rfl | rfl
  · have hx0 : ¬ x 0 < 0 := not_lt.mpr (by linarith)
    have h11 : (1 : ℝ) = 1 := rfl
    rw [ite_eq_right hx0, ite_eq_left h11]
  · have hx0 : x 0 < 0 := by linarith
    have h11 : ¬ (-1 : ℝ) = 1 := by norm_num
    rw [ite_eq_left hx0, ite_eq_right h11]

/-- The shell of the witness is covered by a chain. -/
theorem coreHalves_reach {L : ℝ} (hL : 0 < L) :
    ∃ Z, PcChainReach L (L / 2) (coreHalvesLabel L) Z ∧
      ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 (L / 2) → x ∈ Z := by
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hj1 : (1 : Fin 3) ≠ 0 := by decide
  have hj2 : (2 : Fin 3) ≠ 0 := by decide
  have hR := coreHalves_pair hL hm hj2 <| coreHalves_pair hL h1 hj2 <|
    coreHalves_pair hL hm hj1 <| coreHalves_pair hL h1 hj1 <|
    coreHalves_slab0 hL h1 <| coreHalves_slab0 hL hm PcChainReach.base
  refine ⟨_, hR, ?_⟩
  have hne : ∀ᵐ x ∂(μBox3 L), ∀ k : Fin 3, x k ≠ -(L / 2) / 2 :=
    ae_all_iff.2 fun k => ae_coord_ne_μBox3 k _
  filter_upwards [hne] with x hx hxn
  rw [mem_boxSetND_b3] at hxn
  push Not at hxn
  obtain ⟨k, hk⟩ := hxn
  -- `x` lies in a slab `{L/4 < s xₖ}`
  have hslab : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ L / 4 < s * x k := by
    by_cases hlo : -(L / 2) / 2 < x k
    · exact ⟨1, Or.inl rfl, by have := hk hlo; linarith⟩
    · have hlt : x k < -(L / 2) / 2 := lt_of_le_of_ne (not_lt.mp hlo) (hx k)
      exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨s, hs, hxs⟩ := hslab
  have hhalf : ∀ (s : ℝ) (j : Fin 3), x ∈ slabSet L s j →
      x ∈ slabSet L s j ∩ negHalf ∨ x ∈ slabSet L s j ∩ posHalf L := fun s j h => by
    by_cases hx0 : x 0 < 0
    · exact Or.inl ⟨h, hx0⟩
    · refine Or.inr ⟨h, ?_⟩
      change -(L / 4) < x 0
      linarith [not_lt.mp hx0]
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  simp only [Set.mem_union]
  rcases hk3 with rfl | rfl | rfl <;> rcases hs with rfl | rfl
  · have h : x ∈ slabSet L 1 0 := hxs
    simp [h]
  · have h : x ∈ slabSet L (-1) 0 := hxs
    simp [h]
  · rcases hhalf 1 1 hxs with h | h <;> simp [h]
  · rcases hhalf (-1) 1 hxs with h | h <;> simp [h]
  · rcases hhalf 1 2 hxs with h | h <;> simp [h]
  · rcases hhalf (-1) 2 hxs with h | h <;> simp [h]

theorem hasFacePatch_coreHalvesLabel_one {L : ℝ} (hL : 0 < L) :
    HasFacePatch L (coreHalvesLabel L) 1 := by
  refine ⟨mkPt fun k => if k = 0 then -(L / 2) else 0, ⟨0, ?_, fun i hi => ?_⟩, L / 4,
    by positivity, Eventually.of_forall fun x hx => ?_⟩
  · simp only [mkPt_apply, ↓reduceIte, abs_neg, abs_of_pos (half_pos hL)]
  · simp only [mkPt_apply, ite_eq_right hi, abs_zero]; positivity
  · have h0 := (PiLp.norm_apply_le (x - mkPt fun k => if k = 0 then -(L / 2) else 0) 0).trans_lt hx
    simp only [PiLp.sub_apply, mkPt_apply, ↓reduceIte, Real.norm_eq_abs] at h0
    have := abs_lt.mp h0
    have hxs : x ∈ slabSet L (-1) 0 := by
      simp only [slabSet, Set.mem_ofPred_eq]; linarith [this.2]
    have hx0 : x 0 < 0 := by linarith [this.2]
    rw [coreHalvesLabel_of_notMem (notMem_box_of_slab (Or.inr rfl) hxs), ite_eq_left hx0]

theorem hasFacePatch_coreHalvesLabel_two {L : ℝ} (hL : 0 < L) :
    HasFacePatch L (coreHalvesLabel L) 2 := by
  refine ⟨mkPt fun k => if k = 0 then L / 2 else 0, ⟨0, ?_, fun i hi => ?_⟩, L / 4,
    by positivity, Eventually.of_forall fun x hx => ?_⟩
  · simp only [mkPt_apply, ↓reduceIte, abs_of_pos (half_pos hL)]
  · simp only [mkPt_apply, ite_eq_right hi, abs_zero]; positivity
  · have h0 := (PiLp.norm_apply_le (x - mkPt fun k => if k = 0 then L / 2 else 0) 0).trans_lt hx
    simp only [PiLp.sub_apply, mkPt_apply, ↓reduceIte, Real.norm_eq_abs] at h0
    have := abs_lt.mp h0
    have hxs : x ∈ slabSet L 1 0 := by
      simp only [slabSet, Set.mem_ofPred_eq]; linarith [this.1]
    have hx0 : ¬ x 0 < 0 := not_lt.mpr (by linarith [this.1])
    rw [coreHalvesLabel_of_notMem (notMem_box_of_slab (Or.inl rfl) hxs), ite_eq_right hx0]

theorem hasFacePatch_coreHalvesLabel_zero {L : ℝ} (hL : 0 < L) :
    HasFacePatch (L / 2) (coreHalvesLabel L) 0 := by
  refine ⟨mkPt fun k => if k = 0 then -(L / 2) / 2 else 0, ⟨0, ?_, fun i hi => ?_⟩, 1, one_pos,
    ?_⟩
  · simp only [mkPt_apply, ↓reduceIte, neg_div, abs_neg, abs_of_pos (by positivity : 0 < L / 2 / 2)]
  · simp only [mkPt_apply, ite_eq_right hi, abs_zero]; positivity
  · rw [ae_restrict_iff' (measurableSet_boxSetND b3 (L / 2))]
    exact Eventually.of_forall fun x hx _ => by simp [coreHalvesLabel, hx]

/-- **Witness: an interior block surrounded by two blocks.** The core `Q_{L/2}` does not touch
`∂Q_L` and its surrounding shell is cut into the halves `{x₀ < 0}` and `{x₀ ≥ 0}`. Conductivities
with independent values in `[a, b]` on the three blocks are Lipschitz-stably determined by finitely
many DtN measurements on `∂Q_L`. -/
theorem coreHalves_lipschitz_stability_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hab : a ≤ b) :
    ∃ G : Finset C2Fun, ∃ c : ℝ, 0 < c ∧ ∀ (σ τ : Fin 3 → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      c * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha
            (isMeasurableAnisoElliptic_pcField (L := L) (measurable_coreHalvesLabel L) hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha
            (isMeasurableAnisoElliptic_pcField (L := L) (measurable_coreHalvesLabel L) hτ)
            (c2H1 L hL g) (c2H1 L hL g)| := by
  have hL₂ : 0 < L / 2 := by positivity
  refine pc_lipschitz_stability_of_definiteOn hL ha hab (measurable_coreHalvesLabel L) ?_
  obtain ⟨Z, hZ, hcov⟩ := coreHalves_reach hL
  refine harrachDefiniteOn_of_chainShell hL hL₂ (by linarith) ha hab
    (measurable_coreHalvesLabel L) hZ hcov (T := {1, 2})
    (Eventually.of_forall fun x hxn => ?_) (fun j hj => ?_) ?_
  · rw [coreHalvesLabel_of_notMem hxn]
    split_ifs <;> simp
  · rcases hj with rfl | rfl
    · exact hasFacePatch_coreHalvesLabel_one hL
    · exact hasFacePatch_coreHalvesLabel_two hL
  · refine harrachDefiniteOn_of_face_patches hL₂ ha hab (measurable_coreHalvesLabel L)
      fun j hj => ?_
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd (by simp) hj.2
      · exact absurd (by simp) hj.2
    rw [hj0]; exact hasFacePatch_coreHalvesLabel_zero hL

end Witness

end MathlibExt.Analysis.Scattering.PiecewiseConstChainRunge3D
