/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PiecewiseConstLipschitzStability3D

/-!
# Lipschitz Stability from Finitely Many Measurements: Pieces Touching Any Face (AH68S, rung R3a)

`AH68S` (`PiecewiseConstLipschitzStability3D`) proves Lipschitz stability from finitely many
measurements for piecewise-constant conductivities whose every piece contains a patch of the open
bottom face `{x₂ = -L/2}`. Here the bottom face is replaced by **any** of the six open faces of
`Q_L`, piece by piece.

1. **Cube symmetries of the measurable DtN form.** `weakAnisoDtNPairingMeas_isoMat3_comp`: for a
   linear isometry `T` of `ℝ³` that preserves `μBox3 L` and the boundary-vanishing class, the
   quadratic DtN form of `γ ∘ T` at `g` equals that of `γ` at `g ∘ T⁻¹`. Proved from the variational
   `sInf` formula of `AH64` and the change of variables `x ↦ T x`, for merely measurable `γ`.
2. **Bottom-to-face isometries.** `bottomFaceIso j s` maps the bottom face onto the face
   `{x_j = ±L/2}`; every point of an open face is the image of a point of the open bottom face.
3. **Boundary monotonicity on any face** and the definiteness property
   `harrachDefinite_of_face_patches`, hence the unconditional theorem
   `pc_lipschitz_stability_face_patches_3D_H1`.

**Attribution.** As in `AH68S`: B. Harrach, Inverse Problems 35 (2019) 024005; the cube symmetries
are those of `AH63` (`SineSeriesHarmonicSlab3D.faceIso`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.PiecewiseConstAnyFaceDefinite3D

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
open MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D
open MathlibExt.Analysis.Scattering.PiecewiseConstLipschitzStability3D

/-! ## Section 1: Isometry invariance of the measurable DtN form -/

section Transport

theorem anisoWeakBilin_isoMat3_eq_integral {L : ℝ} (γ : R3 → ℝ) (u v : R3 → ℝ) :
    anisoWeakBilin L (isoMat3 γ) u v =
      ∫ x, γ x * ∑ i : Fin 3, gradVec u x i * gradVec v x i ∂(μBox3 L) := by
  unfold anisoWeakBilin anisoWeakEnergy
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `∑ᵢ f(eᵢ)²` is the squared norm of the Riesz representative of `f`. -/
theorem sum_apply_single_sq (f : R3 →L[ℝ] ℝ) :
    ∑ i : Fin 3, f (EuclideanSpace.single i 1) * f (EuclideanSpace.single i 1) =
      ‖(InnerProductSpace.toDual ℝ R3).symm f‖ ^ 2 := by
  set v := (InnerProductSpace.toDual ℝ R3).symm f
  have hv : ∀ w : R3, f w = ⟪v, w⟫ := fun w => by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := R3) (x := w) (y := f)
    exact h.symm
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv, EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs, sq]
  simp

/-- The squared gradient is invariant under composition with a linear isometry. -/
theorem sum_gradVec_sq_comp_symm (T : R3 ≃ₗᵢ[ℝ] R3) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (x : R3) :
    ∑ i : Fin 3, gradVec (u ∘ T.symm) (T x) i * gradVec (u ∘ T.symm) (T x) i =
      ∑ i : Fin 3, gradVec u x i * gradVec u x i := by
  have hfd : fderiv ℝ (u ∘ T.symm) (T x) =
      (fderiv ℝ u x).comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    have h1 := (hu.differentiable one_ne_zero (T.symm (T x))).hasFDerivAt.comp (T x)
      T.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    rw [T.symm_apply_apply] at h1
    exact h1.fderiv
  change ∑ i : Fin 3, fderiv ℝ (u ∘ T.symm) (T x) (EuclideanSpace.single i 1) *
      fderiv ℝ (u ∘ T.symm) (T x) (EuclideanSpace.single i 1) =
    ∑ i : Fin 3, fderiv ℝ u x (EuclideanSpace.single i 1) *
      fderiv ℝ u x (EuclideanSpace.single i 1)
  rw [sum_apply_single_sq, sum_apply_single_sq, hfd]
  set v := (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ u x)
  have hdual : (InnerProductSpace.toDual ℝ R3).symm
      ((fderiv ℝ u x).comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap) = T v := by
    apply (InnerProductSpace.toDual ℝ R3).injective
    ext w
    rw [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply]
    have hv : fderiv ℝ u x (T.symm w) = ⟪v, T.symm w⟫ := by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := R3)
        (x := T.symm w) (y := fderiv ℝ u x)
      exact h.symm
    change fderiv ℝ u x (T.symm w) = ⟪T v, w⟫
    rw [hv, ← T.inner_map_map v (T.symm w), T.apply_symm_apply]
  rw [hdual, T.norm_map]

/-- Change of variables for the isotropic Dirichlet energy under a `μBox3`-preserving isometry. -/
theorem anisoWeakBilin_isoMat3_comp {L : ℝ} (T : R3 ≃ₗᵢ[ℝ] R3)
    (hT : MeasurePreserving T (μBox3 L) (μBox3 L)) (γ : R3 → ℝ) {u : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) :
    anisoWeakBilin L (isoMat3 (γ ∘ T)) u u =
      anisoWeakBilin L (isoMat3 γ) (u ∘ T.symm) (u ∘ T.symm) := by
  rw [anisoWeakBilin_isoMat3_eq_integral, anisoWeakBilin_isoMat3_eq_integral]
  have hemb : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  rw [← hT.integral_comp hemb
    (fun y => γ y * ∑ i : Fin 3, gradVec (u ∘ T.symm) y i * gradVec (u ∘ T.symm) y i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply]
  rw [sum_gradVec_sq_comp_symm T hu x]

/-- **Isometry invariance of the measurable weak DtN form.** -/
theorem weakAnisoDtNPairingMeas_isoMat3_comp {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    (T : R3 ≃ₗᵢ[ℝ] R3) (hT : MeasurePreserving T (μBox3 L) (μBox3 L))
    (hvT : ∀ φ : R3 → ℝ, Continuous φ → VanishesBoxBdryR L φ → VanishesBoxBdryR L (φ ∘ T))
    (hvT' : ∀ φ : R3 → ℝ, Continuous φ → VanishesBoxBdryR L φ →
      VanishesBoxBdryR L (φ ∘ T.symm))
    {γ : R3 → ℝ} (hE : IsMeasurableAnisoElliptic L c C (isoMat3 γ))
    (hE' : IsMeasurableAnisoElliptic L c C (isoMat3 (γ ∘ T))) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hg' : ContDiff ℝ 2 (g ∘ T.symm)) :
    weakAnisoDtNPairingMeas hL hc hE' (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL g (hg.of_le (by norm_num))) =
      weakAnisoDtNPairingMeas hL hc hE (embH1 L hL (g ∘ T.symm) (hg'.of_le (by norm_num)))
        (embH1 L hL (g ∘ T.symm) (hg'.of_le (by norm_num))) := by
  have hT2 : ContDiff ℝ 2 T := T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hTi2 : ContDiff ℝ 2 T.symm :=
    T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  rw [weakAnisoDtNQuadMeas_eq_sInf_smooth hL hc hE' hg,
    weakAnisoDtNQuadMeas_eq_sInf_smooth hL hc hE hg']
  congr 1
  ext E
  constructor
  · rintro ⟨e, he, hbe, rfl⟩
    refine ⟨e ∘ T.symm, he.comp hTi2, hvT' e he.continuous hbe, ?_⟩
    rw [anisoWeakBilin_isoMat3_comp T hT γ (u := g + e) ((hg.add he).of_le (by norm_num))]
    rfl
  · rintro ⟨e, he, hbe, rfl⟩
    refine ⟨e ∘ T, he.comp hT2, hvT e he.continuous hbe, ?_⟩
    rw [anisoWeakBilin_isoMat3_comp T hT γ (u := g + e ∘ T)
      ((hg.add (he.comp hT2)).of_le (by norm_num))]
    have hcomp : (g + e ∘ T) ∘ T.symm = g ∘ T.symm + e := by
      ext y; simp
    rw [hcomp]

end Transport

/-! ## Section 2: Bottom-to-face isometries -/

section Faces

/-- The signed coordinate permutation mapping the bottom face `{x₂ = -L/2}` onto the face
`{x_j = L/2}` (`s = true`) or `{x_j = -L/2}` (`s = false`). -/
noncomputable def bottomFaceIso (j : Fin 3) (s : Bool) : R3 ≃ₗᵢ[ℝ] R3 :=
  (SineSeriesHarmonicSlab3D.faceIso 2 false).symm.trans (SineSeriesHarmonicSlab3D.faceIso j s)

theorem measurePreserving_faceIso_symm {L : ℝ} (j : Fin 3) (s : Bool) :
    MeasurePreserving (SineSeriesHarmonicSlab3D.faceIso j s).symm (μBox3 L) (μBox3 L) := by
  have h : MeasurePreserving (SineSeriesHarmonicSlab3D.faceIso j s).toHomeomorph.toMeasurableEquiv
      (μBox3 L) (μBox3 L) := SineSeriesHarmonicSlab3D.measurePreserving_faceIso j s
  exact h.symm

theorem measurePreserving_bottomFaceIso {L : ℝ} (j : Fin 3) (s : Bool) :
    MeasurePreserving (bottomFaceIso j s) (μBox3 L) (μBox3 L) :=
  (SineSeriesHarmonicSlab3D.measurePreserving_faceIso j s).comp
    (measurePreserving_faceIso_symm 2 false)

theorem vanishesBoxBdryR_comp_bottomFaceIso {L : ℝ} (hL : 0 < L) (j : Fin 3) (s : Bool)
    (φ : R3 → ℝ) (hφ : Continuous φ) (hb : VanishesBoxBdryR L φ) :
    VanishesBoxBdryR L (φ ∘ bottomFaceIso j s) :=
  SineSeriesHarmonicSlab3D.vanishesBoxBdryR_comp_faceIso_symm hL 2 false
    (hφ.comp (SineSeriesHarmonicSlab3D.faceIso j s).continuous)
    (SineSeriesHarmonicSlab3D.vanishesBoxBdryR_comp_faceIso hL j s hφ hb)

theorem vanishesBoxBdryR_comp_bottomFaceIso_symm {L : ℝ} (hL : 0 < L) (j : Fin 3) (s : Bool)
    (φ : R3 → ℝ) (hφ : Continuous φ) (hb : VanishesBoxBdryR L φ) :
    VanishesBoxBdryR L (φ ∘ (bottomFaceIso j s).symm) :=
  SineSeriesHarmonicSlab3D.vanishesBoxBdryR_comp_faceIso_symm hL j s
    (hφ.comp (SineSeriesHarmonicSlab3D.faceIso 2 false).continuous)
    (SineSeriesHarmonicSlab3D.vanishesBoxBdryR_comp_faceIso hL 2 false hφ hb)

theorem bottomFaceIso_pt3_apply (j : Fin 3) (s : Bool) (x₀ : R2) (z : ℝ) (k : Fin 3) :
    bottomFaceIso j s (pt3 x₀ z) k =
      (if Equiv.swap 0 j k = 0 ∧ !s then (-1 : ℝ) else 1) *
        (if Equiv.swap 0 j k = 0 then -z else if Equiv.swap 0 j k = 1 then x₀ 1 else x₀ 0) := by
  change SineSeriesHarmonicSlab3D.faceIso j s
    ((SineSeriesHarmonicSlab3D.faceIso 2 false).symm (pt3 x₀ z)) k = _
  rw [SineSeriesHarmonicSlab3D.faceIso_apply]
  congr 1
  rw [SineSeriesHarmonicSlab3D.faceIso_symm_apply]
  generalize Equiv.swap 0 j k = m
  fin_cases m <;> simp [pt3_apply_0, pt3_apply_1, pt3_apply_2, Equiv.swap_apply_of_ne_of_ne]

/-- Every point of an open face of `Q_L` is the image under some `bottomFaceIso` of a point of the
open bottom face. -/
theorem exists_bottomFaceIso_eq {L : ℝ} {p : R3} {j : Fin 3} (hpj : |p j| = L / 2)
    (hpi : ∀ i, i ≠ j → |p i| < L / 2) :
    ∃ s : Bool, ∃ x₀ : R2, |x₀ 0| < L / 2 ∧ |x₀ 1| < L / 2 ∧
      bottomFaceIso j s (pt3 x₀ (-L / 2)) = p := by
  have hL : 0 ≤ L / 2 := hpj ▸ abs_nonneg _
  have hsgn : p j = L / 2 ∨ p j = -(L / 2) := (abs_eq hL).mp hpj
  -- the two coordinates of `p` other than `j`
  set i₀ : Fin 3 := Equiv.swap 0 j 2
  set i₁ : Fin 3 := Equiv.swap 0 j 1
  have hi₀ : i₀ ≠ j := by
    intro h; have := congrArg (Equiv.swap 0 j) h; simp [i₀] at this
  have hi₁ : i₁ ≠ j := by
    intro h; have := congrArg (Equiv.swap 0 j) h; simp [i₁] at this
  refine ⟨decide (p j = L / 2), WithLp.toLp 2 ![p i₀, p i₁], by simpa using hpi i₀ hi₀,
    by simpa using hpi i₁ hi₁, ?_⟩
  ext k
  rw [bottomFaceIso_pt3_apply]
  by_cases hk : Equiv.swap 0 j k = 0
  · have hkj : k = j := by
      have := congrArg (Equiv.swap 0 j) hk; simpa using this
    subst hkj
    by_cases hpk : p k = L / 2
    · simp [hk, hpk]; ring
    · have h : p k = -(L / 2) := hsgn.resolve_left hpk
      have hne : ¬ -(L / 2) = L / 2 := fun e => hpk (h.trans e)
      simp [hk, h, hne]; ring
  · have hk' : k = Equiv.swap 0 j (Equiv.swap 0 j k) := by simp
    by_cases hk1 : Equiv.swap 0 j k = 1
    · simp only [hk1, ite_true]
      rw [hk', hk1]; simp [i₁]
    · have hk2 : Equiv.swap 0 j k = 2 := by
        generalize Equiv.swap 0 j k = m at hk hk1; fin_cases m <;> simp_all
      simp only [hk2]
      rw [hk', hk2]; simp [i₀]

end Faces

/-! ## Section 3: Definiteness for partitions whose pieces reach some face -/

section AnyFace

variable {n : ℕ}

/-- Piece `k` contains a patch of one of the six open faces of `Q_L`: a point `p` with `|p_j| = L/2`
and `|p_i| < L/2` for `i ≠ j`, and a ball around `p` on which `lab = k` (a.e. in `Q_L`). -/
def HasFacePatch (L : ℝ) (lab : R3 → Fin n) (k : Fin n) : Prop :=
  ∃ p : R3, (∃ j : Fin 3, |p j| = L / 2 ∧ ∀ i, i ≠ j → |p i| < L / 2) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ᵐ x ∂(μBox3 L), ‖x - p‖ < δ → lab x = k

/-- A bottom patch is a face patch. -/
theorem HasBottomPatch.hasFacePatch {L : ℝ} (hL : 0 < L) {lab : R3 → Fin n} {k : Fin n}
    (h : HasBottomPatch L lab k) : HasFacePatch L lab k := by
  obtain ⟨x₀, hx0, hx1, δ, hδ, hp⟩ := h
  refine ⟨pt3 x₀ (-L / 2), ⟨2, ?_, fun i hi => ?_⟩, δ, hδ, hp⟩
  · rw [pt3_apply_2, neg_div, abs_neg, abs_of_pos (by linarith)]
  · fin_cases i
    · simpa [pt3_apply_0] using hx0
    · simpa [pt3_apply_1] using hx1
    · exact absurd rfl hi

/-- A face patch of `lab` becomes a bottom patch of `lab ∘ bottomFaceIso j s`. -/
theorem HasFacePatch.exists_bottom {L : ℝ} {lab : R3 → Fin n} {k : Fin n}
    (h : HasFacePatch L lab k) :
    ∃ j s, HasBottomPatch L (lab ∘ bottomFaceIso j s) k := by
  obtain ⟨p, ⟨j, hpj, hpi⟩, δ, hδ, hp⟩ := h
  obtain ⟨s, x₀, hx0, hx1, hT⟩ := exists_bottomFaceIso_eq hpj hpi
  refine ⟨j, s, x₀, hx0, hx1, δ, hδ, ?_⟩
  have hqmp := (measurePreserving_bottomFaceIso (L := L) j s).quasiMeasurePreserving
  filter_upwards [hqmp.ae hp] with x hx hxd
  refine hx ?_
  rw [← hT, ← map_sub, LinearIsometryEquiv.norm_map]
  exact hxd

/-- **Boundary monotonicity at any face** for piecewise-constant fields: if the data of `σ₁` is
below the data of `σ₂` for every probe and piece `k` reaches a face, then `σ₁ k ≤ σ₂ k`. -/
theorem pc_value_le_of_pcData_le {L lo hi : ℝ} (hL : 0 < L) (hlo : 0 < lo) (hlh : lo ≤ hi)
    {lab : R3 → Fin n} (hlab : Measurable lab) {k : Fin n} (hpatch : HasFacePatch L lab k)
    {σ₁ σ₂ : Fin n → ℝ} (h₁ : ∀ i, lo ≤ σ₁ i ∧ σ₁ i ≤ hi) (h₂ : ∀ i, lo ≤ σ₂ i ∧ σ₂ i ≤ hi)
    (hle : ∀ g, pcData hL hlo hlh hlab σ₁ g ≤ pcData hL hlo hlh hlab σ₂ g) :
    σ₁ k ≤ σ₂ k := by
  obtain ⟨j, s, x₀, hx0, hx1, δ, hδ, hp⟩ := hpatch.exists_bottom
  set T := bottomFaceIso j s
  have hlab' : Measurable (lab ∘ T) := hlab.comp T.continuous.measurable
  have hE₁ := isMeasurableAnisoElliptic_pcField (L := L) hlab' h₁
  have hE₂ := isMeasurableAnisoElliptic_pcField (L := L) hlab' h₂
  have hF₁ := isMeasurableAnisoElliptic_pcField (L := L) hlab h₁
  have hF₂ := isMeasurableAnisoElliptic_pcField (L := L) hlab h₂
  refine linf_bdry_iso_value_le_of_dtn_le hL hlo hE₁ hE₂ (h₁ k) (h₂ k) hx0 hx1
    (hasEssBdryLimit_pcField hδ hp) (hasEssBdryLimit_pcField hδ hp) fun g hg => ?_
  have hg' : ContDiff ℝ 2 (g ∘ T.symm) :=
    hg.comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have ht₁ := weakAnisoDtNPairingMeas_isoMat3_comp hL hlo T (measurePreserving_bottomFaceIso j s)
    (vanishesBoxBdryR_comp_bottomFaceIso hL j s) (vanishesBoxBdryR_comp_bottomFaceIso_symm hL j s)
    (γ := fun x => σ₁ (lab x)) hF₁ hE₁ hg hg'
  have ht₂ := weakAnisoDtNPairingMeas_isoMat3_comp hL hlo T (measurePreserving_bottomFaceIso j s)
    (vanishesBoxBdryR_comp_bottomFaceIso hL j s) (vanishesBoxBdryR_comp_bottomFaceIso_symm hL j s)
    (γ := fun x => σ₂ (lab x)) hF₂ hE₂ hg hg'
  refine (le_of_eq ht₁).trans (le_trans ?_ (le_of_eq ht₂.symm))
  have h := hle ⟨g ∘ T.symm, hg'⟩
  rw [pcData_eq hL hlo hlh hlo hlab h₁ hF₁, pcData_eq hL hlo hlh hlo hlab h₂ hF₂] at h
  exact h

/-- **Positivity from a face patch.** -/
theorem exists_pos_pcLinForm_of_facePatch {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab) {j : Fin n} (hpatch : HasFacePatch L lab j)
    {σ κ : Fin n → ℝ} (hσ : ∀ i, a ≤ σ i ∧ σ i ≤ b) (hκ1 : ∀ i, |κ i| ≤ 1) (hκj : 0 < κ j) :
    ∃ g, 0 < pcLinForm hL ha hab hlab σ κ g := by
  by_contra hneg
  push Not at hneg
  have hlo : 0 < a / 2 := by positivity
  have hlh : a / 2 ≤ 2 * b := by linarith
  set σ' : Fin n → ℝ := σ + (a / 2) • κ
  have hσl : ∀ i, a / 2 ≤ σ i ∧ σ i ≤ 2 * b := fun i =>
    ⟨by linarith [(hσ i).1], by linarith [(hσ i).2]⟩
  have hσ'l : ∀ i, a / 2 ≤ σ' i ∧ σ' i ≤ 2 * b := fun i => by
    have hk := abs_le.mp (hκ1 i)
    have h1 : -(a / 2) ≤ a / 2 * κ i := by nlinarith [hk.1]
    have h2 : a / 2 * κ i ≤ a / 2 := by nlinarith [hk.2]
    simp only [σ', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> linarith [(hσ i).1, (hσ i).2]
  have hle : ∀ g, pcData hL hlo hlh hlab σ' g ≤ pcData hL hlo hlh hlab σ g := fun g => by
    have h := (pcData_sandwich hL hlo hlh hlab hσ'l hσl g).2
    have hdiff : σ' - σ = (a / 2) • κ := by simp [σ']
    rw [hdiff, pcLinForm_smul] at h
    have hlin : pcLinForm hL hlo hlh hlab σ κ g = pcLinForm hL ha hab hlab σ κ g := by
      unfold pcLinForm
      rw [pcLift_eq hL hlo hlh ha hab hlab hσl hσ]
    rw [hlin] at h
    nlinarith [hneg g]
  have hmono := pc_value_le_of_pcData_le hL hlo hlh hlab hpatch hσ'l hσl hle
  have : σ j + a / 2 * κ j ≤ σ j := by simpa [σ'] using hmono
  nlinarith

/-- **Harrach definiteness for face partitions**: every piece reaches some open face. -/
theorem harrachDefinite_of_face_patches {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab) (hpatch : ∀ j, HasFacePatch L lab j) :
    HarrachDefinite hL ha hab hlab := by
  intro κ hκ
  obtain ⟨j, hj⟩ : ∃ j, κ j ≠ 0 := by
    by_contra h; push Not at h; exact hκ (funext h)
  set m := ‖κ‖
  have hm : 0 < m := norm_pos_iff.mpr hκ
  have hbd : ∀ (ν : Fin n → ℝ), ν = m⁻¹ • κ ∨ ν = -(m⁻¹ • κ) → ∀ i, |ν i| ≤ 1 := by
    intro ν hν i
    have hi : |κ i| ≤ m := by
      have := norm_le_pi_norm κ i; rwa [Real.norm_eq_abs] at this
    have hk : |(m⁻¹ • κ) i| ≤ 1 := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hm]
      exact (inv_mul_le_one₀ hm).mpr hi
    rcases hν with rfl | rfl
    · exact hk
    · rwa [Pi.neg_apply, abs_neg]
  rcases lt_or_gt_of_ne hj with hneg | hpos
  · right
    intro σ hσ
    obtain ⟨g, hg⟩ := exists_pos_pcLinForm_of_facePatch hL ha hab hlab (hpatch j)
      (mem_valueBox.mp hσ) (hbd _ (Or.inr rfl)) (by
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hm) hneg))
    refine ⟨g, ?_⟩
    rw [pcLinForm_neg, pcLinForm_smul] at hg
    have : 0 < m⁻¹ := inv_pos.mpr hm
    nlinarith
  · left
    intro σ hσ
    obtain ⟨g, hg⟩ := exists_pos_pcLinForm_of_facePatch hL ha hab hlab (hpatch j)
      (mem_valueBox.mp hσ) (hbd _ (Or.inl rfl)) (by
        simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.mpr hm) hpos)
    refine ⟨g, ?_⟩
    rw [pcLinForm_smul] at hg
    have : 0 < m⁻¹ := inv_pos.mpr hm
    nlinarith

/-- **Unconditional Lipschitz stability from finitely many measurements** for piecewise-constant
conductivities on a known partition whose every piece contains a patch of some open face of
`Q_L`: there are finitely many `C²` boundary potentials `G` and `c > 0` with
`c · ‖σ - τ‖_∞ ≤ ∑_{g ∈ G} |⟨Λ_σ g, g⟩ - ⟨Λ_τ g, g⟩|` for all `σ, τ ∈ [a, b]ⁿ`. -/
theorem pc_lipschitz_stability_face_patches_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hab : a ≤ b) {lab : R3 → Fin n} (hlab : Measurable lab)
    (hpatch : ∀ j, HasFacePatch L lab j) :
    ∃ G : Finset C2Fun, ∃ c : ℝ, 0 < c ∧ ∀ (σ τ : Fin n → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      c * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hτ)
            (c2H1 L hL g) (c2H1 L hL g)| := by
  obtain ⟨G, c, hc, hstab⟩ := pc_lipschitz_stability_of_definite hL ha hab hlab
    (harrachDefinite_of_face_patches hL ha hab hlab hpatch)
  refine ⟨G, c, hc, fun σ τ hσ hτ => ?_⟩
  have h := hstab σ (mem_valueBox.mpr hσ) τ (mem_valueBox.mpr hτ)
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun g _ => ?_))
  rw [pcData_eq hL ha hab ha hlab hσ (isMeasurableAnisoElliptic_pcField hlab hσ),
    pcData_eq hL ha hab ha hlab hτ (isMeasurableAnisoElliptic_pcField hlab hτ)]

end AnyFace

/-! ## Section 4: Interior pieces behind a constant shell (layer peeling) -/

section Peeling

variable {n : ℕ}

/-- Harrach definiteness restricted to directions `κ` supported in `S`. -/
def HarrachDefiniteOn {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b) {lab : R3 → Fin n}
    (hlab : Measurable lab) (S : Set (Fin n)) : Prop :=
  ∀ κ : Fin n → ℝ, κ ≠ 0 → (∀ i, i ∉ S → κ i = 0) →
    (∀ σ ∈ valueBox a b, ∃ g, 0 < pcLinForm hL ha hab hlab σ κ g) ∨
      (∀ σ ∈ valueBox a b, ∃ g, pcLinForm hL ha hab hlab σ κ g < 0)

theorem harrachDefinite_of_on_univ {L a b : ℝ} {hL : 0 < L} {ha : 0 < a} {hab : a ≤ b}
    {lab : R3 → Fin n} {hlab : Measurable lab}
    (h : HarrachDefiniteOn hL ha hab hlab Set.univ) : HarrachDefinite hL ha hab hlab :=
  fun κ hκ => h κ hκ fun i hi => absurd (Set.mem_univ i) hi

/-- One direction `κ` is definite as soon as a piece with `κ j ≠ 0` reaches a face. -/
theorem definite_dir_of_facePatch {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab) {j : Fin n} (hpatch : HasFacePatch L lab j)
    {κ : Fin n → ℝ} (hj : κ j ≠ 0) :
    (∀ σ ∈ valueBox a b, ∃ g, 0 < pcLinForm hL ha hab hlab σ κ g) ∨
      (∀ σ ∈ valueBox a b, ∃ g, pcLinForm hL ha hab hlab σ κ g < 0) := by
  have hκ : κ ≠ 0 := fun h => hj (by simp [h])
  set m := ‖κ‖
  have hm : 0 < m := norm_pos_iff.mpr hκ
  have hbd : ∀ (ν : Fin n → ℝ), ν = m⁻¹ • κ ∨ ν = -(m⁻¹ • κ) → ∀ i, |ν i| ≤ 1 := by
    intro ν hν i
    have hi : |κ i| ≤ m := by
      have := norm_le_pi_norm κ i; rwa [Real.norm_eq_abs] at this
    have hk : |(m⁻¹ • κ) i| ≤ 1 := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hm]
      exact (inv_mul_le_one₀ hm).mpr hi
    rcases hν with rfl | rfl
    · exact hk
    · rwa [Pi.neg_apply, abs_neg]
  rcases lt_or_gt_of_ne hj with hneg | hpos
  · right
    intro σ hσ
    obtain ⟨g, hg⟩ := exists_pos_pcLinForm_of_facePatch hL ha hab hlab hpatch
      (mem_valueBox.mp hσ) (hbd _ (Or.inr rfl)) (by
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hm) hneg))
    refine ⟨g, ?_⟩
    rw [pcLinForm_neg, pcLinForm_smul] at hg
    have : 0 < m⁻¹ := inv_pos.mpr hm
    nlinarith
  · left
    intro σ hσ
    obtain ⟨g, hg⟩ := exists_pos_pcLinForm_of_facePatch hL ha hab hlab hpatch
      (mem_valueBox.mp hσ) (hbd _ (Or.inl rfl)) (by
        simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos (inv_pos.mpr hm) hpos)
    refine ⟨g, ?_⟩
    rw [pcLinForm_smul] at hg
    have : 0 < m⁻¹ := inv_pos.mpr hm
    nlinarith

/-- Pieces whose labels in `S` all reach a face give definiteness on `S`. -/
theorem harrachDefiniteOn_of_face_patches {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hab : a ≤ b)
    {lab : R3 → Fin n} (hlab : Measurable lab) {S : Set (Fin n)}
    (hpatch : ∀ j ∈ S, HasFacePatch L lab j) : HarrachDefiniteOn hL ha hab hlab S := by
  intro κ hκ hS
  obtain ⟨j, hj⟩ : ∃ j, κ j ≠ 0 := by
    by_contra h; push Not at h; exact hκ (funext h)
  have hjS : j ∈ S := by by_contra h; exact hj (hS j h)
  exact definite_dir_of_facePatch hL ha hab hlab (hpatch j hjS) hj

/-- The energy of a piece lying inside `Q_{L₂}` is seen by the restriction to `Q_{L₂}`. -/
theorem pieceEnergy_restrH1 {L₁ L₂ : ℝ} (hL₂ : 0 < L₂) (h : L₂ ≤ L₁) {lab : R3 → Fin n}
    {i : Fin n} (hoff : ∀ᵐ x ∂(μBox3 L₁), x ∉ boxSetND b3 L₂ → lab x ≠ i) (U : H1Box3 L₁) :
    pieceEnergy L₁ lab i U = pieceEnergy L₂ lab i (restrH1 hL₂ h U) := by
  unfold pieceEnergy h1AnisoBilin
  rw [setIntegral_box_eq_of_zero_off h]
  · refine integral_congr_ae ?_
    filter_upwards [restrH1_coeFn hL₂ h U] with x hx
    rw [hx]
  · filter_upwards [hoff] with x hx hxn
    simp [dotProduct_isoMat3_mulVec, pieceInd, hx hxn]

/-- **Peeling a constant shell.** Let the shell `Q_L \ Q_{L₂}` lie in the single piece `k₀`, and
let `κ k₀ = 0`. A probe on the inner cube `Q_{L₂}` with positive sandwich form gives a probe on
`Q_L` with positive sandwich form (Runge density through the shell, `AH68`). -/
theorem exists_pos_pcLinForm_of_inner {L L₂ a b : ℝ} (hL : 0 < L) (hL₂ : 0 < L₂) (h : L₂ < L)
    (ha : 0 < a) (hab : a ≤ b) {lab : R3 → Fin n} (hlab : Measurable lab) {k₀ : Fin n}
    (hshell : ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L₂ → lab x = k₀) {κ σ : Fin n → ℝ}
    (hκ0 : κ k₀ = 0) {G : C2Fun} (hG : 0 < pcLinForm hL₂ ha hab hlab σ κ G) :
    ∃ g, 0 < pcLinForm hL ha hab hlab σ κ g := by
  set σ' := clampVec a b σ
  have hE := isMeasurableAnisoElliptic_pcField (L := L) hlab (clampVec_mem hab σ)
  have hc : σ' k₀ ≠ 0 := (ha.trans_le (clampVec_mem hab σ k₀).1).ne'
  have hA : ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L₂ →
      pcField lab σ' x = σ' k₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    hshell.mono fun x hx hxn => by simp [pcField, isoMat3, hx hxn]
  have hdens := runge_density_harm_inner_cube_3D_H1 hL hL₂ h ha hc hE hA G.1 G.2
  set Φ : H1Box3 L₂ → ℝ := fun w => ∑ i, κ i * pieceEnergy L₂ lab i w
  have hΦc : Continuous Φ :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pieceEnergy hL₂ hlab i)
  have hmem : weakAnisoDirichletLiftMeas hL₂ ha (isMeasurableAnisoElliptic_restrict hE h.le)
      (embH1 L₂ hL₂ G.1 (G.2.of_le (by norm_num))) ∈
      closure (rungeSpace hL hL₂ h.le ha hE : Set (H1Box3 L₂)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hdens
  obtain ⟨w, hw, ⟨g, hg, rfl⟩⟩ := mem_closure_iff.mp hmem {w | 0 < Φ w}
    (isOpen_lt continuous_const hΦc) hG
  refine ⟨⟨g, hg⟩, ?_⟩
  refine lt_of_lt_of_eq hw (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : i = k₀
  · subst hi; rw [hκ0, zero_mul, zero_mul]
  · congr 1
    have hoff : ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L₂ → lab x ≠ i :=
      hshell.mono fun x hx hxn => by rw [hx hxn]; exact Ne.symm hi
    exact (pieceEnergy_restrH1 hL₂ h.le hoff _).symm

/-- **Definiteness through a constant shell.** If the shell `Q_L \ Q_{L₂}` lies in the piece `k₀`,
which reaches a face of `Q_L`, and the pieces are definite on the inner cube `Q_{L₂}` for
directions supported in `S \ {k₀}`, then they are definite on `Q_L` for directions supported in
`S`. Iterating gives nested ("onion") partitions with arbitrary inner pieces. -/
theorem harrachDefiniteOn_of_shell {L L₂ a b : ℝ} (hL : 0 < L) (hL₂ : 0 < L₂) (h : L₂ < L)
    (ha : 0 < a) (hab : a ≤ b) {lab : R3 → Fin n} (hlab : Measurable lab) {k₀ : Fin n}
    {S : Set (Fin n)} (hshell : ∀ᵐ x ∂(μBox3 L), x ∉ boxSetND b3 L₂ → lab x = k₀)
    (hpatch : HasFacePatch L lab k₀) (hin : HarrachDefiniteOn hL₂ ha hab hlab (S \ {k₀})) :
    HarrachDefiniteOn hL ha hab hlab S := by
  intro κ hκ hS
  by_cases hk : κ k₀ = 0
  · have hS' : ∀ i, i ∉ S \ {k₀} → κ i = 0 := fun i hi => by
      by_cases hik : i = k₀
      · rw [hik]; exact hk
      · exact hS i fun hiS => hi ⟨hiS, hik⟩
    rcases hin κ hκ hS' with hpos | hneg
    · left
      intro σ hσ
      obtain ⟨G, hG⟩ := hpos σ hσ
      exact exists_pos_pcLinForm_of_inner hL hL₂ h ha hab hlab hshell hk hG
    · right
      intro σ hσ
      obtain ⟨G, hG⟩ := hneg σ hσ
      have hG' : 0 < pcLinForm hL₂ ha hab hlab σ (-κ) G := by
        rw [pcLinForm_neg]; linarith
      obtain ⟨g, hg⟩ := exists_pos_pcLinForm_of_inner hL hL₂ h ha hab hlab hshell
        (κ := -κ) (by simp [hk]) hG'
      refine ⟨g, ?_⟩
      rw [pcLinForm_neg] at hg; linarith
  · exact definite_dir_of_facePatch hL ha hab hlab hpatch hk

/-- Lipschitz stability from finitely many measurements from definiteness on all labels. -/
theorem pc_lipschitz_stability_of_definiteOn {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hab : a ≤ b) {lab : R3 → Fin n} (hlab : Measurable lab)
    (hdef : HarrachDefiniteOn hL ha hab hlab Set.univ) :
    ∃ G : Finset C2Fun, ∃ c : ℝ, 0 < c ∧ ∀ (σ τ : Fin n → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      c * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha (isMeasurableAnisoElliptic_pcField (L := L) hlab hτ)
            (c2H1 L hL g) (c2H1 L hL g)| := by
  obtain ⟨G, c, hc, hstab⟩ := pc_lipschitz_stability_of_definite hL ha hab hlab
    (harrachDefinite_of_on_univ hdef)
  refine ⟨G, c, hc, fun σ τ hσ hτ => ?_⟩
  have h := hstab σ (mem_valueBox.mpr hσ) τ (mem_valueBox.mpr hτ)
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun g _ => ?_))
  rw [pcData_eq hL ha hab ha hlab hσ (isMeasurableAnisoElliptic_pcField hlab hσ),
    pcData_eq hL ha hab ha hlab hτ (isMeasurableAnisoElliptic_pcField hlab hτ)]

end Peeling

/-! ### Witness: an interior core cube inside a shell -/

section Witness

open Classical in
/-- Two pieces: the core cube `Q_{L/2}` (label `1`) and the shell `Q_L \ Q_{L/2}` (label `0`). -/
noncomputable def shellCoreLabel (L : ℝ) (x : R3) : Fin 2 :=
  if x ∈ boxSetND b3 (L / 2) then 1 else 0

theorem measurable_shellCoreLabel (L : ℝ) : Measurable (shellCoreLabel L) := by
  unfold shellCoreLabel
  exact Measurable.ite (measurableSet_boxSetND b3 (L / 2)) measurable_const measurable_const

/-- The core does not reach the boundary of `Q_L`: it stays at distance `L/4` from every face. -/
theorem shellCoreLabel_eq_zero_of_near_bdry {L : ℝ} {x : R3} (k : Fin 3)
    (hx : L / 4 < |x k|) : shellCoreLabel L x = 0 := by
  have : x ∉ boxSetND b3 (L / 2) := by
    rw [mem_boxSetND_b3]; push Not
    refine ⟨k, fun hlo => ?_⟩
    rcases le_or_gt 0 (x k) with h0 | h0
    · rw [abs_of_nonneg h0] at hx; linarith
    · rw [abs_of_neg h0] at hx; linarith
  simp [shellCoreLabel, this]

theorem hasFacePatch_shellCoreLabel_zero {L : ℝ} (hL : 0 < L) :
    HasFacePatch L (shellCoreLabel L) 0 := by
  refine ⟨pt3 0 (-L / 2), ⟨2, ?_, fun i hi => ?_⟩, L / 4, by positivity,
    Eventually.of_forall fun x hx => ?_⟩
  · rw [pt3_apply_2, neg_div, abs_neg, abs_of_pos (by linarith)]
  · fin_cases i
    · simp [pt3_apply_0]; linarith
    · simp [pt3_apply_1]; linarith
    · exact absurd rfl hi
  · refine shellCoreLabel_eq_zero_of_near_bdry 2 ?_
    have h2 := (PiLp.norm_apply_le (x - pt3 0 (-L / 2)) 2).trans_lt hx
    simp only [PiLp.sub_apply, pt3_apply_2, Real.norm_eq_abs] at h2
    have := abs_lt.mp h2
    rw [abs_of_neg (by linarith [this.2])]
    linarith [this.2]

theorem hasFacePatch_shellCoreLabel_one {L : ℝ} (hL : 0 < L) :
    HasFacePatch (L / 2) (shellCoreLabel L) 1 := by
  refine ⟨pt3 0 (-(L / 2) / 2), ⟨2, ?_, fun i hi => ?_⟩, 1, one_pos, ?_⟩
  · rw [pt3_apply_2, neg_div, abs_neg, abs_of_pos (by linarith)]
  · fin_cases i
    · simp [pt3_apply_0]; linarith
    · simp [pt3_apply_1]; linarith
    · exact absurd rfl hi
  · rw [ae_restrict_iff' (measurableSet_boxSetND b3 (L / 2))]
    exact Eventually.of_forall fun x hx _ => by simp [shellCoreLabel, hx]

/-- **Witness with a genuinely interior piece.** The core `Q_{L/2}` does not touch `∂Q_L`, yet
conductivities with values in `[a, b]` on core and shell are Lipschitz-stably determined by
finitely many DtN measurements on `∂Q_L`. -/
theorem shellCore_lipschitz_stability_3D_H1 {L a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hab : a ≤ b) :
    ∃ G : Finset C2Fun, ∃ c : ℝ, 0 < c ∧ ∀ (σ τ : Fin 2 → ℝ)
      (hσ : ∀ j, a ≤ σ j ∧ σ j ≤ b) (hτ : ∀ j, a ≤ τ j ∧ τ j ≤ b),
      c * ‖σ - τ‖ ≤ ∑ g ∈ G,
        |weakAnisoDtNPairingMeas hL ha
            (isMeasurableAnisoElliptic_pcField (L := L) (measurable_shellCoreLabel L) hσ)
            (c2H1 L hL g) (c2H1 L hL g) -
          weakAnisoDtNPairingMeas hL ha
            (isMeasurableAnisoElliptic_pcField (L := L) (measurable_shellCoreLabel L) hτ)
            (c2H1 L hL g) (c2H1 L hL g)| := by
  have hL₂ : 0 < L / 2 := by positivity
  have hlt : L / 2 < L := by linarith
  refine pc_lipschitz_stability_of_definiteOn hL ha hab (measurable_shellCoreLabel L) ?_
  refine harrachDefiniteOn_of_shell hL hL₂ hlt ha hab (measurable_shellCoreLabel L) (k₀ := 0)
    (Eventually.of_forall fun x hxn => by simp [shellCoreLabel, hxn])
    (hasFacePatch_shellCoreLabel_zero hL) ?_
  refine harrachDefiniteOn_of_face_patches hL₂ ha hab (measurable_shellCoreLabel L)
    fun j hj => ?_
  have hj1 : j = 1 := by
    fin_cases j
    · exact absurd (Set.mem_singleton _) hj.2
    · rfl
  rw [hj1]; exact hasFacePatch_shellCoreLabel_one hL

end Witness

end MathlibExt.Analysis.Scattering.PiecewiseConstAnyFaceDefinite3D
