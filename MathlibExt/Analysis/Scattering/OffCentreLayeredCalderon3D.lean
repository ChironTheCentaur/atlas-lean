/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnknownInterfaceLayeredCalderon3D

/-!
# Layer peeling through off-centre cubes (`AH68V`, rung 1)

`AH68` (`LInfLayeredCalderonAndRunge3D`) transfers equality of weak `H¹` Dirichlet-to-Neumann
forms from a cube `Q_{L₁}` to a concentric cube `Q_{L₂}` when both conductivities equal the same
constant on the shell between them. Here the inner cube is translated: it is `v + Q_{L₂}`, any cube
whose closure lies in the open cube `Q_{L₁}`. The conclusion is stated on the centred cube `Q_{L₂}`
for the translated fields `y ↦ A (y + v)`.

## Main results

* `offcentre_layer_peeling_dtn_reduction_3D_H1`: if two measurable elliptic fields equal the same
  constant `c • 1` a.e. on `Q_{L₁} \ (v + Q_{L₂})` and have equal Dirichlet-to-Neumann forms on
  `Q_{L₁}`, then `y ↦ A₁ (y + v)` and `y ↦ A₂ (y + v)` have equal forms on `Q_{L₂}`.
* `offcentre_peel_unknown_shell_3D_H1`: the same with unknown and possibly different constants on
  the shell, which equal Dirichlet-to-Neumann forms force to agree.

## Method

The proof of `AH68` carries over once its restriction and extension-by-zero maps are composed with
the translation `y ↦ y + v`, which preserves Lebesgue measure and commutes with gradients. Unique
continuation through the shell uses `front_slab_vanish_of_patch_normal_zero` on each of the six
slabs `{L₂ / 2 + s v_j < s x_j}`, which have different depths when `v ≠ 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.OffCentreLayeredCalderon3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D
open MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D

/-! ## Translated cubes and change of variables -/

section Shift

/-- The translated cube `v + Q_L`. -/
def shBox (L : ℝ) (v : R3) : Set R3 := {x | x - v ∈ boxSetND b3 L}

theorem mem_shBox {L : ℝ} {v x : R3} :
    x ∈ shBox L v ↔ ∀ k : Fin 3, -L / 2 < x k - v k ∧ x k - v k ≤ L / 2 := by
  change x - v ∈ boxSetND b3 L ↔ _
  rw [mem_boxSetND_b3]
  rfl

theorem measurableSet_shBox (L : ℝ) (v : R3) : MeasurableSet (shBox L v) :=
  (measurableSet_boxSetND b3 L).preimage (measurable_id.sub_const v)

theorem add_mem_shBox {L : ℝ} {v y : R3} : y + v ∈ shBox L v ↔ y ∈ boxSetND b3 L := by
  change y + v - v ∈ boxSetND b3 L ↔ y ∈ boxSetND b3 L
  rw [add_sub_cancel_right]

/-- The closure of `v + Q_{L₂}` lies in the open cube `Q_{L₁}`: a gap on every face. -/
def IsInnerCube (L₁ L₂ : ℝ) (v : R3) : Prop :=
  ∀ k : Fin 3, -L₁ / 2 < v k - L₂ / 2 ∧ v k + L₂ / 2 < L₁ / 2

variable {L₁ L₂ : ℝ} {v : R3}

theorem IsInnerCube.subset (hv : IsInnerCube L₁ L₂ v) : shBox L₂ v ⊆ boxSetND b3 L₁ :=
  fun x hx => by
    rw [mem_shBox] at hx
    rw [mem_boxSetND_b3]
    exact fun k => ⟨by linarith [(hx k).1, (hv k).1], by linarith [(hx k).2, (hv k).2]⟩

theorem IsInnerCube.add_mem (hv : IsInnerCube L₁ L₂ v) {y : R3} (hy : y ∈ boxSetND b3 L₂) :
    y + v ∈ boxSetND b3 L₁ :=
  hv.subset (add_mem_shBox.2 hy)

theorem measurePreserving_addRight (v : R3) :
    MeasurePreserving (fun y : R3 => y + v) volume volume :=
  measurePreserving_add_right volume v

theorem preimage_shBox (L : ℝ) (v : R3) :
    (fun y : R3 => y + v) ⁻¹' shBox L v = boxSetND b3 L := by
  ext y
  rw [Set.mem_preimage]
  exact add_mem_shBox

/-- The translation `y ↦ y + v` carries `μBox3 L₂` to Lebesgue measure on `v + Q_{L₂}`. -/
theorem measurePreserving_shift (L : ℝ) (v : R3) :
    MeasurePreserving (fun y : R3 => y + v) (μBox3 L) (volume.restrict (shBox L v)) := by
  have h := (measurePreserving_addRight v).restrict_preimage (measurableSet_shBox L v)
  rwa [preimage_shBox] at h

/-- Change of variables onto the inner cube for a function vanishing off it. -/
theorem setIntegral_box_eq_shift_of_zero_off (hv : IsInnerCube L₁ L₂ v) {f : R3 → ℝ}
    (hf : ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v → f x = 0) :
    ∫ x in boxSetND b3 L₁, f x = ∫ y in boxSetND b3 L₂, f (y + v) := by
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_boxSetND b3 L₁).nullMeasurableSet hv.subset ?_]
  · rw [← preimage_shBox L₂ v]
    exact ((measurePreserving_addRight v).setIntegral_preimage_emb
      (measurableEmbedding_addRight v) f (shBox L₂ v)).symm
  · rw [ae_restrict_iff' (measurableSet_boxSetND b3 L₁)] at hf
    filter_upwards [hf] with x hx hxd
    exact hx hxd.1 hxd.2

/-- Almost-everywhere statements on `Q_{L₁}` pull back along the translation. -/
theorem ae_shift (hv : IsInnerCube L₁ L₂ v) {P : R3 → Prop} (h : ∀ᵐ x ∂(μBox3 L₁), P x) :
    ∀ᵐ y ∂(μBox3 L₂), P (y + v) := by
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L₁)] at h
  have h' := (measurePreserving_addRight v).quasiMeasurePreserving.ae h
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L₂)]
  filter_upwards [h'] with y hy hyb
  exact hy (hv.add_mem hyb)

/-- Almost-everywhere statements on `Q_{L₂}` push forward to `v + Q_{L₂}`. -/
theorem ae_unshift {P : R3 → Prop} (h : ∀ᵐ y ∂(μBox3 L₂), P y) :
    ∀ᵐ x ∂(μBox3 L₁), x ∈ shBox L₂ v → P (x - v) := by
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L₂)] at h
  have h' := (measurePreserving_add_right volume (-v)).quasiMeasurePreserving.ae h
  refine ae_restrict_of_ae ?_
  filter_upwards [h'] with x hx hxs
  rw [← sub_eq_add_neg] at hx
  exact hx hxs

theorem gradVec_shift {Ψ : R3 → ℝ} (w x : R3) :
    gradVec (fun z => Ψ (z + w)) x = gradVec Ψ (x + w) := by
  funext i
  unfold gradVec
  rw [fderiv_comp_add_right]

theorem contDiff_shift {n : WithTop ℕ∞} {Ψ : R3 → ℝ} (hΨ : ContDiff ℝ n Ψ) (w : R3) :
    ContDiff ℝ n fun z => Ψ (z + w) :=
  hΨ.comp (contDiff_id.add contDiff_const)

theorem jet4_shift (Ψ : R3 → ℝ) (w x : R3) :
    jet4 (fun z => Ψ (z + w)) x = jet4 Ψ (x + w) := by
  unfold jet4
  rw [gradVec_shift]

end Shift

/-! ## Translated restriction and extension by zero -/

section ShiftMaps

variable {L₁ L₂ : ℝ} {v : R3}

theorem memLp_shRestr (hv : IsInnerCube L₁ L₂ v) (U : H1Ambient L₁) :
    MemLp (fun y => U (y + v)) 2 (μBox3 L₂) :=
  ((Lp.memLp U).mono_measure (Measure.restrict_mono hv.subset le_rfl)).comp_measurePreserving
    (measurePreserving_shift L₂ v)

/-- Restriction to `v + Q_{L₂}` followed by translation back to `Q_{L₂}`. -/
noncomputable def shRestrLp (hv : IsInnerCube L₁ L₂ v) (U : H1Ambient L₁) : H1Ambient L₂ :=
  (memLp_shRestr hv U).toLp _

theorem shRestrLp_coeFn (hv : IsInnerCube L₁ L₂ v) (U : H1Ambient L₁) :
    ∀ᵐ y ∂(μBox3 L₂), shRestrLp hv U y = U (y + v) :=
  (memLp_shRestr hv U).coeFn_toLp

theorem memLp_shZeroExt (L₁ : ℝ) (v : R3) (U : H1Ambient L₂) :
    MemLp ((shBox L₂ v).indicator fun x => U (x - v)) 2 (μBox3 L₁) := by
  have hmp : MeasurePreserving (fun x : R3 => x - v) (volume.restrict (shBox L₂ v)) (μBox3 L₂) := by
    have h := (measurePreserving_add_right volume (-v)).restrict_preimage
      (measurableSet_boxSetND b3 L₂)
    have hpre : (fun x : R3 => x + -v) ⁻¹' boxSetND b3 L₂ = shBox L₂ v := by
      ext x; simp [shBox, sub_eq_add_neg]
    rw [hpre] at h
    simpa [sub_eq_add_neg] using h
  exact ((memLp_indicator_iff_restrict (measurableSet_shBox L₂ v).nullMeasurableSet).mpr
    ((Lp.memLp U).comp_measurePreserving hmp)).restrict _

/-- Translation from `Q_{L₂}` to `v + Q_{L₂}` followed by extension by zero to `Q_{L₁}`. -/
noncomputable def shZeroExtLp (L₁ : ℝ) (v : R3) (U : H1Ambient L₂) : H1Ambient L₁ :=
  (memLp_shZeroExt L₁ v U).toLp _

theorem shZeroExtLp_off (L₁ : ℝ) (v : R3) (U : H1Ambient L₂) :
    ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v → shZeroExtLp L₁ v U x = 0 := by
  filter_upwards [(memLp_shZeroExt L₁ v U).coeFn_toLp] with x hx hxn
  exact hx.trans (Set.indicator_of_notMem hxn _)

theorem shZeroExtLp_on (hv : IsInnerCube L₁ L₂ v) (U : H1Ambient L₂) :
    ∀ᵐ y ∂(μBox3 L₂), shZeroExtLp L₁ v U (y + v) = U y := by
  filter_upwards [ae_shift hv (memLp_shZeroExt L₁ v U).coeFn_toLp,
    ae_restrict_mem (measurableSet_boxSetND b3 L₂)] with y hy hyb
  unfold shZeroExtLp
  rw [hy, Set.indicator_of_mem (add_mem_shBox.2 hyb), add_sub_cancel_right]

/-- Translated extension by zero maps `H¹₀(Q_{L₂})` into `H¹₀(Q_{L₁})`. -/
theorem shZeroExt_mem (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hv : IsInnerCube L₁ L₂ v) {e : H1Box3 L₂}
    (he : e ∈ H10Box3 L₂ hL₂) :
    ∃ e' : H1Box3 L₁, e'.1 = shZeroExtLp L₁ v e.1 ∧ e' ∈ H10Box3 L₁ hL₁ := by
  have hfree : ∀ Ψ : R3 → ℝ, ContDiff ℝ 1 Ψ → ∀ j : Fin 3,
      ∫ x in boxSetND b3 L₁, ((shZeroExtLp L₁ v e.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * Ψ x +
        (shZeroExtLp L₁ v e.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec Ψ x j) = 0 :=
    fun Ψ hΨ j => by
      rw [setIntegral_box_eq_shift_of_zero_off hv,
        ← h10_ibp_free_test hL₂ he (contDiff_shift hΨ v) j]
      · refine integral_congr_ae ?_
        filter_upwards [shZeroExtLp_on hv e.1] with y hy
        rw [hy, gradVec_shift]
      · filter_upwards [shZeroExtLp_off L₁ v e.1] with x hx hxn
        rw [hx hxn]; simp
  have hmem : shZeroExtLp L₁ v e.1 ∈ H1Box3 L₁ :=
    (mem_H1Box3_iff _).2 fun φ hφ _ j => hfree φ (hφ.of_le (by norm_num)) j
  exact ⟨⟨_, hmem⟩, rfl, mem_H10Box3_of_free_ibp hL₁ hfree⟩

theorem shRestrLp_mem (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hv : IsInnerCube L₁ L₂ v) (U : H1Box3 L₁) :
    shRestrLp hv U.1 ∈ H1Box3 L₂ := by
  rw [mem_H1Box3_iff]
  intro φ hφ hb j
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  obtain ⟨e', he'_eq, he'⟩ := shZeroExt_mem hL₁ hL₂ hv (embH1_mem_H10Box3 hL₂ hφ hb)
  rw [← h1_h10_ibp hL₁ U he' j, he'_eq, setIntegral_box_eq_shift_of_zero_off hv]
  · refine integral_congr_ae ?_
    filter_upwards [shZeroExtLp_on hv (embH1 L₂ hL₂ φ hφ1).1, embH1_coeFn hL₂ hφ1,
      shRestrLp_coeFn hv U.1] with y h1 h2 h3
    rw [h1, h2, h3, jet4_zero_apply, jet4_succ_apply]
  · filter_upwards [shZeroExtLp_off L₁ v (embH1 L₂ hL₂ φ hφ1).1] with x hx hxn
    rw [hx hxn]; simp

/-- The map `H¹(Q_{L₁}) → H¹(Q_{L₂})`, `U ↦ U(· + v)`, for an inner cube `v + Q_{L₂}`. -/
noncomputable def shRestrH1 (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hv : IsInnerCube L₁ L₂ v) :
    H1Box3 L₁ →ₗ[ℝ] H1Box3 L₂ where
  toFun U := ⟨shRestrLp hv U.1, shRestrLp_mem hL₁ hL₂ hv U⟩
  map_add' U V := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [shRestrLp_coeFn hv (U + V).1, shRestrLp_coeFn hv U.1,
      shRestrLp_coeFn hv V.1, ae_shift hv (Lp.coeFn_add U.1 V.1),
      Lp.coeFn_add (shRestrLp hv U.1) (shRestrLp hv V.1)] with y h1 h2 h3 h4 h5
    exact h1.trans (h4.trans (by rw [Pi.add_apply, ← h2, ← h3]; exact h5.symm))
  map_smul' c U := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [shRestrLp_coeFn hv (c • U).1, shRestrLp_coeFn hv U.1,
      ae_shift hv (Lp.coeFn_smul c U.1),
      Lp.coeFn_smul c (shRestrLp hv U.1)] with y h1 h2 h4 h5
    exact h1.trans (h4.trans (by rw [Pi.smul_apply, ← h2]; exact h5.symm))

theorem shRestrH1_coeFn (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hv : IsInnerCube L₁ L₂ v)
    (U : H1Box3 L₁) : ∀ᵐ y ∂(μBox3 L₂), (shRestrH1 hL₁ hL₂ hv U).1 y = U.1 (y + v) :=
  shRestrLp_coeFn hv U.1

/-- `L²` pairing of a translated zero extension with an ambient element. -/
theorem inner_shZeroExtLp (hv : IsInnerCube L₁ L₂ v) (r : H1Ambient L₂) (V : H1Ambient L₁)
    {w : H1Ambient L₂} (hw : ∀ᵐ y ∂(μBox3 L₂), V (y + v) = w y) :
    ⟪shZeroExtLp L₁ v r, V⟫ = ⟪r, w⟫ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    setIntegral_box_eq_shift_of_zero_off hv]
  · refine integral_congr_ae ?_
    filter_upwards [shZeroExtLp_on hv r, hw] with y h1 h2
    rw [h1, h2]
  · filter_upwards [shZeroExtLp_off L₁ v r] with x hx hxn
    rw [hx hxn, inner_zero_left]

/-- Change of variables in the energy form when the integrand vanishes off `v + Q_{L₂}`. -/
theorem h1AnisoBilin_shift_of_zero_off (hv : IsInnerCube L₁ L₂ v) (A : AnisoMatR 3)
    {U V : H1Box3 L₁} {u w : H1Box3 L₂}
    (hoff : ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v →
      dotProduct (fun i : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        ((A x).mulVec fun j : Fin 3 => (V.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) = 0)
    (hu : ∀ᵐ y ∂(μBox3 L₂), U.1 (y + v) = u.1 y) (hw : ∀ᵐ y ∂(μBox3 L₂), V.1 (y + v) = w.1 y) :
    h1AnisoBilin L₁ A U V = h1AnisoBilin L₂ (fun y => A (y + v)) u w := by
  unfold h1AnisoBilin
  rw [setIntegral_box_eq_shift_of_zero_off hv hoff]
  refine integral_congr_ae ?_
  filter_upwards [hu, hw] with y h1 h2
  rw [h1, h2]

/-- Localisation of the energy form when the first gradient vanishes off `v + Q_{L₂}`. -/
theorem h1AnisoBilin_shLocalize (hv : IsInnerCube L₁ L₂ v) (A : AnisoMatR 3)
    {U V : H1Box3 L₁} {u w : H1Box3 L₂}
    (hU : ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v →
      ∀ j : Fin 3, (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0)
    (hu : ∀ᵐ y ∂(μBox3 L₂), U.1 (y + v) = u.1 y) (hw : ∀ᵐ y ∂(μBox3 L₂), V.1 (y + v) = w.1 y) :
    h1AnisoBilin L₁ A U V = h1AnisoBilin L₂ (fun y => A (y + v)) u w := by
  refine h1AnisoBilin_shift_of_zero_off hv A ?_ hu hw
  filter_upwards [hU] with x hx hxn
  have h0 : (fun i : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) = 0 := funext (hx hxn)
  rw [h0, zero_dotProduct]

/-- Ellipticity transfers to the translated field on the inner cube. -/
theorem IsInnerCube.elliptic (hv : IsInnerCube L₁ L₂ v) {c_min C_max : ℝ} {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L₁ c_min C_max A) :
    IsMeasurableAnisoElliptic L₂ c_min C_max fun y => A (y + v) := by
  have hqmp : QuasiMeasurePreserving (fun y : R3 => y + v) (μBox3 L₂) (μBox3 L₁) :=
    ((measurePreserving_shift L₂ v).quasiMeasurePreserving).mono_right
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hv.subset le_rfl))
  exact ⟨fun i j => (hE.1 i j).comp_quasiMeasurePreserving hqmp, ae_shift hv hE.2⟩

end ShiftMaps

/-! ## Unique continuation through an off-centre shell -/

section ShellVanishing

/-- The sign attached to the face `σ` in `ae_val_zero_face`. -/
noncomputable def faceSign (σ : Bool) : ℝ := if !σ then -1 else 1

theorem faceSign_cases (σ : Bool) : faceSign σ = 1 ∨ faceSign σ = -1 := by
  unfold faceSign; split_ifs <;> simp

/-- One face at any depth `R₀ ≥ -L/2`: free normal data on the slab `{R₀ < s x_j}` forces
`Φ = 0` there. Unlike `ae_val_zero_face`, the hypothesis is only for this one face. -/
theorem ae_val_zero_face_at {L R₀ : ℝ} (hL : 0 < L) (hR₀ : -L / 2 ≤ R₀) (hR₀L : R₀ < L / 2)
    {Φ : H1Box3 L} (hΦ : Φ ∈ H10Box3 L hL) (j : Fin 3) (σ : Bool)
    (hN : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      (∀ x : R3, faceSign σ * x j ≤ R₀ → φ x = 0) →
        h1AnisoBilin L (fun _ => 1) Φ (embH1 L hL φ (hφ.of_le (by norm_num))) = 0) :
    ∀ᵐ x ∂(μBox3 L), R₀ < faceSign σ * x j →
      (Φ.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  let w : H1Box3 L := pullbackH1Face hL j σ Φ
  obtain ⟨hw, hw_val, hw_bilin⟩ := pullbackH1Face_props hL j σ hΦ
  have hface : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
    fun φ hφ hzero => by
      rw [hw_bilin φ (hφ.of_le (by norm_num))]
      have hψ2 : ContDiff ℝ 2 (φ ∘ (faceIso j σ).symm) :=
        hφ.comp (faceIso j σ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
      refine hN _ hψ2 fun y hy => ?_
      refine hzero ((faceIso j σ).symm y) ?_
      rw [faceIso_symm_apply]
      simpa [faceSign, Equiv.swap_apply_left] using hy
  have hfront := front_slab_vanish_of_patch_normal_zero (a₁ := -L / 2) (b₁ := L / 2)
    (a₂ := -L / 2) (b₂ := L / 2) hL hR₀ hR₀L le_rfl (by linarith) le_rfl
    le_rfl (by linarith) le_rfl hw (fun φ hφ _ hzero => hface φ hφ hzero)
    (fun χ η₁ η₂ hχ hη₁ hη₂ hχ0 _ _ => hface _
      (((hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
        (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
        (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))
      fun x hx => by
        change χ (x 0) * η₁ (x 1) * η₂ (x 2) = 0
        rw [hχ0 (x 0) (by linarith), zero_mul, zero_mul])
  have hSm : MeasurableSet {x : R3 | R₀ < x 0} :=
    (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  have heq : volume.restrict (boxSetND b3 L ∩ {x : R3 | R₀ < x 0}) =
      (μBox3 L).restrict {x : R3 | R₀ < x 0} := by
    rw [Set.inter_comm]; exact (Measure.restrict_restrict hSm).symm
  rw [heq, ae_restrict_iff' hSm] at hfront
  have hcomp : ∀ᵐ x ∂(μBox3 L), R₀ < x 0 →
      (Φ.1 (faceIso j σ x) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    filter_upwards [hfront, hw_val] with x h1 h2 hx
    rw [← h2]; exact h1 hx
  have hT : MeasurePreserving (faceIso j σ).toHomeomorph.toMeasurableEquiv (μBox3 L) (μBox3 L) :=
    measurePreserving_faceIso j σ
  have hback := (hT.symm _).quasiMeasurePreserving.ae hcomp
  filter_upwards [hback] with y hy hyj
  have h0 : ((faceIso j σ).toHomeomorph.toMeasurableEquiv.symm y : R3) =
      (faceIso j σ).symm y := rfl
  rw [h0, (faceIso j σ).apply_symm_apply] at hy
  refine hy ?_
  rw [faceIso_symm_apply]
  simpa [faceSign, Equiv.swap_apply_left] using hyj

variable {L₁ L₂ : ℝ} {v : R3}

/-- Free normal data on the six slabs `{L₂/2 + s v_j < s x_j}` forces `Φ = 0` a.e. on the
off-centre shell `Q_{L₁} \ (v + Q_{L₂})`. -/
theorem ae_val_zero_shShell (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hv : IsInnerCube L₁ L₂ v)
    {Φ : H1Box3 L₁} (hΦ : Φ ∈ H10Box3 L₁ hL₁)
    (hN : ∀ (j : Fin 3) (s : ℝ), (s = 1 ∨ s = -1) → ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      (∀ x : R3, s * x j ≤ L₂ / 2 + s * v j → φ x = 0) →
        h1AnisoBilin L₁ (fun _ => 1) Φ (embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))) = 0) :
    ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v → (Φ.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  have hf : ∀ (j : Fin 3) (σ : Bool), ∀ᵐ x ∂(μBox3 L₁),
      L₂ / 2 + faceSign σ * v j < faceSign σ * x j → (Φ.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
    fun j σ => by
      refine ae_val_zero_face_at hL₁ ?_ ?_ hΦ j σ (hN j _ (faceSign_cases σ))
      · rcases faceSign_cases σ with h | h <;> rw [h] <;> linarith [(hv j).1, (hv j).2]
      · rcases faceSign_cases σ with h | h <;> rw [h] <;> linarith [(hv j).1, (hv j).2]
  have hall : ∀ᵐ x ∂(μBox3 L₁), ∀ (j : Fin 3) (σ : Bool),
      L₂ / 2 + faceSign σ * v j < faceSign σ * x j →
        (Φ.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun σ => hf j σ
  have hne : ∀ᵐ x ∂(μBox3 L₁), ∀ k : Fin 3, x k ≠ v k - L₂ / 2 :=
    ae_all_iff.2 fun k => ae_coord_ne_μBox3 k _
  filter_upwards [hall, hne] with x hx hxne hxn
  rw [mem_shBox] at hxn
  push Not at hxn
  obtain ⟨k, hk⟩ := hxn
  by_cases hlo : -L₂ / 2 < x k - v k
  · exact hx k true (by simp only [faceSign, Bool.not_true]; simp; linarith [hk hlo])
  · have hlt : x k < v k - L₂ / 2 := lt_of_le_of_ne (by linarith) (hxne k)
    exact hx k false (by simp only [faceSign, Bool.not_false, ite_true]; linarith)

/-- Vanishing of the value on the off-centre shell forces the gradient to vanish there too. -/
theorem ae_jet_zero_shShell (hL₂ : 0 < L₂) (U : H1Box3 L₁)
    (h0 : ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v → (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0) :
    ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v →
      ∀ j : Fin 3, (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0 := by
  let O : Set R3 := {x | ∀ k : Fin 3, -L₁ / 2 < x k ∧ x k < L₁ / 2} ∩
    {x | ∃ k, L₂ / 2 < |x k - v k|}
  have hc : ∀ k : Fin 3, Continuous fun x : R3 => x k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun k =>
        (isOpen_lt continuous_const (hc k)).inter (isOpen_lt (hc k) continuous_const)
    · simp only [Set.ofPred_exists]
      exact isOpen_iUnion fun k => isOpen_lt continuous_const ((hc k).sub continuous_const).abs
  have hOout : ∀ x ∈ O, x ∉ shBox L₂ v := fun x hx hmem => by
    obtain ⟨k, hk⟩ := hx.2
    have hb := mem_shBox.1 hmem k
    exact absurd hk (not_lt.mpr (abs_le.mpr ⟨by linarith [hb.1], hb.2⟩))
  have hg : ∀ᵐ x ∂(μBox3 L₁), ∀ j : Fin 3,
      x ∈ O → (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0 :=
    ae_all_iff.2 fun j => ae_grad_zero_of_val_zero U hO (fun x hx => hx.1)
      (h0.mono fun x hx hxO => hx (hOout x hxO)) j
  have hne1 : ∀ᵐ x ∂(μBox3 L₁), ∀ k : Fin 3, x k ≠ L₁ / 2 :=
    ae_all_iff.2 fun k => ae_coord_ne_μBox3 k _
  have hne2 : ∀ᵐ x ∂(μBox3 L₁), ∀ k : Fin 3, x k ≠ v k - L₂ / 2 :=
    ae_all_iff.2 fun k => ae_coord_ne_μBox3 k _
  filter_upwards [hg, hne1, hne2, ae_restrict_mem (measurableSet_boxSetND b3 L₁)]
    with x hx hx1 hx2 hxb hxn j
  refine hx j ⟨fun k => ?_, ?_⟩
  · have hb := mem_boxSetND_b3.1 hxb k
    exact ⟨hb.1, lt_of_le_of_ne hb.2 (hx1 k)⟩
  · rw [mem_shBox] at hxn
    push Not at hxn
    obtain ⟨k, hk⟩ := hxn
    refine ⟨k, ?_⟩
    by_cases hlo : -L₂ / 2 < x k - v k
    · exact lt_of_lt_of_le (hk hlo) (le_abs_self _)
    · have hlt : x k < v k - L₂ / 2 := lt_of_le_of_ne (by linarith) (hx2 k)
      rw [abs_of_neg (by linarith)]; linarith

end ShellVanishing

/-! ## Runge density and layer peeling through an off-centre cube -/

section Runge

variable {L₁ L₂ : ℝ} {v : R3}

/-- **Runge orthogonality for an off-centre inner cube.** Let `A` be measurable elliptic on
`Q_{L₁}` and equal to `c • 1` a.e. on `Q_{L₁} \ (v + Q_{L₂})`. If `r ∈ H¹(Q_{L₂})` is orthogonal to
the translates `U(· + v)` of every weak `A`-harmonic lift `U` on `Q_{L₁}` with `C²` data, then `r`
is orthogonal to every weak `A(· + v)`-harmonic lift on `Q_{L₂}` with `C²` data. -/
theorem shRunge_orthogonality_3D_H1 {c c_min C_max : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hv : IsInnerCube L₁ L₂ v) (hc_min : 0 < c_min) (hc : c ≠ 0) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L₁ c_min C_max A)
    (hA : ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v → A x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (r : H1Box3 L₂)
    (hr : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ⟪r, shRestrH1 hL₁ hL₂ hv (weakAnisoDirichletLiftMeas hL₁ hc_min hE
        (embH1 L₁ hL₁ g (hg.of_le (by norm_num))))⟫ = 0)
    (G : R3 → ℝ) (hG : ContDiff ℝ 2 G) :
    ⟪r, weakAnisoDirichletLiftMeas hL₂ hc_min (hv.elliptic hE)
      (embH1 L₂ hL₂ G (hG.of_le (by norm_num)))⟫ = 0 := by
  have hE₂ := hv.elliptic hE
  obtain ⟨Φ, hΦ, hΦs⟩ := exists_h10_weak_solution hL₁ hc_min hE (shZeroExtLp L₁ v r.1)
  have hfree : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      h1AnisoBilin L₁ A Φ (embH1 L₁ hL₁ g (hg.of_le (by norm_num))) =
        ⟪shZeroExtLp L₁ v r.1, (embH1 L₁ hL₁ g (hg.of_le (by norm_num))).1⟫ := fun g hg => by
    let eg := embH1 L₁ hL₁ g (hg.of_le (by norm_num))
    let ug := weakAnisoDirichletLiftMeas hL₁ hc_min hE eg
    have h1 := hΦs (ug - eg) (weakAnisoDirichletLiftMeas_sub_mem hL₁ hc_min hE eg)
    have h2 : h1AnisoBilin L₁ A Φ ug = 0 := by
      rw [h1AnisoBilin_symm_meas (hE.2.mono fun x hx => hx.1)]
      exact weakAnisoDirichletLiftMeas_harmonic hL₁ hc_min hE eg Φ hΦ
    have h3 : ⟪shZeroExtLp L₁ v r.1, ug.1⟫ = 0 := by
      rw [inner_shZeroExtLp hv r.1 ug.1 (w := (shRestrH1 hL₁ hL₂ hv ug).1)
        ((shRestrH1_coeFn hL₁ hL₂ hv ug).mono fun y hy => hy.symm)]
      exact hr g hg
    rw [h1AnisoBilin_sub_right_meas hL₁ hc_min hE, h2] at h1
    have h4 : ⟪shZeroExtLp L₁ v r.1, (ug - eg).1⟫ =
        ⟪shZeroExtLp L₁ v r.1, ug.1⟫ - ⟪shZeroExtLp L₁ v r.1, eg.1⟫ := inner_sub_right _ _ _
    rw [h4, h3] at h1
    linarith
  have hN : ∀ (j : Fin 3) (s : ℝ), (s = 1 ∨ s = -1) → ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      (∀ x : R3, s * x j ≤ L₂ / 2 + s * v j → φ x = 0) →
        h1AnisoBilin L₁ (fun _ => 1) Φ (embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))) = 0 :=
    fun j s hs φ hφ hzero => by
      have hin : ∀ x ∈ shBox L₂ v, s * x j ≤ L₂ / 2 + s * v j := fun x hx => by
        have hb := mem_shBox.1 hx j
        rcases hs with rfl | rfl <;> linarith [hb.1, hb.2]
      have hjet : ∀ᵐ x ∂(μBox3 L₁), x ∈ shBox L₂ v → jet4 φ x = 0 := by
        filter_upwards [ae_gradVec_zero_of_zero_halfspace (L := L₁) hs j hzero] with x hx hmem
        have hs' := hin x hmem
        ext k
        refine Fin.cases ?_ (fun i => ?_) k
        · exact hzero x hs'
        · change gradVec φ x i = 0
          rw [hx hs']; rfl
      have hcoe := embH1_coeFn hL₁ (hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
      have hB0 : h1AnisoBilin L₁ A Φ (embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))) = 0 := by
        rw [hfree φ hφ, MeasureTheory.L2.inner_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hjet, hcoe, shZeroExtLp_off L₁ v r.1] with x h1 h2 h3
        by_cases hx : x ∈ shBox L₂ v
        · rw [h2, h1 hx, inner_zero_right]; rfl
        · rw [h3 hx, inner_zero_left]; rfl
      have hscale : h1AnisoBilin L₁ A Φ (embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))) =
          c * h1AnisoBilin L₁ (fun _ => 1) Φ (embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))) := by
        unfold h1AnisoBilin
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hjet, hcoe, hA] with x h1 h2 h3
        by_cases hx : x ∈ shBox L₂ v
        · have hz : (fun j : Fin 3 => ((embH1 L₁ hL₁ φ (hφ.of_le (by norm_num))).1 x :
              EuclideanSpace ℝ (Fin 4)) j.succ) = 0 := by
            funext i; rw [h2, h1 hx]; rfl
          simp [hz]
        · rw [h3 hx, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hscale] at hB0
      exact (mul_eq_zero.mp hB0).resolve_left hc
  have hval := ae_val_zero_shShell hL₁ hL₂ hv hΦ hN
  have hgrad := ae_jet_zero_shShell hL₂ Φ hval
  let φ₂ : H1Box3 L₂ := shRestrH1 hL₁ hL₂ hv Φ
  have hφ₂ : ∀ᵐ y ∂(μBox3 L₂), Φ.1 (y + v) = φ₂.1 y :=
    (shRestrH1_coeFn hL₁ hL₂ hv Φ).mono fun y hy => hy.symm
  have hφ₂_mem : φ₂ ∈ H10Box3 L₂ hL₂ := by
    refine mem_H10Box3_of_free_ibp hL₂ fun Ψ hΨ j => ?_
    rw [← h10_ibp_free_test hL₁ hΦ (contDiff_shift hΨ (-v)) j,
      setIntegral_box_eq_shift_of_zero_off hv]
    · refine integral_congr_ae ?_
      filter_upwards [hφ₂] with y hy
      rw [gradVec_shift, add_neg_cancel_right, hy]
    · filter_upwards [hval, hgrad] with x h1 h2 hxn
      rw [h1 hxn, h2 hxn j, zero_mul, zero_mul, add_zero]
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  let eG := embH1 L₂ hL₂ G hG1
  let uG := weakAnisoDirichletLiftMeas hL₂ hc_min hE₂ eG
  have he : uG - eG ∈ H10Box3 L₂ hL₂ := weakAnisoDirichletLiftMeas_sub_mem hL₂ hc_min hE₂ eG
  obtain ⟨e', he'_eq, he'⟩ := shZeroExt_mem hL₁ hL₂ hv he
  have he'_on : ∀ᵐ y ∂(μBox3 L₂), e'.1 (y + v) = (uG - eG).1 y := by
    rw [he'_eq]; exact shZeroExtLp_on hv (uG - eG).1
  have h1 : ⟪r.1, (uG - eG).1⟫ = h1AnisoBilin L₂ (fun y => A (y + v)) φ₂ (uG - eG) := by
    rw [← inner_shZeroExtLp hv r.1 e'.1 he'_on, ← hΦs e' he',
      h1AnisoBilin_shLocalize hv A hgrad hφ₂ he'_on]
  have hG' : ContDiff ℝ 2 fun z => G (z + -v) := contDiff_shift hG (-v)
  have hG'1 : ContDiff ℝ 1 fun z => G (z + -v) := hG'.of_le (by norm_num)
  have hG_on : ∀ᵐ y ∂(μBox3 L₂), (embH1 L₁ hL₁ _ hG'1).1 (y + v) = eG.1 y := by
    filter_upwards [ae_shift hv (embH1_coeFn hL₁ hG'1), embH1_coeFn hL₂ hG1] with y h1 h2
    rw [h1, h2, jet4_shift, add_neg_cancel_right]
  have h2 : ⟪r.1, eG.1⟫ = h1AnisoBilin L₂ (fun y => A (y + v)) φ₂ eG := by
    rw [← inner_shZeroExtLp hv r.1 _ hG_on, ← hfree _ hG',
      h1AnisoBilin_shLocalize hv A hgrad hφ₂ hG_on]
  have h3 : h1AnisoBilin L₂ (fun y => A (y + v)) φ₂ uG = 0 := by
    rw [h1AnisoBilin_symm_meas (hE₂.2.mono fun x hx => hx.1)]
    exact weakAnisoDirichletLiftMeas_harmonic hL₂ hc_min hE₂ eG φ₂ hφ₂_mem
  have h4 : ⟪r.1, (uG - eG).1⟫ = ⟪r.1, uG.1⟫ - ⟪r.1, eG.1⟫ := inner_sub_right _ _ _
  rw [h1AnisoBilin_sub_right_meas hL₂ hc_min hE₂, h3] at h1
  change ⟪r.1, uG.1⟫ = 0
  linarith

/-- Translates to `Q_{L₂}` of weak `A`-harmonic lifts on `Q_{L₁}` with `C²` data. -/
def shRungeSpace {c_min C_max : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hv : IsInnerCube L₁ L₂ v)
    (hc_min : 0 < c_min) {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L₁ c_min C_max A) :
    Submodule ℝ (H1Box3 L₂) where
  carrier := { w | ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
    w = shRestrH1 hL₁ hL₂ hv (weakAnisoDirichletLiftMeas hL₁ hc_min hE
      (embH1 L₁ hL₁ g (hg.of_le (by norm_num)))) }
  zero_mem' := ⟨0, contDiff_const, by
    have h0 := weakAnisoDirichletLiftMeas_smul hL₁ hc_min hE 0 (0 : H1Box3 L₁)
    rw [zero_smul, zero_smul] at h0
    rw [embH1_zero L₁ hL₁, h0, map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
    refine ⟨g₁ + g₂, hg₁.add hg₂, ?_⟩
    rw [embH1_add hL₁ (hg₁.of_le (by norm_num)) (hg₂.of_le (by norm_num)),
      weakAnisoDirichletLiftMeas_add, map_add]
  smul_mem' := by
    rintro a _ ⟨g, hg, rfl⟩
    refine ⟨a • g, hg.const_smul a, ?_⟩
    rw [embH1_smul hL₁ a (hg.of_le (by norm_num)), weakAnisoDirichletLiftMeas_smul, map_smul]

/-- **Runge density through an off-centre cube** in the full `H¹(Q_{L₂})` norm. -/
theorem shRunge_density_3D_H1 {c c_min C_max : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hv : IsInnerCube L₁ L₂ v) (hc_min : 0 < c_min) (hc : c ≠ 0) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L₁ c_min C_max A)
    (hA : ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v → A x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (G : R3 → ℝ) (hG : ContDiff ℝ 2 G) :
    weakAnisoDirichletLiftMeas hL₂ hc_min (hv.elliptic hE)
        (embH1 L₂ hL₂ G (hG.of_le (by norm_num))) ∈
      (shRungeSpace hL₁ hL₂ hv hc_min hE).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro r hr
  exact shRunge_orthogonality_3D_H1 hL₁ hL₂ hv hc_min hc hE hA r
    (fun g hg => by rw [real_inner_comm]; exact hr _ ⟨g, hg, rfl⟩) G hG

/-- **Layer peeling through an off-centre cube.** If two measurable elliptic fields equal the same
constant `c • 1` a.e. on `Q_{L₁} \ (v + Q_{L₂})` and have equal Dirichlet-to-Neumann forms on
`Q_{L₁}`, then the translated fields `y ↦ A₁ (y + v)` and `y ↦ A₂ (y + v)` have equal
Dirichlet-to-Neumann forms on `Q_{L₂}`. -/
theorem offcentre_layer_peeling_dtn_reduction_3D_H1 {c c_min C_max : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (hv : IsInnerCube L₁ L₂ v) (hc_min : 0 < c_min) (hc : c ≠ 0)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L₁ c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L₁ c_min C_max A₂)
    (hA₁ : ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v → A₁ x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hA₂ : ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v → A₂ x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL₁ hc_min hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL₂ hc_min (hv.elliptic hE₁) (hv.elliptic hE₂) := by
  have hF₁ := hv.elliptic hE₁
  have hF₂ := hv.elliptic hE₂
  have hsymm : ∀ u w : H1Box3 L₂, h1AnisoBilin L₂ (fun y => A₁ (y + v) - A₂ (y + v)) u w =
      h1AnisoBilin L₂ (fun y => A₁ (y + v) - A₂ (y + v)) w u := fun u w => by
    rw [h1AnisoBilin_sub_mat_meas hL₂ hc_min hF₁ hF₂, h1AnisoBilin_sub_mat_meas hL₂ hc_min hF₁ hF₂,
      h1AnisoBilin_symm_meas (hF₁.2.mono fun x hx => hx.1),
      h1AnisoBilin_symm_meas (hF₂.2.mono fun x hx => hx.1)]
  have hcont : ∀ u : H1Box3 L₂, Continuous fun w : H1Box3 L₂ =>
      h1AnisoBilin L₂ (fun y => A₁ (y + v) - A₂ (y + v)) u w := fun u => by
    simp only [h1AnisoBilin_sub_mat_meas hL₂ hc_min hF₁ hF₂]
    exact (continuous_h1AnisoBilin_right_meas hL₂ hc_min hF₁ u).sub
      (continuous_h1AnisoBilin_right_meas hL₂ hc_min hF₂ u)
  have h0 : ∀ u ∈ shRungeSpace hL₁ hL₂ hv hc_min hE₂, ∀ w ∈ shRungeSpace hL₁ hL₂ hv hc_min hE₁,
      h1AnisoBilin L₂ (fun y => A₁ (y + v) - A₂ (y + v)) u w = 0 := by
    rintro _ ⟨g₂, hg₂, rfl⟩ _ ⟨g₁, hg₁, rfl⟩
    have hal := weak_aniso_alessandrini_H1_meas hL₁ hc_min hE₁ hE₂
      (embH1 L₁ hL₁ g₁ (hg₁.of_le (by norm_num))) (embH1 L₁ hL₁ g₂ (hg₂.of_le (by norm_num)))
    rw [hdtn g₁ g₂ hg₁ hg₂, sub_self] at hal
    rw [hal, h1AnisoBilin_shift_of_zero_off hv (fun x => A₁ x - A₂ x)]
    · filter_upwards [hA₁, hA₂] with x h1 h2 hxn
      rw [h1 hxn, h2 hxn, sub_self, Matrix.zero_mulVec, dotProduct_zero]
    · exact (shRestrH1_coeFn hL₁ hL₂ hv _).mono fun y hy => hy.symm
    · exact (shRestrH1_coeFn hL₁ hL₂ hv _).mono fun y hy => hy.symm
  have h1 : ∀ u ∈ shRungeSpace hL₁ hL₂ hv hc_min hE₂,
      ∀ w ∈ (shRungeSpace hL₁ hL₂ hv hc_min hE₁).topologicalClosure,
      h1AnisoBilin L₂ (fun y => A₁ (y + v) - A₂ (y + v)) u w = 0 := fun u hu w hw =>
    closure_minimal (fun w hw => h0 u hu w hw) (isClosed_eq (hcont u) continuous_const) hw
  have h2 : ∀ u ∈ (shRungeSpace hL₁ hL₂ hv hc_min hE₂).topologicalClosure,
      ∀ w ∈ (shRungeSpace hL₁ hL₂ hv hc_min hE₁).topologicalClosure,
      h1AnisoBilin L₂ (fun y => A₁ (y + v) - A₂ (y + v)) u w = 0 := fun u hu w hw => by
    rw [hsymm]
    exact closure_minimal (s := (shRungeSpace hL₁ hL₂ hv hc_min hE₂ : Set (H1Box3 L₂)))
      (t := {u | h1AnisoBilin L₂ (fun y => A₁ (y + v) - A₂ (y + v)) w u = 0})
      (fun u hu => (hsymm w u).trans (h1 u hu w hw)) (isClosed_eq (hcont w) continuous_const) hu
  intro g k hg hk
  rw [← sub_eq_zero, weak_aniso_alessandrini_H1_meas hL₂ hc_min hF₁ hF₂]
  exact h2 _ (shRunge_density_3D_H1 hL₁ hL₂ hv hc_min hc hE₂ hA₂ k hk) _
    (shRunge_density_3D_H1 hL₁ hL₂ hv hc_min hc hE₁ hA₁ g hg)

/-- **Peeling one unknown isotropic shell around an off-centre cube.** On
`Q_{L₁} \ (v + Q_{L₂})` the two fields are unknown constants `a₁, a₂`; inside they are arbitrary.
Equal Dirichlet-to-Neumann forms on `Q_{L₁}` force `a₁ = a₂` and equal forms on `Q_{L₂}` for the
translated fields. -/
theorem offcentre_peel_unknown_shell_3D_H1 {a₁ a₂ c_min C_max : ℝ} (hL₁ : 0 < L₁)
    (hL₂ : 0 < L₂) (hv : IsInnerCube L₁ L₂ v) (hc_min : 0 < c_min)
    (ha₁ : c_min ≤ a₁ ∧ a₁ ≤ C_max) (ha₂ : c_min ≤ a₂ ∧ a₂ ≤ C_max) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L₁ c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L₁ c_min C_max A₂)
    (hA₁ : ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v → A₁ x = a₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hA₂ : ∀ᵐ x ∂(μBox3 L₁), x ∉ shBox L₂ v → A₂ x = a₂ • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL₁ hc_min hE₁ hE₂) :
    a₁ = a₂ ∧ HasEqualWeakH1MeasurableAnisoDtN hL₂ hc_min (hv.elliptic hE₁) (hv.elliptic hE₂) := by
  have hδ : 0 < (L₁ / 2 + (v 2 - L₂ / 2)) / 2 := by linarith [(hv 2).1]
  have hfar : ∀ x : R3, ‖x - pt3 (0 : R2) (-L₁ / 2)‖ < (L₁ / 2 + (v 2 - L₂ / 2)) / 2 →
      x ∉ shBox L₂ v := by
    intro x hx hxb
    have h1 := (mem_shBox.1 hxb 2).1
    have h2 := (PiLp.norm_apply_le (x - pt3 (0 : R2) (-L₁ / 2)) 2).trans_lt hx
    rw [PiLp.sub_apply, pt3_apply_2, Real.norm_eq_abs] at h2
    linarith [(abs_lt.mp h2).2]
  have ha : a₁ = a₂ := linf_local_bdry_value_determination_3D_H1 hL₁ hc_min hE₁ hE₂ ha₁ ha₂
    (x₀ := 0) (by simpa using hL₁) (by simpa using hL₁)
    (hasEssBdryLimit_of_ae_eq hδ (hA₁.mono fun x hx hxp => hx (hfar x hxp)))
    (hasEssBdryLimit_of_ae_eq hδ (hA₂.mono fun x hx hxp => hx (hfar x hxp))) hdtn
  subst ha
  exact ⟨rfl, offcentre_layer_peeling_dtn_reduction_3D_H1 hL₁ hL₂ hv hc_min
    (by linarith [ha₁.1]) hE₁ hE₂ hA₁ hA₂ hdtn⟩

end Runge

/-! ## Invariance of the Dirichlet-to-Neumann form under symmetries of the cube -/

section CubeSymm

variable {L : ℝ}

/-- A linear isometry `T` that preserves `μBox3 L` and the boundary-vanishing condition, both ways.
The signed permutations of coordinates are the examples. -/
structure IsCubeSymm (L : ℝ) (T : R3 ≃ₗᵢ[ℝ] R3) : Prop where
  mp : MeasurePreserving T (μBox3 L) (μBox3 L)
  van : ∀ φ : R3 → ℝ, ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → VanishesBoxBdryR L (φ ∘ T)
  van_symm : ∀ φ : R3 → ℝ, ContDiff ℝ 2 φ → VanishesBoxBdryR L φ →
    VanishesBoxBdryR L (φ ∘ T.symm)

theorem IsCubeSymm.symm {T : R3 ≃ₗᵢ[ℝ] R3} (hT : IsCubeSymm L T) : IsCubeSymm L T.symm where
  mp := hT.mp.symm T.toHomeomorph.toMeasurableEquiv
  van := hT.van_symm
  van_symm φ hφ hb := by simpa using hT.van φ hφ hb

/-- The matrix of a linear isometry. -/
noncomputable def isoMatOf (T : R3 ≃ₗᵢ[ℝ] R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  clmToMat (T.toContinuousLinearEquiv : R3 →L[ℝ] R3)

theorem isoMatOf_apply (T : R3 ≃ₗᵢ[ℝ] R3) (i j : Fin 3) :
    isoMatOf T i j = T (EuclideanSpace.single j 1) i := rfl

theorem isoMatOf_transpose_mul (T : R3 ≃ₗᵢ[ℝ] R3) : (isoMatOf T)ᵀ * isoMatOf T = 1 := by
  ext i j
  have h := T.inner_map_map (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_left, PiLp.inner_apply] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, isoMatOf_apply, Matrix.one_apply]
  simp only [RCLike.inner_apply, conj_trivial, map_one, one_mul] at h
  rw [show (∑ k, T (EuclideanSpace.single i 1) k * T (EuclideanSpace.single j 1) k) =
    ∑ k, T (EuclideanSpace.single j 1) k * T (EuclideanSpace.single i 1) k from
    Finset.sum_congr rfl fun k _ => mul_comm _ _, h]
  simp [PiLp.single_apply]

theorem isoMatOf_mul_transpose (T : R3 ≃ₗᵢ[ℝ] R3) : isoMatOf T * (isoMatOf T)ᵀ = 1 :=
  mul_eq_one_comm.mp (isoMatOf_transpose_mul T)

theorem isoMatOf_symm (T : R3 ≃ₗᵢ[ℝ] R3) : isoMatOf T.symm = (isoMatOf T)ᵀ := by
  ext i j
  rw [isoMatOf_apply, Matrix.transpose_apply, isoMatOf_apply]
  have h := T.inner_map_map (T.symm (EuclideanSpace.single j (1 : ℝ)))
    (EuclideanSpace.single i 1)
  rw [T.apply_symm_apply, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    at h
  simpa using h.symm

/-- `x ↦ (x₀, Mᵀ (x₁, x₂, x₃))` on jet vectors. -/
noncomputable def jetMap (M : Matrix (Fin 3) (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin 4 =>
      Fin.cases (EuclideanSpace.proj (0 : Fin 4))
        (fun i : Fin 3 => ∑ m : Fin 3, M m i • EuclideanSpace.proj (𝕜 := ℝ) m.succ) k)

theorem jetMap_zero (M : Matrix (Fin 3) (Fin 3) ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    jetMap M a 0 = a 0 := rfl

theorem jetMap_succ (M : Matrix (Fin 3) (Fin 3) ℝ) (a : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    jetMap M a i.succ = Mᵀ.mulVec (fun m : Fin 3 => a m.succ) i := by
  change (∑ m : Fin 3, M m i • EuclideanSpace.proj (𝕜 := ℝ) m.succ) a = _
  simp [Matrix.mulVec, dotProduct]

theorem jetMap_grad (M : Matrix (Fin 3) (Fin 3) ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    (fun i : Fin 3 => jetMap M a i.succ) = Mᵀ.mulVec (fun m : Fin 3 => a m.succ) :=
  funext (jetMap_succ M a)

theorem gradVec_comp_iso (T : R3 ≃ₗᵢ[ℝ] R3) {u : R3 → ℝ} (hu : Differentiable ℝ u) (x : R3) :
    gradVec (u ∘ T) x = (isoMatOf T)ᵀ.mulVec (gradVec u (T x)) := by
  have h := gradVec_comp_eq (Φ := (T.toContinuousLinearEquiv : R3 →L[ℝ] R3)) (u := u) (x := x)
    (ContinuousLinearMap.differentiableAt _) (hu _)
  rw [ContinuousLinearMap.fderiv] at h
  exact h

theorem jet4_comp_iso (T : R3 ≃ₗᵢ[ℝ] R3) {u : R3 → ℝ} (hu : Differentiable ℝ u) (x : R3) :
    jet4 (u ∘ T) x = jetMap (isoMatOf T) (jet4 u (T x)) := by
  ext k
  refine Fin.cases rfl (fun i => ?_) k
  rw [jetMap_succ]
  change gradVec (u ∘ T) x i = _
  rw [gradVec_comp_iso T hu]
  rfl

theorem dotProduct_transpose_mulVec (T : R3 ≃ₗᵢ[ℝ] R3) (a b : Fin 3 → ℝ) :
    dotProduct ((isoMatOf T)ᵀ.mulVec a) ((isoMatOf T)ᵀ.mulVec b) = dotProduct a b := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    isoMatOf_mul_transpose, Matrix.one_mulVec]

variable {T : R3 ≃ₗᵢ[ℝ] R3}

/-- Pullback `U ↦ jetMap (U ∘ T)` on `L²(Q_L; ℝ⁴)`. -/
noncomputable def pbLp (hT : IsCubeSymm L T) (U : H1Ambient L) : H1Ambient L :=
  (jetMap (isoMatOf T)).compLpL 2 (μBox3 L) (Lp.compMeasurePreserving T hT.mp U)

theorem pbLp_coeFn (hT : IsCubeSymm L T) (U : H1Ambient L) :
    ∀ᵐ x ∂(μBox3 L), pbLp hT U x = jetMap (isoMatOf T) (U (T x)) := by
  have h1 := (jetMap (isoMatOf T)).coeFn_compLpL (Lp.compMeasurePreserving T hT.mp U)
  have h2 := Lp.coeFn_compMeasurePreserving U hT.mp
  filter_upwards [h1, h2] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2
  change ((jetMap (isoMatOf T)).compLpL 2 (μBox3 L) (Lp.compMeasurePreserving T hT.mp U)) x = _
  rw [hx1, hx2]

theorem ae_comp (hT : IsCubeSymm L T) {P : R3 → Prop} (h : ∀ᵐ y ∂(μBox3 L), P y) :
    ∀ᵐ x ∂(μBox3 L), P (T x) :=
  hT.mp.quasiMeasurePreserving.ae h

theorem inner_ibpTestVec_eq (a : EuclideanSpace ℝ (Fin 4)) (g : R3 → ℝ) (i : Fin 3) (z : R3) :
    ⟪a, ibpTestVec g i z⟫ = a 0 * gradVec g z i + a i.succ * g z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  simp only [star_trivial, ibpTestVec, WithLp.ofLp_toLp, ↓reduceIte, Fin.succ_ne_zero]
  congr 1
  · ring
  · rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro b _ hbi; simp [Fin.succ_inj.ne.mpr hbi]
    · intro hi; exact absurd (Finset.mem_univ i) hi

theorem pbLp_mem (hT : IsCubeSymm L T) (U : H1Box3 L) : pbLp hT U.1 ∈ H1Box3 L := by
  rw [mem_H1Box3_iff]
  intro φ hφ hb j
  let ψ : R3 → ℝ := φ ∘ T.symm
  have hψ2 : ContDiff ℝ 2 ψ :=
    hφ.comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hψ1 : ContDiff ℝ 1 ψ := hψ2.of_le (by norm_num)
  have hψb : VanishesBoxBdryR L ψ := hT.van_symm φ hφ hb
  have hφψ : φ = ψ ∘ T := funext fun x => by simp [ψ]
  have hgrad : ∀ x, gradVec φ x j = ∑ m : Fin 3, isoMatOf T m j * gradVec ψ (T x) m := fun x => by
    rw [hφψ, gradVec_comp_iso T (hψ1.differentiable one_ne_zero)]
    simp [Matrix.mulVec, dotProduct]
  have hI : ∀ m : Fin 3, Integrable (fun y =>
      ⟪U.1 y, ibpTestVec ψ m y⟫) (μBox3 L) := fun m =>
    (L2.integrable_inner (𝕜 := ℝ) U.1 (ibpTestLp L ψ hψ1 m)).congr (by
      filter_upwards [(memLp_two_μBox3_of_continuous L
        (continuous_ibpTestVec hψ1 m)).coeFn_toLp] with y hy
      change ⟪U.1 y, (ibpTestLp L ψ hψ1 m) y⟫ = _
      unfold ibpTestLp
      rw [hy])
  have hzero : ∀ m : Fin 3, ∫ y in boxSetND b3 L, ⟪U.1 y, ibpTestVec ψ m y⟫ = 0 := fun m => by
    have h := U.2 ψ hψ2 hψb m
    rw [MeasureTheory.L2.inner_def] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_ibpTestVec hψ1 m)).coeFn_toLp] with y hy
    change _ = ⟪U.1 y, (ibpTestLp L ψ hψ1 m) y⟫
    unfold ibpTestLp
    rw [hy]
  have hcv : ∀ m : Fin 3, ∫ x in boxSetND b3 L, ⟪U.1 (T x), ibpTestVec ψ m (T x)⟫ =
      ∫ y in boxSetND b3 L, ⟪U.1 y, ibpTestVec ψ m y⟫ := fun m =>
    hT.mp.integral_comp T.toHomeomorph.measurableEmbedding (fun y => ⟪U.1 y, ibpTestVec ψ m y⟫)
  calc ∫ x in boxSetND b3 L, ((pbLp hT U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x +
        (pbLp hT U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j)
      = ∫ x in boxSetND b3 L, ∑ m : Fin 3,
          isoMatOf T m j * ⟪U.1 (T x), ibpTestVec ψ m (T x)⟫ := by
        refine integral_congr_ae ?_
        filter_upwards [pbLp_coeFn hT U.1] with x hx
        rw [hx, jetMap_succ, jetMap_zero, hgrad x]
        simp only [inner_ibpTestVec_eq, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        have hψT : ψ (T x) = φ x := by simp [ψ]
        rw [hψT, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ m : Fin 3, isoMatOf T m j * ∫ x in boxSetND b3 L, ⟪U.1 (T x), ibpTestVec ψ m (T x)⟫ := by
        rw [integral_finsetSum]
        · exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
        · intro m _
          exact ((hT.mp.integrable_comp_emb T.toHomeomorph.measurableEmbedding).2 (hI m)).const_mul
            _
    _ = 0 := by simp only [hcv, hzero, mul_zero, Finset.sum_const_zero]

/-- The pullback `H¹(Q_L) → H¹(Q_L)` along a cube symmetry. -/
noncomputable def pbH1 (hT : IsCubeSymm L T) : H1Box3 L →L[ℝ] H1Box3 L :=
  ((((jetMap (isoMatOf T)).compLpL 2 (μBox3 L)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ T hT.mp).toContinuousLinearMap).comp
      (H1Box3 L).subtypeL).codRestrict (H1Box3 L) fun U => pbLp_mem hT U

theorem pbH1_coeFn (hT : IsCubeSymm L T) (U : H1Box3 L) :
    ∀ᵐ x ∂(μBox3 L), (pbH1 hT U).1 x = jetMap (isoMatOf T) (U.1 (T x)) :=
  pbLp_coeFn hT U.1

theorem embH1_congr {L : ℝ} (hL : 0 < L) {u w : R3 → ℝ} (h : u = w) (hu : ContDiff ℝ 1 u)
    (hw : ContDiff ℝ 1 w) : embH1 L hL u hu = embH1 L hL w hw := by
  subst h; rfl

theorem contDiff_comp_iso (T : R3 ≃ₗᵢ[ℝ] R3) {n : WithTop ℕ∞} {e : R3 → ℝ}
    (he : ContDiff ℝ n e) : ContDiff ℝ n (e ∘ T) := by
  exact he.comp T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff

theorem pbH1_embH1 (hL : 0 < L) (hT : IsCubeSymm L T) {e : R3 → ℝ} (he : ContDiff ℝ 1 e) :
    pbH1 hT (embH1 L hL e he) =
      embH1 L hL (e ∘ T) (contDiff_comp_iso T he) := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [pbH1_coeFn hT (embH1 L hL e he), ae_comp hT (embH1_coeFn hL he),
    embH1_coeFn hL (contDiff_comp_iso T he)]
    with x h1 h2 h3
  rw [h1, h2, h3, jet4_comp_iso T (he.differentiable one_ne_zero)]

theorem pbH1_mem_H10 (hL : 0 < L) (hT : IsCubeSymm L T) {w : H1Box3 L}
    (hw : w ∈ H10Box3 L hL) : pbH1 hT w ∈ H10Box3 L hL := by
  have hcl : IsClosed { u : H1Box3 L | pbH1 hT u ∈ H10Box3 L hL } :=
    (isClosed_H10Box3 L hL).preimage (pbH1 hT).continuous
  refine H10Box3_closed_prop hL hcl (fun e he hbe => ?_) w hw
  rw [pbH1_embH1 hL hT]
  exact embH1_mem_H10Box3 hL (contDiff_comp_iso T he)
    (hT.van e he hbe)

theorem pbH1_symm_pbH1 (hT : IsCubeSymm L T) (U : H1Box3 L) :
    pbH1 hT (pbH1 hT.symm U) = U := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [pbH1_coeFn hT (pbH1 hT.symm U), ae_comp hT (pbH1_coeFn hT.symm U)] with x h1 h2
  rw [h1, h2, LinearIsometryEquiv.symm_apply_apply]
  ext k
  refine Fin.cases rfl (fun i => ?_) k
  rw [jetMap_succ, jetMap_grad, isoMatOf_symm, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    isoMatOf_transpose_mul, Matrix.one_mulVec]

/-- The energy form with a scalar field is invariant under a cube symmetry. -/
theorem h1AnisoBilin_pbH1 (hT : IsCubeSymm L T) (γ : R3 → ℝ) (U W : H1Box3 L) :
    h1AnisoBilin L (fun x => isoMat3 γ (T x)) (pbH1 hT U) (pbH1 hT W) =
      h1AnisoBilin L (isoMat3 γ) U W := by
  unfold h1AnisoBilin
  conv_rhs => rw [← hT.mp.integral_comp T.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae ?_
  filter_upwards [pbH1_coeFn hT U, pbH1_coeFn hT W] with x h1 h2
  change dotProduct (fun i : Fin 3 => ((pbH1 hT U).1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
      ((isoMat3 γ (T x)).mulVec fun j => ((pbH1 hT W).1 x : EuclideanSpace ℝ (Fin 4)) j.succ) = _
  rw [h1, h2, jetMap_grad, jetMap_grad]
  unfold isoMat3
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, dotProduct_smul, dotProduct_transpose_mulVec]

theorem IsCubeSymm.elliptic (hT : IsCubeSymm L T) {c_min C_max : ℝ} {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) :
    IsMeasurableAnisoElliptic L c_min C_max fun x => A (T x) :=
  ⟨fun i j => (hE.1 i j).comp_measurePreserving hT.mp, ae_comp hT hE.2⟩

/-- The pullback of a weak lift is the weak lift of the pullback. -/
theorem pbH1_lift (hL : 0 < L) (hT : IsCubeSymm L T) {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hE : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ)) (g : H1Box3 L) :
    pbH1 hT (weakAnisoDirichletLiftMeas hL hc_min hE g) =
      weakAnisoDirichletLiftMeas hL hc_min (hT.elliptic hE) (pbH1 hT g) := by
  refine weakAnisoDirichletLiftMeas_unique hL hc_min (hT.elliptic hE) ?_ fun e he => ?_
  · rw [← map_sub]
    exact pbH1_mem_H10 hL hT (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE g)
  · rw [← pbH1_symm_pbH1 hT e, h1AnisoBilin_pbH1]
    exact weakAnisoDirichletLiftMeas_harmonic hL hc_min hE g _ (pbH1_mem_H10 hL hT.symm he)

/-- **Invariance of Dirichlet-to-Neumann equality under a cube symmetry**, for isotropic fields. -/
theorem IsCubeSymm.hasEqualDtN (hL : 0 < L) (hT : IsCubeSymm L T) {c_min C_max : ℝ}
    (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂))
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hT.elliptic hE₁) (hT.elliptic hE₂) := by
  intro g h hg hh
  have hTs := T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := 2)
  have hT2 := T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff (n := 1)
  have hg' : ContDiff ℝ 2 (g ∘ T.symm) := hg.comp hTs
  have hh' : ContDiff ℝ 2 (h ∘ T.symm) := hh.comp hTs
  have eg : embH1 L hL g (hg.of_le (by norm_num)) =
      pbH1 hT (embH1 L hL (g ∘ T.symm) (hg'.of_le (by norm_num))) := by
    rw [pbH1_embH1 hL hT]
    exact embH1_congr hL (funext fun x => by simp) _ _
  have eh : embH1 L hL h (hh.of_le (by norm_num)) =
      pbH1 hT (embH1 L hL (h ∘ T.symm) (hh'.of_le (by norm_num))) := by
    rw [pbH1_embH1 hL hT]
    exact embH1_congr hL (funext fun x => by simp) _ _
  have key : ∀ {γ : R3 → ℝ} (hE : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ)),
      weakAnisoDtNPairingMeas hL hc_min (hT.elliptic hE)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE
          (embH1 L hL (g ∘ T.symm) (hg'.of_le (by norm_num)))
          (embH1 L hL (h ∘ T.symm) (hh'.of_le (by norm_num))) := fun {γ} hE => by
    unfold weakAnisoDtNPairingMeas
    rw [eg, eh, ← pbH1_lift hL hT hc_min hE]
    exact h1AnisoBilin_pbH1 hT γ _ _
  rw [key hE₁, key hE₂]
  exact hdtn _ _ hg' hh'

end CubeSymm

/-! ## Boundary value determination on any face -/

section AnyFace

/-- For each face `(j, top)` of the cube a symmetry `W` carrying the bottom face `x₂ = -S/2` to
it: `(W x)_j = ∓ x₂`, and the first two coordinates of `W⁻¹ y` are, up to sign, coordinates of `y`
other than `y_j`. -/
theorem exists_faceSymm {S : ℝ} (hS : 0 < S) (j : Fin 3) (top : Bool) :
    ∃ W : R3 ≃ₗᵢ[ℝ] R3, IsCubeSymm S W ∧
      (∀ x : R3, W x j = (if top then -1 else 1) * x 2) ∧
      ∀ (y : R3) (i : Fin 3), i ≠ 2 → ∃ k : Fin 3, k ≠ j ∧ |W.symm y i| = |y k| := by
  refine ⟨(faceIso 2 true).symm.trans (faceIso j (!top)), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (measurePreserving_faceIso j (!top)).comp
      ((measurePreserving_faceIso (L := S) 2 true).symm
        (faceIso 2 true).toHomeomorph.toMeasurableEquiv)
  · intro φ hφ hb
    exact vanishesBoxBdryR_comp_faceIso_symm hS 2 true
      (hφ.continuous.comp (faceIso j (!top)).continuous)
      (vanishesBoxBdryR_comp_faceIso hS j (!top) hφ.continuous hb)
  · intro φ hφ hb
    exact vanishesBoxBdryR_comp_faceIso_symm hS j (!top)
      (hφ.continuous.comp (faceIso 2 true).continuous)
      (vanishesBoxBdryR_comp_faceIso hS 2 true hφ.continuous hb)
  · intro x
    simp only [LinearIsometryEquiv.coe_trans, Function.comp_apply, faceIso_apply,
      faceIso_symm_apply, Equiv.swap_apply_right]
    cases top <;> simp
  · intro y i hi
    refine ⟨Equiv.swap 0 j (Equiv.swap 0 2 i), ?_, ?_⟩
    · intro h
      have h0 : Equiv.swap 0 2 i = 0 := by
        have := congrArg (Equiv.swap 0 j) h
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      have : i = 2 := by
        have := congrArg (Equiv.swap 0 2) h0
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact hi this
    · simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
        LinearIsometryEquiv.coe_trans, Function.comp_apply, faceIso_apply, faceIso_symm_apply]
      split_ifs <;> simp

/-- **Boundary value determination on any face.** If two isotropic fields equal constants `a₁, a₂`
near a point `q` in the open face `(j, top)` of `Q_S` (on the interior side), equal
Dirichlet-to-Neumann forms force `a₁ = a₂`. -/
theorem face_bdry_value_determination {S c_min C_max a₁ a₂ δ : ℝ} (hS : 0 < S)
    (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ}
    (hE₁ : IsMeasurableAnisoElliptic S c_min C_max (isoMat3 γ₁))
    (hE₂ : IsMeasurableAnisoElliptic S c_min C_max (isoMat3 γ₂))
    (ha₁ : c_min ≤ a₁ ∧ a₁ ≤ C_max) (ha₂ : c_min ≤ a₂ ∧ a₂ ≤ C_max)
    (j : Fin 3) (top : Bool) {q : R3} (hqj : q j = if top then S / 2 else -S / 2)
    (hqk : ∀ k, k ≠ j → |q k| < S / 2) (hδ : 0 < δ)
    (h₁ : ∀ x : R3, ‖x - q‖ < δ → (if top then x j < S / 2 else -S / 2 < x j) → γ₁ x = a₁)
    (h₂ : ∀ x : R3, ‖x - q‖ < δ → (if top then x j < S / 2 else -S / 2 < x j) → γ₂ x = a₂)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hS hc_min hE₁ hE₂) : a₁ = a₂ := by
  obtain ⟨W, hW, hWj, hWs⟩ := exists_faceSymm hS j top
  have hdtn' := hW.hasEqualDtN hS hc_min hE₁ hE₂ hdtn
  set p : R3 := W.symm q with hp
  have hp2 : p 2 = -S / 2 := by
    have h := hWj p
    rw [hp, LinearIsometryEquiv.apply_symm_apply, hqj] at h
    cases top <;> simp at h <;> linarith
  have hpi : ∀ i : Fin 3, i ≠ 2 → |p i| < S / 2 := fun i hi => by
    obtain ⟨k, hkj, hk⟩ := hWs q i hi
    rw [hp, hk]; exact hqk k hkj
  let x₀ : R2 := WithLp.toLp 2 ![p 0, p 1]
  have hpt : pt3 x₀ (-S / 2) = p := by
    ext k; fin_cases k
    · simp [x₀]
    · simp [x₀]
    · simp [hp2]
  have hlim : ∀ {γ : R3 → ℝ} {a : ℝ},
      (∀ x : R3, ‖x - q‖ < δ → (if top then x j < S / 2 else -S / 2 < x j) → γ x = a) →
      HasEssBdryLimit S (fun x => isoMat3 γ (W x)) (pt3 x₀ (-S / 2))
        (a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := fun {γ a} h => by
    refine hasEssBdryLimit_of_ae_eq hδ ?_
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 S)] with x hxb hx
    have hx2 := (mem_boxSetND_b3.1 hxb 2).1
    have hd : ‖W x - q‖ < δ := by
      rw [hpt] at hx
      rwa [← W.norm_map, map_sub, hp, LinearIsometryEquiv.apply_symm_apply] at hx
    have hside : if top then W x j < S / 2 else -S / 2 < W x j := by
      rw [hWj]; cases top <;> simp <;> linarith
    unfold isoMat3
    rw [h (W x) hd hside]
  exact linf_local_bdry_value_determination_3D_H1 hS hc_min (hW.elliptic hE₁) (hW.elliptic hE₂)
    ha₁ ha₂ (x₀ := x₀) (by simpa [x₀] using hpi 0 (by decide))
    (by simpa [x₀] using hpi 1 (by decide)) (hlim h₁) (hlim h₂) hdtn'

end AnyFace

/-! ## Off-centre nested cube conductivities -/

section OffData

open scoped Classical in
/-- The conductivity equal to `a 0` outside `c 1 + Q_{ℓ 1}`, and inside it the conductivity of
the remaining data: value `a k` on `(c k + Q_{ℓ k}) \ (c (k+1) + Q_{ℓ (k+1)})` and `a n` on the
innermost cube. The centres `c k` are absolute; `ℓ 0` and `c 0` are not used. -/
noncomputable def offCond : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → R3) → R3 → ℝ
  | 0, a, _, _ => fun _ => a 0
  | n + 1, a, ℓ, c => fun x =>
      if x ∈ shBox (ℓ 1) (c 1) then
        offCond n (fun k => a (k + 1)) (fun k => ℓ (k + 1)) (fun k => c (k + 1)) x
      else a 0

theorem offCond_zero (a ℓ : ℕ → ℝ) (c : ℕ → R3) (x : R3) : offCond 0 a ℓ c x = a 0 := rfl

theorem offCond_succ_of_mem {n : ℕ} {a ℓ : ℕ → ℝ} {c : ℕ → R3} {x : R3}
    (hx : x ∈ shBox (ℓ 1) (c 1)) :
    offCond (n + 1) a ℓ c x =
      offCond n (fun k => a (k + 1)) (fun k => ℓ (k + 1)) (fun k => c (k + 1)) x := by
  simp [offCond, hx]

theorem offCond_succ_of_notMem {n : ℕ} {a ℓ : ℕ → ℝ} {c : ℕ → R3} {x : R3}
    (hx : x ∉ shBox (ℓ 1) (c 1)) : offCond (n + 1) a ℓ c x = a 0 := by
  simp [offCond, hx]

theorem measurable_offCond (n : ℕ) (a ℓ : ℕ → ℝ) (c : ℕ → R3) : Measurable (offCond n a ℓ c) := by
  induction n generalizing a ℓ c with
  | zero => exact measurable_const
  | succ n ih =>
    classical
    exact Measurable.ite (measurableSet_shBox _ _) (ih _ _ _) measurable_const

theorem offCond_bounds {n : ℕ} {a ℓ : ℕ → ℝ} {c : ℕ → R3} {c_min C_max : ℝ}
    (ha : ∀ k ≤ n, c_min ≤ a k ∧ a k ≤ C_max) (x : R3) :
    c_min ≤ offCond n a ℓ c x ∧ offCond n a ℓ c x ≤ C_max := by
  induction n generalizing a ℓ c with
  | zero => exact ha 0 le_rfl
  | succ n ih =>
    by_cases hx : x ∈ shBox (ℓ 1) (c 1)
    · rw [offCond_succ_of_mem hx]; exact ih fun k hk => ha (k + 1) (by omega)
    · rw [offCond_succ_of_notMem hx]; exact ha 0 (Nat.zero_le _)

/-- Translating the argument is translating the centres. -/
theorem offCond_add (n : ℕ) (a ℓ : ℕ → ℝ) (c : ℕ → R3) (w y : R3) :
    offCond n a ℓ c (y + w) = offCond n a ℓ (fun k => c k - w) y := by
  induction n generalizing a ℓ c with
  | zero => rfl
  | succ n ih =>
    have hmem : y + w ∈ shBox (ℓ 1) (c 1) ↔ y ∈ shBox (ℓ 1) (c 1 - w) := by
      change y + w - c 1 ∈ boxSetND b3 (ℓ 1) ↔ y - (c 1 - w) ∈ boxSetND b3 (ℓ 1)
      rw [show y + w - c 1 = y - (c 1 - w) by abel]
    by_cases hy : y ∈ shBox (ℓ 1) (c 1 - w)
    · rw [offCond_succ_of_mem (hmem.2 hy), offCond_succ_of_mem (n := n) (c := fun k => c k - w) hy,
        ih]
    · rw [offCond_succ_of_notMem (mt hmem.1 hy),
        offCond_succ_of_notMem (n := n) (c := fun k => c k - w) hy]

theorem offCond_congr {n : ℕ} {a b ℓ ℓ' : ℕ → ℝ} {c c' : ℕ → R3} (ha : ∀ k ≤ n, a k = b k)
    (hℓ : ∀ k ≤ n, 1 ≤ k → ℓ k = ℓ' k) (hc : ∀ k ≤ n, 1 ≤ k → c k = c' k) :
    offCond n a ℓ c = offCond n b ℓ' c' := by
  induction n generalizing a b ℓ ℓ' c c' with
  | zero => funext x; exact ha 0 le_rfl
  | succ n ih =>
    funext x
    have h1 : ℓ 1 = ℓ' 1 := hℓ 1 (by omega) le_rfl
    have h2 : c 1 = c' 1 := hc 1 (by omega) le_rfl
    have hih := ih (a := fun k => a (k + 1)) (b := fun k => b (k + 1))
      (ℓ := fun k => ℓ (k + 1)) (ℓ' := fun k => ℓ' (k + 1)) (c := fun k => c (k + 1))
      (c' := fun k => c' (k + 1)) (fun k hk => ha (k + 1) (by omega))
      (fun k hk _ => hℓ (k + 1) (by omega) (by omega))
      (fun k hk _ => hc (k + 1) (by omega) (by omega))
    by_cases hx : x ∈ shBox (ℓ 1) (c 1)
    · rw [offCond_succ_of_mem hx, offCond_succ_of_mem (h1 ▸ h2 ▸ hx), hih]
    · rw [offCond_succ_of_notMem hx, offCond_succ_of_notMem (h1 ▸ h2 ▸ hx), ha 0 (Nat.zero_le _)]

/-- Admissible off-centre data on the measurement cube `Q_L`: the outer cube is `Q_L` itself, each
cube `c (k+1) + Q_{ℓ (k+1)}` has closure inside the open cube `c k + Q_{ℓ k}`, and the values lie
in `[c_min, C_max]`. -/
structure IsOffCubeData (L c_min C_max : ℝ) (n : ℕ) (a ℓ : ℕ → ℝ) (c : ℕ → R3) : Prop where
  side_zero : ℓ 0 = L
  centre_zero : c 0 = 0
  pos : ∀ k ≤ n, 0 < ℓ k
  inner : ∀ k < n, IsInnerCube (ℓ k) (ℓ (k + 1)) (c (k + 1) - c k)
  bounds : ∀ k ≤ n, c_min ≤ a k ∧ a k ≤ C_max

variable {L c_min C_max : ℝ} {n : ℕ} {a ℓ : ℕ → ℝ} {c : ℕ → R3}

theorem IsOffCubeData.first (hd : IsOffCubeData L c_min C_max (n + 1) a ℓ c) :
    IsInnerCube L (ℓ 1) (c 1) := by
  have h := hd.inner 0 (by omega)
  rwa [hd.centre_zero, sub_zero, hd.side_zero] at h

/-- Removing the outermost layer and recentring on the first inner cube. -/
theorem IsOffCubeData.shift (hd : IsOffCubeData L c_min C_max (n + 1) a ℓ c) :
    IsOffCubeData (ℓ 1) c_min C_max n (fun k => a (k + 1)) (fun k => ℓ (k + 1))
      (fun k => c (k + 1) - c 1) where
  side_zero := rfl
  centre_zero := sub_self _
  pos k hk := hd.pos (k + 1) (by omega)
  inner k hk := by
    have h := hd.inner (k + 1) (by omega)
    simpa only [sub_sub_sub_cancel_right] using h
  bounds k hk := hd.bounds (k + 1) (by omega)

theorem IsOffCubeData.elliptic (hd : IsOffCubeData L c_min C_max n a ℓ c) (L' : ℝ) :
    IsMeasurableAnisoElliptic L' c_min C_max (isoMat3 (offCond n a ℓ c)) :=
  isMeasurableAnisoElliptic_isoMat3 (measurable_offCond n a ℓ c).aestronglyMeasurable
    (Eventually.of_forall (offCond_bounds hd.bounds))

/-- The conductivity on the first inner cube, recentred, is the conductivity of the shifted data. -/
theorem offCond_shift_of_mem {a ℓ : ℕ → ℝ} {c : ℕ → R3} {y : R3}
    (hy : y ∈ boxSetND b3 (ℓ 1)) :
    offCond (n + 1) a ℓ c (y + c 1) =
      offCond n (fun k => a (k + 1)) (fun k => ℓ (k + 1)) (fun k => c (k + 1) - c 1) y := by
  rw [offCond_succ_of_mem (add_mem_shBox.2 hy), offCond_add]

/-- Outside the first inner cube the conductivity is its outer value. -/
theorem offCond_eq_of_notMem_box {n : ℕ} {a ℓ : ℕ → ℝ} {c : ℕ → R3} {S : ℝ} {w x : R3}
    (h : n = 0 ∨ shBox (ℓ 1) (c 1) ⊆ shBox S w) (hx : x ∉ shBox S w) :
    offCond n a ℓ c x = a 0 := by
  rcases n with _ | n
  · rfl
  · rcases h with h | h
    · omega
    · exact offCond_succ_of_notMem fun hx' => hx (h hx')

/-- Near the centre of the bottom face of `Q_L` the conductivity is its outer value. -/
theorem offCond_near_bdry (hd : IsOffCubeData L c_min C_max n a ℓ c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : R3, ‖x - pt3 (0 : R2) (-L / 2)‖ < δ → offCond n a ℓ c x = a 0 := by
  rcases n with _ | n
  · exact ⟨1, one_pos, fun x _ => rfl⟩
  · have hv := hd.first
    refine ⟨(L / 2 + (c 1 2 - ℓ 1 / 2)) / 2, by linarith [(hv 2).1], fun x hx => ?_⟩
    refine offCond_succ_of_notMem fun hxb => ?_
    have h1 := (mem_shBox.1 hxb 2).1
    have h2 := (PiLp.norm_apply_le (x - pt3 (0 : R2) (-L / 2)) 2).trans_lt hx
    rw [PiLp.sub_apply, pt3_apply_2, Real.norm_eq_abs] at h2
    linarith [(abs_lt.mp h2).2, (hv 2).1]

theorem off_bdry_value_eq (hL : 0 < L) (hc_min : 0 < c_min) {m : ℕ} {b ℓ' : ℕ → ℝ}
    {c' : ℕ → R3} (hd₁ : IsOffCubeData L c_min C_max n a ℓ c)
    (hd₂ : IsOffCubeData L c_min C_max m b ℓ' c')
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L)) :
    a 0 = b 0 := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := offCond_near_bdry hd₁
  obtain ⟨δ₂, hδ₂, h₂⟩ := offCond_near_bdry hd₂
  refine linf_local_bdry_value_determination_3D_H1 hL hc_min _ _ (hd₁.bounds 0 (Nat.zero_le _))
    (hd₂.bounds 0 (Nat.zero_le _)) (x₀ := 0) (by simpa using hL) (by simpa using hL)
    (hasEssBdryLimit_of_ae_eq hδ₁ (Eventually.of_forall fun x hx => ?_))
    (hasEssBdryLimit_of_ae_eq hδ₂ (Eventually.of_forall fun x hx => ?_)) hdtn
  · unfold isoMat3; rw [h₁ x hx]
  · unfold isoMat3; rw [h₂ x hx]

end OffData

/-! ## Two different first cubes cannot have equal forms -/

section FirstCube

/-- A real between four bounds. -/
theorem exists_clamp {p q r : ℝ} (hr : 0 < r) (hpq : p ≤ q) (hp : p < r) (hq : -r < q) :
    ∃ x, p ≤ x ∧ x ≤ q ∧ -r < x ∧ x < r := by
  refine ⟨max p (min q 0), le_max_left _ _, max_le hpq (min_le_left _ _), ?_, ?_⟩
  · exact lt_max_of_lt_right (lt_min hq (by linarith))
  · exact max_lt hp (lt_of_le_of_lt (min_le_right _ _) hr)

/-- **Geometry of two cubes.** If two different cubes lie in `Q_L`, there is a cube `w + Q_S` in
`Q_L` containing both, and a face of it that one of the two cubes touches while the other stays
strictly inside on that side. The face is in a direction `j` in which the union is widest. -/
theorem exists_flush_cube {L s₁ s₂ : ℝ} {v₁ v₂ : R3} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h₁ : IsInnerCube L s₁ v₁) (h₂ : IsInnerCube L s₂ v₂) (hne : ¬(s₁ = s₂ ∧ v₁ = v₂)) :
    ∃ (S : ℝ) (w : R3) (j : Fin 3) (top : Bool), 0 < S ∧ IsInnerCube L S w ∧
      (∀ k, w k - S / 2 ≤ v₁ k - s₁ / 2 ∧ v₁ k + s₁ / 2 ≤ w k + S / 2) ∧
      (∀ k, w k - S / 2 ≤ v₂ k - s₂ / 2 ∧ v₂ k + s₂ / 2 ≤ w k + S / 2) ∧
      (((if top then v₁ j + s₁ / 2 = w j + S / 2 else v₁ j - s₁ / 2 = w j - S / 2) ∧
        (if top then v₂ j + s₂ / 2 < w j + S / 2 else w j - S / 2 < v₂ j - s₂ / 2)) ∨
       ((if top then v₂ j + s₂ / 2 = w j + S / 2 else v₂ j - s₂ / 2 = w j - S / 2) ∧
        (if top then v₁ j + s₁ / 2 < w j + S / 2 else w j - S / 2 < v₁ j - s₁ / 2))) := by
  let lo : Fin 3 → ℝ := fun k => min (v₁ k - s₁ / 2) (v₂ k - s₂ / 2)
  let hi : Fin 3 → ℝ := fun k => max (v₁ k + s₁ / 2) (v₂ k + s₂ / 2)
  obtain ⟨j, hj⟩ := Finite.exists_max fun k => hi k - lo k
  set S := hi j - lo j with hSdef
  have hlo₁ : ∀ k, lo k ≤ v₁ k - s₁ / 2 := fun k => min_le_left _ _
  have hlo₂ : ∀ k, lo k ≤ v₂ k - s₂ / 2 := fun k => min_le_right _ _
  have hhi₁ : ∀ k, v₁ k + s₁ / 2 ≤ hi k := fun k => le_max_left _ _
  have hhi₂ : ∀ k, v₂ k + s₂ / 2 ≤ hi k := fun k => le_max_right _ _
  have hloL : ∀ k, -L / 2 < lo k := fun k =>
    lt_min (by linarith [(h₁ k).1]) (by linarith [(h₂ k).1])
  have hhiL : ∀ k, hi k < L / 2 := fun k =>
    max_lt (by linarith [(h₁ k).2]) (by linarith [(h₂ k).2])
  have hS : 0 < S := by linarith [hlo₁ j, hhi₁ j]
  have hSL : S < L := by linarith [hloL j, hhiL j]
  have hw : ∀ k, ∃ x, hi k - S / 2 ≤ x ∧ x ≤ lo k + S / 2 ∧ -(L / 2 - S / 2) < x ∧
      x < L / 2 - S / 2 := fun k =>
    exists_clamp (by linarith) (by linarith [hj k]) (by linarith [hhiL k]) (by linarith [hloL k])
  choose wc hwc using hw
  let w : R3 := WithLp.toLp 2 wc
  have hwk : ∀ k, w k = wc k := fun k => rfl
  have hwj : w j - S / 2 = lo j ∧ w j + S / 2 = hi j := by
    rw [hwk]; constructor <;> linarith [(hwc j).1, (hwc j).2.1]
  refine ⟨S, w, j, ?_⟩
  have hK : IsInnerCube L S w := fun k => by
    rw [hwk]; constructor <;> linarith [(hwc k).2.2.1, (hwc k).2.2.2]
  have hc₁ : ∀ k, w k - S / 2 ≤ v₁ k - s₁ / 2 ∧ v₁ k + s₁ / 2 ≤ w k + S / 2 := fun k => by
    rw [hwk]; constructor <;> linarith [(hwc k).1, (hwc k).2.1, hlo₁ k, hhi₁ k]
  have hc₂ : ∀ k, w k - S / 2 ≤ v₂ k - s₂ / 2 ∧ v₂ k + s₂ / 2 ≤ w k + S / 2 := fun k => by
    rw [hwk]; constructor <;> linarith [(hwc k).1, (hwc k).2.1, hlo₂ k, hhi₂ k]
  -- In direction `j` the two cubes do not have the same range.
  have hdiff : v₁ j + s₁ / 2 ≠ v₂ j + s₂ / 2 ∨ v₁ j - s₁ / 2 ≠ v₂ j - s₂ / 2 := by
    by_contra hc
    push Not at hc
    obtain ⟨ht, hb⟩ := hc
    have hs : s₁ = s₂ := by linarith
    have hSs : S = s₁ := by
      have : hi j = v₁ j + s₁ / 2 := by simp only [hi, ht, max_self]
      have : lo j = v₁ j - s₁ / 2 := by simp only [lo, hb, min_self]
      linarith
    refine hne ⟨hs, ?_⟩
    ext k
    have hk := hj k
    have e1 := hlo₁ k; have e2 := hlo₂ k; have e3 := hhi₁ k; have e4 := hhi₂ k
    subst hs
    linarith
  rcases hdiff with ht | hb
  · rcases lt_or_gt_of_ne ht with h | h
    · refine ⟨true, hS, hK, hc₁, hc₂, Or.inr ⟨?_, ?_⟩⟩
      · simp only [ite_true]
        have : hi j = v₂ j + s₂ / 2 := max_eq_right h.le
        linarith [hwj.2]
      · simp only [ite_true]
        have : hi j = v₂ j + s₂ / 2 := max_eq_right h.le
        linarith [hwj.2]
    · refine ⟨true, hS, hK, hc₁, hc₂, Or.inl ⟨?_, ?_⟩⟩
      · simp only [ite_true]
        have : hi j = v₁ j + s₁ / 2 := max_eq_left h.le
        linarith [hwj.2]
      · simp only [ite_true]
        have : hi j = v₁ j + s₁ / 2 := max_eq_left h.le
        linarith [hwj.2]
  · rcases lt_or_gt_of_ne hb with h | h
    · refine ⟨false, hS, hK, hc₁, hc₂, Or.inl ⟨?_, ?_⟩⟩
      · simp only [Bool.false_eq_true, ite_false]
        have : lo j = v₁ j - s₁ / 2 := min_eq_left h.le
        linarith [hwj.1]
      · simp only [Bool.false_eq_true, ite_false]
        have : lo j = v₁ j - s₁ / 2 := min_eq_left h.le
        linarith [hwj.1]
    · refine ⟨false, hS, hK, hc₁, hc₂, Or.inr ⟨?_, ?_⟩⟩
      · simp only [Bool.false_eq_true, ite_false]
        have : lo j = v₂ j - s₂ / 2 := min_eq_right h.le
        linarith [hwj.1]
      · simp only [Bool.false_eq_true, ite_false]
        have : lo j = v₂ j - s₂ / 2 := min_eq_right h.le
        linarith [hwj.1]

theorem shBox_subset_of_coords {s S : ℝ} {v w : R3}
    (h : ∀ k, w k - S / 2 ≤ v k - s / 2 ∧ v k + s / 2 ≤ w k + S / 2) :
    shBox s v ⊆ shBox S w := fun x hx => by
  rw [mem_shBox] at hx ⊢
  exact fun k => ⟨by linarith [(hx k).1, (h k).1], by linarith [(hx k).2, (h k).2]⟩

variable {L c_min C_max : ℝ}

/-- **The flush-face contradiction.** Let the first inner cube of the first conductivity touch the
face `(j, top)` of a cube `w + Q_S ⊂ Q_L` that contains both first cubes, while the first cube
of the second conductivity (if any) stays strictly inside on that side. Then equal forms force
the first two values of the first conductivity to agree. -/
theorem flush_face_value_eq (hL : 0 < L) (hc_min : 0 < c_min) {n m : ℕ} {a b ℓ ℓ' : ℕ → ℝ}
    {c c' : ℕ → R3} (hd₁ : IsOffCubeData L c_min C_max (n + 1) a ℓ c)
    (hd₂ : IsOffCubeData L c_min C_max m b ℓ' c') (hab : a 0 = b 0) {S : ℝ} {w : R3}
    (hS : 0 < S) (hK : IsInnerCube L S w)
    (hsub₁ : ∀ k, w k - S / 2 ≤ c 1 k - ℓ 1 / 2 ∧ c 1 k + ℓ 1 / 2 ≤ w k + S / 2)
    (hsub₂ : m = 0 ∨ ∀ k, w k - S / 2 ≤ c' 1 k - ℓ' 1 / 2 ∧ c' 1 k + ℓ' 1 / 2 ≤ w k + S / 2)
    (j : Fin 3) (top : Bool)
    (hflush : if top then c 1 j + ℓ 1 / 2 = w j + S / 2 else c 1 j - ℓ 1 / 2 = w j - S / 2)
    (hstrict : m = 0 ∨
      if top then c' 1 j + ℓ' 1 / 2 < w j + S / 2 else w j - S / 2 < c' 1 j - ℓ' 1 / 2)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L)) :
    a 1 = a 0 := by
  have hs₁ : 0 < ℓ 1 := hd₁.pos 1 (by omega)
  have ha0 : a 0 ≠ 0 := by linarith [(hd₁.bounds 0 (Nat.zero_le _)).1]
  -- Peel to `w + Q_S`.
  have hoff₁ : ∀ x, x ∉ shBox S w → offCond (n + 1) a ℓ c x = a 0 := fun x hx =>
    offCond_eq_of_notMem_box (Or.inr (shBox_subset_of_coords hsub₁)) hx
  have hoff₂ : ∀ x, x ∉ shBox S w → offCond m b ℓ' c' x = a 0 := fun x hx => by
    rw [hab]
    refine offCond_eq_of_notMem_box ?_ hx
    rcases hsub₂ with h | h
    · exact Or.inl h
    · exact Or.inr (shBox_subset_of_coords h)
  have hpeel := offcentre_layer_peeling_dtn_reduction_3D_H1 hL hS hK hc_min ha0
    (hd₁.elliptic L) (hd₂.elliptic L)
    (Eventually.of_forall fun x hx => by unfold isoMat3; rw [hoff₁ x hx])
    (Eventually.of_forall fun x hx => by unfold isoMat3; rw [hoff₂ x hx]) hdtn
  -- The face point.
  let q : R3 := WithLp.toLp 2 fun k => if k = j then (if top then S / 2 else -S / 2)
    else c 1 k - w k
  have hqj : q j = if top then S / 2 else -S / 2 := by simp [q]
  have hqk : ∀ k, k ≠ j → |q k| < S / 2 := fun k hk => by
    simp only [q, hk, ite_false]
    rw [abs_lt]; constructor <;> linarith [(hsub₁ k).1, (hsub₁ k).2]
  -- A radius below every gap.
  obtain ⟨g₁, hg₁, hgap₁⟩ : ∃ g : ℝ, 0 < g ∧ ∀ y : R3, (if top then w j + S / 2 - g < y j
      else y j < w j - S / 2 + g) → n = 0 ∨ y ∉ shBox (ℓ 2) (c 2) := by
    rcases n with _ | n
    · exact ⟨1, one_pos, fun _ _ => Or.inl rfl⟩
    · have hi := hd₁.inner 1 (by omega) j
      simp only [PiLp.sub_apply] at hi
      cases top
      · refine ⟨c 2 j - ℓ 2 / 2 - (c 1 j - ℓ 1 / 2), by linarith [hi.1], fun y hy => Or.inr ?_⟩
        simp only [Bool.false_eq_true, ite_false] at hy hflush
        intro hyb; have := (mem_shBox.1 hyb j).1; linarith
      · refine ⟨c 1 j + ℓ 1 / 2 - (c 2 j + ℓ 2 / 2), by linarith [hi.2], fun y hy => Or.inr ?_⟩
        simp only [ite_true] at hy hflush
        intro hyb; have := (mem_shBox.1 hyb j).2; linarith
  obtain ⟨g₂, hg₂, hgap₂⟩ : ∃ g : ℝ, 0 < g ∧ ∀ y : R3, (if top then w j + S / 2 - g < y j
      else y j < w j - S / 2 + g) → m = 0 ∨ y ∉ shBox (ℓ' 1) (c' 1) := by
    rcases hstrict with h | h
    · exact ⟨1, one_pos, fun _ _ => Or.inl h⟩
    · cases top
      · simp only [Bool.false_eq_true, ite_false] at h
        refine ⟨c' 1 j - ℓ' 1 / 2 - (w j - S / 2), by linarith, fun y hy => Or.inr ?_⟩
        simp only [Bool.false_eq_true, ite_false] at hy
        intro hyb; have := (mem_shBox.1 hyb j).1; linarith
      · simp only [ite_true] at h
        refine ⟨w j + S / 2 - (c' 1 j + ℓ' 1 / 2), by linarith, fun y hy => Or.inr ?_⟩
        simp only [ite_true] at hy
        intro hyb; have := (mem_shBox.1 hyb j).2; linarith
  set δ := min (ℓ 1 / 2) (min g₁ g₂) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (lt_min hg₁ hg₂)
  have hδ1 : δ ≤ ℓ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ g₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ g₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hcoord : ∀ x : R3, ‖x - q‖ < δ → ∀ k, |x k - q k| < δ := fun x hx k => by
    have := (PiLp.norm_apply_le (x - q) k).trans_lt hx
    rwa [PiLp.sub_apply, Real.norm_eq_abs] at this
  -- The side condition puts `x + w` near the face, on the inside.
  have hnear : ∀ x : R3, ‖x - q‖ < δ → (if top then x j < S / 2 else -S / 2 < x j) →
      (if top then w j + S / 2 - δ < (x + w) j else (x + w) j < w j - S / 2 + δ) := by
    intro x hx _
    have h := abs_lt.mp (hcoord x hx j)
    rw [hqj] at h
    simp only [PiLp.add_apply]
    cases top <;> simp at h ⊢ <;> linarith [h.1, h.2]
  have h₁ : ∀ x : R3, ‖x - q‖ < δ → (if top then x j < S / 2 else -S / 2 < x j) →
      offCond (n + 1) a ℓ c (x + w) = a 1 := by
    intro x hx hside
    have hmem : x + w ∈ shBox (ℓ 1) (c 1) := by
      rw [mem_shBox]
      intro k
      simp only [PiLp.add_apply]
      by_cases hk : k = j
      · subst hk
        have h := abs_lt.mp (hcoord x hx k)
        rw [hqj] at h
        cases top <;> simp at h hside hflush <;> constructor <;> linarith [h.1, h.2]
      · have h := abs_lt.mp (hcoord x hx k)
        simp only [q, hk, ite_false] at h
        constructor <;> linarith [h.1, h.2]
    rw [offCond_succ_of_mem hmem]
    have hn := hnear x hx hside
    rcases hgap₁ (x + w) (by cases top <;> simp at hn ⊢ <;> linarith) with h0 | h0
    · subst h0; rfl
    · rcases n with _ | n
      · rfl
      · exact offCond_succ_of_notMem h0
  have h₂ : ∀ x : R3, ‖x - q‖ < δ → (if top then x j < S / 2 else -S / 2 < x j) →
      offCond m b ℓ' c' (x + w) = a 0 := by
    intro x hx hside
    have hn := hnear x hx hside
    rw [hab]
    rcases hgap₂ (x + w) (by cases top <;> simp at hn ⊢ <;> linarith) with h0 | h0
    · subst h0; rfl
    · rcases m with _ | m
      · rfl
      · exact offCond_succ_of_notMem h0
  exact face_bdry_value_determination hS hc_min
    (γ₁ := fun y => offCond (n + 1) a ℓ c (y + w)) (γ₂ := fun y => offCond m b ℓ' c' (y + w))
    (hK.elliptic (hd₁.elliptic L)) (hK.elliptic (hd₂.elliptic L)) (hd₁.bounds 1 (by omega))
    (hd₁.bounds 0 (Nat.zero_le _)) j top hqj hqk hδ h₁ h₂ hpeel

/-- **Equal forms force equal first cubes** for reduced data with at least one inner cube each. -/
theorem off_first_cube_eq (hL : 0 < L) (hc_min : 0 < c_min) {n m : ℕ} {a b ℓ ℓ' : ℕ → ℝ}
    {c c' : ℕ → R3} (hd₁ : IsOffCubeData L c_min C_max (n + 1) a ℓ c)
    (hd₂ : IsOffCubeData L c_min C_max (m + 1) b ℓ' c') (r₁ : a 0 ≠ a 1) (r₂ : b 0 ≠ b 1)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L)) :
    ℓ 1 = ℓ' 1 ∧ c 1 = c' 1 := by
  have hab := off_bdry_value_eq hL hc_min hd₁ hd₂ hdtn
  by_contra hne
  obtain ⟨S, w, j, top, hS, hK, hc₁, hc₂, hcase⟩ := exists_flush_cube (hd₁.pos 1 (by omega))
    (hd₂.pos 1 (by omega)) hd₁.first hd₂.first hne
  rcases hcase with ⟨hf, hs⟩ | ⟨hf, hs⟩
  · exact r₁ (flush_face_value_eq hL hc_min hd₁ hd₂ hab hS hK hc₁ (Or.inr hc₂) j top hf
      (Or.inr hs) hdtn).symm
  · exact r₂ (flush_face_value_eq hL hc_min hd₂ hd₁ hab.symm hS hK hc₂ (Or.inr hc₁) j top hf
      (Or.inr hs) (UnknownInterfaceLayeredCalderon3D.hasEqualWeakH1MeasurableAnisoDtN_symm
        hdtn)).symm

/-- A reduced conductivity with an inner cube never has the form of a constant. -/
theorem off_layer_vs_const (hL : 0 < L) (hc_min : 0 < c_min) {n : ℕ} {a b ℓ ℓ' : ℕ → ℝ}
    {c c' : ℕ → R3} (hd₁ : IsOffCubeData L c_min C_max (n + 1) a ℓ c)
    (hd₂ : IsOffCubeData L c_min C_max 0 b ℓ' c') (r₁ : a 0 ≠ a 1)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L)) :
    False := by
  have hab := off_bdry_value_eq hL hc_min hd₁ hd₂ hdtn
  have hs := hd₁.pos 1 (by omega)
  refine r₁ (flush_face_value_eq hL hc_min hd₁ hd₂ hab hs hd₁.first
    (fun k => ⟨le_rfl, le_rfl⟩) (Or.inl rfl) 2 false (by simp) (Or.inl rfl) hdtn).symm

end FirstCube

/-! ## Induction on the number of interfaces -/

section Induction

open UnknownInterfaceLayeredCalderon3D (IsReducedLayering hasEqualWeakH1MeasurableAnisoDtN_symm)

/-- All parameters agree. -/
def OffIdent (n m : ℕ) (a b ℓ ℓ' : ℕ → ℝ) (c c' : ℕ → R3) : Prop :=
  n = m ∧ ∀ k ≤ n, a k = b k ∧ ℓ k = ℓ' k ∧ c k = c' k

theorem offIdent_symm {n m : ℕ} {a b ℓ ℓ' : ℕ → ℝ} {c c' : ℕ → R3}
    (h : OffIdent m n b a ℓ' ℓ c' c) : OffIdent n m a b ℓ ℓ' c c' := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, fun k hk => ⟨(h k hk).1.symm, (h k hk).2.1.symm, (h k hk).2.2.symm⟩⟩

variable (c_min C_max : ℝ)

/-- The theorem for at most `N` interfaces in total. -/
def OffIdentUpTo (hc_min : 0 < c_min) (N : ℕ) : Prop :=
  ∀ {L : ℝ} (hL : 0 < L) {n m : ℕ} {a b ℓ ℓ' : ℕ → ℝ} {c c' : ℕ → R3}
    (hd₁ : IsOffCubeData L c_min C_max n a ℓ c) (hd₂ : IsOffCubeData L c_min C_max m b ℓ' c'),
    n + m ≤ N → IsReducedLayering n a → IsReducedLayering m b →
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L) →
    OffIdent n m a b ℓ ℓ' c c'

variable {c_min C_max} {hc_min : 0 < c_min}

theorem offIdent_zero_zero {L : ℝ} (hL : 0 < L) {a b ℓ ℓ' : ℕ → ℝ} {c c' : ℕ → R3}
    (hd₁ : IsOffCubeData L c_min C_max 0 a ℓ c) (hd₂ : IsOffCubeData L c_min C_max 0 b ℓ' c')
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L)) :
    OffIdent 0 0 a b ℓ ℓ' c c' := by
  have hab := off_bdry_value_eq hL hc_min hd₁ hd₂ hdtn
  refine ⟨rfl, fun k hk => ?_⟩
  obtain rfl : k = 0 := by omega
  exact ⟨hab, hd₁.side_zero.trans hd₂.side_zero.symm, hd₁.centre_zero.trans hd₂.centre_zero.symm⟩

/-- **Induction step**: equal first cubes, peel to it and recentre. -/
theorem offIdent_step {N : ℕ} (ih : OffIdentUpTo c_min C_max hc_min N) {L : ℝ} (hL : 0 < L)
    {n m : ℕ} {a b ℓ ℓ' : ℕ → ℝ} {c c' : ℕ → R3}
    (hd₁ : IsOffCubeData L c_min C_max (n + 1) a ℓ c)
    (hd₂ : IsOffCubeData L c_min C_max (m + 1) b ℓ' c') (hN : n + 1 + (m + 1) ≤ N + 1)
    (ra : IsReducedLayering (n + 1) a) (rb : IsReducedLayering (m + 1) b)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L)) :
    OffIdent (n + 1) (m + 1) a b ℓ ℓ' c c' := by
  have hab := off_bdry_value_eq hL hc_min hd₁ hd₂ hdtn
  obtain ⟨h1, h2⟩ := off_first_cube_eq hL hc_min hd₁ hd₂ (ra 0 (by omega)) (rb 0 (by omega)) hdtn
  have hv := hd₁.first
  have hpos : 0 < ℓ 1 := hd₁.pos 1 (by omega)
  have ha0 : a 0 ≠ 0 := by linarith [(hd₁.bounds 0 (Nat.zero_le _)).1]
  have hoff₁ : ∀ x, x ∉ shBox (ℓ 1) (c 1) → offCond (n + 1) a ℓ c x = a 0 :=
    fun x hx => offCond_succ_of_notMem hx
  have hoff₂ : ∀ x, x ∉ shBox (ℓ 1) (c 1) → offCond (m + 1) b ℓ' c' x = a 0 :=
    fun x hx => by rw [hab]; exact offCond_succ_of_notMem (by rwa [← h1, ← h2])
  have hpeel := offcentre_layer_peeling_dtn_reduction_3D_H1 hL hpos hv hc_min ha0
    (hd₁.elliptic L) (hd₂.elliptic L)
    (Eventually.of_forall fun x hx => by unfold isoMat3; rw [hoff₁ x hx])
    (Eventually.of_forall fun x hx => by unfold isoMat3; rw [hoff₂ x hx]) hdtn
  have hd₁' := hd₁.shift
  have hd₂' := hd₂.shift
  rw [← h1, ← h2] at hd₂'
  have hae₁ : (fun y => isoMat3 (offCond (n + 1) a ℓ c) (y + c 1)) =ᵐ[μBox3 (ℓ 1)]
      isoMat3 (offCond n (fun k => a (k + 1)) (fun k => ℓ (k + 1)) fun k => c (k + 1) - c 1) := by
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 (ℓ 1))] with y hy
    unfold isoMat3; rw [offCond_shift_of_mem hy]
  have hae₂ : (fun y => isoMat3 (offCond (m + 1) b ℓ' c') (y + c 1)) =ᵐ[μBox3 (ℓ 1)]
      isoMat3 (offCond m (fun k => b (k + 1)) (fun k => ℓ' (k + 1))
        fun k => c' (k + 1) - c 1) := by
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 (ℓ 1))] with y hy
    have hy' : y ∈ boxSetND b3 (ℓ' 1) := h1 ▸ hy
    unfold isoMat3; rw [h2, offCond_shift_of_mem hy']
  have r := ih hpos hd₁' hd₂' (by omega) ra.shift rb.shift
    (hasEqualWeakH1MeasurableAnisoDtN_congr_ae hpos hc_min _ _ _ _ hae₁ hae₂ hpeel)
  obtain ⟨hnm, hr⟩ := r
  refine ⟨by omega, fun k hk => ?_⟩
  rcases k with _ | k
  · exact ⟨hab, hd₁.side_zero.trans hd₂.side_zero.symm, hd₁.centre_zero.trans hd₂.centre_zero.symm⟩
  · obtain ⟨e1, e2, e3⟩ := hr k (by omega)
    exact ⟨e1, e2, sub_left_injective e3⟩

theorem offIdentUpTo_all (N : ℕ) : OffIdentUpTo c_min C_max hc_min N := by
  induction N with
  | zero =>
    intro L hL n m a b ℓ ℓ' c c' hd₁ hd₂ hN _ _ hdtn
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    exact offIdent_zero_zero hL hd₁ hd₂ hdtn
  | succ N ih =>
    intro L hL n m a b ℓ ℓ' c c' hd₁ hd₂ hN ra rb hdtn
    rcases n with _ | n <;> rcases m with _ | m
    · exact offIdent_zero_zero hL hd₁ hd₂ hdtn
    · exact (off_layer_vs_const hL hc_min hd₂ hd₁ (rb 0 (by omega))
        (hasEqualWeakH1MeasurableAnisoDtN_symm hdtn)).elim
    · exact (off_layer_vs_const hL hc_min hd₁ hd₂ (ra 0 (by omega)) hdtn).elim
    · exact offIdent_step ih hL hd₁ hd₂ hN ra rb hdtn

end Induction

/-! ## Main theorem -/

open UnknownInterfaceLayeredCalderon3D (IsReducedLayering hasEqualWeakH1MeasurableAnisoDtN_symm)

/-- **Layered 3D Calderón uniqueness with unknown off-centre layers.** Let
`γ₁ = offCond n a ℓ c` and `γ₂ = offCond m b ℓ' c'` be piecewise constant on nested cubes
`c k + Q_{ℓ k}` inside the measurement cube `Q_L`, each with closure in the open interior of the one
before, with values in `[c_min, C_max]` and adjacent values different (`IsReducedLayering`). The
numbers of layers, the sizes, the centres and the values are unknown and unrelated. If the weak
`H¹(Q_L)` Dirichlet-to-Neumann forms agree, then `n = m` and every value, size and centre agrees;
in particular `γ₁ = γ₂`. -/
theorem offcentre_nested_cube_calderon_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {n m : ℕ} {a b ℓ ℓ' : ℕ → ℝ} {c c' : ℕ → R3}
    (hd₁ : IsOffCubeData L c_min C_max n a ℓ c) (hd₂ : IsOffCubeData L c_min C_max m b ℓ' c')
    (ra : IsReducedLayering n a) (rb : IsReducedLayering m b)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L)) :
    n = m ∧ (∀ k ≤ n, a k = b k ∧ ℓ k = ℓ' k ∧ c k = c' k) ∧
      offCond n a ℓ c = offCond m b ℓ' c' := by
  obtain ⟨rfl, h⟩ := offIdentUpTo_all (hc_min := hc_min) (n + m) hL hd₁ hd₂ le_rfl ra rb hdtn
  exact ⟨rfl, h, offCond_congr (fun k hk => (h k hk).1) (fun k hk _ => (h k hk).2.1)
    (fun k hk _ => (h k hk).2.2)⟩

/-! ## Witnesses -/

section Witness

/-- Sides `L, L/2`. -/
noncomputable def halfSide (L : ℝ) (k : ℕ) : ℝ := if k = 0 then L else L / 2

/-- Centres `0, v`. -/
noncomputable def oneCentre (v : R3) (k : ℕ) : R3 := if k = 0 then 0 else v

/-- Values `1` outside and `2` inside. -/
noncomputable def oneTwoVal (k : ℕ) : ℝ := if k = 0 then 1 else 2

/-- The centre `(t, 0, 0)`. -/
noncomputable def xCentre (t : ℝ) : R3 := EuclideanSpace.single 0 t

theorem isOffCubeData_witness {L t : ℝ} (hL : 0 < L) (ht : |t| < L / 4) {v : ℕ → ℝ}
    (hv : ∀ k ≤ 1, 1 ≤ v k ∧ v k ≤ 2) :
    IsOffCubeData L 1 2 1 v (halfSide L) (oneCentre (xCentre t)) where
  side_zero := by simp [halfSide]
  centre_zero := by simp [oneCentre]
  pos k hk := by
    rcases k with _ | k
    · simpa [halfSide] using hL
    · simp only [halfSide, Nat.add_one_ne_zero, ↓reduceIte]; positivity
  inner k hk i := by
    obtain rfl : k = 0 := by omega
    have hti := abs_lt.mp ht
    fin_cases i <;> simp [oneCentre, halfSide, xCentre] <;> constructor <;> linarith
  bounds := hv

theorem abs_eighth_lt {L : ℝ} (hL : 0 < L) : |L / 8| < L / 4 := by
  rw [abs_of_pos (by positivity)]; linarith

theorem abs_neg_eighth_lt {L : ℝ} (hL : 0 < L) : |-(L / 8)| < L / 4 := by
  rw [abs_neg]; exact abs_eighth_lt hL

theorem oneTwoVal_bounds : ∀ k ≤ 1, 1 ≤ oneTwoVal k ∧ oneTwoVal k ≤ 2 := fun k _ => by
  unfold oneTwoVal; split_ifs <;> norm_num

theorem constOne_bounds : ∀ k ≤ 1, (1 : ℝ) ≤ (fun _ : ℕ => (1 : ℝ)) k ∧
    (fun _ : ℕ => (1 : ℝ)) k ≤ 2 := fun _ _ => by norm_num

/-- **Partially overlapping cubes are told apart.** Values `1, 2`, with the inner cube of side
`L/2` centred at `(L/8, 0, 0)` or at `(-L/8, 0, 0)`. The two inner cubes overlap and neither
contains the other, and the Dirichlet-to-Neumann forms differ. -/
theorem overlapping_centres_detected_witness {L : ℝ} (hL : 0 < L) :
    ¬ HasEqualWeakH1MeasurableAnisoDtN hL one_pos
      ((isOffCubeData_witness (t := L / 8) hL (abs_eighth_lt hL)
        oneTwoVal_bounds).elliptic L)
      ((isOffCubeData_witness (t := -(L / 8)) hL (abs_neg_eighth_lt hL)
        oneTwoVal_bounds).elliptic L) := by
  intro hdtn
  have hred : IsReducedLayering 1 oneTwoVal := fun k hk => by
    obtain rfl : k = 0 := by omega
    norm_num [oneTwoVal]
  have h := ((offcentre_nested_cube_calderon_3D_H1 hL one_pos
    (isOffCubeData_witness hL (abs_eighth_lt hL) oneTwoVal_bounds)
    (isOffCubeData_witness hL (abs_neg_eighth_lt hL) oneTwoVal_bounds) hred hred hdtn).2.1 1
    le_rfl).2.2
  have h0 := congrArg (fun x : R3 => x 0) h
  simp [oneCentre, xCentre] at h0
  linarith

/-- **An interface between equal values is invisible.** With the value `1` on both layers, inner
cubes centred at `(L/8, 0, 0)` and `(-L/8, 0, 0)` give the same form although the centres differ, so
the reduced-form hypothesis is needed to identify the centres. -/
theorem invisible_offcentre_interface_witness {L : ℝ} (hL : 0 < L) :
    HasEqualWeakH1MeasurableAnisoDtN hL one_pos
      ((isOffCubeData_witness (t := L / 8) hL (abs_eighth_lt hL)
        constOne_bounds).elliptic L)
      ((isOffCubeData_witness (t := -(L / 8)) hL (abs_neg_eighth_lt hL)
        constOne_bounds).elliptic L) ∧
    oneCentre (xCentre (L / 8)) 1 ≠ oneCentre (xCentre (-(L / 8))) 1 := by
  have hone : ∀ (n : ℕ) (ℓ : ℕ → ℝ) (c : ℕ → R3), offCond n (fun _ => 1) ℓ c = fun _ => 1 := by
    intro n
    induction n with
    | zero => intro ℓ c; rfl
    | succ n ih =>
      intro ℓ c; funext x
      by_cases hx : x ∈ shBox (ℓ 1) (c 1)
      · rw [offCond_succ_of_mem hx, ih]
      · rw [offCond_succ_of_notMem hx]
  refine ⟨?_, fun h => ?_⟩
  · have hE := (isOffCubeData_witness (t := L / 8) hL (abs_eighth_lt hL)
      constOne_bounds).elliptic L
    exact hasEqualWeakH1MeasurableAnisoDtN_congr_ae hL one_pos hE hE _ _
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun x => by rw [hone, hone])
      (fun _ _ _ _ => rfl)
  · have h0 := congrArg (fun x : R3 => x 0) h
    simp [oneCentre, xCentre] at h0
    linarith

/-- **AH68V capstone.** Uniqueness with unknown off-centre layers, peeling through an off-centre
cube, boundary determination on any face, and the two witnesses. -/
theorem offcentre_layered_calderon_3D_capstone :
    type_of% @offcentre_nested_cube_calderon_3D_H1 ∧
    type_of% @offcentre_layer_peeling_dtn_reduction_3D_H1 ∧
    type_of% @face_bdry_value_determination ∧
    type_of% @overlapping_centres_detected_witness ∧
    type_of% @invisible_offcentre_interface_witness :=
  ⟨@offcentre_nested_cube_calderon_3D_H1, @offcentre_layer_peeling_dtn_reduction_3D_H1,
    @face_bdry_value_determination, @overlapping_centres_detected_witness,
    @invisible_offcentre_interface_witness⟩

end Witness

end MathlibExt.Analysis.Scattering.OffCentreLayeredCalderon3D
