/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DisjointSourceMeasPartialData3D

/-!
# Source and Receiver Patches on Any Face of the Cube, Known Collar (`AH90b`)

Follow-on to `AH90` (`DisjointSourceMeasPartialData3D`). The source rectangle `Γ_D` and the
receiver rectangle `Γ_N` may now sit on ANY of the six faces of `∂Q_L`, including two different
faces (for example the front face and the back face), and may be disjoint.

A rectangle on face `(j, σ)` is the image under the cube symmetry `faceIso j σ` of a front-face
rectangle `{L/2} × (a₁, b₁) × (a₂, b₂)`; `faceIso j σ` maps the front face `{x 0 = L/2}` onto
`{x j = L/2}` (`σ = true`) or `{x j = -L/2}` (`σ = false`), see `faceIso_apply_self`.

## Main results

* `VanishesOutsideFacePatch3D L j σ a₁ b₁ a₂ b₂ φ`: `φ ∘ faceIso j σ` vanishes on `∂Q_L` outside
  the front rectangle, i.e. `φ` vanishes on `∂Q_L` outside the transported rectangle on face
  `(j, σ)`. For `(j, σ) = (0, true)` this is `VanishesOutsidePatch3D` (`faceIso 0 true = id`).
* `weakAnisoDtNPairingMeas_eq_all_right_of_face_patch_known_collar`: the one-sided collar
  upgrade of `AH65` for a receiver patch on any face.
* `hasEqualWeakH1MeasurableAnisoDtN_of_two_face_patch_known_collar`: sources on a rectangle of
  face `(jD, σD)` and receivers on a rectangle of face `(jN, σN)` determine the full-boundary
  weak `H¹` DtN pairing, for measurable `L∞` tensors equal to `1` a.e. outside
  `closedBall 0 R` (`2 R < L`).
* Uniqueness corollaries (`C¹` isotropic via `AH60`, `L∞` monotone anisotropic via `AH64`) and a
  non-vacuity witness on every face.

## Method

No transport of the tensor or of the DtN pairing. For a fixed source, the difference
`w = u₁ - u₂ ∈ H¹₀(Q_L)` is pulled back through `faceIso j σ` (`pullbackH1Face`). The pulled-back
function is weakly harmonic (identity tensor) against test functions vanishing on a coordinate
half-space, and has zero flux on the FRONT rectangle, so `front_slab_vanish_of_patch_normal_zero`
and the six-slab propagation of `AH65` make it vanish on the whole collar
`{x ∈ Q_L | ∃ k, R < |x k|}`. The collar is invariant under the cube symmetries, so `w` vanishes
there too, and `AH65`'s cutoff step finishes.

## Honest scope

Same known ball collar as `AH65`/`AH70`/`AH88`/`AH90`; rectangles only (images of axis-parallel
front rectangles). Disjoint data with nothing known near the boundary stays open in 3D and is
not claimed. Non-ball collars and open-patch / tiny-disc forms belong to `AH88`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.DisjointPatchAnyFace3D

open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D
open MathlibExt.Analysis.Scattering.DisjointSourceMeasPartialData3D

/-! ## Section 1: Rectangles on any face -/

section FacePatch

/-- `faceIso j σ` sends the front face `{x 0 = L/2}` to the face `{x j = ± L/2}`:
its `j`-th coordinate is `± x 0`, with `+` exactly when `σ = true`. -/
theorem faceIso_apply_self (j : Fin 3) (σ : Bool) (x : R3) :
    faceIso j σ x j = (if !σ then (-1 : ℝ) else 1) * x 0 := by
  rw [faceIso_apply]
  simp [Equiv.swap_apply_right]

/-- `faceIso 0 true` is the identity. -/
theorem faceIso_zero_true_apply (x : R3) : faceIso 0 true x = x := by
  ext k
  rw [faceIso_apply]
  simp

/-- `φ` vanishes on `∂Q_L` outside the rectangle `faceIso j σ ({L/2} × (a₁, b₁) × (a₂, b₂))`
of face `(j, σ)`: stated as `φ ∘ faceIso j σ` vanishing outside the front rectangle. -/
def VanishesOutsideFacePatch3D (L : ℝ) (j : Fin 3) (σ : Bool) (a₁ b₁ a₂ b₂ : ℝ)
    (φ : R3 → ℝ) : Prop :=
  VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ (φ ∘ faceIso j σ)

/-- On the front face, `VanishesOutsideFacePatch3D` is `VanishesOutsidePatch3D`. -/
theorem vanishesOutsideFacePatch3D_front_iff (L a₁ b₁ a₂ b₂ : ℝ) (φ : R3 → ℝ) :
    VanishesOutsideFacePatch3D L 0 true a₁ b₁ a₂ b₂ φ ↔
      VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ := by
  have h : φ ∘ faceIso 0 true = φ := funext fun x => by
    simp only [Function.comp_apply, faceIso_zero_true_apply]
  unfold VanishesOutsideFacePatch3D
  rw [h]

/-- The collar `{x | ∃ k, R < |x k|}` written as six half-spaces. -/
theorem six_slabs_iff_exists_abs (R : ℝ) (x : R3) :
    (R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < -x 1 ∨ R < x 2 ∨ R < -x 2) ↔ ∃ k : Fin 3, R < |x k| := by
  constructor
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, lt_abs.mpr (Or.inl h)⟩
    · exact ⟨0, lt_abs.mpr (Or.inr h)⟩
    · exact ⟨1, lt_abs.mpr (Or.inl h)⟩
    · exact ⟨1, lt_abs.mpr (Or.inr h)⟩
    · exact ⟨2, lt_abs.mpr (Or.inl h)⟩
    · exact ⟨2, lt_abs.mpr (Or.inr h)⟩
  · rintro ⟨k, hk⟩
    fin_cases k <;> rcases lt_abs.mp hk with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- The collar is invariant under the cube symmetries. -/
theorem exists_abs_faceIso_symm_iff (R : ℝ) (j : Fin 3) (σ : Bool) (y : R3) :
    (∃ k : Fin 3, R < |(faceIso j σ).symm y k|) ↔ ∃ k : Fin 3, R < |y k| := by
  have habs : ∀ k : Fin 3, |(faceIso j σ).symm y k| = |y (Equiv.swap 0 j k)| := fun k => by
    rw [faceIso_symm_apply, abs_mul]
    split_ifs <;> simp
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨Equiv.swap 0 j k, by rwa [habs] at hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨Equiv.swap 0 j k, ?_⟩
    rwa [habs, Equiv.swap_apply_self]

end FacePatch

/-! ## Section 2: Collar propagation for a generic `H¹₀` function and pullbacks -/

section Propagation

/-- **Six-slab propagation (`AH65` Steps 2–3, for any `w`).** If `w ∈ H¹₀(Q_L)` is weakly
harmonic for the identity tensor against every `C²` test function vanishing on `∂Q_L` and on a
coordinate half-space `{s x j ≤ R}`, and `w` vanishes a.e. on the front slab `{R < x 0}`, then
`w` vanishes a.e. on the whole collar. -/
theorem collar_vanish_of_front_slab {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    {w : H1Box3 L} (hw_H10 : w ∈ H10Box3 L hL)
    (hharm_half : ∀ (i : Fin 3) (s : ℝ) (_hs : s = 1 ∨ s = -1)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, s * x i ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0)
    (hvan_front : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0) :
    ∀ᵐ x ∂(μBox3 L), (R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < -x 1 ∨ R < x 2 ∨ R < -x 2) →
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  have hR_lo : -L / 2 ≤ R := by linarith
  have hR_hi : R < L / 2 := by linarith
  -- Step 2: Generic face-propagation helper using `pullbackH1Face` +
  -- `front_slab_vanish_of_subbox_zero`!
  let R₁ : ℝ := (R + L / 2) / 2
  have hR₁_lt : R₁ < L / 2 := by dsimp only [R₁]; linarith
  have hface_harm : ∀ (j : Fin 3) (σ : Bool) (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, x 0 ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) (pullbackH1Face hL j σ w)
        (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 := fun j σ φ hφ hbdry hzero => by
    rw [(pullbackH1Face_props hL j σ hw_H10).2.2 φ (hφ.of_le (by norm_num))]
    let ψ : R3 → ℝ := φ ∘ (faceIso j σ).symm
    have hψ2 : ContDiff ℝ 2 ψ :=
      hφ.comp (faceIso j σ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    have hψ_bdry : VanishesBoxBdryR L ψ :=
      vanishesBoxBdryR_comp_faceIso_symm hL j σ hφ.continuous hbdry
    let s : ℝ := if !σ then -1 else 1
    have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
    have hψ_zero : ∀ y : R3, s * y j ≤ R → ψ y = 0 := fun y hy => by
      dsimp only [ψ]
      refine hzero ((faceIso j σ).symm y) ?_
      rw [faceIso_symm_apply]
      simpa [s, Equiv.swap_apply_left] using hy
    exact hharm_half j s hs ψ hψ2 hψ_bdry hψ_zero
  -- Helper: pull `w0 = 0` a.e. on `S_target` back to `pullbackH1Face j σ w = 0` a.e. on `Bbox`,
  -- then push forward `pullbackH1Face j σ w = 0` a.e. on `S_front` back to `w0 = 0` a.e. on
  -- `{x ∈ Q_L | R < sgn(σ) * x j}`!
  have hprop_face : ∀ (j : Fin 3) (σ : Bool)
      (a₁' b₁' a₂' b₂' : ℝ)
      (_ha₁' : -L / 2 ≤ a₁') (_h1' : a₁' < b₁') (_hb₁' : b₁' ≤ L / 2)
      (_ha₂' : -L / 2 ≤ a₂') (_h2' : a₂' < b₂') (_hb₂' : b₂' ≤ L / 2)
      (S_src : Set R3) (_hS_meas : MeasurableSet S_src)
      (_hS_sub : S_src ⊆ boxSetND b3 L)
      (_hvan_src : ∀ᵐ x ∂(volume.restrict S_src), (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0)
      (_hmap_sub : ∀ x : R3, x 0 ∈ Set.Ioo R₁ (L / 2) → x 1 ∈ Set.Ioo a₁' b₁' →
        x 2 ∈ Set.Ioo a₂' b₂' → faceIso j σ x ∈ S_src),
      ∀ᵐ x ∂(volume.restrict
          (boxSetND b3 L ∩ {x : R3 | R < (if !σ then (-1 : ℝ) else 1) * x j})),
        (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
    fun j σ a₁' b₁' a₂' b₂' ha₁' h1' hb₁' ha₂' h2' hb₂' S_src hS_meas hS_sub hvan_src hmap_sub => by
      let T := faceIso j σ
      let w' := pullbackH1Face hL j σ w
      let Bbox : Set R3 :=
        {x : R3 | x 0 ∈ Set.Ioo R₁ (L / 2) ∧ x 1 ∈ Set.Ioo a₁' b₁' ∧ x 2 ∈ Set.Ioo a₂' b₂'}
      have hBbox_sub : Bbox ⊆ boxSetND b3 L := fun x hx k => by
        rw [show ⟪b3 k, x⟫ = x k by simp [b3, EuclideanSpace.inner_single_left]]
        fin_cases k
        · exact ⟨lt_of_le_of_lt (by dsimp only [R₁]; linarith) hx.1.1, hx.1.2.le⟩
        · exact ⟨lt_of_le_of_lt ha₁' hx.2.1.1, le_trans hx.2.1.2.le hb₁'⟩
        · exact ⟨lt_of_le_of_lt ha₂' hx.2.2.1, le_trans hx.2.2.2.le hb₂'⟩
      have hBbox_pre : Bbox ⊆ T ⁻¹' S_src := fun x hx => hmap_sub x hx.1 hx.2.1 hx.2.2
      have hmp_vol : MeasurePreserving T volume volume := T.measurePreserving
      have hvol_B : ∀ᵐ x ∂(volume.restrict Bbox),
          (w'.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
        have hval_B := ae_mono (Measure.restrict_mono hBbox_sub le_rfl)
          (pullbackH1Face_props hL j σ hw_H10).2.1
        have hzero_comp : ∀ᵐ x ∂(volume.restrict (T ⁻¹' S_src)),
            (w.1 (T x) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
          have hmp_res : MeasurePreserving T
              (volume.restrict (T ⁻¹' S_src)) (volume.restrict S_src) :=
            hmp_vol.restrict_preimage hS_meas
          exact hmp_res.quasiMeasurePreserving.ae_eq_comp hvan_src
        have hzero_B := ae_mono (Measure.restrict_mono hBbox_pre le_rfl) hzero_comp
        filter_upwards [hval_B, hzero_B] with x hv hz
        rw [hv, hz]
      have hw'_front := front_slab_vanish_of_subbox_zero hL hR_lo hR_hi le_rfl hR₁_lt le_rfl
        ha₁' h1' hb₁' ha₂' h2' hb₂' (pullbackH1Face_props hL j σ hw_H10).1
        (hface_harm j σ) hvol_B
      -- Pull back from `S_front` via `T.symm` (maps `S_face` to `S_front`).
      let S_front : Set R3 := boxSetND b3 L ∩ {x : R3 | R < x 0}
      let S_face : Set R3 :=
        boxSetND b3 L ∩ {x : R3 | R < (if !σ then (-1 : ℝ) else 1) * x j}
      let openBox : Set R3 := {x : R3 | ∀ k : Fin 3, -L / 2 < x k ∧ x k < L / 2}
      have hSfront_meas : MeasurableSet S_front :=
        (measurableSet_boxSetND b3 L).inter
          (isOpen_lt continuous_const
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
      have hmp_symm : MeasurePreserving T.symm volume volume := T.symm.measurePreserving
      have hSf_sub : S_front ⊆ boxSetND b3 L := Set.inter_subset_left
      have hw'_eq : ∀ᵐ x ∂(volume.restrict S_front),
          (w.1 (T x) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
        have hv := ae_mono (Measure.restrict_mono hSf_sub le_rfl)
          (pullbackH1Face_props hL j σ hw_H10).2.1
        filter_upwards [hv, hw'_front] with x h1x h2x
        rw [← h1x, h2x]
      have hsymm_ae : ∀ᵐ y ∂(volume.restrict (T.symm ⁻¹' S_front)),
          (w.1 y : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
        have hmp_res := hmp_symm.restrict_preimage hSfront_meas
        filter_upwards [hmp_res.quasiMeasurePreserving.ae_eq_comp hw'_eq] with y hy
        simpa [T.apply_symm_apply] using hy
      -- `S_face \ (T.symm ⁻¹' S_front)` lies inside the measure-zero boundary `boxSetND \ openBox`!
      have hopen_sub : openBox ∩ {x : R3 | R < (if !σ then (-1 : ℝ) else 1) * x j} ⊆
          T.symm ⁻¹' S_front := by
        intro y ⟨hyo, hyr⟩
        refine ⟨fun k => ?_, ?_⟩
        · rw [show ⟪b3 k, T.symm y⟫ = T.symm y k by simp [b3, EuclideanSpace.inner_single_left],
            faceIso_symm_apply]
          have hpk := hyo (Equiv.swap 0 j k)
          split_ifs <;> exact ⟨by linarith [hpk.1, hpk.2], by linarith [hpk.1, hpk.2]⟩
        · change R < T.symm y 0
          rw [faceIso_symm_apply]
          simpa [Equiv.swap_apply_left] using hyr
      have hdiff_null : volume (S_face \ (T.symm ⁻¹' S_front)) = 0 := by
        have hsub_bdry : S_face \ (T.symm ⁻¹' S_front) ⊆
            ⋃ k : Fin 3, {x : R3 | x k = L / 2} := by
          intro y ⟨hyf, hyn⟩
          by_cases hyo : y ∈ openBox
          · exact absurd (hopen_sub ⟨hyo, hyf.2⟩) hyn
          · simp only [openBox, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at hyo
            obtain ⟨k, hk⟩ := hyo
            refine Set.mem_iUnion.mpr ⟨k, ?_⟩
            have hbk := hyf.1 k
            rw [show ⟪b3 k, y⟫ = y k by simp [b3, EuclideanSpace.inner_single_left]] at hbk
            rcases hk with hle | hge
            · exfalso; linarith [hbk.1]
            · exact le_antisymm hbk.2 hge
        refine measure_mono_null hsub_bdry (measure_iUnion_null fun k => ?_)
        have hfm : MeasurableSet {x : R3 | x k = L / 2} :=
          (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const).measurableSet
        have hpre : boxCoordEquiv b3 ⁻¹' {x : R3 | x k = L / 2} =
            Set.univ.pi (fun m : Fin 3 => if m = k then {L / 2} else Set.univ) := by
          ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
          have hvk : (boxCoordEquiv b3 v) k = v k := by
            have h := boxCoordEquiv_inner b3 v k
            rwa [show ⟪b3 k, boxCoordEquiv b3 v⟫ = (boxCoordEquiv b3 v) k by
              simp [b3, EuclideanSpace.inner_single_left]] at h
          rw [hvk]
          constructor
          · intro h m; by_cases hmk : m = k <;> simp [hmk, h]
          · intro h; simpa using h k
        rw [← (measurePreserving_boxCoordEquiv b3).measure_preimage hfm.nullMeasurableSet, hpre,
          volume_pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
      have hSface_meas : MeasurableSet S_face :=
        (measurableSet_boxSetND b3 L).inter
          (isOpen_lt continuous_const
            (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).measurableSet
      have hle_meas : volume.restrict S_face ≤ volume.restrict (T.symm ⁻¹' S_front) := by
        intro s
        have hsub : s ∩ S_face ⊆ (s ∩ (T.symm ⁻¹' S_front)) ∪ (S_face \ (T.symm ⁻¹' S_front)) := by
          intro x ⟨hxs, hxf⟩
          by_cases hxp : x ∈ T.symm ⁻¹' S_front
          · exact Or.inl ⟨hxs, hxp⟩
          · exact Or.inr ⟨hxf, hxp⟩
        rw [Measure.restrict_apply' hSface_meas,
          Measure.restrict_apply' (T.symm.continuous.measurable hSfront_meas)]
        calc volume (s ∩ S_face)
            ≤ volume ((s ∩ (T.symm ⁻¹' S_front)) ∪ (S_face \ (T.symm ⁻¹' S_front))) :=
              measure_mono hsub
          _ ≤ volume (s ∩ (T.symm ⁻¹' S_front)) + volume (S_face \ (T.symm ⁻¹' S_front)) :=
              measure_union_le _ _
          _ = volume (s ∩ (T.symm ⁻¹' S_front)) := by rw [hdiff_null, add_zero]
      exact ae_mono hle_meas hsymm_ae
  -- Step 3: Propagate to all 4 lateral slabs from the front slab, then to the back slab from
  -- the `+x₁` slab!
  have hface_box : ∀ (j : Fin 3) (σ : Bool) (x : R3),
      (∀ k : Fin 3, -L / 2 < x k ∧ x k < L / 2) → faceIso j σ x ∈ boxSetND b3 L :=
    fun j σ x hx k => by
      rw [show ⟪b3 k, faceIso j σ x⟫ = faceIso j σ x k by
        simp [b3, EuclideanSpace.inner_single_left], faceIso_apply]
      have hp := hx (Equiv.swap 0 j k)
      split_ifs <;> exact ⟨by linarith [hp.1, hp.2], by linarith [hp.1, hp.2]⟩
  have hopen_of_coords : ∀ (x : R3), (-L / 2 < x 0 ∧ x 0 < L / 2) →
      (-L / 2 < x 1 ∧ x 1 < L / 2) → (-L / 2 < x 2 ∧ x 2 < L / 2) →
      ∀ k : Fin 3, -L / 2 < x k ∧ x k < L / 2 := fun x h0 h1' h2' k => by
    fin_cases k
    · exact h0
    · exact h1'
    · exact h2'
  have hSfront_meas : MeasurableSet (boxSetND b3 L ∩ {x : R3 | R < x 0}) :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  have hvan_1_pos : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 1})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 1 true R (L / 2) (-L / 2) (L / 2) hR_lo hR_hi le_rfl le_rfl (by linarith)
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 1 true x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            ⟨by linarith [hx1.1], hx1.2⟩ hx2),
          by change R < faceIso 1 true x 0; rw [faceIso_apply]; simp [hx1.1]⟩)
    simpa using h
  have hvan_1_neg : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < -x 1})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 1 false R (L / 2) (-L / 2) (L / 2) hR_lo hR_hi le_rfl le_rfl (by linarith)
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 1 false x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            ⟨by linarith [hx1.1], hx1.2⟩ hx2),
          by change R < faceIso 1 false x 0; rw [faceIso_apply]; simp [hx1.1]⟩)
    simpa using h
  have hvan_2_pos : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 2})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 2 true (-L / 2) (L / 2) R (L / 2) le_rfl (by linarith) le_rfl hR_lo hR_hi
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 2 true x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            hx1 ⟨by linarith [hx2.1], hx2.2⟩),
          by change R < faceIso 2 true x 0; rw [faceIso_apply]; simp [hx2.1]⟩)
    simpa using h
  have hvan_2_neg : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < -x 2})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 2 false (-L / 2) (L / 2) R (L / 2) le_rfl (by linarith) le_rfl hR_lo hR_hi
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 2 false x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            hx1 ⟨by linarith [hx2.1], hx2.2⟩),
          by change R < faceIso 2 false x 0; rw [faceIso_apply]; simp [hx2.1]⟩)
    simpa using h
  have hS1pos_meas : MeasurableSet (boxSetND b3 L ∩ {x : R3 | R < x 1}) :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).measurableSet
  have hvan_0_neg : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < -x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 0 false R (L / 2) (-L / 2) (L / 2) hR_lo hR_hi le_rfl le_rfl (by linarith)
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 1}) hS1pos_meas Set.inter_subset_left hvan_1_pos
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 0 false x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            ⟨by linarith [hx1.1], hx1.2⟩ hx2),
          by change R < faceIso 0 false x 1; rw [faceIso_apply]; simp [hx1.1]⟩)
    simpa using h
  -- Combine all 6 slabs: `w0 = 0` a.e. on the ENTIRE collar `{x ∈ Q_L | ∃ k, R < |x k|}`!
  have hvan_collar : ∀ᵐ x ∂(μBox3 L),
      (R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < -x 1 ∨ R < x 2 ∨ R < -x 2) →
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have to_imp : ∀ {S : Set R3}, MeasurableSet S →
        (∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ S)), (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0) →
        ∀ᵐ x ∂(μBox3 L), x ∈ S → (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
      intro S hS hvan
      have heq : volume.restrict (boxSetND b3 L ∩ S) = (μBox3 L).restrict S := by
        rw [Set.inter_comm]; exact (Measure.restrict_restrict hS).symm
      rw [heq, ae_restrict_iff' hS] at hvan
      exact hvan
    have h0p := to_imp (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet hvan_front
    have h0n := to_imp (isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.neg)).measurableSet hvan_0_neg
    have h1p := to_imp (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).measurableSet hvan_1_pos
    have h1n := to_imp (isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.neg)).measurableSet hvan_1_neg
    have h2p := to_imp (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).measurableSet hvan_2_pos
    have h2n := to_imp (isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.neg)).measurableSet hvan_2_neg
    filter_upwards [h0p, h0n, h1p, h1n, h2p, h2n] with x f0p f0n f1p f1n f2p f2n hor
    rcases hor with h | h | h | h | h | h
    · exact f0p h
    · exact f0n h
    · exact f1p h
    · exact f1n h
    · exact f2p h
    · exact f2n h
  exact hvan_collar

/-- Half-space harmonicity passes to the pullback through a cube symmetry. -/
theorem pullback_halfspace_harm {L R : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hharm_half : ∀ (i : Fin 3) (s : ℝ) (_hs : s = 1 ∨ s = -1)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, s * x i ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0) :
    ∀ (i : Fin 3) (s : ℝ) (_hs : s = 1 ∨ s = -1)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, s * x i ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) (pullbackH1Face hL j σ w)
        (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 := by
  intro k s hs φ hφ hbdry hzero
  rw [(pullbackH1Face_props hL j σ hw).2.2 φ (hφ.of_le (by norm_num))]
  have hψ2 : ContDiff ℝ 2 (φ ∘ (faceIso j σ).symm) :=
    hφ.comp (faceIso j σ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hψ_bdry : VanishesBoxBdryR L (φ ∘ (faceIso j σ).symm) :=
    vanishesBoxBdryR_comp_faceIso_symm hL j σ hφ.continuous hbdry
  have hc : s * (if k = 0 ∧ !σ then (-1 : ℝ) else 1) = 1 ∨
      s * (if k = 0 ∧ !σ then (-1 : ℝ) else 1) = -1 := by
    rcases hs with rfl | rfl <;> split_ifs <;> norm_num
  have hψ_zero : ∀ y : R3,
      (s * (if k = 0 ∧ !σ then (-1 : ℝ) else 1)) * y (Equiv.swap 0 j k) ≤ R →
      (φ ∘ (faceIso j σ).symm) y = 0 := fun y hy => by
    refine hzero ((faceIso j σ).symm y) ?_
    rw [faceIso_symm_apply, ← mul_assoc]
    exact hy
  exact hharm_half (Equiv.swap 0 j k) _ hc _ hψ2 hψ_bdry hψ_zero

/-- Collar vanishing of the pullback through a cube symmetry gives collar vanishing of `w`. -/
theorem collar_vanish_of_pullback {L R : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hcol : ∀ᵐ x ∂(μBox3 L), (∃ k : Fin 3, R < |x k|) →
      ((pullbackH1Face hL j σ w).1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0) :
    ∀ᵐ y ∂(μBox3 L), (∃ k : Fin 3, R < |y k|) →
      (w.1 y : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  have h2 : ∀ᵐ x ∂(μBox3 L), (∃ k : Fin 3, R < |x k|) →
      (w.1 (faceIso j σ x) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    filter_upwards [hcol, (pullbackH1Face_props hL j σ hw).2.1] with x hx hv hc
    rw [← hv]
    exact hx hc
  have hmp : MeasurePreserving (faceIso j σ).toHomeomorph.toMeasurableEquiv
      (μBox3 L) (μBox3 L) := measurePreserving_faceIso j σ
  have hmps := hmp.symm
  filter_upwards [hmps.quasiMeasurePreserving.ae h2] with y hy hc
  have hcy : ∃ k : Fin 3, R < |(faceIso j σ).symm y k| :=
    (exists_abs_faceIso_symm_iff R j σ y).mpr hc
  have := hy hcy
  have hTy : faceIso j σ ((faceIso j σ).symm y) = y := (faceIso j σ).apply_symm_apply y
  simpa [hTy] using this

end Propagation

/-! ## Section 3: One-sided upgrade from a receiver rectangle on any face -/

section FaceUpgrade

/-- **One-sided collar upgrade from a receiver rectangle on face `(j, σ)`.** Fix `g ∈ C²(ℝ³)` and
measurable `L∞` tensors `A₁, A₂` equal to `1` a.e. outside `closedBall 0 R` (`0 ≤ R`, `2 R < L`).
If `⟨Λ_{A₁} g, φ⟩ = ⟨Λ_{A₂} g, φ⟩` for every `C²` receiver `φ` vanishing on `∂Q_L` outside the
rectangle `faceIso j σ ({L/2} × (a₁, b₁) × (a₂, b₂))`, then the pairings agree for EVERY
`h ∈ C²(ℝ³)`. -/
theorem weakAnisoDtNPairingMeas_eq_all_right_of_face_patch_known_collar
    {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    (j : Fin 3) (σ : Bool)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hpatch_eq : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesOutsideFacePatch3D L j σ a₁ b₁ a₂ b₂ φ →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL φ (hφ.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL φ (hφ.of_le (by norm_num)))) :
    ∀ (h : R3 → ℝ) (hh : ContDiff ℝ 2 h),
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  let eg : H1Box3 L := embH1 L hL g hg1
  let u₁ : H1Box3 L := weakAnisoDirichletLiftMeas hL hc_min hE₁ eg
  let u₂ : H1Box3 L := weakAnisoDirichletLiftMeas hL hc_min hE₂ eg
  let w : H1Box3 L := u₁ - u₂
  have hw_H10 : w ∈ H10Box3 L hL := by
    have h1_mem := weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ eg
    have h2_mem := weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₂ eg
    have hsub := (H10Box3 L hL).sub_mem h1_mem h2_mem
    have heq : (u₁ - eg) - (u₂ - eg) = w := by dsimp only [w]; abel
    rwa [heq] at hsub
  have hR_lo : -L / 2 ≤ R := by linarith
  have hR_hi : R < L / 2 := by linarith
  have hEid := isMeasurableAnisoElliptic_id (L := L)
  -- Helper: if `gradVec φ = 0` a.e. on `closedBall 0 R`, then
  -- `h1AnisoBilin 1 w (embH1 φ) = Λ_{A₁}(g, φ) - Λ_{A₂}(g, φ)`.
  have hbilin_diff : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 1 φ),
      (∀ᵐ x ∂(μBox3 L), x ∈ Metric.closedBall (0 : R3) R → gradVec φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ hφ) =
        weakAnisoDtNPairingMeas hL hc_min hE₁ eg (embH1 L hL φ hφ) -
          weakAnisoDtNPairingMeas hL hc_min hE₂ eg (embH1 L hL φ hφ) := fun φ hφ hgr => by
    have hsub := h1AnisoBilin_sub_left_meas hL zero_lt_one hEid u₁ u₂ (embH1 L hL φ hφ)
    have h1e := h1AnisoBilin_eq_id_of_collar hL hA₁_collar u₁ hφ hgr
    have h2e := h1AnisoBilin_eq_id_of_collar hL hA₂_collar u₂ hφ hgr
    rw [hsub, ← h1e, ← h2e]
    rfl
  -- Helper: for any half-space `{s * x j ≤ R}` (`s = ±1`), any `φ ∈ C²` vanishing on `∂Q_L` and
  -- on `{s * x j ≤ R}` gives `h1AnisoBilin 1 w (embH1 φ) = 0`.
  have hharm_half : ∀ (j : Fin 3) (s : ℝ) (_hs : s = 1 ∨ s = -1)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, s * x j ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
    fun j s hs φ hφ hbdry hzero => by
      have hgr : ∀ᵐ x ∂(μBox3 L), x ∈ Metric.closedBall (0 : R3) R → gradVec φ x = 0 := by
        filter_upwards [ae_gradVec_zero_of_zero_halfspace (L := L) hs j hzero] with x hx hball
        refine hx ?_
        have hnorm : ‖x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hball
        have hxj : |x j| ≤ R := le_trans (PiLp.norm_apply_le x j) hnorm
        rcases hs with rfl | rfl
        · linarith [(abs_le.mp hxj).2]
        · linarith [(abs_le.mp hxj).1]
      rw [hbilin_diff φ (hφ.of_le (by norm_num)) hgr]
      have hmem : embH1 L hL φ (hφ.of_le (by norm_num)) ∈ H10Box3 L hL :=
        embH1_mem_H10Box3 hL hφ hbdry
      have hz1 : weakAnisoDtNPairingMeas hL hc_min hE₁ eg
          (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
        weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₁ eg _ hmem
      have hz2 : weakAnisoDtNPairingMeas hL hc_min hE₂ eg
          (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
        weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₂ eg _ hmem
      rw [hz1, hz2, sub_self]
  -- Step 1': pull `w` back through `faceIso j σ`; the pullback has zero flux on the FRONT
  -- rectangle, so it vanishes on the front slab.
  have hw'_H10 := (pullbackH1Face_props hL j σ hw_H10).1
  have hharm' := pullback_halfspace_harm hL j σ hw_H10 hharm_half
  have hvan_front' : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 0})),
      ((pullbackH1Face hL j σ w).1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    refine front_slab_vanish_of_patch_normal_zero hL hR_lo hR_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hw'_H10
      (fun φ hφ hbdry hzero => hharm' 0 1 (Or.inl rfl) φ hφ hbdry
        (fun x hx => hzero x (by linarith)))
      (fun χ η₁ η₂ hχ hη₁ hη₂ hχ0 hη₁0 hη₂0 => ?_)
    let φ : R3 → ℝ := fun x => χ (x 0) * η₁ (x 1) * η₂ (x 2)
    have hφ2 : ContDiff ℝ 2 φ :=
      ((hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
        (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
        (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
    have hφ_patch : VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ :=
      vanishesOutsidePatch3D_separable (by linarith) ha₁ hb₁ ha₂ hb₂ hχ0 hη₁0 hη₂0
    have hψ2 : ContDiff ℝ 2 (φ ∘ (faceIso j σ).symm) :=
      hφ2.comp (faceIso j σ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    have hs : (if !σ then (-1 : ℝ) else 1) = 1 ∨ (if !σ then (-1 : ℝ) else 1) = -1 := by
      split_ifs <;> simp
    have hT0 : ∀ y : R3, (faceIso j σ).symm y 0 = (if !σ then (-1 : ℝ) else 1) * y j :=
      fun y => by
        rw [faceIso_symm_apply]
        simp [Equiv.swap_apply_left]
    have hψ_half : ∀ y : R3, (if !σ then (-1 : ℝ) else 1) * y j ≤ R →
        (φ ∘ (faceIso j σ).symm) y = 0 := fun y hy => by
      change χ ((faceIso j σ).symm y 0) * η₁ ((faceIso j σ).symm y 1) *
        η₂ ((faceIso j σ).symm y 2) = 0
      rw [hT0, hχ0 _ (by linarith), zero_mul, zero_mul]
    have hgr : ∀ᵐ x ∂(μBox3 L), x ∈ Metric.closedBall (0 : R3) R →
        gradVec (φ ∘ (faceIso j σ).symm) x = 0 := by
      filter_upwards [ae_gradVec_zero_of_zero_halfspace (L := L) hs j hψ_half] with x hx hball
      refine hx ?_
      have hnorm : ‖x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hball
      have hxj : |x j| ≤ R := le_trans (PiLp.norm_apply_le x j) hnorm
      rcases hs with hs | hs <;> rw [hs]
      · linarith [(abs_le.mp hxj).2]
      · linarith [(abs_le.mp hxj).1]
    have hψ_patch :
        VanishesOutsideFacePatch3D L j σ a₁ b₁ a₂ b₂ (φ ∘ (faceIso j σ).symm) := by
      have hcomp : (φ ∘ (faceIso j σ).symm) ∘ faceIso j σ = φ := funext fun x => by
        simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
      unfold VanishesOutsideFacePatch3D
      rw [hcomp]
      exact hφ_patch
    have key : h1AnisoBilin L (fun _ => 1) w
        (embH1 L hL (φ ∘ (faceIso j σ).symm) (hψ2.of_le (by norm_num))) = 0 := by
      rw [hbilin_diff _ (hψ2.of_le (by norm_num)) hgr]
      have := hpatch_eq _ hψ2 hψ_patch
      rw [this, sub_self]
    rw [(pullbackH1Face_props hL j σ hw_H10).2.2 φ (hφ2.of_le (by norm_num))]
    exact key
  -- Steps 2–3 for the pullback, then back to `w` through the symmetry.
  have hcol' := collar_vanish_of_front_slab hL hR hRL hw'_H10 hharm' hvan_front'
  have hcol'' : ∀ᵐ x ∂(μBox3 L), (∃ k : Fin 3, R < |x k|) →
      ((pullbackH1Face hL j σ w).1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    filter_upwards [hcol'] with x hx hk
    exact hx ((six_slabs_iff_exists_abs R x).mpr hk)
  have hvan_collar0 := collar_vanish_of_pullback hL j σ hw_H10 hcol''
  have hvan_collar : ∀ᵐ x ∂(μBox3 L),
      (R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < -x 1 ∨ R < x 2 ∨ R < -x 2) →
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    filter_upwards [hvan_collar0] with x hx hor
    exact hx ((six_slabs_iff_exists_abs R x).mp hor)
  let R₁ : ℝ := (R + L / 2) / 2
  have hR₁_lt : R₁ < L / 2 := by dsimp only [R₁]; linarith
  -- Step 4: Smooth interior cutoff `ψ_int` (`= 1` on `[-R', R']³`, `= 0` outside `(-R₁, R₁)³`)
  -- + `h10_green_laplacian_free_test` proves `Λ_{A₁}(g, h) = Λ_{A₂}(g, h)` for ALL `h ∈ C²(ℝ³)`!
  intro h hh
  let R' : ℝ := (R + R₁) / 2
  have hR'_pos : 0 < R' := by dsimp only [R', R₁]; linarith
  have hR'_lt : R' < R₁ := by dsimp only [R', R₁]; linarith
  let B : ContDiffBump (0 : ℝ) := ⟨R', R₁, hR'_pos, hR'_lt⟩
  let ψ_int : R3 → ℝ := fun x => B (x 0) * B (x 1) * B (x 2)
  have hψ_c2 : ContDiff ℝ 2 ψ_int :=
    (((B.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
      ((B.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
      ((B.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
  let h_col : R3 → ℝ := fun x => (1 - ψ_int x) * h x
  have hhcol_c2 : ContDiff ℝ 2 h_col := (contDiff_const.sub hψ_c2).mul hh
  have hhcol_c1 : ContDiff ℝ 1 h_col := hhcol_c2.of_le (by norm_num)
  have hdiff_c2 : ContDiff ℝ 2 (fun x => h x - h_col x) := hh.sub hhcol_c2
  have hdiff_bdry : VanishesBoxBdryR L (fun x => h x - h_col x) := fun m y hy => by
    have hzero_pt : ∀ (r : ℝ), (r = L / 2 ∨ r = -L / 2) →
        ψ_int (boxPoint b3 m r y) = 0 := fun r hr => by
      have hm : boxPoint b3 m r y m = r := by
        have h' := boxPoint_inner_same b3 m r y
        rwa [show ⟪b3 m, boxPoint b3 m r y⟫ = boxPoint b3 m r y m by
          simp [b3, EuclideanSpace.inner_single_left]] at h'
      have hBm : B (boxPoint b3 m r y m) = 0 := by
        refine B.zero_of_le_dist ?_
        rw [hm, Real.dist_eq, sub_zero]
        dsimp only [B]
        rcases hr with rfl | rfl
        · rw [abs_of_pos (by linarith)]; exact hR₁_lt.le
        · rw [abs_of_neg (by linarith)]; linarith
      dsimp only [ψ_int]
      fin_cases m
      · have h0 : B (boxPoint b3 0 r y 0) = 0 := hBm
        change B (boxPoint b3 0 r y 0) * _ * _ = 0
        rw [h0, zero_mul, zero_mul]
      · have h1 : B (boxPoint b3 1 r y 1) = 0 := hBm
        change _ * B (boxPoint b3 1 r y 1) * _ = 0
        rw [h1, mul_zero, zero_mul]
      · have h2 : B (boxPoint b3 2 r y 2) = 0 := hBm
        change _ * _ * B (boxPoint b3 2 r y 2) = 0
        rw [h2, mul_zero]
    constructor
    · dsimp only [h_col]; rw [hzero_pt (L / 2) (Or.inl rfl)]; ring
    · dsimp only [h_col]; rw [hzero_pt (-L / 2) (Or.inr rfl)]; ring
  have htrace_mem : embH1 L hL h (hh.of_le (by norm_num)) - embH1 L hL h_col hhcol_c1 ∈
      H10Box3 L hL := by
    have heq : embH1 L hL h (hh.of_le (by norm_num)) - embH1 L hL h_col hhcol_c1 =
        embH1 L hL (fun x => h x - h_col x) (hdiff_c2.of_le (by norm_num)) := by
      rw [← embH1_sub hL (hh.of_le (by norm_num)) hhcol_c1]; rfl
    rw [heq]
    exact embH1_mem_H10Box3 hL hdiff_c2 hdiff_bdry
  have hcongr1 := weakAnisoDtNPairingMeas_congr_trace hL hc_min hE₁
    (by simp : eg - eg ∈ H10Box3 L hL) htrace_mem
  have hcongr2 := weakAnisoDtNPairingMeas_congr_trace hL hc_min hE₂
    (by simp : eg - eg ∈ H10Box3 L hL) htrace_mem
  rw [hcongr1, hcongr2]
  -- On the open cube `(-R', R')³ ⊇ closedBall 0 R`, `h_col = 0` identically, hence its gradient
  -- and Laplacian vanish everywhere on `(-R', R')³`!
  let openCube : Set R3 := {x : R3 | ∀ k : Fin 3, |x k| < R'}
  have hcube_open : IsOpen openCube := by
    have heq : openCube = ⋂ k : Fin 3, {x : R3 | |x k| < R'} := by ext x; simp [openCube]
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs) continuous_const
  have hhcol_cube : ∀ x ∈ openCube, h_col x = 0 := fun x hx => by
    have hBk : ∀ k : Fin 3, B (x k) = 1 := fun k => B.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (hx k).le)
    dsimp only [h_col, ψ_int]
    rw [hBk 0, hBk 1, hBk 2]; ring
  have hgrad_cube : ∀ x ∈ openCube, gradVec h_col x = 0 := fun x hx => by
    have hev : h_col =ᶠ[𝓝 x] (0 : R3 → ℝ) :=
      Filter.eventually_of_mem (hcube_open.mem_nhds hx) hhcol_cube
    have hfd : fderiv ℝ h_col x = 0 := by rw [hev.fderiv_eq]; simp
    funext m; unfold gradVec; rw [hfd]; simp
  have hlap_cube : ∀ x ∈ openCube,
      ∑ j : Fin 3, gradVec (fun z => gradVec h_col z j) x j = 0 := fun x hx => by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hev : (fun z => gradVec h_col z j) =ᶠ[𝓝 x] (0 : R3 → ℝ) :=
      Filter.eventually_of_mem (hcube_open.mem_nhds hx) fun z hz => by
        dsimp only; rw [hgrad_cube z hz]; rfl
    have hfd : fderiv ℝ (fun z => gradVec h_col z j) x = 0 := by rw [hev.fderiv_eq]; simp
    change fderiv ℝ (fun z => gradVec h_col z j) x (EuclideanSpace.single j (1 : ℝ)) = 0
    rw [hfd]; simp
  have hball_sub_cube : Metric.closedBall (0 : R3) R ⊆ openCube := fun x hx k => by
    have hnorm : ‖x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
    have hxk : |x k| ≤ R := le_trans (PiLp.norm_apply_le x k) hnorm
    dsimp only [R', R₁]; linarith
  have hgrad_ball : ∀ᵐ x ∂(μBox3 L), x ∈ Metric.closedBall (0 : R3) R → gradVec h_col x = 0 :=
    Eventually.of_forall fun x hx => hgrad_cube x (hball_sub_cube hx)
  have hdiff0 : weakAnisoDtNPairingMeas hL hc_min hE₁ eg (embH1 L hL h_col hhcol_c1) -
      weakAnisoDtNPairingMeas hL hc_min hE₂ eg (embH1 L hL h_col hhcol_c1) = 0 := by
    rw [← hbilin_diff h_col hhcol_c1 hgrad_ball,
      h10_green_laplacian_free_test hL hw_H10 hhcol_c2]
    suffices hint0 : ∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
        ∑ j : Fin 3, gradVec (fun z => gradVec h_col z j) x j = 0 by
      rw [hint0, neg_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hvan_collar] with x hx
    simp only [Pi.zero_apply]
    by_cases hxc : x ∈ openCube
    · rw [hlap_cube x hxc, mul_zero]
    · simp only [openCube, Set.mem_ofPred_eq, not_forall, not_lt] at hxc
      obtain ⟨k, hk⟩ := hxc
      have hR_lt_R' : R < R' := by dsimp only [R', R₁]; linarith
      have habs : R < |x k| := lt_of_lt_of_le hR_lt_R' hk
      have hor : R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < -x 1 ∨ R < x 2 ∨ R < -x 2 := by
        fin_cases k <;> rcases lt_or_ge (x _) 0 with hn | hp
        · rw [abs_of_neg hn] at habs; exact Or.inr (Or.inl habs)
        · rw [abs_of_nonneg hp] at habs; exact Or.inl habs
        · rw [abs_of_neg hn] at habs; exact Or.inr (Or.inr (Or.inr (Or.inl habs)))
        · rw [abs_of_nonneg hp] at habs; exact Or.inr (Or.inr (Or.inl habs))
        · rw [abs_of_neg hn] at habs; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr habs))))
        · rw [abs_of_nonneg hp] at habs; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl habs))))
      rw [hx hor, zero_mul]
  exact sub_eq_zero.mp hdiff0

end FaceUpgrade

/-! ## Section 4: Source and receiver rectangles on any two faces -/

section TwoFace

/-- **Two-face localized weak `H¹` DtN equality (measurable `L∞` tensors).** Sources
`g ∈ C²(ℝ³)` vanish on `∂Q_L` outside the rectangle `Γ_D` of face `(jD, σD)` (image under
`faceIso jD σD` of `{L/2} × (a₁, b₁) × (a₂, b₂)`); receivers `h ∈ C²(ℝ³)` vanish outside the
rectangle `Γ_N` of face `(jN, σN)` (image of `{L/2} × (c₁, d₁) × (c₂, d₂)`). The faces may
differ, and `Γ_D`, `Γ_N` may be disjoint. -/
def HasEqualWeakH1TwoFacePatchMeasurableDtN {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (jD : Fin 3) (σD : Bool) (a₁ b₁ a₂ b₂ : ℝ)
    (jN : Fin 3) (σN : Bool) (c₁ d₁ c₂ d₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    VanishesOutsideFacePatch3D L jD σD a₁ b₁ a₂ b₂ g →
    VanishesOutsideFacePatch3D L jN σN c₁ d₁ c₂ d₂ h →
    weakAnisoDtNPairingMeas hL hc_min hE₁
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) =
      weakAnisoDtNPairingMeas hL hc_min hE₂
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num)))

/-- Continuous-tensor twin of `HasEqualWeakH1TwoFacePatchMeasurableDtN`. -/
def HasEqualWeakH1TwoFacePatchDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (jD : Fin 3) (σD : Bool) (a₁ b₁ a₂ b₂ : ℝ) (jN : Fin 3) (σN : Bool) (c₁ d₁ c₂ d₂ : ℝ)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    VanishesOutsideFacePatch3D L jD σD a₁ b₁ a₂ b₂ g →
    VanishesOutsideFacePatch3D L jN σN c₁ d₁ c₂ d₂ h →
    weakAnisoDtNPairing hL hc_min hA₁_cont hE₁
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) =
      weakAnisoDtNPairing hL hc_min hA₂_cont hE₂
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num)))

/-- The measurable and continuous two-face predicates agree for continuous tensors. -/
theorem hasEqualWeakH1TwoFacePatchMeasurableDtN_iff_continuous {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (jD : Fin 3) (σD : Bool) (a₁ b₁ a₂ b₂ : ℝ)
    (jN : Fin 3) (σN : Bool) (c₁ d₁ c₂ d₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂) :
    HasEqualWeakH1TwoFacePatchMeasurableDtN hL hc_min jD σD a₁ b₁ a₂ b₂ jN σN c₁ d₁ c₂ d₂
        (isMeasurableAnisoElliptic_of_continuous hA₁_cont hE₁)
        (isMeasurableAnisoElliptic_of_continuous hA₂_cont hE₂) ↔
      HasEqualWeakH1TwoFacePatchDtN hL hc_min jD σD a₁ b₁ a₂ b₂ jN σN c₁ d₁ c₂ d₂
        hA₁_cont hA₂_cont hE₁ hE₂ := by
  constructor <;> intro H g h hg hh hgD hhN
  · have h1 := weakAnisoDtNPairingMeas_eq_continuous hL hc_min hA₁_cont hE₁
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
    have h2 := weakAnisoDtNPairingMeas_eq_continuous hL hc_min hA₂_cont hE₂
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
    rw [← h1, ← h2]
    exact H g h hg hh hgD hhN
  · have h1 := weakAnisoDtNPairingMeas_eq_continuous hL hc_min hA₁_cont hE₁
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
    have h2 := weakAnisoDtNPairingMeas_eq_continuous hL hc_min hA₂_cont hE₂
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
    rw [h1, h2]
    exact H g h hg hh hgD hhN

/-- Full-boundary data imply two-face data (the hypothesis is satisfiable). -/
theorem hasEqualWeakH1TwoFacePatchMeasurableDtN_of_full {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (jD : Fin 3) (σD : Bool) (a₁ b₁ a₂ b₂ : ℝ)
    (jN : Fin 3) (σN : Bool) (c₁ d₁ c₂ d₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂}
    (hfull : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    HasEqualWeakH1TwoFacePatchMeasurableDtN hL hc_min jD σD a₁ b₁ a₂ b₂ jN σN c₁ d₁ c₂ d₂
      hE₁ hE₂ :=
  fun g h hg hh _ _ => hfull g h hg hh

/-- On the front face for both patches, the two-face predicate is `AH90`'s
`HasEqualWeakH1DisjointPatchMeasurableDtN`. -/
theorem hasEqualWeakH1TwoFacePatchMeasurableDtN_front_iff {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) :
    HasEqualWeakH1TwoFacePatchMeasurableDtN hL hc_min 0 true a₁ b₁ a₂ b₂ 0 true c₁ d₁ c₂ d₂
        hE₁ hE₂ ↔
      HasEqualWeakH1DisjointPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hE₁ hE₂ := by
  unfold HasEqualWeakH1TwoFacePatchMeasurableDtN HasEqualWeakH1DisjointPatchMeasurableDtN
  simp only [vanishesOutsideFacePatch3D_front_iff]

/-- **Two-face source/receiver data → full-boundary weak `H¹` DtN (`AH90b` main reduction).**
For measurable `L∞` uniformly elliptic symmetric tensors `A₁, A₂` equal to `1` a.e. outside
`closedBall 0 R` (`0 ≤ R`, `2 R < L`), equal pairings for sources supported in a rectangle of
face `(jD, σD)` and receivers supported in a rectangle of face `(jN, σN)` force equality for
ALL `C²` sources and receivers. -/
theorem hasEqualWeakH1MeasurableAnisoDtN_of_two_face_patch_known_collar
    {L R c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (jD : Fin 3) (σD : Bool)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    (jN : Fin 3) (σN : Bool)
    (hc₁ : -L / 2 ≤ c₁) (h3 : c₁ < d₁) (hd₁ : d₁ ≤ L / 2)
    (hc₂ : -L / 2 ≤ c₂) (h4 : c₂ < d₂) (hd₂ : d₂ ≤ L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hloc : HasEqualWeakH1TwoFacePatchMeasurableDtN hL hc_min jD σD a₁ b₁ a₂ b₂
      jN σN c₁ d₁ c₂ d₂ hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂ := by
  -- Pass 1 (unique continuation from the receiver rectangle on face `(jN, σN)`).
  have hpass1 : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOutsideFacePatch3D L jD σD a₁ b₁ a₂ b₂ g →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) :=
    fun g h hg hh hgD =>
      weakAnisoDtNPairingMeas_eq_all_right_of_face_patch_known_collar hL hR hRL hc_min
        hc₁ h3 hd₁ hc₂ h4 hd₂ jN σN hE₁ hE₂ hA₁_collar hA₂_collar hg
        (fun φ hφ hφN => hloc g φ hg hφ hgD hφN) h hh
  -- Pass 2 (symmetry, then unique continuation from the source rectangle on face `(jD, σD)`).
  intro g h hg hh
  refine weakAnisoDtNPairingMeas_eq_all_right_of_face_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂ jD σD hE₁ hE₂ hA₁_collar hA₂_collar hg (fun φ hφ hφD => ?_) h hh
  rw [weakAnisoDtNPairingMeas_symm hL hc_min hE₁, weakAnisoDtNPairingMeas_symm hL hc_min hE₂]
  exact hpass1 φ g hφ hg hφD

/-- Continuous-tensor counterpart of
`hasEqualWeakH1MeasurableAnisoDtN_of_two_face_patch_known_collar`. -/
theorem hasEqualWeakH1AnisoDtN_of_two_face_patch_known_collar
    {L R c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (jD : Fin 3) (σD : Bool)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    (jN : Fin 3) (σN : Bool)
    (hc₁ : -L / 2 ≤ c₁) (h3 : c₁ < d₁) (hd₁ : d₁ ≤ L / 2)
    (hc₂ : -L / 2 ≤ c₂) (h4 : c₂ < d₂) (hd₂ : d₂ ≤ L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hA₁_collar : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1)
    (hA₂_collar : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hloc : HasEqualWeakH1TwoFacePatchDtN hL hc_min jD σD a₁ b₁ a₂ b₂ jN σN c₁ d₁ c₂ d₂
      hA₁_cont hA₂_cont hE₁ hE₂) :
    HasEqualWeakH1AnisoDtN hL hc_min hA₁_cont hA₂_cont hE₁ hE₂ := by
  rw [← hasEqualWeakH1MeasurableAnisoDtN_iff_continuous hL hc_min hA₁_cont hA₂_cont hE₁ hE₂]
  exact hasEqualWeakH1MeasurableAnisoDtN_of_two_face_patch_known_collar hL hR hRL hc_min
    jD σD ha₁ h1 hb₁ ha₂ h2 hb₂ jN σN hc₁ h3 hd₁ hc₂ h4 hd₂
    (isMeasurableAnisoElliptic_of_continuous hA₁_cont hE₁)
    (isMeasurableAnisoElliptic_of_continuous hA₂_cont hE₂)
    (Eventually.of_forall hA₁_collar) (Eventually.of_forall hA₂_collar)
    ((hasEqualWeakH1TwoFacePatchMeasurableDtN_iff_continuous hL hc_min jD σD a₁ b₁ a₂ b₂
      jN σN c₁ d₁ c₂ d₂ hA₁_cont hA₂_cont hE₁ hE₂).mpr hloc)

end TwoFace

/-! ## Section 5: Uniqueness corollaries -/

section Applications

/-- **`C¹` isotropic 3D Calderón uniqueness from source and receiver rectangles on any two
faces, known collar (`AH90b` + `AH60`).** -/
theorem two_face_patch_c1_calderon_uniqueness_3D_H1
    {R L c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (jD : Fin 3) (σD : Bool)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    (jN : Fin 3) (σN : Bool)
    (hc₁ : -L / 2 ≤ c₁) (h3 : c₁ < d₁) (hd₁ : d₁ ≤ L / 2)
    (hc₂ : -L / 2 ≤ c₂) (h4 : c₂ < d₂) (hd₂ : d₂ ≤ L / 2)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hloc : HasEqualWeakH1TwoFacePatchDtN hL hc_min jD σD a₁ b₁ a₂ b₂ jN σN c₁ d₁ c₂ d₂
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    γ₁ = γ₂ := by
  have hcol : ∀ {γ : R3 → ℝ}, tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R →
      ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → isoMat3 γ x = 1 := by
    intro γ hsupp x hx
    have hnot : x ∉ tsupport (fun z => γ z - 1) := fun hm => hx (hsupp hm)
    have h0 : γ x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => γ z - 1) hnot
    have h1x : γ x = 1 := sub_eq_zero.mp h0
    simp [isoMat3, h1x]
  have hfull := hasEqualWeakH1AnisoDtN_of_two_face_patch_known_collar hL hR hRL hc_min
    jD σD ha₁ h1 hb₁ ha₂ h2 hb₂ jN σN hc₁ h3 hd₁ hc₂ h4 hd₂
    (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)
    (hcol hsupp₁) (hcol hsupp₂) hloc
  exact haberman_tataru_c1_calderon_3D_H1 hL hR hRL hc_min hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hfull

/-- **`L∞` monotone anisotropic uniqueness (`A₂ ⪰ 1`) from rectangles on any two faces, known
collar (`AH90b` + `AH64`).** -/
theorem two_face_patch_measurable_aniso_monotone_ge_3D_H1
    {L R c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ 1) (hC_ge : 1 ≤ C_max)
    (jD : Fin 3) (σD : Bool)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    (jN : Fin 3) (σN : Bool)
    (hc₁ : -L / 2 ≤ c₁) (h3 : c₁ < d₁) (hd₁ : d₁ ≤ L / 2)
    (hc₂ : -L / 2 ≤ c₂) (h4 : c₂ < d₂) (hd₂ : d₂ ≤ L / 2)
    {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ≤ dotProduct v ((A₂ x).mulVec v))
    (hloc : HasEqualWeakH1TwoFacePatchMeasurableDtN hL hc_min jD σD a₁ b₁ a₂ b₂
      jN σN c₁ d₁ c₂ d₂
      (isMeasurableAnisoElliptic_const Matrix.isSymm_one (id_elliptic_bounds hc_le hC_ge)) hE₂) :
    A₂ =ᵐ[μBox3 L] fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hfull := hasEqualWeakH1MeasurableAnisoDtN_of_two_face_patch_known_collar hL hR hRL hc_min
    jD σD ha₁ h1 hb₁ ha₂ h2 hb₂ jN σN hc₁ h3 hd₁ hc₂ h4 hd₂
    (isMeasurableAnisoElliptic_const Matrix.isSymm_one (id_elliptic_bounds hc_le hC_ge)) hE₂
    (Eventually.of_forall fun _ _ => rfl) hA₂_collar hloc
  exact measurable_aniso_calderon_monotone_ge_const_bg_3D_H1 hL hc_min Matrix.isSymm_one
    (id_elliptic_bounds hc_le hC_ge) hE₂ hmono hfull

/-- **`L∞` monotone anisotropic uniqueness (`A₂ ⪯ 1`) from rectangles on any two faces, known
collar (`AH90b` + `AH64`).** -/
theorem two_face_patch_measurable_aniso_monotone_le_3D_H1
    {L R c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ 1) (hC_ge : 1 ≤ C_max)
    (jD : Fin 3) (σD : Bool)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    (jN : Fin 3) (σN : Bool)
    (hc₁ : -L / 2 ≤ c₁) (h3 : c₁ < d₁) (hd₁ : d₁ ≤ L / 2)
    (hc₂ : -L / 2 ≤ c₂) (h4 : c₂ < d₂) (hd₂ : d₂ ≤ L / 2)
    {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v ((A₂ x).mulVec v) ≤ dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v))
    (hloc : HasEqualWeakH1TwoFacePatchMeasurableDtN hL hc_min jD σD a₁ b₁ a₂ b₂
      jN σN c₁ d₁ c₂ d₂
      (isMeasurableAnisoElliptic_const Matrix.isSymm_one (id_elliptic_bounds hc_le hC_ge)) hE₂) :
    A₂ =ᵐ[μBox3 L] fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hfull := hasEqualWeakH1MeasurableAnisoDtN_of_two_face_patch_known_collar hL hR hRL hc_min
    jD σD ha₁ h1 hb₁ ha₂ h2 hb₂ jN σN hc₁ h3 hd₁ hc₂ h4 hd₂
    (isMeasurableAnisoElliptic_const Matrix.isSymm_one (id_elliptic_bounds hc_le hC_ge)) hE₂
    (Eventually.of_forall fun _ _ => rfl) hA₂_collar hloc
  exact measurable_aniso_calderon_monotone_le_const_bg_3D_H1 hL hc_min Matrix.isSymm_one
    (id_elliptic_bounds hc_le hC_ge) hE₂ hmono hfull

end Applications

/-! ## Section 6: Non-vacuity on every pair of faces -/

section Witness

/-- **Test functions exist on every pair of faces.** For any faces `(jD, σD)` and `(jN, σN)`
there are `C²` functions `g`, `h` with `g` vanishing on `∂Q_L` outside the rectangle of face
`(jD, σD)` over `(-3L/8, -L/8) × (-L/8, L/8)`, `h` vanishing outside the rectangle of face
`(jN, σN)` over `(L/8, 3L/8) × (-L/8, L/8)`, and both equal to `1` at a point of their own face
(the image of a front-face point, whose `jD`-th, resp. `jN`-th, coordinate is `± L/2`). -/
theorem two_face_patch_test_pair_witness {L : ℝ} (hL : 0 < L)
    (jD : Fin 3) (σD : Bool) (jN : Fin 3) (σN : Bool) :
    ∃ g h : R3 → ℝ, ContDiff ℝ 2 g ∧ ContDiff ℝ 2 h ∧
      VanishesOutsideFacePatch3D L jD σD (-3 * L / 8) (-L / 8) (-L / 8) (L / 8) g ∧
      VanishesOutsideFacePatch3D L jN σN (L / 8) (3 * L / 8) (-L / 8) (L / 8) h ∧
      g (faceIso jD σD (boxPoint b3 0 (L / 2) ![-L / 4, 0])) = 1 ∧
      h (faceIso jN σN (boxPoint b3 0 (L / 2) ![L / 4, 0])) = 1 ∧
      |faceIso jD σD (boxPoint b3 0 (L / 2) ![-L / 4, 0]) jD| = L / 2 ∧
      |faceIso jN σN (boxPoint b3 0 (L / 2) ![L / 4, 0]) jN| = L / 2 ∧
      (jD = jN → σD = σN → ∀ x : R3, g x * h x = 0) := by
  obtain ⟨-, g₀, h₀, hg₀, hh₀, hgD, hhN, hg1, hh1, hprod⟩ := disjoint_patch_test_pair_witness hL
  have hp0 : ∀ y : Fin 2 → ℝ, boxPoint b3 0 (L / 2) y 0 = L / 2 := fun y => by
    have h' := boxPoint_inner_same b3 0 (L / 2) y
    rwa [show ⟪b3 0, boxPoint b3 0 (L / 2) y⟫ = boxPoint b3 0 (L / 2) y 0 by
      simp [b3, EuclideanSpace.inner_single_left]] at h'
  have hface : ∀ (j : Fin 3) (σ : Bool) (y : Fin 2 → ℝ),
      |faceIso j σ (boxPoint b3 0 (L / 2) y) j| = L / 2 := fun j σ y => by
    rw [faceIso_apply_self, hp0, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L / 2)]
    split_ifs <;> simp
  refine ⟨g₀ ∘ (faceIso jD σD).symm, h₀ ∘ (faceIso jN σN).symm,
    hg₀.comp (faceIso jD σD).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff,
    hh₀.comp (faceIso jN σN).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff,
    ?_, ?_, ?_, ?_, hface _ _ _, hface _ _ _, ?_⟩
  · have hc : g₀ ∘ (faceIso jD σD).symm ∘ faceIso jD σD = g₀ := funext fun x => by
      simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    unfold VanishesOutsideFacePatch3D
    rw [Function.comp_assoc, hc]
    exact hgD
  · have hc : h₀ ∘ (faceIso jN σN).symm ∘ faceIso jN σN = h₀ := funext fun x => by
      simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    unfold VanishesOutsideFacePatch3D
    rw [Function.comp_assoc, hc]
    exact hhN
  · simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    exact hg1
  · simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    exact hh1
  · rintro rfl rfl x
    exact hprod _

/-- **`AH90b` capstone.** (1) On the front face the two-face predicate is `AH90`'s;
(2) under the known ball collar, source and receiver rectangles on any two faces determine the
full-boundary weak `H¹` DtN pairing; (3) hence `C¹` isotropic uniqueness; (4) test functions
exist on every pair of faces. -/
theorem disjoint_patch_any_face_3D_capstone :
    (∀ {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) (a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ)
      {A₁ A₂ : AnisoMatR 3}
      (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
      (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂),
      HasEqualWeakH1TwoFacePatchMeasurableDtN hL hc_min 0 true a₁ b₁ a₂ b₂ 0 true c₁ d₁ c₂ d₂
          hE₁ hE₂ ↔
        HasEqualWeakH1DisjointPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hE₁ hE₂) ∧
    (∀ {L R c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (_hR : 0 ≤ R)
      (_hRL : 2 * R < L) (hc_min : 0 < c_min) (jD : Fin 3) (σD : Bool) (jN : Fin 3) (σN : Bool),
      -L / 2 ≤ a₁ → a₁ < b₁ → b₁ ≤ L / 2 → -L / 2 ≤ a₂ → a₂ < b₂ → b₂ ≤ L / 2 →
      -L / 2 ≤ c₁ → c₁ < d₁ → d₁ ≤ L / 2 → -L / 2 ≤ c₂ → c₂ < d₂ → d₂ ≤ L / 2 →
      ∀ {A₁ A₂ : AnisoMatR 3}
        (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
        (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂),
        (∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1) →
        (∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1) →
        HasEqualWeakH1TwoFacePatchMeasurableDtN hL hc_min jD σD a₁ b₁ a₂ b₂ jN σN c₁ d₁ c₂ d₂
          hE₁ hE₂ →
        HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) ∧
    (∀ {R L c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ} (hL : 0 < L) (_hR : 0 ≤ R)
      (_hRL : 2 * R < L) (hc_min : 0 < c_min) (jD : Fin 3) (σD : Bool) (jN : Fin 3) (σN : Bool),
      -L / 2 ≤ a₁ → a₁ < b₁ → b₁ ≤ L / 2 → -L / 2 ≤ a₂ → a₂ < b₂ → b₂ ≤ L / 2 →
      -L / 2 ≤ c₁ → c₁ < d₁ → d₁ ≤ L / 2 → -L / 2 ≤ c₂ → c₂ < d₂ → d₂ ≤ L / 2 →
      ∀ {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂),
        tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R →
        tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R →
        ∀ (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
          (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max),
          HasEqualWeakH1TwoFacePatchDtN hL hc_min jD σD a₁ b₁ a₂ b₂ jN σN c₁ d₁ c₂ d₂
            (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
            (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂) →
          γ₁ = γ₂) ∧
    (∀ {L : ℝ}, 0 < L → ∀ (jD : Fin 3) (σD : Bool) (jN : Fin 3) (σN : Bool),
      ∃ g h : R3 → ℝ, ContDiff ℝ 2 g ∧ ContDiff ℝ 2 h ∧
        VanishesOutsideFacePatch3D L jD σD (-3 * L / 8) (-L / 8) (-L / 8) (L / 8) g ∧
        VanishesOutsideFacePatch3D L jN σN (L / 8) (3 * L / 8) (-L / 8) (L / 8) h ∧
        g (faceIso jD σD (boxPoint b3 0 (L / 2) ![-L / 4, 0])) = 1 ∧
        h (faceIso jN σN (boxPoint b3 0 (L / 2) ![L / 4, 0])) = 1 ∧
        |faceIso jD σD (boxPoint b3 0 (L / 2) ![-L / 4, 0]) jD| = L / 2 ∧
        |faceIso jN σN (boxPoint b3 0 (L / 2) ![L / 4, 0]) jN| = L / 2 ∧
        (jD = jN → σD = σN → ∀ x : R3, g x * h x = 0)) := by
  refine ⟨?_, ?_, ?_, fun hL => two_face_patch_test_pair_witness hL⟩
  · intro L c_min C_max hL hc_min a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ A₁ A₂ hE₁ hE₂
    exact hasEqualWeakH1TwoFacePatchMeasurableDtN_front_iff hL hc_min a₁ b₁ a₂ b₂
      c₁ d₁ c₂ d₂ hE₁ hE₂
  · intro L R c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hL hR hRL hc_min jD σD jN σN
      ha₁ h1 hb₁ ha₂ h2 hb₂ hc₁ h3 hd₁ hc₂ h4 hd₂ A₁ A₂ hE₁ hE₂ hcol₁ hcol₂ hloc
    exact hasEqualWeakH1MeasurableAnisoDtN_of_two_face_patch_known_collar hL hR hRL hc_min
      jD σD ha₁ h1 hb₁ ha₂ h2 hb₂ jN σN hc₁ h3 hd₁ hc₂ h4 hd₂ hE₁ hE₂ hcol₁ hcol₂ hloc
  · intro R L c_min C_max a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ hL hR hRL hc_min jD σD jN σN
      ha₁ h1 hb₁ ha₂ h2 hb₂ hc₁ h3 hd₁ hc₂ h4 hd₂ γ₁ γ₂ hγ₁ hγ₂ hs₁ hs₂ hb₁' hb₂' hloc
    exact two_face_patch_c1_calderon_uniqueness_3D_H1 hL hR hRL hc_min
      jD σD ha₁ h1 hb₁ ha₂ h2 hb₂ jN σN hc₁ h3 hd₁ hc₂ h4 hd₂ hγ₁ hγ₂ hs₁ hs₂ hb₁' hb₂' hloc

end Witness


end MathlibExt.Analysis.Scattering.DisjointPatchAnyFace3D
