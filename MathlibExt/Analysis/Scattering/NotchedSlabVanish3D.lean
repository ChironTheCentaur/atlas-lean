/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D

/-!
# Slab-Local Vanishing on the Four Collared Slabs (`AH88N` rung 1)

Rung 1 of `AH88N`, the notched-cube form of `AH88W` for the `AH91` wedge-sphere chain.

`AH88W` (`wedge_free_collar_patch_dtn_3D_H1`) proves that `w = u₁ - u₂` vanishes on the four
collared slabs `{R < x 0}`, `{R < -x 0}`, `{R < x 1}`, `{R < x 2}` of the cube, but the argument
is inlined in a proof about conductivity DtN pairings. On the notched cube
`Ω = Q_L \ B̄_ρ(c)` the difference `w` lives on `Ω`, and the box argument is applied to the zero
extension `W` of `ψ · w` for a cutoff `ψ` that vanishes near the notch and equals `1` on the four
slabs. What the box argument needs from `W` is only:

* `W ∈ H¹₀(Q_L)`;
* `W` is weakly harmonic (`-Δ`) on each collared half-space `{R < s · x j}` (tests vanishing on
  `{s · x j ≤ R}`);
* zero weak normal derivative against separable patch tests on one front rectangle.

`wedgeFree_slabs_vanish_H10` states exactly this, operator-free: no conductivity, no
Schrödinger potential, no DtN pairing. The proof is `AH88W`'s slab propagation (front slab from the
patch, then `{R < x 1}`, `{R < x 2}` and, through `{R < x 1}`, the back slab, by `faceIso`
pullbacks), with the two DtN-specific helpers replaced by the hypotheses above.

## Honest scope

* Box-level only. The notched step (cutoff + zero extension of an `H¹₀(Ω)` function into
  `H10Box3`) is rung 1b and waits on the notched `H¹` layer's definitions.
* Front rectangle only, as in `AH88W`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.NotchedSlabVanish3D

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
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D

/-- **`AH88N` rung 1 (slab-local vanishing, operator-free).** Let `w ∈ H¹₀(Q_L)` be weakly
harmonic on each of the four collared half-spaces `{R < s · x j}` that miss the core
`{|x 0| ≤ R, x 1 ≤ R, x 2 ≤ R}`, and have zero weak normal derivative against separable tests on
the front rectangle `{L/2} × (a₁, b₁) × (a₂, b₂)`. Then `w = 0` a.e. on the four collared slabs
`{R < x 0} ∪ {R < -x 0} ∪ {R < x 1} ∪ {R < x 2}`. Nothing is assumed on the core. -/
theorem wedgeFree_slabs_vanish_H10 {L R a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hRL : 2 * R < L)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {w : H1Box3 L} (hw_H10 : w ∈ H10Box3 L hL)
    (hharm_half : ∀ (j : Fin 3) (s : ℝ) (_hs : s = 1 ∨ s = -1)
      (_hcore : ∀ x : R3, WedgeCore3D R x → s * x j ≤ R)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, s * x j ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0)
    (hpatch : ∀ (χ η₁ η₂ : ℝ → ℝ)
      (hχ : ContDiff ℝ 2 χ) (hη₁ : ContDiff ℝ 2 η₁) (hη₂ : ContDiff ℝ 2 η₂),
      (∀ t, t ≤ (R + L / 2) / 2 → χ t = 0) →
      (∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) →
      (∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL
        (fun x : R3 => χ (x 0) * η₁ (x 1) * η₂ (x 2))
        ((((hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
          (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
          (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).of_le
            (by norm_num))) = 0) :
    ∀ᵐ x ∂(μBox3 L),
      (R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < x 2) →
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  have hR_lo : -L / 2 ≤ R := by linarith
  have hR_hi : R < L / 2 := by linarith
  -- Step 1: Front slab `{x ∈ Q_L | R < x 0}` via `front_slab_vanish_of_patch_normal_zero`.
  have hvan_front : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
    front_slab_vanish_of_patch_normal_zero hL hR_lo hR_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hw_H10
      (fun φ hφ hbdry hzero => hharm_half 0 1 (Or.inl rfl)
        (fun x hx => by rw [one_mul]; exact (abs_le.mp hx.1).2) φ hφ hbdry
        (fun x hx => hzero x (by linarith)))
      hpatch
  -- Step 2: Generic face-propagation helper using `pullbackH1Face` +
  -- `front_slab_vanish_of_subbox_zero`!
  let R₁ : ℝ := (R + L / 2) / 2
  have hR₁_lt : R₁ < L / 2 := by dsimp only [R₁]; linarith
  have hface_harm : ∀ (j : Fin 3) (σ : Bool)
      (_hjσ : ∀ x : R3, WedgeCore3D R x → (if !σ then (-1 : ℝ) else 1) * x j ≤ R)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, x 0 ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) (pullbackH1Face hL j σ w)
        (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 := fun j σ hjσ φ hφ hbdry hzero => by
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
    exact hharm_half j s hs hjσ ψ hψ2 hψ_bdry hψ_zero
  -- Helper: pull `w0 = 0` a.e. on `S_target` back to `pullbackH1Face j σ w = 0` a.e. on `Bbox`,
  -- then push forward `pullbackH1Face j σ w = 0` a.e. on `S_front` back to `w0 = 0` a.e. on
  -- `{x ∈ Q_L | R < sgn(σ) * x j}`!
  have hprop_face : ∀ (j : Fin 3) (σ : Bool)
      (_hjσ : ∀ x : R3, WedgeCore3D R x → (if !σ then (-1 : ℝ) else 1) * x j ≤ R)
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
    fun j σ hjσ a₁' b₁' a₂' b₂' ha₁' h1' hb₁' ha₂' h2' hb₂' S_src hS_meas hS_sub hvan_src
      hmap_sub => by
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
        (hface_harm j σ hjσ) hvol_B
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
    have h := hprop_face 1 true (fun x hx => by simpa using hx.2.1) R (L / 2) (-L / 2) (L / 2)
      hR_lo hR_hi le_rfl le_rfl (by linarith)
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 1 true x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            ⟨by linarith [hx1.1], hx1.2⟩ hx2),
          by change R < faceIso 1 true x 0; rw [faceIso_apply]; simp [hx1.1]⟩)
    simpa using h
  have hvan_2_pos : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 2})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 2 true (fun x hx => by simpa using hx.2.2) (-L / 2) (L / 2) R (L / 2)
      le_rfl (by linarith) le_rfl hR_lo hR_hi
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 2 true x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            hx1 ⟨by linarith [hx2.1], hx2.2⟩),
          by change R < faceIso 2 true x 0; rw [faceIso_apply]; simp [hx2.1]⟩)
    simpa using h
  have hS1pos_meas : MeasurableSet (boxSetND b3 L ∩ {x : R3 | R < x 1}) :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).measurableSet
  have hvan_0_neg : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < -x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 0 false
      (fun x hx => by change (-1 : ℝ) * x 0 ≤ R; linarith [(abs_le.mp hx.1).1])
      R (L / 2) (-L / 2) (L / 2) hR_lo hR_hi le_rfl le_rfl (by linarith)
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 1}) hS1pos_meas Set.inter_subset_left hvan_1_pos
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 0 false x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            ⟨by linarith [hx1.1], hx1.2⟩ hx2),
          by change R < faceIso 0 false x 1; rw [faceIso_apply]; simp [hx1.1]⟩)
    simpa using h
  -- Combine the 4 collared slabs.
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
  have h2p := to_imp (isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).measurableSet hvan_2_pos
  filter_upwards [h0p, h0n, h1p, h2p] with x f0p f0n f1p f2p hor
  rcases hor with h | h | h | h
  · exact f0p h
  · exact f0n h
  · exact f1p h
  · exact f2p h

end MathlibExt.Analysis.Scattering.NotchedSlabVanish3D
