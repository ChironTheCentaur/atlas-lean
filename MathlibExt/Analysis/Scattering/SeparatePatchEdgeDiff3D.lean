/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D
public import MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D
public import MathlibExt.Analysis.Scattering.SeparatePatchFaceContinuation3D

/-!
# The current difference next to the edge and its a priori bounds (SS4e, part 2)

Rung SS4e of the separate-patch stability plan (`ah106a-adjface/sep-stab/ss4/S4E_PLAN.md`).
For two affine layers and one input `f` (thinned to `f'`, as in `exists_region_current`), the
reflected solutions `W₁, W₂` of S4b are cut off to global smooth `Uᵢ = ψ Wᵢ`, `ψ = 1` on
`edgeN L R₀ β β`, and `D = liftV U₁ - liftV U₂` is

* harmonic on `edgeN L R₀ β β`, with `∂₀ D = 0` on the face plane there;
* the current difference: `pairing₁(f, H) - pairing₂(f, H) = ∫_face H D` for `H` in `edgeN`;
* bounded with its derivatives up to order 2 on the smaller box `edgeIn L R₀ β` by the explicit
  `edgeKD L A β G₀`, where `G₀` bounds the `L²` norms of `liftᵢ f - f'`.

The `L²` bound of `Wᵢ` comes from the odd reflection (`setIntegral_sq_le_of_oddRefl`), the
pointwise and `C³` bounds from SS4c, at radius `β/4`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceShellDtN3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceFrontStart3D
open MathlibExt.Analysis.Scattering.SlabFaceAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D hiding contDiff_one_of_top
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.SlabFacePairing3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.TinyDisjointPatchLogStability3D
open MathlibExt.Analysis.Scattering.AnyFaceTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.SupNormTinyPatchLogStability3D
open MathlibExt.Analysis.PDE.WeylLemmaBall
open MathlibExt.Analysis.Scattering.UnknownLayerTinyPatchLogStability3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3
open MathlibExt.Analysis.Scattering.DisjointUnknownLayerLogStability3D
open MathlibExt.Analysis.Scattering.BoundaryGradientTinyPatchStability3D
open MathlibExt.Analysis.Scattering.AffineLayerFullData3D
open MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D
open MathlibExt.Analysis.Scattering.AffineLayerLogStability3D
open MathlibExt.Analysis.Scattering.EdgePoissonIntegral3D
open MathlibExt.Analysis.Scattering.EdgeDipoleImages3D hiding R3
open MathlibExt.Analysis.Scattering.EdgeDtNKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D
open MathlibExt.Analysis.Scattering.AdjacentFaceAssembly3D
open MathlibExt.Analysis.Scattering.ReferenceAffineGauge3D
open MathlibExt.Analysis.Scattering.InteriorIsolationAffineLayer3D
open MathlibExt.Analysis.Scattering.CoreEnergyDuality3D
open MathlibExt.Analysis.Scattering.AdjacentFaceKernelBound3D

variable {L z ρ : ℝ}

open MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D
open MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D
open MathlibExt.Analysis.PDE.CoordReflectWeyl
open MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D
open MathlibExt.Analysis.Scattering.SeparatePatchReflectionRep3D

local notation "pdN" => MathlibExt.Analysis.PDE.SchrodingerCarleman3D.pd
open MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D
open MathlibExt.Analysis.Scattering.SeparatePatchHarmonicBounds3D
open MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D
open MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D
open MathlibExt.Analysis.PDE.HarmonicCauchyPatch3D

/-! ## The `L²` bound through the odd reflection -/

theorem coeFn_h1ValLp (w : H1Box3 L) : (h1ValLp L w : R3 → ℝ) =ᵐ[μBox3 L] val0 w := by
  filter_upwards [valProjCLM.coeFn_compLp w.1] with x hx
  change (valProjCLM.compLp w.1) x = _
  rw [hx]
  simp [valProjCLM]

theorem memLp_val0 (w : H1Box3 L) : MemLp (val0 w) 2 (μBox3 L) :=
  (Lp.memLp (h1ValLp L w)).ae_eq (coeFn_h1ValLp w)

theorem integral_val0_sq (w : H1Box3 L) : ∫ x, val0 w x ^ 2 ∂(μBox3 L) = ‖h1ValLp L w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_h1ValLp w] with x hx
  rw [hx]
  simp [sq]

theorem mem_box_of_reflO {R₁ β : ℝ} (hR₁ : -L / 2 < R₁) (hβ : 0 ≤ β) {x : R3}
    (hx : x ∈ reflO L R₁ β) (hx0 : x 0 ≤ L / 2) : x ∈ boxSetND b3 L := by
  obtain ⟨h0, -, h1, h1', h2⟩ := hx
  rw [abs_lt] at h2
  intro j
  rw [MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D.inner_b3]
  fin_cases j
  · exact ⟨by simp; linarith, by simpa using hx0⟩
  · exact ⟨by simpa using h1, by simp; linarith⟩
  · exact ⟨by simp; linarith, by simp; linarith⟩

theorem mem_box_of_reflO_refl {R₁ β : ℝ} (hR₁ : -L / 2 < R₁) (hβ : 0 ≤ β) {x : R3}
    (hx : x ∈ reflO L R₁ β) (hx0 : L / 2 ≤ x 0) :
    coordReflect 0 (L / 2) x ∈ boxSetND b3 L := by
  obtain ⟨h0, h0', h1, h1', h2⟩ := hx
  rw [abs_lt] at h2
  intro j
  rw [MathlibExt.Analysis.Scattering.FaceReflectionWeyl3D.inner_b3, coordReflect_apply]
  fin_cases j
  · exact ⟨by simp; linarith, by simp; linarith⟩
  · exact ⟨by simpa using h1, by simp; linarith⟩
  · exact ⟨by simp; linarith, by simp; linarith⟩

/-- **`∫_S W² ≤ 4 ‖w‖²_{L²}`** for `S ⊆ reflO` and `W` a.e. the odd reflection of `w`. -/
theorem setIntegral_sq_le_of_oddRefl {R₁ β : ℝ} (hR₁ : -L / 2 < R₁) (hβ : 0 ≤ β)
    (w : H1Box3 L) {W : R3 → ℝ}
    (hrep : ∀ᵐ y ∂(volume.restrict (reflO L R₁ β)), W y = oddRefl 0 (L / 2) (val0 w) y)
    {S : Set R3} (hS : MeasurableSet S) (hSO : S ⊆ reflO L R₁ β) :
    ∫ x in S, W x ^ 2 ≤ 4 * ‖h1ValLp L w‖ ^ 2 := by
  set B := boxSetND b3 L with hB
  have hBm : MeasurableSet B := measurableSet_boxSetND b3 L
  set F : R3 → ℝ := B.indicator (fun x => val0 w x ^ 2) with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => indicator_nonneg (fun _ _ => sq_nonneg _) x
  have hFi : Integrable F := (integrable_indicator_iff hBm).2 (memLp_val0 w).integrable_sq
  have hFρ : Integrable (F ∘ coordReflect 0 (L / 2)) :=
    ((measurePreserving_coordReflect 0 (L / 2)).integrable_comp_emb
      (coordReflectEquiv 0 (L / 2)).measurableEmbedding).2 hFi
  have hFtot : ∫ x, F x = ‖h1ValLp L w‖ ^ 2 := by
    rw [hF, integral_indicator hBm]; exact integral_val0_sq w
  have hFρtot : ∫ x, F (coordReflect 0 (L / 2) x) = ‖h1ValLp L w‖ ^ 2 := by
    rw [integral_comp_coordReflect]; exact hFtot
  have hpt : ∀ x ∈ S, (oddRefl 0 (L / 2) (val0 w) x) ^ 2 ≤
      2 * F x + 2 * F (coordReflect 0 (L / 2) x) := by
    intro x hxS
    have hxO := hSO hxS
    unfold oddRefl
    set a := (lowerHalf 0 (L / 2)).indicator (val0 w) x with ha
    set b := (lowerHalf 0 (L / 2)).indicator (val0 w) (coordReflect 0 (L / 2) x) with hb
    have h1 : a ^ 2 ≤ F x := by
      by_cases hx : x ∈ lowerHalf 0 (L / 2)
      · rw [ha, indicator_of_mem hx, hF, indicator_of_mem (mem_box_of_reflO hR₁ hβ hxO hx)]
      · rw [ha, indicator_of_notMem hx]; simpa using hF0 x
    have h2 : b ^ 2 ≤ F (coordReflect 0 (L / 2) x) := by
      by_cases hx : coordReflect 0 (L / 2) x ∈ lowerHalf 0 (L / 2)
      · rw [hb, indicator_of_mem hx, hF, indicator_of_mem
          (mem_box_of_reflO_refl hR₁ hβ hxO (coordReflect_mem_lowerHalf_iff.1 hx))]
      · rw [hb, indicator_of_notMem hx]; simpa using hF0 _
    nlinarith [sq_nonneg (a + b)]
  have hrepS : ∀ᵐ y ∂(volume.restrict S), W y = oddRefl 0 (L / 2) (val0 w) y :=
    ae_restrict_of_ae_restrict_of_subset hSO hrep
  have hGi : Integrable (fun x => 2 * F x + 2 * F (coordReflect 0 (L / 2) x)) :=
    (hFi.const_mul 2).add (hFρ.const_mul 2)
  calc ∫ x in S, W x ^ 2 = ∫ x in S, (oddRefl 0 (L / 2) (val0 w) x) ^ 2 :=
        integral_congr_ae (hrepS.mono fun y hy => by simp only [hy])
    _ ≤ ∫ x in S, (2 * F x + 2 * F (coordReflect 0 (L / 2) x)) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hGi.integrableOn
          ((ae_restrict_mem hS).mono fun x hx => hpt x hx)
    _ ≤ ∫ x, (2 * F x + 2 * F (coordReflect 0 (L / 2) x)) :=
        setIntegral_le_integral hGi (ae_of_all _ fun x => by
          have := hF0 x; have := hF0 (coordReflect 0 (L / 2) x); positivity)
    _ = 4 * ‖h1ValLp L w‖ ^ 2 := by
        have hFρ' : Integrable (fun x => F (coordReflect 0 (L / 2) x)) := hFρ
        rw [integral_add (hFi.const_mul 2) (hFρ'.const_mul 2), integral_const_mul,
          integral_const_mul, hFtot, hFρtot]; ring

/-! ## The cut-off representative and its bounds -/

/-- The cut-off: `1` on `edgeN L R₀ β β`, support inside `reflO L ((R₀ + L/2)/2) β`. -/
def edgeCut (L R₀ β : ℝ) (x : R3) : ℝ :=
  band (L / 2 - (L / 2 - R₀) / 4) (L / 2 + (L / 2 - R₀) / 4) ((L / 2 - R₀) / 8) (x 0) *
    band (-L / 2 + β) (L / 2 - 3 * β) (β / 2) (x 1) *
    band (-L / 2 + β) (L / 2 - β) (β / 2) (x 2)

/-- The inner box, at distance `β/2` inside `edgeN L R₀ β β`. -/
def edgeIn (L R₀ β : ℝ) : Set R3 :=
  edgeBox L ((L / 2 - R₀) / 4 - β / 2) (-L / 2 + 3 * β / 2) (L / 2 - 7 * β / 2) (L / 2 - 3 * β / 2)

theorem edgeN_eq_edgeBox (L R₀ β : ℝ) :
    edgeN L R₀ β β = edgeBox L ((L / 2 - R₀) / 4) (-L / 2 + β) (L / 2 - 3 * β) (L / 2 - β) := rfl

theorem contDiff_edgeCut (L R₀ β : ℝ) : ContDiff ℝ ∞ (edgeCut L R₀ β) := by
  have c0 : ContDiff ℝ ∞ (fun x : R3 => x 0) := by fun_prop
  have c1 : ContDiff ℝ ∞ (fun x : R3 => x 1) := by fun_prop
  have c2 : ContDiff ℝ ∞ (fun x : R3 => x 2) := by fun_prop
  exact (((contDiff_band _ _ _).comp c0).mul ((contDiff_band _ _ _).comp c1)).mul
    ((contDiff_band _ _ _).comp c2)

theorem abs_edgeCut_le (L R₀ β : ℝ) (x : R3) : |edgeCut L R₀ β x| ≤ 1 := by
  unfold edgeCut
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (band_nonneg _ _ _ _) (band_nonneg _ _ _ _))
    (band_nonneg _ _ _ _))]
  refine (mul_le_mul (mul_le_mul (band_le_one _ _ _ _) (band_le_one _ _ _ _)
    (band_nonneg _ _ _ _) zero_le_one) (band_le_one _ _ _ _) (band_nonneg _ _ _ _)
    (by norm_num)).trans ?_
  norm_num

theorem edgeCut_eq_one {R₀ β : ℝ} (hR₀L : R₀ < L / 2) (hβ : 0 < β) {x : R3}
    (hx : x ∈ edgeN L R₀ β β) : edgeCut L R₀ β x = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have h0' := abs_lt.1 h0
  have h3' := abs_lt.1 h3
  unfold edgeCut
  rw [band_eq_one (by linarith) (by linarith) (by linarith), band_eq_one (half_pos hβ) h1.le h2.le,
    band_eq_one (half_pos hβ) (by linarith) (by linarith), one_mul, one_mul]

theorem tsupport_edgeCut_subset {R₀ β : ℝ} (hR₀L : R₀ < L / 2) (hβ : 0 < β) :
    tsupport (edgeCut L R₀ β) ⊆ reflO L ((R₀ + L / 2) / 2) β := by
  intro x hx
  have hw : 0 < (L / 2 - R₀) / 8 := by linarith
  have hA := tsupport_mul_subset_left (f := fun x : R3 =>
    band (L / 2 - (L / 2 - R₀) / 4) (L / 2 + (L / 2 - R₀) / 4) ((L / 2 - R₀) / 8) (x 0) *
      band (-L / 2 + β) (L / 2 - 3 * β) (β / 2) (x 1)) hx
  have hC := tsupport_mul_subset_right (g := fun x : R3 =>
    band (-L / 2 + β) (L / 2 - β) (β / 2) (x 2)) hx
  have hA0 := tsupport_mul_subset_left hA
  have hB0 := tsupport_mul_subset_right hA
  obtain ⟨k0a, k0b⟩ := tsupport_band_subset hw
    (tsupport_comp_subset_preimage _ (continuous_coord 0) hA0)
  obtain ⟨k1a, k1b⟩ := tsupport_band_subset (half_pos hβ)
    (tsupport_comp_subset_preimage _ (continuous_coord 1) hB0)
  obtain ⟨k2a, k2b⟩ := tsupport_band_subset (half_pos hβ)
    (tsupport_comp_subset_preimage _ (continuous_coord 2) hC)
  change (R₀ + L / 2) / 2 < x 0 ∧ x 0 < L - (R₀ + L / 2) / 2 ∧ -L / 2 < x 1 ∧
    x 1 < L / 2 - 2 * β ∧ |x 2| < L / 2
  refine ⟨by linarith, by linarith, by linarith, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩

theorem closedBall_subset_edgeN {R₀ β : ℝ} {x : R3} (hx : x ∈ edgeIn L R₀ β) :
    closedBall x (β / 2) ⊆ edgeN L R₀ β β := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  rw [edgeN_eq_edgeBox]
  exact closedBall_subset_edgeBox (by linarith) (by linarith) (by linarith) (by linarith)

/-- The pointwise bound at radius `β/4` from `‖w‖_{L²} ≤ G`. -/
def edgeMs (β G : ℝ) : ℝ :=
  ((β / 4) ^ 3 * radInt)⁻¹ * Real.sqrt ((β / 4) ^ 3 * unitVol * (4 * G ^ 2))

/-- The `C³` bound on `edgeIn`. -/
def edgeUB (β G : ℝ) : ℝ := max 1 (24 * gradC / (β / 4)) ^ 3 * edgeMs β G

theorem edgeMs_mono {β G G' : ℝ} (hβ : 0 < β) (hG : 0 ≤ G) (hGG : G ≤ G') :
    edgeMs β G ≤ edgeMs β G' := by
  unfold edgeMs
  have := radInt_pos
  have := unitVol_pos
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have : G ^ 2 ≤ G' ^ 2 := pow_le_pow_left₀ hG hGG 2
  have h3 : 0 ≤ (β / 4) ^ 3 * unitVol := by positivity
  nlinarith

theorem edgeUB_mono {β G G' : ℝ} (hβ : 0 < β) (hG : 0 ≤ G) (hGG : G ≤ G') :
    edgeUB β G ≤ edgeUB β G' :=
  mul_le_mul_of_nonneg_left (edgeMs_mono hβ hG hGG) (by positivity)

theorem edgeUB_nonneg {β G : ℝ} (hβ : 0 < β) : 0 ≤ edgeUB β G := by
  unfold edgeUB edgeMs
  have := radInt_pos
  positivity

/-- **The cut-off representative.** `U = ψ W` is globally smooth, equals `W` near every point of
`edgeN L R₀ β β`, and has `‖D^i U‖ ≤ edgeUB β ‖w‖` on `edgeIn L R₀ β` for `i ≤ 3`. -/
theorem exists_edge_rep {R₀ β : ℝ} (hR₀ : -L / 2 < R₀) (hR₀L : R₀ < L / 2) (hβ : 0 < β)
    (w : H1Box3 L) {W : R3 → ℝ}
    (hWc : ∀ x ∈ reflO L ((R₀ + L / 2) / 2) β, ContDiffAt ℝ ∞ W x)
    (hWΔ : ∀ x ∈ reflO L ((R₀ + L / 2) / 2) β, Δ W x = 0)
    (hrep : ∀ᵐ y ∂(volume.restrict (reflO L ((R₀ + L / 2) / 2) β)),
      W y = oddRefl 0 (L / 2) (val0 w) y) :
    ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧ (∀ x ∈ edgeN L R₀ β β, U =ᶠ[𝓝 x] W) ∧
      ∀ x ∈ edgeIn L R₀ β, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i U x‖ ≤ edgeUB β ‖h1ValLp L w‖ := by
  set O := reflO L ((R₀ + L / 2) / 2) β with hO
  set E := edgeN L R₀ β β with hE
  have hR₁ : -L / 2 < (R₀ + L / 2) / 2 := by linarith
  have hEO : E ⊆ O := edgeN_subset_reflO hβ.le hβ.le
  set ψ := edgeCut L R₀ β with hψdef
  have hψ : ContDiff ℝ ∞ ψ := contDiff_edgeCut L R₀ β
  have hψO : tsupport ψ ⊆ O := tsupport_edgeCut_subset hR₀L hβ
  have hψev : ∀ x ∈ E, ψ =ᶠ[𝓝 x] fun _ => 1 := fun x hx =>
    Filter.mem_of_superset ((isOpen_edgeN L R₀ β β).mem_nhds hx) fun y hy =>
      edgeCut_eq_one hR₀L hβ hy
  set U : R3 → ℝ := fun x => ψ x * W x with hUdef
  have hU : ContDiff ℝ ∞ U := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport ψ
    · exact hψ.contDiffAt.mul (hWc x (hψO hx))
    · have h0 : ψ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      exact h0.mono fun y hy => by simp only [hUdef] at hy ⊢; rw [hy, zero_mul]
  have hUW : ∀ x ∈ E, U =ᶠ[𝓝 x] W := fun x hx =>
    (hψev x hx).mono fun y hy => by simp only [hUdef] at hy ⊢; rw [hy, one_mul]
  have hΔU : ∀ x ∈ E, Δ U x = 0 := fun x hx => by
    rw [(laplacian_congr_nhds (hUW x hx)).self_of_nhds]; exact hWΔ x (hEO hx)
  have hEo : IsOpen E := isOpen_edgeN L R₀ β β
  set r := β / 4 with hr
  have hr0 : 0 < r := by positivity
  -- the pointwise bound
  have hsup : ∀ y, closedBall y r ⊆ E → |U y| ≤ edgeMs β ‖h1ValLp L w‖ := by
    intro y hy
    have hmv := abs_le_of_harmonic hU hEo hΔU hr0 hy
    have hcs := integral_abs_le_sqrt hU.continuous y r
    rw [volume_real_closedBall _ hr0.le] at hcs
    have hWcont : ContinuousOn W (closedBall y r) := fun z hz =>
      (hWc z (hEO (hy hz))).continuousAt.continuousWithinAt
    have hW2 : IntegrableOn (fun z => W z ^ 2) (closedBall y r) :=
      (hWcont.pow 2).integrableOn_compact (isCompact_closedBall y r)
    have hUW2 : ∫ z in closedBall y r, U z ^ 2 ≤ ∫ z in closedBall y r, W z ^ 2 := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hW2 (ae_of_all _ fun z => ?_)
      have h1 := abs_edgeCut_le L R₀ β z
      change (ψ z * W z) ^ 2 ≤ W z ^ 2
      rw [mul_pow]
      have : ψ z ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (ψ z)]
      nlinarith [sq_nonneg (W z)]
    have hW4 := setIntegral_sq_le_of_oddRefl hR₁ hβ.le w hrep measurableSet_closedBall
      (hy.trans hEO)
    have hc : 0 ≤ ((β / 4) ^ 3 * radInt)⁻¹ := by have := radInt_pos; positivity
    refine hmv.trans (mul_le_mul_of_nonneg_left (hcs.trans (Real.sqrt_le_sqrt ?_)) hc)
    have := unitVol_pos
    exact mul_le_mul_of_nonneg_left (hUW2.trans hW4) (by positivity)
  refine ⟨U, hU, hUW, fun x hx i hi => ?_⟩
  have hx2 := closedBall_subset_edgeN hx
  have hb1 : closedBall x r ⊆ E := (closedBall_subset_closedBall (by linarith)).trans hx2
  have hM : ∀ y ∈ closedBall x r, |U y| ≤ edgeMs β ‖h1ValLp L w‖ := fun y hy =>
    hsup y (fun z hz => hx2 (by
      rw [mem_closedBall] at hy hz ⊢
      linarith [dist_triangle z y x]))
  have key := norm_iteratedFDeriv_le_of_harmonic hEo i hU hΔU hr0 hb1 hM
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by
    unfold edgeMs; have := radInt_pos; positivity))
  have hX : 1 ≤ max 1 (24 * gradC / r) := le_max_left _ _
  have hb : 6 * gradC * ((i : ℝ) + 1) / r ≤ max 1 (24 * gradC / r) := by
    refine le_trans ?_ (le_max_right _ _)
    have hi' : (i : ℝ) + 1 ≤ 4 := by exact_mod_cast Nat.succ_le_succ hi
    have := gradC_nonneg
    rw [div_le_div_iff_of_pos_right hr0]
    nlinarith
  have hb0 : 0 ≤ 6 * gradC * ((i : ℝ) + 1) / r := by have := gradC_nonneg; positivity
  calc (6 * gradC * ((i : ℝ) + 1) / r) ^ i ≤ max 1 (24 * gradC / r) ^ i :=
        pow_le_pow_left₀ hb0 hb i
    _ ≤ max 1 (24 * gradC / r) ^ 3 := pow_le_pow_right₀ hX hi

end MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D
