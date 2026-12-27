/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.HookeBianchiChristoffelElasticRigidity3D

/-!
# 3D Order-4 Longitudinal X-Ray Transform `I₄`, 5-Angle Solenoidal Cap Reconstruction & End-to-End
  21-Moduli Triclinic Hooke Elastic Disjoint-Patch Closure (Rung 16)

This module establishes **Rung 16** of the `BDRY-RIGIDITY-3D-PARTIAL` flagship stack, closing the
longitudinal 4-tensor channel `S⁴(C)` directly from open-cap directional qP X-ray data `I₄(C)` so
that **all 21 (`81`-entry) 3D triclinic Hooke stiffness moduli** are recovered end-to-end with
squared-logarithmic `O(1 / (log(1 / η))²)` stability and exact pointwise uniqueness from
strictly limited-aperture / disjoint-patch ray data:

1. **3D Order-4 Longitudinal qP X-Ray Transform `rayTransform4`, 3D Order-4 Fourier-Slice Identity &
   Order-4 Sharafutdinov Potential-Solenoidal `L²(ℝ³)` Pythagoras (`Section 1`):**
   - `SymTensor4C3D`, `realHookeToSymTensor4`, `IsTotallySym4PtR3D`, `IsTotallySym4PtC3D`,
     `quarticFormC3D`, and `rayTransform4` (`I₄ f x θ = ∫_{ℝ} ∑ f_{ijkl}(x + t θ) θ_i θ_j θ_k θ_l`).
   - `rayTransform4_skewHooke4_eq_zero`: proves `I₄(W(C)) ≡ 0` and `I₄(C) = I₄(S⁴(C))` for every
     4-tensor field `C : HookeField3D`.
   - `fourier_rayTransform4_eq_3D` & `fourier_slice_quarticFormC3D_le_of_rayTransform4_le`:
     **3D Order-4 Fourier-Slice Theorem** and transverse box slice estimate
     `‖quarticFormC3D (𝓕 f ξ) θ θ θ θ‖ ≤ 4 R_0² δ_ray` (`ξ ⊥ θ`).
   - `symGrad3To4_3D`
     (`(d^s T)_{ijkl} = (∂_i T_{jkl} + ∂_j T_{ikl} + ∂_k T_{ijl} + ∂_l T_{ijk}) / 4`),
     `IsDivFreeSym4_3D` (`∑_l ∂_l S_{ijkl} = 0`), **`rayTransform4_symGrad3To4_eq_zero_3D`**
     (`d^s T ∈ ker I₄`), and **`sym4_solenoidal_symGrad3To4_L2_pythagoras_3D`**
     (`‖S_sol + d^s T‖²_{L²} = ‖S_sol‖²_{L²} + ‖d^s T‖²_{L²}`).

2. **5-Angle Great-Circle Order-4 Solenoidal Entry Reconstruction (`256 / α⁶`), Equatorial-to-Ball
   Hadamard Continuation & Open-Cap Squared-Log Stability (`Section 2`):**
   - `solenoidal_five_angle_sym4_entry_bound_3D`: recovers all `81` entries of any
     Fourier-solenoidal totally symmetric 4-tensor `M` (`M · b_2 = 0`) from **5 unit probe
     directions** `b 0, cos α • b 0 ± sin α • b 1, cos (2α) • b 0 ± sin (2α) • b 1` (`0 < α ≤ 1/4`)
     with explicit algebraic Lipschitz constant **`256 / α⁶`**!
   - `equatorial_belt_fourier_sym4_bound_3D`, `fourier_solenoidal_of_divFreeSym4_3D`,
     `solenoidal_sym4_open_cap_rayTransform4_log_stability_3D`, &
     `solenoidal_sym4_open_cap_rayTransform4_exact_uniqueness_3D`.

3. **End-to-End 21-Moduli 3D Triclinic Hooke Disjoint-Patch Squared-Log Stability, Exact Uniqueness
   & Non-Vacuous Order-4 Potential Kernel Obstruction (`Section 3`):**
   - `end_to_end_21moduli_hooke_disjoint_patch_log_stability_3D` &
     `end_to_end_21moduli_hooke_open_cap_exact_uniqueness_3D`: **Complete 21-moduli (`81`-entry)
     triclinic Hooke recovery directly from open-cap `I₄(C)` + `I₂(K(C))` / disjoint-patch
     travel-time data**!
   - `concrete_order4_potential_symGrad3To4_kernel_obstruction_3D`: non-vacuous smooth compactly
     supported totally symmetric 4-tensor potential `S_pot = d^s(∇³ ψ) ≠ 0` with `I₄(S_pot) ≡ 0`.
-/

@[expose] public section

open MeasureTheory Metric Set Real Matrix Filter FourierTransform
open scoped BigOperators RealInnerProductSpace Topology ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.NearFlatBoundaryRigidityCalibration3D
open MathlibExt.Analysis.Scattering.DisjointPatchBoundaryRigidityStability3D
open MathlibExt.Analysis.Scattering.GaugeFreeSaintVenantBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.ConformalWaveSpeedBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.RandersMagneticBoundaryActionRigidity3D
open MathlibExt.Analysis.Scattering.NonSimpleBoundaryRigidityObstruction3D
open MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.TransverselyIsotropicSeismicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.GeneralAxisTransverselyIsotropicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.OrthotropicSeismicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.FullAnisotropicHarmonicGaugeBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.FullRandersAnisotropicHarmonicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.DiscreteSensorArrayRandersBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicBoundaryRigidityGrandMasterClosure3D
open MathlibExt.Analysis.Scattering.HookeBianchiChristoffelElasticRigidity3D

namespace MathlibExt.Analysis.Scattering.Order4LongitudinalRayTransformHookeClosure3D

/-! ## Section 1: 3D Order-4 Longitudinal qP X-Ray Transform `rayTransform4`, 3D Order-4
    Fourier-Slice Identity & Order-4 Potential-Solenoidal `L²(ℝ³)` Pythagoras -/

/-- Pointwise complex 4-tensor `(Fin 3)⁴ → ℂ`. -/
abbrev Tensor4PtC3D : Type := Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ

/-- Spatially varying complex 4-tensor field on `ℝ³`. -/
abbrev SymTensor4C3D : Type := R3 → Tensor4PtC3D

/-- Complexification of a real 4-tensor field `C : HookeField3D`. -/
def realHookeToSymTensor4 (C : HookeField3D) : SymTensor4C3D :=
  fun z i j k l => ((C z i j k l : ℝ) : ℂ)

/-- Total 4-index symmetry for a real 4-tensor (`15` independent components in `ℝ³`), generated by
the three adjacent transpositions `(0 ↔ 1)`, `(1 ↔ 2)`, `(2 ↔ 3)`. -/
def IsTotallySym4PtR3D (S : Tensor4Pt3D) : Prop :=
  (∀ i j k l : Fin 3, S j i k l = S i j k l) ∧
  (∀ i j k l : Fin 3, S i k j l = S i j k l) ∧
  (∀ i j k l : Fin 3, S i j l k = S i j k l)

/-- Total 4-index symmetry for a complex 4-tensor (`15` independent components in `ℂ³`). -/
def IsTotallySym4PtC3D (M : Tensor4PtC3D) : Prop :=
  (∀ i j k l : Fin 3, M j i k l = M i j k l) ∧
  (∀ i j k l : Fin 3, M i k j l = M i j k l) ∧
  (∀ i j k l : Fin 3, M i j l k = M i j k l)

/-- Every Hooke tensor's 4-symmetrization `symHooke4Pt3D C` is totally symmetric across all 4
indices (`IsTotallySym4PtR3D`). -/
theorem isTotallySym4PtR3D_symHooke4Pt3D {C : Tensor4Pt3D} (hC : IsHookeTensorPt3D C) :
    IsTotallySym4PtR3D (symHooke4Pt3D C) := by
  rcases hC with ⟨h1, h2, h3⟩
  refine ⟨fun i j k l => ?_, fun i j k l => ?_, fun i j k l => ?_⟩
  · unfold symHooke4Pt3D
    have e1 : C j i k l = C i j k l := h1 i j k l
    have e2 : C j k l i = C i l j k := by rw [h3 l i j k, h1 i l j k]
    have e3' : C j l i k = C i k l j := by rw [h3 i k j l, ← h2 i k j l]
    rw [e1, e2, e3']; ring
  · unfold symHooke4Pt3D
    rw [h2 i k l j, h2 i j k l, h2 i l j k]; ring
  · unfold symHooke4Pt3D
    rw [h2 i j k l, h2 i l j k, h2 i k l j]; ring

/-- Complex multilinear 4-form `M(u₁, u₂, u₃, u₄) = ∑_{i,j,k,l} M_{ijkl} u₁_i u₂_j u₃_k u₄_l`. -/
noncomputable def quarticFormC3D (M : Tensor4PtC3D) (u₁ u₂ u₃ u₄ : R3) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
    M i j k l * (u₁ i : ℂ) * (u₂ j : ℂ) * (u₃ k : ℂ) * (u₄ l : ℂ)

/-- **3D Order-4 Longitudinal X-Ray Transform `I₄`:**
`(I₄ f)(x, θ) = ∫_{-∞}^{∞} ∑_{i,j,k,l} f_{ijkl}(x + t θ) θ_i θ_j θ_k θ_l dt`. -/
noncomputable def rayTransform4 (f : SymTensor4C3D) (x θ : R3) : ℂ :=
  ∫ t : ℝ, quarticFormC3D (f (x + t • θ)) θ θ θ θ

/-- **Exact Order-4 X-Ray Invisibility of the 6-Parameter Skew-Hooke Complement `W(C)`:**
For every 4-tensor field `C : HookeField3D` and every line `(x, θ) ∈ ℝ³ × ℝ³`:
1. `rayTransform4 (realHookeToSymTensor4 (fun z => skewHooke4Pt3D (C z))) x θ = 0`, and
2. `rayTransform4 (realHookeToSymTensor4 C) x θ =
      rayTransform4 (realHookeToSymTensor4 (fun z => symHooke4Pt3D (C z))) x θ`! -/
theorem rayTransform4_skewHooke4_eq_zero (C : HookeField3D) (x θ : R3) :
    rayTransform4 (realHookeToSymTensor4 (fun z => skewHooke4Pt3D (C z))) x θ = 0 ∧
    rayTransform4 (realHookeToSymTensor4 C) x θ =
      rayTransform4 (realHookeToSymTensor4 (fun z => symHooke4Pt3D (C z))) x θ := by
  have hpt : ∀ z : R3,
      quarticFormC3D (realHookeToSymTensor4 (fun y => skewHooke4Pt3D (C y)) z) θ θ θ θ = 0 ∧
      quarticFormC3D (realHookeToSymTensor4 C z) θ θ θ θ =
        quarticFormC3D (realHookeToSymTensor4 (fun y => symHooke4Pt3D (C y)) z) θ θ θ θ :=
    fun z => by
      have hreal := longitudinalQuarticPt3D_skewHooke4_eq_zero (C z) θ
      have hcast : ∀ T : Tensor4Pt3D,
          quarticFormC3D (fun i j k l => ((T i j k l : ℝ) : ℂ)) θ θ θ θ =
            ((longitudinalQuarticPt3D T θ : ℝ) : ℂ) := fun T => by
        unfold quarticFormC3D longitudinalQuarticPt3D
        push_cast; rfl
      refine ⟨?_, ?_⟩
      · change quarticFormC3D (fun i j k l => ((skewHooke4Pt3D (C z) i j k l : ℝ) : ℂ))
          θ θ θ θ = 0
        rw [hcast, hreal.1, Complex.ofReal_zero]
      · change quarticFormC3D (fun i j k l => ((C z i j k l : ℝ) : ℂ)) θ θ θ θ =
          quarticFormC3D (fun i j k l => ((symHooke4Pt3D (C z) i j k l : ℝ) : ℂ)) θ θ θ θ
        rw [hcast, hcast, hreal.2]
  constructor
  · unfold rayTransform4
    exact integral_eq_zero_of_ae (Eventually.of_forall fun t => (hpt (x + t • θ)).1)
  · unfold rayTransform4
    exact integral_congr_ae (Eventually.of_forall fun t => (hpt (x + t • θ)).2)

/-- **3D Order-4 Fourier-Slice Theorem (`I₄` → `𝓕 f` on `θ^⊥`):**
For any componentwise integrable `f : SymTensor4C3D`, orthonormal basis `b` with `b 2 = θ`, and
`⟪ξ, b 2⟫ = 0`, integrating `rayTransform4 f (y₀ b₀ + y₁ b₁) (b 2)` against
`𝐞(-⟪y₀ b₀ + y₁ b₁, ξ⟫)` over `ℝ²` yields `quarticFormC3D (𝓕 f ξ) (b 2) (b 2) (b 2) (b 2)`! -/
theorem fourier_rayTransform4_eq_3D {f : SymTensor4C3D}
    (hf : ∀ i j k l : Fin 3, Integrable (fun x => f x i j k l) volume)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {ξ : R3} (hξ : ⟪ξ, b 2⟫ = 0) :
    ∫ y : Fin 2 → ℝ,
        (Real.fourierChar (-⟪y 0 • b 0 + y 1 • b 1, ξ⟫) : ℂ) *
          rayTransform4 f (y 0 • b 0 + y 1 • b 1) (b 2) =
      quarticFormC3D (fun i j k l => 𝓕 (fun x => f x i j k l) ξ) (b 2) (b 2) (b 2) (b 2) := by
  let g : R3 → ℂ := fun x => quarticFormC3D (f x) (b 2) (b 2) (b 2) (b 2)
  have hg_int : Integrable g volume :=
    integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ =>
          integrable_finsetSum _ fun l _ =>
            ((((hf i j k l).mul_const _).mul_const _).mul_const _).mul_const _
  have hslice := fourier_scalarRayTransform_eq_3D hg_int b hξ
  have heq : (fun y : Fin 2 → ℝ =>
      (Real.fourierChar (-⟪y 0 • b 0 + y 1 • b 1, ξ⟫) : ℂ) *
        rayTransform4 f (y 0 • b 0 + y 1 • b 1) (b 2)) =
      fun y => (Real.fourierChar (-⟪y 0 • b 0 + y 1 • b 1, ξ⟫) : ℂ) *
        scalarRayTransform g (y 0 • b 0 + y 1 • b 1) (b 2) := rfl
  rw [heq, hslice]
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, g, quarticFormC3D]
  change ∫ x : R3, (Real.fourierChar (-⟪x, ξ⟫) : ℂ) *
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        f x i j k l * (b 2 i : ℂ) * (b 2 j : ℂ) * (b 2 k : ℂ) * (b 2 l : ℂ)) = _
  simp_rw [Finset.mul_sum]
  have hi : ∀ i j k l : Fin 3, Integrable (fun x : R3 =>
      (Real.fourierChar (-⟪x, ξ⟫) : ℂ) *
        (f x i j k l * (b 2 i : ℂ) * (b 2 j : ℂ) * (b 2 k : ℂ) * (b 2 l : ℂ))) volume :=
    fun i j k l => by
      let hterm := ((((hf i j k l).mul_const (b 2 i : ℂ)).mul_const (b 2 j : ℂ)).mul_const
        (b 2 k : ℂ)).mul_const (b 2 l : ℂ)
      refine hterm.norm.mono'
        ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_neg.comp
          (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
          hterm.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          have : ‖(Real.fourierChar (-⟪x, ξ⟫) : ℂ)‖ = 1 := Circle.norm_coe _
          rw [norm_mul, this, one_mul])
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ =>
        integrable_finsetSum _ fun l _ => hi i j k l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => hi i j k l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => hi i j k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hi i j k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hassoc : (fun x : R3 =>
      (Real.fourierChar (-⟪x, ξ⟫) : ℂ) *
        (f x i j k l * (b 2 i : ℂ) * (b 2 j : ℂ) * (b 2 k : ℂ) * (b 2 l : ℂ))) =
      fun x => ((Real.fourierChar (-⟪x, ξ⟫) : ℂ) * f x i j k l) *
        ((b 2 i : ℂ) * (b 2 j : ℂ) * (b 2 k : ℂ) * (b 2 l : ℂ)) :=
    funext fun _ => by ring
  rw [hassoc, integral_mul_const]
  ring

/-- **Transverse Box Order-4 Fourier-Slice Bound (`‖quarticFormC3D (𝓕 f ξ) θ θ θ θ‖ ≤ 4 R_0² δ`):**
For any continuous `f : SymTensor4C3D` vanishing outside `closedBall 0 R_0` (`0 < R_0`), unit
direction `θ`, and `ξ ⊥ θ`, `‖rayTransform4 f x θ‖ ≤ δ_ray` on `θ^⊥` implies
`‖quarticFormC3D (fun i j k l => 𝓕 (fun z => f z i j k l) ξ) θ θ θ θ‖ ≤ 4 * R_0 ^ 2 * δ_ray`! -/
theorem fourier_slice_quarticFormC3D_le_of_rayTransform4_le {R_0 δ_ray : ℝ}
    (hR0 : 0 < R_0) (_hδ_nn : 0 ≤ δ_ray)
    {f : SymTensor4C3D} (hf_c : ∀ i j k l : Fin 3, Continuous (fun z => f z i j k l))
    (hsupp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, f z i j k l = 0)
    {θ ξ : R3} (hθ : ‖θ‖ = 1) (hξ : ⟪ξ, θ⟫ = 0)
    (hray : ∀ x : R3, ⟪θ, x⟫ = 0 → ‖rayTransform4 f x θ‖ ≤ δ_ray) :
    ‖quarticFormC3D (fun i j k l => 𝓕 (fun z => f z i j k l) ξ) θ θ θ θ‖ ≤
      4 * R_0 ^ 2 * δ_ray := by
  have hf_int : ∀ i j k l : Fin 3, Integrable (fun z => f z i j k l) volume := fun i j k l => by
    have hcs : HasCompactSupport (fun z => f z i j k l) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (hsupp z (not_le.mp hgt) i j k l)
    exact (hf_c i j k l).integrable_of_hasCompactSupport hcs
  have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
  have hs : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ => θ)) := by
    refine ⟨fun _ => by simpa using hθ, fun i j hij => ?_⟩
    exfalso; exact hij (Subtype.ext (i.2.trans j.2.symm))
  obtain ⟨c, hc⟩ := hs.exists_orthonormalBasis_extension_of_card_eq hcard
  have hc2 : c 2 = θ := hc 2 (Set.mem_singleton 2)
  have hslice := fourier_rayTransform4_eq_3D hf_int c (by rwa [hc2])
  rw [← hc2, ← hslice]
  have hc2_norm : ‖c 2‖ = 1 := c.orthonormal.1 2
  have horth_y : ∀ y : Fin 2 → ℝ, ⟪c 2, y 0 • c 0 + y 1 • c 1⟫ = 0 := fun y => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      c.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
      c.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
    ring
  have hray_c : Continuous (fun y : Fin 2 → ℝ =>
      rayTransform4 f (y 0 • c 0 + y 1 • c 1) (c 2)) := by
    have hfin_eq : (fun y : Fin 2 → ℝ => rayTransform4 f (y 0 • c 0 + y 1 • c 1) (c 2)) =
        fun y => ∫ t in Set.Icc (-R_0) R_0,
          quarticFormC3D (f ((y 0 • c 0 + y 1 • c 1) + t • c 2)) (c 2) (c 2) (c 2) (c 2) := by
      funext y; unfold rayTransform4
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-R_0) R_0)
        fun t ht => ?_).symm
      have hgt : R_0 < |t| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with hlt | hgt'
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hnsq : R_0 ^ 2 < ‖(y 0 • c 0 + y 1 • c 1) + t • c 2‖ ^ 2 := by
        rw [norm_add_smul_orth_sq hc2_norm (horth_y y) t]
        have ht2 : R_0 ^ 2 < t ^ 2 := by
          have h1 := pow_lt_pow_left₀ hgt hR0.le two_ne_zero
          rwa [sq_abs] at h1
        nlinarith [sq_nonneg ‖y 0 • c 0 + y 1 • c 1‖]
      have hnorm : R_0 < ‖(y 0 • c 0 + y 1 • c 1) + t • c 2‖ := by
        nlinarith [norm_nonneg ((y 0 • c 0 + y 1 • c 1) + t • c 2), hR0, hnsq]
      unfold quarticFormC3D
      simp [hsupp _ hnorm]
    rw [hfin_eq]
    have hpt : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
        (p.1 0 • c 0 + p.1 1 • c 1) + p.2 • c 2) :=
      (((continuous_apply 0).comp continuous_fst).smul continuous_const |>.add
        (((continuous_apply 1).comp continuous_fst).smul continuous_const)).add
        (continuous_snd.smul continuous_const)
    have hjoint : Continuous (Function.uncurry fun (y : Fin 2 → ℝ) (t : ℝ) =>
        quarticFormC3D (f ((y 0 • c 0 + y 1 • c 1) + t • c 2)) (c 2) (c 2) (c 2) (c 2)) := by
      change Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          f ((p.1 0 • c 0 + p.1 1 • c 1) + p.2 • c 2) i j k l *
            (c 2 i : ℂ) * (c 2 j : ℂ) * (c 2 k : ℂ) * (c 2 l : ℂ))
      exact continuous_finsetSumC3D Finset.univ fun i _ =>
        continuous_finsetSumC3D Finset.univ fun j _ =>
          continuous_finsetSumC3D Finset.univ fun k _ =>
            continuous_finsetSumC3D Finset.univ fun l _ =>
              (((((hf_c i j k l).comp hpt).mul continuous_const).mul continuous_const).mul
                continuous_const).mul continuous_const
    exact continuous_parametric_integral_of_continuous (μ := volume) hjoint isCompact_Icc
  let K : Set (Fin 2 → ℝ) := Set.univ.pi (fun _ : Fin 2 => Set.Icc (-R_0) R_0)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_vol : (volume : Measure (Fin 2 → ℝ)) K = ENNReal.ofReal (4 * R_0 ^ 2) := by
    dsimp only [K]; rw [volume_pi_pi]
    simp only [Fin.prod_univ_two, Real.volume_Icc]
    have h2 : R_0 - -R_0 = 2 * R_0 := by ring
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hK_fin : (volume : Measure (Fin 2 → ℝ)) K ≠ ⊤ := by
    rw [hK_vol]; exact ENNReal.ofReal_ne_top
  have hray_supp : ∀ y : Fin 2 → ℝ, y ∉ K →
      rayTransform4 f (y 0 • c 0 + y 1 • c 1) (c 2) = 0 := fun y hy => by
    unfold rayTransform4
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    have hout : R_0 < |y 0| ∨ R_0 < |y 1| := by
      by_contra hle; push Not at hle; apply hy; intro k _; fin_cases k
      · exact abs_le.mp hle.1
      · exact abs_le.mp hle.2
    have hy_sq : ‖y 0 • c 0 + y 1 • c 1‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
      have hc10 : ⟪c 1, y 0 • c 0⟫ = 0 := by
        rw [real_inner_smul_right, c.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero]
      rw [norm_add_smul_orth_sq (c.orthonormal.1 1) hc10 (y 1), norm_smul, Real.norm_eq_abs,
        c.orthonormal.1 0, mul_one, sq_abs]
    have hy_gt : R_0 ^ 2 < (y 0) ^ 2 + (y 1) ^ 2 := by
      rcases hout with h0 | h1
      · have h1' := pow_lt_pow_left₀ h0 hR0.le two_ne_zero; rw [sq_abs] at h1'
        nlinarith [sq_nonneg (y 1)]
      · have h2' := pow_lt_pow_left₀ h1 hR0.le two_ne_zero; rw [sq_abs] at h2'
        nlinarith [sq_nonneg (y 0)]
    have hnsq : R_0 ^ 2 < ‖(y 0 • c 0 + y 1 • c 1) + t • c 2‖ ^ 2 := by
      rw [norm_add_smul_orth_sq hc2_norm (horth_y y) t, hy_sq]; nlinarith [sq_nonneg t]
    have hnorm : R_0 < ‖(y 0 • c 0 + y 1 • c 1) + t • c 2‖ := by
      nlinarith [norm_nonneg ((y 0 • c 0 + y 1 • c 1) + t • c 2), hR0, hnsq]
    unfold quarticFormC3D; simp [hsupp _ hnorm]
  let G : (Fin 2 → ℝ) → ℂ := fun y =>
    (Real.fourierChar (-⟪y 0 • c 0 + y 1 • c 1, ξ⟫) : ℂ) *
      rayTransform4 f (y 0 • c 0 + y 1 • c 1) (c 2)
  have hG_cont : Continuous G := by
    have hlin_y : Continuous (fun y : Fin 2 → ℝ => ⟪y 0 • c 0 + y 1 • c 1, ξ⟫) := by
      have heq : (fun y : Fin 2 → ℝ => ⟪y 0 • c 0 + y 1 • c 1, ξ⟫) =
          fun y => ⟪ξ, y 0 • c 0 + y 1 • c 1⟫ := funext fun _ => real_inner_comm ξ _
      rw [heq]
      exact (innerSL ℝ ξ).continuous.comp
        (((continuous_apply 0).smul continuous_const).add
          ((continuous_apply 1).smul continuous_const))
    exact (continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_neg.comp hlin_y))).mul hray_c
  have hG_int_eq : (∫ y : Fin 2 → ℝ, G y) = ∫ y in K, G y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      dsimp only [G]; rw [hray_supp y hy, mul_zero]).symm
  change ‖∫ y : Fin 2 → ℝ, G y‖ ≤ _
  rw [hG_int_eq]
  calc ‖∫ y in K, G y‖
      ≤ ∫ y in K, ‖G y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _y in K, δ_ray := by
        refine setIntegral_mono_on (hG_cont.norm.continuousOn.integrableOn_compact hK_comp)
          (integrableOn_const (hs := hK_fin)) hK_meas fun y _ => ?_
        dsimp only [G]
        rw [norm_mul, Circle.norm_coe, one_mul, hc2]
        exact hray _ (by rw [← hc2]; exact horth_y y)
    _ = 4 * R_0 ^ 2 * δ_ray := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, hK_vol,
          ENNReal.toReal_ofReal (by positivity)]

/-- Spatially varying real 3-tensor field `T : R3 → (Fin 3)³ → ℝ`. -/
abbrev SymTensor3Field3D : Type := R3 → Fin 3 → Fin 3 → Fin 3 → ℝ

/-- **Order-4 Sharafutdinov Potential Operator `symGrad3To4_3D` (`d^s : T³ → T⁴`):**
`(d^s T)_{ijkl}(z) = (∂_i T_{jkl}(z) + ∂_j T_{ikl}(z) + ∂_k T_{ijl}(z) + ∂_l T_{ijk}(z)) / 4`. -/
noncomputable def symGrad3To4_3D (T : SymTensor3Field3D) : HookeField3D :=
  fun z i j k l =>
    (dR3 i (fun y => T y j k l) z +
     dR3 j (fun y => T y i k l) z +
     dR3 k (fun y => T y i j l) z +
     dR3 l (fun y => T y i j k) z) / 4

/-- Classical spatial divergence-free (solenoidal) condition `∑_l ∂_l S_{ijkl}(z) = 0` for a
4-tensor field `S : HookeField3D` on `ℝ³`. -/
def IsDivFreeSym4_3D (S : HookeField3D) : Prop :=
  ∀ (z : R3) (i j k : Fin 3), ∑ l : Fin 3, dR3 l (fun y => S y i j k l) z = 0

/-- **Order-4 Sharafutdinov Potential-Tensor Kernel (`d^s T ∈ ker I₄`):**
For every `C¹` compactly supported 3-tensor field `T : SymTensor3Field3D`
(`supp T ⊂ closedBall 0 R`, `0 < R`),
`rayTransform4 (realHookeToSymTensor4 (symGrad3To4_3D T)) x θ = 0` for every unit direction `θ`
(`‖θ‖ = 1`) and every basepoint `x ∈ ℝ³`! -/
theorem rayTransform4_symGrad3To4_eq_zero_3D {R : ℝ} (hR : 0 < R)
    {T : SymTensor3Field3D}
    (hT_cd : ∀ i j k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => T z i j k))
    (hsupp : ∀ (z : R3), R < ‖z‖ → ∀ i j k : Fin 3, T z i j k = 0)
    (x θ : R3) (hθ : ‖θ‖ = 1) :
    rayTransform4 (realHookeToSymTensor4 (symGrad3To4_3D T)) x θ = 0 := by
  let gR : ℝ → ℝ := fun t =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, T (x + t • θ) i j k * θ i * θ j * θ k
  let gR' : ℝ → ℝ := fun t =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      symGrad3To4_3D T (x + t • θ) i j k l * θ i * θ j * θ k * θ l
  have hderiv : ∀ t : ℝ, HasDerivAt gR (gR' t) t := fun t => by
    have hline : HasDerivAt (fun s : ℝ => x + s • θ) θ t := by
      simpa using ((hasDerivAt_id t).smul_const θ).const_add x
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun k _ => by
          have hT_ijk := ((hT_cd i j k).differentiable one_ne_zero (x + t • θ)).hasFDerivAt
          exact (((hT_ijk.comp_hasDerivAt t hline).mul_const (θ i)).mul_const (θ j)).mul_const
            (θ k)
    refine hsum.congr_deriv ?_
    have hdecomp : θ = ∑ l : Fin 3, (θ l) • e3 l := by
      ext m; simp [e3, EuclideanSpace.basisFun_apply, Pi.single_apply]
    have hfd_exp : ∀ (i j k : Fin 3),
        fderiv ℝ (fun y => T y i j k) (x + t • θ) θ =
          ∑ l : Fin 3, θ l * dR3 l (fun y => T y i j k) (x + t • θ) := fun i j k => by
      let Lf := fderiv ℝ (fun y => T y i j k) (x + t • θ)
      have h1 : Lf θ = Lf (∑ l : Fin 3, (θ l) • e3 l) := congrArg Lf hdecomp
      change Lf θ = _
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_eq_mul]; rfl
    simp_rw [hfd_exp]
    dsimp only [gR', symGrad3To4_3D]
    simp only [Fin.sum_univ_three]
    ring
  let B : ℝ := ‖x‖ + R + 2
  have hB_pos : 0 < B := by positivity
  have hzero_out : ∀ t : ℝ, B ≤ |t| → gR' t = 0 := fun t ht => by
    have hnorm : R < ‖x + t • θ‖ := by
      have h1 : ‖t • θ‖ ≤ ‖x + t • θ‖ + ‖x‖ := by
        simpa using norm_add_le (x + t • θ) (-x)
      rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
      linarith
    have hd0 : ∀ l i j k : Fin 3, dR3 l (fun y => T y i j k) (x + t • θ) = 0 :=
      fun l i j k => dR3_eq_zero_of_outside (fun y hy => hsupp y hy i j k) l hnorm
    dsimp only [gR', symGrad3To4_3D]
    simp [hd0]
  have hcont_gR' : Continuous gR' := by
    have hpt : Continuous (fun t : ℝ => x + t • θ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hd : ∀ l i j k : Fin 3,
        Continuous (fun t : ℝ => dR3 l (fun y => T y i j k) (x + t • θ)) :=
      fun l i j k =>
        ((contDiff_nat_dR3 (m := 0) l
          ((hT_cd i j k) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous).comp hpt
    exact continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        continuous_finsetSum3D Finset.univ fun k _ =>
          continuous_finsetSum3D Finset.univ fun l _ =>
            (((((((hd i j k l).add (hd j i k l)).add (hd k i j l)).add
              (hd l i j k)).div_const 4).mul continuous_const).mul continuous_const).mul
              continuous_const |>.mul continuous_const
  have hint_zero : ∫ t : ℝ, gR' t = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-B) B) (fun t ht => by
      apply hzero_out
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith)]
    rw [← intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont_gR'.intervalIntegrable _ _)]
    have hgB : gR B = 0 := by
      have hnorm : R < ‖x + B • θ‖ := by
        have h1 : ‖B • θ‖ ≤ ‖x + B • θ‖ + ‖x‖ := by
          simpa using norm_add_le (x + B • θ) (-x)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hB_pos, hθ, mul_one] at h1; linarith
      dsimp only [gR]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => by rw [hsupp _ hnorm i j k]; ring
    have hgnB : gR (-B) = 0 := by
      have hnorm : R < ‖x + (-B) • θ‖ := by
        have h1 : ‖(-B) • θ‖ ≤ ‖x + (-B) • θ‖ + ‖x‖ := by
          simpa using norm_add_le (x + (-B) • θ) (-x)
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hB_pos, hθ, mul_one] at h1; linarith
      dsimp only [gR]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => by rw [hsupp _ hnorm i j k]; ring
    rw [hgB, hgnB, sub_self]
  unfold rayTransform4
  have hcast_eq : (fun t : ℝ =>
      quarticFormC3D (realHookeToSymTensor4 (symGrad3To4_3D T) (x + t • θ)) θ θ θ θ) =
      fun t => ((gR' t : ℝ) : ℂ) := funext fun t => by
    unfold quarticFormC3D realHookeToSymTensor4; dsimp only [gR']; push_cast; rfl
  have hiof : (∫ t : ℝ, ((gR' t : ℝ) : ℂ)) = ((∫ t : ℝ, gR' t : ℝ) : ℂ) := integral_ofReal
  rw [hcast_eq, hiof, hint_zero, Complex.ofReal_zero]

/-- **Order-4 Sharafutdinov Solenoidal–Potential `L²(ℝ³)` Orthogonality & Pythagorean Minimum-Norm
Theorem (`⟨S_sol, d^s T⟩_{L²} = 0` & `‖S_sol + d^s T‖²_{L²} = ‖S_sol‖²_{L²} + ‖d^s T‖²_{L²}`):**
For any `C¹` totally symmetric divergence-free 4-tensor `S_sol : HookeField3D` and any `C¹`
compactly supported 3-tensor potential `T : SymTensor3Field3D` (`supp S_sol ⊂ closedBall 0 R_0`,
`0 < R_0`), `S_sol` and `symGrad3To4_3D T` are `L²(ℝ³)`-Frobenius orthogonal! -/
theorem sym4_solenoidal_symGrad3To4_L2_orthogonality_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {S_sol : HookeField3D} {T : SymTensor3Field3D}
    (hS_sym : ∀ z : R3, IsTotallySym4PtR3D (S_sol z))
    (hS_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S_sol z i j k l))
    (hT_cd : ∀ i j k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => T z i j k))
    (hS_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S_sol z i j k l = 0)
    (hS_div0 : IsDivFreeSym4_3D S_sol) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, S_sol z i j k l * symGrad3To4_3D T z i j k l) = 0 := by
  have hperm1 : ∀ z i j k l, S_sol z i j k l = S_sol z j k l i := fun z i j k l => by
    rcases hS_sym z with ⟨s01, s12, s23⟩
    rw [s23 j k i l, s12 j i k l, s01 i j k l]
  have hperm2 : ∀ z i j k l, S_sol z i j k l = S_sol z i k l j := fun z i j k l => by
    rcases hS_sym z with ⟨_, s12, s23⟩
    rw [s23 i k j l, s12 i j k l]
  have hperm3 : ∀ z i j k l, S_sol z i j k l = S_sol z i j l k := fun z i j k l =>
    ((hS_sym z).2.2 i j k l).symm
  have hibp : ∀ (a b c l : Fin 3),
      ∫ z : R3, S_sol z a b c l * dR3 l (fun y => T y a b c) z =
        -∫ z : R3, dR3 l (fun y => S_sol y a b c l) z * T z a b c := fun a b c l =>
    ibp_mul_dR3_eq_neg_dR3_mul_3D hR0 l (hS_cd a b c l) (hT_cd a b c)
      (fun z hz => hS_supp z hz a b c l)
  have hslot4_zero : ∀ (a b c : Fin 3),
      ∑ l : Fin 3, ∫ z : R3, S_sol z a b c l * dR3 l (fun y => T y a b c) z = 0 :=
    fun a b c => by
      simp_rw [hibp a b c]
      rw [Finset.sum_neg_distrib]
      have hint : ∀ l : Fin 3,
          Integrable (fun z : R3 => dR3 l (fun y => S_sol y a b c l) z * T z a b c) volume :=
        fun l => by
          have hdl_c : Continuous (dR3 l (fun y => S_sol y a b c l)) :=
            (contDiff_nat_dR3 (m := 0) l
              ((hS_cd a b c l) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
          have hcs : HasCompactSupport
              (fun z : R3 => dR3 l (fun y => S_sol y a b c l) z * T z a b c) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
              fun z hz => by
                rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
                have hd0 := dR3_eq_zero_of_outside (fun y hy => hS_supp y hy a b c l) l
                  (not_le.mp hgt)
                exact hz (by
                  change dR3 l (fun y => S_sol y a b c l) z * T z a b c = 0
                  rw [hd0, zero_mul])
          exact (hdl_c.mul (hT_cd a b c).continuous).integrable_of_hasCompactSupport hcs
      rw [← conf_integral_finset_sum Finset.univ fun l _ => hint l]
      have h0 : (∫ z : R3, ∑ l : Fin 3, dR3 l (fun y => S_sol y a b c l) z * T z a b c) = 0 := by
        have hfn : (fun z : R3 => ∑ l : Fin 3, dR3 l (fun y => S_sol y a b c l) z * T z a b c) =
            fun _ => 0 := funext fun z => by
          rw [← Finset.sum_mul, hS_div0 z a b c, zero_mul]
        rw [hfn, integral_zero]
      rw [h0, neg_zero]
  have hint_prod : ∀ (i j k l m : Fin 3) (A B C : Fin 3),
      Integrable (fun z : R3 => S_sol z i j k l * dR3 m (fun y => T y A B C) z) volume :=
    fun i j k l m A B C => by
      have hdm_c : Continuous (dR3 m (fun y => T y A B C)) :=
        (contDiff_nat_dR3 (m := 0) m
          ((hT_cd A B C) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
      have hcs : HasCompactSupport
          (fun z : R3 => S_sol z i j k l * dR3 m (fun y => T y A B C) z) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
            exact hz (by
              change S_sol z i j k l * _ = 0
              rw [hS_supp z (not_le.mp hgt) i j k l, zero_mul])
      exact ((hS_cd i j k l).continuous.mul hdm_c).integrable_of_hasCompactSupport hcs
  have hsplit : ∀ i j k l : Fin 3,
      (∫ z : R3, S_sol z i j k l * symGrad3To4_3D T z i j k l) =
        (1 / 4 : ℝ) *
          ((∫ z : R3, S_sol z j k l i * dR3 i (fun y => T y j k l) z) +
           (∫ z : R3, S_sol z i k l j * dR3 j (fun y => T y i k l) z) +
           (∫ z : R3, S_sol z i j l k * dR3 k (fun y => T y i j l) z) +
           (∫ z : R3, S_sol z i j k l * dR3 l (fun y => T y i j k) z)) :=
    fun i j k l => by
      have h1 := hint_prod j k l i i j k l
      have h2 := hint_prod i k l j j i k l
      have h3 := hint_prod i j l k k i j l
      have h4 := hint_prod i j k l l i j k
      have h12 : Integrable (fun z : R3 =>
          S_sol z j k l i * dR3 i (fun y => T y j k l) z +
          S_sol z i k l j * dR3 j (fun y => T y i k l) z) volume := h1.add h2
      have h123 : Integrable (fun z : R3 =>
          (S_sol z j k l i * dR3 i (fun y => T y j k l) z +
           S_sol z i k l j * dR3 j (fun y => T y i k l) z) +
          S_sol z i j l k * dR3 k (fun y => T y i j l) z) volume := h12.add h3
      have hfn : (fun z : R3 => S_sol z i j k l * symGrad3To4_3D T z i j k l) =
          fun z => (1 / 4 : ℝ) *
            (((S_sol z j k l i * dR3 i (fun y => T y j k l) z +
               S_sol z i k l j * dR3 j (fun y => T y i k l) z) +
              S_sol z i j l k * dR3 k (fun y => T y i j l) z) +
             S_sol z i j k l * dR3 l (fun y => T y i j k) z) := funext fun z => by
        unfold symGrad3To4_3D
        rw [← hperm1 z i j k l, ← hperm2 z i j k l, ← hperm3 z i j k l]; ring
      rw [hfn, integral_const_mul, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
  simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum4 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, S_sol z i j k l * dR3 l (fun y => T y i j k) z) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => hslot4_zero i j k
  have hsum1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, S_sol z j k l i * dR3 i (fun y => T y j k l) z) = 0 := by
    have hre : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          ∫ z : R3, S_sol z j k l i * dR3 i (fun y => T y j k l) z) =
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3,
          ∫ z : R3, S_sol z j k l i * dR3 i (fun y => T y j k l) z := by
      calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              ∫ z : R3, S_sol z j k l i * dR3 i (fun y => T y j k l) z)
          = ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              ∫ z : R3, S_sol z j k l i * dR3 i (fun y => T y j k l) z := Finset.sum_comm
        _ = ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, ∑ l : Fin 3,
              ∫ z : R3, S_sol z j k l i * dR3 i (fun y => T y j k l) z :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3,
              ∫ z : R3, S_sol z j k l i * dR3 i (fun y => T y j k l) z :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hre]; exact hsum4
  have hsum2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, S_sol z i k l j * dR3 j (fun y => T y i k l) z) = 0 := by
    have hre : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          ∫ z : R3, S_sol z i k l j * dR3 j (fun y => T y i k l) z) =
        ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
          ∫ z : R3, S_sol z i k l j * dR3 j (fun y => T y i k l) z := by
      calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              ∫ z : R3, S_sol z i k l j * dR3 j (fun y => T y i k l) z)
          = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
              ∫ z : R3, S_sol z i k l j * dR3 j (fun y => T y i k l) z :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
              ∫ z : R3, S_sol z i k l j * dR3 j (fun y => T y i k l) z :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hre]; exact hsum4
  have hsum3 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, S_sol z i j l k * dR3 k (fun y => T y i j l) z) = 0 := by
    have hre : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          ∫ z : R3, S_sol z i j l k * dR3 k (fun y => T y i j l) z) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
          ∫ z : R3, S_sol z i j l k * dR3 k (fun y => T y i j l) z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hre]; exact hsum4
  rw [hsum1, hsum2, hsum3, hsum4]; ring

/-- **Order-4 Sharafutdinov `L²(ℝ³)` Pythagorean Minimum-Norm Theorem:**
For any `C¹` totally symmetric divergence-free 4-tensor `S_sol` and `C¹` 3-tensor potential `T`
with `supp S_sol, supp T ⊂ closedBall 0 R_0` (`0 < R_0`),
`‖S_sol + d^s T‖²_{L²} = ‖S_sol‖²_{L²} + ‖d^s T‖²_{L²} ≥ ‖S_sol‖²_{L²}`! -/
theorem sym4_solenoidal_symGrad3To4_L2_pythagoras_3D {R_0 : ℝ} (hR0 : 0 < R_0)
    {S_sol : HookeField3D} {T : SymTensor3Field3D}
    (hS_sym : ∀ z : R3, IsTotallySym4PtR3D (S_sol z))
    (hS_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S_sol z i j k l))
    (hT_cd : ∀ i j k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => T z i j k))
    (hS_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S_sol z i j k l = 0)
    (hT_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k : Fin 3, T z i j k = 0)
    (hS_div0 : IsDivFreeSym4_3D S_sol) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, (S_sol z i j k l + symGrad3To4_3D T z i j k l) ^ 2) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (S_sol z i j k l) ^ 2) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (symGrad3To4_3D T z i j k l) ^ 2) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, (S_sol z i j k l) ^ 2) ≤
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (S_sol z i j k l + symGrad3To4_3D T z i j k l) ^ 2) := by
  have horth := sym4_solenoidal_symGrad3To4_L2_orthogonality_3D hR0 hS_sym hS_cd hT_cd hS_supp
    hS_div0
  have hcs_mk : ∀ {f : R3 → ℝ}, Continuous f → (∀ z : R3, R_0 < ‖z‖ → f z = 0) →
      Integrable f volume := fun {f} hfc hfs =>
    hfc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (hfs z (not_le.mp hgt)))
  have hSG_c : ∀ i j k l : Fin 3, Continuous (fun z => symGrad3To4_3D T z i j k l) :=
    fun i j k l => by
      unfold symGrad3To4_3D
      have hd : ∀ m a b c : Fin 3, Continuous (dR3 m (fun y => T y a b c)) := fun m a b c =>
        (contDiff_nat_dR3 (m := 0) m
          ((hT_cd a b c) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
      exact ((((hd i j k l).add (hd j i k l)).add (hd k i j l)).add (hd l i j k)).div_const 4
  have hSG_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, symGrad3To4_3D T z i j k l = 0 :=
    fun z hz i j k l => by
      unfold symGrad3To4_3D
      rw [dR3_eq_zero_of_outside (fun y hy => hT_supp y hy j k l) i hz,
        dR3_eq_zero_of_outside (fun y hy => hT_supp y hy i k l) j hz,
        dR3_eq_zero_of_outside (fun y hy => hT_supp y hy i j l) k hz,
        dR3_eq_zero_of_outside (fun y hy => hT_supp y hy i j k) l hz]
      norm_num
  have hpt_int : ∀ i j k l : Fin 3,
      (∫ z : R3, (S_sol z i j k l + symGrad3To4_3D T z i j k l) ^ 2) =
        ((∫ z : R3, (S_sol z i j k l) ^ 2) +
          ∫ z : R3, (symGrad3To4_3D T z i j k l) ^ 2) +
        2 * ∫ z : R3, S_sol z i j k l * symGrad3To4_3D T z i j k l := fun i j k l => by
    have hi1 : Integrable (fun z : R3 => (S_sol z i j k l) ^ 2) volume :=
      hcs_mk (f := fun z : R3 => (S_sol z i j k l) ^ 2) ((hS_cd i j k l).continuous.pow 2)
        fun z hz => by rw [hS_supp z hz i j k l, zero_pow two_ne_zero]
    have hi2 : Integrable (fun z : R3 => (symGrad3To4_3D T z i j k l) ^ 2) volume :=
      hcs_mk (f := fun z : R3 => (symGrad3To4_3D T z i j k l) ^ 2) ((hSG_c i j k l).pow 2)
        fun z hz => by rw [hSG_supp z hz i j k l, zero_pow two_ne_zero]
    have hi12 : Integrable (fun z : R3 => 2 * (S_sol z i j k l * symGrad3To4_3D T z i j k l))
        volume :=
      (hcs_mk (f := fun z : R3 => S_sol z i j k l * symGrad3To4_3D T z i j k l)
        ((hS_cd i j k l).continuous.mul (hSG_c i j k l)) fun z hz => by
          rw [hS_supp z hz i j k l, zero_mul]).const_mul 2
    have hi1_2 : Integrable
        (fun z : R3 => (S_sol z i j k l) ^ 2 + (symGrad3To4_3D T z i j k l) ^ 2) volume :=
      hi1.add hi2
    have hexp : (fun z : R3 => (S_sol z i j k l + symGrad3To4_3D T z i j k l) ^ 2) =
        fun z => ((S_sol z i j k l) ^ 2 + (symGrad3To4_3D T z i j k l) ^ 2) +
          2 * (S_sol z i j k l * symGrad3To4_3D T z i j k l) := funext fun _ => by ring
    rw [hexp, integral_add hi1_2 hi12, integral_add hi1 hi2, integral_const_mul]
  have hpyth : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (S_sol z i j k l + symGrad3To4_3D T z i j k l) ^ 2) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (S_sol z i j k l) ^ 2) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (symGrad3To4_3D T z i j k l) ^ 2) := by
    simp_rw [hpt_int, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [horth, mul_zero, add_zero]
  refine ⟨hpyth, ?_⟩
  rw [hpyth]
  have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, (symGrad3To4_3D T z i j k l) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => sq_nonneg _
  linarith

/-! ## Section 2: 5-Angle Great-Circle Order-4 Solenoidal Tensor Entry Bound (`256 / α⁶`),
    Equatorial-to-Ball Hadamard Propagation & Open-Cap Squared-Log Stability -/

/-- Stronger cosine lower bound `3 / 4 ≤ Real.cos α` for `|α| ≤ 1 / 2`. -/
lemma three_quarters_le_cos_of_abs_le_half {α : ℝ} (hα : |α| ≤ 1 / 2) :
    (3 / 4 : ℝ) ≤ Real.cos α := by
  have hcos : 1 - α ^ 2 / 2 ≤ Real.cos α := Real.one_sub_sq_div_two_le_cos
  have hsq : α ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    calc |α| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg α) hα 2
      _ = 1 / 4 := by norm_num
  linarith

private lemma quarticFormC3D_sym01 {M : Tensor4PtC3D} (hM : IsTotallySym4PtC3D M)
    (u₁ u₂ u₃ u₄ : R3) :
    quarticFormC3D M u₂ u₁ u₃ u₄ = quarticFormC3D M u₁ u₂ u₃ u₄ := by
  unfold quarticFormC3D
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hM.1 i j k l]; ring

private lemma quarticFormC3D_sym12 {M : Tensor4PtC3D} (hM : IsTotallySym4PtC3D M)
    (u₁ u₂ u₃ u₄ : R3) :
    quarticFormC3D M u₁ u₃ u₂ u₄ = quarticFormC3D M u₁ u₂ u₃ u₄ := by
  unfold quarticFormC3D
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [hM.2.1 i j k l]; ring

private lemma quarticFormC3D_sym23 {M : Tensor4PtC3D} (hM : IsTotallySym4PtC3D M)
    (u₁ u₂ u₃ u₄ : R3) :
    quarticFormC3D M u₁ u₂ u₄ u₃ = quarticFormC3D M u₁ u₂ u₃ u₄ := by
  unfold quarticFormC3D
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hM.2.2 i j k l]; ring

private lemma quarticFormC3D_lin0 (M : Tensor4PtC3D) (c₀ s₀ : ℝ) (v₀ v₁ u₂ u₃ u₄ : R3) :
    quarticFormC3D M (c₀ • v₀ + s₀ • v₁) u₂ u₃ u₄ =
      (c₀ : ℂ) * quarticFormC3D M v₀ u₂ u₃ u₄ + (s₀ : ℂ) * quarticFormC3D M v₁ u₂ u₃ u₄ := by
  unfold quarticFormC3D
  have hpt : ∀ i j k l : Fin 3,
      M i j k l * (((c₀ • v₀ + s₀ • v₁) i : ℝ) : ℂ) * (u₂ j : ℂ) * (u₃ k : ℂ) * (u₄ l : ℂ) =
        (c₀ : ℂ) * (M i j k l * (v₀ i : ℂ) * (u₂ j : ℂ) * (u₃ k : ℂ) * (u₄ l : ℂ)) +
        (s₀ : ℂ) * (M i j k l * (v₁ i : ℂ) * (u₂ j : ℂ) * (u₃ k : ℂ) * (u₄ l : ℂ)) :=
    fun i j k l => by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul]; ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma quarticFormC3D_binomial_expand {M : Tensor4PtC3D} (hM : IsTotallySym4PtC3D M)
    (v₀ v₁ : R3) (c₀ s₀ : ℝ) :
    let v := c₀ • v₀ + s₀ • v₁
    quarticFormC3D M v v v v =
      (c₀ : ℂ) ^ 4 * quarticFormC3D M v₀ v₀ v₀ v₀ +
      4 * (c₀ : ℂ) ^ 3 * (s₀ : ℂ) * quarticFormC3D M v₀ v₀ v₀ v₁ +
      6 * (c₀ : ℂ) ^ 2 * (s₀ : ℂ) ^ 2 * quarticFormC3D M v₀ v₀ v₁ v₁ +
      4 * (c₀ : ℂ) * (s₀ : ℂ) ^ 3 * quarticFormC3D M v₀ v₁ v₁ v₁ +
      (s₀ : ℂ) ^ 4 * quarticFormC3D M v₁ v₁ v₁ v₁ := by
  intro v
  have lin1 : ∀ a u₃ u₄ : R3,
      quarticFormC3D M a v u₃ u₄ =
        (c₀ : ℂ) * quarticFormC3D M a v₀ u₃ u₄ + (s₀ : ℂ) * quarticFormC3D M a v₁ u₃ u₄ :=
    fun a u₃ u₄ => by
      rw [quarticFormC3D_sym01 hM v a, quarticFormC3D_lin0 M c₀ s₀ v₀ v₁ a u₃ u₄,
        quarticFormC3D_sym01 hM a v₀, quarticFormC3D_sym01 hM a v₁]
  have lin2 : ∀ a b u₄ : R3,
      quarticFormC3D M a b v u₄ =
        (c₀ : ℂ) * quarticFormC3D M a b v₀ u₄ + (s₀ : ℂ) * quarticFormC3D M a b v₁ u₄ :=
    fun a b u₄ => by
      rw [quarticFormC3D_sym12 hM a v b, lin1 a b u₄,
        quarticFormC3D_sym12 hM a b v₀, quarticFormC3D_sym12 hM a b v₁]
  have lin3 : ∀ a b d : R3,
      quarticFormC3D M a b d v =
        (c₀ : ℂ) * quarticFormC3D M a b d v₀ + (s₀ : ℂ) * quarticFormC3D M a b d v₁ :=
    fun a b d => by
      rw [quarticFormC3D_sym23 hM a b v d, lin2 a b d,
        quarticFormC3D_sym23 hM a b d v₀, quarticFormC3D_sym23 hM a b d v₁]
  have e1000 : quarticFormC3D M v₁ v₀ v₀ v₀ = quarticFormC3D M v₀ v₀ v₀ v₁ := by
    rw [quarticFormC3D_sym01 hM, quarticFormC3D_sym12 hM, quarticFormC3D_sym23 hM]
  have e0100 : quarticFormC3D M v₀ v₁ v₀ v₀ = quarticFormC3D M v₀ v₀ v₀ v₁ := by
    rw [quarticFormC3D_sym12 hM, quarticFormC3D_sym23 hM]
  have e0010 : quarticFormC3D M v₀ v₀ v₁ v₀ = quarticFormC3D M v₀ v₀ v₀ v₁ :=
    quarticFormC3D_sym23 hM _ _ _ _
  have e1100 : quarticFormC3D M v₁ v₁ v₀ v₀ = quarticFormC3D M v₀ v₀ v₁ v₁ := by
    rw [quarticFormC3D_sym12 hM, quarticFormC3D_sym01 hM, quarticFormC3D_sym23 hM,
      quarticFormC3D_sym12 hM]
  have e1010 : quarticFormC3D M v₁ v₀ v₁ v₀ = quarticFormC3D M v₀ v₀ v₁ v₁ := by
    rw [quarticFormC3D_sym01 hM, quarticFormC3D_sym23 hM, quarticFormC3D_sym12 hM]
  have e1001 : quarticFormC3D M v₁ v₀ v₀ v₁ = quarticFormC3D M v₀ v₀ v₁ v₁ := by
    rw [quarticFormC3D_sym01 hM, quarticFormC3D_sym12 hM]
  have e0110 : quarticFormC3D M v₀ v₁ v₁ v₀ = quarticFormC3D M v₀ v₀ v₁ v₁ := by
    rw [quarticFormC3D_sym23 hM, quarticFormC3D_sym12 hM]
  have e0101 : quarticFormC3D M v₀ v₁ v₀ v₁ = quarticFormC3D M v₀ v₀ v₁ v₁ :=
    quarticFormC3D_sym12 hM _ _ _ _
  have e1110 : quarticFormC3D M v₁ v₁ v₁ v₀ = quarticFormC3D M v₀ v₁ v₁ v₁ := by
    rw [quarticFormC3D_sym23 hM, quarticFormC3D_sym12 hM, quarticFormC3D_sym01 hM]
  have e1101 : quarticFormC3D M v₁ v₁ v₀ v₁ = quarticFormC3D M v₀ v₁ v₁ v₁ := by
    rw [quarticFormC3D_sym12 hM, quarticFormC3D_sym01 hM]
  have e1011 : quarticFormC3D M v₁ v₀ v₁ v₁ = quarticFormC3D M v₀ v₁ v₁ v₁ :=
    quarticFormC3D_sym01 hM _ _ _ _
  change quarticFormC3D M (c₀ • v₀ + s₀ • v₁) v v v = _
  rw [quarticFormC3D_lin0 M c₀ s₀ v₀ v₁, lin1, lin1, lin2, lin2, lin2, lin2,
    lin3, lin3, lin3, lin3, lin3, lin3, lin3, lin3,
    e1000, e0100, e0010, e1100, e1010, e1001, e0110, e0101, e1110, e1101, e1011]
  ring

private lemma tensor4_entry_eq_orthonormal_sum (M : Tensor4PtC3D)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (i j k l : Fin 3) :
    M i j k l = ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ a₃ : Fin 3, ∑ a₄ : Fin 3,
      (b a₁ i : ℂ) * (b a₂ j : ℂ) * (b a₃ k : ℂ) * (b a₄ l : ℂ) *
        quarticFormC3D M (b a₁) (b a₂) (b a₃) (b a₄) := by
  have horth_row : ∀ r m : Fin 3, ∑ a : Fin 3, (b a r : ℂ) * (b a m : ℂ) =
      if r = m then 1 else 0 := fun r m => by
    have hreal := b.sum_inner_mul_inner (e3 r) (e3 m)
    have he3 : ⟪e3 r, e3 m⟫ = if r = m then 1 else 0 :=
      (orthonormal_iff_ite.mp e3.orthonormal) r m
    rw [he3] at hreal
    simp_rw [inner_e3_right, inner_e3_left] at hreal
    have hcast := congrArg (fun x : ℝ => (x : ℂ)) hreal
    by_cases hrm : r = m
    · subst hrm; simpa using hcast
    · simpa [hrm] using hcast
  -- Collapse one slot at a time via Fubini on Fin 3:
  have hstep4 : ∀ (a₁ a₂ a₃ : Fin 3),
      (∑ a₄ : Fin 3,
        (b a₁ i : ℂ) * (b a₂ j : ℂ) * (b a₃ k : ℂ) * (b a₄ l : ℂ) *
          quarticFormC3D M (b a₁) (b a₂) (b a₃) (b a₄)) =
      ∑ m₁ : Fin 3, ∑ m₂ : Fin 3, ∑ m₃ : Fin 3,
        M m₁ m₂ m₃ l * ((b a₁ i : ℂ) * (b a₁ m₁ : ℂ)) *
          ((b a₂ j : ℂ) * (b a₂ m₂ : ℂ)) * ((b a₃ k : ℂ) * (b a₃ m₃ : ℂ)) :=
    fun a₁ a₂ a₃ => by
      unfold quarticFormC3D
      have hpull : ∀ a₄ : Fin 3,
          (b a₁ i : ℂ) * (b a₂ j : ℂ) * (b a₃ k : ℂ) * (b a₄ l : ℂ) *
            (∑ m₁ : Fin 3, ∑ m₂ : Fin 3, ∑ m₃ : Fin 3, ∑ m₄ : Fin 3,
              M m₁ m₂ m₃ m₄ * (b a₁ m₁ : ℂ) * (b a₂ m₂ : ℂ) * (b a₃ m₃ : ℂ) * (b a₄ m₄ : ℂ)) =
          ∑ m₁ : Fin 3, ∑ m₂ : Fin 3, ∑ m₃ : Fin 3, ∑ m₄ : Fin 3,
            (M m₁ m₂ m₃ m₄ * ((b a₁ i : ℂ) * (b a₁ m₁ : ℂ)) *
              ((b a₂ j : ℂ) * (b a₂ m₂ : ℂ)) * ((b a₃ k : ℂ) * (b a₃ m₃ : ℂ))) *
              ((b a₄ l : ℂ) * (b a₄ m₄ : ℂ)) := fun a₄ => by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
          Finset.sum_congr rfl fun m₃ _ => Finset.sum_congr rfl fun m₄ _ => by ring
      simp_rw [hpull]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₃ _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, horth_row l]
      rw [Finset.sum_eq_single l]
      · simp
      · intro m₄ _ hm₄; simp [Ne.symm hm₄]
      · intro h; exact absurd (Finset.mem_univ l) h
  simp_rw [hstep4]
  have hstep3 : ∀ (a₁ a₂ : Fin 3),
      (∑ a₃ : Fin 3, ∑ m₁ : Fin 3, ∑ m₂ : Fin 3, ∑ m₃ : Fin 3,
        M m₁ m₂ m₃ l * ((b a₁ i : ℂ) * (b a₁ m₁ : ℂ)) *
          ((b a₂ j : ℂ) * (b a₂ m₂ : ℂ)) * ((b a₃ k : ℂ) * (b a₃ m₃ : ℂ))) =
      ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
        M m₁ m₂ k l * ((b a₁ i : ℂ) * (b a₁ m₁ : ℂ)) * ((b a₂ j : ℂ) * (b a₂ m₂ : ℂ)) :=
    fun a₁ a₂ => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, horth_row k]
      rw [Finset.sum_eq_single k]
      · simp
      · intro m₃ _ hm₃; simp [Ne.symm hm₃]
      · intro h; exact absurd (Finset.mem_univ k) h
  simp_rw [hstep3]
  have hstep2 : ∀ a₁ : Fin 3,
      (∑ a₂ : Fin 3, ∑ m₁ : Fin 3, ∑ m₂ : Fin 3,
        M m₁ m₂ k l * ((b a₁ i : ℂ) * (b a₁ m₁ : ℂ)) * ((b a₂ j : ℂ) * (b a₂ m₂ : ℂ))) =
      ∑ m₁ : Fin 3, M m₁ j k l * ((b a₁ i : ℂ) * (b a₁ m₁ : ℂ)) :=
    fun a₁ => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, horth_row j]
      rw [Finset.sum_eq_single j]
      · simp
      · intro m₂ _ hm₂; simp [Ne.symm hm₂]
      · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hstep2]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, horth_row i]
  rw [Finset.sum_eq_single i]
  · simp
  · intro m₁ _ hm₁; simp [Ne.symm hm₁]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **5-Angle Great-Circle Order-4 Solenoidal Entry Reconstruction Bound (`256 / α⁶`):**
For any totally symmetric complex 4-tensor `M` (`IsTotallySym4PtC3D M`) and orthonormal basis `b`
satisfying `M · b 2 = 0` (`∀ i j k, ∑ l, M i j k l * b 2 l = 0`), if
`‖quarticFormC3D M θ θ θ θ‖ ≤ B_Q` at the **5 unit probe directions**
`b 0`, `cos α • b 0 ± sin α • b 1`, and `cos (2α) • b 0 ± sin (2α) • b 1` (`0 < α ≤ 1 / 4`), then
`‖M i j k l‖ ≤ (256 / α ^ 6) * B_Q` for all `81` entries `(i, j, k, l) ∈ (Fin 3)⁴`! -/
theorem solenoidal_five_angle_sym4_entry_bound_3D {M : Tensor4PtC3D}
    (hMsym : IsTotallySym4PtC3D M) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (hsol : ∀ i j k : Fin 3, ∑ l : Fin 3, M i j k l * (b 2 l : ℂ) = 0)
    {α B_Q : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 4) (hBQ_nn : 0 ≤ B_Q)
    (hQ0 : ‖quarticFormC3D M (b 0) (b 0) (b 0) (b 0)‖ ≤ B_Q)
    (hQp1 : ‖quarticFormC3D M (Real.cos α • b 0 + Real.sin α • b 1)
      (Real.cos α • b 0 + Real.sin α • b 1)
      (Real.cos α • b 0 + Real.sin α • b 1)
      (Real.cos α • b 0 + Real.sin α • b 1)‖ ≤ B_Q)
    (hQm1 : ‖quarticFormC3D M (Real.cos α • b 0 - Real.sin α • b 1)
      (Real.cos α • b 0 - Real.sin α • b 1)
      (Real.cos α • b 0 - Real.sin α • b 1)
      (Real.cos α • b 0 - Real.sin α • b 1)‖ ≤ B_Q)
    (hQp2 : ‖quarticFormC3D M (Real.cos (2 * α) • b 0 + Real.sin (2 * α) • b 1)
      (Real.cos (2 * α) • b 0 + Real.sin (2 * α) • b 1)
      (Real.cos (2 * α) • b 0 + Real.sin (2 * α) • b 1)
      (Real.cos (2 * α) • b 0 + Real.sin (2 * α) • b 1)‖ ≤ B_Q)
    (hQm2 : ‖quarticFormC3D M (Real.cos (2 * α) • b 0 - Real.sin (2 * α) • b 1)
      (Real.cos (2 * α) • b 0 - Real.sin (2 * α) • b 1)
      (Real.cos (2 * α) • b 0 - Real.sin (2 * α) • b 1)
      (Real.cos (2 * α) • b 0 - Real.sin (2 * α) • b 1)‖ ≤ B_Q)
    (i j k l : Fin 3) :
    ‖M i j k l‖ ≤ (256 / α ^ 6) * B_Q := by
  have hz3 : ∀ u₁ u₂ u₃ : R3, quarticFormC3D M u₁ u₂ u₃ (b 2) = 0 := fun u₁ u₂ u₃ => by
    unfold quarticFormC3D
    refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun r₂ _ =>
      Finset.sum_eq_zero fun r₃ _ => ?_
    have hfac : (∑ r₄ : Fin 3,
        M r₁ r₂ r₃ r₄ * (u₁ r₁ : ℂ) * (u₂ r₂ : ℂ) * (u₃ r₃ : ℂ) * (b 2 r₄ : ℂ)) =
        ((u₁ r₁ : ℂ) * (u₂ r₂ : ℂ) * (u₃ r₃ : ℂ)) *
          ∑ r₄ : Fin 3, M r₁ r₂ r₃ r₄ * (b 2 r₄ : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r₄ _ => by ring
    rw [hfac, hsol r₁ r₂ r₃, mul_zero]
  have hz2 : ∀ u₁ u₂ u₄ : R3, quarticFormC3D M u₁ u₂ (b 2) u₄ = 0 := fun u₁ u₂ u₄ => by
    rw [quarticFormC3D_sym23 hMsym, hz3]
  have hz1 : ∀ u₁ u₃ u₄ : R3, quarticFormC3D M u₁ (b 2) u₃ u₄ = 0 := fun u₁ u₃ u₄ => by
    rw [quarticFormC3D_sym12 hMsym, hz2]
  have hz0 : ∀ u₂ u₃ u₄ : R3, quarticFormC3D M (b 2) u₂ u₃ u₄ = 0 := fun u₂ u₃ u₄ => by
    rw [quarticFormC3D_sym01 hMsym, hz1]
  set s0 := quarticFormC3D M (b 0) (b 0) (b 0) (b 0)
  set s1 := quarticFormC3D M (b 0) (b 0) (b 0) (b 1)
  set s2 := quarticFormC3D M (b 0) (b 0) (b 1) (b 1)
  set s3 := quarticFormC3D M (b 0) (b 1) (b 1) (b 1)
  set s4 := quarticFormC3D M (b 1) (b 1) (b 1) (b 1)
  set c1 := Real.cos α
  set sn1 := Real.sin α
  set c2 := Real.cos (2 * α)
  set sn2 := Real.sin (2 * α)
  set Qp1 := quarticFormC3D M (c1 • b 0 + sn1 • b 1) (c1 • b 0 + sn1 • b 1)
    (c1 • b 0 + sn1 • b 1) (c1 • b 0 + sn1 • b 1)
  set Qm1 := quarticFormC3D M (c1 • b 0 - sn1 • b 1) (c1 • b 0 - sn1 • b 1)
    (c1 • b 0 - sn1 • b 1) (c1 • b 0 - sn1 • b 1)
  set Qp2 := quarticFormC3D M (c2 • b 0 + sn2 • b 1) (c2 • b 0 + sn2 • b 1)
    (c2 • b 0 + sn2 • b 1) (c2 • b 0 + sn2 • b 1)
  set Qm2 := quarticFormC3D M (c2 • b 0 - sn2 • b 1) (c2 • b 0 - sn2 • b 1)
    (c2 • b 0 - sn2 • b 1) (c2 • b 0 - sn2 • b 1)
  have hQp1_eq : Qp1 =
      (c1 : ℂ) ^ 4 * s0 + 4 * (c1 : ℂ) ^ 3 * (sn1 : ℂ) * s1 +
        6 * (c1 : ℂ) ^ 2 * (sn1 : ℂ) ^ 2 * s2 + 4 * (c1 : ℂ) * (sn1 : ℂ) ^ 3 * s3 +
        (sn1 : ℂ) ^ 4 * s4 := quarticFormC3D_binomial_expand hMsym (b 0) (b 1) c1 sn1
  have hQm1_eq : Qm1 =
      (c1 : ℂ) ^ 4 * s0 - 4 * (c1 : ℂ) ^ 3 * (sn1 : ℂ) * s1 +
        6 * (c1 : ℂ) ^ 2 * (sn1 : ℂ) ^ 2 * s2 - 4 * (c1 : ℂ) * (sn1 : ℂ) ^ 3 * s3 +
        (sn1 : ℂ) ^ 4 * s4 := by
    have hsub : c1 • b 0 - sn1 • b 1 = c1 • b 0 + (-sn1) • b 1 := by
      rw [sub_eq_add_neg, neg_smul]
    dsimp only [Qm1]; rw [hsub, quarticFormC3D_binomial_expand hMsym (b 0) (b 1) c1 (-sn1),
      Complex.ofReal_neg]; ring
  have hQp2_eq : Qp2 =
      (c2 : ℂ) ^ 4 * s0 + 4 * (c2 : ℂ) ^ 3 * (sn2 : ℂ) * s1 +
        6 * (c2 : ℂ) ^ 2 * (sn2 : ℂ) ^ 2 * s2 + 4 * (c2 : ℂ) * (sn2 : ℂ) ^ 3 * s3 +
        (sn2 : ℂ) ^ 4 * s4 := quarticFormC3D_binomial_expand hMsym (b 0) (b 1) c2 sn2
  have hQm2_eq : Qm2 =
      (c2 : ℂ) ^ 4 * s0 - 4 * (c2 : ℂ) ^ 3 * (sn2 : ℂ) * s1 +
        6 * (c2 : ℂ) ^ 2 * (sn2 : ℂ) ^ 2 * s2 - 4 * (c2 : ℂ) * (sn2 : ℂ) ^ 3 * s3 +
        (sn2 : ℂ) ^ 4 * s4 := by
    have hsub : c2 • b 0 - sn2 • b 1 = c2 • b 0 + (-sn2) • b 1 := by
      rw [sub_eq_add_neg, neg_smul]
    dsimp only [Qm2]; rw [hsub, quarticFormC3D_binomial_expand hMsym (b 0) (b 1) c2 (-sn2),
      Complex.ofReal_neg]; ring
  have hsn1_ge : α / 2 ≤ sn1 := half_le_sin_of_le_half hα_pos.le (by linarith)
  have hsn2_ge : α ≤ sn2 := by
    have h := half_le_sin_of_le_half (by linarith : 0 ≤ 2 * α) (by linarith : 2 * α ≤ 1 / 2)
    dsimp only [sn2]; linarith
  have hc1_ge : (3 / 4 : ℝ) ≤ c1 :=
    three_quarters_le_cos_of_abs_le_half (by rw [abs_of_pos hα_pos]; linarith)
  have hc2_ge : (1 / 2 : ℝ) ≤ c2 :=
    half_le_cos_of_abs_le_one (by rw [abs_of_pos (by linarith : 0 < 2 * α)]; linarith)
  have hsn1_nn : 0 ≤ sn1 := by linarith
  have hsn2_nn : 0 ≤ sn2 := by linarith
  have hc1_nn : 0 ≤ c1 := by linarith
  have hc2_nn : 0 ≤ c2 := by linarith
  have hc1_le1 : c1 ≤ 1 := Real.cos_le_one α
  have hc2_le1 : c2 ≤ 1 := Real.cos_le_one (2 * α)
  have hsn1_le1 : sn1 ≤ 1 := Real.sin_le_one α
  have hsn2_le1 : sn2 ≤ 1 := Real.sin_le_one (2 * α)
  have hc1_sq_le1 : c1 ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hc1_nn hc1_le1 2
  have hc2_sq_le1 : c2 ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hc2_nn hc2_le1 2
  have hsn1_sq_le1 : sn1 ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hsn1_nn hsn1_le1 2
  have hsn2_sq_le1 : sn2 ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hsn2_nn hsn2_le1 2
  have hc1_4_le1 : c1 ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hc1_nn hc1_le1 4
  have hc2_4_le1 : c2 ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hc2_nn hc2_le1 4
  have hsn1_4_le1 : sn1 ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hsn1_nn hsn1_le1 4
  have hsn2_4_le1 : sn2 ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hsn2_nn hsn2_le1 4
  set W_det : ℝ := c1 ^ 2 * sn2 ^ 2 - c2 ^ 2 * sn1 ^ 2
  have hW_id : W_det = sn1 ^ 2 * (3 * c1 ^ 2 - sn1 ^ 2) := by
    have hs2 : sn2 = 2 * sn1 * c1 := Real.sin_two_mul α
    have hc2_eq : c2 = c1 ^ 2 - sn1 ^ 2 := Real.cos_two_mul' α
    have hsc : c1 ^ 2 + sn1 ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    dsimp only [W_det]; rw [hs2, hc2_eq]
    calc c1 ^ 2 * (2 * sn1 * c1) ^ 2 - (c1 ^ 2 - sn1 ^ 2) ^ 2 * sn1 ^ 2
        = sn1 ^ 2 * (3 * c1 ^ 2 - sn1 ^ 2) * (c1 ^ 2 + sn1 ^ 2) := by ring
      _ = sn1 ^ 2 * (3 * c1 ^ 2 - sn1 ^ 2) := by rw [hsc, mul_one]
  have h3c1_ge : (5 / 4 : ℝ) ≤ 3 * c1 ^ 2 - sn1 ^ 2 := by
    have hsc : c1 ^ 2 + sn1 ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have hc1_sq_ge : (9 / 16 : ℝ) ≤ c1 ^ 2 := by
      calc (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 := by norm_num
        _ ≤ c1 ^ 2 := pow_le_pow_left₀ (by norm_num) hc1_ge 2
    dsimp only [c1, sn1] at *; linarith only [hsc, hc1_sq_ge]
  have hsn1_sq_ge : α ^ 2 / 4 ≤ sn1 ^ 2 := by
    calc α ^ 2 / 4 = (α / 2) ^ 2 := by ring
      _ ≤ sn1 ^ 2 := pow_le_pow_left₀ (by positivity) hsn1_ge 2
  have hW_ge : (5 / 16 : ℝ) * α ^ 2 ≤ W_det := by
    rw [hW_id]
    calc (5 / 16 : ℝ) * α ^ 2 = (α ^ 2 / 4) * (5 / 4) := by ring
      _ ≤ sn1 ^ 2 * (3 * c1 ^ 2 - sn1 ^ 2) :=
          mul_le_mul hsn1_sq_ge h3c1_ge (by norm_num) (by positivity)
  set Δ_even : ℝ := 6 * sn1 ^ 2 * sn2 ^ 2 * W_det
  have hΔ_even_ge : (15 / 32 : ℝ) * α ^ 6 ≤ Δ_even := by
    have hsn2_sq_ge : α ^ 2 ≤ sn2 ^ 2 := pow_le_pow_left₀ hα_pos.le hsn2_ge 2
    have hp1 : (3 / 2 : ℝ) * α ^ 4 ≤ 6 * sn1 ^ 2 * sn2 ^ 2 := by
      calc (3 / 2 : ℝ) * α ^ 4 = (6 * (α ^ 2 / 4)) * α ^ 2 := by ring
        _ ≤ (6 * sn1 ^ 2) * sn2 ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsn1_sq_ge (by norm_num)) hsn2_sq_ge
              (by positivity) (by positivity)
    calc (15 / 32 : ℝ) * α ^ 6 = ((3 / 2 : ℝ) * α ^ 4) * ((5 / 16 : ℝ) * α ^ 2) := by ring
      _ ≤ (6 * sn1 ^ 2 * sn2 ^ 2) * W_det :=
          mul_le_mul hp1 hW_ge (by positivity) (by positivity)
  have hΔ_even_pos : 0 < Δ_even := lt_of_lt_of_le (by positivity) hΔ_even_ge
  set Δ_odd : ℝ := 16 * c1 * sn1 * c2 * sn2 * W_det
  have hΔ_odd_ge : (15 / 16 : ℝ) * α ^ 4 ≤ Δ_odd := by
    have hp1 : 3 * α ^ 2 ≤ 16 * c1 * sn1 * c2 * sn2 := by
      have ha : 6 * α ≤ 16 * c1 * sn1 := by
        have h1 : (16 * (3 / 4 : ℝ)) * (α / 2) ≤ (16 * c1) * sn1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc1_ge (by norm_num)) hsn1_ge
            (by positivity) (by positivity)
        linarith only [h1]
      have hb : α / 2 ≤ c2 * sn2 := by
        have h2 : (1 / 2 : ℝ) * α ≤ c2 * sn2 :=
          mul_le_mul hc2_ge hsn2_ge (by positivity) hc2_nn
        linarith only [h2]
      calc 3 * α ^ 2 = (6 * α) * (α / 2) := by ring
        _ ≤ (16 * c1 * sn1) * (c2 * sn2) :=
            mul_le_mul ha hb (by positivity) (by positivity)
        _ = 16 * c1 * sn1 * c2 * sn2 := by ring
    calc (15 / 16 : ℝ) * α ^ 4 = (3 * α ^ 2) * ((5 / 16 : ℝ) * α ^ 2) := by ring
      _ ≤ (16 * c1 * sn1 * c2 * sn2) * W_det :=
          mul_le_mul hp1 hW_ge (by positivity) (by positivity)
  have hΔ_odd_pos : 0 < Δ_odd := lt_of_lt_of_le (by positivity) hΔ_odd_ge
  set E1 : ℂ := (1 / 2 : ℂ) * (Qp1 + Qm1) - ((c1 ^ 4 : ℝ) : ℂ) * s0
  set E2 : ℂ := (1 / 2 : ℂ) * (Qp2 + Qm2) - ((c2 ^ 4 : ℝ) : ℂ) * s0
  set O1 : ℂ := (1 / 2 : ℂ) * (Qp1 - Qm1)
  set O2 : ℂ := (1 / 2 : ℂ) * (Qp2 - Qm2)
  have hE1_norm : ‖E1‖ ≤ 2 * B_Q := by
    have h1 : ‖(1 / 2 : ℂ) * (Qp1 + Qm1)‖ ≤ B_Q := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have h := (norm_add_le Qp1 Qm1).trans (add_le_add hQp1 hQm1); linarith only [h]
    have h2 : ‖((c1 ^ 4 : ℝ) : ℂ) * s0‖ ≤ B_Q := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc c1 ^ 4 * ‖s0‖ ≤ 1 * ‖s0‖ := mul_le_mul_of_nonneg_right hc1_4_le1 (norm_nonneg _)
        _ ≤ B_Q := by rw [one_mul]; exact hQ0
    have h3 := norm_sub_le ((1 / 2 : ℂ) * (Qp1 + Qm1)) (((c1 ^ 4 : ℝ) : ℂ) * s0)
    exact h3.trans (by linarith only [h1, h2])
  have hE2_norm : ‖E2‖ ≤ 2 * B_Q := by
    have h1 : ‖(1 / 2 : ℂ) * (Qp2 + Qm2)‖ ≤ B_Q := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have h := (norm_add_le Qp2 Qm2).trans (add_le_add hQp2 hQm2); linarith only [h]
    have h2 : ‖((c2 ^ 4 : ℝ) : ℂ) * s0‖ ≤ B_Q := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc c2 ^ 4 * ‖s0‖ ≤ 1 * ‖s0‖ := mul_le_mul_of_nonneg_right hc2_4_le1 (norm_nonneg _)
        _ ≤ B_Q := by rw [one_mul]; exact hQ0
    have h3 := norm_sub_le ((1 / 2 : ℂ) * (Qp2 + Qm2)) (((c2 ^ 4 : ℝ) : ℂ) * s0)
    exact h3.trans (by linarith only [h1, h2])
  have hO1_norm : ‖O1‖ ≤ B_Q := by
    dsimp only [O1]; rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have h := (norm_sub_le Qp1 Qm1).trans (add_le_add hQp1 hQm1); linarith only [h]
  have hO2_norm : ‖O2‖ ≤ B_Q := by
    dsimp only [O2]; rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have h := (norm_sub_le Qp2 Qm2).trans (add_le_add hQp2 hQm2); linarith only [h]
  have hs2_id : (Δ_even : ℂ) * s2 = ((sn2 ^ 4 : ℝ) : ℂ) * E1 - ((sn1 ^ 4 : ℝ) : ℂ) * E2 := by
    dsimp only [Δ_even, W_det, E1, E2]; rw [hQp1_eq, hQm1_eq, hQp2_eq, hQm2_eq]; push_cast; ring
  have hs4_id : (Δ_even : ℂ) * s4 =
      ((6 * c1 ^ 2 * sn1 ^ 2 : ℝ) : ℂ) * E2 - ((6 * c2 ^ 2 * sn2 ^ 2 : ℝ) : ℂ) * E1 := by
    dsimp only [Δ_even, W_det, E1, E2]; rw [hQp1_eq, hQm1_eq, hQp2_eq, hQm2_eq]; push_cast; ring
  have hs1_id : (Δ_odd : ℂ) * s1 =
      ((4 * c2 * sn2 ^ 3 : ℝ) : ℂ) * O1 - ((4 * c1 * sn1 ^ 3 : ℝ) : ℂ) * O2 := by
    dsimp only [Δ_odd, W_det, O1, O2]; rw [hQp1_eq, hQm1_eq, hQp2_eq, hQm2_eq]; push_cast; ring
  have hs3_id : (Δ_odd : ℂ) * s3 =
      ((4 * c1 ^ 3 * sn1 : ℝ) : ℂ) * O2 - ((4 * c2 ^ 3 * sn2 : ℝ) : ℂ) * O1 := by
    dsimp only [Δ_odd, W_det, O1, O2]; rw [hQp1_eq, hQm1_eq, hQp2_eq, hQm2_eq]; push_cast; ring
  have hα2_le1 : α ^ 2 ≤ 1 := by
    calc α ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_le 2
      _ ≤ 1 := by norm_num
  have hα6_le_α4 : α ^ 6 ≤ α ^ 4 := by
    calc α ^ 6 = α ^ 4 * α ^ 2 := by ring
      _ ≤ α ^ 4 * 1 := mul_le_mul_of_nonneg_left hα2_le1 (by positivity)
      _ = α ^ 4 := mul_one _
  have hα6_le1 : α ^ 6 ≤ 1 := by
    calc α ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := pow_le_pow_left₀ hα_pos.le hα_le 6
      _ ≤ 1 := by norm_num
  have hs0_bd : ‖s0‖ ≤ (1 / α ^ 6) * B_Q := by
    have h1 : (1 : ℝ) ≤ 1 / α ^ 6 := (le_div_iff₀ (by positivity)).mpr (by linarith only [hα6_le1])
    exact hQ0.trans (le_mul_of_one_le_left hBQ_nn h1)
  have hs2_bd : ‖s2‖ ≤ (9 / α ^ 6) * B_Q := by
    have hn := congrArg norm hs2_id
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_even_pos] at hn
    have hrhs : ‖((sn2 ^ 4 : ℝ) : ℂ) * E1 - ((sn1 ^ 4 : ℝ) : ℂ) * E2‖ ≤ 4 * B_Q := by
      have b1 : ‖((sn2 ^ 4 : ℝ) : ℂ) * E1‖ ≤ 2 * B_Q := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc sn2 ^ 4 * ‖E1‖ ≤ 1 * (2 * B_Q) :=
              mul_le_mul hsn2_4_le1 hE1_norm (norm_nonneg _) zero_le_one
          _ = 2 * B_Q := one_mul _
      have b2 : ‖((sn1 ^ 4 : ℝ) : ℂ) * E2‖ ≤ 2 * B_Q := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc sn1 ^ 4 * ‖E2‖ ≤ 1 * (2 * B_Q) :=
              mul_le_mul hsn1_4_le1 hE2_norm (norm_nonneg _) zero_le_one
          _ = 2 * B_Q := one_mul _
      exact (norm_sub_le _ _).trans (by linarith only [b1, b2])
    have hm : ((15 / 32 : ℝ) * α ^ 6) * ‖s2‖ ≤ 4 * B_Q :=
      (mul_le_mul_of_nonneg_right hΔ_even_ge (norm_nonneg _)).trans (hn.le.trans hrhs)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hm, hBQ_nn]
  have hs4_bd : ‖s4‖ ≤ (52 / α ^ 6) * B_Q := by
    have hn := congrArg norm hs4_id
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_even_pos] at hn
    have hc1s1_le6 : 6 * c1 ^ 2 * sn1 ^ 2 ≤ 6 := by
      calc 6 * c1 ^ 2 * sn1 ^ 2 = 6 * (c1 ^ 2 * sn1 ^ 2) := by ring
        _ ≤ 6 * (1 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul hc1_sq_le1 hsn1_sq_le1 (sq_nonneg _) zero_le_one) (by norm_num)
        _ = 6 := by norm_num
    have hc2s2_le6 : 6 * c2 ^ 2 * sn2 ^ 2 ≤ 6 := by
      calc 6 * c2 ^ 2 * sn2 ^ 2 = 6 * (c2 ^ 2 * sn2 ^ 2) := by ring
        _ ≤ 6 * (1 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul hc2_sq_le1 hsn2_sq_le1 (sq_nonneg _) zero_le_one) (by norm_num)
        _ = 6 := by norm_num
    have hrhs : ‖((6 * c1 ^ 2 * sn1 ^ 2 : ℝ) : ℂ) * E2 -
        ((6 * c2 ^ 2 * sn2 ^ 2 : ℝ) : ℂ) * E1‖ ≤ 24 * B_Q := by
      have b1 : ‖((6 * c1 ^ 2 * sn1 ^ 2 : ℝ) : ℂ) * E2‖ ≤ 12 * B_Q := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc (6 * c1 ^ 2 * sn1 ^ 2) * ‖E2‖ ≤ 6 * (2 * B_Q) :=
              mul_le_mul hc1s1_le6 hE2_norm (norm_nonneg _) (by norm_num)
          _ = 12 * B_Q := by ring
      have b2 : ‖((6 * c2 ^ 2 * sn2 ^ 2 : ℝ) : ℂ) * E1‖ ≤ 12 * B_Q := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc (6 * c2 ^ 2 * sn2 ^ 2) * ‖E1‖ ≤ 6 * (2 * B_Q) :=
              mul_le_mul hc2s2_le6 hE1_norm (norm_nonneg _) (by norm_num)
          _ = 12 * B_Q := by ring
      exact (norm_sub_le _ _).trans (by linarith only [b1, b2])
    have hm : ((15 / 32 : ℝ) * α ^ 6) * ‖s4‖ ≤ 24 * B_Q :=
      (mul_le_mul_of_nonneg_right hΔ_even_ge (norm_nonneg _)).trans (hn.le.trans hrhs)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hm, hBQ_nn]
  have h4cs_le4 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 4 * x * y ^ 3 ≤ 4 :=
    fun {x y} hx0 hx1 hy0 hy1 => by
      have hy3 : y ^ 3 ≤ 1 := by
        calc y ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hy0 hy1 3
          _ = 1 := one_pow 3
      calc 4 * x * y ^ 3 = (4 * x) * y ^ 3 := by ring
        _ ≤ 4 * 1 := mul_le_mul (by linarith only [hx1]) hy3 (by positivity) (by norm_num)
        _ = 4 := mul_one 4
  have hs1_bd : ‖s1‖ ≤ (9 / α ^ 6) * B_Q := by
    have hn := congrArg norm hs1_id
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_odd_pos] at hn
    have hrhs : ‖((4 * c2 * sn2 ^ 3 : ℝ) : ℂ) * O1 -
        ((4 * c1 * sn1 ^ 3 : ℝ) : ℂ) * O2‖ ≤ 8 * B_Q := by
      have b1 : ‖((4 * c2 * sn2 ^ 3 : ℝ) : ℂ) * O1‖ ≤ 4 * B_Q := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul (h4cs_le4 hc2_nn hc2_le1 hsn2_nn hsn2_le1) hO1_norm (norm_nonneg _)
          (by norm_num)
      have b2 : ‖((4 * c1 * sn1 ^ 3 : ℝ) : ℂ) * O2‖ ≤ 4 * B_Q := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul (h4cs_le4 hc1_nn hc1_le1 hsn1_nn hsn1_le1) hO2_norm (norm_nonneg _)
          (by norm_num)
      exact (norm_sub_le _ _).trans (by linarith only [b1, b2])
    have hm6 : ((15 / 16 : ℝ) * α ^ 6) * ‖s1‖ ≤ 8 * B_Q := by
      have h64 : (15 / 16 : ℝ) * α ^ 6 ≤ Δ_odd :=
        (mul_le_mul_of_nonneg_left hα6_le_α4 (by norm_num)).trans hΔ_odd_ge
      exact (mul_le_mul_of_nonneg_right h64 (norm_nonneg _)).trans (hn.le.trans hrhs)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hm6, hBQ_nn]
  have hs3_bd : ‖s3‖ ≤ (9 / α ^ 6) * B_Q := by
    have hn := congrArg norm hs3_id
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_odd_pos] at hn
    have hrhs : ‖((4 * c1 ^ 3 * sn1 : ℝ) : ℂ) * O2 -
        ((4 * c2 ^ 3 * sn2 : ℝ) : ℂ) * O1‖ ≤ 8 * B_Q := by
      have b1 : ‖((4 * c1 ^ 3 * sn1 : ℝ) : ℂ) * O2‖ ≤ 4 * B_Q := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hc : 4 * c1 ^ 3 * sn1 = 4 * sn1 * c1 ^ 3 := by ring
        rw [hc]
        exact mul_le_mul (h4cs_le4 hsn1_nn hsn1_le1 hc1_nn hc1_le1) hO2_norm (norm_nonneg _)
          (by norm_num)
      have b2 : ‖((4 * c2 ^ 3 * sn2 : ℝ) : ℂ) * O1‖ ≤ 4 * B_Q := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hc : 4 * c2 ^ 3 * sn2 = 4 * sn2 * c2 ^ 3 := by ring
        rw [hc]
        exact mul_le_mul (h4cs_le4 hsn2_nn hsn2_le1 hc2_nn hc2_le1) hO1_norm (norm_nonneg _)
          (by norm_num)
      exact (norm_sub_le _ _).trans (by linarith only [b1, b2])
    have hm6 : ((15 / 16 : ℝ) * α ^ 6) * ‖s3‖ ≤ 8 * B_Q := by
      have h64 : (15 / 16 : ℝ) * α ^ 6 ≤ Δ_odd :=
        (mul_le_mul_of_nonneg_left hα6_le_α4 (by norm_num)).trans hΔ_odd_ge
      exact (mul_le_mul_of_nonneg_right h64 (norm_nonneg _)).trans (hn.le.trans hrhs)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hm6, hBQ_nn]
  -- Bound ‖M i j k l‖ by the 16 non-zero basis contractions:
  rw [tensor4_entry_eq_orthonormal_sum M b i j k l]
  have hcoord_le1 : ∀ (a m : Fin 3), ‖(b a m : ℂ)‖ ≤ 1 := fun a m => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_apply_le_norm_R3 (b a) m).trans_eq (b.orthonormal.1 a)
  have hterm_le : ∀ a₁ a₂ a₃ a₄ : Fin 3,
      ‖(b a₁ i : ℂ) * (b a₂ j : ℂ) * (b a₃ k : ℂ) * (b a₄ l : ℂ) *
        quarticFormC3D M (b a₁) (b a₂) (b a₃) (b a₄)‖ ≤
      ‖quarticFormC3D M (b a₁) (b a₂) (b a₃) (b a₄)‖ := fun a₁ a₂ a₃ a₄ => by
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have hp12 : ‖(b a₁ i : ℂ)‖ * ‖(b a₂ j : ℂ)‖ ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul (hcoord_le1 a₁ i) (hcoord_le1 a₂ j) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hp123 : ‖(b a₁ i : ℂ)‖ * ‖(b a₂ j : ℂ)‖ * ‖(b a₃ k : ℂ)‖ ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul hp12 (hcoord_le1 a₃ k) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hp1234 : ‖(b a₁ i : ℂ)‖ * ‖(b a₂ j : ℂ)‖ * ‖(b a₃ k : ℂ)‖ * ‖(b a₄ l : ℂ)‖ ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul hp123 (hcoord_le1 a₄ l) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact (mul_le_mul_of_nonneg_right hp1234 (norm_nonneg _)).trans_eq (one_mul _)
  have hsum_norm : ‖∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ a₃ : Fin 3, ∑ a₄ : Fin 3,
      (b a₁ i : ℂ) * (b a₂ j : ℂ) * (b a₃ k : ℂ) * (b a₄ l : ℂ) *
        quarticFormC3D M (b a₁) (b a₂) (b a₃) (b a₄)‖ ≤
      ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ a₃ : Fin 3, ∑ a₄ : Fin 3,
        ‖quarticFormC3D M (b a₁) (b a₂) (b a₃) (b a₄)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₂ _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₃ _ => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₄ _ => hterm_le a₁ a₂ a₃ a₄)
  have e1000 : quarticFormC3D M (b 1) (b 0) (b 0) (b 0) = s1 := by
    dsimp only [s1]; rw [quarticFormC3D_sym01 hMsym, quarticFormC3D_sym12 hMsym,
      quarticFormC3D_sym23 hMsym]
  have e0100 : quarticFormC3D M (b 0) (b 1) (b 0) (b 0) = s1 := by
    dsimp only [s1]; rw [quarticFormC3D_sym12 hMsym, quarticFormC3D_sym23 hMsym]
  have e0010 : quarticFormC3D M (b 0) (b 0) (b 1) (b 0) = s1 :=
    quarticFormC3D_sym23 hMsym _ _ _ _
  have e1100 : quarticFormC3D M (b 1) (b 1) (b 0) (b 0) = s2 := by
    dsimp only [s2]; rw [quarticFormC3D_sym12 hMsym, quarticFormC3D_sym01 hMsym,
      quarticFormC3D_sym23 hMsym, quarticFormC3D_sym12 hMsym]
  have e1010 : quarticFormC3D M (b 1) (b 0) (b 1) (b 0) = s2 := by
    dsimp only [s2]; rw [quarticFormC3D_sym01 hMsym, quarticFormC3D_sym23 hMsym,
      quarticFormC3D_sym12 hMsym]
  have e1001 : quarticFormC3D M (b 1) (b 0) (b 0) (b 1) = s2 := by
    dsimp only [s2]; rw [quarticFormC3D_sym01 hMsym, quarticFormC3D_sym12 hMsym]
  have e0110 : quarticFormC3D M (b 0) (b 1) (b 1) (b 0) = s2 := by
    dsimp only [s2]; rw [quarticFormC3D_sym23 hMsym, quarticFormC3D_sym12 hMsym]
  have e0101 : quarticFormC3D M (b 0) (b 1) (b 0) (b 1) = s2 :=
    quarticFormC3D_sym12 hMsym _ _ _ _
  have e1110 : quarticFormC3D M (b 1) (b 1) (b 1) (b 0) = s3 := by
    dsimp only [s3]; rw [quarticFormC3D_sym23 hMsym, quarticFormC3D_sym12 hMsym,
      quarticFormC3D_sym01 hMsym]
  have e1101 : quarticFormC3D M (b 1) (b 1) (b 0) (b 1) = s3 := by
    dsimp only [s3]; rw [quarticFormC3D_sym12 hMsym, quarticFormC3D_sym01 hMsym]
  have e1011 : quarticFormC3D M (b 1) (b 0) (b 1) (b 1) = s3 :=
    quarticFormC3D_sym01 hMsym _ _ _ _
  have h16 : (∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ a₃ : Fin 3, ∑ a₄ : Fin 3,
      ‖quarticFormC3D M (b a₁) (b a₂) (b a₃) (b a₄)‖) =
      ‖s0‖ + 4 * ‖s1‖ + 6 * ‖s2‖ + 4 * ‖s3‖ + ‖s4‖ := by
    simp only [Fin.sum_univ_three, hz0, hz1, hz2, hz3, norm_zero, add_zero,
      e1000, e0100, e0010, e1100, e1010, e1001, e0110, e0101, e1110, e1101, e1011]
    dsimp only [s0, s1, s2, s3, s4]; ring
  refine hsum_norm.trans ?_
  rw [h16]
  have hcoeff_nn : 0 ≤ B_Q / α ^ 6 := by positivity
  calc ‖s0‖ + 4 * ‖s1‖ + 6 * ‖s2‖ + 4 * ‖s3‖ + ‖s4‖
      ≤ (1 / α ^ 6) * B_Q + 4 * ((9 / α ^ 6) * B_Q) + 6 * ((9 / α ^ 6) * B_Q) +
          4 * ((9 / α ^ 6) * B_Q) + (52 / α ^ 6) * B_Q := by linarith
    _ = 179 * (B_Q / α ^ 6) := by ring
    _ ≤ 256 * (B_Q / α ^ 6) := by linarith
    _ = (256 / α ^ 6) * B_Q := by ring

/-- **Visible Equatorial Belt Pointwise Order-4 Fourier Bound (`|⟪ξ, θ₀⟫| ≤ α ‖ξ‖`):**
For any `0 < η_dir` and `α = min (1 / 4) (η_dir / 6)`, every nonzero frequency `ξ ∈ ℝ³` satisfying
`|⟪ξ, θ₀⟫| ≤ α * ‖ξ‖` admits **5 great-circle unit directions** strictly inside the open cap
`‖θ - θ₀‖ < η_dir`, bounding `‖𝓕 (fun z => f z i j k l) ξ‖ ≤ (1024 * R_0 ^ 2 / α ^ 6) * δ_ray`
for all `81` components `(i, j, k, l) ∈ (Fin 3)⁴`! -/
theorem equatorial_belt_fourier_sym4_bound_3D {R_0 η_dir δ_ray : ℝ}
    (hR0 : 0 < R_0) (hη_pos : 0 < η_dir) (hδ_nn : 0 ≤ δ_ray)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {f : SymTensor4C3D} (hf_c : ∀ i j k l : Fin 3, Continuous (fun z => f z i j k l))
    (hfsym : ∀ z : R3, IsTotallySym4PtC3D (f z))
    (hsupp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, f z i j k l = 0)
    (hsol : ∀ (ζ : R3) (i j k : Fin 3),
      ∑ l : Fin 3, 𝓕 (fun z => f z i j k l) ζ * (ζ l : ℂ) = 0)
    (hcap_ray : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 f x θ‖ ≤ δ_ray)
    {ξ : R3} (hξ0 : ξ ≠ 0)
    (hbelt : |⟪ξ, θ₀⟫| ≤ min (1 / 4 : ℝ) (η_dir / 6) * ‖ξ‖) (i j k l : Fin 3) :
    let α := min (1 / 4 : ℝ) (η_dir / 6)
    ‖𝓕 (fun z => f z i j k l) ξ‖ ≤ (1024 * R_0 ^ 2 / α ^ 6) * δ_ray := by
  intro α
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le_quarter : α ≤ 1 / 4 := min_le_left _ _
  have hα_le_η : α ≤ η_dir / 6 := min_le_right _ _
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  set u₂ : R3 := (‖ξ‖⁻¹ : ℝ) • ξ
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
  set β : ℝ := ⟪u₂, θ₀⟫
  have hβ_abs : |β| ≤ α := by
    dsimp only [β, u₂]
    rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hξ_pos)]
    exact (inv_mul_le_iff₀ hξ_pos).mpr (by linarith [hbelt])
  have hβ_sq_le : β ^ 2 ≤ α ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg β) hβ_abs 2
  have hα_sq_le : α ^ 2 ≤ 1 / 16 := by
    calc α ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_le_quarter 2
      _ = 1 / 16 := by norm_num
  set w : R3 := θ₀ - β • u₂
  have hw_orth : ⟪u₂, w⟫ = 0 := by
    dsimp only [w]
    have hu₂_sq : ⟪u₂, u₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂_norm, one_pow]
    rw [inner_sub_right, real_inner_smul_right, hu₂_sq, mul_one]; dsimp only [β]; ring
  have hw_sq : ‖w‖ ^ 2 = 1 - β ^ 2 := by
    have hθ_eq : θ₀ = w + β • u₂ := by dsimp only [w]; abel
    have h1 : ‖θ₀‖ ^ 2 = ‖w‖ ^ 2 + β ^ 2 := by
      conv_lhs => rw [hθ_eq]
      exact norm_add_smul_orth_sq hu₂_norm hw_orth β
    rw [hθ₀, one_pow] at h1; linarith
  have hw_pos : 0 < ‖w‖ := by
    have h1 : (0 : ℝ) < ‖w‖ ^ 2 := by linarith
    nlinarith only [norm_nonneg w, h1]
  set u₀ : R3 := (‖w‖⁻¹ : ℝ) • w
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have hu₀_orth : ⟪u₂, u₀⟫ = 0 := by
    dsimp only [u₀]; rw [real_inner_smul_right, hw_orth, mul_zero]
  have hu₀_dist : ‖u₀ - θ₀‖ ≤ (3 / 2 : ℝ) * α := by
    have h_inn : ⟪u₀, θ₀⟫ = ‖w‖ := by
      have hθ_eq : θ₀ = w + β • u₂ := by dsimp only [w]; abel
      rw [hθ_eq, inner_add_right, real_inner_smul_right, real_inner_comm u₂ u₀, hu₀_orth,
        mul_zero, add_zero]
      dsimp only [u₀]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hw_pos.ne', one_mul]
    have hdist_sq : ‖u₀ - θ₀‖ ^ 2 = 2 * (1 - ‖w‖) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₀_norm, hθ₀,
        real_inner_comm u₀ θ₀, h_inn]; ring
    have h1mw : 1 - ‖w‖ ≤ β ^ 2 := by
      have hprod : (1 - ‖w‖) * (1 + ‖w‖) = β ^ 2 := by nlinarith only [hw_sq]
      have hnn : 0 ≤ 1 - ‖w‖ := by nlinarith only [hw_sq, sq_nonneg β, norm_nonneg w]
      nlinarith only [hprod, hnn, norm_nonneg w]
    have hsq_le : ‖u₀ - θ₀‖ ^ 2 ≤ ((3 / 2 : ℝ) * α) ^ 2 := by
      calc ‖u₀ - θ₀‖ ^ 2 = 2 * (1 - ‖w‖) := hdist_sq
        _ ≤ 2 * β ^ 2 := mul_le_mul_of_nonneg_left h1mw (by norm_num)
        _ ≤ 2 * α ^ 2 := mul_le_mul_of_nonneg_left hβ_sq_le (by norm_num)
        _ ≤ ((3 / 2 : ℝ) * α) ^ 2 := by nlinarith only [sq_nonneg α]
    nlinarith only [norm_nonneg (u₀ - θ₀), hα_pos, hsq_le]
  let v_pair : Fin 3 → R3 := fun r => if r = 0 then u₀ else u₂
  have hv_orth : Orthonormal ℝ (({(0 : Fin 3), (2 : Fin 3)} : Set (Fin 3)).domRestrict v_pair) := by
    refine ⟨fun ⟨a, ha⟩ => ?_, fun {x y} hxy => ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · simpa [v_pair] using hu₀_norm
      · simpa [v_pair] using hu₂_norm
    · rcases x with ⟨a, ha⟩; rcases y with ⟨c, hc⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hc
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
      · exfalso; exact hxy rfl
      · change ⟪u₀, u₂⟫ = 0; rw [real_inner_comm u₂ u₀, hu₀_orth]
      · change ⟪u₂, u₀⟫ = 0; exact hu₀_orth
      · exfalso; exact hxy rfl
  have hcard : Module.finrank ℝ R3 = Fintype.card (Fin 3) := by simp
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = u₀ := by simpa [v_pair] using hb 0 (by simp)
  have hb2 : b 2 = u₂ := by simpa [v_pair] using hb 2 (by simp)
  have hξ_eq : ξ = ‖ξ‖ • b 2 := by
    rw [hb2]; dsimp only [u₂]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
  have hξ_b0 : ⟪ξ, b 0⟫ = 0 := by
    rw [hξ_eq, real_inner_smul_left, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0), mul_zero]
  have hξ_b1 : ⟪ξ, b 1⟫ = 0 := by
    rw [hξ_eq, real_inner_smul_left, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1), mul_zero]
  -- Helper for any angle φ with |φ| ≤ 2 * α:
  have hprobe : ∀ φ : ℝ, |φ| ≤ 2 * α →
      let θ_φ := Real.cos φ • b 0 + Real.sin φ • b 1
      ‖θ_φ‖ = 1 ∧ ‖θ_φ - θ₀‖ < η_dir ∧ ⟪ξ, θ_φ⟫ = 0 := fun φ hφ => by
    intro θ_φ
    have hb10 : ⟪b 1, Real.cos φ • b 0⟫ = 0 := by
      rw [real_inner_smul_right, b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero]
    have hnorm1 : ‖θ_φ‖ = 1 := by
      have hsq : ‖θ_φ‖ ^ 2 = 1 := by
        dsimp only [θ_φ]
        rw [norm_add_smul_orth_sq (b.orthonormal.1 1) hb10 (Real.sin φ), norm_smul,
          Real.norm_eq_abs, b.orthonormal.1 0, mul_one, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith only [norm_nonneg θ_φ, hsq]
    have hdist_b0 : ‖θ_φ - b 0‖ ≤ 2 * α := by
      have hrew : θ_φ - b 0 = (Real.cos φ - 1) • b 0 + Real.sin φ • b 1 := by
        dsimp only [θ_φ]; ext r; simp; ring
      have hb10' : ⟪b 1, (Real.cos φ - 1) • b 0⟫ = 0 := by
        rw [real_inner_smul_right, b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero]
      have hsq : ‖θ_φ - b 0‖ ^ 2 ≤ (2 * α) ^ 2 := by
        rw [hrew, norm_add_smul_orth_sq (b.orthonormal.1 1) hb10' (Real.sin φ), norm_smul,
          Real.norm_eq_abs, b.orthonormal.1 0, mul_one, sq_abs]
        have hexp : (Real.cos φ - 1) ^ 2 + Real.sin φ ^ 2 =
            (Real.cos φ ^ 2 + Real.sin φ ^ 2) + 1 - 2 * Real.cos φ := by ring
        have hsc := Real.cos_sq_add_sin_sq φ
        have hcos : 1 - φ ^ 2 / 2 ≤ Real.cos φ := Real.one_sub_sq_div_two_le_cos
        have hφ2 : φ ^ 2 ≤ (2 * α) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg φ) hφ 2
        rw [hexp, hsc]; linarith
      nlinarith only [norm_nonneg (θ_φ - b 0), hα_pos, hsq]
    have hcap : ‖θ_φ - θ₀‖ < η_dir := by
      calc ‖θ_φ - θ₀‖ ≤ ‖θ_φ - b 0‖ + ‖b 0 - θ₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * α + (3 / 2 : ℝ) * α := add_le_add hdist_b0 (by rwa [hb0])
        _ < η_dir := by linarith
    have horth_ξ : ⟪ξ, θ_φ⟫ = 0 := by
      dsimp only [θ_φ]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hξ_b0, hξ_b1]; ring
    exact ⟨hnorm1, hcap, horth_ξ⟩
  have hpp1 := hprobe α (by rw [abs_of_pos hα_pos]; linarith)
  have hpm1 := hprobe (-α) (by rw [abs_neg, abs_of_pos hα_pos]; linarith)
  have hpp2 := hprobe (2 * α) (by rw [abs_of_pos (by positivity)])
  have hpm2 := hprobe (-(2 * α)) (by rw [abs_neg, abs_of_pos (by positivity)])
  have hcap0 : ‖b 0 - θ₀‖ < η_dir := by rw [hb0]; linarith
  let M : Tensor4PtC3D := fun r₁ r₂ r₃ r₄ => 𝓕 (fun z => f z r₁ r₂ r₃ r₄) ξ
  have hMsym : IsTotallySym4PtC3D M :=
    ⟨fun r₁ r₂ r₃ r₄ => by
      have hfn : (fun z => f z r₂ r₁ r₃ r₄) = fun z => f z r₁ r₂ r₃ r₄ :=
        funext fun z => (hfsym z).1 r₁ r₂ r₃ r₄
      dsimp only [M]; rw [hfn],
     fun r₁ r₂ r₃ r₄ => by
      have hfn : (fun z => f z r₁ r₃ r₂ r₄) = fun z => f z r₁ r₂ r₃ r₄ :=
        funext fun z => (hfsym z).2.1 r₁ r₂ r₃ r₄
      dsimp only [M]; rw [hfn],
     fun r₁ r₂ r₃ r₄ => by
      have hfn : (fun z => f z r₁ r₂ r₄ r₃) = fun z => f z r₁ r₂ r₃ r₄ :=
        funext fun z => (hfsym z).2.2 r₁ r₂ r₃ r₄
      dsimp only [M]; rw [hfn]⟩
  have hMsol : ∀ r₁ r₂ r₃ : Fin 3, ∑ r₄ : Fin 3, M r₁ r₂ r₃ r₄ * (b 2 r₄ : ℂ) = 0 :=
    fun r₁ r₂ r₃ => by
      rw [hb2]
      have h1 : ∑ r₄ : Fin 3, M r₁ r₂ r₃ r₄ * (u₂ r₄ : ℂ) =
          ((‖ξ‖⁻¹ : ℝ) : ℂ) * ∑ r₄ : Fin 3, M r₁ r₂ r₃ r₄ * (ξ r₄ : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₄ _ => ?_
        dsimp only [u₂]; simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
      rw [h1, hsol ξ r₁ r₂ r₃, mul_zero]
  have hQ0 := fourier_slice_quarticFormC3D_le_of_rayTransform4_le hR0 hδ_nn hf_c hsupp
    (b.orthonormal.1 0) hξ_b0 (fun x hx => hcap_ray (b 0) x (b.orthonormal.1 0) hcap0 hx)
  have hQp1 := fourier_slice_quarticFormC3D_le_of_rayTransform4_le hR0 hδ_nn hf_c hsupp
    hpp1.1 hpp1.2.2 (fun x hx => hcap_ray _ x hpp1.1 hpp1.2.1 hx)
  have hQm1 : ‖quarticFormC3D M (Real.cos α • b 0 - Real.sin α • b 1)
      (Real.cos α • b 0 - Real.sin α • b 1)
      (Real.cos α • b 0 - Real.sin α • b 1)
      (Real.cos α • b 0 - Real.sin α • b 1)‖ ≤ 4 * R_0 ^ 2 * δ_ray := by
    have hrew : Real.cos α • b 0 - Real.sin α • b 1 =
        Real.cos (-α) • b 0 + Real.sin (-α) • b 1 := by
      rw [Real.cos_neg, Real.sin_neg, sub_eq_add_neg, neg_smul]
    rw [hrew]
    exact fourier_slice_quarticFormC3D_le_of_rayTransform4_le hR0 hδ_nn hf_c hsupp
      hpm1.1 hpm1.2.2 (fun x hx => hcap_ray _ x hpm1.1 hpm1.2.1 hx)
  have hQp2 := fourier_slice_quarticFormC3D_le_of_rayTransform4_le hR0 hδ_nn hf_c hsupp
    hpp2.1 hpp2.2.2 (fun x hx => hcap_ray _ x hpp2.1 hpp2.2.1 hx)
  have hQm2 : ‖quarticFormC3D M (Real.cos (2 * α) • b 0 - Real.sin (2 * α) • b 1)
      (Real.cos (2 * α) • b 0 - Real.sin (2 * α) • b 1)
      (Real.cos (2 * α) • b 0 - Real.sin (2 * α) • b 1)
      (Real.cos (2 * α) • b 0 - Real.sin (2 * α) • b 1)‖ ≤ 4 * R_0 ^ 2 * δ_ray := by
    have hrew : Real.cos (2 * α) • b 0 - Real.sin (2 * α) • b 1 =
        Real.cos (-(2 * α)) • b 0 + Real.sin (-(2 * α)) • b 1 := by
      rw [Real.cos_neg, Real.sin_neg, sub_eq_add_neg, neg_smul]
    rw [hrew]
    exact fourier_slice_quarticFormC3D_le_of_rayTransform4_le hR0 hδ_nn hf_c hsupp
      hpm2.1 hpm2.2.2 (fun x hx => hcap_ray _ x hpm2.1 hpm2.2.1 hx)
  have hentry := solenoidal_five_angle_sym4_entry_bound_3D hMsym b hMsol hα_pos hα_le_quarter
    (by positivity) hQ0 hQp1 hQm1 hQp2 hQm2 i j k l
  exact hentry.trans_eq (by ring)

/-- **Spatial Order-4 Solenoidality `∑_l ∂_l S_{ijkl} = 0` Implies Fourier Solenoidality
`∑_l (𝓕 S_{ijkl})(ζ) ζ_l = 0`:** -/
theorem fourier_solenoidal_of_divFreeSym4_3D {R_0 : ℝ} (_hR0 : 0 < R_0)
    {S : HookeField3D}
    (hS_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S z i j k l))
    (hsupp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S z i j k l = 0)
    (hdiv : IsDivFreeSym4_3D S) :
    ∀ (ζ : R3) (i j k : Fin 3),
      ∑ l : Fin 3, 𝓕 (fun z => realHookeToSymTensor4 S z i j k l) ζ * (ζ l : ℂ) = 0 := by
  intro ζ i j k
  have hFd : ∀ l : Fin 3,
      𝓕 (fun z => ((dR3 l (fun y => S y i j k l) z : ℝ) : ℂ)) ζ =
        (2 * Real.pi * Complex.I * (ζ l : ℂ)) *
          𝓕 (fun z => realHookeToSymTensor4 S z i j k l) ζ := fun l =>
    fourier_dR3_ofReal (hS_cd i j k l) (fun z hz => hsupp z hz i j k l) l ζ
  have hdl_int : ∀ l : Fin 3,
      Integrable (fun x : R3 =>
        Real.fourierChar (-⟪x, ζ⟫) • ((dR3 l (fun y => S y i j k l) x : ℝ) : ℂ)) volume :=
    fun l => by
      have hc : Continuous (fun x : R3 => ((dR3 l (fun y => S y i j k l) x : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((contDiff_nat_dR3 (m := 0) l
            ((hS_cd i j k l) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous)
      have hcs : HasCompactSupport (fun x : R3 => ((dR3 l (fun y => S y i j k l) x : ℝ) : ℂ)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
          fun z hz => by
            rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
            have hd0 := dR3_eq_zero_of_outside (fun y hy => hsupp y hy i j k l) l (not_le.mp hgt)
            exact hz (by simp [hd0])
      have h1 : Integrable (fun x : R3 => ((dR3 l (fun y => S y i j k l) x : ℝ) : ℂ)) volume :=
        hc.integrable_of_hasCompactSupport hcs
      refine h1.norm.mono'
        (((Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
          h1.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul])
  have hsum_zero : ∑ l : Fin 3,
      𝓕 (fun z => ((dR3 l (fun y => S y i j k l) z : ℝ) : ℂ)) ζ = 0 := by
    simp_rw [Real.fourier_eq]
    rw [← integral_finsetSum Finset.univ fun l _ => hdl_int l]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    change ∑ l : Fin 3,
      (Real.fourierChar (-⟪x, ζ⟫) : ℂ) * ((dR3 l (fun y => S y i j k l) x : ℝ) : ℂ) = 0
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hdiv x i j k, Complex.ofReal_zero, mul_zero]
  have hrel : (2 * (Real.pi : ℂ) * Complex.I) *
      (∑ l : Fin 3, 𝓕 (fun z => realHookeToSymTensor4 S z i j k l) ζ * (ζ l : ℂ)) = 0 := by
    calc (2 * (Real.pi : ℂ) * Complex.I) *
          (∑ l : Fin 3, 𝓕 (fun z => realHookeToSymTensor4 S z i j k l) ζ * (ζ l : ℂ))
        = ∑ l : Fin 3, (2 * Real.pi * Complex.I * (ζ l : ℂ)) *
            𝓕 (fun z => realHookeToSymTensor4 S z i j k l) ζ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l : Fin 3, 𝓕 (fun z => ((dR3 l (fun y => S y i j k l) z : ℝ) : ℂ)) ζ := by
            simp_rw [← hFd]
      _ = 0 := hsum_zero
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact (mul_eq_zero.mp hrel).resolve_left hne

/-- **Exact Open-Cap (`‖θ - θ₀‖ < η_dir`) Order-4 Solenoidal X-Ray Uniqueness (`I₄`):**
If two `C¹` totally symmetric divergence-free 4-tensors `S₁, S₂ : HookeField3D` supported in
`closedBall 0 R_0` (`0 < R_0`) have identical longitudinal `rayTransform4` integrals on any open
direction cap `‖θ - θ₀‖ < η_dir` (`0 < η_dir`), then `S₁ z i j k l = S₂ z i j k l` everywhere on
`ℝ³`! -/
theorem solenoidal_sym4_open_cap_rayTransform4_exact_uniqueness_3D
    {R_0 η_dir : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {S₁ S₂ : HookeField3D}
    (hS₁_sym : ∀ z : R3, IsTotallySym4PtR3D (S₁ z))
    (hS₂_sym : ∀ z : R3, IsTotallySym4PtR3D (S₂ z))
    (hS₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S₁ z i j k l))
    (hS₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S₂ z i j k l))
    (hdiv₁ : IsDivFreeSym4_3D S₁) (hdiv₂ : IsDivFreeSym4_3D S₂)
    (hsupp₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S₁ z i j k l = 0)
    (hsupp₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S₂ z i j k l = 0)
    (hcap_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform4 (realHookeToSymTensor4 S₁) x θ =
        rayTransform4 (realHookeToSymTensor4 S₂) x θ) :
    ∀ (z : R3) (i j k l : Fin 3), S₁ z i j k l = S₂ z i j k l := by
  set α : ℝ := min (1 / 4 : ℝ) (η_dir / 6)
  set L : ℝ := 3 * R_0
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le_half : α ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  let Sd : HookeField3D := fun z i j k l => S₁ z i j k l - S₂ z i j k l
  have hSd_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => Sd z i j k l) :=
    fun i j k l => (hS₁_cd i j k l).sub (hS₂_cd i j k l)
  have hSd_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, Sd z i j k l = 0 :=
    fun z hz i j k l => by dsimp only [Sd]; rw [hsupp₁ z hz i j k l, hsupp₂ z hz i j k l, sub_self]
  have hSd_div : IsDivFreeSym4_3D Sd := fun z i j k => by
    have hterm : ∀ l : Fin 3,
        dR3 l (fun y => Sd y i j k l) z =
          dR3 l (fun y => S₁ y i j k l) z - dR3 l (fun y => S₂ y i j k l) z := fun l =>
      dR3_sub_apply ((hS₁_cd i j k l).differentiable one_ne_zero)
        ((hS₂_cd i j k l).differentiable one_ne_zero) l z
    simp_rw [hterm, Finset.sum_sub_distrib, hdiv₁ z i j k, hdiv₂ z i j k, sub_self]
  have hsol := fourier_solenoidal_of_divFreeSym4_3D hR0_pos hSd_cd hSd_supp hSd_div
  let f : SymTensor4C3D := realHookeToSymTensor4 Sd
  have hf_c : ∀ i j k l : Fin 3, Continuous (fun z => f z i j k l) := fun i j k l =>
    Complex.continuous_ofReal.comp (hSd_cd i j k l).continuous
  have hfsym : ∀ z : R3, IsTotallySym4PtC3D (f z) := fun z =>
    ⟨fun i j k l => by
      dsimp only [f, realHookeToSymTensor4, Sd]; rw [(hS₁_sym z).1, (hS₂_sym z).1],
     fun i j k l => by
      dsimp only [f, realHookeToSymTensor4, Sd]; rw [(hS₁_sym z).2.1, (hS₂_sym z).2.1],
     fun i j k l => by
      dsimp only [f, realHookeToSymTensor4, Sd]; rw [(hS₁_sym z).2.2, (hS₂_sym z).2.2]⟩
  have hf_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, f z i j k l = 0 :=
    fun z hz i j k l => by simp [f, realHookeToSymTensor4, hSd_supp z hz i j k l]
  have hcap_ray0 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 f x θ‖ ≤ 0 := fun θ x hθ hdir hx => by
    have hline_int : ∀ (S : HookeField3D),
        (∀ i j k l : Fin 3, Continuous (fun z => S z i j k l)) →
        (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S z i j k l = 0) →
        Integrable (fun s : ℝ =>
          quarticFormC3D (realHookeToSymTensor4 S (x + s • θ)) θ θ θ θ) volume :=
      fun S hSc hSs => by
        have hpt_c : Continuous (fun s : ℝ => x + s • θ) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hc : Continuous (fun s : ℝ =>
            quarticFormC3D (realHookeToSymTensor4 S (x + s • θ)) θ θ θ θ) :=
          continuous_finsetSumC3D Finset.univ fun r₁ _ =>
            continuous_finsetSumC3D Finset.univ fun r₂ _ =>
              continuous_finsetSumC3D Finset.univ fun r₃ _ =>
                continuous_finsetSumC3D Finset.univ fun r₄ _ =>
                  (((((Complex.continuous_ofReal.comp ((hSc r₁ r₂ r₃ r₄).comp hpt_c)).mul
                    continuous_const).mul continuous_const).mul continuous_const).mul
                    continuous_const)
        have hcs : HasCompactSupport (fun s : ℝ =>
            quarticFormC3D (realHookeToSymTensor4 S (x + s • θ)) θ θ θ θ) :=
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Set.Icc (-R_0) R_0)
            fun s hs => by
              rw [Set.mem_Icc]; by_contra hout
              have hgt_s : R_0 < |s| := by
                simp only [not_and_or, not_le] at hout
                rcases hout with h1 | h2
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              have hnsq : R_0 ^ 2 < ‖x + s • θ‖ ^ 2 := by
                rw [norm_add_smul_orth_sq hθ hx s]
                have hs2 := pow_lt_pow_left₀ hgt_s hR0_pos.le two_ne_zero
                rw [sq_abs] at hs2; nlinarith [sq_nonneg ‖x‖]
              have hnorm : R_0 < ‖x + s • θ‖ := by
                nlinarith [norm_nonneg (x + s • θ), hR0_pos, hnsq]
              exact hs (by unfold quarticFormC3D realHookeToSymTensor4; simp [hSs _ hnorm])
        exact hc.integrable_of_hasCompactSupport hcs
    have hi1 := hline_int S₁ (fun a b c d => (hS₁_cd a b c d).continuous) hsupp₁
    have hi2 := hline_int S₂ (fun a b c d => (hS₂_cd a b c d).continuous) hsupp₂
    have hdiff : rayTransform4 f x θ =
        rayTransform4 (realHookeToSymTensor4 S₁) x θ -
          rayTransform4 (realHookeToSymTensor4 S₂) x θ := by
      unfold rayTransform4
      have hpt : (fun s : ℝ => quarticFormC3D (f (x + s • θ)) θ θ θ θ) =
          fun s => quarticFormC3D (realHookeToSymTensor4 S₁ (x + s • θ)) θ θ θ θ -
            quarticFormC3D (realHookeToSymTensor4 S₂ (x + s • θ)) θ θ θ θ :=
        funext fun s => by
          unfold quarticFormC3D
          dsimp only [f, realHookeToSymTensor4, Sd]
          simp_rw [Complex.ofReal_sub, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hpt, integral_sub hi1 hi2]
    rw [hdiff, hcap_eq θ x hθ hdir hx, sub_self, norm_zero]
  obtain ⟨e_perp, he_norm, he_orth⟩ := exists_unit_orth_vec_3D hθ₀
  intro z i j k l
  let g : R3 → ℂ := fun y => f y i j k l
  have hg_cd : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp (hSd_cd i j k l)
  have hg_box_supp : ∀ x : R3, x ∉ boxSetND e3 L → g x = 0 := fun x hx =>
    hf_supp x (norm_gt_of_notMem_three_box_3D hR0_pos hx) i j k l
  obtain ⟨Mg_raw, hMg_raw⟩ :=
    (isCompact_closedBall (0 : R3) (Real.sqrt 3 * (L / 2))).exists_bound_of_continuousOn
      hg_cd.continuous.continuousOn
  set Mg : ℝ := max Mg_raw 0
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hg_bd : ∀ x ∈ boxSetND e3 L, ‖g x‖ ≤ Mg := fun x hx => by
    have hmem : x ∈ Metric.closedBall (0 : R3) (Real.sqrt 3 * (L / 2)) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_sqrt3_half_L_of_mem_3D hL_pos hx
    exact (hMg_raw x hmem).trans (le_max_left _ _)
  set C_tail : ℝ := ∑ m : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 m g x‖ ^ 2
  have hCtail_nn : 0 ≤ C_tail :=
    Finset.sum_nonneg fun _ _ => setIntegral_nonneg (measurableSet_boxSetND e3 L)
      fun _ _ => sq_nonneg _
  have hfor_R' : ∀ R' : ℝ, 0 < R' →
      ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 ≤ (1 / R' ^ 2) * C_tail := fun R' hR' => by
    have hball0 : ∀ ζ ∈ Metric.closedBall (R' • e_perp) ((α / 2) * R'),
        ‖boxFourier3D L g ζ‖ ≤ 0 := fun ζ hζ => by
      obtain ⟨hζ_ne, hζ_belt⟩ :=
        equatorial_ball_subset_belt_3D hR' hα_pos hα_le_half hθ₀ he_norm he_orth hζ
      rw [boxFourier3D_eq_fourier_rescaled hg_box_supp ζ]
      set c_pi : ℝ := -(2 * Real.pi)⁻¹
      have hc_abs : |c_pi| = (2 * Real.pi)⁻¹ := by
        dsimp only [c_pi]; rw [abs_neg, abs_of_pos (by positivity)]
      have hc_ne : c_pi ≠ 0 :=
        neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
      have hζ'_belt : |⟪c_pi • ζ, θ₀⟫| ≤ α * ‖c_pi • ζ‖ := by
        rw [real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs, hc_abs]
        calc (2 * Real.pi)⁻¹ * |⟪ζ, θ₀⟫|
            ≤ (2 * Real.pi)⁻¹ * (α * ‖ζ‖) := mul_le_mul_of_nonneg_left hζ_belt (by positivity)
          _ = α * ((2 * Real.pi)⁻¹ * ‖ζ‖) := by ring
      have hb := equatorial_belt_fourier_sym4_bound_3D hR0_pos hη_dir_pos le_rfl hθ₀
        hf_c hfsym hf_supp hsol hcap_ray0 (smul_ne_zero hc_ne hζ_ne) hζ'_belt i j k l
      simpa using hb
    have hprop0 := equatorial_hadamard_boxFourier_propagation_3D hL_pos hMg_nn hR'
      hα_pos hα_le_half le_rfl (by positivity) he_norm hg_cd.continuous hg_bd hball0
    have hlow0 : ∀ ξ : R3, ‖ξ‖ ≤ R' → ‖boxFourier3D L g ξ‖ ≤ 0 := fun ξ hξ => by
      have h1 := hprop0 ξ hξ
      have hθ_ne : ((1 / (2 : ℝ)) ^ Nat.ceil (32 / α)) ≠ 0 := by positivity
      rw [Real.zero_rpow hθ_ne, zero_mul] at h1
      exact h1
    have hplan := plancherel_box_fourier_split_3D hL_pos hR' le_rfl hg_cd hg_box_supp hlow0
    simpa [C_tail] using hplan
  have hint_zero : ∫ y : R3, ‖g y‖ ^ 2 = 0 := by
    have hbox_eq : ∫ y : R3, ‖g y‖ ^ 2 = ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hg_box_supp x hx, norm_zero, zero_pow two_ne_zero]).symm
    rw [hbox_eq]
    set I := ∫ x in boxSetND e3 L, ‖g x‖ ^ 2
    have hI_nn : 0 ≤ I :=
      setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _
    by_contra hne
    have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hne)
    set R' : ℝ := Real.sqrt (C_tail / I) + 1
    have hR'_pos : 0 < R' := by dsimp only [R']; positivity
    have hbd := hfor_R' R' hR'_pos
    have hR'2_gt : C_tail / I < R' ^ 2 := by
      have h1 : Real.sqrt (C_tail / I) < R' := by dsimp only [R']; linarith
      calc C_tail / I = (Real.sqrt (C_tail / I)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < R' ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    have hlt : (1 / R' ^ 2) * C_tail < I := by
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
      have hmul := (div_lt_iff₀ hI_pos).mp hR'2_gt
      linarith [mul_comm I (R' ^ 2)]
    linarith
  have hg2_int : Integrable (fun y : R3 => ‖g y‖ ^ 2) volume := by
    have hcs : HasCompactSupport (fun y : R3 => ‖g y‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun y hy => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hy (by simp [g, hf_supp y (not_le.mp hgt) i j k l])
    exact (hg_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport hcs
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun y => sq_nonneg ‖g y‖) hg2_int).mp hint_zero
  have hpt_eq : (fun y : R3 => ‖g y‖ ^ 2) = fun _ => (0 : ℝ) :=
    (hg_cd.continuous.norm.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
  have hz0 : ‖((S₁ z i j k l - S₂ z i j k l : ℝ) : ℂ)‖ ^ 2 = 0 := congrFun hpt_eq z
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_eq_zero_iff] at hz0
  exact sub_eq_zero.mp hz0

/-- **Quantitative Open-Cap (`‖θ - θ₀‖ < η_dir`) Order-4 Solenoidal Squared-Logarithmic `L²(ℝ³)`
Stability (`O(1 / (log(1 / η_4))²)` Across All `81` Entries):** -/
theorem solenoidal_sym4_open_cap_rayTransform4_log_stability_3D
    {R_0 η_dir M_S0 M_S1 δ_ray4 : ℝ}
    (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir)
    (hMS0_nn : 0 ≤ M_S0) (_hMS1_nn : 0 ≤ M_S1) (hδ_nn : 0 ≤ δ_ray4)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {S₁ S₂ : HookeField3D}
    (hS₁_sym : ∀ z : R3, IsTotallySym4PtR3D (S₁ z))
    (hS₂_sym : ∀ z : R3, IsTotallySym4PtR3D (S₂ z))
    (hS₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S₁ z i j k l))
    (hS₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S₂ z i j k l))
    (hdiv₁ : IsDivFreeSym4_3D S₁) (hdiv₂ : IsDivFreeSym4_3D S₂)
    (hsupp₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S₁ z i j k l = 0)
    (hsupp₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S₂ z i j k l = 0)
    (hS₁_bd : ∀ (z : R3) (i j k l : Fin 3), |S₁ z i j k l| ≤ M_S0)
    (hS₂_bd : ∀ (z : R3) (i j k l : Fin 3), |S₂ z i j k l| ≤ M_S0)
    (hS₁_d : ∀ (z : R3) (i j k l m : Fin 3), |dR3 m (fun y => S₁ y i j k l) z| ≤ M_S1)
    (hS₂_d : ∀ (z : R3) (i j k l m : Fin 3), |dR3 m (fun y => S₂ y i j k l) z| ≤ M_S1)
    (hcap_ray : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 S₁) x θ -
        rayTransform4 (realHookeToSymTensor4 S₂) x θ‖ ≤ δ_ray4)
    (hη_pos : 0 < (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) * δ_ray4)
    (hη_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) * δ_ray4 < 1) :
    let α := min (1 / 4 : ℝ) (η_dir / 6)
    let N := Nat.ceil (32 / α)
    let θ_α := (1 / (2 : ℝ)) ^ N
    let L := 3 * R_0
    let η_4 := (1024 * R_0 ^ 2 / α ^ 6) * δ_ray4
    let A_4 := 1 + (2 * M_S0 + 1) * L ^ 3
    let C_stab4 := 81 * (((A_4 ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (10 / (3 * θ_α)) ^ 5 + (192 * L ^ 5 * M_S1 ^ 2) / θ_α ^ 2)
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, (S₁ z i j k l - S₂ z i j k l) ^ 2) ≤
      C_stab4 / (Real.log (1 / η_4)) ^ 2 := by
  intro α N θ_α L η_4 A_4 C_stab4
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le_half : α ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hθ_pos : 0 < θ_α := by dsimp only [θ_α]; positivity
  have hθ_le1 : θ_α ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set s : ℝ := Real.log (1 / η_4)
  have hs_pos : 0 < s := Real.log_pos (one_lt_one_div hη_pos hη_lt1)
  set R' : ℝ := (θ_α / (4 * L)) * s
  have hR'_pos : 0 < R' := by dsimp only [R']; positivity
  let Sd : HookeField3D := fun z i j k l => S₁ z i j k l - S₂ z i j k l
  have hSd_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => Sd z i j k l) :=
    fun i j k l => (hS₁_cd i j k l).sub (hS₂_cd i j k l)
  have hSd_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, Sd z i j k l = 0 :=
    fun z hz i j k l => by dsimp only [Sd]; rw [hsupp₁ z hz i j k l, hsupp₂ z hz i j k l, sub_self]
  have hSd_div : IsDivFreeSym4_3D Sd := fun z i j k => by
    have hterm : ∀ l : Fin 3,
        dR3 l (fun y => Sd y i j k l) z =
          dR3 l (fun y => S₁ y i j k l) z - dR3 l (fun y => S₂ y i j k l) z := fun l =>
      dR3_sub_apply ((hS₁_cd i j k l).differentiable one_ne_zero)
        ((hS₂_cd i j k l).differentiable one_ne_zero) l z
    simp_rw [hterm, Finset.sum_sub_distrib, hdiv₁ z i j k, hdiv₂ z i j k, sub_self]
  have hsol := fourier_solenoidal_of_divFreeSym4_3D hR0_pos hSd_cd hSd_supp hSd_div
  let f : SymTensor4C3D := realHookeToSymTensor4 Sd
  have hf_c : ∀ i j k l : Fin 3, Continuous (fun z => f z i j k l) := fun i j k l =>
    Complex.continuous_ofReal.comp (hSd_cd i j k l).continuous
  have hfsym : ∀ z : R3, IsTotallySym4PtC3D (f z) := fun z =>
    ⟨fun i j k l => by
      dsimp only [f, realHookeToSymTensor4, Sd]; rw [(hS₁_sym z).1, (hS₂_sym z).1],
     fun i j k l => by
      dsimp only [f, realHookeToSymTensor4, Sd]; rw [(hS₁_sym z).2.1, (hS₂_sym z).2.1],
     fun i j k l => by
      dsimp only [f, realHookeToSymTensor4, Sd]; rw [(hS₁_sym z).2.2, (hS₂_sym z).2.2]⟩
  have hf_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, f z i j k l = 0 :=
    fun z hz i j k l => by simp [f, realHookeToSymTensor4, hSd_supp z hz i j k l]
  have hcap_f : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 f x θ‖ ≤ δ_ray4 := fun θ x hθ hdir hx => by
    have hline_int : ∀ (S : HookeField3D),
        (∀ i j k l : Fin 3, Continuous (fun z => S z i j k l)) →
        (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S z i j k l = 0) →
        Integrable (fun t : ℝ =>
          quarticFormC3D (realHookeToSymTensor4 S (x + t • θ)) θ θ θ θ) volume :=
      fun S hSc hSs => by
        have hpt_c : Continuous (fun t : ℝ => x + t • θ) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hc : Continuous (fun t : ℝ =>
            quarticFormC3D (realHookeToSymTensor4 S (x + t • θ)) θ θ θ θ) :=
          continuous_finsetSumC3D Finset.univ fun r₁ _ =>
            continuous_finsetSumC3D Finset.univ fun r₂ _ =>
              continuous_finsetSumC3D Finset.univ fun r₃ _ =>
                continuous_finsetSumC3D Finset.univ fun r₄ _ =>
                  (((((Complex.continuous_ofReal.comp ((hSc r₁ r₂ r₃ r₄).comp hpt_c)).mul
                    continuous_const).mul continuous_const).mul continuous_const).mul
                    continuous_const)
        have hcs : HasCompactSupport (fun t : ℝ =>
            quarticFormC3D (realHookeToSymTensor4 S (x + t • θ)) θ θ θ θ) :=
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Set.Icc (-R_0) R_0)
            fun t ht => by
              rw [Set.mem_Icc]; by_contra hout
              have hgt_t : R_0 < |t| := by
                simp only [not_and_or, not_le] at hout
                rcases hout with h1 | h2
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              have hnsq : R_0 ^ 2 < ‖x + t • θ‖ ^ 2 := by
                rw [norm_add_smul_orth_sq hθ hx t]
                have ht2 := pow_lt_pow_left₀ hgt_t hR0_pos.le two_ne_zero
                rw [sq_abs] at ht2; nlinarith [sq_nonneg ‖x‖]
              have hnorm : R_0 < ‖x + t • θ‖ := by
                nlinarith [norm_nonneg (x + t • θ), hR0_pos, hnsq]
              exact ht (by unfold quarticFormC3D realHookeToSymTensor4; simp [hSs _ hnorm])
        exact hc.integrable_of_hasCompactSupport hcs
    have hi1 := hline_int S₁ (fun a b c d => (hS₁_cd a b c d).continuous) hsupp₁
    have hi2 := hline_int S₂ (fun a b c d => (hS₂_cd a b c d).continuous) hsupp₂
    have hdiff : rayTransform4 f x θ =
        rayTransform4 (realHookeToSymTensor4 S₁) x θ -
          rayTransform4 (realHookeToSymTensor4 S₂) x θ := by
      unfold rayTransform4
      have hpt : (fun t : ℝ => quarticFormC3D (f (x + t • θ)) θ θ θ θ) =
          fun t => quarticFormC3D (realHookeToSymTensor4 S₁ (x + t • θ)) θ θ θ θ -
            quarticFormC3D (realHookeToSymTensor4 S₂ (x + t • θ)) θ θ θ θ :=
        funext fun t => by
          unfold quarticFormC3D; dsimp only [f, realHookeToSymTensor4, Sd]
          simp_rw [Complex.ofReal_sub, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hpt, integral_sub hi1 hi2]
    rw [hdiff]; exact hcap_ray θ x hθ hdir hx
  obtain ⟨e_perp, he_norm, he_orth⟩ := exists_unit_orth_vec_3D hθ₀
  set M_g : ℝ := 2 * M_S0 + 1
  have hMg_pos : 0 < M_g := by dsimp only [M_g]; linarith
  set ε_R' : ℝ := η_4 ^ θ_α * (M_g * L ^ 3 * Real.exp (L * R')) ^ (1 - θ_α)
  have hεR_nn : 0 ≤ ε_R' := by dsimp only [ε_R']; positivity
  have hf_bd : ∀ (z : R3) (i j k l : Fin 3), ‖f z i j k l‖ ≤ M_g := fun z i j k l => by
    change ‖((S₁ z i j k l - S₂ z i j k l : ℝ) : ℂ)‖ ≤ M_g
    rw [Complex.norm_real, Real.norm_eq_abs]
    have htri := (abs_sub (S₁ z i j k l) (S₂ z i j k l)).trans
      (add_le_add (hS₁_bd z i j k l) (hS₂_bd z i j k l))
    dsimp only [M_g]; linarith
  have hcomp : ∀ i j k l : Fin 3,
      ∫ z : R3, (S₁ z i j k l - S₂ z i j k l) ^ 2 ≤
        (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_S1 ^ 2) / R' ^ 2 :=
    fun i j k l => by
      let g : R3 → ℂ := fun z => f z i j k l
      have hg_cd : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp (hSd_cd i j k l)
      have hg_box_supp : ∀ x : R3, x ∉ boxSetND e3 L → g x = 0 := fun x hx =>
        hf_supp x (norm_gt_of_notMem_three_box_3D hR0_pos hx) i j k l
      set M_exp : ℝ := M_g * L ^ 3 * Real.exp (L * R')
      set δ_belt : ℝ := min η_4 M_exp
      have hδb_nn : 0 ≤ δ_belt := le_min hη_pos.le (by dsimp only [M_exp]; positivity)
      have hball : ∀ ζ ∈ Metric.closedBall (R' • e_perp) ((α / 2) * R'),
          ‖boxFourier3D L g ζ‖ ≤ δ_belt := fun ζ hζ => by
        refine le_min ?_ ?_
        · obtain ⟨hζ_ne, hζ_belt⟩ :=
            equatorial_ball_subset_belt_3D hR'_pos hα_pos hα_le_half hθ₀ he_norm he_orth hζ
          rw [boxFourier3D_eq_fourier_rescaled hg_box_supp ζ]
          set c_pi : ℝ := -(2 * Real.pi)⁻¹
          have hc_abs : |c_pi| = (2 * Real.pi)⁻¹ := by
            dsimp only [c_pi]; rw [abs_neg, abs_of_pos (by positivity)]
          have hc_ne : c_pi ≠ 0 :=
            neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
          have hζ'_belt : |⟪c_pi • ζ, θ₀⟫| ≤ α * ‖c_pi • ζ‖ := by
            rw [real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs, hc_abs]
            calc (2 * Real.pi)⁻¹ * |⟪ζ, θ₀⟫|
                ≤ (2 * Real.pi)⁻¹ * (α * ‖ζ‖) :=
                  mul_le_mul_of_nonneg_left hζ_belt (by positivity)
              _ = α * ((2 * Real.pi)⁻¹ * ‖ζ‖) := by ring
          exact equatorial_belt_fourier_sym4_bound_3D hR0_pos hη_dir_pos hδ_nn hθ₀
            hf_c hfsym hf_supp hsol hcap_f (smul_ne_zero hc_ne hζ_ne) hζ'_belt i j k l
        · calc ‖boxFourier3D L g ζ‖
              ≤ M_g * L ^ 3 := norm_boxFourier3D_le_vol hL_pos hMg_pos.le hg_cd.continuous
                  (fun x _ => hf_bd x i j k l) ζ
            _ ≤ M_g * L ^ 3 * Real.exp (L * R') :=
                le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
      have hprop := equatorial_hadamard_boxFourier_propagation_3D hL_pos hMg_pos.le hR'_pos
        hα_pos hα_le_half hδb_nn (min_le_right _ _) he_norm hg_cd.continuous
        (fun x _ => hf_bd x i j k l) hball
      have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R' → ‖boxFourier3D L g ξ‖ ≤ ε_R' := fun ξ hξ => by
        have h1 := hprop ξ hξ
        have hrpow : δ_belt ^ θ_α ≤ η_4 ^ θ_α :=
          Real.rpow_le_rpow hδb_nn (min_le_left _ _) hθ_pos.le
        exact h1.trans (mul_le_mul_of_nonneg_right hrpow (by positivity))
      have hplan := plancherel_box_fourier_split_3D hL_pos hR'_pos hεR_nn hg_cd hg_box_supp hlow
      have hint_eq : (∫ z : R3, (S₁ z i j k l - S₂ z i j k l) ^ 2) =
          ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 := by
        have hpt : ∀ z : R3, (S₁ z i j k l - S₂ z i j k l) ^ 2 = ‖g z‖ ^ 2 := fun z => by
          change (S₁ z i j k l - S₂ z i j k l) ^ 2 =
            ‖((S₁ z i j k l - S₂ z i j k l : ℝ) : ℂ)‖ ^ 2
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp_rw [hpt]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hg_box_supp x hx, norm_zero, zero_pow two_ne_zero]).symm
      have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
        have hmp := measurePreserving_boxCoordEquiv e3
        have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
          rw [← preimage_boxCoordEquiv_boxSetND e3 L]
          exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
        rw [hpre, volume_boxCube 3 hL_pos.le, ENNReal.toReal_ofReal (by positivity)]
      have htail : ∑ m : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 m g x‖ ^ 2 ≤
          12 * L ^ 3 * M_S1 ^ 2 := by
        have hper_m : ∀ m : Fin 3,
            ∫ x in boxSetND e3 L, ‖dirDeriv e3 m g x‖ ^ 2 ≤ 4 * L ^ 3 * M_S1 ^ 2 := fun m => by
          have hdm_c : Continuous (fun x : R3 => ‖dirDeriv e3 m g x‖ ^ 2) :=
            (((ContinuousLinearMap.apply ℝ ℂ (e3 m)).continuous.comp
              (hg_cd.continuous_fderiv one_ne_zero)).norm).pow 2
          have hconst : ∫ _x in boxSetND e3 L, (4 * M_S1 ^ 2) = 4 * L ^ 3 * M_S1 ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol]; ring
          rw [← hconst]
          refine setIntegral_mono_on (integrableOn_boxSet3DR_3D L hdm_c)
            (integrableOn_boxSet3DR_3D L continuous_const) (measurableSet_boxSetND e3 L)
            fun x _ => ?_
          have hd_eq : dirDeriv e3 m g x = ((dR3 m (fun y => Sd y i j k l) x : ℝ) : ℂ) :=
            dirDeriv_ofReal_eq_dR3 ((hSd_cd i j k l).differentiable one_ne_zero) m x
          rw [hd_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have hsub := dR3_sub_apply ((hS₁_cd i j k l).differentiable one_ne_zero)
            ((hS₂_cd i j k l).differentiable one_ne_zero) m x
          have habs : |dR3 m (fun y => Sd y i j k l) x| ≤ 2 * M_S1 := by
            rw [hsub]
            exact (abs_sub _ _).trans
              ((add_le_add (hS₁_d x i j k l m) (hS₂_d x i j k l m)).trans_eq (by ring))
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs] at hsq
          linarith
        calc ∑ m : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 m g x‖ ^ 2
            ≤ ∑ _m : Fin 3, (4 * L ^ 3 * M_S1 ^ 2) := Finset.sum_le_sum fun m _ => hper_m m
          _ = 12 * L ^ 3 * M_S1 ^ 2 := by simp; ring
      rw [hint_eq]
      exact (hplan.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left htail (by positivity)))).trans_eq (by ring)
  -- Sum over all 81 components and balance R' = (θ_α / (4 L)) s:
  have hsum81 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, (S₁ z i j k l - S₂ z i j k l) ^ 2) ≤
      81 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_S1 ^ 2) / R' ^ 2) := by
    calc _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _k : Fin 3, ∑ _l : Fin 3,
            ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_S1 ^ 2) / R' ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hcomp i j k l
      _ = 81 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_S1 ^ 2) / R' ^ 2) := by
          simp; ring
  have hLR' : L * R' = (θ_α / 4) * s := by dsimp only [R']; field_simp [hL_pos.ne']
  have hη_eq : η_4 = Real.exp (-s) := by
    dsimp only [s]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη_pos]
  have hML3_rpow : (M_g * L ^ 3) ^ (1 - θ_α) ≤ A_4 := by
    have hbase : M_g * L ^ 3 ≤ A_4 := by dsimp only [A_4, M_g]; linarith
    have hA_ge1 : 1 ≤ A_4 := by
      have hnn : 0 ≤ (2 * M_S0 + 1) * L ^ 3 := by positivity
      dsimp only [A_4]; linarith
    calc (M_g * L ^ 3) ^ (1 - θ_α) ≤ A_4 ^ (1 - θ_α) :=
          Real.rpow_le_rpow (by positivity) hbase (by linarith)
      _ ≤ A_4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA_ge1 (by linarith)
      _ = A_4 := Real.rpow_one A_4
  have hexp_rpow : (Real.exp (L * R')) ^ (1 - θ_α) ≤ Real.exp ((θ_α / 4) * s) := by
    calc (Real.exp (L * R')) ^ (1 - θ_α)
        ≤ (Real.exp (L * R')) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by positivity)) (by linarith)
      _ = Real.exp ((θ_α / 4) * s) := by rw [Real.rpow_one, hLR']
  have hε_le_exp : ε_R' ≤ A_4 * Real.exp (-(3 * θ_α / 4) * s) := by
    dsimp only [ε_R']
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le]
    have hη_pow : η_4 ^ θ_α = Real.exp (-θ_α * s) := by
      rw [hη_eq, ← Real.exp_mul]; congr 1; ring
    rw [hη_pow]
    calc Real.exp (-θ_α * s) *
          ((M_g * L ^ 3) ^ (1 - θ_α) * (Real.exp (L * R')) ^ (1 - θ_α))
        ≤ Real.exp (-θ_α * s) * (A_4 * Real.exp ((θ_α / 4) * s)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hML3_rpow hexp_rpow (by positivity) (by dsimp only [A_4]; positivity))
            (Real.exp_pos _).le
      _ = A_4 * (Real.exp (-θ_α * s) * Real.exp ((θ_α / 4) * s)) := by ring
      _ = A_4 * Real.exp (-(3 * θ_α / 4) * s) := by rw [← Real.exp_add]; congr 2; ring
  have hε2_le : ε_R' ^ 2 ≤ A_4 ^ 2 * Real.exp (-(3 * θ_α / 2) * s) := by
    calc ε_R' ^ 2 ≤ (A_4 * Real.exp (-(3 * θ_α / 4) * s)) ^ 2 :=
          pow_le_pow_left₀ hεR_nn hε_le_exp 2
      _ = A_4 ^ 2 * (Real.exp (-(3 * θ_α / 4) * s)) ^ 2 := mul_pow _ _ 2
      _ = A_4 ^ 2 * Real.exp (-(3 * θ_α / 2) * s) := by
          congr 1; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hlow_term : (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 ≤
      (((A_4 ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
        (10 / (3 * θ_α)) ^ 5) / s ^ 2 := by
    have hdom := cube_mul_exp_neg_le_inv_sq hs_pos (c := 3 * θ_α / 2) (by positivity)
    have h5c : 5 / (3 * θ_α / 2) = 10 / (3 * θ_α) := by field_simp [hθ_pos.ne']; ring
    rw [h5c] at hdom
    have hR3 : R' ^ 3 / Real.pi ^ 3 = (θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3 := by
      dsimp only [R']; field_simp [hL_pos.ne', Real.pi_ne_zero]; ring
    calc (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2
        ≤ ((θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3) *
            (A_4 ^ 2 * Real.exp (-(3 * θ_α / 2) * s)) := by
          rw [hR3]; exact mul_le_mul_of_nonneg_left hε2_le (by positivity)
      _ = ((A_4 ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (s ^ 3 * Real.exp (-(3 * θ_α / 2) * s)) := by ring
      _ ≤ ((A_4 ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            ((10 / (3 * θ_α)) ^ 5 / s ^ 2) :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
      _ = (((A_4 ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (10 / (3 * θ_α)) ^ 5) / s ^ 2 := by ring
  have hhigh_term : (12 * L ^ 3 * M_S1 ^ 2) / R' ^ 2 =
      ((192 * L ^ 5 * M_S1 ^ 2) / θ_α ^ 2) / s ^ 2 := by
    dsimp only [R']; field_simp [hL_pos.ne', hθ_pos.ne', hs_pos.ne']; ring
  refine hsum81.trans ?_
  rw [hhigh_term]
  calc 81 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 +
          ((192 * L ^ 5 * M_S1 ^ 2) / θ_α ^ 2) / s ^ 2)
      ≤ 81 * ((((A_4 ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
          (10 / (3 * θ_α)) ^ 5) / s ^ 2 +
          ((192 * L ^ 5 * M_S1 ^ 2) / θ_α ^ 2) / s ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hlow_term le_rfl) (by norm_num)
    _ = C_stab4 / s ^ 2 := by dsimp only [C_stab4]; ring

/-! ## Section 3: End-to-End 21-Moduli 3D Triclinic Hooke Elastic Open-Cap X-Ray Uniqueness &
    Squared-Log Stability (`I₄(C) + I₂(K(C)) → C₁ = C₂`) & Order-4 Potential Kernel Witness -/

/-- **Headline End-to-End 21-Moduli 3D Triclinic Hooke Disjoint-Patch Squared-Logarithmic
`L²(ℝ³)` Stability Theorem (`κ ≠ 1`):**
Suppose `C₁, C₂ : HookeField3D` are two `C⁵` compactly supported 21-component Hooke elasticity
perturbations on `closedBall 0 R_Ω` (`supp ⊂ closedBall 0 R_0`, `3 * R_0 ≤ R_Ω`) whose longitudinal
4-symmetrizations `S_m(z) = symHooke4Pt3D (C_m z)` satisfy `IsDivFreeSym4_3D S_m` and whose
Christoffel traces `K_m(z) = christoffelTracePt3D (C_m z)` satisfy `IsKappaHarmonicGauge3D κ K_m`
(`κ ≠ 1`). Then noisy open-cap longitudinal qP X-ray data `‖I₄(C₁) - I₄(C₂)‖ ≤ δ_ray4` on
`‖θ - θ₀‖ < η_dir` together with noisy disjoint-patch (`Γ_- ∩ Γ_+ = ∅`) travel-time data
`|riemDist Ω (I + K₁) p q - riemDist Ω (I + K₂) p q| ≤ δ_K` across `Γ_- × Γ_+` simultaneously bound
**all 81 (`21` independent) Hooke stiffness components in `L²(ℝ³)`** at the squared-log rate
`O(1 / (log(1 / η_4))² + 1 / (log(1 / η_0))²)` with zero gauge quotient! -/
theorem end_to_end_21moduli_hooke_disjoint_patch_log_stability_3D
    {R_0 R_Ω η_dir η_cap ε L_h M_S0 M_S1 M_SV0 M_SV1 κ δ_ray4 δ_K : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ4_nn : 0 ≤ δ_ray4) (hδK_nn : 0 ≤ δ_K) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hLh_nn : 0 ≤ L_h) (hMw_le : (R_Ω * L_h) * ε ≤ 1 / 2)
    (hMS0_nn : 0 ≤ M_S0) (hMS1_nn : 0 ≤ M_S1) (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ : HookeField3D}
    (hH₁ : ∀ z : R3, IsHookeTensorPt3D (C₁ z))
    (hH₂ : ∀ z : R3, IsHookeTensorPt3D (C₂ z))
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₂ z i j k l))
    (hsupp₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hdiv_S₁ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C₁ z)))
    (hdiv_S₂ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C₂ z)))
    (hgauge_K₁ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₁ z)))
    (hgauge_K₂ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₂ z)))
    (hS₁_bd : ∀ (z : R3) (i j k l : Fin 3), |symHooke4Pt3D (C₁ z) i j k l| ≤ M_S0)
    (hS₂_bd : ∀ (z : R3) (i j k l : Fin 3), |symHooke4Pt3D (C₂ z) i j k l| ≤ M_S0)
    (hS₁_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => symHooke4Pt3D (C₁ y) i j k l) z| ≤ M_S1)
    (hS₂_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => symHooke4Pt3D (C₂ y) i j k l) z| ≤ M_S1)
    (hK₁_op : ∀ (z u₁ u₂ : R3),
      |dotProduct u₁.ofLp ((christoffelTracePt3D (C₁ z)).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hK₂_op : ∀ (z u₁ u₂ : R3),
      |dotProduct u₁.ofLp ((christoffelTracePt3D (C₂ z)).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQK₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (fun y => christoffelTracePt3D (C₁ y))) z w| ≤ (L_h * ε) * ‖w‖)
    (hQK₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (fun y => christoffelTracePt3D (C₂ y))) z w| ≤ (L_h * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (fun y => christoffelTracePt3D (C₁ y)) z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (fun y => christoffelTracePt3D (C₂ y)) z i j| ≤ M_SV0)
    (hSV₁_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (fun u => christoffelTracePt3D (C₁ u)) y i j) z| ≤ M_SV1)
    (hSV₂_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (fun u => christoffelTracePt3D (C₂ u)) y i j) z| ≤ M_SV1)
    (hcap_I4 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 C₁) x θ -
        rayTransform4 (realHookeToSymTensor4 C₂) x θ‖ ≤ δ_ray4)
    (hpatch_K : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₁ z)) p q -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₂ z)) p q| ≤ δ_K)
    (hη4_pos : 0 < (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) * δ_ray4)
    (hη4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) * δ_ray4 < 1)
    (hη0_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_K + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2))
    (hη0_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_K + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2) < 1) :
    let L := 3 * R_0
    let α4 := min (1 / 4 : ℝ) (η_dir / 6)
    let θ_α4 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
    let η_4 := (1024 * R_0 ^ 2 / α4 ^ 6) * δ_ray4
    let A_4 := 1 + (2 * M_S0 + 1) * L ^ 3
    let C_stab4 := 81 * (((A_4 ^ 2 * θ_α4 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (10 / (3 * θ_α4)) ^ 5 + (192 * L ^ 5 * M_S1 ^ 2) / θ_α4 ^ 2)
    let α2 := min (1 / 2 : ℝ) (η_dir / 4)
    let θ_α2 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α2)
    let η_0 := (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_K + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2)
    let A_base := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_base ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α2 ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, (C₁ z i j k l - C₂ z i j k l) ^ 2) ≤
      73 * (C_stab4 / (Real.log (1 / η_4)) ^ 2) +
      157464 * R_0 ^ 8 * (2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
        (C_SV / (Real.log (1 / η_0)) ^ 2) := by
  intro L α4 θ_α4 η_4 A_4 C_stab4 α2 θ_α2 η_0 A_base C_SV
  let S₁ : HookeField3D := fun z => symHooke4Pt3D (C₁ z)
  let S₂ : HookeField3D := fun z => symHooke4Pt3D (C₂ z)
  have hS₁_cd1 : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S₁ z i j k l) :=
    fun i j k l => by
      dsimp only [S₁]; unfold symHooke4Pt3D
      exact ((((hC₁_cd i j k l).of_le (by norm_num)).add
        ((hC₁_cd i k l j).of_le (by norm_num))).add
        ((hC₁_cd i l j k).of_le (by norm_num))).div_const 3
  have hS₂_cd1 : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S₂ z i j k l) :=
    fun i j k l => by
      dsimp only [S₂]; unfold symHooke4Pt3D
      exact ((((hC₂_cd i j k l).of_le (by norm_num)).add
        ((hC₂_cd i k l j).of_le (by norm_num))).add
        ((hC₂_cd i l j k).of_le (by norm_num))).div_const 3
  have hS₁_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S₁ z i j k l = 0 :=
    fun z hz i j k l => by
      dsimp only [S₁]; unfold symHooke4Pt3D
      rw [hsupp₁ z hz i j k l, hsupp₁ z hz i k l j, hsupp₁ z hz i l j k]; norm_num
  have hS₂_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S₂ z i j k l = 0 :=
    fun z hz i j k l => by
      dsimp only [S₂]; unfold symHooke4Pt3D
      rw [hsupp₂ z hz i j k l, hsupp₂ z hz i k l j, hsupp₂ z hz i l j k]; norm_num
  have hcap_S : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 S₁) x θ -
        rayTransform4 (realHookeToSymTensor4 S₂) x θ‖ ≤ δ_ray4 := fun θ x hθ hdir hx => by
    rw [← (rayTransform4_skewHooke4_eq_zero C₁ x θ).2,
      ← (rayTransform4_skewHooke4_eq_zero C₂ x θ).2]
    exact hcap_I4 θ x hθ hdir hx
  have hS_L2 := solenoidal_sym4_open_cap_rayTransform4_log_stability_3D
    hR0_pos hη_dir_pos hMS0_nn hMS1_nn hδ4_nn hθ₀
    (fun z => isTotallySym4PtR3D_symHooke4Pt3D (hH₁ z))
    (fun z => isTotallySym4PtR3D_symHooke4Pt3D (hH₂ z))
    hS₁_cd1 hS₂_cd1 hdiv_S₁ hdiv_S₂ hS₁_supp hS₂_supp
    hS₁_bd hS₂_bd hS₁_d hS₂_d hcap_S hη4_pos hη4_lt1
  let K₁ : AnisoMatR 3 := fun z => christoffelTracePt3D (C₁ z)
  let K₂ : AnisoMatR 3 := fun z => christoffelTracePt3D (C₂ z)
  have hK₁_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K₁ z j l) := fun j l => by
    have heq : (fun z : R3 => K₁ z j l) = fun z => C₁ z 0 j 0 l + C₁ z 1 j 1 l + C₁ z 2 j 2 l := by
      funext z; dsimp only [K₁]; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hC₁_cd 0 j 0 l).add (hC₁_cd 1 j 1 l)).add (hC₁_cd 2 j 2 l)
  have hK₂_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K₂ z j l) := fun j l => by
    have heq : (fun z : R3 => K₂ z j l) = fun z => C₂ z 0 j 0 l + C₂ z 1 j 1 l + C₂ z 2 j 2 l := by
      funext z; dsimp only [K₂]; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hC₂_cd 0 j 0 l).add (hC₂_cd 1 j 1 l)).add (hC₂_cd 2 j 2 l)
  have hK₁_symm : ∀ z : R3, (K₁ z).IsSymm := fun z => by
    rw [Matrix.IsSymm]; ext j l; dsimp only [K₁, Matrix.transpose_apply]
    unfold christoffelTracePt3D; simp only [Fin.sum_univ_three, (hH₁ z).2.2 _ l _ j]
  have hK₂_symm : ∀ z : R3, (K₂ z).IsSymm := fun z => by
    rw [Matrix.IsSymm]; ext j l; dsimp only [K₂, Matrix.transpose_apply]
    unfold christoffelTracePt3D; simp only [Fin.sum_univ_three, (hH₂ z).2.2 _ l _ j]
  have hK₁_supp : ∀ z : R3, R_0 < ‖z‖ → K₁ z = 0 := fun z hz => by
    ext j l; dsimp only [K₁]; unfold christoffelTracePt3D; simp [hsupp₁ z hz]
  have hK₂_supp : ∀ z : R3, R_0 < ‖z‖ → K₂ z = 0 := fun z hz => by
    ext j l; dsimp only [K₂]; unfold christoffelTracePt3D; simp [hsupp₂ z hz]
  obtain ⟨hdisj, hK_L2⟩ := kappa_harmonic_full_anisotropic_disjoint_patch_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hδK_nn hε_nn hε_le hLh_nn hMw_le
    hMSV0_nn hMSV1_nn hκ hθ₀ hK₁_cd hK₂_cd hK₁_symm hK₂_symm hK₁_supp hK₂_supp
    hgauge_K₁ hgauge_K₂ hK₁_op hK₂_op hQK₁_lip hQK₂_lip hSV₁_bd hSV₂_bd hSV₁_d1 hSV₂_d1
    hpatch_K hη0_pos hη0_lt1
  have hdecomp := hookeField_L2_le_symHooke4_and_christoffelTrace_L2_3D hH₁ hH₂
    (fun i j k l => (hC₁_cd i j k l).continuous)
    (fun i j k l => (hC₂_cd i j k l).continuous) hsupp₁ hsupp₂
  refine ⟨hdisj, hdecomp.trans ?_⟩
  have h73 : 73 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, (symHooke4Pt3D (C₁ z) i j k l - symHooke4Pt3D (C₂ z) i j k l) ^ 2) ≤
      73 * (C_stab4 / (Real.log (1 / η_4)) ^ 2) :=
    mul_le_mul_of_nonneg_left hS_L2 (by norm_num)
  have h24 : 24 * (∑ j : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, (christoffelTracePt3D (C₁ z) j l - christoffelTracePt3D (C₂ z) j l) ^ 2) ≤
      157464 * R_0 ^ 8 * (2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
        (C_SV / (Real.log (1 / η_0)) ^ 2) := by
    calc 24 * (∑ j : Fin 3, ∑ l : Fin 3,
            ∫ z : R3, (christoffelTracePt3D (C₁ z) j l - christoffelTracePt3D (C₂ z) j l) ^ 2)
        ≤ 24 * (6561 * R_0 ^ 8 * (2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
            (C_SV / (Real.log (1 / η_0)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hK_L2 (by norm_num)
      _ = 157464 * R_0 ^ 8 * (2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
            (C_SV / (Real.log (1 / η_0)) ^ 2) := by ring
  exact add_le_add h73 h24

/-- **Headline End-to-End 21-Moduli 3D Triclinic Hooke Open-Cap X-Ray Uniqueness Theorem
(`κ ≠ 1`):**
Suppose `C₁, C₂ : HookeField3D` are two `C⁵` compactly supported 21-component Hooke elasticity
perturbations (`supp ⊂ closedBall 0 R_0`, `0 < R_0`) whose longitudinal 4-symmetrizations
`S_m(z) = symHooke4Pt3D (C_m z)` satisfy `IsDivFreeSym4_3D S_m` and whose Christoffel traces
`K_m(z) = christoffelTracePt3D (C_m z)` satisfy `IsKappaHarmonicGauge3D κ K_m` (`κ ≠ 1`). If
**their longitudinal qP X-ray transforms `rayTransform4 (realHookeToSymTensor4 C_m)` AND their
Christoffel trace X-ray transforms `rayTransform2 (realAnisoToSymTensor2 K_m)` match on any open
direction cap `‖θ - θ₀‖ < η_dir` (`0 < η_dir`)**, then **all 81 (`21` independent) Hooke stiffness
moduli agree identically everywhere on `ℝ³`**: `∀ z i j k l, C₁ z i j k l = C₂ z i j k l`! -/
theorem end_to_end_21moduli_hooke_open_cap_exact_uniqueness_3D
    {R_0 η_dir κ : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir) (hκ : κ ≠ 1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ : HookeField3D}
    (hH₁ : ∀ z : R3, IsHookeTensorPt3D (C₁ z))
    (hH₂ : ∀ z : R3, IsHookeTensorPt3D (C₂ z))
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₂ z i j k l))
    (hsupp₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hdiv_S₁ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C₁ z)))
    (hdiv_S₂ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C₂ z)))
    (hgauge_K₁ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₁ z)))
    (hgauge_K₂ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₂ z)))
    (hcap_I4_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform4 (realHookeToSymTensor4 C₁) x θ =
        rayTransform4 (realHookeToSymTensor4 C₂) x θ)
    (hcap_I2_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 (fun z => christoffelTracePt3D (C₁ z))) x θ =
        rayTransform2 (realAnisoToSymTensor2 (fun z => christoffelTracePt3D (C₂ z))) x θ) :
    ∀ (z : R3) (i j k l : Fin 3), C₁ z i j k l = C₂ z i j k l := by
  let S₁ : HookeField3D := fun z => symHooke4Pt3D (C₁ z)
  let S₂ : HookeField3D := fun z => symHooke4Pt3D (C₂ z)
  have hS₁_cd1 : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S₁ z i j k l) :=
    fun i j k l => by
      dsimp only [S₁]; unfold symHooke4Pt3D
      exact ((((hC₁_cd i j k l).of_le (by norm_num)).add
        ((hC₁_cd i k l j).of_le (by norm_num))).add
        ((hC₁_cd i l j k).of_le (by norm_num))).div_const 3
  have hS₂_cd1 : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S₂ z i j k l) :=
    fun i j k l => by
      dsimp only [S₂]; unfold symHooke4Pt3D
      exact ((((hC₂_cd i j k l).of_le (by norm_num)).add
        ((hC₂_cd i k l j).of_le (by norm_num))).add
        ((hC₂_cd i l j k).of_le (by norm_num))).div_const 3
  have hS₁_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S₁ z i j k l = 0 :=
    fun z hz i j k l => by
      dsimp only [S₁]; unfold symHooke4Pt3D
      rw [hsupp₁ z hz i j k l, hsupp₁ z hz i k l j, hsupp₁ z hz i l j k]; norm_num
  have hS₂_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S₂ z i j k l = 0 :=
    fun z hz i j k l => by
      dsimp only [S₂]; unfold symHooke4Pt3D
      rw [hsupp₂ z hz i j k l, hsupp₂ z hz i k l j, hsupp₂ z hz i l j k]; norm_num
  have hcap_S_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform4 (realHookeToSymTensor4 S₁) x θ =
        rayTransform4 (realHookeToSymTensor4 S₂) x θ := fun θ x hθ hdir hx => by
    rw [← (rayTransform4_skewHooke4_eq_zero C₁ x θ).2,
      ← (rayTransform4_skewHooke4_eq_zero C₂ x θ).2]
    exact hcap_I4_eq θ x hθ hdir hx
  have hS4_eq : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C₁ z) i j k l = symHooke4Pt3D (C₂ z) i j k l :=
    solenoidal_sym4_open_cap_rayTransform4_exact_uniqueness_3D hR0_pos hη_dir_pos hθ₀
      (fun z => isTotallySym4PtR3D_symHooke4Pt3D (hH₁ z))
      (fun z => isTotallySym4PtR3D_symHooke4Pt3D (hH₂ z))
      hS₁_cd1 hS₂_cd1 hdiv_S₁ hdiv_S₂ hS₁_supp hS₂_supp hcap_S_eq
  exact full_21moduli_hooke_disjoint_patch_exact_uniqueness_3D hR0_pos hη_dir_pos hκ hθ₀
    hH₁ hH₂ hC₁_cd hC₂_cd hsupp₁ hsupp₂ hgauge_K₁ hgauge_K₂ hS4_eq hcap_I2_eq

private lemma exists_dR3_ne_zero_of_outside_zero {R_0 : ℝ} (hR0 : 0 < R_0)
    {g : R3 → ℝ} (hg : ContDiff ℝ (1 : ℕ∞) g)
    (hsupp : ∀ z : R3, R_0 < ‖z‖ → g z = 0)
    {z₀ : R3} (hz₀ : g z₀ ≠ 0) (k : Fin 3) :
    ∃ z₁ : R3, dR3 k g z₁ ≠ 0 := by
  by_contra hall
  have hd0 : ∀ z : R3, dR3 k g z = 0 :=
    fun z => Classical.not_not.mp fun hne => hall ⟨z, hne⟩
  let B : ℝ := ‖z₀‖ + R_0 + 1
  have hB_pos : 0 < B := by positivity
  let γ : ℝ → R3 := fun t => z₀ + t • e3 k
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => g (γ s)) 0 t := fun t => by
    have hline : HasDerivAt γ (e3 k) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (e3 k)).const_add z₀
    have hg_at := ((hg.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t hline
    refine hg_at.congr_deriv ?_
    exact hd0 (γ t)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => g (γ s)) (f' := fun _ => (0 : ℝ)) (a := 0) (b := B)
    (fun t _ => hderiv t) (continuous_const.intervalIntegrable 0 B)
  rw [intervalIntegral.integral_zero] at hftc
  have hγ0 : γ 0 = z₀ := by simp [γ]
  have hγB_out : R_0 < ‖γ B‖ := by
    have h1 : ‖B • e3 k‖ ≤ ‖z₀ + B • e3 k‖ + ‖z₀‖ := by
      simpa using norm_add_le (z₀ + B • e3 k) (-z₀)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hB_pos, e3.orthonormal.1 k, mul_one] at h1
    dsimp only [γ]; linarith
  rw [hγ0, hsupp (γ B) hγB_out] at hftc
  exact hz₀ (by linarith)

/-- **Non-Vacuous Order-4 Potential Hooke Kernel Obstruction Witness (`S_pot = d^s T ≠ 0`,
`I₄(S_pot) ≡ 0`):**
Constructs a smooth `C^∞_c(B(0, R_0))` Cauchy Hooke elasticity perturbation
`S_pot = symGrad3To4_3D T` (`T_{ijk} = ∂_i ∂_j ∂_k c_bump`) such that:
1. `S_pot` satisfies all Hooke and total 4-index symmetries (`IsHookeTensorPt3D (S_pot z)` &
   `IsTotallySym4PtR3D (S_pot z)` & `symHooke4Pt3D (S_pot z) = S_pot z`),
2. `S_pot` is supported in `closedBall 0 R_0` and is **strictly non-zero**
   (`∃ z, S_pot z 0 0 0 0 ≠ 0`),
3. **Complete Order-4 X-Ray Invisibility:**
   `rayTransform4 (realHookeToSymTensor4 S_pot) x θ = 0` for **every** basepoint `x ∈ ℝ³` and
   **every** unit direction `θ ∈ S²` (`‖θ‖ = 1`), proving that Order-4 solenoidality
   (`IsDivFreeSym4_3D`) is sharp and necessary for `I₄` uniqueness! -/
theorem concrete_order4_potential_symGrad3To4_kernel_obstruction_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ (T : SymTensor3Field3D),
      let S_pot := symGrad3To4_3D T
      (∀ z : R3, IsHookeTensorPt3D (S_pot z) ∧ IsTotallySym4PtR3D (S_pot z)) ∧
      (∀ (m : ℕ) (i j k l : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => S_pot z i j k l)) ∧
      (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S_pot z i j k l = 0) ∧
      (∀ (x θ : R3), ‖θ‖ = 1 → rayTransform4 (realHookeToSymTensor4 S_pot) x θ = 0) ∧
      (∃ z : R3, S_pot z 0 0 0 0 ≠ 0) := by
  obtain ⟨c_bump, z_star, hc_cd, hc_supp, _, hc_zs, _, _⟩ :=
    finite_sensor_array_exact_invisibility_obstruction_3D
      hR0_pos hR0_core hε_pos hε_le (∅ : Finset (R3 × R3)) (by simp)
  let T : SymTensor3Field3D := fun z i j k => dR3 i (dR3 j (dR3 k c_bump)) z
  have hT_cd : ∀ (m : ℕ) (i j k : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => T z i j k) :=
    fun m i j k =>
      contDiff_nat_dR3 (m := m) i
        (contDiff_nat_dR3 (m := m + 1) j
          (contDiff_nat_dR3 (m := m + 2) k (hc_cd (m + 3))))
  have hT_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k : Fin 3, T z i j k = 0 :=
    fun z hz i j k =>
      dR3_eq_zero_of_outside
        (fun y hy => dR3_eq_zero_of_outside
          (fun u hu => dR3_eq_zero_of_outside hc_supp k hu) j hy) i hz
  have hSpot_eq : ∀ (z : R3) (i j k l : Fin 3),
      symGrad3To4_3D T z i j k l = dR3 i (dR3 j (dR3 k (dR3 l c_bump))) z :=
    fun z i j k l => by
      have hd1 : ∀ a : Fin 3, ContDiff ℝ (4 : ℕ∞) (dR3 a c_bump) := fun a =>
        contDiff_nat_dR3 (m := 4) a (hc_cd 5)
      have hd2 : ∀ a b : Fin 3, ContDiff ℝ (3 : ℕ∞) (dR3 a (dR3 b c_bump)) := fun a b =>
        contDiff_nat_dR3 (m := 3) a ((hd1 b) : ContDiff ℝ ((3 + 1 : ℕ) : ℕ∞) _)
      have hc_j_i : dR3 j (dR3 i (dR3 k (dR3 l c_bump))) z =
          dR3 i (dR3 j (dR3 k (dR3 l c_bump))) z :=
        dR3_comm_of_contDiff_two ((hd2 k l).of_le (by norm_num)) j i z
      have hc_k_ij : dR3 k (dR3 i (dR3 j (dR3 l c_bump))) z =
          dR3 i (dR3 j (dR3 k (dR3 l c_bump))) z := by
        have h1 : dR3 k (dR3 i (dR3 j (dR3 l c_bump))) z =
            dR3 i (dR3 k (dR3 j (dR3 l c_bump))) z :=
          dR3_comm_of_contDiff_two ((hd2 j l).of_le (by norm_num)) k i z
        have h2 : dR3 k (dR3 j (dR3 l c_bump)) = dR3 j (dR3 k (dR3 l c_bump)) :=
          funext fun y => dR3_comm_of_contDiff_two ((hd1 l).of_le (by norm_num)) k j y
        rw [h1, h2]
      have hc_l_ijk : dR3 l (dR3 i (dR3 j (dR3 k c_bump))) z =
          dR3 i (dR3 j (dR3 k (dR3 l c_bump))) z := by
        have h1 : dR3 l (dR3 i (dR3 j (dR3 k c_bump))) z =
            dR3 i (dR3 l (dR3 j (dR3 k c_bump))) z :=
          dR3_comm_of_contDiff_two ((hd2 j k).of_le (by norm_num)) l i z
        have h2 : dR3 l (dR3 j (dR3 k c_bump)) = dR3 j (dR3 l (dR3 k c_bump)) :=
          funext fun y => dR3_comm_of_contDiff_two ((hd1 k).of_le (by norm_num)) l j y
        have h3 : dR3 l (dR3 k c_bump) = dR3 k (dR3 l c_bump) :=
          funext fun y => dR3_comm_of_contDiff_two ((hc_cd 2) : ContDiff ℝ (2 : ℕ∞) _) l k y
        rw [h1, h2, h3]
      unfold symGrad3To4_3D
      dsimp only [T]
      rw [hc_j_i, hc_k_ij, hc_l_ijk]; ring
  have hSpot_sym : ∀ z : R3,
      IsHookeTensorPt3D (symGrad3To4_3D T z) ∧ IsTotallySym4PtR3D (symGrad3To4_3D T z) :=
    fun z => by
      have hs01 : ∀ i j k l : Fin 3, symGrad3To4_3D T z j i k l = symGrad3To4_3D T z i j k l :=
        fun i j k l => by
          rw [hSpot_eq z j i k l, hSpot_eq z i j k l]
          exact dR3_comm_of_contDiff_two
            ((contDiff_nat_dR3 (m := 2) k (contDiff_nat_dR3 (m := 3) l (hc_cd 4))) :
              ContDiff ℝ (2 : ℕ∞) _) j i z
      have hs12 : ∀ i j k l : Fin 3, symGrad3To4_3D T z i k j l = symGrad3To4_3D T z i j k l :=
        fun i j k l => by
          rw [hSpot_eq z i k j l, hSpot_eq z i j k l]
          have heq : dR3 k (dR3 j (dR3 l c_bump)) = dR3 j (dR3 k (dR3 l c_bump)) :=
            funext fun y =>
              dR3_comm_of_contDiff_two
                ((contDiff_nat_dR3 (m := 2) l (hc_cd 3)) : ContDiff ℝ (2 : ℕ∞) _) k j y
          rw [heq]
      have hs23 : ∀ i j k l : Fin 3, symGrad3To4_3D T z i j l k = symGrad3To4_3D T z i j k l :=
        fun i j k l => by
          rw [hSpot_eq z i j l k, hSpot_eq z i j k l]
          have heq : dR3 l (dR3 k c_bump) = dR3 k (dR3 l c_bump) :=
            funext fun y =>
              dR3_comm_of_contDiff_two ((hc_cd 2) : ContDiff ℝ (2 : ℕ∞) _) l k y
          rw [heq]
      have hts : IsTotallySym4PtR3D (symGrad3To4_3D T z) := ⟨hs01, hs12, hs23⟩
      have hmaj : ∀ i j k l : Fin 3, symGrad3To4_3D T z k l i j = symGrad3To4_3D T z i j k l :=
        fun i j k l => by
          rw [hs12 k i l j, hs01 i k l j, hs23 i k j l, hs12 i j k l]
      exact ⟨⟨hs01, hs23, hmaj⟩, hts⟩
  have hSpot_cd : ∀ (m : ℕ) (i j k l : Fin 3),
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => symGrad3To4_3D T z i j k l) :=
    fun m i j k l => by
      have hfn : (fun z : R3 => symGrad3To4_3D T z i j k l) =
          fun z => dR3 i (fun y => T y j k l) z :=
        funext fun z => hSpot_eq z i j k l
      rw [hfn]
      exact contDiff_nat_dR3 (m := m) i (hT_cd (m + 1) j k l)
  have hSpot_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, symGrad3To4_3D T z i j k l = 0 :=
    fun z hz i j k l => by
      rw [hSpot_eq z i j k l]
      exact dR3_eq_zero_of_outside (fun y hy => hT_supp y hy j k l) i hz
  obtain ⟨z₁, hz₁⟩ := exists_dR3_ne_zero_of_outside_zero hR0_pos (hc_cd 1) hc_supp
    (by rw [hc_zs]; positivity) 0
  obtain ⟨z₂, hz₂⟩ := exists_dR3_ne_zero_of_outside_zero hR0_pos
    (contDiff_nat_dR3 (m := 1) 0 (hc_cd 2))
    (fun z hz => dR3_eq_zero_of_outside hc_supp 0 hz) hz₁ 0
  obtain ⟨z₃, hz₃⟩ := exists_dR3_ne_zero_of_outside_zero hR0_pos
    (contDiff_nat_dR3 (m := 1) 0 (contDiff_nat_dR3 (m := 2) 0 (hc_cd 3)))
    (fun z hz => dR3_eq_zero_of_outside
      (fun y hy => dR3_eq_zero_of_outside hc_supp 0 hy) 0 hz) hz₂ 0
  obtain ⟨z₄, hz₄⟩ := exists_dR3_ne_zero_of_outside_zero hR0_pos (hT_cd 1 0 0 0)
    (fun z hz => hT_supp z hz 0 0 0) hz₃ 0
  refine ⟨T, hSpot_sym, hSpot_cd, hSpot_supp,
    fun x θ hθ => rayTransform4_symGrad3To4_eq_zero_3D hR0_pos (hT_cd 1) hT_supp x θ hθ,
    ⟨z₄, by rw [hSpot_eq z₄ 0 0 0 0]; exact hz₄⟩⟩

end MathlibExt.Analysis.Scattering.Order4LongitudinalRayTransformHookeClosure3D
