/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D
public import MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-!
# The launch-normalized weight error of the vector cap form on thin caps (BR-12j, J2c)

The weight `DΦ₂` of #1579 carried from a point `y` of a straight chord to its exit through `S_R` is,
on the diagonal `y = z`, `I + O(√η)` and not `I`. Multiplying the chord transform at the launch
`(z, ω)` on the left by the inverse of its value at `z` keeps the vanishing on zero data (the launch
weight `L` of #1600 is a full linear map, so it absorbs the inverse) and makes the amplitude of the
form exactly `δ_ij` on the diagonal. Then the error kernel is one order below the flat one, which is
what the thin-cap `A4` and `A1` need.

* `ampBounds_of_diag`: a `C²` function `Ψ(z, y, ω)` equal to `a` on `z = y` gives, read at the
  direction `ω = (y - z)/|y - z|`, an amplitude with the thin-cap `AmpBounds`, by compactness.
* `velBlock`, `nAmpMap`: the velocity block `M(y, ω)` of the weight at the exit, and the normalized
  amplitude `P_ω M(z, ω)⁻¹ M(y, ω) P_ω`, with `P_ω` the reflection in `ω^⊥`.
* `LaunchBlockSmooth`: **the smoothness hypothesis**, `M` is `C²` in `(y, ω)` near the cap and
  invertible there. On paper it holds for `f ∈ C⁴` (the flow is then `C³` in the launch). What is
  used is that the direction derivative of `M` is Lipschitz in the base point; Hölder continuity is
  not enough, since the direction moves at rate `1/|y - z|`.
* `nAmp_ampBounds`: every entry of the normalized amplitude, on each sheet, has `AmpBounds`.
* `nVecCapForm`: the normalized form; `nVecCapForm_flat`: for the flat weight it is #1612's form.
* `nVecCapForm_sub_eq`, `entry_form_eq`: the difference of the normalized forms is a sum of nine
  two-point kernel forms, each the sum of the two sheets that the thin-cap `A4` reads.
* `abs_kernel_cap_le`: a rate kernel in the chart is bounded by the half norms (`A1`, with the
  chart change of variables).
* `normalized_error_le`: **the result.** Given `A4Statement` (a hypothesis, owned by the thin-cap
  thread) and `LaunchBlockSmooth`, for every `A > 0` and all thin enough caps and small `h`,
  `h⁻³ |nVecCapForm DΦ - nVecCapForm flat| ≤ A ∑ᵢ N_h(wᵢ)`.
* `contDiffAt_exitTime`: for `|y| < R` the exit time is smooth, so the exit sphere is to be taken
  strictly outside the cap (`R = r + δ₀`); at `R = r` chords from near `S_r` graze.

Conditional: `A4Statement` is a hypothesis; `LaunchBlockSmooth` is a hypothesis (it holds on paper
for `f ∈ C⁴` and `R > r`; the `C²` dependence of `DΦ₂` is built by #1602's thread).

No mathematical novelty is claimed.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D
open MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.FlatVectorCapCoercivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D
open MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D

namespace MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Amplitudes read at the direction from `z` to `y` -/

/-- Triples `(z, y, ω)`. -/
abbrev T3 : Type := E3 × E3 × E3

/-- The `y` slot. -/
noncomputable def slotY : E3 →L[ℝ] T3 :=
  (0 : E3 →L[ℝ] E3).prod ((ContinuousLinearMap.id ℝ E3).prod 0)
/-- The direction slot. -/
noncomputable def slotW : E3 →L[ℝ] T3 :=
  (0 : E3 →L[ℝ] E3).prod ((0 : E3 →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ E3))

theorem norm_slotY_le : ‖slotY‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simp [slotY, Prod.norm_def]

theorem norm_slotW_le : ‖slotW‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simp [slotW, Prod.norm_def]

theorem hasFDerivAt_slotY (z ω y : E3) :
    HasFDerivAt (fun y' : E3 => ((z, y', ω) : T3)) slotY y := by
  have e : (fun y' : E3 => ((z, y', ω) : T3)) = fun y' => ((z, 0, ω) : T3) + slotY y' := by
    funext y'; simp [slotY]
  rw [e]; exact slotY.hasFDerivAt.const_add _

theorem hasFDerivAt_slotW (z y ω : E3) :
    HasFDerivAt (fun ω' : E3 => ((z, y, ω') : T3)) slotW ω := by
  have e : (fun ω' : E3 => ((z, y, ω') : T3)) = fun ω' => ((z, y, 0) : T3) + slotW ω' := by
    funext ω'; simp [slotW]
  rw [e]; exact slotW.hasFDerivAt.const_add _

theorem continuous_slotW (z y : E3) : Continuous (fun ω' : E3 => ((z, y, ω') : T3)) := by fun_prop
/-- The unit vector in the direction of `v` (`0` at `0`). -/
noncomputable def nrm (v : E3) : E3 := ‖v‖⁻¹ • v

/-- The derivative of `nrm` at `V ≠ 0`. -/
noncomputable def nrmD (V : E3) : E3 →L[ℝ] E3 :=
  ‖V‖⁻¹ • ContinuousLinearMap.id ℝ E3 + (-(‖V‖ ^ 3)⁻¹ • innerSL ℝ V).smulRight V

theorem hasFDerivAt_norm_of_ne {V : E3} (hV : V ≠ 0) :
    HasFDerivAt (fun v : E3 => ‖v‖) (‖V‖⁻¹ • innerSL ℝ V) V := by
  have hn : 0 < ‖V‖ := norm_pos_iff.2 hV
  have h1 := (hasStrictFDerivAt_norm_sq V).hasFDerivAt
  have h2 := (Real.hasDerivAt_sqrt (pow_pos hn 2).ne').comp_hasFDerivAt V h1
  have e : (fun v : E3 => ‖v‖) = fun v => √(‖v‖ ^ 2) :=
    funext fun v => (Real.sqrt_sq (norm_nonneg v)).symm
  rw [e]
  convert h2 using 1
  · rfl
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [smul_apply, Real.sqrt_sq hn.le, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp
  norm_num

theorem hasFDerivAt_nrm {V : E3} (hV : V ≠ 0) : HasFDerivAt nrm (nrmD V) V := by
  have hn : 0 < ‖V‖ := norm_pos_iff.2 hV
  have h1 : HasFDerivAt (fun v : E3 => ‖v‖⁻¹) ((-(‖V‖ ^ 2)⁻¹) • (‖V‖⁻¹ • innerSL ℝ V)) V :=
    (hasDerivAt_inv hn.ne').comp_hasFDerivAt (f := fun v : E3 => ‖v‖) V (hasFDerivAt_norm_of_ne hV)
  have h2 : HasFDerivAt (fun v : E3 => ‖v‖⁻¹ • v) (‖V‖⁻¹ • ContinuousLinearMap.id ℝ E3 +
      ((-(‖V‖ ^ 2)⁻¹) • (‖V‖⁻¹ • innerSL ℝ V)).smulRight V) V :=
    h1.smul (hasFDerivAt_id (𝕜 := ℝ) V)
  change HasFDerivAt (fun v : E3 => ‖v‖⁻¹ • v) _ V
  convert h2 using 1
  refine ContinuousLinearMap.ext fun (u : E3) => ?_
  simp only [nrmD, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  module

theorem norm_nrmD_le {V : E3} (hV : V ≠ 0) : ‖nrmD V‖ ≤ 2 / ‖V‖ := by
  have hn : 0 < ‖V‖ := norm_pos_iff.2 hV
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  simp only [nrmD, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs, abs_neg,
    abs_inv, abs_of_pos (pow_pos hn 3)]
  have hc := abs_real_inner_le_norm V u
  rw [← Real.norm_eq_abs] at hc
  calc ‖V‖⁻¹ * ‖u‖ + (‖V‖ ^ 3)⁻¹ * ‖⟪V, u⟫_ℝ‖ * ‖V‖
      ≤ ‖V‖⁻¹ * ‖u‖ + (‖V‖ ^ 3)⁻¹ * (‖V‖ * ‖u‖) * ‖V‖ := by gcongr
    _ = 2 / ‖V‖ * ‖u‖ := by field_simp; ring

theorem norm_nrm {V : E3} (hV : V ≠ 0) : ‖nrm V‖ = 1 := by
  rw [nrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hV)]

theorem contDiffAt_nrm {V : E3} (hV : V ≠ 0) : ContDiffAt ℝ 2 nrm V :=
  ((contDiffAt_norm ℝ hV).inv (norm_ne_zero_iff.2 hV)).smul contDiffAt_id

/-- An amplitude in `(z, y, ω)` read at `ω = (y - z)/|y - z|`, and `a` on the diagonal. -/
noncomputable def dirAmp (Ψ : T3 → ℝ) (a : ℝ) (p : E3 × E3) : ℝ :=
  if p.1 = p.2 then a else Ψ (p.1, p.2, nrm (p.2 - p.1))

/-- **`AmpBounds` by compactness.** If `Ψ` is `C²` near `closedBall × closedBall × S²` and equal to
`a` on the diagonal `z = y` (for every direction), then reading it at the direction from `z` to
`y` gives an amplitude with `AmpBounds`. Two derivatives are used: the direction derivative of `Ψ`
must vanish to first order at `y = z`, because the direction moves at rate `1/|y - z|`. -/
theorem ampBounds_of_diag {Ψ : T3 → ℝ} {V : Set T3} {x₁ : E3} {ρ a : ℝ} (hV : IsOpen V)
    (hK : closedBall x₁ ρ ×ˢ (closedBall x₁ ρ ×ˢ sphere (0 : E3) 1) ⊆ V)
    (hΨ : ContDiffOn ℝ 2 Ψ V) (hdiag : ∀ z ω, ((z, z, ω) : T3) ∈ V → Ψ (z, z, ω) = a) :
    ∃ C, 0 ≤ C ∧ AmpBounds x₁ ρ C a (dirAmp Ψ a) := by
  set K := closedBall x₁ ρ ×ˢ (closedBall x₁ ρ ×ˢ sphere (0 : E3) 1)
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ Ψ) V := hΨ.fderiv_of_isOpen hV (by norm_num)
  obtain ⟨C₁, hC₁⟩ := hKc.exists_bound_of_continuousOn
    ((hΨ.continuousOn_fderiv_of_isOpen hV (by norm_num)).mono hK)
  obtain ⟨C₂, hC₂⟩ := hKc.exists_bound_of_continuousOn
    ((hD1.continuousOn_fderiv_of_isOpen hV le_rfl).mono hK)
  have hd : ∀ q ∈ V, HasFDerivAt Ψ (fderiv ℝ Ψ q) q := fun q hq =>
    ((hΨ.contDiffAt (hV.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
  have hd2 : ∀ q ∈ V, HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) q) q := fun q hq =>
    ((hD1.contDiffAt (hV.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
  set C₁' := max C₁ 0
  set C₂' := max C₂ 0
  have mK : ∀ {z y ω : E3}, z ∈ closedBall x₁ ρ → y ∈ closedBall x₁ ρ → ‖ω‖ = 1 →
      ((z, y, ω) : T3) ∈ K := fun hz hy hω => ⟨hz, hy, mem_sphere_zero_iff_norm.2 hω⟩
  -- the value: a first-order zero at `y = z`
  have hval : ∀ {z y ω : E3}, z ∈ closedBall x₁ ρ → y ∈ closedBall x₁ ρ → ‖ω‖ = 1 →
      |Ψ (z, y, ω) - a| ≤ C₁' * ‖y - z‖ := by
    intro z y ω hz hy hω
    have := (convex_closedBall x₁ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y' => Ψ (z, y', ω)) (f' := fun y' => (fderiv ℝ Ψ (z, y', ω)).comp slotY)
      (fun y' hy' =>
        ((hd _ (hK (mK hz hy' hω))).comp y' (hasFDerivAt_slotY z ω y')).hasFDerivWithinAt)
      (fun y' hy' => (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (le_max_right _ _) norm_slotY_le |>.trans' (by
          gcongr; exact (hC₁ _ (mK hz hy' hω)).trans (le_max_left _ _))))
      hz hy
    rwa [hdiag z ω (hK (mK hz hz hω)), Real.norm_eq_abs] at this
  -- the direction derivative vanishes on the diagonal
  have hω0 : ∀ {z ω : E3}, ((z, z, ω) : T3) ∈ V → (fderiv ℝ Ψ (z, z, ω)).comp slotW = 0 := by
    intro z ω hq
    have h1 := (hd _ hq).comp ω (hasFDerivAt_slotW z z ω)
    have hev : (fun ω' => Ψ (z, z, ω')) =ᶠ[𝓝 ω] fun _ => a :=
      Filter.mem_of_superset ((continuous_slotW z z).continuousAt.preimage_mem_nhds
        (hV.mem_nhds hq)) fun ω' h => hdiag z ω' h
    exact h1.unique ((hasFDerivAt_const a ω).congr_of_eventuallyEq hev)
  -- and is `O(|y - z|)`
  set Pre : (T3 →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E3 T3 ℝ).flip slotW
  have hPre : ‖Pre‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    simp only [Pre, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) norm_slotW_le)
  have hdir : ∀ {z y ω : E3}, z ∈ closedBall x₁ ρ → y ∈ closedBall x₁ ρ → ‖ω‖ = 1 →
      ‖(fderiv ℝ Ψ (z, y, ω)).comp slotW‖ ≤ C₂' * ‖y - z‖ := by
    intro z y ω hz hy hω
    have := (convex_closedBall x₁ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y' => Pre (fderiv ℝ Ψ (z, y', ω)))
      (f' := fun y' => Pre.comp ((fderiv ℝ (fderiv ℝ Ψ) (z, y', ω)).comp slotY))
      (fun y' hy' => (Pre.hasFDerivAt.comp y' ((hd2 _ (hK (mK hz hy' hω))).comp y'
        (hasFDerivAt_slotY z ω y'))).hasFDerivWithinAt)
      (fun y' hy' => by
        calc ‖Pre.comp ((fderiv ℝ (fderiv ℝ Ψ) (z, y', ω)).comp slotY)‖
            ≤ ‖Pre‖ * (‖fderiv ℝ (fderiv ℝ Ψ) (z, y', ω)‖ * ‖slotY‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ 1 * (C₂' * 1) := by
              gcongr
              · exact (hC₂ _ (mK hz hy' hω)).trans (le_max_left _ _)
              · exact norm_slotY_le
          _ = C₂' := by ring)
      hz hy
    simp only [Pre, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] at this
    rwa [hω0 (hK (mK hz hz hω)), sub_zero] at this
  -- the amplitude off the diagonal
  have h1' : 0 ≤ C₁' := le_max_right _ _
  have h2' : 0 ≤ C₂' := le_max_right _ _
  set ι : E3 × E3 → T3 := fun q => (q.1, q.2, nrm (q.2 - q.1))
  have hιK : ∀ {p : E3 × E3}, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 → ι p ∈ K :=
    fun h1 h2 hne => mK (ball_subset_closedBall h1) (ball_subset_closedBall h2)
      (norm_nrm (sub_ne_zero.2 (Ne.symm hne)))
  have hev : ∀ {p : E3 × E3}, p.1 ≠ p.2 → dirAmp Ψ a =ᶠ[𝓝 p] Ψ ∘ ι := fun hne =>
    Filter.mem_of_superset ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)
      fun q hq => by
        have hq' : q.1 ≠ q.2 := hq
        simp [dirAmp, hq', ι]
  have hιd : ∀ {p : E3 × E3}, p.1 ≠ p.2 → HasFDerivAt ι
      ((ContinuousLinearMap.fst ℝ E3 E3).prod ((ContinuousLinearMap.snd ℝ E3 E3).prod
        ((nrmD (p.2 - p.1)).comp (ContinuousLinearMap.snd ℝ E3 E3 -
          ContinuousLinearMap.fst ℝ E3 E3)))) p := fun {p} hne => by
    have hs : HasFDerivAt (fun q : E3 × E3 => q.2 - q.1)
        (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3) p :=
      hasFDerivAt_snd.sub hasFDerivAt_fst
    have hn : HasFDerivAt (fun q : E3 × E3 => nrm (q.2 - q.1))
        ((nrmD (p.2 - p.1)).comp (ContinuousLinearMap.snd ℝ E3 E3 -
          ContinuousLinearMap.fst ℝ E3 E3)) p :=
      (hasFDerivAt_nrm (sub_ne_zero.2 (Ne.symm hne))).comp (g := nrm) p hs
    exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk hn)
  refine ⟨C₁' + 4 * C₂', by positivity, ⟨fun p h1 h2 hne => ?_, fun p h1 h2 => ?_,
    fun p h1 h2 hne => ?_⟩⟩
  · have hs : ContDiffAt ℝ 2 (fun q : E3 × E3 => q.2 - q.1) p :=
      contDiffAt_snd.sub contDiffAt_fst
    have hn : ContDiffAt ℝ 2 (fun q : E3 × E3 => nrm (q.2 - q.1)) p :=
      (contDiffAt_nrm (sub_ne_zero.2 (Ne.symm hne))).comp (g := nrm) p hs
    have hιC : ContDiffAt ℝ 2 ι p := contDiffAt_fst.prodMk (contDiffAt_snd.prodMk hn)
    exact (((hΨ.contDiffAt (hV.mem_nhds (hK (hιK h1 h2 hne)))).comp p hιC).of_le
      (by norm_num)).congr_of_eventuallyEq (hev hne)
  · by_cases hne : p.1 = p.2
    · simp only [dirAmp, hne, ite_true, sub_self, abs_zero]; positivity
    · simp only [dirAmp, hne, ite_false]
      refine (hval (ball_subset_closedBall h1) (ball_subset_closedBall h2)
        (norm_nrm (sub_ne_zero.2 (Ne.symm hne)))).trans ?_
      gcongr; linarith
  · have hVne : p.2 - p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hVp : 0 < ‖p.2 - p.1‖ := norm_pos_iff.2 hVne
    have hmem := hιK h1 h2 hne
    rw [(hev hne).fderiv_eq, ((hd _ (hK hmem)).comp p (hιd hne)).fderiv]
    set D := fderiv ℝ Ψ (ι p)
    set A : E3 × E3 →L[ℝ] T3 := (ContinuousLinearMap.fst ℝ E3 E3).prod
      ((ContinuousLinearMap.snd ℝ E3 E3).prod 0)
    set N : E3 × E3 →L[ℝ] E3 := (nrmD (p.2 - p.1)).comp (ContinuousLinearMap.snd ℝ E3 E3 -
      ContinuousLinearMap.fst ℝ E3 E3)
    have hsplit : (ContinuousLinearMap.fst ℝ E3 E3).prod ((ContinuousLinearMap.snd ℝ E3 E3).prod
        N) = A + slotW.comp N := by
      refine ContinuousLinearMap.ext fun q => ?_
      simp [A, slotW]
    have hA : ‖A‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      simp [A, Prod.norm_def]
    have hfs : ‖ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        linarith [ContinuousLinearMap.norm_snd_le ℝ E3 E3, ContinuousLinearMap.norm_fst_le ℝ E3 E3])
    have hN : ‖N‖ ≤ 2 / ‖p.2 - p.1‖ * 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_nrmD_le hVne) hfs (norm_nonneg _) (by positivity))
    have hDW : ‖D.comp slotW‖ ≤ C₂' * ‖p.2 - p.1‖ :=
      hdir (ball_subset_closedBall h1) (ball_subset_closedBall h2)
        (norm_nrm hVne)
    have hD : ‖D‖ ≤ C₁' := (hC₁ _ hmem).trans (le_max_left _ _)
    change ‖D.comp ((ContinuousLinearMap.fst ℝ E3 E3).prod ((ContinuousLinearMap.snd ℝ E3 E3).prod
      N))‖ ≤ _
    rw [hsplit, ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right h1' hA |>.trans' (mul_le_mul_of_nonneg_right hD (norm_nonneg _)))
    · calc ‖(D.comp slotW).comp N‖ ≤ C₂' * ‖p.2 - p.1‖ * (2 / ‖p.2 - p.1‖ * 2) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hDW hN (norm_nonneg _) (by positivity))
        _ = 4 * C₂' := by field_simp; ring

/-! ## The normalized amplitude -/

/-- The velocity block `M(y, ω)` of the weight from `y` to the exit through `S_R`:
`u ↦ (DΦ (y, ω) (exitTime R y ω) (0, u)).2`, the map that `wChord` applies to `P_ω w(y)`. -/
noncomputable def velBlock (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (y ω : E3) : E3 →L[ℝ] E3 :=
  (ContinuousLinearMap.snd ℝ E3 E3).comp
    ((DΦ (y, ω) (exitTime R y ω)).comp (ContinuousLinearMap.inr ℝ E3 E3))

theorem velBlock_apply (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (y ω u : E3) :
    velBlock DΦ R y ω u = (DΦ (y, ω) (exitTime R y ω) (0, u)).2 := rfl

/-- The reflection in `ω^⊥`, `u ↦ u - 2⟪u, ω⟫ω/|ω|²`; for a unit `ω` it is `householderR ω`. -/
noncomputable def refl (ω : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - (2 / ‖ω‖ ^ 2) • (innerSL ℝ ω).smulRight ω

theorem refl_apply (ω u : E3) : refl ω u = u - (2 / ‖ω‖ ^ 2 * ⟪ω, u⟫_ℝ) • ω := by
  simp [refl, smul_smul]

theorem refl_eq_householder {ω : E3} (hω : ‖ω‖ = 1) (u : E3) : refl ω u = householderR ω u := by
  rw [refl_apply, householderR, hω, real_inner_comm]; simp

theorem refl_refl {ω : E3} (hω : ω ≠ 0) : (refl ω).comp (refl ω) = ContinuousLinearMap.id ℝ E3 := by
  have hn : ‖ω‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hω)
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [ContinuousLinearMap.comp_apply, refl_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, ContinuousLinearMap.id_apply]
  field_simp
  module

theorem contDiffAt_refl {ω : E3} (hω : ω ≠ 0) : ContDiffAt ℝ 2 refl ω := by
  have hn : ‖ω‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hω)
  have h1 : ContDiffAt ℝ 2 (fun v : E3 => 2 / ‖v‖ ^ 2) ω :=
    contDiffAt_const.div (contDiff_norm_sq ℝ).contDiffAt hn
  have h2 : ContDiffAt ℝ 2 (fun v : E3 => (innerSL ℝ v).smulRight v) ω :=
    ((innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ).contDiff.contDiffAt).smulRight contDiffAt_id
  exact contDiffAt_const.sub (h1.smul h2)

/-- **The normalized amplitude** at `(z, y, ω)`: `P_ω M(z, ω)⁻¹ M(y, ω) P_ω`. -/
noncomputable def nAmpMap (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (q : T3) : E3 →L[ℝ] E3 :=
  (refl q.2.2).comp ((Ring.inverse (velBlock DΦ R q.1 q.2.2)).comp
    ((velBlock DΦ R q.2.1 q.2.2).comp (refl q.2.2)))

/-- One entry of the normalized amplitude, for the launch direction `s • ω` (`s = ±1`: the two
sheets). -/
noncomputable def nAmp (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R s : ℝ) (i j : Fin 3) (q : T3) : ℝ :=
  nAmpMap DΦ R (q.1, q.2.1, s • q.2.2) (EuclideanSpace.single j 1) i

/-- **The smoothness hypothesis.** Near the closed ball `closedBall x₁ ρ` and all unit directions,
the velocity block of the weight is `C²` in the launch and invertible. For #1579's flow of
`e^{2f} g₁` it holds when `f ∈ C⁴` (a `C³` flow), and invertibility holds on thin caps by
`weight_sub_flat_le_window`. What the proof uses of `C²` is that the direction derivative of the
block is Lipschitz in the base point. -/
def LaunchBlockSmooth (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (x₁ : E3) (ρ : ℝ) : Prop :=
  ∃ U : Set (E3 × E3), IsOpen U ∧ closedBall x₁ ρ ×ˢ sphere (0 : E3) 1 ⊆ U ∧
    ContDiffOn ℝ 2 (fun p : E3 × E3 => velBlock DΦ R p.1 p.2) U ∧
    ∀ p ∈ U, IsUnit (velBlock DΦ R p.1 p.2)

/-- On the diagonal the normalized amplitude is the identity. -/
theorem nAmpMap_diag {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {z ω : E3} (hω : ω ≠ 0)
    (hu : IsUnit (velBlock DΦ R z ω)) : nAmpMap DΦ R (z, z, ω) = ContinuousLinearMap.id ℝ E3 := by
  refine ContinuousLinearMap.ext fun u => ?_
  have h := congrArg (fun T : E3 →L[ℝ] E3 => T (refl ω u)) (Ring.inverse_mul_cancel _ hu)
  simp only [mul_apply_eq_comp, one_apply_eq_self] at h
  have h2 := congrArg (fun T : E3 →L[ℝ] E3 => T u) (refl_refl hω)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
  simp only [nAmpMap, ContinuousLinearMap.comp_apply, h, h2, ContinuousLinearMap.id_apply]

/-- The normalized amplitude is `C²` where both velocity blocks are, and invertible. -/
theorem contDiffAt_nAmpMap {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {U : Set (E3 × E3)}
    (hUo : IsOpen U) (hC : ContDiffOn ℝ 2 (fun p : E3 × E3 => velBlock DΦ R p.1 p.2) U)
    (hunit : ∀ p ∈ U, IsUnit (velBlock DΦ R p.1 p.2)) {s : ℝ} (hs0 : s ≠ 0) {q : T3}
    (h1 : (q.1, s • q.2.2) ∈ U) (h2 : (q.2.1, s • q.2.2) ∈ U) (h3 : q.2.2 ≠ 0) :
    ContDiffAt ℝ 2 (fun q : T3 => nAmpMap DΦ R (q.1, q.2.1, s • q.2.2)) q := by
    have hsω : s • q.2.2 ≠ 0 := smul_ne_zero hs0 h3
    have cω : ContDiffAt ℝ 2 (fun q : T3 => s • q.2.2) q := by fun_prop
    have c1 : ContDiffAt ℝ 2 (fun q : T3 => ((q.1, s • q.2.2) : E3 × E3)) q := by fun_prop
    have c2 : ContDiffAt ℝ 2 (fun q : T3 => ((q.2.1, s • q.2.2) : E3 × E3)) q := by fun_prop
    have hB1 : ContDiffAt ℝ 2 (fun q : T3 => velBlock DΦ R q.1 (s • q.2.2)) q :=
      (hC.contDiffAt (hUo.mem_nhds h1)).comp (g := fun p : E3 × E3 => velBlock DΦ R p.1 p.2) q c1
    have hB2 : ContDiffAt ℝ 2 (fun q : T3 => velBlock DΦ R q.2.1 (s • q.2.2)) q :=
      (hC.contDiffAt (hUo.mem_nhds h2)).comp (g := fun p : E3 × E3 => velBlock DΦ R p.1 p.2) q c2
    have hI : ContDiffAt ℝ 2 (fun q : T3 => Ring.inverse (velBlock DΦ R q.1 (s • q.2.2))) q := by
      have hu := hunit _ h1
      have : CompleteSpace (E3 →L[ℝ] E3) := FiniteDimensional.completeSpace ℝ _
      have : HasSummableGeomSeries (E3 →L[ℝ] E3) := inferInstance
      have := contDiffAt_ringInverse (𝕜 := ℝ) (n := 2) hu.unit
      rw [hu.unit_spec] at this
      exact this.comp q hB1
    have hP : ContDiffAt ℝ 2 (fun q : T3 => refl (s • q.2.2)) q :=
      (contDiffAt_refl hsω).comp (g := refl) q cω
    exact hP.clm_comp (hI.clm_comp (hB2.clm_comp hP))

/-- **Every entry of the normalized amplitude has `AmpBounds`**, on each sheet, with diagonal value
`δ_ij`. -/
theorem nAmp_ampBounds {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρ s : ℝ}
    (hM : LaunchBlockSmooth DΦ R x₁ ρ) (hs : |s| = 1) (i j : Fin 3) :
    ∃ C, 0 ≤ C ∧ AmpBounds x₁ ρ C (if i = j then 1 else 0)
      (dirAmp (nAmp DΦ R s i j) (if i = j then 1 else 0)) := by
  obtain ⟨U, hUo, hKU, hC, hunit⟩ := hM
  set V : Set T3 := {q | (q.1, s • q.2.2) ∈ U ∧ (q.2.1, s • q.2.2) ∈ U ∧ q.2.2 ≠ 0}
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hVo : IsOpen V := by
    have c1 : Continuous fun q : T3 => (q.1, s • q.2.2) := by fun_prop
    have c2 : Continuous fun q : T3 => (q.2.1, s • q.2.2) := by fun_prop
    have c3 : Continuous fun q : T3 => q.2.2 := by fun_prop
    exact (hUo.preimage c1).inter ((hUo.preimage c2).inter (isOpen_ne_fun c3 continuous_const))
  refine ampBounds_of_diag hVo (fun q hq => ?_) ?_ (fun z ω hq => ?_)
  · obtain ⟨h1, h2, h3⟩ := hq
    have h3' : ‖q.2.2‖ = 1 := mem_sphere_zero_iff_norm.1 h3
    have hsω : s • q.2.2 ∈ sphere (0 : E3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, hs, h3', one_mul]
    exact ⟨hKU ⟨h1, hsω⟩, hKU ⟨h2, hsω⟩, fun h => by simp [h] at h3'⟩
  · intro q hq
    obtain ⟨h1, h2, h3⟩ := hq
    have hA := contDiffAt_nAmpMap hUo hC hunit hs0 h1 h2 h3
    exact ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp q
      (hA.clm_apply contDiffAt_const)).contDiffWithinAt
  · have h1 : (z, s • ω) ∈ U := hq.1
    have h3 : ω ≠ 0 := hq.2.2
    have hu : IsUnit (velBlock DΦ R z (s • ω)) := hunit _ h1
    have e := nAmpMap_diag (smul_ne_zero hs0 h3) hu
    unfold nAmp
    rw [e, ContinuousLinearMap.id_apply]
    simp [EuclideanSpace.single]

/-! ## Launches through a point, with an integrand that depends on the direction -/

theorem nrm_reach {q : Dir × ℝ} (hq : 0 < q.2) : nrm (reach q) = q.1 := by
  have hw : ‖(q.1 : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 q.1.2
  rw [nrm, norm_reach, abs_of_pos hq, reach, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]

theorem nrm_neg (v : E3) : nrm (-v) = -nrm v := by simp [nrm]

theorem measurable_nrm : Measurable nrm := by unfold nrm; fun_prop

/-- `integral_fwdS` for any integrand of the point reached. -/
theorem integral_fwdS_gen {H : E3 → ℝ} (hH : Measurable H)
    (hi : Integrable (fun q => H (reach q)) ((dirMeasure.prod volume).restrict fwdS)) :
    Integrable (fun v => H v / ‖v‖ ^ 2) ∧
      ∫ q in fwdS, H (reach q) ∂(dirMeasure.prod volume) = ∫ v, H v / ‖v‖ ^ 2 := by
  have e : ∀ v, (radDens v).toReal • H v = H v / ‖v‖ ^ 2 := by
    intro v
    rw [radDens, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  constructor
  · have h3 := (measurePreserving_reach.integrable_comp hH.aestronglyMeasurable).1 hi
    rw [integrable_withDensity_iff_integrable_smul' measurable_radDens
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h3
    exact h3.congr (Eventually.of_forall e)
  · have h1 := integral_map (μ := (dirMeasure.prod volume).restrict fwdS)
      continuous_reach.measurable.aemeasurable (f := H) hH.aestronglyMeasurable
    rw [measurePreserving_reach.map_eq, integral_withDensity_eq_integral_toReal_smul
      measurable_radDens (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall e)

/-- **Launches through a point, as a kernel, for an integrand that depends on the direction.**
The forward sheet sees the direction `nrm v`, the backward one `-nrm v`. -/
theorem integral_dir_eq_kernel_gen {W : E3 → ℝ} {G : E3 → E3 → ℝ} {B m T : ℝ}
    (hW : Measurable W) (hB : ∀ x, |W x| ≤ B) (hG : Measurable fun p : E3 × E3 => G p.1 p.2)
    (hm : ∀ ω v, |G ω v| ≤ m) (hT : ∀ ω v, T < ‖v‖ → G ω v = 0) :
    ∫ w : Dir, W w * (∫ t : ℝ, G w (t • (w : E3))) ∂dirMeasure =
      ∫ v, (W (nrm v) * G (nrm v) v + W (-nrm v) * G (-nrm v) v) / ‖v‖ ^ 2 := by
  set D : Dir × ℝ → ℝ := fun q => W q.1 * G q.1 (reach q)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hDm : Measurable D := (hW.comp (by fun_prop)).mul
    (hG.comp ((measurable_subtype_coe.comp measurable_fst).prodMk continuous_reach.measurable))
  have hi : Integrable D (dirMeasure.prod volume) := by
    have hs : MeasurableSet (univ ×ˢ Icc (-T) T : Set (Dir × ℝ)) :=
      MeasurableSet.univ.prod measurableSet_Icc
    have hfin : (dirMeasure.prod volume) (univ ×ˢ Icc (-T) T : Set (Dir × ℝ)) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)
    refine (integrableOn_iff_integrable_of_support_subset (s := univ ×ˢ Icc (-T) T) ?_).1 ?_
    · intro q hq
      refine ⟨mem_univ _, abs_le.1 ?_⟩
      by_contra h
      refine hq ?_
      simp only [D]
      rw [hT _ _ (by rw [norm_reach]; exact not_le.1 h), mul_zero]
    · refine Measure.integrableOn_of_bounded (M := B * m) hfin hDm.aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      simp only [D, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (hB _) (hm _ _) (abs_nonneg _) hB0
  have hS : MeasurableSet fwdS := measurableSet_lt measurable_const measurable_snd
  have hprod : ∫ w : Dir, W w * (∫ t : ℝ, G w (t • (w : E3))) ∂dirMeasure =
      ∫ q, D q ∂(dirMeasure.prod volume) := by
    rw [integral_prod _ hi]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [D, reach]
    rw [integral_const_mul]
  set H₁ : E3 → ℝ := fun v => W (nrm v) * G (nrm v) v
  set H₂ : E3 → ℝ := fun v => W (nrm v) * G (nrm v) (-v)
  have hH₁ : Measurable H₁ := (hW.comp measurable_nrm).mul (hG.comp (measurable_nrm.prodMk
    measurable_id))
  have hH₂ : Measurable H₂ := (hW.comp measurable_nrm).mul (hG.comp (measurable_nrm.prodMk
    measurable_neg))
  have c1 : ∀ q ∈ fwdS, D q = H₁ (reach q) := fun q hq => by
    simp only [D, H₁, nrm_reach (show 0 < q.2 from hq)]
  have hr : MeasurePreserving (fun q : Dir × ℝ => (q.1, -q.2)) (dirMeasure.prod volume)
      (dirMeasure.prod volume) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_neg volume)
  have hre : MeasurableEmbedding fun q : Dir × ℝ => (q.1, -q.2) :=
    (MeasurableEquiv.mk ⟨fun q : Dir × ℝ => (q.1, -q.2), fun q => (q.1, -q.2),
      fun q => by simp, fun q => by simp⟩ hr.measurable hr.measurable).measurableEmbedding
  have c2 : ∀ q ∈ fwdS, D (q.1, -q.2) = H₂ (reach q) := fun q hq => by
    simp only [D, H₂, reach, neg_smul]
    rw [← reach, nrm_reach (show 0 < q.2 from hq)]
  have hne : ∀ᵐ q ∂(dirMeasure.prod (volume : Measure ℝ)), q.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd).ae (Measure.ae_ne volume 0)
  have hae : (fwdSᶜ : Set (Dir × ℝ)) =ᵐ[dirMeasure.prod volume]
      (fun q : Dir × ℝ => (q.1, -q.2)) ⁻¹' fwdS := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hne] with p hp
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : ¬ 0 < p.2 := h
      change 0 < -p.2
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 this) hp)
    · have : 0 < -p.2 := h
      change ¬ 0 < p.2
      linarith
  have hsplit : ∫ q in fwdSᶜ, D q ∂(dirMeasure.prod volume) =
      ∫ q in fwdS, H₂ (reach q) ∂(dirMeasure.prod volume) := by
    rw [setIntegral_congr_set hae]
    have e : (fun x : Dir × ℝ => D x) =
        fun x => (fun y : Dir × ℝ => D (y.1, -y.2)) (x.1, -x.2) := funext fun x => by
      simp only [neg_neg]
    rw [e, hr.setIntegral_preimage_emb hre (fun y : Dir × ℝ => D (y.1, -y.2)) fwdS]
    exact setIntegral_congr_fun hS c2
  have hi1 : Integrable (fun q => H₁ (reach q)) ((dirMeasure.prod volume).restrict fwdS) :=
    hi.integrableOn.congr ((ae_restrict_iff' hS).2 (Eventually.of_forall c1))
  have hi2 : Integrable (fun q => H₂ (reach q)) ((dirMeasure.prod volume).restrict fwdS) := by
    have := (hr.integrable_comp_emb hre).2 hi
    exact this.integrableOn.congr ((ae_restrict_iff' hS).2 (Eventually.of_forall c2))
  obtain ⟨i1, e1⟩ := integral_fwdS_gen hH₁ hi1
  obtain ⟨i2, e2⟩ := integral_fwdS_gen hH₂ hi2
  have hk : ∀ v, H₂ v / ‖v‖ ^ 2 =
      (fun x => W (-nrm x) * G (-nrm x) x / ‖x‖ ^ 2) (-v) := by
    intro v
    simp only [H₂, nrm_neg, neg_neg, norm_neg]
  simp only [hk] at i2 e2
  have i3 : Integrable fun x => W (-nrm x) * G (-nrm x) x / ‖x‖ ^ 2 := by
    simpa only [neg_neg] using i2.comp_neg
  rw [hprod, ← integral_add_compl hS hi, setIntegral_congr_fun hS c1, hsplit, e1, e2,
    integral_neg_eq_self (fun x => W (-nrm x) * G (-nrm x) x / ‖x‖ ^ 2), ← integral_add i1 i3]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [H₁]; ring

/-! ## The launch-normalized vector cap form -/

theorem exitTime_add {R : ℝ} {z ω : E3} (hω : ‖ω‖ = 1) (t : ℝ) :
    exitTime R (z + t • ω) ω = exitTime R z ω - t := by
  have h1 : ⟪z + t • ω, ω⟫_ℝ = ⟪z, ω⟫_ℝ + t := by
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hω]; simp
  have h2 : ‖z + t • ω‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * ⟪z, ω⟫_ℝ + t ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hω, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have h3 : (⟪z, ω⟫_ℝ + t) ^ 2 + R ^ 2 - (‖z‖ ^ 2 + 2 * t * ⟪z, ω⟫_ℝ + t ^ 2) =
      ⟪z, ω⟫_ℝ ^ 2 + R ^ 2 - ‖z‖ ^ 2 := by ring
  rw [exitTime, exitTime, h1, h2, h3]
  ring

/-- `wChord` applies the velocity block at each point of the line. -/
theorem wChord_eq (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (w : E3 → E3) {z ω : E3} (hω : ‖ω‖ = 1) :
    wChord DΦ R w z ω =
      ∫ t : ℝ, velBlock DΦ R (z + t • ω) ω (householderR ω (w (z + t • ω))) := by
  simp only [wChord, velBlock_apply, exitTime_add hω]

/-- **The launch-normalized vector cap form**: `wVecCapForm` with the chord transform at the launch
`(z, ω)` multiplied by the inverse of the velocity block at `z`. It vanishes on zero data as
`wVecCapForm` does; its launch weight `B(z, ω)⁻¹` is a bounded linear map of the launch, which
#1600's `L` allows. -/
noncomputable def nVecCapForm (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (x₀ : E3) (d r η : ℝ)
    (W : ℝ → E3 → Dir → ℝ) (h : ℝ) (w : E3 → E3) : ℝ :=
  ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) *
    ∫ ω : Dir, W h z ω * ⟪householderR ω (w z),
      Ring.inverse (velBlock DΦ R z ω) (wChord DΦ R w z ω)⟫_ℝ ∂(volume : Measure E3).toSphere

theorem velBlock_flat (R : ℝ) (y ω : E3) : velBlock flatWeight R y ω = 1 :=
  ContinuousLinearMap.ext fun u => by simp [velBlock_apply, flatWeight_snd]

/-- For the flat weight the normalization is the identity. -/
theorem nVecCapForm_flat (R : ℝ) (x₀ : E3) (d r η : ℝ) (W : ℝ → E3 → Dir → ℝ) (h : ℝ)
    (w : E3 → E3) :
    nVecCapForm flatWeight R x₀ d r η W h w = wVecCapForm flatWeight R x₀ d r η W h w := by
  simp only [nVecCapForm, wVecCapForm, velBlock_flat, Ring.inverse_one, one_apply_eq_self]

theorem refl_symm (ω a b : E3) : ⟪refl ω a, b⟫_ℝ = ⟪a, refl ω b⟫_ℝ := by
  simp only [refl_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_comm, RCLike.conj_to_real]
  ring

/-- **The normalized integrand along one line**, as an integral of the normalized amplitude. -/
theorem normalized_integrand {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {w : E3 → E3} {z ω : E3}
    (hω : ‖ω‖ = 1)
    (hi : Integrable fun t : ℝ => velBlock DΦ R (z + t • ω) ω (householderR ω (w (z + t • ω)))) :
    ⟪householderR ω (w z), Ring.inverse (velBlock DΦ R z ω) (wChord DΦ R w z ω)⟫_ℝ =
      ∫ t : ℝ, ⟪w z, nAmpMap DΦ R (z, z + t • ω, ω) (w (z + t • ω))⟫_ℝ := by
  rw [wChord_eq DΦ R w hω, ← refl_eq_householder hω, refl_symm]
  rw [← ContinuousLinearMap.comp_apply, ← ((refl ω).comp (Ring.inverse (velBlock DΦ R z ω))
    ).integral_comp_comm hi, ← integral_inner (ContinuousLinearMap.integrable_comp _ hi)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [nAmpMap, ContinuousLinearMap.comp_apply, refl_eq_householder hω]

/-! ## Cut-offs to the compact set of launches -/

/-- Launches with both points in `closedBall x₁ ρ` and a unit direction. -/
noncomputable def launchK (x₁ : E3) (ρ : ℝ) : Set T3 :=
  closedBall x₁ ρ ×ˢ (closedBall x₁ ρ ×ˢ sphere 0 1)

open Classical in
/-- The normalized amplitude on `launchK`, `0` off it: measurable and bounded. -/
noncomputable def nAmpCut (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (x₁ : E3) (ρ : ℝ) :
    T3 → E3 →L[ℝ] E3 :=
  (launchK x₁ ρ).piecewise (nAmpMap DΦ R) 0

open Classical in
/-- The velocity block on `closedBall x₁ ρ × S²`, `0` off it. -/
noncomputable def velCut (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (x₁ : E3) (ρ : ℝ) :
    E3 × E3 → E3 →L[ℝ] E3 :=
  (closedBall x₁ ρ ×ˢ sphere (0 : E3) 1).piecewise (fun p => velBlock DΦ R p.1 p.2) 0

theorem isCompact_launchK (x₁ : E3) (ρ : ℝ) : IsCompact (launchK x₁ ρ) :=
  show IsCompact (closedBall x₁ ρ ×ˢ (closedBall x₁ ρ ×ˢ sphere (0 : E3) 1)) from
  (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))

theorem continuousOn_nAmpMap {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρ : ℝ}
    (hM : LaunchBlockSmooth DΦ R x₁ ρ) : ContinuousOn (nAmpMap DΦ R) (launchK x₁ ρ) := by
  obtain ⟨U, hUo, hKU, hC, hunit⟩ := hM
  intro q hq
  obtain ⟨h1, h2, h3⟩ : q.1 ∈ closedBall x₁ ρ ∧ q.2.1 ∈ closedBall x₁ ρ ∧ q.2.2 ∈ sphere 0 1 := hq
  have h3' : q.2.2 ≠ 0 := fun h => by simp [h] at h3
  have e1 : (q.1, (1 : ℝ) • q.2.2) ∈ U := by rw [one_smul]; exact hKU ⟨h1, h3⟩
  have e2 : (q.2.1, (1 : ℝ) • q.2.2) ∈ U := by rw [one_smul]; exact hKU ⟨h2, h3⟩
  have hA := contDiffAt_nAmpMap hUo hC hunit one_ne_zero (q := q) e1 e2 h3'
  simp only [one_smul] at hA
  exact hA.continuousAt.continuousWithinAt

open Classical in
theorem measurable_nAmpCut {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρ : ℝ}
    (hM : LaunchBlockSmooth DΦ R x₁ ρ) : Measurable (nAmpCut DΦ R x₁ ρ) :=
  (continuousOn_nAmpMap hM).measurable_piecewise continuousOn_const
    (isCompact_launchK x₁ ρ).isClosed.measurableSet

open Classical in
theorem exists_norm_nAmpCut_le {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρ : ℝ}
    (hM : LaunchBlockSmooth DΦ R x₁ ρ) : ∃ C, 0 ≤ C ∧ ∀ q, ‖nAmpCut DΦ R x₁ ρ q‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_launchK x₁ ρ).exists_bound_of_continuousOn (continuousOn_nAmpMap hM)
  refine ⟨max C 0, le_max_right _ _, fun q => ?_⟩
  by_cases hq : q ∈ launchK x₁ ρ
  · simp only [nAmpCut, piecewise_eq_of_mem _ _ _ hq]; exact (hC q hq).trans (le_max_left _ _)
  · simp only [nAmpCut, piecewise_eq_of_notMem _ _ _ hq, Pi.zero_apply, norm_zero]
    exact le_max_right _ _

theorem continuousOn_velBlock {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρ : ℝ}
    (hM : LaunchBlockSmooth DΦ R x₁ ρ) :
    ContinuousOn (fun p : E3 × E3 => velBlock DΦ R p.1 p.2) (closedBall x₁ ρ ×ˢ sphere 0 1) := by
  obtain ⟨U, hUo, hKU, hC, -⟩ := hM
  exact hC.continuousOn.mono hKU

open Classical in
theorem measurable_velCut {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρ : ℝ}
    (hM : LaunchBlockSmooth DΦ R x₁ ρ) : Measurable (velCut DΦ R x₁ ρ) :=
  (continuousOn_velBlock hM).measurable_piecewise continuousOn_const
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).isClosed.measurableSet

open Classical in
theorem exists_norm_velCut_le {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρ : ℝ}
    (hM : LaunchBlockSmooth DΦ R x₁ ρ) : ∃ C, 0 ≤ C ∧ ∀ p, ‖velCut DΦ R x₁ ρ p‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₁ ρ).prod (isCompact_sphere (0 : E3) 1)
    ).exists_bound_of_continuousOn (continuousOn_velBlock hM)
  refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
  by_cases hq : p ∈ closedBall x₁ ρ ×ˢ sphere (0 : E3) 1
  · simp only [velCut, piecewise_eq_of_mem _ _ _ hq]; exact (hC p hq).trans (le_max_left _ _)
  · simp only [velCut, piecewise_eq_of_notMem _ _ _ hq, Pi.zero_apply, norm_zero]
    exact le_max_right _ _

theorem norm_householderR_unit {ω : E3} (hω : ‖ω‖ = 1) (a : E3) : ‖householderR ω a‖ = ‖a‖ := by
  have h := inner_householderR_unit hω a a
  rw [real_inner_self_eq_norm_sq] at h
  have h2 : ∑ i, a i * a i = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]
  rw [h2] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

section Line

variable {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρJ : ℝ} {w : E3 → E3} {m ρ : ℝ}

/-- Along a line, the weighted integrand is integrable when `w` is supported in `closedBall x₁ ρJ`
and in the ball of radius `ρ`. -/
theorem integrable_velLine (hM : LaunchBlockSmooth DΦ R x₁ ρJ) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) (hws : ∀ z, w z ≠ 0 → z ∈ closedBall x₁ ρJ)
    (hwr : ∀ z, ρ < ‖z‖ → w z = 0) (z : E3) {ω : E3} (hω : ‖ω‖ = 1) :
    Integrable fun t : ℝ => velBlock DΦ R (z + t • ω) ω (householderR ω (w (z + t • ω))) := by
  obtain ⟨Cv, hCv0, hCv⟩ := exists_norm_velCut_le hM
  set F : E3 → E3 := fun y => velCut DΦ R x₁ ρJ (y, ω) (householderR ω (w y))
  have hF : ∀ y, velBlock DΦ R y ω (householderR ω (w y)) = F y := fun y => by
    by_cases hy : w y = 0
    · simp [F, hy, householderR]
    · have hm : (y, ω) ∈ closedBall x₁ ρJ ×ˢ sphere (0 : E3) 1 :=
        ⟨hws y hy, mem_sphere_zero_iff_norm.2 hω⟩
      classical
      simp only [F, velCut, piecewise_eq_of_mem _ _ _ hm]
  simp only [hF]
  refine integrable_line_vec (m := Cv * m) (ρ := ρ) ?_ (fun y => ?_) (fun y hy => ?_) z ω hω
  · have h1 : Measurable fun y : E3 => velCut DΦ R x₁ ρJ (y, ω) :=
      (measurable_velCut hM).comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable fun y : E3 => householderR ω (w y) := by
      simp only [← householderCLM_apply]; exact (householderCLM ω).continuous.measurable.comp hwm
    have hc : Continuous fun p : (E3 →L[ℝ] E3) × E3 => p.1 p.2 := continuous_fst.clm_apply
      continuous_snd
    exact hc.measurable2 h1 h2
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_householderR_unit hω]
    exact mul_le_mul (hCv _) (hwb y) (norm_nonneg _) hCv0
  · simp [F, hwr y hy, householderR]

open Classical in
/-- **The normalized integrand along a line, with the cut amplitude.** -/
theorem normalized_integrand_cut (hM : LaunchBlockSmooth DΦ R x₁ ρJ) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) (hws : ∀ z, w z ≠ 0 → z ∈ closedBall x₁ ρJ)
    (hwr : ∀ z, ρ < ‖z‖ → w z = 0) (z : E3) {ω : E3} (hω : ‖ω‖ = 1) :
    ⟪householderR ω (w z), Ring.inverse (velBlock DΦ R z ω) (wChord DΦ R w z ω)⟫_ℝ =
      ∫ t : ℝ, ⟪w z, nAmpCut DΦ R x₁ ρJ (z, z + t • ω, ω) (w (z + t • ω))⟫_ℝ := by
  by_cases hz : w z = 0
  · simp [hz, householderR]
  rw [normalized_integrand hω (integrable_velLine hM hwm hwb hws hwr z hω)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases hy : w (z + t • ω) = 0
  · simp [hy]
  · have hm : ((z, z + t • ω, ω) : T3) ∈ launchK x₁ ρJ :=
      ⟨hws z hz, hws _ hy, mem_sphere_zero_iff_norm.2 hω⟩
    simp only [nAmpCut, piecewise_eq_of_mem _ _ _ hm]

/-- The flat integrand along a line. -/
theorem flat_integrand_line (hwm : Measurable w) (hwb : ∀ z, ‖w z‖ ≤ m)
    (hwr : ∀ z, ρ < ‖z‖ → w z = 0) (z : E3) {ω : E3} (hω : ‖ω‖ = 1) :
    ⟪householderR ω (w z), Ring.inverse (velBlock flatWeight R z ω) (wChord flatWeight R w z ω)⟫_ℝ =
      ∫ t : ℝ, ⟪w z, w (z + t • ω)⟫_ℝ := by
  have hi : Integrable fun t : ℝ =>
      velBlock flatWeight R (z + t • ω) ω (householderR ω (w (z + t • ω))) := by
    simp only [velBlock_flat, one_apply_eq_self, ← householderCLM_apply]
    exact (householderCLM ω).integrable_comp (integrable_line_vec hwm hwb hwr z ω hω)
  rw [normalized_integrand hω hi]
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have e : nAmpMap flatWeight R (z, z + t • ω, ω) = ContinuousLinearMap.id ℝ E3 := by
    simp only [nAmpMap, velBlock_flat, Ring.inverse_one]
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp]
    exact refl_refl hω0
  simp only [e, ContinuousLinearMap.id_apply]

end Line

/-! ## Integrability of the three nested integrals -/

section Nested

variable {f : T3 → ℝ} {m ρ B : ℝ} {W : E3 → Dir → ℝ}

/-- The support condition: `f (z, y, ω) = 0` unless both points lie in the ball of radius `ρ`. -/
def LineFn (f : T3 → ℝ) (m ρ : ℝ) : Prop :=
  Measurable f ∧ (∀ q, |f q| ≤ m) ∧ ∀ q : T3, (ρ < ‖q.1‖ ∨ ρ < ‖q.2.1‖) → f q = 0

theorem LineFn.integrable_t (hf : LineFn f m ρ) (z ω : E3) (hω : ‖ω‖ = 1) :
    Integrable fun t : ℝ => f (z, z + t • ω, ω) :=
  integrable_line (F := fun y => f (z, y, ω)) (hf.1.comp (measurable_const.prodMk
    (measurable_id.prodMk measurable_const))) (fun _ => hf.2.1 _)
    (fun _ hy => hf.2.2 _ (Or.inr hy)) z ω hω

theorem LineFn.abs_t_le (hf : LineFn f m ρ) (hρ : 0 ≤ ρ) (z ω : E3) (hω : ‖ω‖ = 1) :
    |∫ t : ℝ, f (z, z + t • ω, ω)| ≤ m * (2 * (‖z‖ + ρ)) :=
  abs_lineInt_le (F := fun y => f (z, y, ω)) (fun _ => hf.2.1 _)
    (fun _ hy => hf.2.2 _ (Or.inr hy)) hρ z ω hω

theorem LineFn.measurable_t (hf : LineFn f m ρ) :
    Measurable fun p : E3 × Dir => ∫ t : ℝ, f (p.1, p.1 + t • (p.2 : E3), p.2) := by
  have h : Measurable fun q : (E3 × Dir) × ℝ => f (q.1.1, q.1.1 + q.2 • (q.1.2 : E3), q.1.2) :=
    hf.1.comp ((measurable_fst.comp measurable_fst).prodMk (((measurable_fst.comp
      measurable_fst).add (measurable_snd.smul (measurable_subtype_coe.comp
        (measurable_snd.comp measurable_fst)))).prodMk
          (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem LineFn.integrable_ω (hf : LineFn f m ρ) (hρ : 0 ≤ ρ)
    (hWm : Measurable fun p : E3 × Dir => W p.1 p.2) (hWb : ∀ z ω, |W z ω| ≤ B) (z : E3) :
    Integrable (fun ω : Dir => W z ω * ∫ t : ℝ, f (z, z + t • (ω : E3), ω))
      (volume : Measure E3).toSphere := by
  refine Integrable.of_bound (C := B * (m * (2 * (‖z‖ + ρ))))
    (((hWm.comp (measurable_const.prodMk measurable_id)).mul
      (hf.measurable_t.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hWb z ω) (hf.abs_t_le hρ z ω (norm_dir ω)) (abs_nonneg _)
    ((abs_nonneg _).trans (hWb z ω))

theorem LineFn.integrable_z (hf : LineFn f m ρ) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (hWm : Measurable fun p : E3 × Dir => W p.1 p.2) (hWb : ∀ z ω, |W z ω| ≤ B)
    {E : E3 → ℝ} (hE : Measurable E) {CE : ℝ} (hEb : ∀ z, ‖z‖ ≤ ρ → |E z| ≤ CE) :
    Integrable fun z => E z * ∫ ω : Dir, W z ω * (∫ t : ℝ, f (z, z + t • (ω : E3), ω))
      ∂(volume : Measure E3).toSphere := by
  have hJ : Measurable fun z : E3 => ∫ ω : Dir, W z ω * (∫ t : ℝ, f (z, z + t • (ω : E3), ω))
      ∂(volume : Measure E3).toSphere :=
    (hWm.mul hf.measurable_t).stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable fun z => E z * ∫ ω : Dir, W z ω * (∫ t : ℝ, f (z, z + t • (ω : E3), ω))
      ∂(volume : Measure E3).toSphere := hE.mul hJ
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall 0 ρ) ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := CE * ((volume : Measure E3).toSphere.real univ
      * (B * (m * (2 * (ρ + ρ)))))) (measure_closedBall_lt_top).ne hm.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_closedBall).mono fun z hz => ?_
    have hz' : ‖z‖ ≤ ρ := by simpa using hz
    have hCE : 0 ≤ CE := (abs_nonneg _).trans (hEb z hz')
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hEb z hz') ?_ (abs_nonneg _) hCE
    refine (norm_integral_le_of_norm_le_const (μ := (volume : Measure E3).toSphere)
      (f := fun ω : Dir => W z ω * (∫ t : ℝ, f (z, z + t • (ω : E3), ω)))
      (C := B * (m * (2 * (ρ + ρ)))) (Eventually.of_forall fun ω => ?_)).trans
        (by rw [mul_comm])
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hWb z ω) ((hf.abs_t_le hρ z ω (norm_dir ω)).trans ?_) (abs_nonneg _) hB
    have hm0 : 0 ≤ m := (abs_nonneg _).trans (hf.2.1 (0, 0, 0))
    gcongr
  · intro z hz
    have hz' : ρ < ‖z‖ := by simpa using hz
    simp [hf.2.2 (z, _, _) (Or.inl hz')]

end Nested

/-! ## A two-point kernel in the chart, and the `A1` bound -/

section Chart

variable {h c d r η ρ₁ : ℝ} {x₀ : E3} {O : E3 ≃ₗᵢ[ℝ] E3}

/-- A two-point kernel form in scaled coordinates is the form in the frame, over `h⁴`. -/
theorem integral_kernel_scaled (hh : 0 < h) {f g : E3 → ℝ}
    (hf : ∀ p, f p ≠ 0 → p ∈ FlatCapRescalingToLaunchOp3D.upper)
    (hg : ∀ p, g p ≠ 0 → p ∈ FlatCapRescalingToLaunchOp3D.upper) (k : E3 × E3 → ℝ) :
    ∫ ζ, scaled h c f ζ * ∫ ζ', k (ζ, ζ') * scaled h c g ζ' =
      (h ^ 4)⁻¹ * ∫ p, Real.exp (chart h c p 2) * f p *
        ∫ p', Real.exp (chart h c p' 2) * g p' * k (chart h c p, chart h c p') := by
  have e0 : ∀ ζ, ∫ ζ', k (ζ, ζ') * scaled h c g ζ' =
      (h ^ 2)⁻¹ * ∫ p', Real.exp (chart h c p' 2) * g p' * k (ζ, chart h c p') := by
    intro ζ
    rw [← integral_scaled hh hg (fun ζ' => k (ζ, ζ'))]
    exact integral_congr_ae (Eventually.of_forall fun ζ' => mul_comm _ _)
  simp only [e0]
  rw [integral_scaled hh hf]
  have e1 : ∀ p, Real.exp (chart h c p 2) * f p * ((h ^ 2)⁻¹ *
      ∫ p', Real.exp (chart h c p' 2) * g p' * k (chart h c p, chart h c p')) =
      (h ^ 2)⁻¹ * (Real.exp (chart h c p 2) * f p *
        ∫ p', Real.exp (chart h c p' 2) * g p' * k (chart h c p, chart h c p')) := fun p => by ring
  simp only [e1]
  rw [integral_const_mul, ← mul_assoc]
  congr 1
  rw [← mul_inv, ← pow_add]

/-- The same form in the cap's own coordinates. -/
theorem integral_kernel_framed (hh : 0 < h) (F G : E3 → ℝ) (k : E3 × E3 → ℝ) :
    ∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * ∫ y, Real.exp (capDepth x₀ d r η y / h) *
      G y * k (chart h ((1 + d) * r - η) (O (z + d • x₀)),
        chart h ((1 + d) * r - η) (O (y + d • x₀))) =
    ∫ p, Real.exp (chart h ((1 + d) * r - η) p 2) * framed O x₀ d F p *
      ∫ p', Real.exp (chart h ((1 + d) * r - η) p' 2) * framed O x₀ d G p' *
        k (chart h ((1 + d) * r - η) p, chart h ((1 + d) * r - η) p') := by
  have tr : ∀ A : E3 → ℝ, ∫ z, A z = ∫ p, A (O.symm p - d • x₀) := fun A => by
    rw [O.symm.measurePreserving.integral_comp O.symm.toHomeomorph.measurableEmbedding
      (fun y => A (y - d • x₀)), integral_sub_right_eq_self]
  have e2 : ∀ p, capDepth x₀ d r η (O.symm p - d • x₀) / h = chart h ((1 + d) * r - η) p 2 := by
    intro p; rw [capDepth, sub_add_cancel, O.symm.norm_map, chart_two]; field_simp
  have e3 : ∀ p, O (O.symm p - d • x₀ + d • x₀) = p := fun p => by simp
  rw [tr]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [e2, e3]
  rw [tr]
  simp only [e2, e3]
  rfl

theorem inBox_of_capFn {F : E3 → ℝ} (hF : CapFn x₀ d r η F) (hh : 0 < h) (hx : ‖x₀‖ = r)
    (hd : 0 ≤ d) (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) :
    InBox O x₀ d h ((1 + d) * r / √h) ρ₁ F := by
  obtain ⟨-, -, hF0⟩ := hF
  have hcap : ∀ z, F z ≠ 0 → z ∈ lensCap x₀ d r η := fun z hz => by
    by_contra hc; exact hz (hF0 z hc)
  intro z hz
  refine ⟨?_, hlens z (hcap z hz)⟩
  rw [div_pow, Real.sq_sqrt hh.le, div_mul_cancel₀ _ hh.ne']
  have h1 : ‖O (z + d • x₀)‖ ≤ (1 + d) * r := by
    rw [O.norm_map]
    have h2 := norm_add_le z (d • x₀)
    rw [norm_smul, hx, Real.norm_of_nonneg hd] at h2
    linarith [(hcap z hz).1]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_sq_eq_tanSq] at h2
  nlinarith [sq_nonneg (O (z + d • x₀) 2)]

theorem capFn_norm_zero {F : E3 → ℝ} (hF : CapFn x₀ d r η F) : ∀ z, r < ‖z‖ → F z = 0 :=
  fun z hz => hF.2.2 z fun hc => absurd hc.1 (not_le.2 hz)

/-- The scaled function of a cap function is integrable and square integrable. -/
theorem integrable_memLp_scaled {F : E3 → ℝ} (hF : CapFn x₀ d r η F) (hh : 0 < h) (hρ₁ : 0 < ρ₁)
    (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) :
    Integrable (scaled h c (framed O x₀ d F)) ∧ MemLp (scaled h c (framed O x₀ d F)) 2 := by
  obtain ⟨m, hm⟩ := hF.2.1
  have hr : 0 ≤ r := hx ▸ norm_nonneg _
  obtain ⟨b, B, h1, h2⟩ := scaled_bound (c := c) hh hρ₁ (by positivity)
    (inBox_of_capFn hF hh hx hd hlens) (capFn_norm_zero hF) hx hd hm
  have hmeas := measurable_scaled (h := h) (c := c) (measurable_framed (O := O) (x₀ := x₀)
    (d := d) hF.1)
  have hcs : HasCompactSupport (scaled h c (framed O x₀ d F)) :=
    HasCompactSupport.intro (isCompact_closedBall 0 B) fun ζ hζ => h2 ζ hζ
  have hb : ∀ᵐ ζ ∂(volume : Measure E3), ‖scaled h c (framed O x₀ d F) ζ‖ ≤ b :=
    Eventually.of_forall fun ζ => by rw [Real.norm_eq_abs]; exact h1 ζ
  refine ⟨?_, hcs.memLp_of_bound hmeas.aestronglyMeasurable b hb⟩
  have := hcs.memLp_of_bound (p := 1) hmeas.aestronglyMeasurable b hb
  exact memLp_one_iff_integrable.1 this

theorem framed_upper {F : E3 → ℝ} (hF : CapFn x₀ d r η F) (hh : 0 < h) (hρ₁ : 0 < ρ₁)
    (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) :
    ∀ p, framed O x₀ d F p ≠ 0 → p ∈ FlatCapRescalingToLaunchOp3D.upper := fun p hp =>
  show 0 < p 2 from hρ₁.trans_le ((inBox_of_capFn hF hh hx hd hlens).framed hp).2

/-- **A two-point rate kernel on the cap is bounded by the half norms** (`A1` in the chart). -/
theorem abs_kernel_cap_le {lam cR C A : ℝ} (hA1 : ∀ (k : E3 × E3 → ℝ) (A : ℝ), RateKernel cR k A →
      ∀ u v : E3 → ℝ, Integrable u → MemLp u 2 → Integrable v → MemLp v 2 →
      Integrable (fun p : E3 × E3 => k p * (u p.1 * v p.2)) ∧
      |∫ p : E3 × E3, k p * (u p.1 * v p.2)| ≤ C * A * (halfNorm lam u + halfNorm lam v))
    {k : E3 × E3 → ℝ} (hk : RateKernel cR k A) {F G : E3 → ℝ} (hF : CapFn x₀ d r η F)
    (hG : CapFn x₀ d r η G) (hh : 0 < h) (hρ₁ : 0 < ρ₁) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) :
    |∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * ∫ y, Real.exp (capDepth x₀ d r η y / h) *
      G y * k (chart h ((1 + d) * r - η) (O (z + d • x₀)),
        chart h ((1 + d) * r - η) (O (y + d • x₀)))| ≤
      h ^ 4 * (C * A * (capHalfNorm lam O x₀ d ((1 + d) * r - η) h F +
        capHalfNorm lam O x₀ d ((1 + d) * r - η) h G)) := by
  set cc := (1 + d) * r - η
  obtain ⟨u1, u2⟩ := integrable_memLp_scaled (c := cc) hF hh hρ₁ hx hd hlens
  obtain ⟨v1, v2⟩ := integrable_memLp_scaled (c := cc) hG hh hρ₁ hx hd hlens
  obtain ⟨hI, hB⟩ := hA1 k A hk _ _ u1 u2 v1 v2
  rw [integral_kernel_framed hh]
  have e := integral_kernel_scaled (c := cc) hh (framed_upper hF hh hρ₁ hx hd hlens)
    (framed_upper hG hh hρ₁ hx hd hlens) k
  have h4 : (h ^ 4) ≠ 0 := by positivity
  have e' : ∫ p, Real.exp (chart h cc p 2) * framed O x₀ d F p *
      ∫ p', Real.exp (chart h cc p' 2) * framed O x₀ d G p' * k (chart h cc p, chart h cc p') =
      h ^ 4 * ∫ p : E3 × E3, k p * (scaled h cc (framed O x₀ d F) p.1 *
        scaled h cc (framed O x₀ d G) p.2) := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [Measure.volume_eq_prod] at hI)]
    have e1 : ∀ ζ, ∫ ζ', k (ζ, ζ') * (scaled h cc (framed O x₀ d F) ζ *
        scaled h cc (framed O x₀ d G) ζ') = scaled h cc (framed O x₀ d F) ζ *
          ∫ ζ', k (ζ, ζ') * scaled h cc (framed O x₀ d G) ζ' := fun ζ => by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ζ' => by ring)
    simp only [e1, e]
    field_simp
  rw [e', abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

end Chart

/-! ## Entries of the normalized amplitude -/

section Entries

theorem RateKernel.add {c A₁ A₂ : ℝ} {k₁ k₂ : E3 × E3 → ℝ} (h₁ : RateKernel c k₁ A₁)
    (h₂ : RateKernel c k₂ A₂) : RateKernel c (fun p => k₁ p + k₂ p) (A₁ + A₂) := by
  refine ⟨add_nonneg h₁.A_nonneg h₂.A_nonneg, fun p hp => (h₁.smooth p hp).add (h₂.smooth p hp),
    fun p hp => ?_, fun p hp => ?_⟩
  · refine (abs_add_le _ _).trans ?_
    have := add_le_add (h₁.le p hp) (h₂.le p hp)
    linarith
  · have d₁ := (h₁.smooth p hp).differentiableAt one_ne_zero
    have d₂ := (h₂.smooth p hp).differentiableAt one_ne_zero
    rw [fderiv_fun_add d₁ d₂]
    refine (norm_add_le _ _).trans ?_
    have := add_le_add (h₁.le' p hp) (h₂.le' p hp)
    linarith

/-- The exact inverse exponential map of the flat metric. -/
theorem smallInvExp_sub (x₁ : E3) : SmallInvExp x₁ (fun p : E3 × E3 => p.2 - p.1) := by
  have e : (fun p : E3 × E3 => p.2 - p.1) =
      ⇑(ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3) := by
    funext p; rfl
  intro ε hε
  refine ⟨1, one_pos, fun p _ _ => ⟨?_, ?_, ?_⟩⟩
  · rw [e]; exact ContinuousLinearMap.contDiff _ |>.contDiffAt
  · simp only [sub_self, norm_zero]; positivity
  · rw [e, ContinuousLinearMap.fderiv, sub_self, norm_zero]; positivity

/-- The `(i, j)` entry of the normalized amplitude minus the identity, between two values. -/
noncomputable def gEnt (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (x₁ : E3) (ρJ : ℝ) (w : E3 → E3)
    (i j : Fin 3) (q : T3) : ℝ :=
  w q.1 i * (nAmpCut DΦ R x₁ ρJ q (EuclideanSpace.single j 1) i - if i = j then 1 else 0) *
    w q.2.1 j

theorem inner_map_sub_inner (M : E3 →L[ℝ] E3) (a b : E3) :
    ⟪a, M b⟫_ℝ - ⟪a, b⟫_ℝ =
      ∑ i, ∑ j, a i * (M (EuclideanSpace.single j 1) i - if i = j then 1 else 0) * b j := by
  have hb : b = ∑ j, b j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have h1 : ∀ i, M b i = ∑ j, M (EuclideanSpace.single j 1) i * b j := by
    intro i; conv_lhs => rw [hb]
    simp [map_sum, map_smul, mul_comm]
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1 i]
  simp only [RCLike.inner_apply, conj_trivial, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

end Entries

/-! ## The difference of the normalized forms, entry by entry -/

section Diff

variable {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρJ : ℝ} {w : E3 → E3} {m ρ : ℝ}

theorem integral_sum_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Fin 3 → Fin 3 → α → ℝ} (hF : ∀ i j, Integrable (F i j) μ) :
    ∫ x, ∑ i, ∑ j, F i j x ∂μ = ∑ i, ∑ j, ∫ x, F i j x ∂μ := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hF i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hF i j

theorem measurable_clm_apply {f : T3 → E3 →L[ℝ] E3} {g : T3 → E3} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun q => f q (g q) := by
  have hc : Continuous fun p : (E3 →L[ℝ] E3) × E3 => p.1 p.2 := continuous_fst.clm_apply
    continuous_snd
  exact hc.measurable2 hf hg

section
variable (hwm : Measurable w) (hwb : ∀ z, ‖w z‖ ≤ m) (hwr : ∀ z, ρ < ‖z‖ → w z = 0)
include hwm hwb hwr

theorem lineFn_flat : LineFn (fun q : T3 => ⟪w q.1, w q.2.1⟫_ℝ) (m * m) ρ := by
  refine ⟨?_, fun q => ?_, fun q hq => ?_⟩
  · exact (hwm.comp measurable_fst).inner (hwm.comp (measurable_fst.comp measurable_snd))
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hwb _) (hwb _) (norm_nonneg _)
      ((norm_nonneg _).trans (hwb 0)))
  · rcases hq with hq | hq <;> simp [hwr _ hq]

theorem lineFn_cut (hM : LaunchBlockSmooth DΦ R x₁ ρJ) {Cn : ℝ} (hCn0 : 0 ≤ Cn)
    (hCn : ∀ q, ‖nAmpCut DΦ R x₁ ρJ q‖ ≤ Cn) :
    LineFn (fun q : T3 => ⟪w q.1, nAmpCut DΦ R x₁ ρJ q (w q.2.1)⟫_ℝ) (m * (Cn * m)) ρ := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hwb 0)
  refine ⟨?_, fun q => ?_, fun q hq => ?_⟩
  · exact (hwm.comp measurable_fst).inner (measurable_clm_apply (measurable_nAmpCut hM)
      (hwm.comp (measurable_fst.comp measurable_snd)))
  · refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hwb _) ?_ (norm_nonneg _) hm0)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hCn _) (hwb _) (norm_nonneg _)
      hCn0)
  · rcases hq with hq | hq <;> simp [hwr _ hq]

theorem lineFn_gEnt (hM : LaunchBlockSmooth DΦ R x₁ ρJ) {Cn : ℝ} (hCn0 : 0 ≤ Cn)
    (hCn : ∀ q, ‖nAmpCut DΦ R x₁ ρJ q‖ ≤ Cn) (i j : Fin 3) :
    LineFn (gEnt DΦ R x₁ ρJ w i j) (m * (Cn + 1) * m) ρ := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hwb 0)
  have hc : ∀ z k, |w z k| ≤ m := fun z k => by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ _).trans (hwb z)
  refine ⟨?_, fun q => ?_, fun q hq => ?_⟩
  · have h1 : Measurable fun q : T3 => nAmpCut DΦ R x₁ ρJ q (EuclideanSpace.single j 1) :=
      measurable_clm_apply (measurable_nAmpCut hM) measurable_const
    have h2 : Measurable fun q : T3 => nAmpCut DΦ R x₁ ρJ q (EuclideanSpace.single j 1) i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp h1
    have h3 : ∀ k, Measurable fun z : E3 => w z k := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hwm
    exact (((h3 i).comp measurable_fst).mul (h2.sub_const _)).mul
      ((h3 j).comp (measurable_fst.comp measurable_snd))
  · have hM' : |nAmpCut DΦ R x₁ ρJ q (EuclideanSpace.single j 1) i -
        (if i = j then 1 else 0)| ≤ Cn + 1 := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [← Real.norm_eq_abs]
        refine (PiLp.norm_apply_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
        simpa using hCn q
      · split_ifs <;> simp
    rw [gEnt, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hc _ _) hM' (abs_nonneg _) hm0) (hc _ _) (abs_nonneg _)
      (by positivity)
  · rcases hq with hq | hq <;> simp [gEnt, hwr _ hq]

end

theorem exists_bound_capExp (x₀ : E3) (d r η h ρ : ℝ) :
    ∃ CE, ∀ z : E3, ‖z‖ ≤ ρ → |Real.exp (2 * capDepth x₀ d r η z / h)| ≤ CE := by
  have hc : Continuous fun z : E3 => Real.exp (2 * capDepth x₀ d r η z / h) := by
    unfold capDepth; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) ρ).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun z hz => by simpa using hC z (by simpa using hz)⟩

/-- **The difference of the normalized forms, entry by entry.** -/
theorem nVecCapForm_sub_eq (hM : LaunchBlockSmooth DΦ R x₁ ρJ) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) (hws : ∀ z, w z ≠ 0 → z ∈ closedBall x₁ ρJ)
    (hwr : ∀ z, ρ < ‖z‖ → w z = 0) (hρ : 0 ≤ ρ) {W : ℝ → E3 → Dir → ℝ} {B : ℝ} (h : ℝ)
    (hWm : Measurable fun p : E3 × Dir => W h p.1 p.2) (hWb : ∀ z ω, |W h z ω| ≤ B) (hB : 0 ≤ B)
    (d r η : ℝ) :
    nVecCapForm DΦ R x₁ d r η W h w - nVecCapForm flatWeight R x₁ d r η W h w =
      ∑ i, ∑ j, ∫ z, Real.exp (2 * capDepth x₁ d r η z / h) * ∫ ω : Dir, W h z ω *
        (∫ t : ℝ, gEnt DΦ R x₁ ρJ w i j (z, z + t • (ω : E3), ω))
          ∂(volume : Measure E3).toSphere := by
  obtain ⟨Cn, hCn0, hCn⟩ := exists_norm_nAmpCut_le hM
  obtain ⟨CE, hCE⟩ := exists_bound_capExp x₁ d r η h ρ
  have hE : Measurable fun z : E3 => Real.exp (2 * capDepth x₁ d r η z / h) := by
    unfold capDepth; fun_prop
  have f1 := lineFn_cut hwm hwb hwr hM hCn0 hCn
  have f2 := lineFn_flat (ρ := ρ) hwm hwb hwr
  have fe := lineFn_gEnt hwm hwb hwr hM hCn0 hCn
  have k1 : ∀ z (ω : Dir), ⟪householderR ω (w z), Ring.inverse (velBlock DΦ R z ω)
      (wChord DΦ R w z ω)⟫_ℝ = ∫ t : ℝ, ⟪w z, nAmpCut DΦ R x₁ ρJ (z, z + t • (ω : E3), ω)
        (w (z + t • (ω : E3)))⟫_ℝ := fun z ω =>
    normalized_integrand_cut hM hwm hwb hws hwr z (norm_dir ω)
  have k2 : ∀ z (ω : Dir), ⟪householderR ω (w z), Ring.inverse (velBlock flatWeight R z ω)
      (wChord flatWeight R w z ω)⟫_ℝ = ∫ t : ℝ, ⟪w z, w (z + t • (ω : E3))⟫_ℝ := fun z ω =>
    flat_integrand_line hwm hwb hwr z (norm_dir ω)
  simp only [nVecCapForm, k1, k2]
  rw [← integral_sub (f1.integrable_z hρ hB hWm hWb hE hCE) (f2.integrable_z hρ hB hWm hWb hE hCE),
    ← integral_sum_sum fun i j => (fe i j).integrable_z hρ hB hWm hWb hE hCE]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← mul_sub, ← integral_sub (f1.integrable_ω hρ hWm hWb z) (f2.integrable_ω hρ hWm hWb z)]
  simp only [← Finset.mul_sum]
  rw [← integral_sum_sum fun i j => (fe i j).integrable_ω hρ hWm hWb z]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [← mul_sub, ← integral_sub (f1.integrable_t z ω (norm_dir ω))
      (f2.integrable_t z ω (norm_dir ω))]
  simp only [← Finset.mul_sum]
  rw [← integral_sum_sum fun i j => (fe i j).integrable_t z ω (norm_dir ω)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  exact inner_map_sub_inner _ _ _

end Diff

/-! ## One entry as a two-sheet kernel -/

section Sheet

variable {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρJ : ℝ} {w : E3 → E3} {m ρ : ℝ}

theorem abs_gaussCut_le {χ : ℝ → ℝ} (hχ : ∀ l, 0 ≤ χ l ∧ χ l ≤ 1) (l : ℝ) : |gaussCut χ l| ≤ 1 := by
  rw [gaussCut, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hχ l).1]
  have h1 : Real.exp (-l ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg l])
  nlinarith [(hχ l).1, (hχ l).2, Real.exp_pos (-l ^ 2)]

theorem gaussCut_neg {χ : ℝ → ℝ} (hχ : ∀ l, χ (-l) = χ l) (l : ℝ) :
    gaussCut χ (-l) = gaussCut χ l := by
  simp [gaussCut, hχ]

theorem measurable_capWeight {χ : ℝ → ℝ} (hχ : Continuous χ) (x₀ : E3) (d h : ℝ) :
    Measurable fun p : E3 × Dir => capWeight χ x₀ d h p.1 p.2 := by
  have : Continuous fun p : E3 × Dir => capWeight χ x₀ d h p.1 p.2 := by
    unfold capWeight gaussCut; fun_prop
  exact this.measurable

theorem slope_eq (x₁ : E3) (d h : ℝ) (z V : E3) :
    inner ℝ (z + d • x₁) (nrm V) / √h = ThinCapDefs3D.slope x₁ d h z V := by
  rw [ThinCapDefs3D.slope, nrm, real_inner_smul_right]
  by_cases hV : ‖V‖ = 0
  · simp [hV]
  · field_simp

/-- **One entry along all launches is a two-sheet kernel in the second point.** -/
theorem entry_dir_eq (hM : LaunchBlockSmooth DΦ R x₁ ρJ) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) (hwr : ∀ z, ρ < ‖z‖ → w z = 0) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχ1 : ∀ l, 0 ≤ χ l ∧ χ l ≤ 1) (d h : ℝ) (i j : Fin 3) (z : E3) :
    ∫ ω : Dir, capWeight χ x₁ d h z ω *
      (∫ t : ℝ, gEnt DΦ R x₁ ρJ w i j (z, z + t • (ω : E3), ω)) ∂(volume : Measure E3).toSphere =
    ∫ y, (gaussCut χ (ThinCapDefs3D.slope x₁ d h z (y - z)) *
        gEnt DΦ R x₁ ρJ w i j (z, y, nrm (y - z)) +
      gaussCut χ (-ThinCapDefs3D.slope x₁ d h z (y - z)) *
        gEnt DΦ R x₁ ρJ w i j (z, y, -nrm (y - z))) / ‖y - z‖ ^ 2 := by
  obtain ⟨Cn, hCn0, hCn⟩ := exists_norm_nAmpCut_le hM
  have fe := lineFn_gEnt hwm hwb hwr hM hCn0 hCn i j
  set W' : E3 → ℝ := fun u => gaussCut χ (inner ℝ (z + d • x₁) u / √h)
  set G : E3 → E3 → ℝ := fun ω v => gEnt DΦ R x₁ ρJ w i j (z, z + v, ω)
  have hW' : Measurable W' := by
    have : Continuous W' := by simp only [W', gaussCut]; fun_prop
    exact this.measurable
  have hG : Measurable fun p : E3 × E3 => G p.1 p.2 :=
    fe.1.comp (measurable_const.prodMk ((measurable_const.add measurable_snd).prodMk
      measurable_fst))
  have hT : ∀ ω v, ‖z‖ + ρ < ‖v‖ → G ω v = 0 := fun ω v hv => by
    refine fe.2.2 _ (Or.inr ?_)
    have := norm_sub_norm_le v (-z)
    rw [norm_neg, sub_neg_eq_add, add_comm v] at this
    change ρ < ‖z + v‖
    linarith
  have e := integral_dir_eq_kernel_gen (W := W') (G := G) hW' (fun _ => abs_gaussCut_le hχ1 _) hG
    (fun ω v => fe.2.1 _) hT
  have e1 : ∀ ω : Dir, capWeight χ x₁ d h z ω = W' ω := fun ω => rfl
  simp only [e1]
  refine e.trans ?_
  rw [← integral_sub_right_eq_self _ z]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [W', G, add_sub_cancel, ← slope_eq, inner_neg_right, neg_div]

/-- One sheet of the difference kernel, in the form `A4` reads it, for the sign `s` of the
direction. -/
noncomputable def sheetDiff (DΦ : E6 → ℝ → E6 →L[ℝ] E6) (R : ℝ) (χ : ℝ → ℝ) (x₁ : E3)
    (d ρ η h s : ℝ) (i j : Fin 3) (z y : E3) : ℝ :=
  h * Real.exp ((capDepth x₁ d ρ η z - capDepth x₁ d ρ η y) / h) *
    (sheetKer χ x₁ d h z (y - z) (dirAmp (nAmp DΦ R s i j) (if i = j then 1 else 0) (z, y)) -
      sheetKer χ x₁ d h z (y - z) (if i = j then 1 else 0))

theorem nAmpCut_eq {z y ω : E3} (hz : z ∈ closedBall x₁ ρJ) (hy : y ∈ closedBall x₁ ρJ)
    (hω : ‖ω‖ = 1) : nAmpCut DΦ R x₁ ρJ (z, y, ω) = nAmpMap DΦ R (z, y, ω) := by
  classical
  have hm : ((z, y, ω) : T3) ∈ launchK x₁ ρJ := ⟨hz, hy, mem_sphere_zero_iff_norm.2 hω⟩
  simp only [nAmpCut, piecewise_eq_of_mem _ _ _ hm]

/-- **The entry kernel at two points of the cap is the two sheets of `A4`.** -/
theorem entry_point_eq {χ : ℝ → ℝ} (hχe : ∀ l, χ (-l) = χ l) {d η h : ℝ} (hh : h ≠ 0)
    (i j : Fin 3) {z y : E3} (hz : z ∈ closedBall x₁ ρJ) (hy : y ∈ closedBall x₁ ρJ)
    (hzy : z ≠ y) :
    Real.exp (2 * capDepth x₁ d ρ η z / h) *
      ((gaussCut χ (ThinCapDefs3D.slope x₁ d h z (y - z)) *
          gEnt DΦ R x₁ ρJ w i j (z, y, nrm (y - z)) +
        gaussCut χ (-ThinCapDefs3D.slope x₁ d h z (y - z)) *
          gEnt DΦ R x₁ ρJ w i j (z, y, -nrm (y - z))) / ‖y - z‖ ^ 2) =
    h⁻¹ * (Real.exp (capDepth x₁ d ρ η z / h) * w z i) *
      ((Real.exp (capDepth x₁ d ρ η y / h) * w y j) *
        (sheetDiff DΦ R χ x₁ d ρ η h 1 i j z y + sheetDiff DΦ R χ x₁ d ρ η h (-1) i j z y)) := by
  have hV : y - z ≠ 0 := sub_ne_zero.2 hzy.symm
  have h1 : ‖nrm (y - z)‖ = 1 := norm_nrm hV
  have h2 : ‖-nrm (y - z)‖ = 1 := by rw [norm_neg, h1]
  have hE : Real.exp (2 * capDepth x₁ d ρ η z / h) = h⁻¹ * Real.exp (capDepth x₁ d ρ η z / h) *
      Real.exp (capDepth x₁ d ρ η y / h) *
        (h * Real.exp ((capDepth x₁ d ρ η z - capDepth x₁ d ρ η y) / h)) := by
    have : h⁻¹ * h = 1 := inv_mul_cancel₀ hh
    rw [show h⁻¹ * Real.exp (capDepth x₁ d ρ η z / h) * Real.exp (capDepth x₁ d ρ η y / h) *
        (h * Real.exp ((capDepth x₁ d ρ η z - capDepth x₁ d ρ η y) / h)) =
        (h⁻¹ * h) * (Real.exp (capDepth x₁ d ρ η z / h + capDepth x₁ d ρ η y / h +
          (capDepth x₁ d ρ η z - capDepth x₁ d ρ η y) / h)) by
      rw [Real.exp_add, Real.exp_add]; ring, this, one_mul]
    congr 1; ring
  rw [hE]
  simp only [sheetDiff, sheetKer, gEnt, dirAmp, hzy, ite_false, nAmp, one_smul, neg_one_smul,
    nAmpCut_eq hz hy h1, nAmpCut_eq hz hy h2, gaussCut_neg hχe]
  rw [div_eq_mul_inv]
  ring

/-- **One entry of the difference as a two-point kernel form.** Wherever both points lie on the
cap and differ, `k` at the chart points is the sum of the two `A4` sheets. -/
theorem entry_form_eq (hM : LaunchBlockSmooth DΦ R x₁ ρJ) (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) {d η h : ℝ} (hw0 : ∀ z ∉ lensCap x₁ d ρ η, w z = 0)
    (hcap : lensCap x₁ d ρ η ⊆ closedBall x₁ ρJ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχ1 : ∀ l, 0 ≤ χ l ∧ χ l ≤ 1) (hχe : ∀ l, χ (-l) = χ l) (hh : h ≠ 0) {O : E3 ≃ₗᵢ[ℝ] E3}
    (i j : Fin 3) {k : E3 × E3 → ℝ}
    (hk : ∀ z ∈ lensCap x₁ d ρ η, ∀ y ∈ lensCap x₁ d ρ η, z ≠ y →
      sheetDiff DΦ R χ x₁ d ρ η h 1 i j z y + sheetDiff DΦ R χ x₁ d ρ η h (-1) i j z y =
        k (chart h ((1 + d) * ρ - η) (O (z + d • x₁)), chart h ((1 + d) * ρ - η) (O (y + d • x₁))))
    : ∫ z, Real.exp (2 * capDepth x₁ d ρ η z / h) * ∫ ω : Dir, capWeight χ x₁ d h z ω *
        (∫ t : ℝ, gEnt DΦ R x₁ ρJ w i j (z, z + t • (ω : E3), ω))
          ∂(volume : Measure E3).toSphere =
      h⁻¹ * ∫ z, Real.exp (capDepth x₁ d ρ η z / h) * w z i * ∫ y,
        Real.exp (capDepth x₁ d ρ η y / h) * w y j *
          k (chart h ((1 + d) * ρ - η) (O (z + d • x₁)),
            chart h ((1 + d) * ρ - η) (O (y + d • x₁))) := by
  have hwr : ∀ z, ρ < ‖z‖ → w z = 0 := fun z hz => hw0 z fun hc => absurd hc.1 (not_le.2 hz)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [entry_dir_eq hM hwm hwb hwr hχ hχ1 d h i j z]
  by_cases hz : z ∈ lensCap x₁ d ρ η
  swap
  · simp [gEnt, hw0 z hz]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have hne : ∀ᵐ y ∂(volume : Measure E3), y ≠ z := by
    have h0 : ({z}ᶜ : Set E3) ∈ ae (volume : Measure E3) :=
      compl_mem_ae_iff.2 (measure_singleton z)
    exact Filter.mem_of_superset h0 fun y hy => by simpa using hy
  refine integral_congr_ae (hne.mono fun y hyz => ?_)
  beta_reduce
  by_cases hy : y ∈ lensCap x₁ d ρ η
  · rw [entry_point_eq hχe hh i j (hcap hz) (hcap hy) (Ne.symm hyz), hk z hz y hy (Ne.symm hyz)]
    ring
  · simp [gEnt, hw0 y hy]

end Sheet

/-! ## The normalized weight error on thin caps -/

section Main

theorem AmpBounds.mono {x₁ : E3} {ρ C C' a : ℝ} {J : E3 × E3 → ℝ} (hJ : AmpBounds x₁ ρ C a J)
    (hC : C ≤ C') : AmpBounds x₁ ρ C' a J :=
  ⟨hJ.smooth, fun p h1 h2 => (hJ.sub_le p h1 h2).trans
    (mul_le_mul_of_nonneg_right hC (norm_nonneg _)),
    fun p h1 h2 h3 => (hJ.deriv_le p h1 h2 h3).trans hC⟩

theorem le_sum_sum {f : Fin 3 → Fin 3 → ℝ} (hf : ∀ i j, 0 ≤ f i j) (i j : Fin 3) :
    f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => hf i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ i))

theorem capFn_comp {x₁ : E3} {d ρ η m : ℝ} {w : E3 → E3} (hwm : Measurable w)
    (hwb : ∀ z, ‖w z‖ ≤ m) (hw0 : ∀ z ∉ lensCap x₁ d ρ η, w z = 0) (i : Fin 3) :
    CapFn x₁ d ρ η (fun z => w z i) :=
  ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hwm,
    ⟨m, fun z => by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ _).trans (hwb z)⟩,
    fun z hz => by simp [hw0 z hz]⟩

/-- **J2c: the normalized conformal weight error is small against the half norm.** Under the
thin-cap `A4` and the launch smoothness `LaunchBlockSmooth` (which holds for #1579's flow when
`f ∈ C⁴` and `R > r`), for every `A > 0` there is a cap radius below which, for all small `h`, the
difference of the normalized vector cap forms is at most `A h³ ∑ᵢ N_h(wᵢ)`. -/
theorem normalized_error_le (hA4 : A4Statement) {lam : ℝ} (hlam : 0 < lam)
    {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3} {ρ ρJ d S : ℝ} {O : E3 ≃ₗᵢ[ℝ] E3}
    {χ : ℝ → ℝ} (hM : LaunchBlockSmooth DΦ R x₁ ρJ) (hρJ : 0 < ρJ) (hρ : 0 < ρ) (hx : ‖x₁‖ = ρ)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hO : O x₁ = ρ • EuclideanSpace.single 2 1)
    (hχ : SlopeCut χ S) :
    ∀ A > 0, ∃ ρ₀ > 0, ∀ η : ℝ, 0 < η → lensCap x₁ d ρ η ⊆ ball x₁ ρ₀ →
      ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ ρ₁ > 0, (∀ z ∈ lensCap x₁ d ρ η, ρ₁ ≤ O (z + d • x₁) 2) →
        ∀ (w : E3 → E3) (m : ℝ), Measurable w → (∀ z, ‖w z‖ ≤ m) →
          (∀ z ∉ lensCap x₁ d ρ η, w z = 0) →
          |(h ^ 3)⁻¹ * (nVecCapForm DΦ R x₁ d ρ η (fun h => capWeight χ x₁ d h) h w -
              nVecCapForm flatWeight R x₁ d ρ η (fun h => capWeight χ x₁ d h) h w)| ≤
            A * ∑ i, capHalfNorm lam O x₁ d ((1 + d) * ρ - η) h (fun z => w z i) := by
  obtain ⟨c, hc, H⟩ := hA4
  obtain ⟨C, hC, hA1⟩ := a1 lam c hlam hc
  have hp := fun i j => nAmp_ampBounds hM (s := 1) (by norm_num) i j
  have hn := fun i j => nAmp_ampBounds hM (s := -1) (by norm_num) i j
  choose Cp hCp0 hCp using hp
  choose Cn hCn0 hCn using hn
  set CJ := ∑ i, ∑ j, (Cp i j + Cn i j)
  have hCJ0 : 0 ≤ CJ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    add_nonneg (hCp0 i j) (hCn0 i j)
  have hCpJ : ∀ i j, Cp i j ≤ CJ := fun i j =>
    (le_add_of_nonneg_right (hCn0 i j)).trans
      (le_sum_sum (fun i j => add_nonneg (hCp0 i j) (hCn0 i j)) i j)
  have hCnJ : ∀ i j, Cn i j ≤ CJ := fun i j =>
    (le_add_of_nonneg_left (hCp0 i j)).trans
      (le_sum_sum (fun i j => add_nonneg (hCp0 i j) (hCn0 i j)) i j)
  intro A hA
  set A' := A / (12 * C)
  have hA' : 0 < A' := by positivity
  have hψ := smallInvExp_sub x₁
  obtain ⟨ρ₁', hρ₁', H1⟩ := H ρ d S 1 ρJ CJ x₁ O χ _ hρ hx hd0 hd1 hO hχ hψ hρJ hCJ0 A' hA'
  obtain ⟨ρ₀', hρ₀', H0⟩ := H ρ d S 0 ρJ CJ x₁ O χ _ hρ hx hd0 hd1 hO hχ hψ hρJ hCJ0 A' hA'
  refine ⟨min (min ρ₁' ρ₀') ρJ, by positivity, fun η hη hcap => ?_⟩
  have c1 : lensCap x₁ d ρ η ⊆ ball x₁ ρ₁' :=
    hcap.trans (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
  have c0 : lensCap x₁ d ρ η ⊆ ball x₁ ρ₀' :=
    hcap.trans (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))
  have cJ : lensCap x₁ d ρ η ⊆ closedBall x₁ ρJ :=
    hcap.trans ((ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall)
  obtain ⟨h₁, hh₁, K1⟩ := H1 η hη c1
  obtain ⟨h₂, hh₂, K0⟩ := H0 η hη c0
  refine ⟨min h₁ h₂, by positivity, fun h hh ρ₁ hρ₁ hlens w m hwm hwb hw0 => ?_⟩
  have hh0 : 0 < h := hh.1
  have hI1 : h ∈ Ioo 0 h₁ := ⟨hh0, hh.2.trans_le (min_le_left _ _)⟩
  have hI0 : h ∈ Ioo 0 h₂ := ⟨hh0, hh.2.trans_le (min_le_right _ _)⟩
  -- the kernels of the two sheets, entry by entry
  have kern : ∀ (s : ℝ) (Cs : Fin 3 → Fin 3 → ℝ), (∀ i j, Cs i j ≤ CJ) →
      (∀ i j, AmpBounds x₁ ρJ (Cs i j) (if i = j then 1 else 0)
        (dirAmp (nAmp DΦ R s i j) (if i = j then 1 else 0))) → ∀ i j,
      ∃ k : E3 × E3 → ℝ, RateKernel c k A' ∧ ∀ z ∈ lensCap x₁ d ρ η, ∀ y ∈ lensCap x₁ d ρ η,
        z ≠ y → sheetDiff DΦ R χ x₁ d ρ η h s i j z y =
          k (chart h ((1 + d) * ρ - η) (O (z + d • x₁)),
            chart h ((1 + d) * ρ - η) (O (y + d • x₁))) := by
    intro s Cs hCs hJ i j
    have hab := AmpBounds.mono (hJ i j) (hCs i j)
    by_cases hij : i = j
    · simp only [hij, ite_true] at hab
      obtain ⟨k, hk, he⟩ := K1 h hI1 _ hab
      exact ⟨k, hk, fun z hz y hy hzy => by rw [← he z hz y hy hzy]; simp [sheetDiff, hij]⟩
    · simp only [hij, ite_false] at hab
      obtain ⟨k, hk, he⟩ := K0 h hI0 _ hab
      exact ⟨k, hk, fun z hz y hy hzy => by rw [← he z hz y hy hzy]; simp [sheetDiff, hij]⟩
  choose kp hkp hkpe using kern 1 Cp hCpJ hCp
  choose kn hkn hkne using kern (-1) Cn hCnJ hCn
  -- the difference, entry by entry
  have hws : ∀ z, w z ≠ 0 → z ∈ closedBall x₁ ρJ := fun z hz => by
    by_contra hc; exact hz (hw0 z fun hl => hc (cJ hl))
  have hwr : ∀ z, ρ < ‖z‖ → w z = 0 := fun z hz => hw0 z fun hc => absurd hc.1 (not_le.2 hz)
  have hχc : Continuous χ := hχ.smooth.continuous
  rw [nVecCapForm_sub_eq hM hwm hwb hws hwr hρ.le h (measurable_capWeight hχc x₁ d h)
    (fun _ _ => abs_gaussCut_le hχ.mem _) zero_le_one d ρ η]
  set N : Fin 3 → ℝ := fun i => capHalfNorm lam O x₁ d ((1 + d) * ρ - η) h (fun z => w z i)
  have hE : ∀ i j, |∫ z, Real.exp (2 * capDepth x₁ d ρ η z / h) * ∫ ω : Dir,
      capWeight χ x₁ d h z ω * (∫ t : ℝ, gEnt DΦ R x₁ ρJ w i j (z, z + t • (ω : E3), ω))
        ∂(volume : Measure E3).toSphere| ≤ h ^ 3 * (C * (A' + A') * (N i + N j)) := by
    intro i j
    rw [entry_form_eq (k := fun p => kp i j p + kn i j p) hM hwm hwb hw0 cJ hχc hχ.mem hχ.even
      hh0.ne' i j fun z hz y hy hzy => by rw [hkpe i j z hz y hy hzy, hkne i j z hz y hy hzy]]
    have hb := abs_kernel_cap_le hA1 (RateKernel.add (hkp i j) (hkn i j)) (capFn_comp hwm hwb hw0 i)
      (capFn_comp hwm hwb hw0 j) hh0 hρ₁ hx hd0.le hlens
    rw [abs_mul, abs_of_pos (inv_pos.2 hh0)]
    calc h⁻¹ * _ ≤ h⁻¹ * (h ^ 4 * (C * (A' + A') * (N i + N j))) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hh0.le)
      _ = _ := by field_simp
  have hN : ∀ i, 0 ≤ N i := fun i => capHalfNorm_nonneg _ _ _ _ _ _ _
  rw [abs_mul, abs_of_pos (by positivity)]
  calc (h ^ 3)⁻¹ * |∑ i, ∑ j, _| ≤ (h ^ 3)⁻¹ * ∑ i, ∑ j, h ^ 3 * (C * (A' + A') * (N i + N j)) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => hE i j))) (by positivity)
    _ = A * ∑ i, N i := by
        simp only [Fin.sum_univ_three, A']
        field_simp
        ring

/-- **Exits through a larger sphere do not graze.** For base points strictly inside `S_R` the exit
time is smooth in the base point and the direction, so `LaunchBlockSmooth` is to be read with
`R > r` (for instance `R = r + δ₀`). At `R = r` the gradient blows up near `S_r`. -/
theorem contDiffAt_exitTime {R : ℝ} {p : E3 × E3} (hp : ‖p.1‖ < R) :
    ContDiffAt ℝ ⊤ (fun q : E3 × E3 => exitTime R q.1 q.2) p := by
  have hR : 0 < R ^ 2 - ‖p.1‖ ^ 2 := by
    have := norm_nonneg p.1
    nlinarith
  have hpos : ⟪p.1, p.2⟫_ℝ ^ 2 + R ^ 2 - ‖p.1‖ ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg ⟪p.1, p.2⟫_ℝ]
  have hi : ContDiff ℝ ⊤ fun q : E3 × E3 => ⟪q.1, q.2⟫_ℝ := contDiff_fst.inner ℝ contDiff_snd
  have hn : ContDiff ℝ ⊤ fun q : E3 × E3 => ‖q.1‖ ^ 2 := contDiff_fst.norm_sq ℝ
  unfold exitTime
  exact hi.contDiffAt.neg.add ((((hi.pow 2).add contDiff_const).sub hn).contDiffAt.sqrt hpos)

end Main

end MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D
