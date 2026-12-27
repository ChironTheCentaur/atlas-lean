/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-!
# Joint Source-Contrast Tomography: Passive/Active Subtraction and Source Deconvolution (3D)

Medium with unknown contrast `η` and unknown interior source `f`:
`(Δ + k²(1 + η)) u = -f`, i.e. (with the outgoing Green's function `G_k`, `(Δ + k²) G_k = -δ`)
the volume-integral equation `u = u_inc + G_k(k² η u) + G_k f` on the scatterer `X`.

Two experiments are run in the same medium with the same source:
* **passive** (`u_inc = 0`): the field is radiated by `f` alone;
* **active** (`u_inc = u₀`, a plane wave): illumination plus the same source.

## Main results

1. **Abstract source-contrast system (`Section 1`).** On any `LippmannSchwingerSystem S`
   (`u = u₀ + G(η) u`, data `M(η) u`) we add a source potential `P : Src →L U` (`f ↦ G_k f`) and a
   source data map `Q : Src →L F` (direct far-field of `f`). Fields are defined through the
   resolvent `(1 - G η)⁻¹` (`Ring.inverse`), so the source-to-data map
   `sourceMap S P Q η : Src →L F` is a genuine bounded linear operator.
   - `activeField_eq`, `passiveField_eq` (+ uniqueness): both fields solve their volume-integral
     equations whenever `‖G‖ ‖η‖ < 1`.
   - `activeData_sub_passiveData`: **the unknown source cancels exactly**:
     active data minus passive data is the source-free nonlinear data `S.forwardMap η`.
   - `contrast_recovered_from_difference`: hence the closed-form Inverse Born Series of the
     difference recovers `η` exactly (for any `f`).
   - `passiveData_eq_iff_sub_mem_ker`: with `η` known, the passive data determine the source
     **exactly up to `ker (sourceMap S P Q η)`** (non-radiating sources), and nothing more;
     `source_recovered_of_leftInverse`: any left inverse of `sourceMap` returns `f`.
   - `norm_sourceMap_sub_le`: Lipschitz dependence of the source operator on the contrast.
   - `jointNoisyStability`: coupled noise `(δ_act, δ_pass) → (err_η, err_f)` for any left inverse
     of the source operator at the reconstructed contrast.
2. **Embedded sources (`Section 2`).** When the source is measured through the same channel as the
   contrast (`P f = G(c f) u₀`, `Q f = c K₁ f`, `c ≠ 0`; in the 3D system below this is the source
   density `f(y) = g(y) e^{i k ⟨y, θ⟩}` with `c = k⁻²`), the source operator is left-invertible
   in closed form inside the Inverse-Born regime: `sourceInv K c η` with
   `sourceInv K c η (sourceMap η f) = f` (`sourceInv_sourceMap`), so the kernel is trivial and
   `jointRecovery_embedded` recovers **both** `η` (Inverse Born Series of active − passive) and
   `f` (`sourceInv` at the reconstructed contrast) from the two data sets alone;
   `jointNoisyStability_embedded` makes the coupled noise bound fully explicit.
3. **Concrete 3D instance (`Section 3`).** On `helmholtz3DSystem`, the active and passive fields
   solve the literal volume-integral equations
   `u(x) = e^{ik⟨x,θ⟩} + k² ∫_X G_k(x-y) η(y) u(y) dy + ∫_X G_k(x-y) g(y) e^{ik⟨y,θ⟩} dy`
   (`helmholtz3D_activeField_ae`, `helmholtz3D_passiveField_ae`), and under the spatial-spectral
   contraction hypothesis of `helmholtz3D_closedForm_of_contraction` both unknowns are recovered
   (`helmholtz3D_jointRecovery`); `helmholtz3D_joint_witness` gives a non-vacuous instance
   (unit ball, nonzero contrast, arbitrary source).

## Scope and fidelity

* The data model is the one of `helmholtz3DSystem`: frequency-masked, demodulated `L²(ℝ³)` data
  (the far-field amplitudes on the Fourier side, `helmholtzNonlinearFarField_eq_fourier`), not
  single-frequency far-field patterns on `S²`. At a single frequency on `S²` non-radiating sources
  make `ker (sourceMap)` nontrivial; that case is covered by the abstract kernel statement only.
* In Section 3 the source is parametrized as `f = g · e^{ik⟨·,θ⟩}` with `g ∈ L²(X)`; this is a
  bijection of `L²(X)` (`|e^{ik⟨·,θ⟩}| = 1`), chosen so that the source enters the data through
  the same left-invertible channel `K₁` as the contrast.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D

open MeasureTheory Metric Set Filter
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open ContinuousLinearMap
open scoped ENNReal

/-! ### Section 1: Abstract source-contrast system -/

section Abstract

variable {𝕜 E U F Src : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup Src] [NormedSpace 𝕜 Src]

/-- Resolvent `(1 - G(η))⁻¹` of the Lippmann–Schwinger operator (`Ring.inverse`, which is `0`
when `1 - G(η)` is not invertible). -/
def resolvent (S : LippmannSchwingerSystem 𝕜 E U F) (η : E) : U →L[𝕜] U :=
  Ring.inverse (1 - S.G η)

/-- Active total field: incident wave `u₀` plus source potential `P f`, multiply scattered. -/
def activeField (S : LippmannSchwingerSystem 𝕜 E U F) (P : Src →L[𝕜] U) (η : E) (f : Src) : U :=
  resolvent S η (S.u₀ + P f)

/-- Passive total field (`u_inc = 0`): source potential `P f` alone, multiply scattered. -/
def passiveField (S : LippmannSchwingerSystem 𝕜 E U F) (P : Src →L[𝕜] U) (η : E) (f : Src) :
    U :=
  resolvent S η (P f)

/-- Active data: far-field of the induced sources `M(η) u_act` plus the direct source term. -/
def activeData (S : LippmannSchwingerSystem 𝕜 E U F) (P : Src →L[𝕜] U) (Q : Src →L[𝕜] F)
    (η : E) (f : Src) : F :=
  S.M η (activeField S P η f) + Q f

/-- Passive data: far-field of the induced sources `M(η) u_pass` plus the direct source term. -/
def passiveData (S : LippmannSchwingerSystem 𝕜 E U F) (P : Src →L[𝕜] U) (Q : Src →L[𝕜] F)
    (η : E) (f : Src) : F :=
  S.M η (passiveField S P η f) + Q f

/-- The (linear, bounded) source-to-passive-data operator at contrast `η`. -/
def sourceMap (S : LippmannSchwingerSystem 𝕜 E U F) (P : Src →L[𝕜] U) (Q : Src →L[𝕜] F)
    (η : E) : Src →L[𝕜] F :=
  (S.M η).comp ((resolvent S η).comp P) + Q

theorem sourceMap_apply (S : LippmannSchwingerSystem 𝕜 E U F) (P : Src →L[𝕜] U)
    (Q : Src →L[𝕜] F) (η : E) (f : Src) :
    sourceMap S P Q η f = passiveData S P Q η f := rfl

theorem norm_G_apply_lt (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) : ‖S.G η‖ < 1 :=
  (S.G.le_opNorm η).trans_lt hη

/-- Fixed-point property of the resolvent: `x = (1 - Gη)⁻¹ w` solves `x = w + G(η) x`. -/
theorem resolvent_eq [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) (w : U) :
    resolvent S η w = w + S.G η (resolvent S η w) := by
  have hunit : IsUnit (1 - S.G η) := by
    have h := (Units.oneSub (S.G η) (norm_G_apply_lt S hη)).isUnit
    rwa [Units.val_oneSub] at h
  have h := congrArg (fun T : U →L[𝕜] U => T w) (Ring.mul_inverse_cancel _ hunit)
  change resolvent S η w - S.G η (resolvent S η w) = w at h
  exact eq_add_of_sub_eq h

/-- The resolvent solution is the unique solution of `x = w + G(η) x`. -/
theorem resolvent_unique [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) {w x : U} (hx : x = w + S.G η x) :
    x = resolvent S η w := by
  have h2 := resolvent_eq S hη w
  have hdiff : x - resolvent S η w = S.G η (x - resolvent S η w) := by
    rw [map_sub]
    conv_lhs => rw [hx, h2]
    abel
  have hle : ‖x - resolvent S η w‖ ≤ (‖S.G‖ * ‖η‖) * ‖x - resolvent S η w‖ := by
    conv_lhs => rw [hdiff]
    exact ((S.G η).le_opNorm _).trans (by gcongr; exact S.G.le_opNorm η)
  have hzero : ‖x - resolvent S η w‖ = 0 := by nlinarith [norm_nonneg (x - resolvent S η w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- A priori bound `‖(1 - Gη)⁻¹ w‖ ≤ ‖w‖ / (1 - ‖G‖ ‖η‖)`. -/
theorem norm_resolvent_apply_le [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) (w : U) :
    ‖resolvent S η w‖ ≤ ‖w‖ / (1 - ‖S.G‖ * ‖η‖) := by
  rw [le_div_iff₀ (by linarith)]
  have h := resolvent_eq S hη w
  have hG : ‖S.G η (resolvent S η w)‖ ≤ ‖S.G‖ * ‖η‖ * ‖resolvent S η w‖ :=
    ((S.G η).le_opNorm _).trans (by gcongr; exact S.G.le_opNorm η)
  have hn : ‖resolvent S η w‖ ≤ ‖w‖ + ‖S.G‖ * ‖η‖ * ‖resolvent S η w‖ := by
    conv_lhs => rw [h]
    exact (norm_add_le _ _).trans (by linarith)
  nlinarith

/-- The resolvent applied to the incident wave is the Lippmann–Schwinger total field. -/
theorem resolvent_u₀ [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) : resolvent S η S.u₀ = S.totalField η :=
  S.lippmannSchwinger_unique hη (resolvent_eq S hη S.u₀)

/-- **Active field equation**: `u_act = u₀ + P f + G(η) u_act`, uniquely. -/
theorem activeField_eq [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F)
    (P : Src →L[𝕜] U) {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) (f : Src) :
    activeField S P η f = S.u₀ + P f + S.G η (activeField S P η f) ∧
      ∀ u : U, u = S.u₀ + P f + S.G η u → u = activeField S P η f :=
  ⟨resolvent_eq S hη _, fun _ hu => resolvent_unique S hη hu⟩

/-- **Passive field equation**: `u_pass = P f + G(η) u_pass`, uniquely. -/
theorem passiveField_eq [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F)
    (P : Src →L[𝕜] U) {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) (f : Src) :
    passiveField S P η f = P f + S.G η (passiveField S P η f) ∧
      ∀ u : U, u = P f + S.G η u → u = passiveField S P η f :=
  ⟨resolvent_eq S hη _, fun _ hu => resolvent_unique S hη hu⟩

/-- **Exact source cancellation**: active minus passive data is the source-free nonlinear
scattering data of the contrast alone, for every source `f`. -/
theorem activeData_sub_passiveData [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F)
    (P : Src →L[𝕜] U) (Q : Src →L[𝕜] F) {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) (f : Src) :
    activeData S P Q η f - passiveData S P Q η f = S.forwardMap η := by
  simp only [activeData, passiveData, activeField, passiveField, map_add]
  rw [forwardMap, ← resolvent_u₀ S hη]
  abel

/-- **Closed-form contrast recovery from the subtracted data**: inside the Inverse-Born regime,
the Inverse Born Series of `activeData - passiveData` converges to `η`, whatever the source. -/
theorem contrast_recovered_from_difference [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (P : Src →L[𝕜] U) (Q : Src →L[𝕜] F)
    (K : F →L[𝕜] E) (hleft : ∀ x : E, K (S.firstBorn x) = x) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2) (f : Src) :
    HasSum (S.invBornTerm K (activeData S P Q η f - passiveData S P Q η f)) η := by
  have h1 : ‖S.G‖ * ‖η‖ < 1 := by
    have := sharpDataRadius_le_one (by positivity : 0 ≤ ‖K‖ * ‖S.M‖ * ‖S.u₀‖)
    linarith
  rw [activeData_sub_passiveData S P Q h1 f]
  exact S.inverseBornSeries_recovers_of_contrast_bound K hleft hη

/-- **What the passive data determine**: with `η` known, two sources give the same passive data
iff they differ by an element of `ker (sourceMap S P Q η)` (a non-radiating source). -/
theorem passiveData_eq_iff_sub_mem_ker (S : LippmannSchwingerSystem 𝕜 E U F)
    (P : Src →L[𝕜] U) (Q : Src →L[𝕜] F) (η : E) (f g : Src) :
    passiveData S P Q η g = passiveData S P Q η f ↔ g - f ∈ (sourceMap S P Q η).ker := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
  rfl

/-- Any left inverse of the source operator recovers the source from the passive data. -/
theorem source_recovered_of_leftInverse (S : LippmannSchwingerSystem 𝕜 E U F)
    (P : Src →L[𝕜] U) (Q : Src →L[𝕜] F) (η : E) (L : F →L[𝕜] Src)
    (hL : ∀ g : Src, L (sourceMap S P Q η g) = g) (f : Src) :
    L (passiveData S P Q η f) = f :=
  hL f

/-- **Lipschitz dependence of the source operator on the contrast**:
`‖T_{η₁} f - T_{η₂} f‖ ≤ ‖M‖ ‖P f‖ ‖η₁ - η₂‖ / ((1 - ‖G‖‖η₁‖)(1 - ‖G‖‖η₂‖))`. -/
theorem norm_sourceMap_sub_le [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F)
    (P : Src →L[𝕜] U) (Q : Src →L[𝕜] F) {η₁ η₂ : E} (h₁ : ‖S.G‖ * ‖η₁‖ < 1)
    (h₂ : ‖S.G‖ * ‖η₂‖ < 1) (f : Src) :
    ‖sourceMap S P Q η₁ f - sourceMap S P Q η₂ f‖ ≤
      ‖S.M‖ * ‖P f‖ * ‖η₁ - η₂‖ / ((1 - ‖S.G‖ * ‖η₁‖) * (1 - ‖S.G‖ * ‖η₂‖)) := by
  set x₁ := resolvent S η₁ (P f)
  set x₂ := resolvent S η₂ (P f)
  set q₁ := ‖S.G‖ * ‖η₁‖
  set q₂ := ‖S.G‖ * ‖η₂‖
  have hq₁ : 0 < 1 - q₁ := by linarith
  have hq₂ : 0 < 1 - q₂ := by linarith
  have hx₁ : ‖x₁‖ ≤ ‖P f‖ / (1 - q₁) := norm_resolvent_apply_le S h₁ _
  have e₁ : x₁ = P f + S.G η₁ x₁ := resolvent_eq S h₁ (P f)
  have e₂ : x₂ = P f + S.G η₂ x₂ := resolvent_eq S h₂ (P f)
  -- x₁ - x₂ = G(η₁ - η₂) x₁ + G(η₂)(x₁ - x₂)
  have hdiff : x₁ - x₂ = S.G (η₁ - η₂) x₁ + S.G η₂ (x₁ - x₂) := by
    have : S.G (η₁ - η₂) x₁ = S.G η₁ x₁ - S.G η₂ x₁ := by
      rw [map_sub, sub_apply]
    rw [this, map_sub]
    conv_lhs => rw [e₁, e₂]
    abel
  have hGd : ‖S.G (η₁ - η₂) x₁‖ ≤ ‖S.G‖ * ‖η₁ - η₂‖ * ‖x₁‖ :=
    ((S.G (η₁ - η₂)).le_opNorm _).trans (by gcongr; exact S.G.le_opNorm _)
  have hG2 : ‖S.G η₂ (x₁ - x₂)‖ ≤ q₂ * ‖x₁ - x₂‖ :=
    ((S.G η₂).le_opNorm _).trans (by gcongr; exact S.G.le_opNorm _)
  have hxd : ‖x₁ - x₂‖ * (1 - q₂) ≤ ‖S.G‖ * ‖η₁ - η₂‖ * ‖x₁‖ := by
    have : ‖x₁ - x₂‖ ≤ ‖S.G‖ * ‖η₁ - η₂‖ * ‖x₁‖ + q₂ * ‖x₁ - x₂‖ := by
      conv_lhs => rw [hdiff]
      exact (norm_add_le _ _).trans (by linarith)
    nlinarith
  have hsplit : sourceMap S P Q η₁ f - sourceMap S P Q η₂ f =
      S.M (η₁ - η₂) x₁ + S.M η₂ (x₁ - x₂) := by
    simp only [sourceMap, add_apply, ContinuousLinearMap.comp_apply, map_sub,
      sub_apply]
    abel
  have hMd : ‖S.M (η₁ - η₂) x₁‖ ≤ ‖S.M‖ * ‖η₁ - η₂‖ * ‖x₁‖ :=
    ((S.M (η₁ - η₂)).le_opNorm _).trans (by gcongr; exact S.M.le_opNorm _)
  have hM2 : ‖S.M η₂ (x₁ - x₂)‖ ≤ ‖S.M‖ * ‖η₂‖ * ‖x₁ - x₂‖ :=
    ((S.M η₂).le_opNorm _).trans (by gcongr; exact S.M.le_opNorm _)
  have hd_nn : 0 ≤ ‖η₁ - η₂‖ := norm_nonneg _
  have hx1_nn : 0 ≤ ‖x₁‖ := norm_nonneg _
  have hM_nn : 0 ≤ ‖S.M‖ := norm_nonneg S.M
  have hη2_nn : 0 ≤ ‖η₂‖ := norm_nonneg _
  -- ‖x₁ - x₂‖ ≤ ‖G‖ ‖η₁-η₂‖ ‖x₁‖ / (1 - q₂)
  have hxd' : ‖x₁ - x₂‖ ≤ ‖S.G‖ * ‖η₁ - η₂‖ * ‖x₁‖ / (1 - q₂) := by
    rw [le_div_iff₀ hq₂]; exact hxd
  have htot : ‖sourceMap S P Q η₁ f - sourceMap S P Q η₂ f‖ ≤
      ‖S.M‖ * ‖η₁ - η₂‖ * ‖x₁‖ / (1 - q₂) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖S.M η₂ (x₁ - x₂)‖ ≤
        ‖S.M‖ * ‖η₂‖ * (‖S.G‖ * ‖η₁ - η₂‖ * ‖x₁‖ / (1 - q₂)) :=
      hM2.trans (by gcongr)
    have hid : ‖S.M‖ * ‖η₁ - η₂‖ * ‖x₁‖ +
        ‖S.M‖ * ‖η₂‖ * (‖S.G‖ * ‖η₁ - η₂‖ * ‖x₁‖ / (1 - q₂)) =
        ‖S.M‖ * ‖η₁ - η₂‖ * ‖x₁‖ / (1 - q₂) := by
      field_simp
      simp only [q₂]; ring
    linarith
  refine htot.trans ?_
  rw [div_le_div_iff₀ hq₂ (mul_pos hq₁ hq₂)]
  have : ‖x₁‖ * (1 - q₁) ≤ ‖P f‖ := by rwa [le_div_iff₀ hq₁] at hx₁
  have hc : 0 ≤ ‖S.M‖ * ‖η₁ - η₂‖ * (1 - q₂) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hc]

/-- **Coupled noise stability `(δ_act, δ_pass) → (err_η, err_f)`.**
Let `η̃ = invBornSum K (ψ_act - ψ_pass)` be the contrast reconstructed from noisy data with
`‖ψ_act - act‖ ≤ δ_act`, `‖ψ_pass - pass‖ ≤ δ_pass`, and `f̃ = L ψ_pass` for a left inverse `L` of
the source operator at the *reconstructed* contrast. Then, with the contraction constant `L_η < 1`
of `norm_invBornSum_sub_le`,
* `err_η = ‖η̃ - η‖ ≤ (1 - L_η)⁻¹ ‖K‖ (δ_act + δ_pass)`;
* `err_f = ‖f̃ - f‖ ≤ ‖L‖ (δ_pass + ‖M‖ ‖P f‖ err_η / ((1 - ‖G‖‖η̃‖)(1 - ‖G‖‖η‖)))`. -/
theorem jointNoisyStability [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (P : Src →L[𝕜] U) (Q : Src →L[𝕜] F)
    (K : F →L[𝕜] E) (hleft : ∀ x : E, K (S.firstBorn x) = x) {η : E} (f : Src)
    (hη : ‖S.G‖ * ‖η‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2)
    (hdata : ‖S.G‖ * ‖K (S.forwardMap η)‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖))
    {ψa ψp : F} {δa δp : ℝ} (ha : ‖ψa - activeData S P Q η f‖ ≤ δa)
    (hp : ‖ψp - passiveData S P Q η f‖ ≤ δp)
    (hψ : ‖S.G‖ * ‖K (ψa - ψp)‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖))
    (L : F →L[𝕜] Src)
    (hL : ∀ g : Src, L (sourceMap S P Q (S.invBornSum K (ψa - ψp)) g) = g) :
    let η' := S.invBornSum K (ψa - ψp)
    let R := max ‖η'‖ ‖S.invBornSum K (S.forwardMap η)‖
    let Lη := ‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
    Lη < 1 ∧ ‖η' - η‖ ≤ (1 - Lη)⁻¹ * (‖K‖ * (δa + δp)) ∧
      ‖L ψp - f‖ ≤ ‖L‖ * (δp + ‖S.M‖ * ‖P f‖ * ‖η' - η‖ /
        ((1 - ‖S.G‖ * ‖η'‖) * (1 - ‖S.G‖ * ‖η‖))) := by
  intro η' R Lη
  set r := ‖K‖ * ‖S.M‖ * ‖S.u₀‖
  have hr : 0 ≤ r := by positivity
  have hrad1 : sharpDataRadius r ≤ 1 := sharpDataRadius_le_one hr
  have h1 : ‖S.G‖ * ‖η‖ < 1 := by linarith
  have hexact : S.invBornSum K (S.forwardMap η) = η :=
    (S.inverseBornSeries_recovers_of_contrast_bound K hleft hη).tsum_eq
  obtain ⟨hLη, hstab⟩ := S.norm_invBornSum_sub_le K hψ hdata
  have hdiff : ‖(ψa - ψp) - S.forwardMap η‖ ≤ δa + δp := by
    rw [← activeData_sub_passiveData S P Q h1 f]
    have : (ψa - ψp) - (activeData S P Q η f - passiveData S P Q η f) =
        (ψa - activeData S P Q η f) - (ψp - passiveData S P Q η f) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have herrη : ‖η' - η‖ ≤ (1 - Lη)⁻¹ * (‖K‖ * (δa + δp)) := by
    have hK : ‖K ((ψa - ψp) - S.forwardMap η)‖ ≤ ‖K‖ * (δa + δp) :=
      (K.le_opNorm _).trans (by gcongr)
    have hpos : 0 ≤ (1 - Lη)⁻¹ := inv_nonneg.mpr (by linarith)
    have := hstab.trans (mul_le_mul_of_nonneg_left hK hpos)
    rw [show ‖η' - η‖ = ‖S.invBornSum K (ψa - ψp) - S.invBornSum K (S.forwardMap η)‖ by
      rw [hexact]]
    exact this
  refine ⟨hLη, herrη, ?_⟩
  -- the reconstruction stays inside the Lippmann–Schwinger ball
  obtain ⟨_, _, hcrit, _, _⟩ := S.invBorn_converges_and_fixedPoint K hψ
  have h1' : ‖S.G‖ * ‖η'‖ < 1 := hcrit.trans_le (sharpContrastRadius_le_one _)
  have hsplit : L ψp - f = L (ψp - passiveData S P Q η f) +
      L (sourceMap S P Q η f - sourceMap S P Q η' f) := by
    have hin : ψp - passiveData S P Q η f + (sourceMap S P Q η f - sourceMap S P Q η' f) =
        ψp - sourceMap S P Q η' f := by
      rw [sourceMap_apply]; abel
    rw [← map_add, hin, map_sub, hL f]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖L (ψp - passiveData S P Q η f)‖ ≤ ‖L‖ * δp := (L.le_opNorm _).trans (by gcongr)
  have hB : ‖L (sourceMap S P Q η f - sourceMap S P Q η' f)‖ ≤
      ‖L‖ * (‖S.M‖ * ‖P f‖ * ‖η' - η‖ / ((1 - ‖S.G‖ * ‖η'‖) * (1 - ‖S.G‖ * ‖η‖))) := by
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_sub_rev]
    exact norm_sourceMap_sub_le S P Q h1' h1 f
  linarith

end Abstract

/-! ### Section 2: Embedded sources and closed-form source deconvolution -/

section Embedded

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Embedded source potential `P f = c • G(f) u₀ = G(c f) u₀`. -/
def embP (S : LippmannSchwingerSystem 𝕜 E U F) (c : 𝕜) : E →L[𝕜] U :=
  c • S.G.flip S.u₀

/-- Embedded direct source data `Q f = c • K₁ f = c • M(f) u₀`. -/
def embQ (S : LippmannSchwingerSystem 𝕜 E U F) (c : 𝕜) : E →L[𝕜] F :=
  c • S.firstBorn

/-- Source multiple-scattering perturbation `N_η f = K (M(η) ((1 - Gη)⁻¹ (G(f) u₀)))`. -/
def sourcePert (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) (η : E) : E →L[𝕜] E :=
  K.comp ((S.M η).comp ((resolvent S η).comp (S.G.flip S.u₀)))

/-- Closed-form source deconvolution operator `c⁻¹ (1 + N_η)⁻¹ K`. -/
def sourceInv (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) (c : 𝕜) (η : E) :
    F →L[𝕜] E :=
  c⁻¹ • (Ring.inverse (1 + sourcePert S K η)).comp K

theorem K_sourceMap_embedded (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) (c : 𝕜) (η f : E) :
    K (sourceMap S (embP S c) (embQ S c) η f) = c • (f + sourcePert S K η f) := by
  simp only [sourceMap, embP, embQ, sourcePert, add_apply,
    ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.flip_apply, map_smul, map_add, hleft]
  rw [smul_add, add_comm]

theorem isUnit_one_add_of_norm_lt_one [CompleteSpace E] {N : E →L[𝕜] E} (hN : ‖N‖ < 1) :
    IsUnit (1 + N) := by
  have h := (Units.oneSub (-N) (by rwa [norm_neg])).isUnit
  rwa [Units.val_oneSub, sub_neg_eq_add] at h

/-- **Exact closed-form source deconvolution**: if `c ≠ 0` and `‖N_η‖ < 1`, then
`sourceInv K c η` is a left inverse of the embedded source operator (so its kernel is trivial). -/
theorem sourceInv_sourceMap [CompleteSpace E] (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) (hleft : ∀ x : E, K (S.firstBorn x) = x) {c : 𝕜} (hc : c ≠ 0) {η : E}
    (hN : ‖sourcePert S K η‖ < 1) (f : E) :
    sourceInv S K c η (sourceMap S (embP S c) (embQ S c) η f) = f := by
  have hu := isUnit_one_add_of_norm_lt_one hN
  have h := congrArg (fun T : E →L[𝕜] E => T f) (Ring.inverse_mul_cancel _ hu)
  simp only [mul_apply_eq_comp, one_apply_eq_self, add_apply] at h
  simp only [sourceInv, smul_apply, ContinuousLinearMap.comp_apply,
    K_sourceMap_embedded S K hleft c η f, map_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Operator-norm bound `‖N_η‖ ≤ ‖K‖ ‖M‖ ‖η‖ ‖G‖ ‖u₀‖ / (1 - ‖G‖ ‖η‖)`. -/
theorem norm_sourcePert_le [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) :
    ‖sourcePert S K η‖ ≤ ‖K‖ * ‖S.M‖ * ‖η‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖) := by
  have hq : 0 < 1 - ‖S.G‖ * ‖η‖ := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  simp only [sourcePert, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  have hGf : ‖S.G f S.u₀‖ ≤ ‖S.G‖ * ‖f‖ * ‖S.u₀‖ :=
    ((S.G f).le_opNorm _).trans (by gcongr; exact S.G.le_opNorm f)
  have hR := norm_resolvent_apply_le S hη (S.G f S.u₀)
  have hM : ‖S.M η (resolvent S η (S.G f S.u₀))‖ ≤
      ‖S.M‖ * ‖η‖ * ‖resolvent S η (S.G f S.u₀)‖ :=
    ((S.M η).le_opNorm _).trans (by gcongr; exact S.M.le_opNorm η)
  calc ‖K (S.M η (resolvent S η (S.G f S.u₀)))‖
      ≤ ‖K‖ * ‖S.M η (resolvent S η (S.G f S.u₀))‖ := K.le_opNorm _
    _ ≤ ‖K‖ * (‖S.M‖ * ‖η‖ * (‖S.G‖ * ‖f‖ * ‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖))) := by
        gcongr
        exact hM.trans (by gcongr; exact hR.trans (by gcongr))
    _ = ‖K‖ * ‖S.M‖ * ‖η‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖) * ‖f‖ := by
        field_simp

/-- Scalar fact behind the Inverse-Born regime: `q < sharpDataRadius r / 2` forces
`r q < 1 - q`. -/
theorem mul_lt_one_sub_of_lt_sharpDataRadius {r q : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q)
    (h : q < sharpDataRadius r / 2) : r * q < 1 - q := by
  have hx_inv : (1 + 2 * r) * sharpDataRadius r ≤ 1 := by
    rw [sharpDataRadius]
    have h1 : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
    have hprod : (Real.sqrt (1 + r) - Real.sqrt r) * (Real.sqrt (1 + r) + Real.sqrt r) = 1 := by
      nlinarith
    have hsq : (Real.sqrt (1 + r) - Real.sqrt r) ^ 2 *
        (Real.sqrt (1 + r) + Real.sqrt r) ^ 2 = 1 := by
      linear_combination (Real.sqrt (1 + r) - Real.sqrt r) *
        (Real.sqrt (1 + r) + Real.sqrt r) * hprod + hprod
    have hge : 1 + 2 * r ≤ (Real.sqrt (1 + r) + Real.sqrt r) ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (1 + r) * Real.sqrt r :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hnn_sq : 0 ≤ (Real.sqrt (1 + r) - Real.sqrt r) ^ 2 := sq_nonneg _
    nlinarith
  have hpos := sharpDataRadius_pos hr
  nlinarith

/-- Inside the Inverse-Born contrast regime the source perturbation is a strict contraction. -/
theorem norm_sourcePert_lt_one [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2) :
    ‖sourcePert S K η‖ < 1 := by
  have hr : 0 ≤ ‖K‖ * ‖S.M‖ * ‖S.u₀‖ := by positivity
  have hrq := mul_lt_one_sub_of_lt_sharpDataRadius hr (by positivity) hη
  have h1 : ‖S.G‖ * ‖η‖ < 1 := by linarith [mul_nonneg hr (by positivity : 0 ≤ ‖S.G‖ * ‖η‖)]
  have hq : 0 < 1 - ‖S.G‖ * ‖η‖ := by linarith
  refine (norm_sourcePert_le S K h1).trans_lt ?_
  rw [div_lt_one hq]
  linarith [hrq]

/-- Norm bound for the source deconvolution operator:
`‖sourceInv K c η‖ ≤ ‖c‖⁻¹ ‖K‖ / (1 - ‖N_η‖)`. -/
theorem norm_sourceInv_le [CompleteSpace E] (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) (c : 𝕜) {η : E} (hN : ‖sourcePert S K η‖ < 1) :
    ‖sourceInv S K c η‖ ≤ ‖c‖⁻¹ * ‖K‖ / (1 - ‖sourcePert S K η‖) := by
  have hd : 0 < 1 - ‖sourcePert S K η‖ := by linarith
  have hu := isUnit_one_add_of_norm_lt_one hN
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  set y := Ring.inverse (1 + sourcePert S K η) (K z)
  have hy : y + sourcePert S K η y = K z := by
    have h := congrArg (fun T : E →L[𝕜] E => T (K z)) (Ring.mul_inverse_cancel _ hu)
    simpa only [mul_apply_eq_comp, comp_apply, one_apply_eq_self,
      add_apply] using h
  have hyb : ‖y‖ ≤ ‖K‖ * ‖z‖ / (1 - ‖sourcePert S K η‖) := by
    rw [le_div_iff₀ hd]
    have h1 : ‖y‖ ≤ ‖K z‖ + ‖sourcePert S K η‖ * ‖y‖ := by
      have h0 := norm_sub_le (K z) (sourcePert S K η y)
      rw [show K z - sourcePert S K η y = y by rw [← hy]; abel] at h0
      exact h0.trans (by gcongr; exact (sourcePert S K η).le_opNorm y)
    nlinarith [K.le_opNorm z]
  change ‖c⁻¹ • y‖ ≤ _
  rw [norm_smul, norm_inv]
  calc ‖c‖⁻¹ * ‖y‖ ≤ ‖c‖⁻¹ * (‖K‖ * ‖z‖ / (1 - ‖sourcePert S K η‖)) := by gcongr
    _ = ‖c‖⁻¹ * ‖K‖ / (1 - ‖sourcePert S K η‖) * ‖z‖ := by ring

/-- **Joint closed-form recovery of contrast and embedded source from two experiments.**
Inside the Inverse-Born regime, with `η̂ := invBornSum K (act - pass)`:
the series converges to `η`, `η̂ = η`, and `sourceInv K c η̂ pass = f`. Both reconstructions use
only the two data sets `act`, `pass` (and the known operators `K`, `c`). -/
theorem jointRecovery_embedded [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {c : 𝕜} (hc : c ≠ 0) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2) (f : E) :
    let act := activeData S (embP S c) (embQ S c) η f
    let pass := passiveData S (embP S c) (embQ S c) η f
    HasSum (S.invBornTerm K (act - pass)) η ∧ S.invBornSum K (act - pass) = η ∧
      sourceInv S K c (S.invBornSum K (act - pass)) pass = f := by
  intro act pass
  have hsum := contrast_recovered_from_difference S (embP S c) (embQ S c) K hleft hη f
  have heq : S.invBornSum K (act - pass) = η := hsum.tsum_eq
  refine ⟨hsum, heq, ?_⟩
  rw [heq]
  exact sourceInv_sourceMap S K hleft hc (norm_sourcePert_lt_one S K hη) f

/-- **Coupled noise stability for embedded sources, fully explicit.** With the noisy
reconstructions `η̃ = invBornSum K (ψ_act - ψ_pass)` and `f̃ = sourceInv K c η̃ ψ_pass`, and
`‖N_η̃‖ < 1` (checkable from `η̃` alone):
* `‖η̃ - η‖ ≤ (1 - L_η)⁻¹ ‖K‖ (δ_act + δ_pass)`;
* `‖f̃ - f‖ ≤ ‖c‖⁻¹ ‖K‖ / (1 - ‖N_η̃‖) ·
    (δ_pass + ‖M‖ ‖P f‖ ‖η̃ - η‖ / ((1 - ‖G‖‖η̃‖)(1 - ‖G‖‖η‖)))`, `P = embP S c`. -/
theorem jointNoisyStability_embedded [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {c : 𝕜} (hc : c ≠ 0) {η : E} (f : E)
    (hη : ‖S.G‖ * ‖η‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2)
    (hdata : ‖S.G‖ * ‖K (S.forwardMap η)‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖))
    {ψa ψp : F} {δa δp : ℝ}
    (ha : ‖ψa - activeData S (embP S c) (embQ S c) η f‖ ≤ δa)
    (hp : ‖ψp - passiveData S (embP S c) (embQ S c) η f‖ ≤ δp)
    (hψ : ‖S.G‖ * ‖K (ψa - ψp)‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖))
    (hN : ‖sourcePert S K (S.invBornSum K (ψa - ψp))‖ < 1) :
    let η' := S.invBornSum K (ψa - ψp)
    let R := max ‖η'‖ ‖S.invBornSum K (S.forwardMap η)‖
    let Lη := ‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) / (1 - ‖S.G‖ * R) ^ 2
    Lη < 1 ∧ ‖η' - η‖ ≤ (1 - Lη)⁻¹ * (‖K‖ * (δa + δp)) ∧
      ‖sourceInv S K c η' ψp - f‖ ≤ ‖c‖⁻¹ * ‖K‖ / (1 - ‖sourcePert S K η'‖) *
        (δp + ‖S.M‖ * ‖embP S c f‖ * ‖η' - η‖ /
          ((1 - ‖S.G‖ * ‖η'‖) * (1 - ‖S.G‖ * ‖η‖))) := by
  intro η' R Lη
  obtain ⟨h1, h2, h3⟩ := jointNoisyStability S (embP S c) (embQ S c) K hleft f hη hdata ha hp hψ
    (sourceInv S K c η') (sourceInv_sourceMap S K hleft hc hN)
  refine ⟨h1, h2, h3.trans ?_⟩
  have hnn : 0 ≤ δp + ‖S.M‖ * ‖embP S c f‖ * ‖η' - η‖ /
      ((1 - ‖S.G‖ * ‖η'‖) * (1 - ‖S.G‖ * ‖η‖)) := by
    have hδ : 0 ≤ δp := (norm_nonneg _).trans hp
    obtain ⟨_, _, hcrit, _, _⟩ := S.invBorn_converges_and_fixedPoint K hψ
    have h1' : ‖S.G‖ * ‖η'‖ < 1 := hcrit.trans_le (sharpContrastRadius_le_one _)
    have hr : 0 ≤ ‖K‖ * ‖S.M‖ * ‖S.u₀‖ := by positivity
    have h1η : ‖S.G‖ * ‖η‖ < 1 := by linarith [sharpDataRadius_le_one hr]
    have : 0 < (1 - ‖S.G‖ * ‖η'‖) * (1 - ‖S.G‖ * ‖η‖) :=
      mul_pos (by linarith) (by linarith)
    positivity
  exact mul_le_mul_of_nonneg_right (norm_sourceInv_le S K c hN) hnn

end Embedded

/-! ### Section 3: Concrete 3D outgoing Helmholtz instance -/

section Helmholtz3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

/-- Source scaling `c = k⁻²`: the source density enters `u = u₀ + G_k(k² η u) + G_k f` as
`G_k f = k² G_k(k⁻² f)`. -/
def sourceCoeff3D (k : ℝ) : ℂ := (((k ^ 2 : ℝ)) : ℂ)⁻¹

theorem sourceCoeff3D_ne_zero {k : ℝ} (hk : k ≠ 0) : sourceCoeff3D k ≠ 0 := by
  unfold sourceCoeff3D
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hk))

/-- Pointwise form of the embedded 3D source potential: a.e. on `X`,
`(P g)(x) = ∫_X G_k(x - y) g(y) e^{ik⟨y,θ⟩} dy` (source density `f = g e^{ik⟨·,θ⟩}`). -/
theorem helmholtz3D_embP_ae {k : ℝ} (hk : k ≠ 0) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (g : SupportedL2 X hX) :
    (embP (helmholtz3DSystem k θ hX hY hR hXsub) (sourceCoeff3D k) g : R3 → ℂ)
      =ᵐ[(volume : Measure R3).restrict X]
      fun x => ∫ y in X, helmholtzGreen3D k (x - y) * ((g : L2R 3) y * planeWaveFun k θ y) := by
  set S := helmholtz3DSystem k θ hX hY hR hXsub
  have happ : embP S (sourceCoeff3D k) g =
      sourceCoeff3D k • helmholtzVolumeOp k hX hR hXsub g (incidentPlaneWave k θ X) := by
    simp only [embP, smul_apply, ContinuousLinearMap.flip_apply]
    rw [show S.G g = helmholtzVolumeOp k hX hR hXsub g from helmholtzVolumeBilin_apply k hX hR
      hXsub g]
    rfl
  rw [happ]
  filter_upwards [Lp.coeFn_smul (sourceCoeff3D k)
      (helmholtzVolumeOp k hX hR hXsub g (incidentPlaneWave k θ X)),
    helmholtzVolumeOp_coeFn k hX hR hXsub g (incidentPlaneWave k θ X)] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  unfold helmholtzVolumeRaw
  have hint : ∫ y in X, helmholtzGreen3D k (x - y) * ((g : L2R 3) y * incidentPlaneWave k θ X y) =
      ∫ y in X, helmholtzGreen3D k (x - y) * ((g : L2R 3) y * planeWaveFun k θ y) := by
    refine integral_congr_ae ?_
    filter_upwards [incidentPlaneWave_coeFn k θ X] with y hy
    rw [hy]
  rw [hint, ← mul_assoc]
  have hc : sourceCoeff3D k * (((k ^ 2 : ℝ)) : ℂ) = 1 := by
    unfold sourceCoeff3D
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hk))
  rw [hc, one_mul]

/-- **Active 3D field equation** for `(Δ + k²(1 + η)) u = -f`, `f = g e^{ik⟨·,θ⟩}`: a.e. on `X`,
`u(x) = e^{ik⟨x,θ⟩} + k² ∫_X G_k(x-y) η(y) u(y) dy + ∫_X G_k(x-y) f(y) dy`. -/
theorem helmholtz3D_activeField_ae {k : ℝ} (hk : k ≠ 0) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η g : SupportedL2 X hX)
    (hη : ‖(helmholtz3DSystem k θ hX hY hR hXsub).G‖ * ‖η‖ < 1) :
    ((activeField (helmholtz3DSystem k θ hX hY hR hXsub)
        (embP (helmholtz3DSystem k θ hX hY hR hXsub) (sourceCoeff3D k)) η g : LInfR3 X) : R3 → ℂ)
      =ᵐ[(volume : Measure R3).restrict X] fun x =>
        planeWaveFun k θ x +
        ((k ^ 2 : ℝ) : ℂ) * (∫ y in X, helmholtzGreen3D k (x - y) *
          ((η : L2R 3) y * (activeField (helmholtz3DSystem k θ hX hY hR hXsub)
            (embP (helmholtz3DSystem k θ hX hY hR hXsub) (sourceCoeff3D k)) η g : LInfR3 X) y)) +
        ∫ y in X, helmholtzGreen3D k (x - y) * ((g : L2R 3) y * planeWaveFun k θ y) := by
  set S := helmholtz3DSystem k θ hX hY hR hXsub
  set u := activeField S (embP S (sourceCoeff3D k)) η g
  have hE : u = S.u₀ + embP S (sourceCoeff3D k) g + S.G η u :=
    (activeField_eq S (embP S (sourceCoeff3D k)) hη g).1
  have hGapp : S.G η u = helmholtzVolumeOp k hX hR hXsub η u :=
    congrArg (fun L => L u) (helmholtzVolumeBilin_apply k hX hR hXsub η)
  have hE' : u = incidentPlaneWave k θ X + embP S (sourceCoeff3D k) g +
      helmholtzVolumeOp k hX hR hXsub η u := by
    rw [← hGapp]; exact hE
  have hux : ∀ x, (u : R3 → ℂ) x = ((incidentPlaneWave k θ X + embP S (sourceCoeff3D k) g +
      helmholtzVolumeOp k hX hR hXsub η u : LInfR3 X) : R3 → ℂ) x :=
    fun x => congrFun (congrArg (fun v : LInfR3 X => (v : R3 → ℂ)) hE') x
  filter_upwards [Lp.coeFn_add (incidentPlaneWave k θ X + embP S (sourceCoeff3D k) g)
      (helmholtzVolumeOp k hX hR hXsub η u),
    Lp.coeFn_add (incidentPlaneWave k θ X) (embP S (sourceCoeff3D k) g),
    incidentPlaneWave_coeFn k θ X, helmholtz3D_embP_ae hk θ hX hY hR hXsub g,
    helmholtzVolumeOp_coeFn k hX hR hXsub η u] with x h1 h2 h3 h4 h5
  rw [hux x, h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5]
  unfold helmholtzVolumeRaw
  ring

/-- **Passive 3D field equation** (`u_inc = 0`): a.e. on `X`,
`u(x) = k² ∫_X G_k(x-y) η(y) u(y) dy + ∫_X G_k(x-y) f(y) dy`. -/
theorem helmholtz3D_passiveField_ae {k : ℝ} (hk : k ≠ 0) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η g : SupportedL2 X hX)
    (hη : ‖(helmholtz3DSystem k θ hX hY hR hXsub).G‖ * ‖η‖ < 1) :
    ((passiveField (helmholtz3DSystem k θ hX hY hR hXsub)
        (embP (helmholtz3DSystem k θ hX hY hR hXsub) (sourceCoeff3D k)) η g : LInfR3 X) : R3 → ℂ)
      =ᵐ[(volume : Measure R3).restrict X] fun x =>
        ((k ^ 2 : ℝ) : ℂ) * (∫ y in X, helmholtzGreen3D k (x - y) *
          ((η : L2R 3) y * (passiveField (helmholtz3DSystem k θ hX hY hR hXsub)
            (embP (helmholtz3DSystem k θ hX hY hR hXsub) (sourceCoeff3D k)) η g : LInfR3 X) y)) +
        ∫ y in X, helmholtzGreen3D k (x - y) * ((g : L2R 3) y * planeWaveFun k θ y) := by
  set S := helmholtz3DSystem k θ hX hY hR hXsub
  set u := passiveField S (embP S (sourceCoeff3D k)) η g
  have hE : u = embP S (sourceCoeff3D k) g + S.G η u :=
    (passiveField_eq S (embP S (sourceCoeff3D k)) hη g).1
  have hGapp : S.G η u = helmholtzVolumeOp k hX hR hXsub η u :=
    congrArg (fun L => L u) (helmholtzVolumeBilin_apply k hX hR hXsub η)
  have hE' : u = embP S (sourceCoeff3D k) g + helmholtzVolumeOp k hX hR hXsub η u := by
    rw [← hGapp]; exact hE
  have hux : ∀ x, (u : R3 → ℂ) x = ((embP S (sourceCoeff3D k) g +
      helmholtzVolumeOp k hX hR hXsub η u : LInfR3 X) : R3 → ℂ) x :=
    fun x => congrFun (congrArg (fun v : LInfR3 X => (v : R3 → ℂ)) hE') x
  filter_upwards [Lp.coeFn_add (embP S (sourceCoeff3D k) g)
      (helmholtzVolumeOp k hX hR hXsub η u),
    helmholtz3D_embP_ae hk θ hX hY hR hXsub g,
    helmholtzVolumeOp_coeFn k hX hR hXsub η u] with x h1 h4 h5
  rw [hux x, h1, Pi.add_apply, h4, h5]
  unfold helmholtzVolumeRaw
  ring

/-- **3D joint source-contrast tomography.** Under the spatial-spectral contraction hypothesis
`‖P_X P_Y‖ ≤ α < 1` of `helmholtz3D_closedForm_of_contraction`, there is a closed-form left
inverse `K` of the first-Born map such that for every contrast `η` below the explicit physical
threshold and every source `g`: the Inverse Born Series of active − passive data recovers `η`,
and the source deconvolution at the reconstructed contrast recovers `g` exactly. -/
theorem helmholtz3D_jointRecovery {k : ℝ} (hk : k ≠ 0) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α : ℝ}
    (hnorm : ‖(spatialProj X hX).comp (spectralProj Y hY)‖ ≤ α) (hα : α < 1) :
    ∃ K : L2R 3 →L[ℂ] SupportedL2 X hX,
      ‖K‖ ≤ (1 - α)⁻¹ ∧
      (∀ η : SupportedL2 X hX, K ((helmholtz3DSystem k θ hX hY hR hXsub).firstBorn η) = η) ∧
      ∀ η g : SupportedL2 X hX,
        k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ < sharpDataRadius ((1 - α)⁻¹) / 2 →
        let S := helmholtz3DSystem k θ hX hY hR hXsub
        let c := sourceCoeff3D k
        let act := activeData S (embP S c) (embQ S c) η g
        let pass := passiveData S (embP S c) (embQ S c) η g
        HasSum (S.invBornTerm K (act - pass)) η ∧ S.invBornSum K (act - pass) = η ∧
          sourceInv S K c (S.invBornSum K (act - pass)) pass = g := by
  obtain ⟨K, hKn, hKl, -⟩ := helmholtz3D_closedForm_of_contraction k θ hX hY hR hXsub hnorm hα
  refine ⟨K, hKn, hKl, fun η g hη => ?_⟩
  set S := helmholtz3DSystem k θ hX hY hR hXsub
  have h1m_pos : 0 < 1 - α := sub_pos.mpr hα
  have hG_le : ‖S.G‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
    norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hM_le : ‖S.M‖ ≤ 1 := norm_helmholtzMaskedMeasBilin_le_one k θ hX hY
  have hu_le : ‖S.u₀‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
  have hr_le : ‖K‖ * ‖S.M‖ * ‖S.u₀‖ ≤ (1 - α)⁻¹ := by
    have hMu : ‖S.M‖ * ‖S.u₀‖ ≤ 1 := by
      calc ‖S.M‖ * ‖S.u₀‖ ≤ 1 * 1 :=
            mul_le_mul hM_le hu_le (norm_nonneg S.u₀) zero_le_one
        _ = 1 := one_mul 1
    calc ‖K‖ * ‖S.M‖ * ‖S.u₀‖ = ‖K‖ * (‖S.M‖ * ‖S.u₀‖) := by ring
      _ ≤ (1 - α)⁻¹ * 1 :=
          mul_le_mul hKn hMu (by positivity) (inv_nonneg.mpr h1m_pos.le)
      _ = (1 - α)⁻¹ := mul_one _
  have hrad_le : sharpDataRadius ((1 - α)⁻¹) ≤ sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) :=
    sharpDataRadius_anti (by positivity) hr_le
  have hGη : ‖S.G‖ * ‖η‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2 := by
    calc ‖S.G‖ * ‖η‖
        ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
          mul_le_mul_of_nonneg_right hG_le (norm_nonneg η)
      _ < sharpDataRadius ((1 - α)⁻¹) / 2 := hη
      _ ≤ sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2 :=
          div_le_div_of_nonneg_right hrad_le zero_le_two
  exact jointRecovery_embedded S K hKl (sourceCoeff3D_ne_zero hk) hGη g

/-- The empty frequency mask: `P_X P_∅ = 0`. -/
theorem norm_spatialProj_comp_spectralProj_empty (X : Set R3) (hX : MeasurableSet X) :
    ‖(spatialProj X hX).comp (spectralProj (∅ : Set R3) MeasurableSet.empty)‖ ≤ 0 := by
  have h0 : ∀ g : L2R 3, spatialProj (∅ : Set R3) MeasurableSet.empty g = 0 := fun g => by
    apply Lp.ext
    filter_upwards [spatialProj_coeFn (∅ : Set R3) MeasurableSet.empty g,
      Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x h1 h2
    rw [h1, h2]
    simp
  refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun f => ?_
  have : spectralProj (∅ : Set R3) MeasurableSet.empty f = 0 := by
    change fourierInvCLM 3 (spatialProj (∅ : Set R3) MeasurableSet.empty (fourierCLM 3 f)) = 0
    rw [h0, map_zero]
  rw [comp_apply, this, map_zero, norm_zero, zero_mul]

/-- The normalized indicator of the closed unit ball, as a nonzero element of `L²_X`. -/
theorem exists_ne_zero_supportedL2_unitBall :
    ∃ η₀ : SupportedL2 (Metric.closedBall (0 : R3) 1) measurableSet_closedBall, η₀ ≠ 0 := by
  set X : Set R3 := Metric.closedBall (0 : R3) 1
  have hX : MeasurableSet X := measurableSet_closedBall
  have hvol : volume X = ENNReal.ofReal (4 * Real.pi / 3 * 1 ^ 3) :=
    volume_closedBall_R3 0 zero_le_one
  have hfin : volume X ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  set f : L2R 3 := indicatorConstLp 2 hX hfin (1 : ℂ)
  have hmem : f ∈ SupportedL2 X hX := by
    rw [mem_supportedL2_iff]
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX f, indicatorConstLp_coeFn (p := 2) (hs := hX)
      (hμs := hfin) (c := (1 : ℂ))] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, h2, Set.indicator_of_notMem hx]
  refine ⟨⟨f, hmem⟩, fun h => ?_⟩
  have hf0 : f = 0 := congrArg Subtype.val h
  have hnorm : ‖f‖ = ‖(1 : ℂ)‖ * (volume : Measure R3).real X ^ (1 / (2 : ℝ≥0∞).toReal) :=
    norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top
  have hreal : 0 < (volume : Measure R3).real X := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
    positivity
  rw [hf0, norm_zero, norm_one, one_mul] at hnorm
  have := Real.rpow_pos_of_pos hreal (1 / (2 : ℝ≥0∞).toReal)
  linarith

/-- **Non-vacuity witness.** On the closed unit ball with no frequency mask, wavenumber `k = 1`
and illumination `θ = e₀`, there is a **nonzero** contrast `η` and a closed-form `K` such that
for **every** source `g` both `η` and `g` are recovered exactly from the active and passive
data. -/
theorem helmholtz3D_joint_witness :
    ∃ (η : SupportedL2 (Metric.closedBall (0 : R3) 1) measurableSet_closedBall)
      (K : L2R 3 →L[ℂ] SupportedL2 (Metric.closedBall (0 : R3) 1) measurableSet_closedBall),
      η ≠ 0 ∧ ∀ g : SupportedL2 (Metric.closedBall (0 : R3) 1) measurableSet_closedBall,
        let S := helmholtz3DSystem 1 (EuclideanSpace.single 0 1) measurableSet_closedBall
          MeasurableSet.empty one_pos subset_rfl
        let c := sourceCoeff3D 1
        let act := activeData S (embP S c) (embQ S c) η g
        let pass := passiveData S (embP S c) (embQ S c) η g
        HasSum (S.invBornTerm K (act - pass)) η ∧ S.invBornSum K (act - pass) = η ∧
          sourceInv S K c (S.invBornSum K (act - pass)) pass = g := by
  obtain ⟨η₀, hη₀⟩ := exists_ne_zero_supportedL2_unitBall
  obtain ⟨K, -, -, hrec⟩ := helmholtz3D_jointRecovery (k := 1) one_ne_zero
    (EuclideanSpace.single 0 1) measurableSet_closedBall MeasurableSet.empty one_pos subset_rfl
    (norm_spatialProj_comp_spectralProj_empty _ _) zero_lt_one
  have hs : 0 < sharpDataRadius ((1 - (0 : ℝ))⁻¹) := sharpDataRadius_pos (by norm_num)
  have hn : 0 < ‖η₀‖ := norm_pos_iff.mpr hη₀
  have ht : 0 < sharpDataRadius ((1 - (0 : ℝ))⁻¹) / (4 * ‖η₀‖) := by positivity
  have hsmall : (1 : ℝ) ^ 2 * Real.sqrt (1 / (2 * Real.pi)) *
      ‖((sharpDataRadius ((1 - (0 : ℝ))⁻¹) / (4 * ‖η₀‖) : ℝ) : ℂ) • η₀‖ <
      sharpDataRadius ((1 - (0 : ℝ))⁻¹) / 2 := by
    generalize sharpDataRadius ((1 - (0 : ℝ))⁻¹) = s at hs ht ⊢
    have hsqrt : Real.sqrt (1 / (2 * Real.pi)) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    have hnorm : ‖((s / (4 * ‖η₀‖) : ℝ) : ℂ) • η₀‖ = s / 4 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      field_simp
    rw [hnorm, one_pow, one_mul]
    calc Real.sqrt (1 / (2 * Real.pi)) * (s / 4) ≤ s / 4 :=
          mul_le_of_le_one_left (by positivity) hsqrt
      _ < s / 2 := by linarith
  exact ⟨_, K, smul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hη₀,
    fun g => hrec _ g hsmall⟩

end Helmholtz3D

end MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D
