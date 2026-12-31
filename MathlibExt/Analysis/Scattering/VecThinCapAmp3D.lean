/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecThinCapDefs3D
public import MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D
public import MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
public import MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D

/-!
# `V1c`: exit times and chart amplitude bounds for the curved vector thin-cap line

`VecThinCapHybrid3D.V1cStatement` asks, for a cap setting, a conformal pair's weight `DΦ₂` (`C²` and
invertible for `τ ≥ 0`), an `A2` family `φ` with inverse exponential map `ψ` of the chart metric
`g`, and an inner radius `r_c - δ`, for exit times of the small-slope global launches near `p`
and `AmpBounds` of the chart amplitudes `chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e b i j`
with diagonal value `δᵢⱼ`, on both sheets and with one constant. This file proves it (`v1c`).

The exit times, their `C²` regularity and their positive floor are #1642's
`exists_smooth_launchChords`. The amplitude is the work here. `ψ` is only `C¹`, so the amplitude
is not differentiated through `ψ`. Instead it is written as `Ψ(x, ω, r)`, with chart launch
`ω = nrm ψ` on the sphere and length `r = ‖ψ‖`, where `Ψ` reads the chart geodesic from the family
at the fixed small launch speed `λ₀` (`chartLaunchAmp`). `Ψ` is `C²` near
`closedBall × S² × {0}` from the family's joint `C²` dependence, and it is `δᵢⱼ` at `r = 0`. The
homogeneity of the family (`IsGeodesicFamily.scale`) identifies it with `chartAmp` off the
diagonal (`chartAmp_eq_chartLaunchAmp`). `ampBounds_of_launch` then turns the two derivatives of
`Ψ` and the rates of `nrm ψ` (`O(1/|y - x|)`) and `‖ψ‖` (`O(1)`) into `AmpBounds`.

## Main results

* `ampBounds_of_launch`: `AmpBounds` for `J = Ψ(x, ω, τ)`, with `Ψ` `C²` near a tube and constant
  at `τ = 0`.
* `IsGeodesicFamily.scale`: `φ (x, μ u) s = (φ (x, u) (μ s)).1, μ (φ (x, u) (μ s)).2`.
* `contDiffAt_ampEntry_normAmp`, `ampEntry_normAmp_diag`: the normalized entries are `C²`, and
  `δᵢⱼ` on the diagonal for a `G`-unit launch (`P_v ∘ P_v = g(v, v)² · I`).
* `exists_ampBounds_chartAmp`: `V1-iii` on a chart.
* `v1c : V1cStatement`.

On steep pairs, the amplitude reads #1642's extended exit time (its cut-off blend), not an exit
time. That is harmless, since `V2`'s kernel gives those pairs no weight, and the bounds hold for
any positive `C²` exit time.

No novelty is claimed.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.ODE.FlowContDiffDependence
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecThinCapAmp3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The reflection `P_v` -/

/-- `P_v u` is `C²` jointly in its arguments for a `C²` metric. -/
theorem contDiffAt_projP {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : Form3D}
    (hg : ContDiff ℝ 2 g) {x v u : X → E3} {q : X} (hx : ContDiffAt ℝ 2 x q)
    (hv : ContDiffAt ℝ 2 v q) (hu : ContDiffAt ℝ 2 u q) :
    ContDiffAt ℝ 2 (fun q => projP g (x q) (v q) (u q)) q := by
  have hG : ContDiffAt ℝ 2 (fun q => g (x q)) q := hg.contDiffAt.comp q hx
  have hvv : ContDiffAt ℝ 2 (fun q => g (x q) (v q) (v q)) q := (hG.clm_apply hv).clm_apply hv
  have huv : ContDiffAt ℝ 2 (fun q => g (x q) (u q) (v q)) q := (hG.clm_apply hu).clm_apply hv
  exact (hvv.smul hu).sub ((contDiffAt_const.mul huv).smul hv)

/-- `P_v ∘ P_v = g(v, v)² · id`; so `P_v` is an involution for a `g`-unit `v`. -/
theorem projP_projP (g : Form3D) (x v u : E3) :
    projP g x v (projP g x v u) = (g x v v) ^ 2 • u := by
  simp only [projP, map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul]
  module

/-! ## `AmpBounds` only sees the ball -/

theorem AmpBounds.congr_ball {x₁ : E3} {ρ C a : ℝ} {J J' : E3 × E3 → ℝ}
    (hJ : AmpBounds x₁ ρ C a J)
    (he : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → J p = J' p) :
    AmpBounds x₁ ρ C a J' := by
  have hev : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → J =ᶠ[𝓝 p] J' := by
    intro p h1 h2
    have hO : IsOpen {q : E3 × E3 | q.1 ∈ ball x₁ ρ ∧ q.2 ∈ ball x₁ ρ} :=
      (isOpen_ball.preimage continuous_fst).inter (isOpen_ball.preimage continuous_snd)
    exact Filter.mem_of_superset (hO.mem_nhds ⟨h1, h2⟩) fun q hq => he q hq.1 hq.2
  refine ⟨fun p h1 h2 h3 => (hJ.smooth p h1 h2 h3).congr_of_eventuallyEq (hev p h1 h2).symm,
    fun p h1 h2 => ?_, fun p h1 h2 h3 => ?_⟩
  · rw [← he p h1 h2]; exact hJ.sub_le p h1 h2
  · rw [← (hev p h1 h2).fderiv_eq]; exact hJ.deriv_le p h1 h2 h3

/-! ## Amplitude bounds in launch-time form

An amplitude `J(x, y) = Ψ(x, ω(x, y), τ(x, y))`, with `Ψ` a `C²` function of the base point, a
launch and a time that equals `a` at time `0` for every launch, the launch `ω` moving at rate
`1/|y - x|` and the time `τ` of size `|y - x|`. The launch derivative of `Ψ` vanishes at time `0`,
so it is `O(τ)` by a second derivative, and that pays for the rate of `ω`. -/

/-- Triples `(x, v, t)`: base point, launch, time. -/
abbrev L3 : Type := E3 × E3 × ℝ

/-- The base-point slot. -/
def inX : E3 →L[ℝ] L3 := (ContinuousLinearMap.id ℝ E3).prod 0
/-- The launch slot. -/
def inV : E3 →L[ℝ] L3 := (0 : E3 →L[ℝ] E3).prod ((ContinuousLinearMap.id ℝ E3).prod 0)
/-- The time slot. -/
def inT : ℝ →L[ℝ] L3 := (0 : ℝ →L[ℝ] E3).prod ((0 : ℝ →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ ℝ))

theorem norm_inX_le : ‖inX‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [inX, Prod.norm_def]

theorem norm_inV_le : ‖inV‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [inV, Prod.norm_def]

theorem norm_inT_le : ‖inT‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [inT, Prod.norm_def]

theorem hasFDerivAt_inV (x : E3) (t : ℝ) (v : E3) :
    HasFDerivAt (fun v' : E3 => ((x, v', t) : L3)) inV v := by
  have e : (fun v' : E3 => ((x, v', t) : L3)) = fun v' => ((x, 0, t) : L3) + inV v' := by
    funext v'; simp [inV]
  rw [e]; exact inV.hasFDerivAt.const_add _

theorem hasFDerivAt_inT (x v : E3) (t : ℝ) :
    HasFDerivAt (fun t' : ℝ => ((x, v, t') : L3)) inT t := by
  have e : (fun t' : ℝ => ((x, v, t') : L3)) = fun t' => ((x, v, 0) : L3) + inT t' := by
    funext t'; simp [inT]
  rw [e]; exact inT.hasFDerivAt.const_add _

/-- A linear map on triples composed with `(fst, B, c)` splits into its three slots. -/
theorem comp_prod_split (L : L3 →L[ℝ] ℝ) (B : E3 × E3 →L[ℝ] E3) (c : E3 × E3 →L[ℝ] ℝ) :
    L.comp ((ContinuousLinearMap.fst ℝ E3 E3).prod (B.prod c)) =
      (L.comp inX).comp (ContinuousLinearMap.fst ℝ E3 E3) + (L.comp inV).comp B +
        (L.comp inT).comp c := by
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    add_apply, inX, inV, inT, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.id_apply, zero_apply]
  rw [← map_add, ← map_add]
  congr 1
  ext <;> simp

/-- **`AmpBounds` in launch-time form.** Let `Ψ` be `C²` on an open `V` containing
`K = closedBall x₁ ρ ×ˢ (Kv ×ˢ Icc (-t₁) t₁)` and equal to `a` at time `0`. If off the diagonal
`J (x, y) = Ψ (x, ω (x, y), τ (x, y))` with `(x, ω, τ) ∈ K`, `|τ| ≤ Cτ |y - x|`, `‖Dτ‖ ≤ Cτ` and
`‖Dω‖ ≤ Cω / |y - x|`, and `J = a` on the diagonal, then `J` has `AmpBounds`. -/
theorem ampBounds_of_launch {Ψ : L3 → ℝ} {V : Set L3} {Kv : Set E3} {x₁ : E3} {ρ t₁ a Cτ Cω : ℝ}
    (hV : IsOpen V) (hKv : IsCompact Kv) (ht₁ : 0 ≤ t₁) (hCτ : 0 ≤ Cτ) (hCω : 0 ≤ Cω)
    (hK : closedBall x₁ ρ ×ˢ (Kv ×ˢ Icc (-t₁) t₁) ⊆ V) (hΨ : ContDiffOn ℝ 2 Ψ V)
    (hdiag : ∀ x v, ((x, v, 0) : L3) ∈ V → Ψ (x, v, 0) = a)
    {J : E3 × E3 → ℝ} {ω : E3 × E3 → E3} {τ : E3 × E3 → ℝ}
    (hJd : ∀ x, J (x, x) = a)
    (hJ : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 →
      J p = Ψ (p.1, ω p, τ p))
    (hmem : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 →
      ω p ∈ Kv ∧ τ p ∈ Icc (-t₁) t₁)
    (hω : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 → ContDiffAt ℝ 1 ω p)
    (hτ : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 → ContDiffAt ℝ 1 τ p)
    (hτle : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 →
      |τ p| ≤ Cτ * ‖p.2 - p.1‖)
    (hDτ : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 → ‖fderiv ℝ τ p‖ ≤ Cτ)
    (hDω : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 →
      ‖fderiv ℝ ω p‖ * ‖p.2 - p.1‖ ≤ Cω) :
    ∃ C, 0 ≤ C ∧ AmpBounds x₁ ρ C a J := by
  set K := closedBall x₁ ρ ×ˢ (Kv ×ˢ Icc (-t₁) t₁)
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (hKv.prod isCompact_Icc)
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
  have h1' : 0 ≤ C₁' := le_max_right _ _
  have h2' : 0 ≤ C₂' := le_max_right _ _
  have hC₁' : ∀ q ∈ K, ‖fderiv ℝ Ψ q‖ ≤ C₁' := fun q hq => (hC₁ q hq).trans (le_max_left _ _)
  have hC₂' : ∀ q ∈ K, ‖fderiv ℝ (fderiv ℝ Ψ) q‖ ≤ C₂' := fun q hq =>
    (hC₂ q hq).trans (le_max_left _ _)
  have mK : ∀ {x v : E3} {t : ℝ}, x ∈ closedBall x₁ ρ → v ∈ Kv → t ∈ Icc (-t₁) t₁ →
      ((x, v, t) : L3) ∈ K := fun hx hv ht => ⟨hx, hv, ht⟩
  have h0 : (0 : ℝ) ∈ Icc (-t₁) t₁ := ⟨by linarith, ht₁⟩
  -- the value: `|Ψ (x, v, t) - a| ≤ C₁ |t|`
  have hval : ∀ {x v : E3} {t : ℝ}, x ∈ closedBall x₁ ρ → v ∈ Kv → t ∈ Icc (-t₁) t₁ →
      |Ψ (x, v, t) - a| ≤ C₁' * |t| := by
    intro x v t hx hv ht
    have := (convex_Icc (-t₁) t₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun t' => Ψ (x, v, t')) (f' := fun t' => (fderiv ℝ Ψ (x, v, t')).comp inT)
      (fun t' ht' =>
        ((hd _ (hK (mK hx hv ht'))).comp t' (hasFDerivAt_inT x v t')).hasFDerivWithinAt)
      (fun t' ht' => (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right h1' norm_inT_le |>.trans' (by
          gcongr; exact hC₁' _ (mK hx hv ht'))))
      h0 ht
    rwa [hdiag x v (hK (mK hx hv h0)), Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at this
  -- the launch derivative vanishes at time `0`
  have hv0 : ∀ {x v : E3}, ((x, v, 0) : L3) ∈ V → (fderiv ℝ Ψ (x, v, 0)).comp inV = 0 := by
    intro x v hq
    have h1 := (hd _ hq).comp v (hasFDerivAt_inV x 0 v)
    have hc : Continuous fun v' : E3 => ((x, v', 0) : L3) := by fun_prop
    have hev : (fun v' => Ψ (x, v', 0)) =ᶠ[𝓝 v] fun _ => a :=
      Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds (hV.mem_nhds hq))
        fun v' h => hdiag x v' h
    exact h1.unique ((hasFDerivAt_const a v).congr_of_eventuallyEq hev)
  -- and is `O(|t|)`
  set Pre : (L3 →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E3 L3 ℝ).flip inV
  have hPre : ‖Pre‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    simp only [Pre, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, one_mul]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) norm_inV_le)
  have hdir : ∀ {x v : E3} {t : ℝ}, x ∈ closedBall x₁ ρ → v ∈ Kv → t ∈ Icc (-t₁) t₁ →
      ‖(fderiv ℝ Ψ (x, v, t)).comp inV‖ ≤ C₂' * |t| := by
    intro x v t hx hv ht
    have := (convex_Icc (-t₁) t₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun t' => Pre (fderiv ℝ Ψ (x, v, t')))
      (f' := fun t' => Pre.comp ((fderiv ℝ (fderiv ℝ Ψ) (x, v, t')).comp inT))
      (fun t' ht' => (Pre.hasFDerivAt.comp t' ((hd2 _ (hK (mK hx hv ht'))).comp t'
        (hasFDerivAt_inT x v t'))).hasFDerivWithinAt)
      (fun t' ht' => by
        calc ‖Pre.comp ((fderiv ℝ (fderiv ℝ Ψ) (x, v, t')).comp inT)‖
            ≤ ‖Pre‖ * (‖fderiv ℝ (fderiv ℝ Ψ) (x, v, t')‖ * ‖inT‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ 1 * (C₂' * 1) := by
              gcongr
              · exact hC₂' _ (mK hx hv ht')
              · exact norm_inT_le
          _ = C₂' := by ring)
      h0 ht
    simp only [Pre, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] at this
    rwa [hv0 (hK (mK hx hv h0)), sub_zero, sub_zero, Real.norm_eq_abs] at this
  -- off the diagonal
  set ι : E3 × E3 → L3 := fun q => (q.1, ω q, τ q)
  have hO : ∀ {p : E3 × E3}, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 →
      {q : E3 × E3 | q.1 ∈ ball x₁ ρ ∧ q.2 ∈ ball x₁ ρ ∧ q.1 ≠ q.2} ∈ 𝓝 p := by
    intro p h1 h2 h3
    exact ((isOpen_ball.preimage continuous_fst).inter ((isOpen_ball.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))).mem_nhds ⟨h1, h2, h3⟩
  have hev : ∀ {p : E3 × E3}, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 →
      J =ᶠ[𝓝 p] Ψ ∘ ι := fun h1 h2 h3 =>
    Filter.mem_of_superset (hO h1 h2 h3) fun q hq => hJ q hq.1 hq.2.1 hq.2.2
  have hιK : ∀ {p : E3 × E3}, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 → ι p ∈ K :=
    fun h1 h2 h3 => mK (ball_subset_closedBall h1) (hmem _ h1 h2 h3).1 (hmem _ h1 h2 h3).2
  have hιd : ∀ {p : E3 × E3}, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → p.1 ≠ p.2 →
      HasFDerivAt ι ((ContinuousLinearMap.fst ℝ E3 E3).prod
        ((fderiv ℝ ω p).prod (fderiv ℝ τ p))) p := fun h1 h2 h3 =>
    hasFDerivAt_fst.prodMk (((hω _ h1 h2 h3).differentiableAt one_ne_zero).hasFDerivAt.prodMk
      ((hτ _ h1 h2 h3).differentiableAt one_ne_zero).hasFDerivAt)
  set Ct := C₁' * Cτ + (C₁' + C₂' * Cτ * Cω + C₁' * Cτ)
  have hCt1 : C₁' * Cτ ≤ Ct := by
    have : 0 ≤ C₁' + C₂' * Cτ * Cω + C₁' * Cτ := by positivity
    linarith
  refine ⟨Ct, by positivity, ⟨?_, ?_, ?_⟩⟩
  · intro p h1 h2 h3
    have hιc : ContDiffAt ℝ 1 ι p := contDiffAt_fst.prodMk ((hω _ h1 h2 h3).prodMk (hτ _ h1 h2 h3))
    have hΨc : ContDiffAt ℝ 1 Ψ (ι p) :=
      (hΨ.contDiffAt (hV.mem_nhds (hK (hιK h1 h2 h3)))).of_le (by norm_num)
    exact (hΨc.comp p hιc).congr_of_eventuallyEq (hev h1 h2 h3)
  · intro p h1 h2
    by_cases h3 : p.1 = p.2
    · obtain ⟨x, y⟩ := p
      simp only at h3; subst h3
      simp only [hJd, sub_self, abs_zero, norm_zero, mul_zero, le_refl]
    · rw [hJ p h1 h2 h3]
      have hm := hmem p h1 h2 h3
      calc |Ψ (p.1, ω p, τ p) - a| ≤ C₁' * |τ p| := hval (ball_subset_closedBall h1) hm.1 hm.2
        _ ≤ C₁' * (Cτ * ‖p.2 - p.1‖) := by gcongr; exact hτle p h1 h2 h3
        _ = (C₁' * Cτ) * ‖p.2 - p.1‖ := by ring
        _ ≤ Ct * ‖p.2 - p.1‖ := by gcongr
  · intro p h1 h2 h3
    have hm := hmem p h1 h2 h3
    have hq : ι p ∈ V := hK (hιK h1 h2 h3)
    rw [(hev h1 h2 h3).fderiv_eq, ((hd _ hq).comp p (hιd h1 h2 h3)).fderiv, comp_prod_split]
    have hx1 := ball_subset_closedBall h1
    have hA : ‖((fderiv ℝ Ψ (ι p)).comp inX).comp (ContinuousLinearMap.fst ℝ E3 E3)‖ ≤ C₁' :=
      calc _ ≤ ‖fderiv ℝ Ψ (ι p)‖ * ‖inX‖ * ‖ContinuousLinearMap.fst ℝ E3 E3‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ C₁' * 1 * 1 := by
            gcongr
            · exact hC₁' _ (hιK h1 h2 h3)
            · exact norm_inX_le
            · exact ContinuousLinearMap.norm_fst_le ℝ E3 E3
        _ = C₁' := by ring
    have hB : ‖((fderiv ℝ Ψ (ι p)).comp inV).comp (fderiv ℝ ω p)‖ ≤ C₂' * Cτ * Cω :=
      calc _ ≤ ‖(fderiv ℝ Ψ (ι p)).comp inV‖ * ‖fderiv ℝ ω p‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (C₂' * (Cτ * ‖p.2 - p.1‖)) * ‖fderiv ℝ ω p‖ := by
            gcongr
            exact (hdir hx1 hm.1 hm.2).trans (by gcongr; exact hτle p h1 h2 h3)
        _ = C₂' * Cτ * (‖fderiv ℝ ω p‖ * ‖p.2 - p.1‖) := by ring
        _ ≤ C₂' * Cτ * Cω := by gcongr; exact hDω p h1 h2 h3
    have hC : ‖((fderiv ℝ Ψ (ι p)).comp inT).comp (fderiv ℝ τ p)‖ ≤ C₁' * Cτ :=
      calc _ ≤ ‖fderiv ℝ Ψ (ι p)‖ * ‖inT‖ * ‖fderiv ℝ τ p‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ C₁' * 1 * Cτ := by
            gcongr
            · exact hC₁' _ (hιK h1 h2 h3)
            · exact norm_inT_le
            · exact hDτ p h1 h2 h3
        _ = C₁' * Cτ := by ring
    have h4 : 0 ≤ C₁' * Cτ := by positivity
    calc _ ≤ ‖((fderiv ℝ Ψ (ι p)).comp inX).comp (ContinuousLinearMap.fst ℝ E3 E3)‖ +
          ‖((fderiv ℝ Ψ (ι p)).comp inV).comp (fderiv ℝ ω p)‖ +
          ‖((fderiv ℝ Ψ (ι p)).comp inT).comp (fderiv ℝ τ p)‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ C₁' + C₂' * Cτ * Cω + C₁' * Cτ := by gcongr
      _ ≤ Ct := by linarith

/-! ## Homogeneity of a geodesic family

Launching with velocity `μ u` runs the geodesic of `u` at speed `μ`. -/

section Scale

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {C S P : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3}

/-- The geodesic field is Lipschitz on every closed ball, for a family on all of `E3`. -/
theorem exists_lipschitz_geodesicField_ball (hF : IsGeodesicFamily g univ C S δ T φ P) (B : ℝ) :
    ∃ Lf : NNReal, LipschitzOnWith Lf (geodesicField g (metricDeriv g))
      (closedBall (0 : E3 × E3) B) := by
  have hc := contDiffOn_geodesicField isOpen_univ hF.contDiffOn_g hF.coercive
  rw [univ_prod_univ] at hc
  obtain ⟨Lf, M, M2, h⟩ := exists_isC2FieldOn_of_contDiffOn isOpen_univ hc
    (isCompact_closedBall (0 : E3 × E3) (B + 1)) (subset_univ _) one_pos
    (S := closedBall (0 : E3 × E3) B) fun x hx => by
      refine closedBall_subset_closedBall' ?_
      rw [mem_closedBall] at hx; linarith
  exact ⟨Lf, h.c1.lip⟩

/-- **Homogeneity.** For launches `(x, u)` and `(x, μ u)` of the family with `0 ≤ μ ≤ 1`,
`φ (x, μ u) s = (γ (μ s), μ γ' (μ s))` on `[0, 1]`, where `(γ, γ') = φ (x, u)`. -/
theorem IsGeodesicFamily.scale (hF : IsGeodesicFamily g univ C S δ T φ P) {x u : E3} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hq : (x, u) ∈ P) (hq' : (x, μ • u) ∈ P) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    φ (x, μ • u) s = ((φ (x, u) (μ * s)).1, μ • (φ (x, u) (μ * s)).2) := by
  set β : ℝ → E3 × E3 := fun s => ((φ (x, u) (μ * s)).1, μ • (φ (x, u) (μ * s)).2)
  have hIcc : ∀ s ∈ Icc (0 : ℝ) 1, μ * s ∈ Ioo (-T) T := fun s hs =>
    hF.Icc_subset ⟨mul_nonneg hμ0 hs.1, by nlinarith [hs.1, hs.2]⟩
  have hβd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt β (geodesicField g (metricDeriv g) (β s)) s := by
    intro s hs
    have hm : HasDerivAt (fun s : ℝ => μ * s) μ s := by
      simpa using (hasDerivAt_id s).const_mul μ
    have h1 : HasDerivAt (fun s => φ (x, u) (μ * s))
        (μ • geodesicField g (metricDeriv g) (φ (x, u) (μ * s))) s :=
      (hF.deriv _ hq (μ * s) (hIcc s hs)).scomp s hm
    have h2 : HasDerivAt β (((ContinuousLinearMap.fst ℝ E3 E3).prod
        (μ • ContinuousLinearMap.snd ℝ E3 E3)) (μ • geodesicField g (metricDeriv g)
          (φ (x, u) (μ * s)))) s :=
      ((ContinuousLinearMap.fst ℝ E3 E3).prod (μ • ContinuousLinearMap.snd ℝ E3 E3)).hasFDerivAt
        |>.comp_hasDerivAt s h1 |>.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    refine h2.congr_deriv ?_
    simp only [geodesicField, β, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      smul_apply, ContinuousLinearMap.coe_snd', Prod.smul_mk,
      christoffel_smul (hF.coercive _ (mem_univ _)), smul_smul]
    congr 1
    ring_nf
  have hαd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (φ (x, μ • u))
      (geodesicField g (metricDeriv g) (φ (x, μ • u) s)) s := fun s hs =>
    hF.deriv _ hq' s (hF.Icc_subset hs)
  have hαc : ContinuousOn (φ (x, μ • u)) (Icc 0 1) := fun s hs =>
    (hαd s hs).continuousAt.continuousWithinAt
  have hβc : ContinuousOn β (Icc 0 1) := fun s hs => (hβd s hs).continuousAt.continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hαc
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hβc
  obtain ⟨Lf, hL⟩ := exists_lipschitz_geodesicField_ball hF (max B₁ B₂)
  have hmem : ∀ {f : ℝ → E3 × E3} {B : ℝ}, (∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ B) → B ≤ max B₁ B₂ →
      ∀ s ∈ Ico (0 : ℝ) 1, f s ∈ closedBall (0 : E3 × E3) (max B₁ B₂) := fun hf hB s hs => by
    rw [mem_closedBall, dist_zero_right]
    exact (hf s (Ico_subset_Icc_self hs)).trans hB
  have h0 : φ (x, μ • u) 0 = β 0 := by
    simp only [β, mul_zero, hF.init _ hq, hF.init _ hq']
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => geodesicField g (metricDeriv g))
    (s := fun _ => closedBall (0 : E3 × E3) (max B₁ B₂)) (fun _ _ => hL) hαc
    (fun s hs => (hαd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (hmem hB₁ (le_max_left _ _)) hβc
    (fun s hs => (hβd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (hmem hB₂ (le_max_right _ _)) h0 hs

end Scale

/-! ## The launch and the time of a pair, from `A2`'s inverse exponential map

For the inverse `ψ` of `A2` (`SmallInvExp`), the Euclidean launch direction `nrm (ψ (x, y))` of
a pair moves at rate `O(1/|y - x|)`, and the Euclidean length `‖ψ (x, y)‖` is comparable to
`|y - x|` with bounded derivative. -/

section InvExp

/-- `‖snd - fst‖ ≤ 2`. -/
theorem norm_snd_sub_fst_le :
    ‖ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by
    linarith [ContinuousLinearMap.norm_snd_le ℝ E3 E3, ContinuousLinearMap.norm_fst_le ℝ E3 E3])

/-- Two-sided bounds for `ψ` and a bound for its derivative on a small ball. -/
theorem exists_invExp_bounds {x₁ : E3} {ψ : E3 × E3 → E3} (hψ : SmallInvExp x₁ ψ) :
    ∃ ρs > 0, ∀ p : E3 × E3, p.1 ∈ ball x₁ ρs → p.2 ∈ ball x₁ ρs →
      ContDiffAt ℝ 1 ψ p ∧ ‖p.2 - p.1‖ / 2 ≤ ‖ψ p‖ ∧ ‖ψ p‖ ≤ 2 * ‖p.2 - p.1‖ ∧
        ‖fderiv ℝ ψ p‖ ≤ 3 := by
  obtain ⟨ρ, hρ, H⟩ := hψ (1 / 4) (by norm_num)
  refine ⟨min ρ 1, lt_min hρ one_pos, fun p h1 h2 => ?_⟩
  obtain ⟨hc, hv, hd⟩ := H p (ball_subset_ball (min_le_left _ _) h1)
    (ball_subset_ball (min_le_left _ _) h2)
  have hd2 : ‖p.2 - p.1‖ < 2 := by
    have a := mem_ball.1 h1; have b := mem_ball.1 h2
    rw [dist_eq_norm] at a b
    calc ‖p.2 - p.1‖ = ‖(p.2 - x₁) - (p.1 - x₁)‖ := by congr 1; abel
      _ ≤ ‖p.2 - x₁‖ + ‖p.1 - x₁‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add (b.trans_le (min_le_right _ _)) (a.trans_le (min_le_right _ _))
      _ = 2 := by norm_num
  have hn := norm_nonneg (p.2 - p.1)
  have hsq : 1 / 4 * ‖p.2 - p.1‖ ^ 2 ≤ ‖p.2 - p.1‖ / 2 := by nlinarith
  have hlo : ‖p.2 - p.1‖ - ‖ψ p‖ ≤ ‖ψ p - (p.2 - p.1)‖ := by
    rw [norm_sub_rev (ψ p)]; exact norm_sub_norm_le _ _
  have hhi := norm_sub_norm_le (ψ p) (p.2 - p.1)
  refine ⟨hc, by linarith, by linarith, ?_⟩
  calc ‖fderiv ℝ ψ p‖ ≤ ‖ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3‖ +
        ‖fderiv ℝ ψ p - (ContinuousLinearMap.snd ℝ E3 E3 - ContinuousLinearMap.fst ℝ E3 E3)‖ :=
        norm_le_insert' _ _
    _ ≤ 2 + 1 / 4 * 2 := by
      gcongr
      · exact norm_snd_sub_fst_le
      · exact hd.trans (by gcongr)
    _ ≤ 3 := by norm_num

/-- The launch map `nrm ∘ ψ` and the length `‖ψ‖` of a pair, with the rates that
`ampBounds_of_launch` asks for (`Cτ = 3`, `Cω = 12`). -/
theorem invExp_launch_maps {x₁ : E3} {ψ : E3 × E3 → E3} {ρs : ℝ}
    (H : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρs → p.2 ∈ ball x₁ ρs →
      ContDiffAt ℝ 1 ψ p ∧ ‖p.2 - p.1‖ / 2 ≤ ‖ψ p‖ ∧ ‖ψ p‖ ≤ 2 * ‖p.2 - p.1‖ ∧
        ‖fderiv ℝ ψ p‖ ≤ 3)
    (p : E3 × E3) (h1 : p.1 ∈ ball x₁ ρs) (h2 : p.2 ∈ ball x₁ ρs) (h3 : p.1 ≠ p.2) :
    ψ p ≠ 0 ∧ ContDiffAt ℝ 1 (fun q => nrm (ψ q)) p ∧ ContDiffAt ℝ 1 (fun q => ‖ψ q‖) p ∧
      |‖ψ p‖| ≤ 3 * ‖p.2 - p.1‖ ∧ ‖fderiv ℝ (fun q => ‖ψ q‖) p‖ ≤ 3 ∧
      ‖fderiv ℝ (fun q => nrm (ψ q)) p‖ * ‖p.2 - p.1‖ ≤ 12 := by
  obtain ⟨hc, hlo, hhi, hd⟩ := H p h1 h2
  have hpos : 0 < ‖p.2 - p.1‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h3))
  have hψ0 : ψ p ≠ 0 := fun h => by rw [h, norm_zero] at hlo; linarith
  have hψn : 0 < ‖ψ p‖ := norm_pos_iff.2 hψ0
  have hdψ := (hc.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨hψ0, ((contDiffAt_nrm hψ0).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp p hc,
    (contDiffAt_norm ℝ hψ0 (n := 1)).comp p hc, ?_, ?_, ?_⟩
  · rw [abs_norm]; linarith
  · rw [show (fun q => ‖ψ q‖) = (fun v : E3 => ‖v‖) ∘ ψ from rfl,
      ((hasFDerivAt_norm_of_ne hψ0).comp p hdψ).fderiv]
    have hn1 : ‖‖ψ p‖⁻¹ • innerSL ℝ (ψ p)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
        rw [smul_apply, innerSL_apply_apply, norm_smul, norm_inv, norm_norm,
          one_mul, Real.norm_eq_abs]
        calc ‖ψ p‖⁻¹ * |inner ℝ (ψ p) u| ≤ ‖ψ p‖⁻¹ * (‖ψ p‖ * ‖u‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ = ‖u‖ := by field_simp
    calc _ ≤ ‖‖ψ p‖⁻¹ • innerSL ℝ (ψ p)‖ * ‖fderiv ℝ ψ p‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 3 := by gcongr
      _ = 3 := by ring
  · rw [show (fun q => nrm (ψ q)) = nrm ∘ ψ from rfl, ((hasFDerivAt_nrm hψ0).comp p hdψ).fderiv]
    calc _ ≤ (‖nrmD (ψ p)‖ * ‖fderiv ℝ ψ p‖) * ‖p.2 - p.1‖ := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 / ‖ψ p‖ * 3) * ‖p.2 - p.1‖ := by gcongr; exact norm_nrmD_le hψ0
      _ = 6 * (‖p.2 - p.1‖ / ‖ψ p‖) := by ring
      _ ≤ 6 * 2 := by
          gcongr
          rw [div_le_iff₀ hψn]; linarith
      _ = 12 := by norm_num

end InvExp

/-! ## The chart amplitude as a function of launch and time -/

section ChartAmp

variable {G : Form3D} {DΦ₂ : Weight}

/-- The weight read at a positive time, along `C²` maps, is `C²`. -/
theorem contDiffAt_weight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hD : ContDiffOn ℝ 2 (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    {a : X → E3 × E3} {t : X → ℝ} {q : X} (ha : ContDiffAt ℝ 2 a q) (ht : ContDiffAt ℝ 2 t q)
    (hpos : 0 < t q) : ContDiffAt ℝ 2 (fun q => DΦ₂ (a q) (t q)) q := by
  have hmem : univ ×ˢ Ici (0 : ℝ) ∈ 𝓝 (a q, t q) :=
    prod_mem_nhds univ_mem (Ici_mem_nhds hpos)
  exact (hD.contDiffAt hmem).comp q (ha.prodMk ht)

/-- The entry of the normalized weight, along `C²` maps with positive times, is `C²`. -/
theorem contDiffAt_ampEntry_normAmp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hG : ContDiff ℝ 2 G)
    (hD : ContDiffOn ℝ 2 (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hU : ∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) {z V y V' : X → E3} {τ τ' : X → ℝ} {q : X}
    (hz : ContDiffAt ℝ 2 z q) (hV : ContDiffAt ℝ 2 V q) (hy : ContDiffAt ℝ 2 y q)
    (hV' : ContDiffAt ℝ 2 V' q) (hτ : ContDiffAt ℝ 2 τ q) (hτ' : ContDiffAt ℝ 2 τ' q)
    (hp : 0 < τ q) (hp' : 0 < τ' q) (i j : Fin 3) :
    ContDiffAt ℝ 2 (fun q => ampEntry G (z q) (V q) (y q) (V' q)
      (normAmp DΦ₂ (z q, V q) (τ q) (y q, V' q) (τ' q)) i j) q := by
  have hA := contDiffAt_weight hD (hz.prodMk hV) hτ hp
  have hB := contDiffAt_weight hD (hy.prodMk hV') hτ' hp'
  have hinv : ContDiffAt ℝ 2 (fun q => (DΦ₂ (z q, V q) (τ q)).inverse) q := by
    obtain ⟨u, hu⟩ := hU (z q, V q) (τ q) hp.le
    have hi : ContDiffAt ℝ 2 ContinuousLinearMap.inverse (DΦ₂ (z q, V q) (τ q)) := by
      rw [← hu]
      exact contDiffAt_map_inverse (ContinuousLinearEquiv.unitsEquiv ℝ (E3 × E3) u)
    exact hi.comp q hA
  have hN := hinv.clm_comp hB
  have hPj : ContDiffAt ℝ 2 (fun q => projP G (y q) (V' q) (EuclideanSpace.single j (1 : ℝ))) q :=
    contDiffAt_projP hG hy hV' contDiffAt_const
  have hNu : ContDiffAt ℝ 2 (fun q => (normAmp DΦ₂ (z q, V q) (τ q) (y q, V' q) (τ' q)
      ((0 : E3), projP G (y q) (V' q) (EuclideanSpace.single j (1 : ℝ)))).2) q :=
    contDiffAt_snd.comp q (hN.clm_apply (contDiffAt_const.prodMk hPj))
  exact contDiffAt_const.inner ℝ (contDiffAt_projP hG hz hV hNu)

/-- On the diagonal the normalized entry is `δᵢⱼ`, for a `G`-unit launch and a positive time. -/
theorem ampEntry_normAmp_diag (hU : ∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) {z V : E3} {τ : ℝ}
    (hτ : 0 ≤ τ) (hV : G z V V = 1) (i j : Fin 3) :
    ampEntry G z V z V (normAmp DΦ₂ (z, V) τ (z, V) τ) i j = if i = j then 1 else 0 := by
  obtain ⟨u, hu⟩ := hU (z, V) τ hτ
  have hid : normAmp DΦ₂ (z, V) τ (z, V) τ = ContinuousLinearMap.id ℝ _ := by
    rw [normAmp, ← hu]
    have := ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.unitsEquiv ℝ (E3 × E3) u)
    rw [show ((u : (E3 × E3) →L[ℝ] (E3 × E3))) =
      ((ContinuousLinearEquiv.unitsEquiv ℝ (E3 × E3) u : (E3 × E3) ≃L[ℝ] (E3 × E3)) :
        (E3 × E3) →L[ℝ] (E3 × E3)) from rfl, this]
    exact ContinuousLinearEquiv.coe_symm_comp_coe _
  simp only [ampEntry, hid, ContinuousLinearMap.id_apply, projP_projP, hV, one_pow, one_smul,
    EuclideanSpace.inner_single_left]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The chart amplitude of entry `(i, j)` on the sheet of sign `s`, at a chart point `x`, a chart
launch `ω` (any nonzero vector; it is normalized for `g`) and a Euclidean chart length `r`. The
`g`-unit launch is `v̂ = ω / |ω|_g`, the time is `t = r |ω|_g`, the chart geodesic is read from
the family at the fixed launch speed `λ₀` (so that the launches stay in `A2`'s domain), and
everything is pushed to global points and vectors by `e⁻¹`. -/
def chartLaunchAmp (G g : Form3D) (DΦ₂ : Weight) (exitT : E3 → E3 → ℝ)
    (e : OpenPartialHomeomorph E3 E3) (φ : E3 × E3 → ℝ → E3 × E3) (lam s : ℝ) (i j : Fin 3)
    (q : L3) : ℝ :=
  ampEntry G (e.symm q.1) (s • fderiv ℝ e.symm q.1 ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
    (e.symm (φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
      (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam)).1)
    (s • fderiv ℝ e.symm
      (φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)) (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam)).1
      (lam⁻¹ • (φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
        (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam)).2))
    (normAmp DΦ₂
      (e.symm q.1, s • fderiv ℝ e.symm q.1 ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
      (exitT (e.symm q.1) (s • fderiv ℝ e.symm q.1 ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)))
      (e.symm (φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
        (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam)).1,
       s • fderiv ℝ e.symm
        (φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)) (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam)).1
        (lam⁻¹ • (φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
          (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam)).2))
      (exitT (e.symm q.1) (s • fderiv ℝ e.symm q.1 ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)) -
        s * (q.2.2 * √(g q.1 q.2.1 q.2.1))))
    i j

end ChartAmp


section ChartAmpSmooth

open scoped ContDiff

/-- The chart launch amplitude is `C²` at the zero-length points `(x, ω, 0)` of the chart, for a
nonzero launch `ω`: there the chart geodesic has not moved, so every point it reads stays inside
the chart, and the times stay positive. -/
theorem contDiffAt_chartLaunchAmp {G g : Form3D} {DΦ₂ : Weight} {exitT : E3 → E3 → ℝ}
    {e : OpenPartialHomeomorph E3 E3} {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)} {T : ℝ}
    {lam s : ℝ} (hG : ContDiff ℝ 2 G)
    (hD : ContDiffOn ℝ 2 (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hU : ∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) (hg : ContDiff ℝ 2 g)
    (he : ContDiffOn ℝ ∞ e.symm e.target)
    (hexit : ContDiff ℝ 2 (fun q : E3 × E3 => exitT q.1 q.2)) (hexit0 : ∀ z v, 0 < exitT z v)
    (hP : IsOpen P) (hφ : ContDiffOn ℝ 2 (fun z : (E3 × E3) × ℝ => φ z.1 z.2) (P ×ˢ Ioo (-T) T))
    (hT : 0 < T) (hφ0 : ∀ q ∈ P, φ q 0 = q) {q : L3} (hx : q.1 ∈ e.target)
    (hpos : 0 < g q.1 q.2.1 q.2.1) (hr : q.2.2 = 0)
    (hLP : (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)) ∈ P) (i j : Fin 3) :
    ContDiffAt ℝ 2 (chartLaunchAmp G g DΦ₂ exitT e φ lam s i j) q := by
  have hgq : ContDiffAt ℝ 2 (fun q : L3 => g q.1 q.2.1 q.2.1) q :=
    ((hg.contDiffAt.comp q contDiffAt_fst).clm_apply
      (contDiffAt_fst.comp q contDiffAt_snd)).clm_apply (contDiffAt_fst.comp q contDiffAt_snd)
  have hnu : ContDiffAt ℝ 2 (fun q : L3 => √(g q.1 q.2.1 q.2.1)) q :=
    (Real.contDiffAt_sqrt hpos.ne').comp q hgq
  have hnu0 : √(g q.1 q.2.1 q.2.1) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hvh : ContDiffAt ℝ 2 (fun q : L3 => (√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1) q :=
    (hnu.inv hnu0).smul (contDiffAt_fst.comp q contDiffAt_snd)
  have hL : ContDiffAt ℝ 2 (fun q : L3 => (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))) q :=
    contDiffAt_fst.prodMk (hvh.const_smul lam)
  have htt : ContDiffAt ℝ 2 (fun q : L3 => q.2.2 * √(g q.1 q.2.1 q.2.1) / lam) q :=
    ((contDiffAt_snd.comp q contDiffAt_snd).mul hnu).div_const lam
  have htt0 : q.2.2 * √(g q.1 q.2.1 q.2.1) / lam = 0 := by rw [hr]; ring
  have hQ : ContDiffAt ℝ 2 (fun q : L3 => φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
      (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam)) q := by
    have hmem : P ×ˢ Ioo (-T) T ∈ 𝓝 ((q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)),
        q.2.2 * √(g q.1 q.2.1 q.2.1) / lam) := by
      rw [htt0]
      exact prod_mem_nhds (hP.mem_nhds hLP) (Ioo_mem_nhds (by linarith) hT)
    exact (hφ.contDiffAt hmem).comp q (hL.prodMk htt)
  have hQx : (φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
      (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam)).1 = q.1 := by rw [htt0, hφ0 _ hLP]
  have hes : ∀ x ∈ e.target, ContDiffAt ℝ ∞ e.symm x := fun x hx =>
    he.contDiffAt (e.open_target.mem_nhds hx)
  have hes2 : ∀ x ∈ e.target, ContDiffAt ℝ 2 e.symm x := fun x hx => (hes x hx).of_le (by simp)
  have hDes : ∀ x ∈ e.target, ContDiffAt ℝ 2 (fderiv ℝ e.symm) x := fun x hx =>
    (hes x hx).fderiv_right (by simp)
  have hQ1 := contDiffAt_fst.comp q hQ
  have hQ2 := contDiffAt_snd.comp q hQ
  have hx' : (φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
      (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam)).1 ∈ e.target := by rw [hQx]; exact hx
  have hz : ContDiffAt ℝ 2 (fun q : L3 => e.symm q.1) q := (hes2 _ hx).comp q contDiffAt_fst
  have hV : ContDiffAt ℝ 2 (fun q : L3 =>
      s • fderiv ℝ e.symm q.1 ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)) q :=
    (((hDes _ hx).comp q contDiffAt_fst).clm_apply hvh).const_smul s
  have hy : ContDiffAt ℝ 2 (fun q : L3 => e.symm (φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
      (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam)).1) q := (hes2 _ hx').comp q hQ1
  have hV' : ContDiffAt ℝ 2 (fun q : L3 => s • fderiv ℝ e.symm
      (φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)) (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam)).1
      (lam⁻¹ • (φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
        (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam)).2)) q :=
    (((hDes _ hx').comp q hQ1).clm_apply (hQ2.const_smul lam⁻¹)).const_smul s
  have hτ : ContDiffAt ℝ 2 (fun q : L3 => exitT (e.symm q.1)
      (s • fderiv ℝ e.symm q.1 ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))) q :=
    hexit.contDiffAt.comp q (hz.prodMk hV)
  have hτ' : ContDiffAt ℝ 2 (fun q : L3 => exitT (e.symm q.1)
      (s • fderiv ℝ e.symm q.1 ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)) -
        s * (q.2.2 * √(g q.1 q.2.1 q.2.1))) q :=
    hτ.sub (contDiffAt_const.mul ((contDiffAt_snd.comp q contDiffAt_snd).mul hnu))
  have hp' : 0 < exitT (e.symm q.1)
      (s • fderiv ℝ e.symm q.1 ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)) -
        s * (q.2.2 * √(g q.1 q.2.1 q.2.1)) := by rw [hr]; simpa using hexit0 _ _
  exact contDiffAt_ampEntry_normAmp hG hD hU hz hV hy hV' hτ hτ' (hexit0 _ _) hp' i j

/-- At zero length the chart launch amplitude is `δᵢⱼ`, for a sign `s = ±1`: the chart geodesic
has not moved, the arrival is the launch, and the launch is `G`-unit by the chart's isometry. -/
theorem chartLaunchAmp_zero {G g : Form3D} {DΦ₂ : Weight} {exitT : E3 → E3 → ℝ}
    {e : OpenPartialHomeomorph E3 E3} {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}
    {lam s : ℝ} (hU : ∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) (hexit0 : ∀ z v, 0 ≤ exitT z v)
    (hiso : ∀ y ∈ e.target, ∀ a b : E3,
      g y a b = G (e.symm y) (fderiv ℝ e.symm y a) (fderiv ℝ e.symm y b))
    (hφ0 : ∀ q ∈ P, φ q 0 = q) (hlam : lam ≠ 0) (hs : s * s = 1) {q : L3} (hx : q.1 ∈ e.target)
    (hpos : 0 < g q.1 q.2.1 q.2.1) (hr : q.2.2 = 0)
    (hLP : (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)) ∈ P) (i j : Fin 3) :
    chartLaunchAmp G g DΦ₂ exitT e φ lam s i j q = if i = j then 1 else 0 := by
  have h0 : q.2.2 * √(g q.1 q.2.1 q.2.1) / lam = 0 := by rw [hr]; ring
  have hQ : φ (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
      (q.2.2 * √(g q.1 q.2.1 q.2.1) / lam) = (q.1, lam • ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)) := by
    rw [h0, hφ0 _ hLP]
  have hunit : G (e.symm q.1) (s • fderiv ℝ e.symm q.1 ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1))
      (s • fderiv ℝ e.symm q.1 ((√(g q.1 q.2.1 q.2.1))⁻¹ • q.2.1)) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← hiso _ hx]
    have hm : (√(g q.1 q.2.1 q.2.1))⁻¹ * ((√(g q.1 q.2.1 q.2.1))⁻¹ * g q.1 q.2.1 q.2.1) = 1 := by
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    rw [show ∀ a b c : ℝ, s * (a * (s * (b * c))) = (s * s) * (a * (b * c)) from
      fun a b c => by ring, hm, hs, mul_one]
  unfold chartLaunchAmp
  rw [hQ]
  dsimp only
  rw [inv_smul_smul₀ hlam, hr, zero_mul, mul_zero, sub_zero]
  exact ampEntry_normAmp_diag hU (hexit0 _ _) hunit i j

/-- Off the diagonal of the chart, the chart amplitude of `chartChordMaps` is the chart launch
amplitude at the chart launch `nrm ψ` and length `‖ψ‖`, when the chart geodesic speed `|ψ|_g` is at
most the launch speed `λ₀`, by the homogeneity of the family. -/
theorem chartAmp_eq_chartLaunchAmp {G g : Form3D} {DΦ₂ : Weight} {exitT : E3 → E3 → ℝ}
    {e : OpenPartialHomeomorph E3 E3} {φ : E3 × E3 → ℝ → E3 × E3} {ψ : E3 × E3 → E3}
    {C S P : Set (E3 × E3)} {δ T lam : ℝ} (hF : IsGeodesicFamily g univ C S δ T φ P)
    (hlam : 0 < lam) {x x' : E3} (hx : x ∈ e.target) (hx' : x' ∈ e.target) (hne : x ≠ x')
    (hψ0 : ψ (x, x') ≠ 0) (hpos : 0 < g x (ψ (x, x')) (ψ (x, x')))
    (hle : √(g x (ψ (x, x')) (ψ (x, x'))) ≤ lam) (hP : (x, ψ (x, x')) ∈ P)
    (hPu : (x, lam • ((√(g x (ψ (x, x')) (ψ (x, x'))))⁻¹ • ψ (x, x'))) ∈ P)
    (hexp : (φ (x, ψ (x, x')) 1).1 = x') (b : Bool) (i j : Fin 3) :
    chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e b i j (x, x') =
      chartLaunchAmp G g DΦ₂ exitT e φ lam (if b then 1 else -1) i j
        (x, nrm (ψ (x, x')), ‖ψ (x, x')‖) := by
  set w := ψ (x, x') with hw
  set a := g x w w with ha
  have hsa : 0 < √a := Real.sqrt_pos.2 hpos
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hψ0
  -- the launch side
  have hga : g x (nrm w) (nrm w) = ‖w‖⁻¹ * (‖w‖⁻¹ * a) := by
    simp only [nrm, map_smul, smul_apply, smul_eq_mul, ha]
  have hν : √(g x (nrm w) (nrm w)) = ‖w‖⁻¹ * √a := by
    rw [hga, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (by positivity)]
  have hvh : (√(g x (nrm w) (nrm w)))⁻¹ • nrm w = (√a)⁻¹ • w := by
    rw [hν, nrm, smul_smul, mul_inv, inv_inv]
    rw [show ‖w‖ * (√a)⁻¹ * ‖w‖⁻¹ = (√a)⁻¹ by field_simp]
  have htime : ‖w‖ * √(g x (nrm w) (nrm w)) = √a := by
    rw [hν, ← mul_assoc, mul_inv_cancel₀ hwn.ne', one_mul]
  -- the arrival side, by homogeneity
  have hμu : (√a / lam) • (lam • ((√a)⁻¹ • w)) = w := by
    rw [smul_smul, smul_smul]
    rw [show √a / lam * lam * (√a)⁻¹ = 1 by field_simp, one_smul]
  have hsc := IsGeodesicFamily.scale hF (div_nonneg hsa.le hlam.le) ((div_le_one hlam).2 hle) hPu
    (by rw [hμu]; exact hP) (s := 1) ⟨zero_le_one, le_rfl⟩
  rw [hμu, mul_one] at hsc
  have hQ1 : (φ (x, lam • ((√a)⁻¹ • w)) (√a / lam)).1 = x' := by
    rw [← hexp, hsc]
  have hne' : e.symm x ≠ e.symm x' := fun h =>
    hne (e.symm.injOn (by simpa using hx) (by simpa using hx') h)
  unfold chartAmp vecAmp chartChordMaps chartLaunchAmp
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne'), e.right_inv hx, e.right_inv hx', ← hw, ← ha,
    hvh, htime, hsc]
  dsimp only
  rw [hQ1, smul_smul, show (√a)⁻¹ * (√a / lam) = lam⁻¹ by field_simp]

/-- The good set of the chart launch amplitude: an open set on which it is `C²`, equal to `δᵢⱼ` at
zero length, inside the chart with a nonzero launch and chart speed below `λ₀`, and containing a
tube `closedBall x₁ ρ₃ × S² × [-t₁, t₁]`. -/
theorem exists_chartLaunchAmp_tube {G g : Form3D} {DΦ₂ : Weight} {exitT : E3 → E3 → ℝ}
    {e : OpenPartialHomeomorph E3 E3} {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)} {T : ℝ}
    {lam s cg ρ₂ ρ₃ : ℝ} {x₁ : E3} (hG : ContDiff ℝ 2 G)
    (hD : ContDiffOn ℝ 2 (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hU : ∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) (hg : ContDiff ℝ 2 g) (hcg : 0 < cg)
    (hlow : ∀ x w, cg * ‖w‖ ^ 2 ≤ g x w w) (he : ContDiffOn ℝ ∞ e.symm e.target)
    (hiso : ∀ y ∈ e.target, ∀ a b : E3,
      g y a b = G (e.symm y) (fderiv ℝ e.symm y a) (fderiv ℝ e.symm y b))
    (hexit : ContDiff ℝ 2 (fun q : E3 × E3 => exitT q.1 q.2)) (hexit0 : ∀ z v, 0 < exitT z v)
    (hP : IsOpen P) (hφ : ContDiffOn ℝ 2 (fun z : (E3 × E3) × ℝ => φ z.1 z.2) (P ×ˢ Ioo (-T) T))
    (hT : 0 < T) (hφ0 : ∀ q ∈ P, φ q 0 = q)
    (hPball : ∀ z ∈ ball x₁ ρ₂, ∀ w ∈ ball (0 : E3) ρ₂, (z, w) ∈ P)
    (hlam : lam = ρ₂ * √cg / 2) (hρ₂ : 0 < ρ₂) (hs : s * s = 1)
    (hρ₃ : closedBall x₁ ρ₃ ⊆ e.target ∩ ball x₁ ρ₂) (i j : Fin 3) :
    ∃ (V : Set L3) (t₁ : ℝ), 0 < t₁ ∧ IsOpen V ∧
      ContDiffOn ℝ 2 (chartLaunchAmp G g DΦ₂ exitT e φ lam s i j) V ∧
      (∀ x v, ((x, v, 0) : L3) ∈ V →
        chartLaunchAmp G g DΦ₂ exitT e φ lam s i j (x, v, 0) = if i = j then 1 else 0) ∧
      (∀ q ∈ V, |q.2.2| * √(g q.1 q.2.1 q.2.1) < lam) ∧
      closedBall x₁ ρ₃ ×ˢ (sphere (0 : E3) 1 ×ˢ Icc (-t₁) t₁) ⊆ V := by
  set Ψ := chartLaunchAmp G g DΦ₂ exitT e φ lam s i j
  have hlam0 : 0 < lam := by rw [hlam]; have := Real.sqrt_pos.2 hcg; positivity
  have hscg : 0 < √cg := Real.sqrt_pos.2 hcg
  -- the launch at speed `λ₀` stays in `A2`'s domain
  have hgpos : ∀ x (v : E3), v ≠ 0 → 0 < g x v v := fun x v hv =>
    lt_of_lt_of_le (by have := norm_pos_iff.2 hv; positivity) (hlow x v)
  have hLP : ∀ x ∈ ball x₁ ρ₂, ∀ v : E3, v ≠ 0 → (x, lam • ((√(g x v v))⁻¹ • v)) ∈ P := by
    intro x hx v hv
    refine hPball x hx _ (mem_ball_zero_iff.2 ?_)
    have hn := norm_pos_iff.2 hv
    have hν : √cg * ‖v‖ ≤ √(g x v v) := by
      rw [← Real.sqrt_sq hn.le, ← Real.sqrt_mul hcg.le]; exact Real.sqrt_le_sqrt (hlow x v)
    have hνp : 0 < √(g x v v) := Real.sqrt_pos.2 (hgpos x v hv)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hlam0.le, norm_inv,
      Real.norm_of_nonneg hνp.le]
    calc lam * ((√(g x v v))⁻¹ * ‖v‖) ≤ lam * ((√cg * ‖v‖)⁻¹ * ‖v‖) := by
          gcongr
      _ = ρ₂ / 2 := by rw [hlam]; field_simp
      _ < ρ₂ := by linarith
  have hcont : Continuous (fun q : L3 => |q.2.2| * √(g q.1 q.2.1 q.2.1)) :=
    (continuous_abs.comp (continuous_snd.comp continuous_snd)).mul
      (Real.continuous_sqrt.comp (((hg.continuous.comp continuous_fst).clm_apply
        (continuous_fst.comp continuous_snd)).clm_apply (continuous_fst.comp continuous_snd)))
  set W₀ : Set L3 := ((e.target ∩ ball x₁ ρ₂) ×ˢ ({v : E3 | v ≠ 0} ×ˢ univ)) ∩
    {q | |q.2.2| * √(g q.1 q.2.1 q.2.1) < lam}
  have hW₀ : IsOpen W₀ :=
    (((e.open_target.inter isOpen_ball).prod (isOpen_ne.prod isOpen_univ))).inter
      (isOpen_lt hcont continuous_const)
  set V : Set L3 := W₀ ∩ {q | ContDiffAt ℝ 2 Ψ q}
  have hVo : IsOpen V := by
    refine hW₀.inter (isOpen_iff_mem_nhds.2 fun q hq => ?_)
    exact (ContDiffAt.eventually hq (by simp)).mono fun y hy => hy
  have hK₀ : closedBall x₁ ρ₃ ×ˢ (sphere (0 : E3) 1 ×ˢ ({0} : Set ℝ)) ⊆ V := by
    rintro ⟨x, v, r⟩ ⟨hx, hv, hr⟩
    have hr : r = 0 := hr
    have hv0 : v ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨v, hv⟩
    obtain ⟨hxt, hxb⟩ := hρ₃ hx
    refine ⟨⟨⟨⟨hxt, hxb⟩, hv0, trivial⟩, ?_⟩, ?_⟩
    · change |r| * _ < lam
      rw [hr, abs_zero, zero_mul]; exact hlam0
    · exact contDiffAt_chartLaunchAmp hG hD hU hg he hexit hexit0 hP hφ hT hφ0 hxt
        (hgpos x v hv0) hr (hLP x hxb v hv0) i j
  have hKc : IsCompact (closedBall x₁ ρ₃ ×ˢ (sphere (0 : E3) 1 ×ˢ ({0} : Set ℝ))) :=
    (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod isCompact_singleton)
  obtain ⟨t₁, ht₁, hth⟩ := hKc.exists_cthickening_subset_open hVo hK₀
  refine ⟨V, t₁, ht₁, hVo, fun q hq => hq.2.contDiffWithinAt, ?_, fun q hq => hq.1.2, ?_⟩
  · intro x v hq
    obtain ⟨⟨⟨⟨hxt, hxb⟩, hv0, -⟩, -⟩, -⟩ := hq
    exact chartLaunchAmp_zero hU (fun z v => (hexit0 z v).le) hiso hφ0 hlam0.ne' hs hxt
      (hgpos x v hv0) rfl (hLP x hxb v hv0) i j
  · rintro ⟨x, v, r⟩ ⟨hx, hv, hr⟩
    refine hth (Metric.mem_cthickening_of_dist_le _ (x, v, 0) _ _ ⟨hx, hv, rfl⟩ ?_)
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq, sub_zero]
    simp only [max_le_iff]
    exact ⟨ht₁.le, ht₁.le, abs_le.2 hr⟩

/-- A launch of speed `λ₀ = ρ₂ √c₀ / 2`, normalized for a metric `g ≥ c₀ |·|²`, has norm below
`ρ₂`. -/
theorem norm_lam_launch_lt {g : Form3D} {cg ρ₂ lam : ℝ} (hcg : 0 < cg)
    (hlow : ∀ x w, cg * ‖w‖ ^ 2 ≤ g x w w) (hlam : lam = ρ₂ * √cg / 2) (hρ₂ : 0 < ρ₂) (x : E3)
    {v : E3} (hv : v ≠ 0) : ‖lam • ((√(g x v v))⁻¹ • v)‖ < ρ₂ := by
  have hn := norm_pos_iff.2 hv
  have hscg : 0 < √cg := Real.sqrt_pos.2 hcg
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hν : √cg * ‖v‖ ≤ √(g x v v) := by
    rw [← Real.sqrt_sq hn.le, ← Real.sqrt_mul hcg.le]; exact Real.sqrt_le_sqrt (hlow x v)
  have hνp : 0 < √(g x v v) := lt_of_lt_of_le (by positivity) hν
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hlam0.le, norm_inv, Real.norm_of_nonneg hνp.le]
  calc lam * ((√(g x v v))⁻¹ * ‖v‖) ≤ lam * ((√cg * ‖v‖)⁻¹ * ‖v‖) := by gcongr
    _ = ρ₂ / 2 := by rw [hlam]; field_simp
    _ < ρ₂ := by linarith

/-- `‖w‖ |nrm w|_g = |w|_g`. -/
theorem norm_mul_sqrt_nrm (g : Form3D) (x : E3) {w : E3} (hw : w ≠ 0) :
    ‖w‖ * √(g x (nrm w) (nrm w)) = √(g x w w) := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hga : g x (nrm w) (nrm w) = (‖w‖⁻¹ * ‖w‖⁻¹) * g x w w := by
    simp only [nrm, map_smul, smul_apply, smul_eq_mul]; ring
  rw [hga, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (by positivity), ← mul_assoc,
    mul_inv_cancel₀ hwn.ne', one_mul]

/-- `V1-iii` on a chart: the chart amplitudes of `chartChordMaps` have `AmpBounds` with diagonal
value `δᵢⱼ` on a small ball, on both sheets, with one constant, for an exit time that is `C²` and
positive, and `A2`'s family and inverse exponential map. -/
theorem exists_ampBounds_chartAmp {G g : Form3D} {DΦ₂ : Weight} {exitT : E3 → E3 → ℝ}
    {e : OpenPartialHomeomorph E3 E3} {φ : E3 × E3 → ℝ → E3 × E3} {ψ : E3 × E3 → E3}
    {C S P : Set (E3 × E3)} {δ T cg ρ₂ : ℝ} {x₁ : E3} (hG : ContDiff ℝ 2 G)
    (hD : ContDiffOn ℝ 2 (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0))
    (hU : ∀ q τ, 0 ≤ τ → IsUnit (DΦ₂ q τ)) (hg : ContDiff ℝ 2 g) (hcg : 0 < cg)
    (hlow : ∀ x w, cg * ‖w‖ ^ 2 ≤ g x w w) (he : ContDiffOn ℝ ∞ e.symm e.target)
    (hiso : ∀ y ∈ e.target, ∀ a b : E3,
      g y a b = G (e.symm y) (fderiv ℝ e.symm y a) (fderiv ℝ e.symm y b))
    (hexit : ContDiff ℝ 2 (fun q : E3 × E3 => exitT q.1 q.2)) (hexit0 : ∀ z v, 0 < exitT z v)
    (hF : IsGeodesicFamily g univ C S δ T φ P) (hρ₂ : 0 < ρ₂) (hx₁ : x₁ ∈ e.target)
    (hψ : SmallInvExp x₁ ψ) (hPball : ∀ z ∈ ball x₁ ρ₂, ∀ w ∈ ball (0 : E3) ρ₂, (z, w) ∈ P)
    (hexp : ∀ z ∈ ball x₁ ρ₂, ∀ y ∈ ball x₁ ρ₂, (z, ψ (z, y)) ∈ P ∧ expMap g φ (z, ψ (z, y)) = y) :
    ∃ ρJ CJ : ℝ, 0 < ρJ ∧ ρJ ≤ ρ₂ ∧ 0 ≤ CJ ∧ ball x₁ ρJ ⊆ e.target ∧
      ∀ (b : Bool) (i j : Fin 3), AmpBounds x₁ ρJ CJ (if i = j then 1 else 0)
        (chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e b i j) := by
  have hφ := contDiffOn_geodesic_flow hF.isOpen_W hF.contDiffOn_g hF.coercive hF.isCompact_C
    hF.C_subset hF.δ_pos hF.ball_subset hF.isOpen_P hF.init hF.deriv hF.mem
  have hT : 0 < T := by linarith [hF.one_lt]
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 e.open_target x₁ hx₁
  set ρ₃ := min ε ρ₂ / 2
  have hρ₃ : 0 < ρ₃ := by positivity
  have hρ₃s : closedBall x₁ ρ₃ ⊆ e.target ∩ ball x₁ ρ₂ := fun x hx => by
    have h : dist x x₁ < min ε ρ₂ := lt_of_le_of_lt (mem_closedBall.1 hx) (by
      simp only [ρ₃]; linarith [lt_min hε hρ₂])
    exact ⟨hεt (mem_ball.2 (h.trans_le (min_le_left _ _))),
      mem_ball.2 (h.trans_le (min_le_right _ _))⟩
  set lam := ρ₂ * √cg / 2 with hlam
  have hlam0 : 0 < lam := by have := Real.sqrt_pos.2 hcg; positivity
  have hss : ∀ b : Bool, (if b then (1 : ℝ) else -1) * (if b then 1 else -1) = 1 := by
    intro b; cases b <;> norm_num
  have htube := fun (b : Bool) (i j : Fin 3) => exists_chartLaunchAmp_tube (DΦ₂ := DΦ₂)
    (exitT := exitT) hG hD hU hg hcg hlow he hiso hexit hexit0 hF.isOpen_P hφ hT hF.init hPball
    hlam hρ₂ (hss b) hρ₃s i j
  choose V t₁ ht₁ hVo hΨ hdiag hVlam hK using htube
  set t := (Finset.univ : Finset (Bool × Fin 3 × Fin 3)).inf' Finset.univ_nonempty
    (fun k => t₁ k.1 k.2.1 k.2.2)
  have ht : 0 < t := (Finset.lt_inf'_iff _).2 fun k _ => ht₁ _ _ _
  have htle : ∀ b i j, t ≤ t₁ b i j := fun b i j =>
    Finset.inf'_le (fun k : Bool × Fin 3 × Fin 3 => t₁ k.1 k.2.1 k.2.2) (Finset.mem_univ (b, i, j))
  obtain ⟨ρs, hρs, Hs⟩ := exists_invExp_bounds hψ
  set ρJ := min (min ρ₃ ρs) (t / 4)
  have hρJ : 0 < ρJ := lt_min (lt_min hρ₃ hρs) (by positivity)
  have hJ3 : ρJ ≤ ρ₃ := (min_le_left _ _).trans (min_le_left _ _)
  have hJs : ρJ ≤ ρs := (min_le_left _ _).trans (min_le_right _ _)
  have hJt : ρJ ≤ t / 4 := min_le_right _ _
  have hball3 : ball x₁ ρJ ⊆ e.target ∩ ball x₁ ρ₂ := fun x hx =>
    hρ₃s (ball_subset_closedBall (ball_subset_ball hJ3 hx))
  -- the maps along a pair of the ball
  have hdist : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρJ → p.2 ∈ ball x₁ ρJ → ‖p.2 - p.1‖ < 2 * ρJ :=
    fun p h1 h2 => by
      rw [← dist_eq_norm]
      calc dist p.2 p.1 ≤ dist p.2 x₁ + dist p.1 x₁ := dist_triangle_right _ _ _
        _ < ρJ + ρJ := add_lt_add (mem_ball.1 h2) (mem_ball.1 h1)
        _ = 2 * ρJ := by ring
  have hmemK : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρJ → p.2 ∈ ball x₁ ρJ → p.1 ≠ p.2 →
      nrm (ψ p) ∈ sphere (0 : E3) 1 ∧ ‖ψ p‖ ∈ Icc (-t) t := by
    intro p h1 h2 h3
    obtain ⟨-, -, hhi, -⟩ := Hs p (ball_subset_ball hJs h1) (ball_subset_ball hJs h2)
    have hψ0 := (invExp_launch_maps Hs p (ball_subset_ball hJs h1) (ball_subset_ball hJs h2)
      h3).1
    refine ⟨by rw [mem_sphere_zero_iff_norm, nrm]; exact norm_smul_inv_norm hψ0, ?_, ?_⟩
    · linarith [norm_nonneg (ψ p), ht]
    · linarith [hdist p h1 h2]
  have hall : ∀ (b : Bool) (i j : Fin 3), ∃ C, 0 ≤ C ∧ AmpBounds x₁ ρJ C (if i = j then 1 else 0)
      (chartAmp G DΦ₂ (chartChordMaps e g φ ψ exitT) e b i j) := by
    intro b i j
    have hKs : closedBall x₁ ρJ ×ˢ (sphere (0 : E3) 1 ×ˢ Icc (-t) t) ⊆ V b i j := fun q hq =>
      hK b i j ⟨closedBall_subset_closedBall hJ3 hq.1, hq.2.1,
        Icc_subset_Icc (by linarith [htle b i j]) (htle b i j) hq.2.2⟩
    refine ampBounds_of_launch (hVo b i j) (isCompact_sphere _ _) ht.le (by norm_num)
      (by norm_num) hKs (hΨ b i j) (hdiag b i j) ?_ ?_ hmemK
      (fun p h1 h2 h3 => (invExp_launch_maps Hs p (ball_subset_ball hJs h1)
        (ball_subset_ball hJs h2) h3).2.1)
      (fun p h1 h2 h3 => (invExp_launch_maps Hs p (ball_subset_ball hJs h1)
        (ball_subset_ball hJs h2) h3).2.2.1)
      (fun p h1 h2 h3 => (invExp_launch_maps Hs p (ball_subset_ball hJs h1)
        (ball_subset_ball hJs h2) h3).2.2.2.1)
      (fun p h1 h2 h3 => (invExp_launch_maps Hs p (ball_subset_ball hJs h1)
        (ball_subset_ball hJs h2) h3).2.2.2.2.1)
      (fun p h1 h2 h3 => (invExp_launch_maps Hs p (ball_subset_ball hJs h1)
        (ball_subset_ball hJs h2) h3).2.2.2.2.2)
    · intro x
      simp [chartAmp, vecAmp]
    · rintro ⟨x, x'⟩ h1 h2 h3
      have hψ0 := (invExp_launch_maps Hs (x, x') (ball_subset_ball hJs h1)
        (ball_subset_ball hJs h2) h3).1
      obtain ⟨hxt, hxb⟩ := hball3 h1
      obtain ⟨hxt', hxb'⟩ := hball3 h2
      obtain ⟨hP, hE⟩ := hexp x hxb x' hxb'
      have hq : ((x, nrm (ψ (x, x')), ‖ψ (x, x')‖) : L3) ∈ V b i j :=
        hKs ⟨ball_subset_closedBall h1, hmemK (x, x') h1 h2 h3⟩
      have hl := hVlam b i j _ hq
      simp only [abs_norm] at hl
      rw [norm_mul_sqrt_nrm g x hψ0] at hl
      have hpos : 0 < g x (ψ (x, x')) (ψ (x, x')) :=
        lt_of_lt_of_le (by have := norm_pos_iff.2 hψ0; positivity) (hlow x _)
      exact chartAmp_eq_chartLaunchAmp hF hlam0 hxt hxt' h3 hψ0 hpos hl.le hP
        (hPball x hxb _ (mem_ball_zero_iff.2 (norm_lam_launch_lt hcg hlow hlam hρ₂ x hψ0)))
        ((hF.flow_one hP).trans hE) b i j
  choose Cb hCb0 hCb using hall
  refine ⟨ρJ, ∑ k : Bool × Fin 3 × Fin 3, Cb k.1 k.2.1 k.2.2, hρJ,
    hJ3.trans ((div_le_self (lt_min hε hρ₂).le (by norm_num)).trans (min_le_right _ _)),
    Finset.sum_nonneg fun k _ => hCb0 _ _ _, fun x hx => (hball3 hx).1, fun b i j => ?_⟩
  exact AmpBounds.mono (hCb b i j) (Finset.single_le_sum
    (f := fun k : Bool × Fin 3 × Fin 3 => Cb k.1 k.2.1 k.2.2) (fun k _ => hCb0 _ _ _)
    (Finset.mem_univ (b, i, j)))

end ChartAmpSmooth

/-! ## `V1c` -/

section V1c

open scoped ContDiff
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D
open MathlibExt.Analysis.Scattering.ChordLaunchExitTime3D

/-- `AmpBounds` on a smaller ball. -/
theorem AmpBounds.anti_ball {x₁ : E3} {ρ ρ' C a : ℝ} {J : E3 × E3 → ℝ} (hJ : AmpBounds x₁ ρ C a J)
    (hρ : ρ' ≤ ρ) : AmpBounds x₁ ρ' C a J :=
  ⟨fun p h1 h2 h3 => hJ.smooth p (ball_subset_ball hρ h1) (ball_subset_ball hρ h2) h3,
    fun p h1 h2 => hJ.sub_le p (ball_subset_ball hρ h1) (ball_subset_ball hρ h2),
    fun p h1 h2 h3 => hJ.deriv_le p (ball_subset_ball hρ h1) (ball_subset_ball hρ h2) h3⟩

/-- A metric coercive at every point is `PointwiseCoercive`. -/
theorem pointwiseCoercive_of_isCoercive {G : Form3D} (h : ∀ x, IsCoercive (G x)) :
    PointwiseCoercive G := fun x => by
  obtain ⟨c, hc, hcu⟩ := h x
  exact ⟨c, hc, fun w => by rw [sq, ← mul_assoc]; exact hcu w⟩

/-- **`V1c`.** The exit times are #1642's `exists_smooth_launchChords` at the inner radius
`r_c - δ`; the amplitude bounds are `exists_ampBounds_chartAmp` for `A2`'s family, on a ball small
enough that its preimage lies in the ball where those exit times are exit times.

On steep pairs the amplitude reads the extended exit time of #1642 (the cut-off blend), not an
exit time: harmless, since `V2`'s kernel gives those pairs no weight, and the diagonal value and the
bounds hold for any `C²` positive exit time. -/
theorem v1c : V1cStatement := by
  intro G g₂ Dg₂ r₀ R' c₀ C M r_c ρ cg Cg Mg Kg p e g hS Fl hD hU φ ψ ρ₂ CJ₂ hA2 δ hδ hδr
  obtain ⟨exitT, σ, r, τmin, hσ, hr, hτ, hchords, hexit, hfloor⟩ :=
    exists_smooth_launchChords hS.c₀_pos hS.C_pos hS.M_nonneg hS.convex hS.bounds
      hS.smooth.smooth (pointwiseCoercive_of_isCoercive hS.smooth.coercive) hS.r₀_pos.le
      hS.norm_p hS.lt_R' hδ hδr
  obtain ⟨Cs, Ss, P, δF, T, hF, hρ₂, -, hψ, -, hball, hexp⟩ := hA2
  have hx₁ : e p ∈ e.target := e.map_source hS.chart.mem
  have hcont : ContinuousAt e.symm (e p) :=
    hS.chart.smooth_symm.continuousOn.continuousAt (e.open_target.mem_nhds hx₁)
  obtain ⟨ε, hε, hεs⟩ := Metric.continuousAt_iff.1 hcont r hr
  rw [e.left_inv hS.chart.mem] at hεs
  obtain ⟨ρJ, CJ, hρJ, hρJ2, hCJ, hsub, hAB⟩ := exists_ampBounds_chartAmp (exitT := exitT)
    (hS.smooth4.of_le (by norm_num)) hD hU (hS.good.smooth.of_le (by norm_num)) hS.good.c₀_pos
    hS.good.lower hS.chart.smooth_symm hS.chart.isometry hexit
    (fun z v => hτ.trans_le (hfloor z v)) hF hρ₂ hx₁ hψ (fun z hz w hw => (hball z hz w hw).1)
    hexp
  refine ⟨σ, min ρJ ε, CJ, exitT, hσ, lt_min hρJ hε, (min_le_left _ _).trans hρJ2, hCJ,
    (ball_subset_ball (min_le_left _ _)).trans hsub, ?_, hexit.continuous,
    fun z v => hτ.le.trans (hfloor z v),
    fun b i j => AmpBounds.anti_ball (hAB b i j) (min_le_left _ _)⟩
  unfold LaunchChordsOn
  refine hchords _ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_ball.2 (hεs (mem_ball.1 (ball_subset_ball (min_le_right _ _) hx)))

end V1c

end MathlibExt.Analysis.Scattering.VecThinCapAmp3D
