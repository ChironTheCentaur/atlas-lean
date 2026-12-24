/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
public import MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
public import MathlibExt.Analysis.Scattering.HabermanBrownCGO3D

/-!
# The CGO solutions solve the weak equation (AH93, CGO rung B)

B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded gradient*,
Forum Math. Sigma **3** (2015) e2, arXiv:1410.2201, Section 2.

Status: PARTIAL (first push: realisation bundle, linear `L⁶` bound, sign-corrected CGO solution).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D

open MeasureTheory Real Set Metric SchwartzMap FourierTransform Filter Topology LineDeriv
open scoped ENNReal NNReal SchwartzMap InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.HabermanCGORealise3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the realisation bundle and the linear `L⁶` bound -/

section Realise

/-- The six clauses of `exists_habH1Realise6`: `Φ ψ`, `DΦ m ψ` realise `ψ ∈ Ẋ^{1/2}_ζ` as an
`H¹_loc ∩ L⁶_loc` function with weak derivatives. -/
def HabRealise6 (τ : ℝ) (F : HabFrame) (Φ : HabXDotSp τ F → R3 → ℂ)
    (DΦ : R3 → HabXDotSp τ F → R3 → ℂ) : Prop :=
  (∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u) ∧
  (∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ))) ∧
  (∀ χ : R3 → ℂ, Continuous χ → HasCompactSupport χ →
    ∃ L : HabXDotSp τ F →L[ℂ] Lp ℂ 2 (volume : Measure R3),
      ∀ ψ, L ψ =ᵐ[volume] fun x => χ x * Φ ψ x) ∧
  (∀ (m : R3) (χ : R3 → ℂ), Continuous χ → HasCompactSupport χ →
    ∃ L : HabXDotSp τ F →L[ℂ] Lp ℂ 2 (volume : Measure R3),
      ∀ ψ, L ψ =ᵐ[volume] fun x => χ x * DΦ m ψ x) ∧
  (∀ (ψ : HabXDotSp τ F) (m : R3) (θ : R3 → ℂ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ → HasCompactSupport θ →
      ∫ x, Φ ψ x * fderiv ℝ θ x m = -∫ x, DΦ m ψ x * θ x) ∧
  (∀ (ψ : HabXDotSp τ F) (χ : R3 → ℂ), Continuous χ → HasCompactSupport χ →
    MemLp (fun x => χ x * Φ ψ x) 6 volume)

theorem exists_habRealise6 {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) :
    ∃ Φ DΦ, HabRealise6 τ F Φ DΦ :=
  exists_habH1Realise6 hτ F

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- **Linear `L⁶` bound for a smooth cut-off.** `‖η Φψ‖_{L⁶} ≤ c ‖ψ‖_{Ẋ^{1/2}_ζ}`. -/
theorem eLpNorm_six_smooth_le (hR : HabRealise6 τ F Φ DΦ) {η : R3 → ℂ}
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ψ, eLpNorm (fun x => η x * Φ ψ x) 6 volume ≤ ENNReal.ofReal (c * ‖ψ‖) := by
  obtain ⟨hΦu, hDΦu, hL, hDL, -, -⟩ := hR
  have hηg : Continuous fun x => (‖fderiv ℝ η x‖ : ℂ) :=
    Complex.continuous_ofReal.comp ((hη.continuous_fderiv (by simp)).norm)
  have hηgc : HasCompactSupport fun x => (‖fderiv ℝ η x‖ : ℂ) :=
    (hηc.fderiv (𝕜 := ℝ)).norm.comp_left Complex.ofReal_zero
  obtain ⟨L₀, hL₀⟩ := hL η hη.continuous hηc
  obtain ⟨Lg, hLg⟩ := hL _ hηg hηgc
  choose Li hLi using fun i : Fin 3 => hDL (unitE i) η hη.continuous hηc
  set C : ℝ≥0 := SNormLESNormFDerivOfEqConst ℂ (volume : Measure R3) 2
  let Bf : HabXDotSp τ F → ℝ := fun ψ => C * (∑ i, ‖Li i ψ‖ + ‖Lg ψ‖)
  have hBf : Continuous Bf := continuous_const.mul
    ((continuous_finsetSum _ fun i _ => (Li i).continuous.norm).add Lg.continuous.norm)
  have hsch : ∀ u : 𝓢(R3, ℂ), eLpNorm (L₀ (habEmbedDot τ F u)) 6 volume ≤
      ENNReal.ofReal (Bf (habEmbedDot τ F u)) := by
    intro u
    have e0 : (L₀ (habEmbedDot τ F u) : R3 → ℂ) =ᵐ[volume] fun x => η x * u x := by
      filter_upwards [hL₀ (habEmbedDot τ F u), hΦu u] with x h1 h2; rw [h1, h2]
    have ei : ∀ i, eLpNorm (fun x => η x * (∂_{unitE i} u : 𝓢(R3, ℂ)) x) 2 volume =
        ENNReal.ofReal ‖Li i (habEmbedDot τ F u)‖ := by
      intro i
      rw [← eLpNorm_Lp_two]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hLi i (habEmbedDot τ F u), hDΦu (unitE i) u] with x h1 h2
      rw [h1, h2]
    have eg : eLpNorm (fun x => (‖fderiv ℝ η x‖ : ℂ) * u x) 2 volume =
        ENNReal.ofReal ‖Lg (habEmbedDot τ F u)‖ := by
      rw [← eLpNorm_Lp_two]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hLg (habEmbedDot τ F u), hΦu u] with x h1 h2
      rw [h1, h2]
    rw [eLpNorm_congr_ae e0]
    refine (eLpNorm_six_cutoff_le η hη hηc u).trans (le_of_eq ?_)
    simp only [ei, eg, Bf]
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_add
      (Finset.sum_nonneg fun i _ => norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun i _ => norm_nonneg _]
  have hle : ∀ ψ, eLpNorm (L₀ ψ) 6 volume ≤ ENNReal.ofReal (Bf ψ) := by
    intro ψ
    obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.mp ((denseRange_habEmbedDot τ F) ψ)
    choose u hu using hw
    have hut : Tendsto (fun n => habEmbedDot τ F (u n)) atTop (𝓝 ψ) := by
      simpa only [hu] using hwt
    have hL₀t := (L₀.continuous.tendsto ψ).comp hut
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL₀t).exists_seq_tendsto_ae
    have hfat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 6)
      (f := fun k => (L₀ (habEmbedDot τ F (u (ns k))) : R3 → ℂ))
      (fun k => Lp.aestronglyMeasurable _) _ (Lp.aestronglyMeasurable (L₀ ψ)) hae
    have hBt : Tendsto (fun k => ENNReal.ofReal (Bf (habEmbedDot τ F (u (ns k))))) atTop
        (𝓝 (ENNReal.ofReal (Bf ψ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((hBf.tendsto ψ).comp (hut.comp hns.tendsto_atTop))
    refine hfat.trans ?_
    rw [← hBt.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun k => hsch (u (ns k)))
  refine ⟨C * (∑ i, ‖Li i‖ + ‖Lg‖), by positivity, fun ψ => ?_⟩
  rw [← eLpNorm_congr_ae (hL₀ ψ)]
  refine (hle ψ).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [Bf, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
  rw [add_mul, Finset.sum_mul]
  gcongr with i
  · exact (Li i).le_opNorm ψ
  · exact Lg.le_opNorm ψ

/-- **Linear `L⁶` bound** for a continuous compactly supported cut-off `χ`:
`‖χ Φψ‖_{L⁶} ≤ c ‖ψ‖`. -/
theorem eLpNorm_six_le_of_realise (hR : HabRealise6 τ F Φ DΦ) {χ : R3 → ℂ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ψ, eLpNorm (fun x => χ x * Φ ψ x) 6 volume ≤ ENNReal.ofReal (c * ‖ψ‖) := by
  obtain ⟨η, hη, hηc, hχη⟩ := exists_cutoff_one hχc
  obtain ⟨c, hc, hb⟩ := eLpNorm_six_smooth_le hR hη hηc
  obtain ⟨K, hK⟩ := hχ.bounded_above_of_compact_support hχc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨K * c, by positivity, fun ψ => ?_⟩
  have heq : (fun x => χ x * Φ ψ x) = fun x => χ x * (η x * Φ ψ x) := by
    funext x; rw [← mul_assoc, hχη]
  rw [heq]
  obtain ⟨L, hL⟩ := hR.2.2.1 χ hχ hχc
  have hm : AEStronglyMeasurable (fun x => χ x * (η x * Φ ψ x)) volume := by
    rw [← heq]; exact (Lp.aestronglyMeasurable (L ψ)).congr (hL ψ)
  calc eLpNorm (fun x => χ x * (η x * Φ ψ x)) 6 volume
      ≤ ENNReal.ofReal K * eLpNorm (fun x => η x * Φ ψ x) 6 volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall fun x => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)) 6
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (c * ‖ψ‖) := by gcongr; exact hb ψ
    _ = ENNReal.ofReal (K * c * ‖ψ‖) := by
        rw [← ENNReal.ofReal_mul hK0, mul_assoc]

end Realise


/-! ## Section 2: the CGO solution with the correct sign

`exists_habCGO_sol` (rung A) solves `Δ_ζ ψ = -q(1 + ψ)`: on `ψ = ι u` its identity reads
`∫ conj(Δ_ζ u) θ = -⟨q, θ(1 + conj u)⟩`. For `v = e^{x·ζ}(1 + ψ)` to solve `Δv = q v` (the
equation of `HabWeakSolR`) the source and the multiplier enter with `+`. -/

section SignP

/-- `B'(ψ, w) = B w (J ψ)` (no sign). -/
def habSesqOfBilinP (τ : ℝ) (F : HabFrame) (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ) :
    HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ :=
  B.flip.comp (habConjDot τ F)

theorem habSesqOfBilinP_apply (τ : ℝ) (F : HabFrame)
    (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ) (ψ w : HabXDotSp τ F) :
    habSesqOfBilinP τ F B ψ w = B w (habConjDot τ F ψ) := rfl

theorem norm_habSesqOfBilinP_le (τ : ℝ) (F : HabFrame)
    (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ) : ‖habSesqOfBilinP τ F B‖ ≤ ‖B‖ := by
  calc ‖B.flip.comp (habConjDot τ F)‖ ≤ ‖B.flip‖ * ‖habConjDot τ F‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖B.flip‖ * 1 := by gcongr; exact norm_habConjDot_le τ F
    _ = ‖B‖ := by rw [mul_one, ContinuousLinearMap.opNorm_flip]

/-- A fixed point `ψ = Δ_ζ⁻¹ ℓ + Δ_ζ⁻¹ B'(ψ, ·)` satisfies the `+` identity. -/
theorem habCGO_identityP_of_fixed (τ : ℝ) (F : HabFrame)
    (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ) (ℓ : StrongDual ℂ (HabXDotSp τ F))
    (ψ : HabXDotSp τ F)
    (hψ : ψ = habCGOSrcDot τ F ℓ + habCGOOpDot τ F (habSesqOfBilinP τ F B) ψ) (w : HabXDotSp τ F) :
    ⟪habPhaseDot τ F ψ, w⟫_ℂ = ℓ w + B w (habConjDot τ F ψ) := by
  have hfix := (habCGO_fixed_iff (habPhaseDot τ F) (habSesqOfBilinP τ F B) ℓ ψ).mp
    (by rwa [habCGOSrcDot, habCGOOpDot] at hψ) ((habPhaseDot τ F).symm w)
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.inner_map_eq_flip] at hfix
  rw [hfix, habSesqOfBilinP_apply]

/-- **The CGO solution with the correct sign (Haberman Section 2).** As `exists_habCGO_sol`, but
`⟪σ ψ, ι θ⟫ = ⟨q_a, θ⟩ + B (ι θ) (J ψ)`, i.e. `Δ_ζ ψ = q_a (1 + ψ)` tested against `θ`. -/
theorem exists_habCGO_solP {a : R3 → R3} (hac : HasCompactSupport a) (ha : Integrable a)
    (ha2 : Integrable fun x => ‖a x‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabPotSmall τ F a (ENNReal.ofReal (ε ^ 2)) → HabMulSmall τ F a (ENNReal.ofReal (ε ^ 2)) →
      ∃ (ψ : HabXDotSp τ F) (B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ),
        (∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
          habPotForm a (fun x => u x * v x)) ∧
        ‖B‖ ≤ C * ε ∧ ‖ψ‖ ≤ 2 * (C * ε) ∧
        ∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ F ψ, habEmbedDot τ F θ⟫_ℂ =
          habPotForm a θ + B (habEmbedDot τ F θ) (habConjDot τ F ψ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_habPotDual_dot hac ha ha2
  obtain ⟨C₂, hC₂, h₂⟩ := exists_habPotBilin_dot hac ha ha2
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun τ hτ F ε hε hCε hp hm => ?_⟩
  obtain ⟨ℓ, hℓ, hℓu⟩ := h₁ τ hτ F ε hε hp
  obtain ⟨B, hB, hBu⟩ := h₂ τ hτ F ε hε hm
  have hB' : ‖B‖ ≤ max C₁ C₂ * ε :=
    hB.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
  have hℓ' : ‖ℓ‖ ≤ max C₁ C₂ * ε :=
    hℓ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
  have hS : ‖habSesqOfBilinP τ F B‖ ≤ 1 / 2 :=
    (norm_habSesqOfBilinP_le τ F B).trans (hB'.trans hCε)
  obtain ⟨ψ, hψ, hψn⟩ := exists_habCGO_fixed_dot τ F hS ℓ
  refine ⟨ψ, B, hBu, hB', hψn.trans (by linarith), fun θ => ?_⟩
  rw [habCGO_identityP_of_fixed τ F B ℓ ψ hψ, hℓu]

end SignP

end MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
