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

/-! ## Section 3: pairings of the realised functions, continuous in `ψ` -/

section Pair

theorem holderTriple_362 : ENNReal.HolderTriple 3 6 2 := ⟨by
  rw [show (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) by norm_num,
    show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by norm_num,
    show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
  congr 1
  rw [← NNReal.coe_inj]
  push_cast
  norm_num⟩

theorem holderTriple_221 : ENNReal.HolderTriple 2 2 1 := ⟨by
  rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_add, inv_one]
  rw [show (2 : ℝ≥0)⁻¹ + 2⁻¹ = 1 by rw [← NNReal.coe_inj]; push_cast; norm_num]
  simp⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

omit [NormedSpace ℂ X] in
/-- An additive `I` with `‖I ψ‖ ≤ M ‖ψ‖` is continuous. -/
theorem continuous_of_sub_bound (I : X → ℂ) (hsub : ∀ ψ ψ', I (ψ' - ψ) = I ψ' - I ψ) (M : ℝ)
    (hb : ∀ ψ, ‖I ψ‖ ≤ M * ‖ψ‖) : Continuous I := by
  have h0 : I 0 = 0 := by simpa using hsub 0 0
  have hneg : ∀ ψ, I (-ψ) = -I ψ := fun ψ => by simpa [h0] using hsub ψ 0
  let f : X →+ ℂ :=
    { toFun := I
      map_zero' := h0
      map_add' := fun ψ ψ' => by
        have := hsub (-ψ') ψ
        rw [sub_neg_eq_add, hneg] at this
        rw [this, sub_neg_eq_add] }
  exact AddMonoidHomClass.continuous_of_bound f M hb

/-- **Pairing with an `L²` function of compact support.** If every cut-off `χ H ψ` is given by a
bounded operator into `L²`, then `ψ ↦ ∫ k H ψ` is continuous and each integrand integrable, for
`k ∈ L²` with compact support. -/
theorem pair_L2 {H : X → R3 → ℂ}
    (hH : ∀ χ : R3 → ℂ, Continuous χ → HasCompactSupport χ →
      ∃ L : X →L[ℂ] Lp ℂ 2 (volume : Measure R3), ∀ ψ, L ψ =ᵐ[volume] fun x => χ x * H ψ x)
    {k : R3 → ℂ} (hk : MemLp k 2 volume) (hks : HasCompactSupport k) :
    (Continuous fun ψ => ∫ x, k x * H ψ x) ∧ ∀ ψ, Integrable fun x => k x * H ψ x := by
  obtain ⟨η, hη, hηc, hkη⟩ := exists_cutoff_one hks
  obtain ⟨L, hL⟩ := hH η hη.continuous hηc
  have hae : ∀ ψ, (fun x => k x * H ψ x) =ᵐ[volume]
      fun x => (L ψ : R3 → ℂ) x * (hk.toLp k : R3 → ℂ) x := by
    intro ψ
    filter_upwards [hL ψ, hk.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    have := hkη x
    linear_combination (-(H ψ x)) * this
  refine ⟨?_, fun ψ => ?_⟩
  · have e : (fun ψ => ∫ x, k x * H ψ x) =
        fun ψ => ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2).flip (hk.toLp k) (L ψ) := by
      funext ψ
      rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
      exact integral_congr_ae (hae ψ)
    rw [e]
    exact (ContinuousLinearMap.continuous _).comp L.continuous
  · exact ((Lp.memLp (L ψ)).integrable_mul (Lp.memLp (hk.toLp k))).congr (hae ψ).symm

/-- The cut-off realisation is linear a.e. -/
theorem ae_cut_sub {H : X → R3 → ℂ} {χ : R3 → ℂ} {L : X →L[ℂ] Lp ℂ 2 (volume : Measure R3)}
    (hL : ∀ ψ, L ψ =ᵐ[volume] fun x => χ x * H ψ x) (ψ ψ' : X) :
    (fun x => χ x * H (ψ' - ψ) x) =ᵐ[volume] fun x => χ x * H ψ' x - χ x * H ψ x := by
  filter_upwards [hL (ψ' - ψ), hL ψ', hL ψ, Lp.coeFn_sub (L ψ') (L ψ)] with x h1 h2 h3 h4
  rw [← h1, map_sub, h4, Pi.sub_apply, h2, h3]

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- **The `L⁶` pairing** `ψ ↦ ∫ |a|² c Φψ` (`a ∈ L² ∩ L³`, `c` continuous with compact support)
is continuous, with integrable integrands (Hölder `L² · L³ · L⁶`). -/
theorem pair_L6 (hR : HabRealise6 τ F Φ DΦ) {a : R3 → R3} (ham : AEStronglyMeasurable a volume)
    (ha2 : MemLp a 2 volume) (ha3 : MemLp a 3 volume) {c : R3 → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) :
    (Continuous fun ψ => ∫ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * (c x * Φ ψ x)) ∧
      ∀ ψ, Integrable fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (c x * Φ ψ x) := by
  obtain ⟨c₀, hc₀, hb⟩ := eLpNorm_six_le_of_realise hR hc hcs
  obtain ⟨L, hL⟩ := hR.2.2.1 c hc hcs
  have hm : ∀ ψ, AEStronglyMeasurable (fun x => c x * Φ ψ x) volume :=
    fun ψ => (Lp.aestronglyMeasurable (L ψ)).congr (hL ψ)
  have hGm : ∀ ψ, AEStronglyMeasurable (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (c x * Φ ψ x)) volume :=
    fun ψ => ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (ham.norm.pow 2))).mul (hm ψ)
  have hbd : ∀ ψ, eLpNorm (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (c x * Φ ψ x)) 1 volume ≤
      eLpNorm a 2 volume * (eLpNorm a 3 volume * ENNReal.ofReal (c₀ * ‖ψ‖)) := by
    intro ψ
    have h1 : eLpNorm (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (c x * Φ ψ x)) 1 volume ≤
        eLpNorm (fun x => ‖a x‖ * (‖a x‖ * ‖c x * Φ ψ x‖)) 1 volume := by
      refine eLpNorm_mono (hGm ψ) fun x => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      ring_nf; rfl
    have h2 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
      (μ := volume) (fun r s : ℝ => r * s) 1 continuous_mul ham.norm
      (ham.norm.mul (hm ψ).norm) (Eventually.of_forall fun x => by simp [norm_mul])
      (hpqr := holderTriple_221)
    have h3 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 3) (q := 6) (r := 2)
      (μ := volume) (fun r s : ℝ => r * s) 1 continuous_mul ham.norm
      (hm ψ).norm (Eventually.of_forall fun x => by simp [norm_mul])
      (hpqr := holderTriple_362)
    simp only [ENNReal.coe_one, one_mul] at h2 h3
    rw [eLpNorm_norm _ ham] at h2 h3
    rw [eLpNorm_norm _ (hm ψ)] at h3
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ eLpNorm a 2 volume * (eLpNorm a 3 volume * eLpNorm (fun x => c x * Φ ψ x) 6 volume) := by
          gcongr; exact h3
      _ ≤ _ := by gcongr; exact hb ψ
  have hint : ∀ ψ, Integrable fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (c x * Φ ψ x) := by
    intro ψ
    refine memLp_one_iff_integrable.mp ((hbd ψ).trans_lt ?_)
    exact ENNReal.mul_lt_top ha2 (ENNReal.mul_lt_top ha3 ENNReal.ofReal_lt_top)
  refine ⟨?_, hint⟩
  set A : ℝ := (eLpNorm a 2 volume * eLpNorm a 3 volume).toReal
  refine continuous_of_sub_bound _ (fun ψ ψ' => ?_) (A * c₀) (fun ψ => ?_)
  · rw [← integral_sub (hint ψ') (hint ψ)]
    refine integral_congr_ae ?_
    filter_upwards [ae_cut_sub hL ψ ψ'] with x hx
    rw [hx]; ring
  · have e1 := (eNorm_integral_le_lintegral_eNorm
      (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (c x * Φ ψ x))).trans
      ((eLpNorm_one_eq_lintegral_eNorm (hGm ψ)).symm.le.trans (hbd ψ))
    rw [← mul_assoc, ← ofReal_norm] at e1
    have hfin : eLpNorm a 2 volume * eLpNorm a 3 volume ≠ ∞ := ENNReal.mul_ne_top ha2.ne ha3.ne
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at e1
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp e1
    calc _ ≤ _ := this
      _ = A * c₀ * ‖ψ‖ := by ring

end Pair

/-! ## Section 4: the plane wave `e^{x·ζ}` and coordinates -/

section Exp

/-- `x ↦ x·ζ = ∑ⱼ ζⱼ xⱼ` as a real-linear map `ℝ³ → ℂ`. -/
def habZetaL (τ : ℝ) (F : HabFrame) : R3 →L[ℝ] ℂ :=
  ∑ j, habZeta τ F j • (Complex.ofRealCLM.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ))

theorem habZetaL_apply (τ : ℝ) (F : HabFrame) (x : R3) :
    habZetaL τ F x = ∑ j, habZeta τ F j * (x j : ℂ) := by
  simp [habZetaL]

theorem habZetaL_unitE (τ : ℝ) (F : HabFrame) (m : Fin 3) :
    habZetaL τ F (unitE m) = habZeta τ F m := by
  rw [habZetaL_apply]
  simp [unitE, apply_ite, Finset.sum_ite_eq']

/-- A real-linear functional on `ℝ³` in coordinates. -/
theorem clm_apply_eq_sum (L : R3 →L[ℝ] ℂ) (w : R3) : L w = ∑ m, (w m : ℂ) * L (unitE m) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.real_smul]; rfl

theorem real_clm_apply_eq_sum (L : R3 →L[ℝ] ℝ) (w : R3) : L w = ∑ m, w m * L (unitE m) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    smul_eq_mul]
  rfl

/-- `ζ · ζ = 0`. -/
theorem sum_habZeta_sq (τ : ℝ) (F : HabFrame) : ∑ m, habZeta τ F m ^ 2 = 0 := by
  have h1 := real_inner_eq_sum F.e1 F.e1
  have h2 := real_inner_eq_sum F.e2 F.e2
  have h12 := real_inner_eq_sum F.e1 F.e2
  rw [real_inner_self_eq_norm_sq, F.norm_e1] at h1
  rw [real_inner_self_eq_norm_sq, F.norm_e2] at h2
  rw [F.inner_e1_e2] at h12
  simp only [Fin.sum_univ_three] at h1 h2 h12 ⊢
  apply Complex.ext <;> simp [habZeta, sq, Complex.mul_re, Complex.mul_im]
  · linear_combination (-τ ^ 2) * h1 + τ ^ 2 * h2
  · linear_combination (2 * τ ^ 2) * h12

/-- The plane wave `e^{x·ζ}`. -/
def habCGOExp (τ : ℝ) (F : HabFrame) (x : R3) : ℂ := Complex.exp (∑ j, habZeta τ F j * (x j : ℂ))

theorem habCGOExp_eq (τ : ℝ) (F : HabFrame) :
    habCGOExp τ F = fun x => Complex.exp (habZetaL τ F x) := by
  funext x; rw [habCGOExp, habZetaL_apply]

theorem hasFDerivAt_habCGOExp (τ : ℝ) (F : HabFrame) (x : R3) :
    HasFDerivAt (habCGOExp τ F) (habCGOExp τ F x • habZetaL τ F) x := by
  rw [habCGOExp_eq]
  exact (Complex.hasDerivAt_exp _).comp_hasFDerivAt x (habZetaL τ F).hasFDerivAt

theorem contDiff_habCGOExp (τ : ℝ) (F : HabFrame) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (habCGOExp τ F) := by
  rw [habCGOExp_eq]
  exact Complex.contDiff_exp.comp (habZetaL τ F).contDiff

theorem fderiv_habCGOExp_unitE (τ : ℝ) (F : HabFrame) (x : R3) (m : Fin 3) :
    fderiv ℝ (habCGOExp τ F) x (unitE m) = habCGOExp τ F x * habZeta τ F m := by
  rw [(hasFDerivAt_habCGOExp τ F x).fderiv, smul_apply, habZetaL_unitE,
    smul_eq_mul]

/-- `∂ₘ (e^{x·ζ} φ) = e^{x·ζ} (ζₘ φ + ∂ₘ φ)`. -/
theorem fderiv_exp_mul (τ : ℝ) (F : HabFrame) {φ : R3 → ℂ} (hφ : Differentiable ℝ φ) (x : R3)
    (m : Fin 3) :
    fderiv ℝ (fun y => habCGOExp τ F y * φ y) x (unitE m) =
      habCGOExp τ F x * (habZeta τ F m * φ x + fderiv ℝ φ x (unitE m)) := by
  rw [fderiv_fun_mul (hasFDerivAt_habCGOExp τ F x).differentiableAt (hφ x)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderiv_habCGOExp_unitE]
  ring

end Exp

/-! ## Section 5: the CGO identity in integral form (density) -/

section Ident

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

/-- The Schwartz test `conj χ` of a smooth compactly supported `χ`. -/
def conjTest {χ : R3 → ℂ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    𝓢(R3, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => conj (χ x))
    (hχc.comp_left (map_zero (starRingEnd ℂ)))
    (Complex.conjCLE.contDiff.comp hχ)

theorem conjTest_apply {χ : R3 → ℂ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (x : R3) : conjTest hχ hχc x = conj (χ x) := rfl

theorem continuous_fderiv_apply {χ : R3 → ℂ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (v : R3) : Continuous fun x => fderiv ℝ χ x v :=
  (hχ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_fderiv_apply {χ : R3 → ℂ} (hχc : HasCompactSupport χ) (v : R3) :
    HasCompactSupport fun x => fderiv ℝ χ x v :=
  show HasCompactSupport ((fun L : R3 →L[ℝ] ℂ => L v) ∘ fderiv ℝ χ) from
    (hχc.fderiv (𝕜 := ℝ)).comp_left (by simp)

/-- `Δ_ζ u = ∑ₘ (∂ₘ∂ₘ u + 2 ζₘ ∂ₘ u)`. -/
theorem habDeltaZeta_apply_sum (u : 𝓢(R3, ℂ)) (x : R3) :
    habDeltaZeta τ F u x = ∑ m, ((∂_{unitE m} (∂_{unitE m} u) : 𝓢(R3, ℂ)) x +
      2 * habZeta τ F m * (∂_{unitE m} u : 𝓢(R3, ℂ)) x) := by
  have hb : ∀ m, (EuclideanSpace.basisFun (Fin 3) ℝ) m = unitE m := fun m => by
    rw [EuclideanSpace.basisFun_apply]; rfl
  rw [habDeltaZeta, laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [hb, add_apply, sub_apply, smul_apply, sum_apply, smul_eq_mul, Finset.sum_add_distrib]
  rw [lineDerivOp_apply_eq_fderiv, lineDerivOp_apply_eq_fderiv,
    clm_apply_eq_sum (fderiv ℝ u x) F.e1, clm_apply_eq_sum (fderiv ℝ u x) F.e2]
  simp only [lineDerivOp_apply_eq_fderiv, Finset.mul_sum, ← Finset.sum_sub_distrib,
    add_sub_assoc]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [habZeta]
  push_cast
  ring

theorem integrable_cont_mul {g h : R3 → ℂ} (hg : Continuous g) (hh : Continuous h)
    (hs : HasCompactSupport h) : Integrable fun x => g x * h x :=
  (hg.mul hh).integrable_of_hasCompactSupport hs.mul_left

/-- **The `Δ_ζ` pairing on Schwartz functions, first-order form.** -/
theorem integral_habDeltaZeta_mul (u : 𝓢(R3, ℂ)) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) :
    ∫ x, habDeltaZeta τ F u x * χ x = ∑ m, ∫ x, (2 * habZeta τ F m * χ x -
      fderiv ℝ χ x (unitE m)) * (∂_{unitE m} u : 𝓢(R3, ℂ)) x := by
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hdχ := fun m => continuous_fderiv_apply hχ (unitE m)
  have hdχc := fun m => hasCompactSupport_fderiv_apply hχc (unitE m)
  simp_rw [habDeltaZeta_apply_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun m _ => ?_]
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := χ) (g := ⇑(∂_{unitE m} u : 𝓢(R3, ℂ))) (v := unitE m)
      (integrable_cont_mul (∂_{unitE m} u : 𝓢(R3, ℂ)).continuous (hdχ m) (hdχc m) |>.congr
        (Eventually.of_forall fun x => mul_comm _ _))
      (integrable_cont_mul (∂_{unitE m} (∂_{unitE m} u) : 𝓢(R3, ℂ)).continuous hχ.continuous hχc
        |>.congr (Eventually.of_forall fun x => by
          simp only [lineDerivOp_apply_eq_fderiv (unitE m) (∂_{unitE m} u)]; ring))
      (integrable_cont_mul (∂_{unitE m} u : 𝓢(R3, ℂ)).continuous hχ.continuous hχc |>.congr
        (Eventually.of_forall fun x => mul_comm _ _))
      (fun x _ => hχd x) (fun x _ => (∂_{unitE m} u : 𝓢(R3, ℂ)).differentiableAt)
    simp only [← lineDerivOp_apply_eq_fderiv] at hibp
    have i1 : Integrable fun x => χ x * (∂_{unitE m} (∂_{unitE m} u) : 𝓢(R3, ℂ)) x :=
      (integrable_cont_mul (∂_{unitE m} (∂_{unitE m} u) : 𝓢(R3, ℂ)).continuous hχ.continuous hχc
        |>.congr (Eventually.of_forall fun x => mul_comm _ _))
    have i2 : Integrable fun x => 2 * habZeta τ F m * χ x * (∂_{unitE m} u : 𝓢(R3, ℂ)) x :=
      ((integrable_cont_mul (∂_{unitE m} u : 𝓢(R3, ℂ)).continuous hχ.continuous hχc).const_mul
        (2 * habZeta τ F m)).congr (Eventually.of_forall fun x => by ring)
    have i3 : Integrable fun x => fderiv ℝ χ x (unitE m) * (∂_{unitE m} u : 𝓢(R3, ℂ)) x :=
      (integrable_cont_mul (∂_{unitE m} u : 𝓢(R3, ℂ)).continuous (hdχ m) (hdχc m)).congr
        (Eventually.of_forall fun x => mul_comm _ _)
    calc _ = ∫ x, (χ x * (∂_{unitE m} (∂_{unitE m} u) : 𝓢(R3, ℂ)) x +
          2 * habZeta τ F m * χ x * (∂_{unitE m} u : 𝓢(R3, ℂ)) x) :=
          integral_congr_ae (Eventually.of_forall fun x => by ring)
      _ = _ := by rw [integral_add i1 i2, hibp]
      _ = ∫ x, (2 * habZeta τ F m * χ x * (∂_{unitE m} u : 𝓢(R3, ℂ)) x -
          fderiv ℝ χ x (unitE m) * (∂_{unitE m} u : 𝓢(R3, ℂ)) x) := by
          rw [integral_sub i2 i3]; ring
      _ = _ := integral_congr_ae (Eventually.of_forall fun x => by ring)
  · exact ((integrable_cont_mul (∂_{unitE m} (∂_{unitE m} u) : 𝓢(R3, ℂ)).continuous
      hχ.continuous hχc).add ((integrable_cont_mul (∂_{unitE m} u : 𝓢(R3, ℂ)).continuous
      hχ.continuous hχc).const_mul (2 * habZeta τ F m))).congr
      (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)

theorem memLp_two_cont {k : R3 → ℂ} (hk : Continuous k) (hks : HasCompactSupport k) :
    MemLp k 2 volume := hk.memLp_of_hasCompactSupport hks

/-- **Identity S**: `conj ⟪σψ, ι(conj χ)⟫ = ∑ₘ ∫ (2ζₘ χ - ∂ₘχ) DΦₘψ` for every `ψ ∈ Ẋ^{1/2}_ζ`
(Schwartz case by integration by parts, then density). -/
theorem habS_identity (hR : HabRealise6 τ F Φ DΦ) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) (ψ : HabXDotSp τ F) :
    conj ⟪habPhaseDot τ F ψ, habEmbedDot τ F (conjTest hχ hχc)⟫_ℂ =
      ∑ m, ∫ x, (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) * DΦ (unitE m) ψ x := by
  have hk : ∀ m : Fin 3, Continuous fun x => 2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m) :=
    fun m => (continuous_const.mul hχ.continuous).sub (continuous_fderiv_apply hχ _)
  have hks : ∀ m : Fin 3,
      HasCompactSupport fun x => 2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m) :=
    fun m => hχc.mul_left.sub (hasCompactSupport_fderiv_apply hχc _)
  have hG : Continuous fun ψ : HabXDotSp τ F =>
      conj ⟪habPhaseDot τ F ψ, habEmbedDot τ F (conjTest hχ hχc)⟫_ℂ :=
    Complex.continuous_conj.comp ((habPhaseDot τ F).continuous.inner continuous_const)
  have hH : Continuous fun ψ : HabXDotSp τ F =>
      ∑ m, ∫ x, (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) * DΦ (unitE m) ψ x :=
    continuous_finsetSum _ fun m _ =>
      (pair_L2 (hR.2.2.2.1 (unitE m)) (memLp_two_cont (hk m) (hks m)) (hks m)).1
  have := (denseRange_habEmbedDot τ F).equalizer hG hH (funext fun u => ?_)
  · exact congrFun this ψ
  simp only [Function.comp_apply]
  rw [← inner_toLp_habDeltaZeta, SchwartzMap.inner_toL2_toL2_eq _ _ volume, ← integral_conj]
  have e1 : ∀ x, conj ⟪habDeltaZeta τ F u x, conjTest hχ hχc x⟫_ℂ = habDeltaZeta τ F u x * χ x := by
    intro x
    rw [RCLike.inner_apply', conjTest_apply, map_mul, Complex.conj_conj, Complex.conj_conj]
  simp_rw [e1]
  rw [integral_habDeltaZeta_mul u hχ hχc]
  refine Finset.sum_congr rfl fun m _ => integral_congr_ae ?_
  filter_upwards [hR.2.1 (unitE m) u] with x hx
  rw [hx]

/-- `⟨q_a, conj w⟩ = conj ⟨q_a, w⟩` for differentiable `w`. -/
theorem habPotForm_conj (a : R3 → R3) {w : R3 → ℂ} (hw : Differentiable ℝ w) :
    habPotForm a (fun x => conj (w x)) = conj (habPotForm a w) := by
  rw [habPotForm, habPotForm, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hd : fderiv ℝ (fun x => conj (w x)) x =
      (Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ w x) :=
    ((Complex.conjCLE.toContinuousLinearMap).hasFDerivAt.comp x (hw x).hasFDerivAt).fderiv
  beta_reduce
  rw [hd]
  simp [map_sub, map_mul, Complex.conj_ofReal]

theorem norm_coord_le (v : R3) (m : Fin 3) : ‖v m‖ ≤ ‖v‖ := PiLp.norm_apply_le v m

/-- `aₘ c ∈ L²` with compact support when `a ∈ L²` and `c` is continuous with compact support. -/
theorem memLp_coord_mul {a : R3 → R3} (ham : AEStronglyMeasurable a volume)
    (ha2 : MemLp a 2 volume) {c : R3 → ℂ} (hc : Continuous c) (hcs : HasCompactSupport c)
    (m : Fin 3) : MemLp (fun x => ((a x m : ℝ) : ℂ) * c x) 2 volume := by
  obtain ⟨K, hK⟩ := hc.bounded_above_of_compact_support hcs
  have hm : AEStronglyMeasurable (fun x => ((a x m : ℝ) : ℂ) * c x) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((EuclideanSpace.proj m : R3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable ham)).mul
      hc.aestronglyMeasurable
  refine ha2.of_le_mul (c := K) hm (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, mul_comm]
  exact mul_le_mul (hK x) (norm_coord_le _ _) (norm_nonneg _) ((norm_nonneg _).trans (hK x))

/-- The `L²` pairings of `Φψ` and `DΦₘψ` with `aₘ c`. -/
theorem pair_coord (hR : HabRealise6 τ F Φ DΦ) {a : R3 → R3} (ham : AEStronglyMeasurable a volume)
    (ha2 : MemLp a 2 volume) {c : R3 → ℂ} (hc : Continuous c) (hcs : HasCompactSupport c)
    (m : Fin 3) :
    ((Continuous fun ψ => ∫ x, ((a x m : ℝ) : ℂ) * c x * Φ ψ x) ∧
      ∀ ψ, Integrable fun x => ((a x m : ℝ) : ℂ) * c x * Φ ψ x) ∧
    ∀ n : R3, (Continuous fun ψ => ∫ x, ((a x m : ℝ) : ℂ) * c x * DΦ n ψ x) ∧
      ∀ ψ, Integrable fun x => ((a x m : ℝ) : ℂ) * c x * DΦ n ψ x :=
  ⟨pair_L2 hR.2.2.1 (memLp_coord_mul ham ha2 hc hcs m) hcs.mul_left,
    fun n => pair_L2 (hR.2.2.2.1 n) (memLp_coord_mul ham ha2 hc hcs m) hcs.mul_left⟩

/-- **Identity P**: `conj (B (ι(conj χ)) (Jψ)) = ⟨q_a, χ Φψ⟩` in first-order integral form, for
every `ψ ∈ Ẋ^{1/2}_ζ` (Schwartz case from the values of `B`, then density). -/
theorem habP_identity (hR : HabRealise6 τ F Φ DΦ) {a : R3 → R3}
    (ham : AEStronglyMeasurable a volume) (ha2 : MemLp a 2 volume) (ha3 : MemLp a 3 volume)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = habPotForm a (fun x => u x * v x))
    {χ : R3 → ℂ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (ψ : HabXDotSp τ F) :
    conj (B (habEmbedDot τ F (conjTest hχ hχc)) (habConjDot τ F ψ)) =
      (∫ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * (χ x * Φ ψ x)) -
        (∑ m, ∫ x, ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * Φ ψ x) -
        ∑ m, ∫ x, ((a x m : ℝ) : ℂ) * χ x * DΦ (unitE m) ψ x := by
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hdχ := fun m => continuous_fderiv_apply hχ (unitE m)
  have hdχc := fun m => hasCompactSupport_fderiv_apply hχc (unitE m)
  have P6 := pair_L6 hR ham ha2 ha3 hχ.continuous hχc
  have PB := fun m => (pair_coord hR ham ha2 (hdχ m) (hdχc m) m).1
  have PC := fun m => (pair_coord hR ham ha2 hχ.continuous hχc m).2 (unitE m)
  have hG : Continuous fun ψ : HabXDotSp τ F =>
      conj (B (habEmbedDot τ F (conjTest hχ hχc)) (habConjDot τ F ψ)) :=
    Complex.continuous_conj.comp ((B _).continuous.comp (habConjDot τ F).continuous)
  have hH : Continuous fun ψ : HabXDotSp τ F =>
      (∫ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * (χ x * Φ ψ x)) -
        (∑ m, ∫ x, ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * Φ ψ x) -
        ∑ m, ∫ x, ((a x m : ℝ) : ℂ) * χ x * DΦ (unitE m) ψ x :=
    (P6.1.sub (continuous_finsetSum _ fun m _ => (PB m).1)).sub
      (continuous_finsetSum _ fun m _ => (PC m).1)
  have := (denseRange_habEmbedDot τ F).equalizer hG hH (funext fun u => ?_)
  · exact congrFun this ψ
  simp only [Function.comp_apply]
  rw [habConjDot_habEmbedDot, hB]
  have hw : (fun x => conjTest hχ hχc x * schwartzConj u x) = fun x => conj (χ x * u x) := by
    funext x; rw [conjTest_apply, schwartzConj_apply, map_mul]
  have hud : Differentiable ℝ (u : R3 → ℂ) := u.differentiable
  rw [hw, habPotForm_conj a (w := fun x => χ x * u x) (hχd.mul hud), Complex.conj_conj, habPotForm]
  -- replace the realised functions by `u`, `∂ₘu`
  have eA : ∫ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * (χ x * Φ (habEmbedDot τ F u) x) =
      ∫ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * (χ x * u x) := by
    refine integral_congr_ae ?_
    filter_upwards [hR.1 u] with x hx; rw [hx]
  have eB : ∀ m, ∫ x, ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * Φ (habEmbedDot τ F u) x =
      ∫ x, ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * u x := fun m => by
    refine integral_congr_ae ?_
    filter_upwards [hR.1 u] with x hx; rw [hx]
  have eC : ∀ m, ∫ x, ((a x m : ℝ) : ℂ) * χ x * DΦ (unitE m) (habEmbedDot τ F u) x =
      ∫ x, ((a x m : ℝ) : ℂ) * χ x * (∂_{unitE m} u : 𝓢(R3, ℂ)) x := fun m => by
    refine integral_congr_ae ?_
    filter_upwards [hR.2.1 (unitE m) u] with x hx; rw [hx]
  have iA : Integrable fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (χ x * u x) :=
    (P6.2 (habEmbedDot τ F u)).congr (by filter_upwards [hR.1 u] with x hx; rw [hx])
  have iB : ∀ m, Integrable fun x => ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * u x :=
    fun m => ((PB m).2 (habEmbedDot τ F u)).congr (by filter_upwards [hR.1 u] with x hx; rw [hx])
  have iC : ∀ m, Integrable fun x => ((a x m : ℝ) : ℂ) * χ x * (∂_{unitE m} u : 𝓢(R3, ℂ)) x :=
    fun m => ((PC m).2 (habEmbedDot τ F u)).congr
      (by filter_upwards [hR.2.1 (unitE m) u] with x hx; rw [hx])
  rw [eA, Finset.sum_congr rfl fun m _ => eB m, Finset.sum_congr rfl fun m _ => eC m]
  have hpt : ∀ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * (χ x * u x) - fderiv ℝ (fun x => χ x * u x) x (a x) =
      (((‖a x‖ ^ 2 : ℝ) : ℂ) * (χ x * u x) -
        ∑ m, ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * u x) -
        ∑ m, ((a x m : ℝ) : ℂ) * χ x * (∂_{unitE m} u : 𝓢(R3, ℂ)) x := by
    intro x
    rw [fderiv_fun_mul (hχd x) (hud x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [clm_apply_eq_sum (fderiv ℝ u x) (a x), clm_apply_eq_sum (fderiv ℝ χ x) (a x)]
    simp only [lineDerivOp_apply_eq_fderiv, Finset.mul_sum]
    rw [sub_sub, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have iAB : Integrable fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (χ x * u x) -
      ∑ m, ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * u x :=
    iA.sub (integrable_finsetSum _ fun m _ => iB m)
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_sub iAB (integrable_finsetSum _ fun m _ => iC m),
    integral_sub iA (integrable_finsetSum _ fun m _ => iB m),
    integral_finsetSum _ fun m _ => iB m, integral_finsetSum _ fun m _ => iC m]

end Ident

/-! ## Section 6: the CGO solution `v = e^{x·ζ}(1 + Φψ)` and its real parts -/

section Defs

/-- `v = e^{x·ζ}(1 + f)`. -/
def habCGOV (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (x : R3) : ℂ := habCGOExp τ F x * (1 + f x)

/-- The coordinates of `∇v = e^{x·ζ}(∇f + ζ(1 + f))`, with `df n` the weak derivative of `f` in
direction `n`. -/
def habCGODV (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (df : R3 → R3 → ℂ) (x : R3) (m : Fin 3) : ℂ :=
  habCGOExp τ F x * (df (unitE m) x + habZeta τ F m * (1 + f x))

/-- Real part of a complex coordinate vector, as a vector of `ℝ³`. -/
def reVec (z : Fin 3 → ℂ) : R3 := WithLp.toLp 2 fun m => (z m).re

/-- Imaginary part of a complex coordinate vector, as a vector of `ℝ³`. -/
def imVec (z : Fin 3 → ℂ) : R3 := WithLp.toLp 2 fun m => (z m).im

theorem reVec_apply (z : Fin 3 → ℂ) (m : Fin 3) : reVec z m = (z m).re := rfl

theorem imVec_apply (z : Fin 3 → ℂ) (m : Fin 3) : imVec z m = (z m).im := rfl

/-- `Re v`. -/
def habCGOvr (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (x : R3) : ℝ := (habCGOV τ F f x).re

/-- `Re ∇v`. -/
def habCGOdvr (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (df : R3 → R3 → ℂ) (x : R3) : R3 :=
  reVec (habCGODV τ F f df x)

/-- `Im v`. -/
def habCGOvi (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (x : R3) : ℝ := (habCGOV τ F f x).im

/-- `Im ∇v`. -/
def habCGOdvi (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (df : R3 → R3 → ℂ) (x : R3) : R3 :=
  imVec (habCGODV τ F f df x)

end Defs

/-! ## Section 7: the complex weak gradient and the complex weak equation -/

section Complex

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

theorem intF (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {c : R3 → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) : Integrable fun x => c x * Φ ψ x :=
  (pair_L2 hR.2.2.1 (memLp_two_cont hc hcs) hcs).2 ψ

theorem intD (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) (n : R3) {c : R3 → ℂ}
    (hc : Continuous c) (hcs : HasCompactSupport c) : Integrable fun x => c x * DΦ n ψ x :=
  (pair_L2 (hR.2.2.2.1 n) (memLp_two_cont hc hcs) hcs).2 ψ

theorem integral_fderiv_eq_zero {χ : R3 → ℂ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (v : R3) : ∫ x, fderiv ℝ χ x v = 0 := by
  have j1 : Integrable fun x => fderiv ℝ χ x v :=
    (continuous_fderiv_apply hχ v).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hχc v)
  have j2 : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : R3 => (1 : ℂ)) (g := χ) (v := v)
    (by simp) (by simpa using j1) (by simpa using j2)
    (fun x _ => differentiableAt_const _) (fun x _ => hχ.differentiable (by simp) x)
  simpa using h

/-- The test `χ = e^{x·ζ} φ`. -/
theorem contDiff_exp_mul {φ : R3 → ℂ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => habCGOExp τ F y * φ y :=
  (contDiff_habCGOExp τ F).mul hφ

/-- **Complex weak gradient, coordinate `m`.** `∫ v ∂ₘφ = -∫ (∂ₘ v) φ` for `v = e^{x·ζ}(1 + Φψ)`
and smooth compactly supported complex `φ`. -/
theorem habCGOV_weakGrad (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) (m : Fin 3) :
    ∫ x, habCGOV τ F (Φ ψ) x * fderiv ℝ φ x (unitE m) =
      -∫ x, habCGODV τ F (Φ ψ) (fun n => DΦ n ψ) x m * φ x := by
  set E := habCGOExp τ F
  set ζ := habZeta τ F m
  set χ : R3 → ℂ := fun y => E y * φ y with hχdef
  have hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := contDiff_exp_mul hφ
  have hχc : HasCompactSupport χ := hφc.mul_left
  have hd : ∀ x, fderiv ℝ χ x (unitE m) = E x * (ζ * φ x + fderiv ℝ φ x (unitE m)) :=
    fun x => fderiv_exp_mul τ F (hφ.differentiable (by simp)) x m
  have hdc := continuous_fderiv_apply hχ (unitE m)
  have hdcs := hasCompactSupport_fderiv_apply hχc (unitE m)
  have hw := hR.2.2.2.2.1 ψ (unitE m) χ hχ hχc
  have h0 := integral_fderiv_eq_zero hχ hχc (unitE m)
  have i1 : Integrable fun x => fderiv ℝ χ x (unitE m) := hdc.integrable_of_hasCompactSupport hdcs
  have i2 : Integrable fun x => fderiv ℝ χ x (unitE m) * Φ ψ x := intF hR ψ hdc hdcs
  have i3 : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
  have i4 : Integrable fun x => χ x * Φ ψ x := intF hR ψ hχ.continuous hχc
  have i5 : Integrable fun x => χ x * DΦ (unitE m) ψ x := intD hR ψ (unitE m) hχ.continuous hχc
  have eL : ∀ x, habCGOV τ F (Φ ψ) x * fderiv ℝ φ x (unitE m) =
      (fderiv ℝ χ x (unitE m) + fderiv ℝ χ x (unitE m) * Φ ψ x) -
        ζ * (χ x + χ x * Φ ψ x) := by
    intro x; rw [hd, habCGOV]; simp only [hχdef]; ring
  have eR : ∀ x, habCGODV τ F (Φ ψ) (fun n => DΦ n ψ) x m * φ x =
      χ x * DΦ (unitE m) ψ x + ζ * (χ x + χ x * Φ ψ x) := by
    intro x; rw [habCGODV]; simp only [hχdef]; ring
  have i12 : Integrable fun x => fderiv ℝ χ x (unitE m) + fderiv ℝ χ x (unitE m) * Φ ψ x :=
    i1.add i2
  have i34' : Integrable fun x => χ x + χ x * Φ ψ x := i3.add i4
  have i34 : Integrable fun x => ζ * (χ x + χ x * Φ ψ x) := i34'.const_mul ζ
  rw [integral_congr_ae (Eventually.of_forall eL), integral_congr_ae (Eventually.of_forall eR),
    integral_sub i12 i34, integral_add i5 i34,
    integral_add i1 i2, integral_const_mul, integral_add i3 i4, h0]
  have hw' : ∫ x, fderiv ℝ χ x (unitE m) * Φ ψ x = -∫ x, χ x * DΦ (unitE m) ψ x := by
    rw [integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _), hw,
      integral_congr_ae (Eventually.of_forall fun x => mul_comm (DΦ (unitE m) ψ x) (χ x))]
  rw [hw']
  ring

theorem intA2 {a : R3 → R3} (ha2' : Integrable fun x => ‖a x‖ ^ 2) {c : R3 → ℂ}
    (hc : Continuous c) (hcs : HasCompactSupport c) :
    Integrable fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * c x := by
  obtain ⟨K, hK⟩ := hc.bounded_above_of_compact_support hcs
  exact ha2'.ofReal.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hK)

theorem intAm {a : R3 → R3} (ha : Integrable a) (m : Fin 3) {c : R3 → ℂ}
    (hc : Continuous c) (hcs : HasCompactSupport c) :
    Integrable fun x => ((a x m : ℝ) : ℂ) * c x := by
  obtain ⟨K, hK⟩ := hc.bounded_above_of_compact_support hcs
  have : Integrable fun x => a x m := (EuclideanSpace.proj m : R3 →L[ℝ] ℝ).integrable_comp ha
  exact this.ofReal.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hK)

/-- The integrand of the complex weak equation `Δv = q_a v` tested against `φ`. -/
def habWeakIntegrand (τ : ℝ) (F : HabFrame) (a : R3 → R3) (f : R3 → ℂ) (df : R3 → R3 → ℂ)
    (φ : R3 → ℂ) (x : R3) : ℂ :=
  ∑ m, habCGODV τ F f df x m * fderiv ℝ φ x (unitE m) +
    (((‖a x‖ ^ 2 : ℝ) : ℂ) * (habCGOV τ F f x * φ x) -
      ∑ m, (φ x * habCGODV τ F f df x m + habCGOV τ F f x * fderiv ℝ φ x (unitE m)) *
        ((a x m : ℝ) : ℂ))

/-- **The complex weak equation.** If `ψ` satisfies the CGO identity with the `+` sign, then
`v = e^{x·ζ}(1 + Φψ)` solves `Δv = q_a v` weakly: the integrand is integrable and its integral
vanishes for every smooth compactly supported complex `φ`. -/
theorem habCGOV_weakEq (hR : HabRealise6 τ F Φ DΦ) {a : R3 → R3} (ha : Integrable a)
    (ha2' : Integrable fun x => ‖a x‖ ^ 2) (ha3 : MemLp a 3 volume)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = habPotForm a (fun x => u x * v x))
    (ψ : HabXDotSp τ F)
    (hψ : ∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ F ψ, habEmbedDot τ F θ⟫_ℂ =
      habPotForm a θ + B (habEmbedDot τ F θ) (habConjDot τ F ψ))
    {φ : R3 → ℂ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    Integrable (habWeakIntegrand τ F a (Φ ψ) (fun n => DΦ n ψ) φ) ∧
      ∫ x, habWeakIntegrand τ F a (Φ ψ) (fun n => DΦ n ψ) φ x = 0 := by
  have ham : AEStronglyMeasurable a volume := ha.aestronglyMeasurable
  have ha2 : MemLp a 2 volume := (memLp_two_iff_integrable_sq_norm ham).mpr ha2'
  set E := habCGOExp τ F
  set χ : R3 → ℂ := fun y => E y * φ y with hχdef
  have hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := contDiff_exp_mul hφ
  have hχc : HasCompactSupport χ := hφc.mul_left
  have hd : ∀ x m, fderiv ℝ χ x (unitE m) = E x * (habZeta τ F m * φ x + fderiv ℝ φ x (unitE m)) :=
    fun x m => fderiv_exp_mul τ F (hφ.differentiable (by simp)) x m
  have hdc := fun m => continuous_fderiv_apply hχ (unitE m)
  have hdcs := fun m => hasCompactSupport_fderiv_apply hχc (unitE m)
  -- the three identities and the fixed-point identity
  have hS := habS_identity hR hχ hχc ψ
  have hP := habP_identity hR ham ha2 ha3 hB hχ hχc ψ
  have hQ : conj (habPotForm a (conjTest hχ hχc)) = habPotForm a χ := by
    have := habPotForm_conj a (w := χ) (hχ.differentiable (by simp))
    rw [show (⇑(conjTest hχ hχc) : R3 → ℂ) = fun x => conj (χ x) from rfl, this, Complex.conj_conj]
  have hfix := congrArg conj (hψ (conjTest hχ hχc))
  rw [map_add, hS, hQ, hP] at hfix
  -- integrability of the pieces
  have iS : ∀ m, Integrable fun x =>
      (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) * DΦ (unitE m) ψ x :=
    fun m => intD hR ψ (unitE m) ((continuous_const.mul hχ.continuous).sub (hdc m))
      (hχc.mul_left.sub (hdcs m))
  have iZ : ∀ m, Integrable fun x => habZeta τ F m * fderiv ℝ χ x (unitE m) :=
    fun m => ((hdc m).integrable_of_hasCompactSupport (hdcs m)).const_mul _
  have iW : ∀ m, Integrable fun x => habZeta τ F m *
      (fderiv ℝ χ x (unitE m) * Φ ψ x + χ x * DΦ (unitE m) ψ x) :=
    fun m => ((intF hR ψ (hdc m) (hdcs m)).add (intD hR ψ (unitE m) hχ.continuous hχc)).const_mul _
  have iQ : Integrable fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * χ x - fderiv ℝ χ x (a x) := by
    refine (intA2 ha2' hχ.continuous hχc).sub ?_
    refine (integrable_finsetSum Finset.univ fun m _ => intAm ha m (hdc m) (hdcs m)).congr
      (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [clm_apply_eq_sum (fderiv ℝ χ x) (a x)]
  have iP1 := (pair_L6 hR ham ha2 ha3 hχ.continuous hχc).2 ψ
  have iP2 : ∀ m, Integrable fun x => ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * Φ ψ x :=
    fun m => (pair_coord hR ham ha2 (hdc m) (hdcs m) m).1.2 ψ
  have iP3 : ∀ m, Integrable fun x => ((a x m : ℝ) : ℂ) * χ x * DΦ (unitE m) ψ x :=
    fun m => ((pair_coord hR ham ha2 hχ.continuous hχc m).2 (unitE m)).2 ψ
  have iSs : Integrable fun x => ∑ m,
      (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) * DΦ (unitE m) ψ x :=
    integrable_finsetSum _ fun m _ => iS m
  have iZs : Integrable fun x => ∑ m, habZeta τ F m * fderiv ℝ χ x (unitE m) :=
    integrable_finsetSum _ fun m _ => iZ m
  have iWs : Integrable fun x => ∑ m, habZeta τ F m *
      (fderiv ℝ χ x (unitE m) * Φ ψ x + χ x * DΦ (unitE m) ψ x) :=
    integrable_finsetSum _ fun m _ => iW m
  have iP2s : Integrable fun x => ∑ m, ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * Φ ψ x :=
    integrable_finsetSum _ fun m _ => iP2 m
  have iP3s : Integrable fun x => ∑ m, ((a x m : ℝ) : ℂ) * χ x * DΦ (unitE m) ψ x :=
    integrable_finsetSum _ fun m _ => iP3 m
  have iP : Integrable fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (χ x * Φ ψ x) -
      ∑ m, ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * Φ ψ x -
      ∑ m, ((a x m : ℝ) : ℂ) * χ x * DΦ (unitE m) ψ x := (iP1.sub iP2s).sub iP3s
  -- the pointwise decomposition
  have hζ := sum_habZeta_sq τ F
  have hdec : ∀ x, habWeakIntegrand τ F a (Φ ψ) (fun n => DΦ n ψ) φ x =
      -(∑ m, (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) * DΦ (unitE m) ψ x) +
      ∑ m, habZeta τ F m * fderiv ℝ χ x (unitE m) +
      ∑ m, habZeta τ F m * (fderiv ℝ χ x (unitE m) * Φ ψ x + χ x * DΦ (unitE m) ψ x) +
      (((‖a x‖ ^ 2 : ℝ) : ℂ) * χ x - fderiv ℝ χ x (a x)) +
      (((‖a x‖ ^ 2 : ℝ) : ℂ) * (χ x * Φ ψ x) -
        ∑ m, ((a x m : ℝ) : ℂ) * fderiv ℝ χ x (unitE m) * Φ ψ x -
        ∑ m, ((a x m : ℝ) : ℂ) * χ x * DΦ (unitE m) ψ x) := by
    intro x
    rw [clm_apply_eq_sum (fderiv ℝ χ x) (a x)]
    have hχx : χ x = E x * φ x := rfl
    simp only [habWeakIntegrand, habCGODV, habCGOV, hd, Fin.sum_univ_three] at hζ ⊢
    rw [hχx]
    linear_combination (-(E x * (1 + Φ ψ x) * φ x)) * hζ
  have hint : Integrable (habWeakIntegrand τ F a (Φ ψ) (fun n => DΦ n ψ) φ) :=
    ((((iSs.neg.add iZs).add iWs).add iQ).add iP).congr
      (Eventually.of_forall fun x => (hdec x).symm)
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hdec)]
  have iSn : Integrable fun x => -(∑ m,
      (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) * DΦ (unitE m) ψ x) := iSs.neg
  have e1 := integral_add (((iSn.add iZs).add iWs).add iQ) iP
  have e2 := integral_add ((iSn.add iZs).add iWs) iQ
  have e3 := integral_add (iSn.add iZs) iWs
  have e4 := integral_add iSn iZs
  have e5 := integral_sub (iP1.sub iP2s) iP3s
  have e6 := integral_sub iP1 iP2s
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3 e4 e5 e6
  rw [e1, e2, e3, e4, e5, e6,
    integral_neg, integral_finsetSum _ fun m _ => iS m, integral_finsetSum _ fun m _ => iZ m,
    integral_finsetSum _ fun m _ => iW m, integral_finsetSum _ fun m _ => iP2 m,
    integral_finsetSum _ fun m _ => iP3 m]
  have hz : ∀ m, ∫ x, habZeta τ F m * fderiv ℝ χ x (unitE m) = 0 := fun m => by
    rw [integral_const_mul, integral_fderiv_eq_zero hχ hχc, mul_zero]
  have hw : ∀ m, ∫ x, habZeta τ F m *
      (fderiv ℝ χ x (unitE m) * Φ ψ x + χ x * DΦ (unitE m) ψ x) = 0 := fun m => by
    rw [integral_const_mul, integral_add (intF hR ψ (hdc m) (hdcs m))
      (intD hR ψ (unitE m) hχ.continuous hχc)]
    have h := hR.2.2.2.2.1 ψ (unitE m) χ hχ hχc
    rw [integral_congr_ae (Eventually.of_forall fun x => mul_comm (fderiv ℝ χ x (unitE m)) _), h,
      integral_congr_ae (Eventually.of_forall fun x => mul_comm (χ x) (DΦ (unitE m) ψ x))]
    ring
  simp only [hz, hw, Finset.sum_const_zero, add_zero]
  rw [hfix, habPotForm]
  ring

end Complex

/-! ## Section 8: a real part (`ℓ = Re` or `Im`) of the CGO solution -/

section Part

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
variable (ℓ : ℂ →L[ℝ] ℝ)

/-- `ℓ v` for a real-linear `ℓ : ℂ → ℝ`. -/
def partV (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (x : R3) : ℝ := ℓ (habCGOV τ F f x)

/-- `ℓ ∇v`. -/
def partDV (τ : ℝ) (F : HabFrame) (f : R3 → ℂ) (df : R3 → R3 → ℂ) (x : R3) : R3 :=
  WithLp.toLp 2 fun m => ℓ (habCGODV τ F f df x m)

theorem partDV_apply (f : R3 → ℂ) (df : R3 → R3 → ℂ) (x : R3) (m : Fin 3) :
    partDV ℓ τ F f df x m = ℓ (habCGODV τ F f df x m) := rfl

theorem part_real_mul (r : ℝ) (z : ℂ) : ℓ ((r : ℂ) * z) = r * ℓ z := by
  rw [← Complex.real_smul, map_smul, smul_eq_mul]

theorem part_mul_real (z : ℂ) (r : ℝ) : ℓ (z * (r : ℂ)) = ℓ z * r := by
  rw [mul_comm, part_real_mul, mul_comm]

theorem norm_part_le (z : ℂ) : ‖ℓ z‖ ≤ ‖ℓ‖ * ‖z‖ := ℓ.le_opNorm z

/-- The real cut-off `χ` as a complex cut-off times `e^{x·ζ}`. -/
theorem cont_cut (τ : ℝ) (F : HabFrame) {χ : R3 → ℝ} (hχ : Continuous χ) :
    Continuous fun x => ((χ x : ℝ) : ℂ) * habCGOExp τ F x :=
  (Complex.continuous_ofReal.comp hχ).mul (contDiff_habCGOExp τ F).continuous

theorem hcs_cut (τ : ℝ) (F : HabFrame) {χ : R3 → ℝ} (hχc : HasCompactSupport χ) :
    HasCompactSupport fun x => ((χ x : ℝ) : ℂ) * habCGOExp τ F x :=
  (hχc.comp_left Complex.ofReal_zero).mul_right

/-- `MemLp` of `ℓ ∘ g` from `MemLp g`. -/
theorem memLp_part {p : ℝ≥0∞} {g : R3 → ℂ} (hg : MemLp g p volume) :
    MemLp (fun x => ℓ (g x)) p volume :=
  ℓ.comp_memLp' hg

/-- `χ v ∈ Lᵖ` (`p = 2` or `6`) for the complex `v = e^{x·ζ}(1+Φψ)` and complex compact cut-off. -/
theorem memLp_cut_V (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {c : R3 → ℂ}
    (hc : Continuous c) (hcs : HasCompactSupport c) :
    MemLp (fun x => c x * habCGOV τ F (Φ ψ) x) 2 volume ∧
      MemLp (fun x => c x * habCGOV τ F (Φ ψ) x) 6 volume := by
  have hcE : Continuous fun x => c x * habCGOExp τ F x := hc.mul (contDiff_habCGOExp τ F).continuous
  have hcEs : HasCompactSupport fun x => c x * habCGOExp τ F x := hcs.mul_right
  obtain ⟨L, hL⟩ := hR.2.2.1 _ hcE hcEs
  have h2 : MemLp (fun x => c x * habCGOExp τ F x * Φ ψ x) 2 volume :=
    (Lp.memLp (L ψ)).ae_eq (hL ψ)
  have h6 := hR.2.2.2.2.2 ψ _ hcE hcEs
  have e : (fun x => c x * habCGOV τ F (Φ ψ) x) =
      fun x => c x * habCGOExp τ F x + c x * habCGOExp τ F x * Φ ψ x := by
    funext x; rw [habCGOV]; ring
  rw [e]
  exact ⟨(hcE.memLp_of_hasCompactSupport hcEs).add h2, (hcE.memLp_of_hasCompactSupport hcEs).add h6⟩

/-- `χ ∂ₘ v ∈ L²`. -/
theorem memLp_cut_DV (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {c : R3 → ℂ}
    (hc : Continuous c) (hcs : HasCompactSupport c) (m : Fin 3) :
    MemLp (fun x => c x * habCGODV τ F (Φ ψ) (fun n => DΦ n ψ) x m) 2 volume := by
  have hcE : Continuous fun x => c x * habCGOExp τ F x := hc.mul (contDiff_habCGOExp τ F).continuous
  have hcEs : HasCompactSupport fun x => c x * habCGOExp τ F x := hcs.mul_right
  obtain ⟨L, hL⟩ := hR.2.2.2.1 (unitE m) _ hcE hcEs
  have h2 : MemLp (fun x => c x * habCGOExp τ F x * DΦ (unitE m) ψ x) 2 volume :=
    (Lp.memLp (L ψ)).ae_eq (hL ψ)
  have hV := (memLp_cut_V hR ψ hc hcs).1
  have e : (fun x => c x * habCGODV τ F (Φ ψ) (fun n => DΦ n ψ) x m) =
      fun x => c x * habCGOExp τ F x * DΦ (unitE m) ψ x +
        habZeta τ F m • (c x * habCGOV τ F (Φ ψ) x) := by
    funext x; rw [habCGODV, habCGOV, smul_eq_mul]; ring
  rw [e]
  exact h2.add (hV.const_smul (habZeta τ F m))

/-- A vector function is in `Lᵖ` when its coordinates are. -/
theorem memLp_vec {p : ℝ≥0∞} {w : R3 → R3} (hw : ∀ m, MemLp (fun x => w x m) p volume) :
    MemLp w p volume := by
  have e : w = fun x => ∑ m, w x m • unitE m := by
    funext x
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (w x)]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]; rfl
  rw [e]
  refine memLp_finsetSum _ fun m _ => ?_
  have hm := (hw m).aestronglyMeasurable
  refine (hw m).of_le (hm.smul aestronglyMeasurable_const) (Eventually.of_forall fun x => ?_)
  rw [norm_smul, show ‖unitE m‖ = 1 by simp [unitE], mul_one]

/-- **`L²_loc` and `L⁶_loc` facts for `ℓ v`, `ℓ ∇v`** (real compact cut-offs, in the shapes of
`MemL2Loc` and `MemL2LocV`). -/
theorem part_memLp (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {χ : R3 → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    MemLp (fun x => partV ℓ τ F (Φ ψ) x * χ x) 2 volume ∧
    MemLp (fun x => partV ℓ τ F (Φ ψ) x * χ x) 6 volume ∧
    MemLp (fun x => χ x • partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) 2 volume := by
  obtain ⟨h2, h6⟩ := memLp_cut_V hR ψ (Complex.continuous_ofReal.comp hχ)
    (hχc.comp_left Complex.ofReal_zero)
  have e : (fun x => partV ℓ τ F (Φ ψ) x * χ x) =
      fun x => ℓ (((χ x : ℝ) : ℂ) * habCGOV τ F (Φ ψ) x) := by
    funext x; rw [part_real_mul, partV, mul_comm]
  refine ⟨e ▸ memLp_part ℓ h2, e ▸ memLp_part ℓ h6, memLp_vec fun m => ?_⟩
  have hD := memLp_cut_DV hR ψ (Complex.continuous_ofReal.comp hχ)
    (hχc.comp_left Complex.ofReal_zero) m
  have e' : (fun x => (χ x • partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) m) =
      fun x => ℓ (((χ x : ℝ) : ℂ) * habCGODV τ F (Φ ψ) (fun n => DΦ n ψ) x m) := by
    funext x; rw [part_real_mul, PiLp.smul_apply, partDV_apply, smul_eq_mul]
  rw [e']
  exact memLp_part ℓ hD

/-- The cross facts: `χ (ℓ v) b ∈ L²` for `b ∈ L³`. -/
theorem part_cross (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {b : R3 → R3}
    (hb : MemLp b 3 volume) {χ : R3 → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    MemLp (fun x => χ x • (partV ℓ τ F (Φ ψ) x • b x)) 2 volume := by
  have h6 := (part_memLp ℓ hR ψ hχ hχc).2.1
  have := memLp_two_smul_of_six h6 hb
  have e : (fun x => χ x • (partV ℓ τ F (Φ ψ) x • b x)) =
      fun x => (partV ℓ τ F (Φ ψ) x * χ x) • b x := by
    funext x; rw [smul_smul, mul_comm]
  rw [e]; exact this

end Part

/-! ## Section 9: `HabWeakSolR` for a real part `ℓ v` -/

section Loc

theorem integrable_inner_L2 {u w : R3 → R3} (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) :
    Integrable fun x => inner ℝ (u x) (w x) := by
  refine (L2.integrable_inner (hu.toLp u) (hw.toLp w)).congr ?_
  filter_upwards [hu.coeFn_toLp, hw.coeFn_toLp] with x h1 h2
  rw [h1, h2]

theorem integrableOn_of_memLp {E : Type*} [NormedAddCommGroup E] {f : R3 → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hf : MemLp f p volume) {K : Set R3} (hK : IsCompact K) :
    IntegrableOn f K volume := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf.restrict K).integrable hp

theorem locInt_of_cut {E : Type*} [NormedAddCommGroup E] {f : R3 → E}
    (h : ∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ → ∀ K : Set R3, IsCompact K →
      (∀ x ∈ K, χ x = 1) → IntegrableOn f K volume) : LocallyIntegrable f volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨χ, h1, -, hc, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (Set.disjoint_empty K)
  exact h χ χ.continuous hc K hK fun x hx => h1 hx

theorem fderiv_ofReal_comp {g : R3 → ℝ} {x : R3} (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => (g y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ g x) :=
  (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv

theorem gradient_apply_eq (φ : R3 → ℝ) (x : R3) (m : Fin 3) :
    gradient φ x m = fderiv ℝ φ x (unitE m) := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := R3) (x := unitE m)
    (y := fderiv ℝ φ x)
  rw [← h, unitE, EuclideanSpace.inner_single_right]
  simp [gradient]

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
variable (ℓ : ℂ →L[ℝ] ℝ)

theorem intV (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {c : R3 → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) : Integrable fun x => habCGOV τ F (Φ ψ) x * c x := by
  have hcE : Continuous fun x => c x * habCGOExp τ F x := hc.mul (contDiff_habCGOExp τ F).continuous
  have h1 := intF hR ψ hcE hcs.mul_right
  have h0 : Integrable fun x => c x * habCGOExp τ F x :=
    hcE.integrable_of_hasCompactSupport hcs.mul_right
  refine (h0.add h1).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, habCGOV]; ring

theorem intDV (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {c : R3 → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) (m : Fin 3) :
    Integrable fun x => habCGODV τ F (Φ ψ) (fun n => DΦ n ψ) x m * c x := by
  have hcE : Continuous fun x => c x * habCGOExp τ F x := hc.mul (contDiff_habCGOExp τ F).continuous
  have h1 := intD hR ψ (unitE m) hcE hcs.mul_right
  have h2 := (intV hR ψ hc hcs).const_mul (habZeta τ F m)
  refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, habCGODV, habCGOV]; ring

/-- The real weak gradient, coordinate `m`. -/
theorem part_weakGrad_coord (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) {g : R3 → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgc : HasCompactSupport g) (m : Fin 3) :
    Integrable (fun x => partV ℓ τ F (Φ ψ) x * fderiv ℝ g x (unitE m)) ∧
    Integrable (fun x => partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x m * g x) ∧
    ∫ x, partV ℓ τ F (Φ ψ) x * fderiv ℝ g x (unitE m) =
      -∫ x, partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x m * g x := by
  set φ : R3 → ℂ := fun y => (g y : ℂ) with hφdef
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := Complex.ofRealCLM.contDiff.comp hg
  have hφc : HasCompactSupport φ := hgc.comp_left Complex.ofReal_zero
  have hdφ : ∀ x, fderiv ℝ φ x (unitE m) = ((fderiv ℝ g x (unitE m) : ℝ) : ℂ) := fun x => by
    rw [hφdef, fderiv_ofReal_comp (hg.differentiable (by simp) x)]; rfl
  have hw := habCGOV_weakGrad hR ψ hφ hφc m
  have i1 := intV hR ψ (continuous_fderiv_apply hφ (unitE m))
    (hasCompactSupport_fderiv_apply hφc (unitE m))
  have i2 := intDV hR ψ hφ.continuous hφc m
  have e1 : ∀ x, partV ℓ τ F (Φ ψ) x * fderiv ℝ g x (unitE m) =
      ℓ (habCGOV τ F (Φ ψ) x * fderiv ℝ φ x (unitE m)) := fun x => by
    rw [hdφ, part_mul_real]; rfl
  have e2 : ∀ x, partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x m * g x =
      ℓ (habCGODV τ F (Φ ψ) (fun n => DΦ n ψ) x m * φ x) := fun x => by
    rw [part_mul_real]; rfl
  refine ⟨(ℓ.integrable_comp i1).congr (Eventually.of_forall fun x => (e1 x).symm),
    (ℓ.integrable_comp i2).congr (Eventually.of_forall fun x => (e2 x).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall e1), integral_congr_ae (Eventually.of_forall e2),
    ℓ.integral_comp_comm i1, ℓ.integral_comp_comm i2, hw, map_neg]

/-- **The real weak gradient**: `ℓ ∇v` is the weak gradient of `ℓ v`. -/
theorem part_hasWeakGrad (hR : HabRealise6 τ F Φ DΦ) (ψ : HabXDotSp τ F) :
    WeakGradZeroR3.HasWeakGrad (partV ℓ τ F (Φ ψ)) (partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ)) := by
  intro g hg hgc w
  have hc := fun m => part_weakGrad_coord ℓ hR ψ hg hgc m
  have eL : ∀ x, partV ℓ τ F (Φ ψ) x * fderiv ℝ g x w =
      ∑ m, w m * (partV ℓ τ F (Φ ψ) x * fderiv ℝ g x (unitE m)) := fun x => by
    rw [real_clm_apply_eq_sum (fderiv ℝ g x) w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have eR : ∀ x, inner ℝ (partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) w * g x =
      ∑ m, w m * (partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x m * g x) := fun x => by
    rw [real_inner_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [integral_congr_ae (Eventually.of_forall eL), integral_congr_ae (Eventually.of_forall eR),
    integral_finsetSum _ fun m _ => (hc m).1.const_mul _,
    integral_finsetSum _ fun m _ => (hc m).2.1.const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_const_mul, (hc m).2.2, mul_neg]

/-- **The real weak equation** for `ℓ v`, from the complex one. -/
theorem part_weakEq (hR : HabRealise6 τ F Φ DΦ) {a : R3 → R3} (ha : Integrable a)
    (ha2' : Integrable fun x => ‖a x‖ ^ 2) (ha3 : MemLp a 3 volume)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = habPotForm a (fun x => u x * v x))
    (ψ : HabXDotSp τ F)
    (hψ : ∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ F ψ, habEmbedDot τ F θ⟫_ℂ =
      habPotForm a θ + B (habEmbedDot τ F θ) (habConjDot τ F ψ))
    {φ : R3 → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ x, (inner ℝ (partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) (gradient φ x) +
      (‖a x‖ ^ 2 * (partV ℓ τ F (Φ ψ) x * φ x) -
        inner ℝ (φ x • partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x +
          partV ℓ τ F (Φ ψ) x • gradient φ x) (a x))) = 0 := by
  set φC : R3 → ℂ := fun y => (φ y : ℂ) with hφdef
  have hφC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φC := Complex.ofRealCLM.contDiff.comp hφ
  have hφCc : HasCompactSupport φC := hφc.comp_left Complex.ofReal_zero
  have hdφ : ∀ x m, fderiv ℝ φC x (unitE m) = ((fderiv ℝ φ x (unitE m) : ℝ) : ℂ) := fun x m => by
    rw [hφdef, fderiv_ofReal_comp (hφ.differentiable (by simp) x)]; rfl
  obtain ⟨hint, h0⟩ := habCGOV_weakEq hR ha ha2' ha3 hB ψ hψ hφC hφCc
  have e : ∀ x, (inner ℝ (partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) (gradient φ x) +
      (‖a x‖ ^ 2 * (partV ℓ τ F (Φ ψ) x * φ x) -
        inner ℝ (φ x • partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x +
          partV ℓ τ F (Φ ψ) x • gradient φ x) (a x))) =
      ℓ (habWeakIntegrand τ F a (Φ ψ) (fun n => DΦ n ψ) φC x) := fun x => by
    simp only [habWeakIntegrand, hdφ]
    simp only [map_add, map_sub, part_mul_real, part_real_mul,
      real_inner_eq_sum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq,
      partDV_apply, partV, hφdef, Fin.sum_univ_three]
  rw [integral_congr_ae (Eventually.of_forall e), ℓ.integral_comp_comm hint, h0, map_zero]

/-- **All the per-solution facts for `ℓ v`**: the real weak solution, and the `L²_loc`, `L⁶_loc`
and cross facts (in the shapes of `MemL2Loc`, `MemL2LocV`). -/
theorem part_weakSol (hR : HabRealise6 τ F Φ DΦ) {a : R3 → R3} (ha : Integrable a)
    (ha2' : Integrable fun x => ‖a x‖ ^ 2) (ha3 : MemLp a 3 volume)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = habPotForm a (fun x => u x * v x))
    (ψ : HabXDotSp τ F)
    (hψ : ∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ F ψ, habEmbedDot τ F θ⟫_ℂ =
      habPotForm a θ + B (habEmbedDot τ F θ) (habConjDot τ F ψ)) :
    HabWeakSolR a (partV ℓ τ F (Φ ψ)) (partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ)) ∧
    (∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ →
      MemLp (fun x => partV ℓ τ F (Φ ψ) x * χ x) 2 volume) ∧
    (∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ →
      MemLp (fun x => χ x • partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) 2 volume) ∧
    (∀ b : R3 → R3, MemLp b 3 volume → ∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ →
      MemLp (fun x => χ x • (partV ℓ τ F (Φ ψ) x • b x)) 2 volume) ∧
    (∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ →
      MemLp (fun x => partV ℓ τ F (Φ ψ) x * χ x) 6 volume) := by
  have ha2 : MemLp a 2 volume :=
    (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mpr ha2'
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have l1 : LocallyIntegrable (partV ℓ τ F (Φ ψ)) volume := locInt_of_cut fun χ hχ hχc K hK h1 => by
    refine (integrableOn_of_memLp h12 (part_memLp ℓ hR ψ hχ hχc).1 hK).congr_fun
      (fun x hx => ?_) hK.measurableSet
    simp only [h1 x hx, mul_one]
  have l2 : LocallyIntegrable (partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ)) volume := locInt_of_cut fun χ hχ hχc K hK h1 => by
    refine (integrableOn_of_memLp h12 (part_memLp ℓ hR ψ hχ hχc).2.2 hK).congr_fun
      (fun x hx => ?_) hK.measurableSet
    simp only [h1 x hx, one_smul]
  have l3 : LocallyIntegrable (fun x => partV ℓ τ F (Φ ψ) x ^ 2) volume := locInt_of_cut fun χ hχ hχc K hK h1 => by
    refine ((part_memLp ℓ hR ψ hχ hχc).1.integrable_sq).integrableOn.congr_fun
      (fun x hx => ?_) hK.measurableSet
    simp only [h1 x hx, mul_one]
  have l4 : LocallyIntegrable (fun x => ‖partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x‖ ^ 2) volume :=
    locInt_of_cut fun χ hχ hχc K hK h1 => by
    have hd := (part_memLp ℓ hR ψ hχ hχc).2.2
    refine ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).1 hd).integrableOn.congr_fun
      (fun x hx => ?_) hK.measurableSet
    simp only [h1 x hx, one_smul]
  have l5 : LocallyIntegrable (fun x => ‖a x‖ ^ 2 * partV ℓ τ F (Φ ψ) x) volume :=
    locInt_of_cut fun χ hχ hχc K hK h1 => by
    have h6 := (part_memLp ℓ hR ψ hχ hχc).2.1
    refine (integrable_inner_L2 ha2 (memLp_two_smul_of_six h6 ha3)).integrableOn.congr_fun
      (fun x hx => ?_) hK.measurableSet
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, h1 x hx, mul_one]
    ring
  have l6 : LocallyIntegrable (fun x => inner ℝ (partDV ℓ τ F (Φ ψ) (fun n => DΦ n ψ) x) (a x)) volume :=
    locInt_of_cut fun χ hχ hχc K hK h1 => by
    refine (integrable_inner_L2 (part_memLp ℓ hR ψ hχ hχc).2.2 ha2).integrableOn.congr_fun
      (fun x hx => ?_) hK.measurableSet
    simp only [h1 x hx, one_smul]
  have l7 : LocallyIntegrable (fun x => partV ℓ τ F (Φ ψ) x • a x) volume :=
    locInt_of_cut fun χ hχ hχc K hK h1 => by
    have h6 := (part_memLp ℓ hR ψ hχ hχc).2.1
    refine (integrableOn_of_memLp h12 (memLp_two_smul_of_six h6 ha3) hK).congr_fun
      (fun x hx => ?_) hK.measurableSet
    simp only [h1 x hx, mul_one]
  refine ⟨⟨l1, l2, l3, l4, l5, l6, l7, part_hasWeakGrad ℓ hR ψ,
      fun φ hφ hφc => part_weakEq ℓ hR ha ha2' ha3 hB ψ hψ hφ hφc⟩,
    fun χ hχ hχc => (part_memLp ℓ hR ψ hχ hχc).1,
    fun χ hχ hχc => (part_memLp ℓ hR ψ hχ hχc).2.2,
    fun b hb χ hχ hχc => part_cross ℓ hR ψ hb hχ hχc,
    fun χ hχ hχc => (part_memLp ℓ hR ψ hχ hχc).2.1⟩

end Loc

/-! ## Section 10: the real and imaginary parts -/

section ReIm

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}

theorem partV_re (f : R3 → ℂ) : partV Complex.reCLM τ F f = habCGOvr τ F f := by
  funext x; simp [partV, habCGOvr]

theorem partV_im (f : R3 → ℂ) : partV Complex.imCLM τ F f = habCGOvi τ F f := by
  funext x; simp [partV, habCGOvi]

theorem partDV_re (f : R3 → ℂ) (df : R3 → R3 → ℂ) :
    partDV Complex.reCLM τ F f df = habCGOdvr τ F f df := by
  funext x; exact PiLp.ext fun m => by simp [partDV_apply, habCGOdvr, reVec_apply]

theorem partDV_im (f : R3 → ℂ) (df : R3 → R3 → ℂ) :
    partDV Complex.imCLM τ F f df = habCGOdvi τ F f df := by
  funext x; exact PiLp.ext fun m => by simp [partDV_apply, habCGOdvi, imVec_apply]

/-- **Rung B: the CGO solutions are real weak solutions.** If `ψ` satisfies the CGO identity
(`+` sign, as produced by `exists_habCGO_solP`), then both `Re` and `Im` of
`v = e^{x·ζ}(1 + Φψ)`, with gradients `Re ∇v` and `Im ∇v`, are real weak `H¹_loc` solutions of
`Δv = q_a v` (`HabWeakSolR`), with `v χ ∈ L²`, `χ ∇v ∈ L²`, `χ v b ∈ L²` for `b ∈ L³`, and
`v χ ∈ L⁶`, for every continuous compactly supported real `χ`. -/
theorem habCGO_weakSol {a : R3 → R3} (ha : Integrable a) (ha2' : Integrable fun x => ‖a x‖ ^ 2)
    (ha3 : MemLp a 3 volume) (hR : HabRealise6 τ F Φ DΦ)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = habPotForm a (fun x => u x * v x))
    (ψ : HabXDotSp τ F)
    (hψ : ∀ θ : 𝓢(R3, ℂ), ⟪habPhaseDot τ F ψ, habEmbedDot τ F θ⟫_ℂ =
      habPotForm a θ + B (habEmbedDot τ F θ) (habConjDot τ F ψ)) :
    (HabWeakSolR a (habCGOvr τ F (Φ ψ)) (habCGOdvr τ F (Φ ψ) fun n => DΦ n ψ) ∧
      (∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ →
        MemLp (fun x => habCGOvr τ F (Φ ψ) x * χ x) 2 volume) ∧
      (∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ →
        MemLp (fun x => χ x • habCGOdvr τ F (Φ ψ) (fun n => DΦ n ψ) x) 2 volume) ∧
      (∀ b : R3 → R3, MemLp b 3 volume → ∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ →
        MemLp (fun x => χ x • (habCGOvr τ F (Φ ψ) x • b x)) 2 volume) ∧
      (∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ →
        MemLp (fun x => habCGOvr τ F (Φ ψ) x * χ x) 6 volume)) ∧
    (HabWeakSolR a (habCGOvi τ F (Φ ψ)) (habCGOdvi τ F (Φ ψ) fun n => DΦ n ψ) ∧
      (∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ →
        MemLp (fun x => habCGOvi τ F (Φ ψ) x * χ x) 2 volume) ∧
      (∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ →
        MemLp (fun x => χ x • habCGOdvi τ F (Φ ψ) (fun n => DΦ n ψ) x) 2 volume) ∧
      (∀ b : R3 → R3, MemLp b 3 volume → ∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ →
        MemLp (fun x => χ x • (habCGOvi τ F (Φ ψ) x • b x)) 2 volume) ∧
      (∀ χ : R3 → ℝ, Continuous χ → HasCompactSupport χ →
        MemLp (fun x => habCGOvi τ F (Φ ψ) x * χ x) 6 volume)) := by
  have hr := part_weakSol Complex.reCLM hR ha ha2' ha3 hB ψ hψ
  have hi := part_weakSol Complex.imCLM hR ha ha2' ha3 hB ψ hψ
  rw [partV_re, partDV_re] at hr
  rw [partV_im, partDV_im] at hi
  exact ⟨hr, hi⟩

end ReIm

/-! ## Section 11: integral forms of the extensions `ℓ` and `B` -/

section Forms

variable {τ : ℝ}

/-- A smooth compactly supported cut-off which is `1` wherever `a ≠ 0`. -/
theorem exists_cutoff_supp {a : R3 → R3} (hac : HasCompactSupport a) :
    ∃ η : R3 → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧ HasCompactSupport η ∧
      ∀ x, a x = 0 ∨ η x = 1 := by
  have hc : HasCompactSupport fun x => ((‖a x‖ : ℝ) : ℂ) :=
    hac.comp_left (g := fun v : R3 => ((‖v‖ : ℝ) : ℂ)) (by simp)
  obtain ⟨η, h1, h2, h3⟩ := exists_cutoff_one hc
  refine ⟨η, h1, h2, fun x => ?_⟩
  by_cases hx : a x = 0
  · exact Or.inl hx
  · refine Or.inr ?_
    have hn : ((‖a x‖ : ℝ) : ℂ) ≠ 0 := by simpa using hx
    exact mul_left_cancel₀ hn (by rw [mul_one]; exact h3 x)

/-- **General `L² · L³ · L⁶` pairing.** For `‖k‖ ≤ ‖p‖ ‖q‖` with `p ∈ L²`, `q ∈ L³` and a
continuous compactly supported `c`, `ψ ↦ ∫ k c Φψ` is continuous with integrable integrands. -/
theorem pair_gen {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hR : HabRealise6 τ F Φ DΦ) {k : R3 → ℂ} (hkm : AEStronglyMeasurable k volume)
    {p q : R3 → ℝ} (hp : MemLp p 2 volume) (hq : MemLp q 3 volume)
    (hk : ∀ x, ‖k x‖ ≤ ‖p x‖ * ‖q x‖) {c : R3 → ℂ} (hc : Continuous c)
    (hcs : HasCompactSupport c) :
    (Continuous fun ψ => ∫ x, k x * (c x * Φ ψ x)) ∧
      ∀ ψ, Integrable fun x => k x * (c x * Φ ψ x) := by
  obtain ⟨c₀, hc₀, hb⟩ := eLpNorm_six_le_of_realise hR hc hcs
  obtain ⟨L, hL⟩ := hR.2.2.1 c hc hcs
  have hm : ∀ ψ, AEStronglyMeasurable (fun x => c x * Φ ψ x) volume :=
    fun ψ => (Lp.aestronglyMeasurable (L ψ)).congr (hL ψ)
  have hGm : ∀ ψ, AEStronglyMeasurable (fun x => k x * (c x * Φ ψ x)) volume :=
    fun ψ => hkm.mul (hm ψ)
  have hpm := hp.aestronglyMeasurable
  have hqm := hq.aestronglyMeasurable
  have hbd : ∀ ψ, eLpNorm (fun x => k x * (c x * Φ ψ x)) 1 volume ≤
      eLpNorm p 2 volume * (eLpNorm q 3 volume * ENNReal.ofReal (c₀ * ‖ψ‖)) := by
    intro ψ
    have h1 : eLpNorm (fun x => k x * (c x * Φ ψ x)) 1 volume ≤
        eLpNorm (fun x => ‖p x‖ * (‖q x‖ * ‖c x * Φ ψ x‖)) 1 volume := by
      refine eLpNorm_mono (hGm ψ) fun x => ?_
      rw [norm_mul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hk x) (norm_nonneg _)
    have h2 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
      (μ := volume) (fun r s : ℝ => r * s) 1 continuous_mul hpm.norm
      (hqm.norm.mul (hm ψ).norm) (Eventually.of_forall fun x => by simp [norm_mul])
      (hpqr := holderTriple_221)
    have h3 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 3) (q := 6) (r := 2)
      (μ := volume) (fun r s : ℝ => r * s) 1 continuous_mul hqm.norm
      (hm ψ).norm (Eventually.of_forall fun x => by simp [norm_mul])
      (hpqr := holderTriple_362)
    simp only [ENNReal.coe_one, one_mul] at h2 h3
    rw [eLpNorm_norm _ hpm] at h2
    rw [eLpNorm_norm _ hqm, eLpNorm_norm _ (hm ψ)] at h3
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ eLpNorm p 2 volume * (eLpNorm q 3 volume * eLpNorm (fun x => c x * Φ ψ x) 6 volume) := by
          gcongr; exact h3
      _ ≤ _ := by gcongr; exact hb ψ
  have hint : ∀ ψ, Integrable fun x => k x * (c x * Φ ψ x) := by
    intro ψ
    refine memLp_one_iff_integrable.mp ((hbd ψ).trans_lt ?_)
    exact ENNReal.mul_lt_top hp (ENNReal.mul_lt_top hq ENNReal.ofReal_lt_top)
  refine ⟨?_, hint⟩
  set A : ℝ := (eLpNorm p 2 volume * eLpNorm q 3 volume).toReal
  refine continuous_of_sub_bound _ (fun ψ ψ' => ?_) (A * c₀) (fun ψ => ?_)
  · rw [← integral_sub (hint ψ') (hint ψ)]
    refine integral_congr_ae ?_
    filter_upwards [ae_cut_sub hL ψ ψ'] with x hx
    rw [hx]; ring
  · have e1 := (eNorm_integral_le_lintegral_eNorm
      (fun x => k x * (c x * Φ ψ x))).trans
      ((eLpNorm_one_eq_lintegral_eNorm (hGm ψ)).symm.le.trans (hbd ψ))
    rw [← mul_assoc, ← ofReal_norm] at e1
    have hfin : eLpNorm p 2 volume * eLpNorm q 3 volume ≠ ∞ := ENNReal.mul_ne_top hp.ne hq.ne
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at e1
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp e1
    calc _ ≤ _ := this
      _ = A * c₀ * ‖ψ‖ := by ring

/-- **Integral form of `ℓ`.** The extension `ℓ` of `u ↦ ⟨q_a, u⟩` to `Ẋ^{1/2}_ζ` is the absolutely
convergent integral `ℓ ψ = ∫ |a|² Φψ - ∑ₘ aₘ ∂ₘΦψ`. -/
theorem habCGO_linForm {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ}
    {DΦ : R3 → HabXDotSp τ F → R3 → ℂ} {a : R3 → R3} (hac : HasCompactSupport a)
    (ha : Integrable a) (ha2' : Integrable fun x => ‖a x‖ ^ 2) (ha3 : MemLp a 3 volume)
    (hR : HabRealise6 τ F Φ DΦ) (ℓ : StrongDual ℂ (HabXDotSp τ F))
    (hℓ : ∀ u, ℓ (habEmbedDot τ F u) = habPotForm a u) (ψ : HabXDotSp τ F) :
    Integrable (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * Φ ψ x -
      ∑ m, ((a x m : ℝ) : ℂ) * DΦ (unitE m) ψ x) ∧
    ℓ ψ = ∫ x, (((‖a x‖ ^ 2 : ℝ) : ℂ) * Φ ψ x - ∑ m, ((a x m : ℝ) : ℂ) * DΦ (unitE m) ψ x) := by
  have ham := ha.aestronglyMeasurable
  have ha2 : MemLp a 2 volume := (memLp_two_iff_integrable_sq_norm ham).mpr ha2'
  obtain ⟨η, hη, hηc, hηa⟩ := exists_cutoff_supp hac
  have P6 := pair_L6 hR ham ha2 ha3 hη.continuous hηc
  have PC := fun m => (pair_coord hR ham ha2 hη.continuous hηc m).2 (unitE m)
  have hpt : ∀ ψ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * Φ ψ x - ∑ m, ((a x m : ℝ) : ℂ) * DΦ (unitE m) ψ x =
      ((‖a x‖ ^ 2 : ℝ) : ℂ) * (η x * Φ ψ x) -
        ∑ m, ((a x m : ℝ) : ℂ) * η x * DΦ (unitE m) ψ x := by
    intro ψ x
    rcases hηa x with h0 | h1
    · simp [h0]
    · simp [h1]
  have hI : ∀ ψ, ∫ x, (((‖a x‖ ^ 2 : ℝ) : ℂ) * Φ ψ x - ∑ m, ((a x m : ℝ) : ℂ) * DΦ (unitE m) ψ x) =
      (∫ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * (η x * Φ ψ x)) -
        ∑ m, ∫ x, ((a x m : ℝ) : ℂ) * η x * DΦ (unitE m) ψ x := by
    intro ψ
    rw [integral_congr_ae (Eventually.of_forall (hpt ψ)),
      integral_sub (P6.2 ψ) (integrable_finsetSum _ fun m _ => (PC m).2 ψ),
      integral_finsetSum _ fun m _ => (PC m).2 ψ]
  refine ⟨((P6.2 ψ).sub (integrable_finsetSum _ fun m _ => (PC m).2 ψ)).congr
    (Eventually.of_forall fun x => (hpt ψ x).symm), ?_⟩
  have hH : Continuous fun ψ : HabXDotSp τ F => ∫ x, (((‖a x‖ ^ 2 : ℝ) : ℂ) * Φ ψ x -
      ∑ m, ((a x m : ℝ) : ℂ) * DΦ (unitE m) ψ x) := by
    simp only [hI]
    exact P6.1.sub (continuous_finsetSum _ fun m _ => (PC m).1)
  have := (denseRange_habEmbedDot τ F).equalizer ℓ.continuous hH (funext fun u => ?_)
  · exact congrFun this ψ
  simp only [Function.comp_apply]
  rw [hℓ, habPotForm]
  refine integral_congr_ae ?_
  filter_upwards [hR.1 u, ae_all_iff.2 fun m => hR.2.1 (unitE m) u] with x hx hdx
  rw [hx, clm_apply_eq_sum (fderiv ℝ u x) (a x)]
  simp only [hdx, lineDerivOp_apply_eq_fderiv]

/-- Continuity in `ψ` (for fixed `χ`) and integrability of the integrand of `⟨q_a, Φψ Φ'χ⟩`. -/
theorem bil_cont {G G' : HabFrame} {Φ : HabXDotSp τ G → R3 → ℂ}
    {DΦ : R3 → HabXDotSp τ G → R3 → ℂ} {Φ' : HabXDotSp τ G' → R3 → ℂ}
    {DΦ' : R3 → HabXDotSp τ G' → R3 → ℂ} {a : R3 → R3} (hac : HasCompactSupport a)
    (ha : Integrable a) (ha3 : MemLp a 3 volume)
    (hR : HabRealise6 τ G Φ DΦ) (hR' : HabRealise6 τ G' Φ' DΦ') (χ : HabXDotSp τ G') :
    (Continuous fun ψ => ∫ x, (((‖a x‖ ^ 2 : ℝ) : ℂ) * (Φ ψ x * Φ' χ x) -
      ∑ m, ((a x m : ℝ) : ℂ) * (DΦ (unitE m) ψ x * Φ' χ x + Φ ψ x * DΦ' (unitE m) χ x))) ∧
    ∀ ψ, Integrable fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (Φ ψ x * Φ' χ x) -
      ∑ m, ((a x m : ℝ) : ℂ) * (DΦ (unitE m) ψ x * Φ' χ x + Φ ψ x * DΦ' (unitE m) χ x) := by
  have ham := ha.aestronglyMeasurable
  obtain ⟨η, hη, hηc, hηa⟩ := exists_cutoff_supp hac
  -- the fixed `χ` factors
  obtain ⟨L1, hL1⟩ := hR'.2.2.1 η hη.continuous hηc
  have m1 : AEStronglyMeasurable (fun x => η x * Φ' χ x) volume :=
    (Lp.aestronglyMeasurable (L1 χ)).congr (hL1 χ)
  have s1 : MemLp (fun x => ‖η x * Φ' χ x‖ • a x) 2 volume :=
    memLp_two_smul_of_six (hR'.2.2.2.2.2 χ η hη.continuous hηc).norm ha3
  have hcoord : ∀ m, AEStronglyMeasurable (fun x => ((a x m : ℝ) : ℂ)) volume := fun m =>
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((EuclideanSpace.proj m : R3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable ham)
  have hnorm2 : AEStronglyMeasurable (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (ham.norm.pow 2)
  -- term 1: `(|a|² η Φ'χ) (η Φψ)`
  have T1 := pair_gen hR (k := fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (η x * Φ' χ x))
    (hnorm2.mul m1) s1.norm ha3.norm (fun x => by
      simp only [norm_mul, Complex.norm_real, norm_norm, norm_smul, norm_pow]
      exact le_of_eq (by ring)) hη.continuous hηc
  -- term 2: `(aₘ η Φ'χ) DΦₘψ`
  have T2 := fun m => pair_L2 (hR.2.2.2.1 (unitE m))
    (k := fun x => ((a x m : ℝ) : ℂ) * (η x * Φ' χ x))
    (s1.norm.of_le ((hcoord m).mul m1) (Eventually.of_forall fun x => by
      have h1 := norm_coord_le (a x) m
      have h2 := mul_nonneg (norm_nonneg (η x)) (norm_nonneg (Φ' χ x))
      simp only [norm_mul, Complex.norm_real, norm_norm, norm_smul]
      nlinarith))
    (hac.mono fun x hx => by
      intro h0; apply hx; simp [h0])
  -- term 3: `(aₘ η DΦ'ₘχ) (η Φψ)`
  have T3 : ∀ m : Fin 3, (Continuous fun ψ => ∫ x, ((a x m : ℝ) : ℂ) *
      (η x * DΦ' (unitE m) χ x) * (η x * Φ ψ x)) ∧ ∀ ψ, Integrable fun x =>
      ((a x m : ℝ) : ℂ) * (η x * DΦ' (unitE m) χ x) * (η x * Φ ψ x) := fun m => by
    obtain ⟨L3, hL3⟩ := hR'.2.2.2.1 (unitE m) η hη.continuous hηc
    have m3 : AEStronglyMeasurable (fun x => η x * DΦ' (unitE m) χ x) volume :=
      (Lp.aestronglyMeasurable (L3 χ)).congr (hL3 χ)
    have p3 : MemLp (fun x => ‖η x * DΦ' (unitE m) χ x‖) 2 volume :=
      ((Lp.memLp (L3 χ)).ae_eq (hL3 χ)).norm
    exact pair_gen hR (k := fun x => ((a x m : ℝ) : ℂ) * (η x * DΦ' (unitE m) χ x))
      ((hcoord m).mul m3) p3 ha3.norm (fun x => by
        have h1 := norm_coord_le (a x) m
        have h2 := mul_nonneg (norm_nonneg (η x)) (norm_nonneg (DΦ' (unitE m) χ x))
        simp only [norm_mul, Complex.norm_real, norm_norm]
        nlinarith)
      hη.continuous hηc
  have hpt : ∀ ψ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * (Φ ψ x * Φ' χ x) -
      ∑ m, ((a x m : ℝ) : ℂ) * (DΦ (unitE m) ψ x * Φ' χ x + Φ ψ x * DΦ' (unitE m) χ x) =
      ((‖a x‖ ^ 2 : ℝ) : ℂ) * (η x * Φ' χ x) * (η x * Φ ψ x) -
        ∑ m, (((a x m : ℝ) : ℂ) * (η x * Φ' χ x) * DΦ (unitE m) ψ x +
          ((a x m : ℝ) : ℂ) * (η x * DΦ' (unitE m) χ x) * (η x * Φ ψ x)) := by
    intro ψ x
    rcases hηa x with h0 | h1
    · simp [h0]
    · simp only [h1, one_mul, Fin.sum_univ_three]; ring
  have iT : ∀ ψ m, Integrable fun x => ((a x m : ℝ) : ℂ) * (η x * Φ' χ x) * DΦ (unitE m) ψ x +
      ((a x m : ℝ) : ℂ) * (η x * DΦ' (unitE m) χ x) * (η x * Φ ψ x) := fun ψ m =>
    ((T2 m).2 ψ).add ((T3 m).2 ψ)
  have iS : ∀ ψ, Integrable fun x => ∑ m, (((a x m : ℝ) : ℂ) * (η x * Φ' χ x) * DΦ (unitE m) ψ x +
      ((a x m : ℝ) : ℂ) * (η x * DΦ' (unitE m) χ x) * (η x * Φ ψ x)) := fun ψ =>
    integrable_finsetSum _ fun m _ => iT ψ m
  have hI : ∀ ψ, ∫ x, (((‖a x‖ ^ 2 : ℝ) : ℂ) * (Φ ψ x * Φ' χ x) -
      ∑ m, ((a x m : ℝ) : ℂ) * (DΦ (unitE m) ψ x * Φ' χ x + Φ ψ x * DΦ' (unitE m) χ x)) =
      (∫ x, ((‖a x‖ ^ 2 : ℝ) : ℂ) * (η x * Φ' χ x) * (η x * Φ ψ x)) -
        ∑ m, ((∫ x, ((a x m : ℝ) : ℂ) * (η x * Φ' χ x) * DΦ (unitE m) ψ x) +
          ∫ x, ((a x m : ℝ) : ℂ) * (η x * DΦ' (unitE m) χ x) * (η x * Φ ψ x)) := by
    intro ψ
    rw [integral_congr_ae (Eventually.of_forall (hpt ψ)), integral_sub (T1.2 ψ) (iS ψ),
      integral_finsetSum _ fun m _ => iT ψ m]
    congr 1
    exact Finset.sum_congr rfl fun m _ => integral_add ((T2 m).2 ψ) ((T3 m).2 ψ)
  refine ⟨?_, fun ψ => ((T1.2 ψ).sub (iS ψ)).congr
    (Eventually.of_forall fun x => (hpt ψ x).symm)⟩
  simp only [hI]
  exact T1.1.sub (continuous_finsetSum _ fun m _ => (T2 m).1.add (T3 m).1)

/-- **Integral form of `B`.** The extension `B` of `(u, v) ↦ ⟨q_a, u v⟩` to
`Ẋ^{1/2}_ζ × Ẋ^{1/2}_{-ζ}` is the absolutely convergent integral
`B ψ χ = ∫ |a|² Φψ Φ'χ - ∑ₘ aₘ (∂ₘΦψ Φ'χ + Φψ ∂ₘΦ'χ)`. -/
theorem habCGO_bilForm {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ}
    {DΦ : R3 → HabXDotSp τ F → R3 → ℂ} {Φ' : HabXDotSp τ F.neg → R3 → ℂ}
    {DΦ' : R3 → HabXDotSp τ F.neg → R3 → ℂ} {a : R3 → R3} (hac : HasCompactSupport a)
    (ha : Integrable a) (ha3 : MemLp a 3 volume)
    (hR : HabRealise6 τ F Φ DΦ) (hR' : HabRealise6 τ F.neg Φ' DΦ')
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) = habPotForm a (fun x => u x * v x))
    (ψ : HabXDotSp τ F) (χ : HabXDotSp τ F.neg) :
    Integrable (fun x => ((‖a x‖ ^ 2 : ℝ) : ℂ) * (Φ ψ x * Φ' χ x) -
      ∑ m, ((a x m : ℝ) : ℂ) * (DΦ (unitE m) ψ x * Φ' χ x + Φ ψ x * DΦ' (unitE m) χ x)) ∧
    B ψ χ = ∫ x, (((‖a x‖ ^ 2 : ℝ) : ℂ) * (Φ ψ x * Φ' χ x) -
      ∑ m, ((a x m : ℝ) : ℂ) * (DΦ (unitE m) ψ x * Φ' χ x + Φ ψ x * DΦ' (unitE m) χ x)) := by
  refine ⟨(bil_cont hac ha ha3 hR hR' χ).2 ψ, ?_⟩
  -- step 1: `χ` Schwartz, by density in `ψ`
  have h1 : ∀ (v : 𝓢(R3, ℂ)) (ψ : HabXDotSp τ F), B ψ (habEmbedDot τ F.neg v) =
      ∫ x, (((‖a x‖ ^ 2 : ℝ) : ℂ) * (Φ ψ x * Φ' (habEmbedDot τ F.neg v) x) -
        ∑ m, ((a x m : ℝ) : ℂ) * (DΦ (unitE m) ψ x * Φ' (habEmbedDot τ F.neg v) x +
          Φ ψ x * DΦ' (unitE m) (habEmbedDot τ F.neg v) x)) := by
    intro v ψ
    have := (denseRange_habEmbedDot τ F).equalizer (B.continuous.clm_apply (continuous_const (y := habEmbedDot τ F.neg v)))
      (bil_cont hac ha ha3 hR hR' (habEmbedDot τ F.neg v)).1 (funext fun u => ?_)
    · exact congrFun this ψ
    simp only [Function.comp_apply]
    rw [hB, habPotForm]
    refine integral_congr_ae ?_
    filter_upwards [hR.1 u, hR'.1 v, ae_all_iff.2 fun m => hR.2.1 (unitE m) u,
      ae_all_iff.2 fun m => hR'.2.1 (unitE m) v] with x hu hv hdu hdv
    rw [hu, hv, fderiv_fun_mul (u.differentiableAt) (v.differentiableAt)]
    simp only [hdu, hdv, lineDerivOp_apply_eq_fderiv, add_apply, smul_apply, smul_eq_mul]
    rw [clm_apply_eq_sum (fderiv ℝ u x) (a x), clm_apply_eq_sum (fderiv ℝ v x) (a x)]
    simp only [Fin.sum_univ_three]
    ring
  -- step 2: density in `χ`
  have hc : Continuous fun χ : HabXDotSp τ F.neg =>
      ∫ x, (((‖a x‖ ^ 2 : ℝ) : ℂ) * (Φ ψ x * Φ' χ x) -
        ∑ m, ((a x m : ℝ) : ℂ) * (DΦ (unitE m) ψ x * Φ' χ x + Φ ψ x * DΦ' (unitE m) χ x)) :=
    (bil_cont hac ha ha3 hR' hR ψ).1.congr fun χ => integral_congr_ae
      (Eventually.of_forall fun x => by simp only [Fin.sum_univ_three]; ring)
  have := (denseRange_habEmbedDot τ F.neg).equalizer (B ψ).continuous hc
    (funext fun v => h1 v ψ)
  exact congrFun this χ

end Forms

end MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
