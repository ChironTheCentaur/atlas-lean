/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D

/-!
# Magnetic CGO solutions with a localized source (Theorem A, MS5 for A2)

The source of MS5c, tested against `θ w` with `θ = 1` on `ball 0 2`: `ℓ_θ(w) = magSrc a (θ w)`.
The solution identity is only ever used on tests supported in `ball 0 2`
(`isMagSolB_of_smooth (R := 2)`), where `θ` is invisible, so the amplitude `a` may be any Schwartz
function and the cutoff gradient `∇χ` of `a = χ e^{-iφ}` drops out of the source bound when `χ = 1`
near `tsupport θ`. Named bound: `HabMagSrcSmallLoc`. Headlines: `exists_magCGO_sol_src_loc`,
`exists_magCGO_sol_src_loc_unif`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D

open MeasureTheory Metric Filter LineDeriv
open scoped SchwartzMap ENNReal NNReal ComplexConjugate InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D

section Loc

variable {τ : ℝ} {F : HabFrame} {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
variable {P : MagPot} {R₀ : ℝ}

/-- `magCGO_conj_eq` with the identity `hℓ` asked only at the one test `χ`. -/
theorem magCGO_conj_eq_one (hR : HabRealise6 τ F Φ DΦ) (hP : MagCoeff P R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x)
    (a : 𝓢(R3, ℂ)) (ℓ : StrongDual ℂ (HabXDotSp τ F))
    (ψ : HabXDotSp τ F)
    (hψ : ψ = habCGOSrcDot τ F ℓ + habCGOOpDot τ F (habSesqOfBilinP τ F B) ψ)
    {χ : R3 → ℂ} (hχ : IsTest χ)
    (hℓ : conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
      (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
        ∫ x, habDeltaZeta τ F a x * χ x) :
    ∫ x, (magLeadIntegrand τ F (fun y => a y + Φ ψ y)
        (fun j y => pd j a y + DΦ (unitE j) ψ y) χ (fun j => pd j χ) x +
      magConjIntegrand τ F P (fun y => a y + Φ ψ y)
        (fun j y => pd j a y + DΦ (unitE j) ψ y) χ (fun j => pd j χ) x) = 0 := by
  -- the four pieces
  set La := fun x => magLeadIntegrand τ F a (fun j => pd j a) χ (fun j => pd j χ) x
  set Ca := fun x => magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x
  set Lf := fun x => magLeadIntegrand τ F (Φ ψ) (fun j => DΦ (unitE j) ψ) χ (fun j => pd j χ) x
  set Cf := fun x => magConjIntegrand τ F P (Φ ψ) (fun j => DΦ (unitE j) ψ) χ (fun j => pd j χ) x
  have hpt : ∀ x, magLeadIntegrand τ F (fun y => a y + Φ ψ y)
        (fun j y => pd j a y + DΦ (unitE j) ψ y) χ (fun j => pd j χ) x +
      magConjIntegrand τ F P (fun y => a y + Φ ψ y)
        (fun j y => pd j a y + DΦ (unitE j) ψ y) χ (fun j => pd j χ) x =
      (La x + Ca x) + (Lf x + Cf x) := by
    intro x
    simp only [La, Ca, Lf, Cf, magLeadIntegrand, magConjIntegrand, Fin.sum_univ_three]
    ring
  -- `a`-pieces are the `Φ (ι a)` pieces a.e.
  have hae : ∀ᵐ x, La x = magLeadIntegrand τ F (Φ (habEmbedDot τ F a))
        (fun j => DΦ (unitE j) (habEmbedDot τ F a)) χ (fun j => pd j χ) x ∧
      Ca x = magConjIntegrand τ F P (Φ (habEmbedDot τ F a))
        (fun j => DΦ (unitE j) (habEmbedDot τ F a)) χ (fun j => pd j χ) x := by
    filter_upwards [hR.1 a, hR.2.1 (unitE 0) a, hR.2.1 (unitE 1) a, hR.2.1 (unitE 2) a]
      with x h0 h1 h2 h3
    simp only [La, Ca, magLeadIntegrand, magConjIntegrand, Fin.sum_univ_three, h0, h1, h2, h3,
      pd_schwartz]
    exact ⟨trivial, trivial⟩
  have iLa : Integrable La := (integral_magLead_Phi hR hχ (habEmbedDot τ F a)).1.congr
    (hae.mono fun x h => h.1.symm)
  have iCa : Integrable Ca := ((pair_magConj hR hP hχ).2 (habEmbedDot τ F a)).congr
    (hae.mono fun x h => h.2.symm)
  obtain ⟨iLf, eLf⟩ := integral_magLead_Phi hR hχ ψ
  have iCf : Integrable Cf := (pair_magConj hR hP hχ).2 ψ
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add (f := fun x => La x + Ca x) (g := fun x => Lf x + Cf x)
      (iLa.add iCa) (iLf.add iCf),
    integral_add iLa iCa, integral_add iLf iCf]
  -- the values
  have vLa : ∫ x, La x = -∫ x, habDeltaZeta τ F a x * χ x := integral_magLead τ F a hχ
  have hfix := habCGO_identityP_of_fixed τ F B ℓ ψ hψ (habEmbedDot τ F (conjTest hχ.1 hχ.2))
  have hS := habS_identity hR hχ.1 hχ.2 ψ
  rw [hfix, map_add, hℓ, magP_identity hR hP hB hχ ψ] at hS
  have vLf : ∫ x, Lf x = -∑ m, ∫ x, (2 * habZeta τ F m * χ x - fderiv ℝ χ x (unitE m)) *
      DΦ (unitE m) ψ x := by
    rw [eLf, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pd, unitE]; ring
  rw [vLa, vLf, ← hS]
  ring

/-- `isMagSolB_cgo` with `hℓ` asked only on tests supported in `ball 0 2`. -/
theorem isMagSolB_cgo_loc (hR6 : HabRealise6 τ F Φ DΦ) (hP : MagCoeff P R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x)
    (a : 𝓢(R3, ℂ)) (ℓ : StrongDual ℂ (HabXDotSp τ F))
    (hℓ : ∀ (χ : R3 → ℂ) (hχ : IsTest χ), tsupport χ ⊆ ball (0 : R3) 2 →
      conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
      (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
        ∫ x, habDeltaZeta τ F a x * χ x)
    (ψ : HabXDotSp τ F)
    (hψ : ψ = habCGOSrcDot τ F ℓ + habCGOOpDot τ F (habSesqOfBilinP τ F B) ψ) :
    IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  obtain ⟨iF, iDF, wF, mF, mDF⟩ := cgoF_facts hR6 a ψ
  have m2 := mF 2 (Or.inl rfl)
  have m6 := mF 6 (Or.inr rfl)
  refine isMagSolB_of_smooth (R := 2) (by norm_num) (fun j => (hP.memLp_A le_rfl j).restrict _)
    (fun j => (hP.memLp_g le_rfl j).restrict _) ((hP.memLp_g0 le_rfl).restrict _)
    ⟨⟨memLp_ball_of_cut one_pos (cut_cgoU m2), fun j =>
      memLp_ball_of_cut one_pos (cut_cgoG m2 mDF j), fun φ hφ j =>
      weak_cgo iF iDF wF ⟨hφ.1, hφ.2.1⟩ j⟩, memLp_ball_of_cut one_pos (cut_cgoU m6)⟩
    (memLp_ball_of_cut two_pos (cut_cgoU m6)) (fun j => memLp_ball_of_cut two_pos
      (cut_cgoG m2 mDF j)) fun θ hθ hts => ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
    integral_magIntegrand_cgo _ _ hθ]
  · exact magCGO_conj_eq_one hR6 hP hB a ℓ ψ hψ (isTest_exp_mul τ F hθ)
      (hℓ _ (isTest_exp_mul τ F hθ) ((tsupport_mul_subset_right).trans hts))
  · have hxt : x ∉ tsupport θ := fun h => hx (hts h)
    have h0 : θ x = 0 := image_eq_zero_of_notMem_tsupport hxt
    have h1 : ∀ j, pd j θ x = 0 := fun j => by simp [pd, fderiv_of_notMem_tsupport ℝ hxt]
    simp [magIntegrand, h0, h1]

/-- **MS5b, localized.** `exists_magCGO_sol` with the identity `hℓ` asked only on tests supported
in `ball 0 2`. -/
theorem exists_magCGO_sol_loc (hP : MagCoeff P R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
        HabRealise6 τ F Φ DΦ ∧
        ∀ (a : 𝓢(R3, ℂ)) (ℓ : StrongDual ℂ (HabXDotSp τ F)),
          (∀ (χ : R3 → ℂ) (hχ : IsTest χ), tsupport χ ⊆ ball (0 : R3) 2 →
            conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
              (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
                ∫ x, habDeltaZeta τ F a x * χ x) →
          ∃ ψ : HabXDotSp τ F, ‖ψ‖ ≤ 2 * ‖ℓ‖ ∧
            IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  obtain ⟨C, hC, hBex⟩ := exists_magBilin_dot hP.magIntCoeff hP.A0 hP.g00 hP.gj0
  refine ⟨C, hC, fun τ hτ F ε hε hCε hsmall => ?_⟩
  obtain ⟨B, hBn, hB⟩ := hBex τ hτ F ε hε hsmall
  obtain ⟨Φ, DΦ, hR6⟩ := exists_habRealise6 hτ F
  refine ⟨Φ, DΦ, hR6, fun a ℓ hℓ => ?_⟩
  obtain ⟨ψ, hψ, hψn⟩ := exists_habCGO_fixed_dot τ F
    ((norm_habSesqOfBilinP_le τ F B).trans (hBn.trans hCε)) ℓ
  exact ⟨ψ, hψn, isMagSolB_cgo_loc hR6 hP hB a ℓ hℓ ψ hψ⟩

/-- The localized source `w ↦ magSrc a (θ w)`. -/
def magSrcLoc (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (a θ : 𝓢(R3, ℂ)) :
    𝓢(R3, ℂ) →ₗ[ℂ] ℂ :=
  (magSrc τ F hP a).comp (SchwartzMap.smulLeftCLM ℂ (⇑θ)).toLinearMap

theorem magSrcLoc_apply (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (a θ w : 𝓢(R3, ℂ)) :
    magSrcLoc τ F hP a θ w = magSrc τ F hP a (schwartzMul θ w) := rfl

/-- **The localized named source bound** (A2 discharges it):
`|magSrc a (θ w)|² ≤ S X^{1/2}_ζ(w)`. -/
def HabMagSrcSmallLoc (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (a θ : 𝓢(R3, ℂ)) (S : ℝ≥0∞) :
    Prop :=
  ∀ w : 𝓢(R3, ℂ), ‖magSrc τ F hP a (schwartzMul θ w)‖ₑ ^ 2 ≤ S * habX τ F (1 / 2) w

theorem schwartzMul_conjTest_eq {θ : 𝓢(R3, ℂ)} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    {χ : R3 → ℂ} (hχ : IsTest χ) (hts : tsupport χ ⊆ ball (0 : R3) 2) :
    schwartzMul θ (conjTest hχ.1 hχ.2) = conjTest hχ.1 hχ.2 := by
  ext x
  rw [schwartzMul_apply, conjTest_apply]
  by_cases hx : x ∈ ball (0 : R3) 2
  · rw [hθ x hx, one_mul]
  · have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hts h)
    simp [this]

theorem magSrcLoc_local (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (a : 𝓢(R3, ℂ))
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) {φ : 𝓢(R3, ℂ)}
    (hφ : ∀ x ∈ ball (0 : R3) (max Rθ 0 + 1), φ x = 1) (w : 𝓢(R3, ℂ)) :
    magSrcLoc τ F hP a θ w = magSrcLoc τ F hP a θ (schwartzMul φ w) := by
  simp only [magSrcLoc_apply]
  congr 1
  ext x
  simp only [schwartzMul_apply]
  by_cases h : θ x = 0
  · simp [h]
  · have hx : x ∈ ball (0 : R3) (max Rθ 0 + 1) := by
      have : ‖x‖ ≤ Rθ := le_of_not_gt fun h' => h (hθs x h')
      simp only [mem_ball, dist_zero_right]
      linarith [le_max_left Rθ 0]
    rw [hφ x hx, one_mul]

/-- **MS5, localized source, per frame.** For Theorem A coefficients and a localizer `θ`
(`θ = 1` on `ball 0 2`, `θ = 0` off `closedBall 0 Rθ`) there is `C` such that at every frame where
the bilinear bound holds (`ε²`, `Cε ≤ 1/2`) and the localized source bound holds (`S²`), EVERY
Schwartz amplitude `a` gives `ψ` with `‖ψ‖ ≤ 2 C S` and a weak solution `e^{x·ζ}(a + Φψ)` in `B`. -/
theorem exists_magCGO_sol_src_loc_unif (hP : MagCoeff P R₀) {θ : 𝓢(R3, ℂ)} {Rθ : ℝ}
    (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1) (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
        HabRealise6 τ F Φ DΦ ∧
        ∀ a : 𝓢(R3, ℂ), ∀ S : ℝ, 0 ≤ S →
          HabMagSrcSmallLoc τ F hP.magIntCoeff a θ (ENNReal.ofReal (S ^ 2)) →
          ∃ ψ : HabXDotSp τ F, ‖ψ‖ ≤ 2 * (C * S) ∧
            IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  obtain ⟨C1, hC1, hsol⟩ := exists_magCGO_sol_loc hP
  obtain ⟨φ, hφ⟩ := exists_schwartz_one_on_ball Rθ
  obtain ⟨C2, hC2, hC⟩ := exists_habDual_dot_of_local φ
  refine ⟨max C1 C2, le_max_of_le_left hC1, fun τ hτ F ε hε hCε hB => ?_⟩
  obtain ⟨Φ, DΦ, hR6, hall⟩ := hsol τ hτ F ε hε
    ((mul_le_mul_of_nonneg_right (le_max_left C1 C2) hε).trans hCε) hB
  refine ⟨Φ, DΦ, hR6, fun a S hS hs => ?_⟩
  obtain ⟨ℓ, hℓn, hℓ⟩ := hC τ hτ F (magSrcLoc τ F hP.magIntCoeff a θ)
    (magSrcLoc_local τ F hP.magIntCoeff a hθs hφ) S hS hs
  obtain ⟨ψ, hψn, hψ⟩ := hall a ℓ fun χ hχ hts => by
    rw [hℓ, magSrcLoc_apply, schwartzMul_conjTest_eq hθ hχ hts, conj_magSrc_conjTest τ F _ a hχ]
  refine ⟨ψ, hψn.trans ?_, hψ⟩
  gcongr
  exact hℓn.trans (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hS)

/-- **MS5, localized source, one amplitude.** -/
theorem exists_magCGO_sol_src_loc (hP : MagCoeff P R₀) {θ : 𝓢(R3, ℂ)} {Rθ : ℝ}
    (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1) (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε S : ℝ), 0 ≤ ε → 0 ≤ S →
      C * ε ≤ 1 / 2 → HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∀ a : 𝓢(R3, ℂ), HabMagSrcSmallLoc τ F hP.magIntCoeff a θ (ENNReal.ofReal (S ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ)
        (ψ : HabXDotSp τ F), HabRealise6 τ F Φ DΦ ∧ ‖ψ‖ ≤ 2 * (C * S) ∧
        IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  obtain ⟨C, hC, h⟩ := exists_magCGO_sol_src_loc_unif hP hθ hθs
  refine ⟨C, hC, fun τ hτ F ε S hε hS hCε hB a hs => ?_⟩
  obtain ⟨Φ, DΦ, hR6, hall⟩ := h τ hτ F ε hε hCε hB
  obtain ⟨ψ, hψn, hψ⟩ := hall a S hS hs
  exact ⟨Φ, DΦ, ψ, hR6, hψn, hψ⟩

end Loc

end MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
