/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D

/-!
# The source functional of the magnetic CGO equation (Theorem A, MS5c)

Main results:
* `exists_habDual_dot_of_local`: Haberman's Lemma 6.2 for any localized linear functional
  (`X^{1/2}` bound ⇒ `Ẋ^{-1/2}` element, constant depending only on the cut-off).
* `magSrc`: the source functional `ℓ_a(w) = b(w, conj a) − ∫ conj(Δ_ζ a) w`, with
  `conj ℓ_a(conj χ) = ∫ magConj(a, χ) − ∫ (Δ_ζ a) χ` on tests (`conj_magSrc_conjTest`) and
  localization (`magSrc_local`, uses locality of `Δ_ζ`).
* `HabMagSrcSmall τ F hP a S`: the per-frame named input `|ℓ_a(w)|² ≤ S ‖w‖²_{X^{1/2}_ζ}`.
* `exists_magCGO_sol_src`: at a frame with both named bounds (bilinear `ε²`, `Cε ≤ 1/2`; source
  `S²`), `ψ` with `‖ψ‖ ≤ 2CS` and `u = e^{x·ζ}(a + Φψ)` solving MS0's `IsMagSolB`.
Per frame only: MS6 supplies the two named bounds at good frames.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D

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
open MathlibExt.Analysis.Scattering.HabermanLocalization3D
open scoped Laplacian

/-! ## Section 1: Lemma 6.2 for localized functionals -/

section Generic

/-- **Haberman's Lemma 6.2, any localized functional.** If `l w = l (φ w)` and
`|l w|² ≤ S² ‖w‖²_{X^{1/2}_ζ}`, then `l` extends to `ℓ ∈ (Ẋ^{1/2}_ζ)*` with `‖ℓ‖ ≤ C S`, `C`
depending only on `φ`. -/
theorem exists_habDual_dot_of_local (φ : 𝓢(R3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (l : 𝓢(R3, ℂ) →ₗ[ℂ] ℂ),
      (∀ w, l w = l (schwartzMul φ w)) → ∀ S : ℝ, 0 ≤ S →
      (∀ w, ‖l w‖ₑ ^ 2 ≤ ENNReal.ofReal (S ^ 2) * habX τ F (1 / 2) w) →
      ∃ ℓ : StrongDual ℂ (HabXDotSp τ F), ‖ℓ‖ ≤ C * S ∧ ∀ w, ℓ (habEmbedDot τ F w) = l w := by
  obtain ⟨C, hC0, hC⟩ := habermanLemma61 φ
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun τ hτ F l hloc S hS hX => ?_⟩
  refine exists_habDual_ext τ F l (by positivity) fun w => ?_
  refine norm_le_of_enorm_sq_le (by positivity) ?_
  rw [hloc]
  refine (hX _).trans ?_
  calc ENNReal.ofReal (S ^ 2) * habX τ F (1 / 2) (schwartzMul φ w)
      ≤ ENNReal.ofReal (S ^ 2) * (ENNReal.ofReal C * habXdot τ F (1 / 2) w) := by
        gcongr; exact hC τ hτ F w _ (schwartzMul_apply φ w)
    _ = ENNReal.ofReal ((Real.sqrt C * S * ‖habEmbedDot τ F w‖) ^ 2) := by
        rw [habXdot_half_eq, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow, mul_pow, Real.sq_sqrt hC0]
        ring

end Generic

/-! ## Section 2: locality of  -/

section Local

theorem lineDerivOp_eventually_zero (u : 𝓢(R3, ℂ)) (v : R3) {x : R3}
    (h : (u : R3 → ℂ) =ᶠ[nhds x] 0) : ((∂_{v} u : 𝓢(R3, ℂ)) : R3 → ℂ) =ᶠ[nhds x] 0 := by
  filter_upwards [h.eventually_nhds] with y hy
  have hy' : (u : R3 → ℂ) =ᶠ[nhds y] 0 := hy
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hy'.fderiv_eq]
  simp

theorem habDeltaZeta_eventually_zero (τ : ℝ) (F : HabFrame) (a : 𝓢(R3, ℂ)) {x : R3}
    (h : (a : R3 → ℂ) =ᶠ[nhds x] 0) :
    ((habDeltaZeta τ F a : 𝓢(R3, ℂ)) : R3 → ℂ) =ᶠ[nhds x] 0 := by
  set b := stdOrthonormalBasis ℝ R3
  have hΔ : ((Δ a : 𝓢(R3, ℂ)) : R3 → ℂ) =ᶠ[nhds x] 0 := by
    rw [SchwartzMap.laplacian_eq_sum b]
    have := (Filter.eventually_all (ι := Fin (Module.finrank ℝ R3))).mpr fun i =>
      lineDerivOp_eventually_zero _ (b i) (lineDerivOp_eventually_zero a (b i) h)
    filter_upwards [this] with y hy
    simp [hy]
  have h1 := lineDerivOp_eventually_zero a F.e1 h
  have h2 := lineDerivOp_eventually_zero a F.e2 h
  filter_upwards [hΔ, h1, h2] with y e0 e1 e2
  simp [habDeltaZeta, e0, e1, e2]

end Local

/-! ## Section 3: the source functional -/

section Src

variable {P : MagPot} {R₀ : ℝ}

theorem integrable_schwartz_mul (f w : 𝓢(R3, ℂ)) : Integrable fun x => f x * w x :=
  (w.integrable).bdd_mul f.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => SchwartzMap.norm_le_seminorm ℂ f x)

theorem integrable_conj_mul (f w : 𝓢(R3, ℂ)) : Integrable fun x => conj (f x) * w x :=
  (integrable_schwartz_mul (schwartzConj f) w).congr
    (Eventually.of_forall fun x => by simp only [schwartzConj_apply])

/-- `w ↦ ∫ conj(Δ_ζ a) w`. -/
def magDeltaLin (τ : ℝ) (F : HabFrame) (a : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) →ₗ[ℂ] ℂ where
  toFun w := ∫ x, conj (habDeltaZeta τ F a x) * w x
  map_add' w w' := by
    rw [← integral_add (integrable_conj_mul (habDeltaZeta τ F a) w)
      (integrable_conj_mul (habDeltaZeta τ F a) w')]
    congr 1; funext x; simp only [add_apply]; ring
  map_smul' c w := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    congr 1; funext x; simp only [smul_apply, smul_eq_mul]; ring

/-- **The source functional** `ℓ_a(w) = b(w, conj a) − ∫ conj(Δ_ζ a) w`: on tests,
`conj ℓ_a(conj χ) = ∫ magConj(a, χ) − ∫ (Δ_ζ a) χ`, i.e. `-L_{A,q,ζ} a` against `χ`. -/
def magSrc (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (a : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) →ₗ[ℂ] ℂ :=
  (magBilin τ F hP).flip (schwartzConj a) - magDeltaLin τ F a

theorem magSrc_apply (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (a w : 𝓢(R3, ℂ)) :
    magSrc τ F hP a w = (∫ x, magBilinIntegrand τ F P w (sGrad w) (schwartzConj a)
      (sGrad (schwartzConj a)) x) - ∫ x, conj (habDeltaZeta τ F a x) * w x := by
  simp only [magSrc, LinearMap.sub_apply, LinearMap.flip_apply, magBilin_apply]; rfl

/-- The identity `hℓ` of `exists_magCGO_sol`, on Schwartz level. -/
theorem conj_magSrc_conjTest (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (a : 𝓢(R3, ℂ))
    {χ : R3 → ℂ} (hχ : IsTest χ) :
    conj (magSrc τ F hP a (conjTest hχ.1 hχ.2)) =
      (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
        ∫ x, habDeltaZeta τ F a x * χ x := by
  rw [magSrc_apply, map_sub, ← integral_conj, ← integral_conj]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hb := congrArg conj (conj_magConjIntegrand τ F P a (fun j => pd j a) χ
      (fun j => pd j χ) x)
    rw [Complex.conj_conj] at hb
    have e1 : (fun j y => conj (pd j a y)) = sGrad (schwartzConj a) := by
      funext j y; rw [sGrad_schwartzConj, pd_schwartz]
    have e2 : (fun j y => conj (pd j χ y)) = sGrad (conjTest hχ.1 hχ.2) := by
      funext j y; rw [sGrad_conjTest hχ]
    have e3 : (fun y => conj (a y)) = ⇑(schwartzConj a) := by
      funext y; rw [schwartzConj_apply]
    have e4 : (fun y => conj (χ y)) = ⇑(conjTest hχ.1 hχ.2) := by
      funext y; rw [conjTest_apply]
    rw [e1, e2, e3, e4] at hb
    exact hb.symm
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_conj, conjTest_apply]

/-- **Localization of the source functional.** -/
theorem magSrc_local (τ : ℝ) (F : HabFrame) (hP : MagCoeff P R₀) {a : 𝓢(R3, ℂ)}
    (ha : ∀ x, R₀ < ‖x‖ → a x = 0) {φ : 𝓢(R3, ℂ)}
    (hφ : ∀ x ∈ Metric.ball (0 : R3) (max R₀ 0 + 1), φ x = 1) (w : 𝓢(R3, ℂ)) :
    magSrc τ F hP.magIntCoeff a w = magSrc τ F hP.magIntCoeff a (schwartzMul φ w) := by
  have hout : ∀ x ∉ Metric.ball (0 : R3) (max R₀ 0 + 1), R₀ < ‖x‖ := fun x hx => by
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx
    linarith [le_max_left R₀ 0]
  have hφa : schwartzMul φ (schwartzConj a) = schwartzConj a := by
    ext x
    rw [schwartzMul_apply, schwartzConj_apply]
    by_cases hx : x ∈ Metric.ball (0 : R3) (max R₀ 0 + 1)
    · rw [hφ x hx, one_mul]
    · rw [ha x (hout x hx), map_zero, mul_zero]
  have hB := magBilin_local τ F hP.magIntCoeff Metric.isOpen_ball hφ
    (fun j x hx => hP.A0 j x (hout x hx)) (fun x hx => hP.g00 x (hout x hx))
    (fun j x hx => hP.gj0 j x (hout x hx)) w (schwartzConj a)
  rw [hφa] at hB
  simp only [magSrc, LinearMap.sub_apply, LinearMap.flip_apply]
  rw [hB]
  congr 1
  change ∫ x, conj (habDeltaZeta τ F a x) * w x =
    ∫ x, conj (habDeltaZeta τ F a x) * schwartzMul φ w x
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [schwartzMul_apply]
  by_cases hx : x ∈ Metric.ball (0 : R3) (max R₀ 0 + 1)
  · rw [hφ x hx, one_mul]
  · have hev : (a : R3 → ℂ) =ᶠ[nhds x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hout x hx)]
        with y hy using ha y hy
    rw [(habDeltaZeta_eventually_zero τ F a hev).eq_of_nhds]
    simp

/-- **Per-frame named input for the source**: `|ℓ_a(w)|² ≤ S ‖w‖²_{X^{1/2}_ζ}`. MS6 discharges it
at good frames from Lemma aq (q-part), the gauge bounds (A-part) and the amplitude equation. -/
def HabMagSrcSmall (τ : ℝ) (F : HabFrame) (hP : MagIntCoeff P) (a : 𝓢(R3, ℂ)) (S : ℝ≥0∞) :
    Prop :=
  ∀ w : 𝓢(R3, ℂ), ‖magSrc τ F hP a w‖ₑ ^ 2 ≤ S * habX τ F (1 / 2) w

/-- **MS5c.** The source functional reaches `(Ẋ^{1/2}_ζ)*` with the identity `hℓ`. -/
theorem exists_magSrc_dot (hP : MagCoeff P R₀) {a : 𝓢(R3, ℂ)}
    (ha : ∀ x, R₀ < ‖x‖ → a x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (S : ℝ), 0 ≤ S →
      HabMagSrcSmall τ F hP.magIntCoeff a (ENNReal.ofReal (S ^ 2)) →
      ∃ ℓ : StrongDual ℂ (HabXDotSp τ F), ‖ℓ‖ ≤ C * S ∧
        ∀ (χ : R3 → ℂ) (hχ : IsTest χ), conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
          (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
            ∫ x, habDeltaZeta τ F a x * χ x := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_one_on_ball R₀
  obtain ⟨C, hC0, hC⟩ := exists_habDual_dot_of_local φ
  refine ⟨C, hC0, fun τ hτ F S hS hsm => ?_⟩
  obtain ⟨ℓ, hℓn, hℓ⟩ := hC τ hτ F (magSrc τ F hP.magIntCoeff a)
    (magSrc_local τ F hP ha hφ) S hS hsm
  refine ⟨ℓ, hℓn, fun χ hχ => ?_⟩
  rw [hℓ, conj_magSrc_conjTest τ F _ a hχ]

/-- **MS5 per frame: magnetic CGO solutions with explicit size.** For Theorem A coefficients and
an amplitude `a` vanishing off `closedBall 0 R₀` there is `C` such that at every frame where the
two named per-frame bounds hold (bilinear `ε²` with `Cε ≤ 1/2`, source `S²`), there is
`ψ ∈ Ẋ^{1/2}_ζ` with `‖ψ‖ ≤ 2 C S` and `u = e^{x·ζ}(a + Φψ)` is a weak solution in `B`. -/
theorem exists_magCGO_sol_src (hP : MagCoeff P R₀) {a : 𝓢(R3, ℂ)}
    (ha : ∀ x, R₀ < ‖x‖ → a x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε S : ℝ), 0 ≤ ε → 0 ≤ S →
      C * ε ≤ 1 / 2 → HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      HabMagSrcSmall τ F hP.magIntCoeff a (ENNReal.ofReal (S ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ)
        (ψ : HabXDotSp τ F), HabRealise6 τ F Φ DΦ ∧ ‖ψ‖ ≤ 2 * (C * S) ∧
        IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  obtain ⟨C1, hC1, hsol⟩ := exists_magCGO_sol hP
  obtain ⟨C2, hC2, hsrc⟩ := exists_magSrc_dot hP ha
  refine ⟨max C1 C2, le_max_of_le_left hC1, fun τ hτ F ε S hε hS hCε hB hs => ?_⟩
  obtain ⟨Φ, DΦ, hR6, hall⟩ := hsol τ hτ F ε hε
    ((mul_le_mul_of_nonneg_right (le_max_left C1 C2) hε).trans hCε) hB
  obtain ⟨ℓ, hℓn, hℓ⟩ := hsrc τ hτ F S hS hs
  obtain ⟨ψ, hψn, hψ⟩ := hall a ℓ hℓ
  refine ⟨Φ, DΦ, ψ, hR6, hψn.trans ?_, hψ⟩
  gcongr
  exact hℓn.trans (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hS)

end Src

end MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D
