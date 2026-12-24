/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxCutoffMul3D

/-!
# The mollified Liouville identity for rough conductivities (RC1 rung 1a)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, Definition 2.2 and Proposition 2.3, on the cube
`Q_L = [-L/2, L/2]³`. In the paper `χ = e^{-H_ε}` with `H_ε` a mollification of `½ log γ`; the
identity below holds for ANY admissible cutoff `χ` (`C²`, bounded with bounded gradient), so it is
stated for such a `χ`.

For a conductivity matrix `A` and a cutoff `χ`, the conjugated energy form is
`B_χ(w, z) = ∫ A ∇(χ w) · ∇(χ z)` (`conjForm`). Writing it out
(`conjForm_iso_eq_integral`), for `A = γ · 1`,

  `B_χ(w, z) = ∫ γχ² ∇w·∇z + γχ ∇χ · (w ∇z + z ∇w) + γ |∇χ|² w z`,

which is the paper's `∫ a ∇w·∇z - G·∇(wz) + V w z` with `a = γχ²`, `G = -γχ∇χ`,
`V = γ|∇χ|²`.

* `conjForm_eq_of_equalDtN` (**Proposition 2.3, (2.3)**): if `A₁, A₂` have equal weak `H¹(Q_L)`
  DtN maps, `χ₁ - χ₂` vanishes on `∂Q_L`, and `χⱼ wⱼ` is a weak `Aⱼ`-solution, then
  `B₁(w₁, w₂) = B₂(w₁, w₂)`.

Uniform ellipticity is only used through `IsMeasurableAnisoElliptic`; no regularity of `A` is
used. In particular the identity applies to every bounded measurable `W^{1,2}` conductivity.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.BoxC2Dense3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {L : ℝ}

/-! ## Section 1: cutoffs are additive in `χ` -/

theorem gradVec_sub {χ₁ χ₂ : R3 → ℝ} (h₁ : ContDiff ℝ 1 χ₁) (h₂ : ContDiff ℝ 1 χ₂) (x : R3)
    (j : Fin 3) :
    gradVec (fun y => χ₁ y - χ₂ y) x j = gradVec χ₁ x j - gradVec χ₂ x j := by
  unfold gradVec
  rw [fderiv_fun_sub ((h₁.differentiable one_ne_zero) x) ((h₂.differentiable one_ne_zero) x)]
  rfl

theorem cutVec_sub_cut {χ₁ χ₂ : R3 → ℝ} (h₁ : ContDiff ℝ 1 χ₁) (h₂ : ContDiff ℝ 1 χ₂)
    (x : R3) (a : E4) :
    cutVec χ₁ x a - cutVec χ₂ x a = cutVec (fun y => χ₁ y - χ₂ y) x a := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [PiLp.sub_apply, cutVec_zero]; ring
  · simp only [PiLp.sub_apply, cutVec_succ, gradVec_sub h₁ h₂ x j]; ring

/-- `χ₁ U - χ₂ U = (χ₁ - χ₂) U` on `H¹(Q_L)`. -/
theorem cutH1_sub_cutH1 {χ₁ χ₂ : R3 → ℝ} {M₁ M₂ M : ℝ} (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂)
    (hc : IsCut (fun y => χ₁ y - χ₂ y) M) (U : H1Box3 L) :
    cutH1 hc₁ U - cutH1 hc₂ U = cutH1 hc U := by
  apply Subtype.ext
  apply Lp.ext
  rw [Submodule.coe_sub]
  filter_upwards [Lp.coeFn_sub (cutH1 hc₁ U : H1Ambient L) (cutH1 hc₂ U : H1Ambient L),
    cutH1_ae hc₁ U, cutH1_ae hc₂ U, cutH1_ae hc U] with x h0 h1 h2 h3
  rw [h0, Pi.sub_apply, h1, h2, h3, cutVec_sub_cut hc₁.c1 hc₂.c1]

/-- Building the cutoff for `χ₁ - χ₂`. -/
theorem isCut_sub {χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ} (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂) :
    IsCut (fun y => χ₁ y - χ₂ y) (M₁ + M₂) where
  smooth := hc₁.smooth.sub hc₂.smooth
  nonneg := add_nonneg hc₁.nonneg hc₂.nonneg
  bound x := (abs_sub _ _).trans (add_le_add (hc₁.bound x) (hc₂.bound x))
  gbound x j := by
    rw [gradVec_sub hc₁.c1 hc₂.c1]
    exact (abs_sub _ _).trans (add_le_add (hc₁.gbound x j) (hc₂.gbound x j))

/-! ## Section 2: the conjugated form and the exact pairing -/

/-- The conjugated energy form `B_χ(w, z) = ∫_{Q_L} A ∇(χ w) · ∇(χ z)`. -/
noncomputable def conjForm (A : AnisoMatR 3) {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M)
    (w z : H1Box3 L) : ℝ :=
  h1AnisoBilin L A (cutH1 hc w) (cutH1 hc z)

/-- `w` solves the conjugated equation `-div(A ∇(χ ·)) = 0` in the weak sense. -/
def IsConjSol (hL : 0 < L) (A : AnisoMatR 3) {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M)
    (w : H1Box3 L) : Prop :=
  IsWeakHarmonicMeas L hL A (cutH1 hc w)

/-- **Proposition 2.3, identity (2.3), of arXiv:2612.17170.** Equal weak `H¹(Q_L)` DtN maps,
two cutoffs that agree on `∂Q_L`, and solutions `wⱼ` of the two conjugated equations give
`B_{χ₁}^{A₁}(w₁, w₂) = B_{χ₂}^{A₂}(w₁, w₂)`. -/
theorem conjForm_eq_of_equalDtN (hL : 0 < L) {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    {χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ} (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂)
    (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    {w₁ w₂ : H1Box3 L} (hw₁ : IsConjSol hL A₁ hc₁ w₁) (hw₂ : IsConjSol hL A₂ hc₂ w₂) :
    conjForm A₁ hc₁ w₁ w₂ = conjForm A₂ hc₂ w₁ w₂ := by
  unfold conjForm
  set u₁ := cutH1 hc₁ w₁
  set u₂ := cutH1 hc₂ w₂
  have hc := isCut_sub hc₁ hc₂
  have hz₂ : cutH1 hc w₂ ∈ H10Box3 L hL := cutH1_mem_H10Box3_of_vanishes hc hL hb w₂
  have hz₁ : cutH1 hc w₁ ∈ H10Box3 L hL := cutH1_mem_H10Box3_of_vanishes hc hL hb w₁
  have e₂ : cutH1 hc₁ w₂ = u₂ + cutH1 hc w₂ := by
    rw [← cutH1_sub_cutH1 hc₁ hc₂ hc]; abel
  have e₁ : cutH1 hc₂ w₁ = u₁ - cutH1 hc w₁ := by
    rw [← cutH1_sub_cutH1 hc₁ hc₂ hc]; abel
  have hS₂ : ∀ᵐ x ∂(μBox3 L), (A₂ x).IsSymm := hE₂.2.mono fun x hx => hx.1
  have hS₁ : ∀ᵐ x ∂(μBox3 L), (A₁ x).IsSymm := hE₁.2.mono fun x hx => hx.1
  have hA := weak_alessandrini_zero_of_harmonic hL hc_min hdtn (boxC2Dense L hL) hw₁ hw₂
  rw [h1AnisoBilin_sub_mat_meas hL hc_min hE₁ hE₂] at hA
  rw [e₂, h1AnisoBilin_add_right_meas hL hc_min hE₁, hw₁ _ hz₂, add_zero,
    h1AnisoBilin_symm_meas hS₂, e₁, h1AnisoBilin_sub_right_meas hL hc_min hE₂, hw₂ _ hz₁,
    sub_zero, h1AnisoBilin_symm_meas hS₁]
  linarith

/-! ## Section 3: the conjugated form of an isotropic conductivity, written out -/

/-- Pointwise identity behind Definition 2.2: for `A = γ·1`,
`A ∇(χ a) · ∇(χ b) = γχ² ∇a·∇b + γχ ∇χ·(a₀ ∇b + b₀ ∇a) + γ|∇χ|² a₀ b₀`. -/
theorem iso_cutVec_integrand (γ χ : R3 → ℝ) (x : R3) (a b : E4) :
    dotProduct (fun i : Fin 3 => cutVec χ x a i.succ)
      ((isoMat3 γ x).mulVec (fun j : Fin 3 => cutVec χ x b j.succ)) =
    γ x * χ x ^ 2 * ∑ i : Fin 3, a i.succ * b i.succ
      + γ x * χ x * ∑ i : Fin 3, gradVec χ x i * (a 0 * b i.succ + b 0 * a i.succ)
      + γ x * (∑ i : Fin 3, gradVec χ x i ^ 2) * (a 0 * b 0) := by
  simp only [isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    dotProduct, cutVec_succ, Fin.sum_univ_three]
  ring

/-- **Definition 2.2 / the expanded form.** The conjugated isotropic form is
`∫ a ∇w·∇z - G·∇(wz) + V w z` with `a = γχ²`, `G = -γχ∇χ`, `V = γ|∇χ|²`. -/
theorem conjForm_iso_eq_integral (γ : R3 → ℝ) {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M)
    (w z : H1Box3 L) :
    conjForm (isoMat3 γ) hc w z =
      ∫ x, (γ x * χ x ^ 2 * ∑ i : Fin 3, (w.1 x : E4) i.succ * (z.1 x : E4) i.succ
        + γ x * χ x * ∑ i : Fin 3, gradVec χ x i *
            ((w.1 x : E4) 0 * (z.1 x : E4) i.succ + (z.1 x : E4) 0 * (w.1 x : E4) i.succ)
        + γ x * (∑ i : Fin 3, gradVec χ x i ^ 2) * ((w.1 x : E4) 0 * (z.1 x : E4) 0))
        ∂(μBox3 L) := by
  unfold conjForm h1AnisoBilin
  refine integral_congr_ae ?_
  filter_upwards [cutH1_ae hc w, cutH1_ae hc z] with x hw hz
  change dotProduct (fun i : Fin 3 => ((cutH1 hc w : H1Ambient L) x : E4) i.succ)
      ((isoMat3 γ x).mulVec (fun j : Fin 3 => ((cutH1 hc z : H1Ambient L) x : E4) j.succ)) = _
  rw [hw, hz, iso_cutVec_integrand]

end MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
