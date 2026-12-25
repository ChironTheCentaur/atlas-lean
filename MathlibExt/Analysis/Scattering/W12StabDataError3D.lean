/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12PairingExpand3D

/-!
# Data error in the exact pairing (CAL-STAB-ROUGH-W12, rung SB4, slice 1)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, Proposition 2.3 uses `Λ₁ = Λ₂` to get the exact pairing
`(B₁ - B₂)(w₁, w₂) = 0`. For the stability theorem the two DtN maps are only close. This file
carries a data error through the bottom of RC1's pairing chain.

* `HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ`: the two weak `H¹(Q_L)` DtN pairings differ by at most
  `δ ‖g‖ ‖h‖` for all `g h ∈ H¹(Q_L)` (`H¹` norms of extensions of the traces; this is implied by
  `‖Λ₁ - Λ₂‖_{H^{1/2} → H^{-1/2}} ≤ δ / C_tr²` with `C_tr` the trace constant of the cube).
* `hasWeakDtNDistLe_zero_iff`: `δ = 0` is exactly RC1's `HasEqualWeakH1MeasurableAnisoDtN`
  (so the new hypothesis is faithful to the old one).
* `abs_alessandrini_le_of_harmonic`: `|∫ (A₁ - A₂) ∇u₂·∇u₁| ≤ δ ‖u₁‖ ‖u₂‖` for harmonic pairs.
* `conjForm_sub_eq_alessandrini`, `abs_conjForm_sub_le`: the conjugated forms of
  `W12MollifiedIdentity3D` differ by the Alessandrini term, hence by at most
  `δ ‖χ₁ w₁‖ ‖χ₂ w₂‖` (this replaces `conjForm_eq_of_equalDtN`).
* `norm_conjFormC_sub_le`: the complex form, with constant `(a_r + a_i)(b_r + b_i)`.
* `norm_integral_pertPair_le` (**headline**): for the realised CGO pair of RC1 (the hypotheses of
  `W12PairingExpand3D.integral_pertPair_eq_zero` with `hdtn` replaced by `HasWeakDtNDistLe δ`),
  `‖∫_{Q_L} pert(r₁ - r₂, V₁ - V₂, G₁ - G₂)(u, u')‖ ≤ δ (a_r + a_i)(b_r + b_i)`, where
  `a_•, b_•` are the `H¹(Q_L)` norms of the real and imaginary parts of `χ₁ e^{x·ζ} u` and
  `χ₂ e^{-x·ζ} u'`.

With `δ = 0` the headline gives back `integral_pertPair_eq_zero`
(`integral_pertPair_eq_zero_of_dist`).

## Status

SB4 slice 1 of 3 (paper `PAPER_STABILITY.md` §4.5, Q7). Next: explicit `H¹` bounds for the cut
CGO parts (`a_•, b_• ≤ C τ e^{τ ρ_Q} ‖u‖`), then the error term through `compression_eq`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabDataError3D

open MeasureTheory

open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.BoxC2Dense3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D
open MathlibExt.Analysis.Scattering.W12ComplexPairing3D
open MathlibExt.Analysis.Scattering.W12PairingExpand3D
open MathlibExt.Analysis.Scattering.HabermanBrownDataLink3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.W12BoxConjSol3D
open MathlibExt.Analysis.Scattering.W12ConjSolBox3D
open MathlibExt.Analysis.Scattering.W12AdjointFrame3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ}

/-! ## Section 1: the data distance -/

/-- **The data distance.** The weak `H¹(Q_L)` DtN pairings of `A₁, A₂` differ by at most
`δ ‖g‖ ‖h‖`. -/
def HasWeakDtNDistLe (hL : 0 < L) {c_min C_max : ℝ} (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) (δ : ℝ) : Prop :=
  ∀ g h : H1Box3 L, |weakAnisoDtNPairingMeas hL hc_min hE₁ g h -
    weakAnisoDtNPairingMeas hL hc_min hE₂ g h| ≤ δ * ‖g‖ * ‖h‖

section Dist

variable (hL : 0 < L) {c_min C_max : ℝ} (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
  {hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁}
  {hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂}

/-- Equal data give distance `0`. -/
theorem hasWeakDtNDistLe_zero_of_equalDtN
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    HasWeakDtNDistLe hL hc_min hE₁ hE₂ 0 := by
  intro g h
  rw [weakAnisoDtNPairingMeas_eq_of_dense hL hc_min hdtn (boxC2Dense L hL) g h, sub_self,
    abs_zero, zero_mul, zero_mul]

/-- **Faithfulness.** Distance `0` is exactly RC1's equal-data hypothesis. -/
theorem hasWeakDtNDistLe_zero_iff :
    HasWeakDtNDistLe hL hc_min hE₁ hE₂ 0 ↔ HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂ := by
  refine ⟨fun h0 g h hg hh => ?_, hasWeakDtNDistLe_zero_of_equalDtN hL hc_min⟩
  have := h0 (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
  rw [zero_mul, zero_mul, abs_nonpos_iff, sub_eq_zero] at this
  exact this

/-- Distances can be enlarged. -/
theorem HasWeakDtNDistLe.mono {δ δ' : ℝ} (h : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ)
    (hδ : δ ≤ δ') : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ' := fun g k =>
  (h g k).trans (by gcongr)

/-- The distance is nonnegative as soon as some pairing data differ, and `0` is always allowed
for equal media: `refl`. -/
theorem hasWeakDtNDistLe_refl {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) :
    HasWeakDtNDistLe hL hc_min hE hE 0 :=
  hasWeakDtNDistLe_zero_of_equalDtN hL hc_min (hasEqualWeakH1MeasurableAnisoDtN_refl hL hc_min hE)

/-- **Alessandrini with data error.** For weakly harmonic `u₁` (medium 1) and `u₂` (medium 2),
`|∫ (A₁ - A₂) ∇u₂·∇u₁| ≤ δ ‖u₁‖ ‖u₂‖`. -/
theorem abs_alessandrini_le_of_harmonic {δ : ℝ} (hδ : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ)
    {u₁ u₂ : H1Box3 L} (hu₁ : IsWeakHarmonicMeas L hL A₁ u₁)
    (hu₂ : IsWeakHarmonicMeas L hL A₂ u₂) :
    |h1AnisoBilin L (fun x => A₁ x - A₂ x) u₂ u₁| ≤ δ * ‖u₁‖ * ‖u₂‖ := by
  have key := weak_aniso_alessandrini_H1_meas hL hc_min hE₁ hE₂ u₁ u₂
  rw [weakAnisoDirichletLiftMeas_eq_self hL hc_min hE₂ hu₂,
    weakAnisoDirichletLiftMeas_eq_self hL hc_min hE₁ hu₁] at key
  rw [← key]
  exact hδ u₁ u₂

end Dist

/-! ## Section 2: the conjugated forms with data error -/

/-- Four real bounds give the complex bound. -/
theorem norm_le_of_re_im {z : ℂ} {δ ar ai br bi : ℝ}
    (hre : |z.re| ≤ δ * ar * br + δ * ai * bi) (him : |z.im| ≤ δ * ar * bi + δ * ai * br) :
    ‖z‖ ≤ δ * (ar + ai) * (br + bi) := by
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  nlinarith

section Conj

variable (hL : 0 < L) {c_min C_max : ℝ} (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
  (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
  (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)

include hc_min hE₁ hE₂ in
/-- **(2.3) as an identity.** Without any data hypothesis, the two conjugated forms differ by the
Alessandrini term of the two cut solutions. -/
theorem conjForm_sub_eq_alessandrini {χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ} (hc₁ : IsCut χ₁ M₁)
    (hc₂ : IsCut χ₂ M₂) (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    {w₁ w₂ : H1Box3 L} (hw₁ : IsConjSol hL A₁ hc₁ w₁) (hw₂ : IsConjSol hL A₂ hc₂ w₂) :
    conjForm A₁ hc₁ w₁ w₂ - conjForm A₂ hc₂ w₁ w₂ =
      h1AnisoBilin L (fun x => A₁ x - A₂ x) (cutH1 hc₂ w₂) (cutH1 hc₁ w₁) := by
  have hc := isCut_sub hc₁ hc₂
  have hz₂ : cutH1 hc w₂ ∈ H10Box3 L hL := cutH1_mem_H10Box3_of_vanishes hc hL hb w₂
  have hz₁ : cutH1 hc w₁ ∈ H10Box3 L hL := cutH1_mem_H10Box3_of_vanishes hc hL hb w₁
  have e₂ : cutH1 hc₁ w₂ = cutH1 hc₂ w₂ + cutH1 hc w₂ := by
    rw [← cutH1_sub_cutH1 hc₁ hc₂ hc]; abel
  have e₁ : cutH1 hc₂ w₁ = cutH1 hc₁ w₁ - cutH1 hc w₁ := by
    rw [← cutH1_sub_cutH1 hc₁ hc₂ hc]; abel
  have hS₂ : ∀ᵐ x ∂(μBox3 L), (A₂ x).IsSymm := hE₂.2.mono fun x hx => hx.1
  have hS₁ : ∀ᵐ x ∂(μBox3 L), (A₁ x).IsSymm := hE₁.2.mono fun x hx => hx.1
  have k₁ : conjForm A₁ hc₁ w₁ w₂ = h1AnisoBilin L A₁ (cutH1 hc₂ w₂) (cutH1 hc₁ w₁) := by
    unfold conjForm
    rw [e₂, h1AnisoBilin_add_right_meas hL hc_min hE₁, hw₁ _ hz₂, add_zero,
      h1AnisoBilin_symm_meas hS₁]
  have k₂ : conjForm A₂ hc₂ w₁ w₂ = h1AnisoBilin L A₂ (cutH1 hc₂ w₂) (cutH1 hc₁ w₁) := by
    unfold conjForm
    rw [h1AnisoBilin_symm_meas hS₂, e₁, h1AnisoBilin_sub_right_meas hL hc_min hE₂, hw₂ _ hz₁,
      sub_zero]
  rw [k₁, k₂, h1AnisoBilin_sub_mat_meas hL hc_min hE₁ hE₂]

/-- **(2.3) with data error.** `|B₁(w₁, w₂) - B₂(w₁, w₂)| ≤ δ ‖χ₁ w₁‖ ‖χ₂ w₂‖`. -/
theorem abs_conjForm_sub_le {δ : ℝ} (hδ : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ)
    {χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ} (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂)
    (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    {w₁ w₂ : H1Box3 L} (hw₁ : IsConjSol hL A₁ hc₁ w₁) (hw₂ : IsConjSol hL A₂ hc₂ w₂) :
    |conjForm A₁ hc₁ w₁ w₂ - conjForm A₂ hc₂ w₁ w₂| ≤
      δ * ‖cutH1 hc₁ w₁‖ * ‖cutH1 hc₂ w₂‖ := by
  rw [conjForm_sub_eq_alessandrini hL hc_min hE₁ hE₂ hc₁ hc₂ hb hw₁ hw₂]
  exact abs_alessandrini_le_of_harmonic hL hc_min hδ hw₁ hw₂

/-- **The complex pairing with data error.** -/
theorem norm_conjFormC_sub_le {δ : ℝ} (hδ : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ)
    {χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ} (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂)
    (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    {w₁ w₂ : H1Box3 L × H1Box3 L}
    (h₁r : IsConjSol hL A₁ hc₁ w₁.1) (h₁i : IsConjSol hL A₁ hc₁ w₁.2)
    (h₂r : IsConjSol hL A₂ hc₂ w₂.1) (h₂i : IsConjSol hL A₂ hc₂ w₂.2) :
    ‖conjFormC A₁ hc₁ w₁ w₂ - conjFormC A₂ hc₂ w₁ w₂‖ ≤
      δ * (‖cutH1 hc₁ w₁.1‖ + ‖cutH1 hc₁ w₁.2‖) * (‖cutH1 hc₂ w₂.1‖ + ‖cutH1 hc₂ w₂.2‖) := by
  have rr := abs_conjForm_sub_le hL hc_min hE₁ hE₂ hδ hc₁ hc₂ hb h₁r h₂r
  have ii := abs_conjForm_sub_le hL hc_min hE₁ hE₂ hδ hc₁ hc₂ hb h₁i h₂i
  have ri := abs_conjForm_sub_le hL hc_min hE₁ hE₂ hδ hc₁ hc₂ hb h₁r h₂i
  have ir := abs_conjForm_sub_le hL hc_min hE₁ hE₂ hδ hc₁ hc₂ hb h₁i h₂r
  refine norm_le_of_re_im ?_ ?_
  · have e : (conjFormC A₁ hc₁ w₁ w₂ - conjFormC A₂ hc₂ w₁ w₂).re =
        (conjForm A₁ hc₁ w₁.1 w₂.1 - conjForm A₂ hc₂ w₁.1 w₂.1) -
          (conjForm A₁ hc₁ w₁.2 w₂.2 - conjForm A₂ hc₂ w₁.2 w₂.2) := by
      simp only [conjFormC, Complex.sub_re]; ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add rr ii)
  · have e : (conjFormC A₁ hc₁ w₁ w₂ - conjFormC A₂ hc₂ w₁ w₂).im =
        (conjForm A₁ hc₁ w₁.1 w₂.2 - conjForm A₂ hc₂ w₁.1 w₂.2) +
          (conjForm A₁ hc₁ w₁.2 w₂.1 - conjForm A₂ hc₂ w₁.2 w₂.1) := by
      simp only [conjFormC, Complex.sub_im]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add ri ir)

end Conj

/-! ## Section 3: the perturbation integral of the realised CGO pair -/

section Pert

variable {τ : ℝ} {F : HabFrame}
variable {γ₁ γ₂ χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ} {u : R3 → ℂ} {du : Fin 3 → R3 → ℂ}
  {u' : R3 → ℂ} {du' : Fin 3 → R3 → ℂ}

/-- **Headline (SB4 slice 1).** The exact pairing of `W12PairingExpand3D.integral_pertPair_eq_zero`
with the data hypothesis replaced by a data distance `δ`:
`‖∫_{Q_L} pert(r₁ - r₂, V₁ - V₂, G₁ - G₂)(u, u')‖ ≤ δ (a_r + a_i)(b_r + b_i)`, with `a_•, b_•` the
`H¹(Q_L)` norms of the real/imaginary parts of `χ₁ e^{x·ζ} u` and `χ₂ e^{-x·ζ} u'`. -/
theorem norm_integral_pertPair_le (hL : 0 < L) {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)} {δ : ℝ}
    (hδ : HasWeakDtNDistLe hL hc_min hE₁ hE₂ δ)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂)
    (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂) (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du)
    (hu' : CL2Loc u') (hdu' : ∀ m, CL2Loc (du' m)) (hw' : CWeakGrad u' du')
    (h₁r : IsConjSol hL (isoMat3 γ₁) hc₁ (expPartH1 (τ := τ) (F := F) Complex.reCLM hL hu hdu hw))
    (h₁i : IsConjSol hL (isoMat3 γ₁) hc₁ (expPartH1 (τ := τ) (F := F) Complex.imCLM hL hu hdu hw))
    (h₂r : IsConjSol hL (isoMat3 γ₂) hc₂
      (expPartH1 (τ := τ) (F := F.neg) Complex.reCLM hL hu' hdu' hw'))
    (h₂i : IsConjSol hL (isoMat3 γ₂) hc₂
      (expPartH1 (τ := τ) (F := F.neg) Complex.imCLM hL hu' hdu' hw')) :
    ‖∫ x, pertPair (habZeta τ F) (coefR γ₁ χ₁ - coefR γ₂ χ₂) (coefV γ₁ χ₁ - coefV γ₂ χ₂)
      (coefG γ₁ χ₁ - coefG γ₂ χ₂) u du u' du' x ∂(μBox3 L)‖ ≤
      δ * (‖cutH1 hc₁ (expPartH1 (τ := τ) (F := F) Complex.reCLM hL hu hdu hw)‖ +
          ‖cutH1 hc₁ (expPartH1 (τ := τ) (F := F) Complex.imCLM hL hu hdu hw)‖) *
        (‖cutH1 hc₂ (expPartH1 (τ := τ) (F := F.neg) Complex.reCLM hL hu' hdu' hw')‖ +
          ‖cutH1 hc₂ (expPartH1 (τ := τ) (F := F.neg) Complex.imCLM hL hu' hdu' hw')‖) := by
  rw [← conjFormC_sub_expPart hL hc_min hE₁ hE₂ hχ₁ hχ₂ hc₁ hc₂ hu hdu hw hu' hdu' hw']
  exact norm_conjFormC_sub_le hL hc_min hE₁ hE₂ hδ hc₁ hc₂ hb
    (w₁ := (expPartH1 (τ := τ) (F := F) Complex.reCLM hL hu hdu hw,
      expPartH1 (τ := τ) (F := F) Complex.imCLM hL hu hdu hw))
    (w₂ := (expPartH1 (τ := τ) (F := F.neg) Complex.reCLM hL hu' hdu' hw',
      expPartH1 (τ := τ) (F := F.neg) Complex.imCLM hL hu' hdu' hw'))
    h₁r h₁i h₂r h₂i

/-- **Consistency check.** With `δ = 0` the headline is RC1's exact pairing. -/
theorem integral_pertPair_eq_zero_of_dist (hL : 0 < L) {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hδ : HasWeakDtNDistLe hL hc_min hE₁ hE₂ 0)
    (hχ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hχ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂)
    (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂) (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    (hu : CL2Loc u) (hdu : ∀ m, CL2Loc (du m)) (hw : CWeakGrad u du)
    (hu' : CL2Loc u') (hdu' : ∀ m, CL2Loc (du' m)) (hw' : CWeakGrad u' du')
    (h₁r : IsConjSol hL (isoMat3 γ₁) hc₁ (expPartH1 (τ := τ) (F := F) Complex.reCLM hL hu hdu hw))
    (h₁i : IsConjSol hL (isoMat3 γ₁) hc₁ (expPartH1 (τ := τ) (F := F) Complex.imCLM hL hu hdu hw))
    (h₂r : IsConjSol hL (isoMat3 γ₂) hc₂
      (expPartH1 (τ := τ) (F := F.neg) Complex.reCLM hL hu' hdu' hw'))
    (h₂i : IsConjSol hL (isoMat3 γ₂) hc₂
      (expPartH1 (τ := τ) (F := F.neg) Complex.imCLM hL hu' hdu' hw')) :
    ∫ x, pertPair (habZeta τ F) (coefR γ₁ χ₁ - coefR γ₂ χ₂) (coefV γ₁ χ₁ - coefV γ₂ χ₂)
      (coefG γ₁ χ₁ - coefG γ₂ χ₂) u du u' du' x ∂(μBox3 L) = 0 := by
  have h := norm_integral_pertPair_le hL hc_min hδ hχ₁ hχ₂ hc₁ hc₂ hb hu hdu hw hu' hdu' hw'
    h₁r h₁i h₂r h₂i
  rw [zero_mul, zero_mul] at h
  exact norm_le_zero_iff.mp h

end Pert

end MathlibExt.Analysis.Scattering.W12StabDataError3D
