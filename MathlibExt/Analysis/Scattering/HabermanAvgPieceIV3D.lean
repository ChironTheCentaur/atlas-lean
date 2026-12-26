/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceIII3D

/-!
# Unbounded magnetic stability: piece `IV` of Haberman's Lemma aq, averaged

Haberman, arXiv 1512.01580, Lemma aq, piece `IV` (`magnetic-paper.tex` l.776): the amplitude is
`b_{(μ, B]}` with `B = cutB ε μ λ τ = min λ (μ^{1/2} τ^{1/2-2ε} λ^{2ε})`. Its Fourier support
moves the `q`-side by `4π max μ B`, so the `q`-side is cut to modulation
`nuIV = μ + 4π max μ B` (`tri_bBand_vCut_shift`), and the gain is `B/λ` instead of `μ/λ`.

This part: the bound on any frame, `‖IV‖ ≤ YIVq · 2 kLow ‖b‖∞ · X^{1/2}`, with `YIVq` free of
`b` and `v`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceIII3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The modulation of the `q`-side cut of the `(k, j)` term of `IV`. -/
def nuIV (τ ε : ℝ) (k j : ℕ) : ℝ :=
  habLev τ j + 4 * Real.pi * max (habLev τ j) (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ)

theorem cutB_pos {ε τ : ℝ} (hτ : 0 < τ) (j k : ℕ) : 0 < cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ := by
  have hl : 0 < habLev τ j := by unfold habLev; positivity
  unfold cutB
  exact lt_min (by positivity) (by positivity)

/-- The `q`-side of `IV` over the ladder steps `k ∈ s`, without the amplitude. -/
def YIVq (τ : ℝ) (F : HabFrame) (s : Finset ℕ) (J : ℕ) (ε : ℝ) (g0 : R3 → ℂ)
    (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  ∑ k ∈ s, ∑ j ∈ Finset.range (J + 1),
    if isI ε τ k j then 0 else qFac τ F (nuIV τ ε k j) k g0 g * shellR τ J j

theorem eLpNorm_bBand_top_le {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) {b : R3 → ℂ}
    (hb : Integrable b) :
    eLpNorm (bBand c1 c2 b) ⊤ volume ≤ 2 * kLow * eLpNorm b ⊤ volume := by
  unfold bBand
  refine (eLpNorm_sub_le le_top).trans ?_
  have := eLpNorm_lpLow_top_le h1 hb
  have := eLpNorm_lpLow_top_le h2 hb
  calc eLpNorm (lpLow c2 b) ⊤ volume + eLpNorm (lpLow c1 b) ⊤ volume
      ≤ kLow * eLpNorm b ⊤ volume + kLow * eLpNorm b ⊤ volume := by gcongr
    _ = 2 * kLow * eLpNorm b ⊤ volume := by ring

/-- One shifted pairing of `IV`. -/
theorem tri_IV_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {J j : ℕ} (hjJ : j ≤ J) {c : ℝ}
    (hc : 0 < c) {G b : R3 → ℂ} (hG : Integrable G) (hb : Integrable b) (v : 𝓢(R3, ℂ)) :
    ‖tri (𝓕⁻ G) (bBand (habLev τ j) c b) (vCut (modSet τ F J j) v)‖ₑ ≤
      cutL2 τ F (habLev τ j + 4 * Real.pi * max (habLev τ j) c) G *
        eLpNorm (bBand (habLev τ j) c b) ⊤ volume *
        (shellR τ J j * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  have hN : 0 < habLev τ j := by unfold habLev; positivity
  have hS := measurableSet_modSet τ F J j
  rw [tri_bBand_vCut_shift hG hb hN hc hS (fun ζ hζ => habMod_le_of_mem_modSet hjJ hζ) v]
  have hGi := hG.indicator
    (measurableSet_lowSet τ F (habLev τ j + 4 * Real.pi * max (habLev τ j) c))
  refine (tri_le_two_top_two
    (HabermanAvgInterp3D.continuous_fourierInv_of_integrable hGi).aestronglyMeasurable
    ((integrable_lpLow hc hb).sub (integrable_lpLow hN hb)).aestronglyMeasurable
    (memLp_top_vCut hS v).aestronglyMeasurable).trans ?_
  exact mul_le_mul' le_rfl (eLpNorm_vCut_modSet_le hτ F J j v)

/-- **One `(k, j)` term of `IV` on any frame.** -/
theorem aqKJ_IV_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {J j : ℕ} (hjJ : j ≤ J) (k : ℕ)
    {c : ℝ} (hc : 0 < c)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i))
    {b : R3 → ℂ} (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    {db : Fin 3 → R3 → ℂ} (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) :
    ‖aqKJ τ F J g0 g (bBand (habLev τ j) c b) (fun i => bBand (habLev τ j) c (db i)) v k j‖ₑ ≤
      qFac τ F (habLev τ j + 4 * Real.pi * max (habLev τ j) c) k g0 g *
        (2 * kLow * eLpNorm b ⊤ volume) *
        (shellR τ J j * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  have hN : 0 < habLev τ j := by unfold habLev; positivity
  rw [aqKJ_band_eq hN hc F J hg hb hbd hb' hdb v k j]
  have e0 : qLad k g0 = 𝓕⁻ (qG0 k g0) := by rw [qLad_eq_mcut]; rfl
  have ei : ∀ i, mcutD (qm k) ((2 : ℝ) ^ k) (g i) i = 𝓕⁻ (qGi k g i) := fun i => rfl
  rw [e0]
  simp only [ei]
  set ν := habLev τ j + 4 * Real.pi * max (habLev τ j) c
  set β := bBand (habLev τ j) c b
  have h0 := tri_IV_le hτ F hjJ hc (integrable_qG0 k hg0) hb v
  have hi := fun i => tri_IV_le hτ F hjJ hc (integrable_qGi k hg i) hb v
  have hE : eLpNorm β ⊤ volume ≤ 2 * kLow * eLpNorm b ⊤ volume := eLpNorm_bBand_top_le hN hc hb
  calc ‖tri (𝓕⁻ (qG0 k g0)) β (vCut (modSet τ F J j) v) +
        ∑ i, tri (𝓕⁻ (qGi k g i)) β (vCut (modSet τ F J j) v)‖ₑ
      ≤ ‖tri (𝓕⁻ (qG0 k g0)) β (vCut (modSet τ F J j) v)‖ₑ +
        ∑ i, ‖tri (𝓕⁻ (qGi k g i)) β (vCut (modSet τ F J j) v)‖ₑ :=
        (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))
    _ ≤ cutL2 τ F ν (qG0 k g0) * eLpNorm β ⊤ volume *
          (shellR τ J j * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) +
        ∑ i, cutL2 τ F ν (qGi k g i) * eLpNorm β ⊤ volume *
          (shellR τ J j * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) :=
        add_le_add h0 (Finset.sum_le_sum fun i _ => hi i)
    _ = qFac τ F ν k g0 g * eLpNorm β ⊤ volume *
          (shellR τ J j * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
        unfold qFac
        simp only [mul_assoc, ← Finset.sum_mul, add_mul]
    _ ≤ _ := by gcongr

/-- **Piece `IV` on any frame**: `‖aqIV‖ ≤ YIVq · 2 kLow ‖b‖∞ · X^{1/2}`. -/
theorem aqIV_le_frame {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (K J : ℕ) (ε : ℝ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) {b : R3 → ℂ}
    (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    {db : Fin 3 → R3 → ℂ} (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) :
    ‖aqIV τ F K J ε g0 g b db v‖ₑ ≤
      YIVq τ F (Finset.range (K + 1)) J ε g0 g * (2 * kLow * eLpNorm b ⊤ volume) *
        habX τ F (1 / 2) v ^ (1 / 2 : ℝ) := by
  unfold aqIV YIVq
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  split_ifs with h
  · simp
  · refine (aqKJ_IV_le hτ F hjJ k (cutB_pos hτ j k) hg0 hg hb hbd hb' hdb v).trans ?_
    unfold nuIV
    exact le_of_eq (by ring)

end MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D
