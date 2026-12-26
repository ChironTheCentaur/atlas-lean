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


/-! ### The `B`-part of `IV`: real arithmetic -/

section RateIV

open Real

theorem min_le_rpow_mul {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min a b ≤ a ^ t * b ^ (1 - t) := by
  have hm : 0 < min a b := lt_min ha hb
  calc min a b = (min a b) ^ t * (min a b) ^ (1 - t) := by
        rw [← Real.rpow_add hm]; simp
    _ ≤ a ^ t * b ^ (1 - t) := by
        exact mul_le_mul (Real.rpow_le_rpow hm.le (min_le_left _ _) ht0)
          (Real.rpow_le_rpow hm.le (min_le_right _ _) (by linarith)) (by positivity)
          (by positivity)

theorem core_IV_eq {t ε l m s : ℝ} (hl : 0 < l) (hm : 0 < m) (hs : 0 < s) :
    l ^ t * (m ^ (1 / 2 : ℝ) * s ^ (1 / 2 - 2 * ε) * l ^ (2 * ε)) ^ (1 - t) *
        l ^ (-(3 * t / 4)) * (s * m) ^ (-(1 / 2 : ℝ)) =
      l ^ (t / 4 + 2 * ε * (1 - t)) * m ^ (-(t / 2)) * s ^ (-(t / 2) - 2 * ε * (1 - t)) := by
  rw [Real.rpow_def_of_pos (by positivity : 0 < s * m), Real.log_mul hs.ne' hm.ne']
  simp only [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hm, Real.rpow_def_of_pos hs,
    ← Real.exp_add, ← Real.exp_mul]
  congr 1
  ring

/-- The real factor of the `B`-part of the `(k, j)` term of `IV`. -/
def tIV (σ ε t : ℝ) (k j : ℕ) : ℝ :=
  cutB ε (habLev σ j) ((2 : ℝ) ^ k) σ * ((2 : ℝ) ^ k) ^ (-(3 * t / 4)) *
    (σ * habLev σ j) ^ (-(1 / 2 : ℝ))

theorem tIV_nonneg {σ : ℝ} (hσ : 0 < σ) (ε t : ℝ) (k j : ℕ) : 0 ≤ tIV σ ε t k j := by
  have hl : 0 < habLev σ j := by unfold habLev; positivity
  have := (cutB_pos (ε := ε) hσ j k).le
  unfold tIV; positivity

theorem habLev_eq_mul {σ : ℝ} {j J : ℕ} (hj : j ≤ J) :
    habLev σ j = habLev σ J * 2 ^ (J - j) := by
  unfold habLev
  have e : (2 : ℝ) ^ J = 2 ^ j * 2 ^ (J - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [e]
  have : (0 : ℝ) < 2 ^ (J - j) := by positivity
  have : (0 : ℝ) < 2 ^ j := by positivity
  field_simp

theorem tIV_le {σ ε t : ℝ} (hσ : 0 < σ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {J : ℕ}
    {k j : ℕ} (hj : j ≤ J) :
    tIV σ ε t k j ≤ ((2 : ℝ) ^ (t / 4 + 2 * ε * (1 - t))) ^ k *
      (habLev σ J ^ (-(t / 2)) * ((2 : ℝ) ^ (-(t / 2))) ^ (J - j)) *
      σ ^ (-(t / 2) - 2 * ε * (1 - t)) := by
  have hm : 0 < habLev σ j := by unfold habLev; positivity
  have hmJ : 0 < habLev σ J := by unfold habLev; positivity
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  have hB := min_le_rpow_mul (a := (2 : ℝ) ^ k)
    (b := habLev σ j ^ (1 / 2 : ℝ) * σ ^ (1 / 2 - 2 * ε) * ((2 : ℝ) ^ k) ^ (2 * ε)) hl
    (by positivity) ht0 ht1
  unfold tIV cutB
  calc min ((2 : ℝ) ^ k) (habLev σ j ^ (1 / 2 : ℝ) * σ ^ (1 / 2 - 2 * ε) *
          ((2 : ℝ) ^ k) ^ (2 * ε)) * ((2 : ℝ) ^ k) ^ (-(3 * t / 4)) *
        (σ * habLev σ j) ^ (-(1 / 2 : ℝ))
      ≤ ((2 : ℝ) ^ k) ^ t * (habLev σ j ^ (1 / 2 : ℝ) * σ ^ (1 / 2 - 2 * ε) *
          ((2 : ℝ) ^ k) ^ (2 * ε)) ^ (1 - t) * ((2 : ℝ) ^ k) ^ (-(3 * t / 4)) *
        (σ * habLev σ j) ^ (-(1 / 2 : ℝ)) := by gcongr
    _ = ((2 : ℝ) ^ k) ^ (t / 4 + 2 * ε * (1 - t)) * habLev σ j ^ (-(t / 2)) *
          σ ^ (-(t / 2) - 2 * ε * (1 - t)) := core_IV_eq hl hm hσ
    _ = _ := by
        rw [pow_rpow_swap (by norm_num), habLev_eq_mul hj,
          Real.mul_rpow hmJ.le (by positivity), pow_rpow_swap (by norm_num)]

theorem geom_rev_le {q : ℝ} (hq : 1 < q) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), q ^ k ≤ q ^ K * (1 / (1 - q⁻¹)) := by
  have hq0 : 0 < q := by linarith
  have hi0 : 0 ≤ q⁻¹ := by positivity
  have hi1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have e : ∑ k ∈ Finset.range (K + 1), q ^ k = q ^ K * ∑ i ∈ Finset.range (K + 1), q⁻¹ ^ i := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiK : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show K + 1 - 1 - i = K - i by omega, inv_pow, ← div_eq_mul_inv,
      eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hiK]
  rw [e]
  gcongr
  exact geom_range_le hi0 hi1 (K + 1)

/-- The rate of the `B`-part of `IV`. -/
def rateIVc (σ ε t : ℝ) (K J : ℕ) : ℝ :=
  ((2 : ℝ) ^ K) ^ (t / 4 + 2 * ε * (1 - t)) *
      (1 / (1 - ((2 : ℝ) ^ (t / 4 + 2 * ε * (1 - t)))⁻¹)) *
    (habLev σ J ^ (-(t / 2)) * (1 / (1 - (2 : ℝ) ^ (-(t / 2))))) *
    σ ^ (-(t / 2) - 2 * ε * (1 - t))

theorem sum_tIV_le {σ ε t : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (K J : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1), tIV σ ε t k j ≤
      rateIVc σ ε t K J := by
  have hmJ : 0 < habLev σ J := by unfold habLev; positivity
  set a := t / 4 + 2 * ε * (1 - t)
  have ha : 0 < a := by
    have : 0 ≤ 2 * ε * (1 - t) := by have := sub_nonneg.2 ht1; positivity
    simp only [a]; linarith
  set q := (2 : ℝ) ^ a
  set r := (2 : ℝ) ^ (-(t / 2))
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) ha
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set c := σ ^ (-(t / 2) - 2 * ε * (1 - t))
  have hc : 0 ≤ c := by positivity
  set m := habLev σ J ^ (-(t / 2))
  have hm : 0 ≤ m := by positivity
  calc ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1), tIV σ ε t k j
      ≤ ∑ k ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (J + 1), q ^ k * (m * r ^ (J - j)) * c :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j hj =>
          tIV_le hσ ht0.le ht1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    _ = (∑ k ∈ Finset.range (K + 1), q ^ k) * (m * ∑ j ∈ Finset.range (J + 1), r ^ j) * c := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_range_reflect (fun j => r ^ j), Finset.mul_sum, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show J + 1 - 1 - j = J - j by omega]
    _ ≤ (q ^ K * (1 / (1 - q⁻¹))) * (m * (1 / (1 - r))) * c := by
        have h1 := geom_rev_le hq K
        have h2 := geom_range_le hr0 hr1 (J + 1)
        have : 0 ≤ ∑ k ∈ Finset.range (K + 1), q ^ k :=
          Finset.sum_nonneg fun _ _ => by positivity
        have : 0 ≤ q ^ K * (1 / (1 - q⁻¹)) := by
          have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
          have : 0 < 1 - q⁻¹ := by linarith
          positivity
        gcongr
    _ = rateIVc σ ε t K J := by
        unfold rateIVc
        rw [← pow_rpow_swap (by norm_num)]

theorem lowB_eq {t ε τ : ℝ} (hτ : 0 < τ) (k j : ℕ) :
    (32 : ℝ) ^ (1 / 2 : ℝ) * (4 * π * cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ / (2 * π * 2 ^ k)) *
        ((2 : ℝ) ^ k) ^ (1 - 3 * t / 4) * sB τ j = 16 * tIV τ ε t k j := by
  have hpi := Real.pi_pos
  have hm : 0 < habLev τ j := by unfold habLev; positivity
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  have e : 16 * 2 ^ j / τ ^ 2 = 2 / (τ * habLev τ j) := by
    unfold habLev; field_simp; ring
  unfold sB tIV
  rw [e, Real.div_rpow (by norm_num) (by positivity),
    Real.rpow_neg (x := τ * habLev τ j) (by positivity),
    show (1 - 3 * t / 4) = 1 + (-(3 * t / 4)) by ring, Real.rpow_add hl, Real.rpow_one]
  have h8 := sqrt32_mul_sqrt2
  have hs : (τ * habLev τ j) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  generalize (τ * habLev τ j) ^ (1 / 2 : ℝ) = S at hs ⊢
  generalize ((2 : ℝ) ^ k) ^ (-(3 * t / 4)) = u
  generalize cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ = B
  have hl' : (2 : ℝ) ^ k ≠ 0 := hl.ne'
  generalize (2 : ℝ) ^ k = l at hl' ⊢
  generalize (32 : ℝ) ^ (1 / 2 : ℝ) = a at h8 ⊢
  generalize (2 : ℝ) ^ (1 / 2 : ℝ) = c at h8 ⊢
  field_simp
  linear_combination (4 * B * u) * h8

end RateIV

/-! ### Piece `IV`, rotation-averaged, low ladder steps -/

theorem habLev_le_of_not_isI {ε τ : ℝ} (hε : ε ≤ 1 / 2) (hτ : 0 < τ) {k j : ℕ}
    (hkτ : 4 * Real.pi * 2 ^ k ≤ τ / 4) (h : ¬ isI ε τ k j) :
    habLev τ j ≤ τ / (16 * Real.pi) := by
  unfold isI at h
  replace h := not_le.mp h
  have hpi := Real.pi_pos
  have h3 := Real.pi_gt_three
  have hl0 : (0 : ℝ) ≤ 2 ^ k := by positivity
  have hq : (2 : ℝ) ^ k / τ ≤ 1 / (16 * Real.pi) := by
    rw [div_le_div_iff₀ hτ (by positivity)]; nlinarith
  have hq1 : (2 : ℝ) ^ k / τ ≤ 1 := hq.trans (by rw [div_le_one (by positivity)]; nlinarith)
  have hA : cutA ε ((2 : ℝ) ^ k) τ ≤ τ / (16 * Real.pi) := by
    rw [cutA_eq hl0 hτ]
    have : ((2 : ℝ) ^ k / τ) ^ (2 - 2 * ε) ≤ ((2 : ℝ) ^ k / τ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hq1 (by linarith)
    rw [Real.rpow_one] at this
    calc τ * ((2 : ℝ) ^ k / τ) ^ (2 - 2 * ε) ≤ τ * (1 / (16 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (this.trans hq) hτ.le
      _ = τ / (16 * Real.pi) := by ring
  exact h.le.trans hA

theorem nuIV_le {ε τ : ℝ} (hτ : 0 < τ) (k j : ℕ) :
    nuIV τ ε k j ≤ nuII τ j + 4 * Real.pi * cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ := by
  have hpi := Real.pi_pos
  have hm : 0 < habLev τ j := by unfold habLev; positivity
  have hB := cutB_pos (ε := ε) hτ j k
  have : max (habLev τ j) (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ≤
      habLev τ j + cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ :=
    max_le (by linarith) (by linarith)
  unfold nuIV nuII
  nlinarith

theorem nuIV_nonneg {ε τ : ℝ} (hτ : 0 < τ) (k j : ℕ) : 0 ≤ nuIV τ ε k j := by
  have hpi := Real.pi_pos
  have hm : 0 < habLev τ j := by unfold habLev; positivity
  have : 0 ≤ max (habLev τ j) (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) := le_max_of_le_left hm.le
  unfold nuIV; positivity

theorem nuIV_le_tau {ε τ : ℝ} (hε : ε ≤ 1 / 2) (hτ : 0 < τ) {k j : ℕ}
    (hkτ : 4 * Real.pi * 2 ^ k ≤ τ / 4) (h : ¬ isI ε τ k j) : nuIV τ ε k j ≤ τ := by
  have hpi := Real.pi_pos
  have h3 := Real.pi_gt_three
  have hμ := habLev_le_of_not_isI hε hτ hkτ h
  have hB : cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ ≤ τ / (16 * Real.pi) := by
    refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hmax : max (habLev τ j) (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ) ≤ τ / (16 * Real.pi) :=
    max_le hμ hB
  have e : τ / (16 * Real.pi) + 4 * Real.pi * (τ / (16 * Real.pi)) =
      τ / (16 * Real.pi) + τ / 4 := by
    field_simp; ring
  have h16 : τ / (16 * Real.pi) ≤ τ / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  unfold nuIV
  calc habLev τ j + 4 * Real.pi * max (habLev τ j) (cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ)
      ≤ τ / (16 * Real.pi) + 4 * Real.pi * (τ / (16 * Real.pi)) := by gcongr
    _ ≤ τ := by rw [e]; linarith


/-- **Piece `IV`, rotation-averaged, low ladder steps** (`4π 2^k ≤ τ/4` on `s`, `μ_J ≤ 1`,
`A(1) ≤ μ_J`): `∫_U YIVq ≤ Dq · (rateII + 16 · rateIVc)`. -/
theorem lintegral_rot_YIVq_low (F : HabFrame) {t ε τ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8) (hτ : 0 < τ) {s : Finset ℕ}
    (hs : ∀ k ∈ s, 4 * Real.pi * 2 ^ k ≤ τ / 4) {K : ℕ} (hsK : s ⊆ Finset.range (K + 1)) {J : ℕ}
    (hJ : habLev τ J ≤ 1) (hJlow : cutA ε 1 τ ≤ habLev τ J) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hsg : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ U, YIVq τ (F.map (rotU U)) s J ε g0 g ∂rotRho ≤
      Dq t g0 g * ENNReal.ofReal (rateII t τ) +
        Dq t g0 g * ENNReal.ofReal (16 * rateIVc τ ε t K J) := by
  have hpi := Real.pi_pos
  have hm : ∀ k j, Measurable fun U : Rot => (if isI ε τ k j then 0 else
      qFac τ (F.map (rotU U)) (nuIV τ ε k j) k g0 g * shellR τ J j) := by
    intro k j
    by_cases h : isI ε τ k j
    · simp only [h, ↓reduceIte]; exact measurable_const
    · simp only [h, ↓reduceIte]; exact (measurable_qFac_rot F τ _ k hg0 hg).mul_const _
  set IIt : ℕ → ℕ → ℝ≥0∞ := fun k j => if isI ε τ k j then 0 else
    ENNReal.ofReal (32 * (nuII τ j / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) *
      qSum k g0 g * shellR τ J j with hIIt
  have hterm : ∀ k ∈ s, ∀ j ∈ Finset.range (J + 1),
      ∫⁻ U, (if isI ε τ k j then 0 else
        qFac τ (F.map (rotU U)) (nuIV τ ε k j) k g0 g * shellR τ J j) ∂rotRho ≤
      IIt k j + Dq t g0 g * ENNReal.ofReal (16 * tIV τ ε t k j) := by
    intro k hk j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    by_cases h : isI ε τ k j
    · simp [h]
    · simp only [h, ↓reduceIte, hIIt]
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exact absurd (h0 ▸ isI_zero hjJ hJlow hτ) h
        · exact h0
      have hkτ := hs k hk
      have hl : (0 : ℝ) < 2 * Real.pi * 2 ^ k := by positivity
      have hB := cutB_pos (ε := ε) hτ j k
      rw [lintegral_mul_const _ (measurable_qFac_rot F τ _ k hg0 hg)]
      have h1 := lintegral_rot_qFac_le F hτ (nuIV_nonneg hτ k j)
        (nuIV_le_tau (by linarith) hτ hkτ h) hk1 hkτ hg0 hg
      have hnu := nuIV_le (ε := ε) hτ k j
      have hn0 := nuII_nonneg hτ j
      -- the cut factor splits into the `II` factor and the `B` factor
      have hsplit : ENNReal.ofReal (32 * (nuIV τ ε k j / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (32 * (nuII τ j / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal ((32 : ℝ) ^ (1 / 2 : ℝ) *
            (4 * Real.pi * cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ / (2 * Real.pi * 2 ^ k))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          sqrt32_sq (by have := nuIV_nonneg (ε := ε) hτ k j; positivity),
          sqrt32_sq (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_add, ← add_div]
        gcongr
      have hq := qSum_le ht0 ht1 k hρ hg0 hg0m hs0 hg hgm hsg
      have hsh := shellR_le_sB hτ le_rfl hjJ (hJ.trans (by norm_num))
      calc (∫⁻ U, qFac τ (F.map (rotU U)) (nuIV τ ε k j) k g0 g ∂rotRho) * shellR τ J j
          ≤ (ENNReal.ofReal (32 * (nuIV τ ε k j / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) *
              qSum k g0 g) * shellR τ J j := by gcongr; exact h1
        _ ≤ ((ENNReal.ofReal (32 * (nuII τ j / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) +
              ENNReal.ofReal ((32 : ℝ) ^ (1 / 2 : ℝ) *
                (4 * Real.pi * cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ / (2 * Real.pi * 2 ^ k)))) *
              qSum k g0 g) * shellR τ J j := by gcongr
        _ = ENNReal.ofReal (32 * (nuII τ j / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) *
              qSum k g0 g * shellR τ J j +
            ENNReal.ofReal ((32 : ℝ) ^ (1 / 2 : ℝ) *
                (4 * Real.pi * cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ / (2 * Real.pi * 2 ^ k))) *
              qSum k g0 g * shellR τ J j := by ring
        _ ≤ ENNReal.ofReal (32 * (nuII τ j / (2 * Real.pi * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) *
              qSum k g0 g * shellR τ J j +
            ENNReal.ofReal ((32 : ℝ) ^ (1 / 2 : ℝ) *
                (4 * Real.pi * cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ / (2 * Real.pi * 2 ^ k))) *
              (Dq t g0 g * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - 3 * t / 4))) *
              ENNReal.ofReal (sB τ j) := by gcongr
        _ = _ := by
            have hA : 0 ≤ (32 : ℝ) ^ (1 / 2 : ℝ) *
                (4 * Real.pi * cutB ε (habLev τ j) ((2 : ℝ) ^ k) τ / (2 * Real.pi * 2 ^ k)) := by
              positivity
            have hL : 0 ≤ ((2 : ℝ) ^ k) ^ (1 - 3 * t / 4) := by positivity
            rw [← lowB_eq hτ k j, ENNReal.ofReal_mul (mul_nonneg hA hL), ENNReal.ofReal_mul hA]
            ring
  have hII : ∑ k ∈ s, ∑ j ∈ Finset.range (J + 1), IIt k j ≤
      Dq t g0 g * ENNReal.ofReal (rateII t τ) := by
    rcases s.eq_empty_or_nonempty with h0 | hne
    · subst h0; simp
    · have hK0 := hs _ (s.max'_mem hne)
      have hKτ : (2 : ℝ) ^ s.max' hne ≤ τ := by
        have := Real.pi_gt_three
        have : (0 : ℝ) ≤ 2 ^ s.max' hne := by positivity
        nlinarith
      exact sumII_le ht0 ht1 hε hτ hKτ (fun k hk => Finset.mem_range.2
        (Nat.lt_succ_of_le (s.le_max' k hk))) hJ hρ hg0 hg0m hs0 hg hgm hsg
  have hIV : ∑ k ∈ s, ∑ j ∈ Finset.range (J + 1), tIV τ ε t k j ≤ rateIVc τ ε t K J :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsK fun k _ _ =>
      Finset.sum_nonneg fun j _ => tIV_nonneg hτ ε t k j).trans (sum_tIV_le hτ hε0 ht0 ht1 K J)
  unfold YIVq
  rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun j _ => hm k j]
  calc ∑ k ∈ s, ∫⁻ U, ∑ j ∈ Finset.range (J + 1), (if isI ε τ k j then 0 else
          qFac τ (F.map (rotU U)) (nuIV τ ε k j) k g0 g * shellR τ J j) ∂rotRho
      ≤ ∑ k ∈ s, ∑ j ∈ Finset.range (J + 1),
          (IIt k j + Dq t g0 g * ENNReal.ofReal (16 * tIV τ ε t k j)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [lintegral_finsetSum _ fun j _ => hm k j]
        exact Finset.sum_le_sum fun j hj => hterm k hk j hj
    _ = ∑ k ∈ s, ∑ j ∈ Finset.range (J + 1), IIt k j +
          ∑ k ∈ s, ∑ j ∈ Finset.range (J + 1), Dq t g0 g * ENNReal.ofReal (16 * tIV τ ε t k j) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ _ := by
        refine add_le_add hII ?_
        have hnn : ∀ k j, 0 ≤ 16 * tIV τ ε t k j := fun k j => by
          have := tIV_nonneg hτ ε t k j; positivity
        calc ∑ k ∈ s, ∑ j ∈ Finset.range (J + 1), Dq t g0 g * ENNReal.ofReal (16 * tIV τ ε t k j)
            = Dq t g0 g * ENNReal.ofReal (∑ k ∈ s, ∑ j ∈ Finset.range (J + 1),
                16 * tIV τ ε t k j) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun j _ => hnn k j,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hnn k j, Finset.mul_sum]
          _ ≤ _ := by
              gcongr
              simp only [← Finset.mul_sum]
              linarith


/-! ### Piece `IV` at `λ ≍ τ`: the band, `(τ, U)`-averaged -/

section BandIV

open Real

/-- The generic band sum with a `τ`-free modulation `ν k j`. -/
def YbG (τ T : ℝ) (F : HabFrame) (Km Jm : ℕ) (ν : ℕ → ℕ → ℝ) (g0 : R3 → ℂ)
    (g : Fin 3 → R3 → ℂ) : ℝ≥0∞ :=
  ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1), qFac τ F (ν k j) k g0 g * ENNReal.ofReal (sB T j)

/-- The real factor of the generic band term. -/
def tG (t T : ℝ) (ν : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  (HabermanAvgInterp3D.boxC 16 * (2 * ν k j / (2 * π * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) *
    ((2 : ℝ) ^ k) ^ (1 - 3 * t / 4) * sB T j

theorem tG_nonneg (t : ℝ) {T : ℝ} (ν : ℕ → ℕ → ℝ) (k j : ℕ) : 0 ≤ tG t T ν k j := by
  have hb : 0 ≤ HabermanAvgInterp3D.boxC 16 := by unfold HabermanAvgInterp3D.boxC; norm_num
  unfold tG sB
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hb (sq_nonneg _)) _)
    (by positivity)) (by positivity)

theorem measurable_YbG_tau_rot (F : HabFrame) (T : ℝ) (Km Jm : ℕ) (ν : ℕ → ℕ → ℝ)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) :
    Measurable fun q : ℝ × Rot => YbG q.1 T (F.map (rotU q.2)) Km Jm ν g0 g := by
  unfold YbG
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun j _ =>
    (measurable_qFac_tau_rot F _ k hg0 hg).mul_const _

/-- **The generic band sum, `(τ, U)`-averaged over `τ ∈ [T, 2T]`.** -/
theorem lintegral_tau_rot_YbG_le (F : HabFrame) {t T : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hT : 16 * π ≤ T) (Km Jm : ℕ) {ν : ℕ → ℕ → ℝ} (hν : ∀ k j, 0 ≤ ν k j) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hs : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, YbG τ T (F.map (rotU U)) Km Jm ν g0 g ∂rotRho ≤
      ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal
        (∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1), tG t T ν k j)) := by
  have hpi := Real.pi_pos
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hm : ∀ (ν' : ℝ) k, Measurable fun q : ℝ × Rot => qFac q.1 (F.map (rotU q.2)) ν' k g0 g :=
    fun ν' k => measurable_qFac_tau_rot F ν' k hg0 hg
  have hmU : ∀ τ ν' k, Measurable fun U : Rot => qFac τ (F.map (rotU U)) ν' k g0 g :=
    fun τ ν' k => (hm ν' k).comp (f := fun U : Rot => ((τ, U) : ℝ × Rot)) measurable_prodMk_left
  have hmT : ∀ ν' k, Measurable fun τ : ℝ => ∫⁻ U, qFac τ (F.map (rotU U)) ν' k g0 g ∂rotRho :=
    fun ν' k => (hm ν' k).lintegral_prod_right' (ν := rotRho)
  have hinner : ∀ τ, ∫⁻ U, YbG τ T (F.map (rotU U)) Km Jm ν g0 g ∂rotRho =
      ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1),
        (∫⁻ U, qFac τ (F.map (rotU U)) (ν k j) k g0 g ∂rotRho) * ENNReal.ofReal (sB T j) := by
    intro τ
    unfold YbG
    rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun j _ =>
      (hmU τ _ k).mul_const _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lintegral_finsetSum _ fun j _ => (hmU τ _ k).mul_const _]
    exact Finset.sum_congr rfl fun j _ => lintegral_mul_const _ (hmU τ _ k)
  simp_rw [hinner]
  rw [lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun j _ =>
    (hmT _ k).mul_const _]
  have hterm : ∀ k ∈ bandS T Km, ∀ j, ∫⁻ τ in Icc T (2 * T),
      (∫⁻ U, qFac τ (F.map (rotU U)) (ν k j) k g0 g ∂rotRho) * ENNReal.ofReal (sB T j) ≤
      ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (tG t T ν k j)) := by
    intro k hk j
    simp only [bandS, Finset.mem_filter] at hk
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; have := hk.2; simp only [pow_zero, mul_one] at this; linarith
      · exact h
    have hkT : T ≤ 16 * (π * 2 ^ k) := by linarith [hk.2]
    rw [lintegral_mul_const _ (hmT _ k)]
    calc (∫⁻ τ in Icc T (2 * T), ∫⁻ U, qFac τ (F.map (rotU U)) (ν k j) k g0 g ∂rotRho) *
          ENNReal.ofReal (sB T j)
        ≤ ENNReal.ofReal T * (ENNReal.ofReal (HabermanAvgInterp3D.boxC 16 *
            (2 * ν k j / (2 * π * 2 ^ k)) ^ 2) ^ (1 / 2 : ℝ) *
            (Dq t g0 g * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (1 - 3 * t / 4)))) *
            ENNReal.ofReal (sB T j) := by
          gcongr
          refine (lintegral_tau_rot_qFac_le F hT0 (hν k j) hk1 hkT hg0 hg).trans ?_
          gcongr
          exact qSum_le ht0 ht1 k hρ hg0 hg0m hs0 hg hgm hs
      _ = ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (tG t T ν k j)) := by
          have hb : 0 ≤ HabermanAvgInterp3D.boxC 16 := by
            unfold HabermanAvgInterp3D.boxC; norm_num
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
          unfold tG
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring
  calc _ ≤ ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1),
        ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (tG t T ν k j)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [lintegral_finsetSum _ fun j _ => (hmT _ k).mul_const _]
        exact Finset.sum_le_sum fun j _ => hterm k hk j
    _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun j _ =>
          tG_nonneg t ν k j, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => tG_nonneg t ν k j, Finset.mul_sum,
          Finset.mul_sum]

theorem cutB_mono {ε lam μ μ' τ τ' : ℝ} (hε : ε ≤ 1 / 4) (hl : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hμμ : μ ≤ μ') (hτ : 0 ≤ τ) (hττ : τ ≤ τ') : cutB ε μ lam τ ≤ cutB ε μ' lam τ' := by
  unfold cutB
  refine min_le_min le_rfl ?_
  have h1 : μ ^ (1 / 2 : ℝ) ≤ μ' ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hμ hμμ (by norm_num)
  have h2 : τ ^ (1 / 2 - 2 * ε) ≤ τ' ^ (1 / 2 - 2 * ε) := Real.rpow_le_rpow hτ hττ (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.rpow_nonneg hτ _)
    (Real.rpow_nonneg (hμ.trans hμμ) _)) (Real.rpow_nonneg hl _)

end BandIV


/-- The `τ`-uniform modulation of the band of `IV` (`τ ≤ 2T`). -/
def nuIVB (T ε : ℝ) (k j : ℕ) : ℝ := nuIV (2 * T) ε k j

theorem nuIV_mono {ε τ T : ℝ} (hε : ε ≤ 1 / 4) (hτ : 0 < τ) (hτT : τ ≤ 2 * T) (k j : ℕ) :
    nuIV τ ε k j ≤ nuIVB T ε k j := by
  have hpi := Real.pi_pos
  have hm : 0 ≤ habLev τ j := by unfold habLev; positivity
  have hmm : habLev τ j ≤ habLev (2 * T) j := by unfold habLev; gcongr
  have hB := cutB_mono (ε := ε) (lam := (2 : ℝ) ^ k) hε (by positivity) hm hmm hτ.le hτT
  unfold nuIVB nuIV
  gcongr

/-- **The band of `IV` is dominated by a `τ`-uniform sum** for `τ ∈ [T, 2T]`. -/
theorem YIVq_band_le {τ T : ℝ} (hT : 0 < T) (hTτ : T ≤ τ) (hτT : τ ≤ 2 * T) (F : HabFrame)
    {K J Km Jm : ℕ} (hK : K ≤ Km) (hJ : J ≤ Jm) (hJ2 : habLev τ J ≤ 2) {ε : ℝ}
    (hε : ε ≤ 1 / 4) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0)
    (hg : ∀ i, Integrable (g i)) :
    YIVq τ F ((Finset.range (K + 1)).filter fun k => τ / 4 < 4 * Real.pi * 2 ^ k) J ε g0 g ≤
      YbG τ T F Km Jm (nuIVB T ε) g0 g := by
  have hτ : 0 < τ := hT.trans_le hTτ
  unfold YIVq YbG
  have hsub : ((Finset.range (K + 1)).filter fun k => τ / 4 < 4 * Real.pi * 2 ^ k) ⊆
      bandS T Km := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [bandS, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by linarith [hk.2]⟩
  refine le_trans (Finset.sum_le_sum fun k _ => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le)
  refine le_trans (Finset.sum_le_sum fun j hj => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hJ))
      fun _ _ _ => zero_le)
  have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  split_ifs
  · exact zero_le
  · exact mul_le_mul' (qFac_mono F (nuIV_mono hε hτ hτT k j) k hg0 hg)
      (shellR_le_sB hT hTτ hjJ hJ2)

section RateBIV

open Real

theorem sqrt_boxC_sq {x : ℝ} (hx : 0 ≤ x) :
    (HabermanAvgInterp3D.boxC 16 * x ^ 2) ^ (1 / 2 : ℝ) =
      HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) * x := by
  have hb : 0 ≤ HabermanAvgInterp3D.boxC 16 := by unfold HabermanAvgInterp3D.boxC; norm_num
  rw [Real.mul_rpow hb (by positivity), ← Real.sqrt_eq_rpow (x ^ 2), Real.sqrt_sq hx]

theorem bandB_eq {t ε T : ℝ} (hT : 0 < T) (k j : ℕ) :
    HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) *
        (2 * (4 * π * cutB ε (habLev (2 * T) j) ((2 : ℝ) ^ k) (2 * T)) / (2 * π * 2 ^ k)) *
        ((2 : ℝ) ^ k) ^ (1 - 3 * t / 4) * sB T j =
      4 * 8 ^ (1 / 2 : ℝ) * HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) * tIV (2 * T) ε t k j := by
  have hpi := Real.pi_pos
  have hm : 0 < habLev (2 * T) j := by unfold habLev; positivity
  have hl : (0 : ℝ) < 2 ^ k := by positivity
  have e : 16 * 2 ^ j / T ^ 2 = 8 / (2 * T * habLev (2 * T) j) := by
    unfold habLev; field_simp; ring
  unfold sB tIV
  rw [e, Real.div_rpow (by norm_num) (by positivity),
    Real.rpow_neg (x := 2 * T * habLev (2 * T) j) (by positivity),
    show (1 - 3 * t / 4) = 1 + (-(3 * t / 4)) by ring, Real.rpow_add hl, Real.rpow_one]
  have hs : (2 * T * habLev (2 * T) j) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  generalize (2 * T * habLev (2 * T) j) ^ (1 / 2 : ℝ) = S at hs ⊢
  generalize ((2 : ℝ) ^ k) ^ (-(3 * t / 4)) = u
  generalize cutB ε (habLev (2 * T) j) ((2 : ℝ) ^ k) (2 * T) = B
  have hl' : (2 : ℝ) ^ k ≠ 0 := hl.ne'
  generalize (2 : ℝ) ^ k = l at hl' ⊢
  field_simp

/-- The rate of the band of `IV`. -/
def rateBIV (t ε T : ℝ) (Km Jm : ℕ) : ℝ :=
  rateB t T + 4 * 8 ^ (1 / 2 : ℝ) * HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) *
    rateIVc (2 * T) ε t Km Jm

theorem sum_tG_IV_le {t ε T : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hε0 : 0 ≤ ε) (hT : 0 < T)
    (Km Jm : ℕ) :
    ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1), tG t T (nuIVB T ε) k j ≤
      rateBIV t ε T Km Jm := by
  have hpi := Real.pi_pos
  have hT2 : 0 < 2 * T := by positivity
  set c := 4 * 8 ^ (1 / 2 : ℝ) * HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ)
  have hc : 0 ≤ c := by
    have hb : 0 ≤ HabermanAvgInterp3D.boxC 16 := by unfold HabermanAvgInterp3D.boxC; norm_num
    positivity
  have hterm : ∀ k j, tG t T (nuIVB T ε) k j ≤ tB t T k j + c * tIV (2 * T) ε t k j := by
    intro k j
    have hnu := nuIV_le (ε := ε) hT2 k j
    have hn0 := nuIV_nonneg (ε := ε) hT2 k j
    have hB := (cutB_pos (ε := ε) hT2 j k).le
    have hnB : 0 ≤ nuB T j := nuII_nonneg hT2 j
    have hl : (0 : ℝ) < 2 * π * 2 ^ k := by positivity
    have hL : 0 ≤ ((2 : ℝ) ^ k) ^ (1 - 3 * t / 4) := by positivity
    have hS : 0 ≤ sB T j := by unfold sB; positivity
    have hb : 0 ≤ HabermanAvgInterp3D.boxC 16 := by unfold HabermanAvgInterp3D.boxC; norm_num
    unfold tG tB
    rw [sqrt_boxC_sq (div_nonneg (by unfold nuIVB; linarith) hl.le),
      sqrt_boxC_sq (div_nonneg (by linarith) hl.le), ← bandB_eq hT k j]
    unfold nuIVB
    have : 2 * nuIV (2 * T) ε k j / (2 * π * 2 ^ k) ≤ 2 * nuB T j / (2 * π * 2 ^ k) +
        2 * (4 * π * cutB ε (habLev (2 * T) j) ((2 : ℝ) ^ k) (2 * T)) / (2 * π * 2 ^ k) := by
      rw [← add_div]; gcongr; unfold nuB; linarith
    calc HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) * (2 * nuIV (2 * T) ε k j / (2 * π * 2 ^ k)) *
          ((2 : ℝ) ^ k) ^ (1 - 3 * t / 4) * sB T j
        ≤ HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) * (2 * nuB T j / (2 * π * 2 ^ k) +
            2 * (4 * π * cutB ε (habLev (2 * T) j) ((2 : ℝ) ^ k) (2 * T)) / (2 * π * 2 ^ k)) *
          ((2 : ℝ) ^ k) ^ (1 - 3 * t / 4) * sB T j := by gcongr
      _ = _ := by ring
  have hIV : ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1), tIV (2 * T) ε t k j ≤
      rateIVc (2 * T) ε t Km Jm :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
      Finset.sum_nonneg fun j _ => tIV_nonneg hT2 ε t k j).trans
      (sum_tIV_le hT2 hε0 ht0 ht1 Km Jm)
  calc ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1), tG t T (nuIVB T ε) k j
      ≤ ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1),
          (tB t T k j + c * tIV (2 * T) ε t k j) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hterm k j
    _ = ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1), tB t T k j +
          c * ∑ k ∈ bandS T Km, ∑ j ∈ Finset.range (Jm + 1), tIV (2 * T) ε t k j := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ rateB t T + c * rateIVc (2 * T) ε t Km Jm := by
        gcongr
        exact sum_tB_le ht0 hT Km Jm
    _ = _ := rfl

end RateBIV


/-! ### Piece `IV` assembled: low part plus band, `(τ, U)`-averaged -/

section AssembleIV

open Real

/-- The `τ`-uniform rate of the `B`-part of `IV` on `[T, 2T]`; it is `≍ T^{-t/4}`
(`rateIVT_eq`). -/
def rateIVT (t ε T : ℝ) : ℝ :=
  (4 * T) ^ (t / 4 + 2 * ε * (1 - t)) *
      (1 / (1 - ((2 : ℝ) ^ (t / 4 + 2 * ε * (1 - t)))⁻¹)) *
    ((1 / 2 : ℝ) ^ (-(t / 2)) * (1 / (1 - (2 : ℝ) ^ (-(t / 2))))) *
    T ^ (-(t / 2) - 2 * ε * (1 - t))

theorem rateIVT_eq {t ε T : ℝ} (hT : 0 < T) :
    rateIVT t ε T = 4 ^ (t / 4 + 2 * ε * (1 - t)) *
      (1 / (1 - ((2 : ℝ) ^ (t / 4 + 2 * ε * (1 - t)))⁻¹)) *
      ((1 / 2 : ℝ) ^ (-(t / 2)) * (1 / (1 - (2 : ℝ) ^ (-(t / 2))))) * T ^ (-(t / 4)) := by
  unfold rateIVT
  rw [Real.mul_rpow (by norm_num) hT.le, show -(t / 4) = (t / 4 + 2 * ε * (1 - t)) +
    (-(t / 2) - 2 * ε * (1 - t)) by ring,
    Real.rpow_add hT (t / 4 + 2 * ε * (1 - t)) (-(t / 2) - 2 * ε * (1 - t))]
  ring

theorem C1_nonneg {t ε : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hε0 : 0 ≤ ε) :
    0 ≤ 1 / (1 - ((2 : ℝ) ^ (t / 4 + 2 * ε * (1 - t)))⁻¹) := by
  have : 0 ≤ 2 * ε * (1 - t) := by have := sub_nonneg.2 ht1; positivity
  have hq : 1 < (2 : ℝ) ^ (t / 4 + 2 * ε * (1 - t)) := Real.one_lt_rpow (by norm_num) (by linarith)
  have : ((2 : ℝ) ^ (t / 4 + 2 * ε * (1 - t)))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  rw [one_div_nonneg]; linarith

theorem C2_nonneg {t : ℝ} (ht0 : 0 < t) : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-(t / 2))) := by
  have : (2 : ℝ) ^ (-(t / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  rw [one_div_nonneg]; linarith

theorem rateIVc_le_T {t ε T σ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hε0 : 0 ≤ ε) (hT : 0 < T)
    (hTσ : T ≤ σ) {K J : ℕ} (hK : (2 : ℝ) ^ K ≤ 4 * T) (hJ : 1 / 2 ≤ habLev σ J) :
    rateIVc σ ε t K J ≤ rateIVT t ε T := by
  have ha : 0 ≤ t / 4 + 2 * ε * (1 - t) := by
    have : 0 ≤ 2 * ε * (1 - t) := by have := sub_nonneg.2 ht1; positivity
    linarith
  have h1 := C1_nonneg ht0 ht1 hε0
  have h2 := C2_nonneg ht0
  have hA : ((2 : ℝ) ^ K) ^ (t / 4 + 2 * ε * (1 - t)) ≤ (4 * T) ^ (t / 4 + 2 * ε * (1 - t)) :=
    Real.rpow_le_rpow (by positivity) hK ha
  have hB : habLev σ J ^ (-(t / 2)) ≤ (1 / 2 : ℝ) ^ (-(t / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hJ (by linarith)
  have hC : σ ^ (-(t / 2) - 2 * ε * (1 - t)) ≤ T ^ (-(t / 2) - 2 * ε * (1 - t)) :=
    Real.rpow_le_rpow_of_nonpos hT hTσ (by linarith)
  have hσ0 : 0 ≤ σ ^ (-(t / 2) - 2 * ε * (1 - t)) := Real.rpow_nonneg (hT.le.trans hTσ) _
  unfold rateIVc rateIVT
  gcongr

theorem rateIVT_nonneg {t ε T : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hε0 : 0 ≤ ε) (hT : 0 ≤ T) :
    0 ≤ rateIVT t ε T := by
  have h1 := C1_nonneg ht0 ht1 hε0
  have h2 := C2_nonneg ht0
  unfold rateIVT; positivity

/-- **Piece `IV`, `(τ, U)`-averaged over `τ ∈ [T, 2T]`, every ladder step**, with `τ`-dependent
cut-offs `K τ ≤ Km`, `J τ ≤ Jm`. The rate `rateII + rateB + C · rateIVT` is
`≍ T^{-3t/8} + T^{-1/2} + T^{-t/4}`. -/
theorem lintegral_tau_rot_YIVq_rate (F : HabFrame) {t ε T : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8) (hT : 16 * π ≤ T) (K J : ℝ → ℕ) (Km Jm : ℕ)
    (hK : ∀ τ ∈ Icc T (2 * T), K τ ≤ Km) (hJm : ∀ τ ∈ Icc T (2 * T), J τ ≤ Jm)
    (hKm : (2 : ℝ) ^ Km ≤ 4 * T) (hJ : ∀ τ ∈ Icc T (2 * T), habLev τ (J τ) ≤ 1)
    (hJh : ∀ τ ∈ Icc T (2 * T), 1 / 2 ≤ habLev τ (J τ)) (hJmh : 1 / 2 ≤ habLev (2 * T) Jm)
    (hJlow : ∀ τ ∈ Icc T (2 * T), cutA ε 1 τ ≤ habLev τ (J τ)) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hsg : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, YIVq τ (F.map (rotU U)) (Finset.range (K τ + 1)) (J τ) ε
        g0 g ∂rotRho ≤
      ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateII t T + 16 * rateIVT t ε T +
        (rateB t T + 4 * 8 ^ (1 / 2 : ℝ) * HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) *
          rateIVT t ε T))) := by
  have hpi := Real.pi_pos
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hbm : Measurable fun τ => ∫⁻ U, YbG τ T (F.map (rotU U)) Km Jm (nuIVB T ε) g0 g ∂rotRho :=
    (measurable_YbG_tau_rot F T Km Jm _ hg0 hg).lintegral_prod_right' (ν := rotRho)
  have hpt : ∀ τ ∈ Icc T (2 * T),
      ∫⁻ U, YIVq τ (F.map (rotU U)) (Finset.range (K τ + 1)) (J τ) ε g0 g ∂rotRho ≤
        (∫⁻ U, YIVq τ (F.map (rotU U)) ((Finset.range (K τ + 1)).filter
          fun k => ¬ τ / 4 < 4 * π * 2 ^ k) (J τ) ε g0 g ∂rotRho) +
        ∫⁻ U, YbG τ T (F.map (rotU U)) Km Jm (nuIVB T ε) g0 g ∂rotRho := by
    intro τ hτ
    have hYbU : Measurable fun U : Rot => YbG τ T (F.map (rotU U)) Km Jm (nuIVB T ε) g0 g :=
      (measurable_YbG_tau_rot F T Km Jm _ hg0 hg).comp
        (f := fun U : Rot => ((τ, U) : ℝ × Rot)) measurable_prodMk_left
    have key : ∀ U : Rot, YIVq τ (F.map (rotU U)) (Finset.range (K τ + 1)) (J τ) ε g0 g ≤
        YIVq τ (F.map (rotU U)) ((Finset.range (K τ + 1)).filter
          fun k => ¬ τ / 4 < 4 * π * 2 ^ k) (J τ) ε g0 g +
        YbG τ T (F.map (rotU U)) Km Jm (nuIVB T ε) g0 g := by
      intro U
      have hb := YIVq_band_le hT0 hτ.1 hτ.2 (F.map (rotU U)) (hK τ hτ) (hJm τ hτ)
        ((hJ τ hτ).trans (by norm_num)) (ε := ε) (by linarith) hg0 hg
      have heq : YIVq τ (F.map (rotU U)) (Finset.range (K τ + 1)) (J τ) ε g0 g =
          YIVq τ (F.map (rotU U)) ((Finset.range (K τ + 1)).filter
            fun k => ¬ τ / 4 < 4 * π * 2 ^ k) (J τ) ε g0 g +
          YIVq τ (F.map (rotU U)) ((Finset.range (K τ + 1)).filter
            fun k => τ / 4 < 4 * π * 2 ^ k) (J τ) ε g0 g := by
        unfold YIVq
        refine Eq.trans ?_ (add_comm _ _)
        exact (Finset.sum_filter_add_sum_filter_not (Finset.range (K τ + 1))
          (fun k => τ / 4 < 4 * π * 2 ^ k) (fun k => ∑ j ∈ Finset.range (J τ + 1),
            if isI ε τ k j then (0 : ℝ≥0∞) else
              qFac τ (F.map (rotU U)) (nuIV τ ε k j) k g0 g * shellR τ (J τ) j)).symm
      rw [heq]
      exact add_le_add le_rfl hb
    exact (lintegral_mono key).trans (lintegral_add_right' _ hYbU.aemeasurable).le
  have hlow : ∀ τ ∈ Icc T (2 * T), (∫⁻ U, YIVq τ (F.map (rotU U))
      ((Finset.range (K τ + 1)).filter fun k => ¬ τ / 4 < 4 * π * 2 ^ k) (J τ) ε g0 g
        ∂rotRho) ≤
      Dq t g0 g * ENNReal.ofReal (rateII t T + 16 * rateIVT t ε T) := by
    intro τ hτ
    have hτ0 : 0 < τ := hT0.trans_le hτ.1
    have hKτ : (2 : ℝ) ^ K τ ≤ 4 * T :=
      (pow_le_pow_right₀ (by norm_num) (hK τ hτ)).trans hKm
    refine (lintegral_rot_YIVq_low F ht0 ht1 hε0 hε hτ0 (fun k hk => ?_)
      (Finset.filter_subset _ _) (hJ τ hτ) (hJlow τ hτ) hρ hg0 hg0m hs0 hg hgm hsg).trans ?_
    · exact not_lt.mp (Finset.mem_filter.1 hk).2
    · rw [ENNReal.ofReal_add (rateII_nonneg ht0.le hT0.le)
        (by have := rateIVT_nonneg ht0 ht1 hε0 hT0.le; positivity), mul_add]
      gcongr
      · exact rateII_anti ht0.le hT0 hτ.1
      · exact rateIVc_le_T ht0 ht1 hε0 hT0 hτ.1 hKτ (hJh τ hτ)
  have hIVc0 : 0 ≤ rateIVT t ε T := rateIVT_nonneg ht0 ht1 hε0 hT0.le
  have hb16 : 0 ≤ HabermanAvgInterp3D.boxC 16 := by unfold HabermanAvgInterp3D.boxC; norm_num
  calc ∫⁻ τ in Icc T (2 * T), ∫⁻ U, YIVq τ (F.map (rotU U)) (Finset.range (K τ + 1)) (J τ) ε
        g0 g ∂rotRho
      ≤ ∫⁻ τ in Icc T (2 * T), (Dq t g0 g * ENNReal.ofReal (rateII t T + 16 * rateIVT t ε T) +
          ∫⁻ U, YbG τ T (F.map (rotU U)) Km Jm (nuIVB T ε) g0 g ∂rotRho) :=
        setLIntegral_mono' measurableSet_Icc fun τ hτ =>
          (hpt τ hτ).trans (add_le_add (hlow τ hτ) le_rfl)
    _ = ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateII t T + 16 * rateIVT t ε T)) +
          ∫⁻ τ in Icc T (2 * T), ∫⁻ U, YbG τ T (F.map (rotU U)) Km Jm (nuIVB T ε) g0 g
            ∂rotRho := by
        rw [lintegral_add_right' _ hbm.aemeasurable, setLIntegral_const, Real.volume_Icc,
          show 2 * T - T = T by ring, mul_comm]
    _ ≤ ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateII t T + 16 * rateIVT t ε T)) +
          ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateB t T +
            4 * 8 ^ (1 / 2 : ℝ) * HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) *
              rateIVT t ε T)) := by
        refine add_le_add le_rfl ?_
        refine (lintegral_tau_rot_YbG_le F ht0 ht1 hT Km Jm
          (fun k j => by unfold nuIVB; exact nuIV_nonneg (by positivity) k j) hρ hg0 hg0m hs0
          hg hgm hsg).trans ?_
        gcongr
        refine (sum_tG_IV_le ht0 ht1 hε0 hT0 Km Jm).trans ?_
        unfold rateBIV
        gcongr
        exact rateIVc_le_T ht0 ht1 hε0 hT0 (by linarith) hKm hJmh
    _ = _ := by
        rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add (by
          have := rateII_nonneg ht0.le hT0.le; positivity) (by
          have := rateB_nonneg ht0 hT0.le; positivity)]

end AssembleIV

end MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D
