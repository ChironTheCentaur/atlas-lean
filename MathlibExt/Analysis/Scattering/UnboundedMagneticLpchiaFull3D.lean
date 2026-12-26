/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaHalf3D

/-!
# d4 on all boxes (rung A2-3d-4g of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_D4.md`. Theorem A is **possibly new**; this file is one step
of Lemma lpchia (arXiv 1512.01580), not the theorem.

The boxes `i > j` come from the boxes `i ≤ j` of the rotated pair `(f ∘ rotQ, h ∘ rotQ)`, where
`rotQ` is the quarter turn `e₀ ↦ e₁`, `e₁ ↦ -e₀`, `e₂ ↦ e₂`. It keeps `|∂̄ f|` and the slice norms,
and swaps the two sides of a box.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open scoped ENNReal ContDiff SchwartzMap

/-- the quarter turn as a linear map. -/
def rotQL : R3 →ₗ[ℝ] R3 where
  toFun x := -(x 1) • ev 0 + x 0 • ev 1 + x 2 • ev 2
  map_add' x y := by simp only [PiLp.add_apply, neg_add, add_smul]; abel
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul, mul_neg]

theorem rotQL_apply (x : R3) (k : Fin 3) :
    rotQL x k = ![-(x 1), x 0, x 2] k := by
  fin_cases k <;> simp [rotQL, ev]

theorem inner_rotQL (x y : R3) : inner ℝ (rotQL x) (rotQL y) = inner ℝ x y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [rotQL_apply]; ring

/-- the inverse quarter turn. -/
def rotQLinv : R3 →ₗ[ℝ] R3 where
  toFun x := x 1 • ev 0 - x 0 • ev 1 + x 2 • ev 2
  map_add' x y := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
    smul_sub, smul_smul]

theorem rotQLinv_apply (x : R3) (k : Fin 3) :
    rotQLinv x k = ![x 1, -(x 0), x 2] k := by
  fin_cases k <;> simp [rotQLinv, ev]

/-- the quarter turn `e₀ ↦ e₁`, `e₁ ↦ -e₀`, `e₂ ↦ e₂`. -/
def rotQ : R3 ≃ₗᵢ[ℝ] R3 :=
  (LinearEquiv.ofLinearMap rotQL rotQLinv
    (by ext x k; fin_cases k <;> simp [rotQL_apply, rotQLinv_apply])
    (by ext x k; fin_cases k <;> simp [rotQL_apply, rotQLinv_apply])).isometryOfInner inner_rotQL

theorem rotQ_apply (x : R3) (k : Fin 3) : rotQ x k = ![-(x 1), x 0, x 2] k := rotQL_apply x k

theorem rotQ_hgt_sub_pl (b : ℝ) (y : ℝ × ℝ) :
    rotQ (hgt b - pl y) = hgt b - pl (-y.2, y.1) := by
  ext k; rw [rotQ_apply]; fin_cases k <;> simp [hgt, pl, ev]

theorem inner_ev0_rotQ (ξ : R3) : inner ℝ (ev 0) (rotQ ξ) = -inner ℝ (ev 1) ξ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [rotQ_apply, ev]

theorem inner_ev1_rotQ (ξ : R3) : inner ℝ (ev 1) (rotQ ξ) = inner ℝ (ev 0) ξ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [rotQ_apply, ev]

theorem rotQ_mem_boxS {μ l : ℝ} (ξ : R3) : rotQ ξ ∈ boxS l μ ↔ ξ ∈ boxS μ l := by
  simp only [boxS, Set.mem_ofPred_eq, inner_ev0_rotQ, inner_ev1_rotQ, abs_neg]; tauto

theorem rotQ_ev0 : rotQ (ev 0) = ev 1 := by
  ext k; rw [rotQ_apply]; fin_cases k <;> simp [ev]

theorem rotQ_ev1 : rotQ (ev 1) = -ev 0 := by
  ext k; rw [rotQ_apply]; fin_cases k <;> simp [ev]

/-- rotating the product swaps the sides of the box. -/
theorem lintegral_box_rotQ (g : R3 → ℂ) (μ l : ℝ) :
    ∫⁻ ξ in boxS μ l, ‖𝓕 (g ∘ rotQ) ξ‖ₑ ^ 2 = ∫⁻ ξ in boxS l μ, ‖𝓕 g ξ‖ₑ ^ 2 := by
  have e : boxS μ l = rotQ ⁻¹' boxS l μ := by ext ξ; exact (rotQ_mem_boxS ξ).symm
  simp_rw [fourier_comp_linearIsometry]
  rw [e]
  exact rotQ.measurePreserving.setLIntegral_comp_preimage_emb
    rotQ.toHomeomorph.measurableEmbedding (fun ζ => ‖𝓕 g ζ‖ₑ ^ 2) _

theorem dbar3_comp_rotQ {f : R3 → ℂ} (hf : Differentiable ℝ f) (x : R3) :
    dbar3 (f ∘ rotQ) x = -Complex.I * dbar3 f (rotQ x) := by
  have hd : ∀ v : R3, fderiv ℝ (f ∘ rotQ) x v = fderiv ℝ f (rotQ x) (rotQ v) := by
    intro v
    have := (hf (rotQ x)).hasFDerivAt.comp x rotQ.toContinuousLinearEquiv.hasFDerivAt
    rw [this.fderiv]; rfl
  simp only [dbar3, BoundedMagneticCalderonStatement3D.pd]
  rw [hd, hd]
  change fderiv ℝ f (rotQ x) (rotQ (ev 0)) + Complex.I * fderiv ℝ f (rotQ x) (rotQ (ev 1)) =
    -Complex.I * (fderiv ℝ f (rotQ x) (ev 0) + Complex.I * fderiv ℝ f (rotQ x) (ev 1))
  rw [rotQ_ev0, rotQ_ev1, map_neg]
  ring_nf; rw [Complex.I_sq]; ring

/-- the plane quarter turn `y ↦ (-y₂, y₁)`. -/
def turnE : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  MeasurableEquiv.prodComm.trans ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ))

theorem turnE_apply (y : ℝ × ℝ) : turnE y = (-y.2, y.1) := rfl

theorem measurePreserving_turnE : MeasurePreserving turnE :=
  ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure ℝ))).comp Measure.measurePreserving_swap

theorem sliceP_dbar3_rotQ {f : R3 → ℂ} (hf : Differentiable ℝ f) (b : ℝ) :
    sliceP 2 (dbar3 (f ∘ rotQ)) (hgt b) = sliceP 2 (dbar3 f) (hgt b) := by
  simp only [sliceP]
  have e : ∀ y : ℝ × ℝ, ‖dbar3 (f ∘ rotQ) (hgt b - pl y)‖ₑ ^ (2 : ℝ) =
      (fun z => ‖dbar3 f (hgt b - pl z)‖ₑ ^ (2 : ℝ)) (turnE y) := by
    intro y
    rw [dbar3_comp_rotQ hf, rotQ_hgt_sub_pl, eNorm_mul, turnE_apply]
    have hI : ‖-Complex.I‖ₑ = 1 := by
      rw [← ofReal_norm, norm_neg, Complex.norm_I, ENNReal.ofReal_one]
    rw [hI, one_mul]
  rw [lintegral_congr e]
  exact measurePreserving_turnE.lintegral_comp_emb turnE.measurableEmbedding
    (fun z => ‖dbar3 f (hgt b - pl z)‖ₑ ^ (2 : ℝ))

theorem lintegral_weight_rotQ (w : R3 → ℝ) (h : R3 → ℂ) :
    ∫⁻ η, ENNReal.ofReal (w η) * ‖𝓕 (h ∘ rotQ) η‖ₑ ^ 2 =
      ∫⁻ η, ENNReal.ofReal (w (rotQ.symm η)) * ‖𝓕 h η‖ₑ ^ 2 := by
  simp_rw [fourier_comp_linearIsometry]
  have e : ∀ η, ENNReal.ofReal (w η) * ‖𝓕 h (rotQ η)‖ₑ ^ 2 =
      (fun ζ => ENNReal.ofReal (w (rotQ.symm ζ)) * ‖𝓕 h ζ‖ₑ ^ 2) (rotQ η) := by
    intro η; simp
  rw [lintegral_congr e]
  exact rotQ.measurePreserving.lintegral_comp_emb rotQ.toHomeomorph.measurableEmbedding
    (fun ζ => ENNReal.ofReal (w (rotQ.symm ζ)) * ‖𝓕 h ζ‖ₑ ^ 2)

/-- **d4 over all boxes**: the boxes `i ≤ j` from `halfsum_le`, the boxes `i ≥ j` from
`halfsum_le` for the pair turned by `rotQ`. -/
theorem fullsum_le {σ : ℝ} (hσ : 0 < σ) {shell : ℝ → Set R3}
    (hsh : ∀ κ, MeasurableSet (shell κ)) (hIII : HighCase shell) {w : R3 → ℝ}
    (hWI : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
      ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
        (boxS (4 * 2 ^ q.1) (4 * 2 ^ q.2)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * w η))
    (hWII : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
      ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 + 5 then (1 : ℝ≥0∞) else 0) *
        ((q.2.1 : ℝ≥0∞) + 6) * ((2 : ℝ≥0∞) ^ (q.2.1 + q.2.2))⁻¹ *
        (boxS (5 * 2 ^ q.2.2) (34 * 2 ^ q.2.1)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * w η))
    (hWIII : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3,
      ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.1 then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal ((2 : ℝ) ^ (σ * q.2.2)) * ((2 : ℝ≥0∞) ^ (2 * (q.2.1 + q.2.2)))⁻¹ *
        (shell (2 ^ (q.2.1 + 4 + q.2.2))).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * w η)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f h : R3 → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ h → HasCompactSupport h → ∀ {M0 : ℝ}, (∀ x, ‖f x‖ ≤ M0) →
      ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (dbar3 f) (hgt b) ≤ M) →
      ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∫⁻ ξ in boxS (2 ^ q.1) (2 ^ q.2), ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2 ≤
        (ENNReal.ofReal (C * M0 ^ 2) + ENNReal.ofReal C * M) *
          ((∫⁻ η, ENNReal.ofReal (w η) * ‖𝓕 h η‖ₑ ^ 2) +
            ∫⁻ η, ENNReal.ofReal (w (rotQ.symm η)) * ‖𝓕 h η‖ₑ ^ 2) := by
  obtain ⟨C, hC, H⟩ := halfsum_le hσ hsh hIII hWI hWII hWIII
  refine ⟨C, hC, fun {f h} hf hfc hh hhc {M0} hM0 {M} hM => ?_⟩
  set T : ℕ × ℕ → ℝ≥0∞ := fun q => ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
    ∫⁻ ξ in boxS (2 ^ q.1) (2 ^ q.2), ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2 with hT
  have hsplit : ∀ q : ℕ × ℕ, T q ≤ (if q.1 ≤ q.2 then (1 : ℝ≥0∞) else 0) * T q +
      (if q.2 ≤ q.1 then (1 : ℝ≥0∞) else 0) * T q := by
    intro q
    rcases le_total q.1 q.2 with hq | hq
    · rw [ite_eq_left_iff.2 (fun h' => absurd hq h'), one_mul]; exact le_self_add
    · rw [ite_eq_left_iff.2 (fun h' => absurd hq h'), one_mul]; exact le_add_self
  have hrot : ∑' q : ℕ × ℕ, (if q.2 ≤ q.1 then (1 : ℝ≥0∞) else 0) * T q =
      ∑' q : ℕ × ℕ, (if q.1 ≤ q.2 then (1 : ℝ≥0∞) else 0) * ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
        ∫⁻ ξ in boxS (2 ^ q.1) (2 ^ q.2),
          ‖𝓕 (fun x => (f ∘ rotQ) x * (h ∘ rotQ) x) ξ‖ₑ ^ 2 := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    refine tsum_congr fun q => ?_
    have e : (fun x => (f ∘ rotQ) x * (h ∘ rotQ) x) = (fun x => f x * h x) ∘ rotQ := rfl
    rw [e, lintegral_box_rotQ]
    simp only [hT, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, add_comm q.2 q.1,
      mul_assoc]
    rfl
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have H2 := H (f := f ∘ rotQ) (h := h ∘ rotQ) (hf.comp rotQ.contDiff)
    (hfc.comp_homeomorph rotQ.toHomeomorph) (hh.comp rotQ.contDiff)
    (hhc.comp_homeomorph rotQ.toHomeomorph) (M0 := M0) (fun x => hM0 (rotQ x)) (M := M)
    (fun b => (sliceP_dbar3_rotQ hd b).le.trans (hM b))
  rw [lintegral_weight_rotQ] at H2
  calc ∑' q, T q ≤ ∑' q : ℕ × ℕ, ((if q.1 ≤ q.2 then (1 : ℝ≥0∞) else 0) * T q +
        (if q.2 ≤ q.1 then (1 : ℝ≥0∞) else 0) * T q) := tsum_le_tsum hsplit
    _ = (∑' q : ℕ × ℕ, (if q.1 ≤ q.2 then (1 : ℝ≥0∞) else 0) * T q) +
        ∑' q : ℕ × ℕ, (if q.2 ≤ q.1 then (1 : ℝ≥0∞) else 0) * T q := tsum_add
    _ ≤ _ := by
      rw [hrot, mul_add]
      refine add_le_add ?_ H2
      have := H hf hfc hh hhc hM0 hM
      simpa only [hT, mul_assoc] using this

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
