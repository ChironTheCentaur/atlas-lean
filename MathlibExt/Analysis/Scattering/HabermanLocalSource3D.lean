/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D

/-!
# The weak equation `-Δv + q_a v = f` on an open set, tested with unbounded functions

`HabWeakSolR` (AH93) is the source-free equation on all of `ℝ³`. For unique continuation one needs
the same equation on an open set `G` only, and with a source `f`. This file restates the testing
lemmas `HabWeakSolR.apply_weak` and `HabWeakSolR.apply_mul` in that generality; the proofs follow
the originals (mollified tests, then truncation by `truncS`).

## Main results (0 hypotheses)

* `HabLocSol G a f v dv`: `v` is a local weak solution of `-Δv + q_a v = f` in `G`.
* `HabLocSol.apply_mul`: the equation may be tested with `χ w`, `supp χ ⊆ G`, `w ∈ H¹_loc`.
* `habLocSol_green`: **Green's identity** for two solutions with the same `a`:
  `∫ (w ⟪∇v, ∇χ⟫ - v ⟪∇w, ∇χ⟫) = ∫ f χ w - ∫ g χ v`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanLocalSource3D

open MeasureTheory Filter Topology Metric Real
open scoped ENNReal Pointwise

open MathlibExt.Analysis.Scattering.HabermanTestDensity3D
open MathlibExt.Analysis.Scattering.WeakGradZeroR3
open MathlibExt.Analysis.Scattering.HabermanBrownProduct3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.HabermanBrownWronskian3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `v ∈ H¹_loc(ℝ³)`, with weak gradient `dv` and `v a ∈ L²_loc`, solves `-Δv + q_a v = f` weakly
in the open set `G`, where `⟨q_a, w⟩ = ∫ ‖a‖² w - ⟪∇w, a⟫`. -/
structure HabLocSol (G : Set R3) (a : R3 → R3) (f v : R3 → ℝ) (dv : R3 → R3) : Prop where
  lv : LocallyIntegrable v volume
  ldv : LocallyIntegrable dv volume
  v2 : MemL2Loc v
  dv2 : MemL2LocV dv
  va2 : MemL2LocV fun x => v x • a x
  laa : LocallyIntegrable (fun x => ‖a x‖ ^ 2 * v x) volume
  ldva : LocallyIntegrable (fun x => inner ℝ (dv x) (a x)) volume
  lva : LocallyIntegrable (fun x => v x • a x) volume
  lf : LocallyIntegrable f volume
  weak : HasWeakGrad v dv
  eq : ∀ φ : R3 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ G →
      ∫ x, (inner ℝ (dv x) (gradient φ x) +
        (‖a x‖ ^ 2 * (v x * φ x) - inner ℝ (φ x • dv x + v x • gradient φ x) (a x))) =
      ∫ x, f x * φ x

/-- Mollifying a function with compact support in an open set keeps the support there. -/
theorem eventually_tsupport_molT_subset {φ : R3 → ℝ} (hφc : HasCompactSupport φ) {G : Set R3}
    (hG : IsOpen G) (hφG : tsupport φ ⊆ G) :
    ∀ᶠ n in atTop, tsupport (molT (bumpSeq n) φ) ⊆ G := by
  obtain ⟨δ, hδ, hδG⟩ := hφc.isCompact.exists_cthickening_subset_open hG hφG
  filter_upwards [tendsto_bumpSeq_rOut.eventually (gt_mem_nhds hδ)] with n hn
  have hsub : Function.support (molT (bumpSeq n) φ) ⊆
      closedBall (0 : R3) (bumpSeq n).rOut + tsupport φ := by
    refine (support_convolution_subset _).trans (Set.add_subset_add ?_ (subset_tsupport φ))
    rw [(bumpSeq n).support_normed_eq]; exact ball_subset_closedBall
  have hK : IsCompact (closedBall (0 : R3) (bumpSeq n).rOut + tsupport φ) :=
    (isCompact_closedBall _ _).add hφc.isCompact
  refine (closure_minimal hsub hK.isClosed).trans (Set.Subset.trans ?_ hδG)
  rintro _ ⟨b, hb, y, hy, rfl⟩
  refine mem_cthickening_of_dist_le _ y δ _ hy ?_
  rw [mem_closedBall_zero_iff] at hb
  simpa using hb.trans hn.le

/-- The equation holds for bounded weak tests with compact support in `G`. -/
theorem HabLocSol.apply_weak {G : Set R3} {a : R3 → R3} {f v : R3 → ℝ}
    {dv : R3 → R3} (hs : HabLocSol G a f v dv) (hG : IsOpen G)
    {φ : R3 → ℝ} {dφ : R3 → R3} (hφi : Integrable φ volume) {M : ℝ} (hM : ∀ x, |φ x| ≤ M)
    (hφc : HasCompactSupport φ) (hφG : tsupport φ ⊆ G)
    (hdφ : MemLp dφ 2 volume) (hdφc : HasCompactSupport dφ)
    (hw : HasWeakGrad φ dφ) :
    ∫ x, (inner ℝ (dv x) (dφ x) +
      (‖a x‖ ^ 2 * (v x * φ x) - inner ℝ (φ x • dv x + v x • dφ x) (a x))) = ∫ x, f x * φ x := by
  have haa := hs.laa
  have hdva := hs.ldva
  have hdv2 := hs.dv2
  have hva := hs.va2
  have heq := hs.eq
  have hφl : LocallyIntegrable φ volume := hφi.locallyIntegrable
  have hdφl : LocallyIntegrable dφ volume := hdφ.locallyIntegrable (by norm_num)
  set K : Set R3 := closedBall (0 : R3) 1 + tsupport dφ with hK_def
  have hK : IsCompact K := (isCompact_closedBall 0 1).add hdφc
  obtain ⟨χ, hχ, hχc, hχK⟩ := exists_cutoff hK
  set A : R3 → R3 := fun x => χ x • dv x
  set B : R3 → R3 := fun x => χ x • (v x • a x)
  have hA : MemLp A 2 volume := hdv2 χ hχ hχc
  have hB : MemLp B 2 volume := hva χ hχ hχc
  -- the vector pieces see only `K`
  have hGK : ∀ n x, x ∉ K → molG (bumpSeq n) dφ x = 0 := fun n x hx => by
    by_contra hne; exact hx (support_molG_subset dφ n hne)
  have hdK : ∀ x, x ∉ K → dφ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_subset_closedBall_add _ h)
  have hptA : ∀ (w : R3 → R3), (∀ x, x ∉ K → w x = 0) → ∀ x,
      inner ℝ (dv x) (w x) = inner ℝ (w x) (A x) := by
    intro w hw0 x
    by_cases hx : x ∈ K
    · simp only [A, hχK x hx, one_smul]; exact real_inner_comm _ _
    · simp [hw0 x hx]
  have hptB : ∀ (w : R3 → R3), (∀ x, x ∉ K → w x = 0) → ∀ x,
      inner ℝ (v x • w x) (a x) = inner ℝ (w x) (B x) := by
    intro w hw0 x
    by_cases hx : x ∈ K
    · simp only [B, hχK x hx, one_smul, real_inner_smul_left, real_inner_smul_right]
    · simp [hw0 x hx]
  have hsplit : ∀ (ψ : R3 → ℝ) (w : R3 → R3), (∀ x, x ∉ K → w x = 0) →
      Integrable (fun x => inner ℝ (w x) (A x)) volume →
      Integrable (fun x => ‖a x‖ ^ 2 * v x * ψ x) volume →
      Integrable (fun x => inner ℝ (dv x) (a x) * ψ x) volume →
      Integrable (fun x => inner ℝ (w x) (B x)) volume →
      ∫ x, (inner ℝ (dv x) (w x) +
        (‖a x‖ ^ 2 * (v x * ψ x) - inner ℝ (ψ x • dv x + v x • w x) (a x))) =
      (∫ x, inner ℝ (w x) (A x)) + (∫ x, ‖a x‖ ^ 2 * v x * ψ x) -
        (∫ x, inner ℝ (dv x) (a x) * ψ x) - ∫ x, inner ℝ (w x) (B x) := by
    intro ψ w hw0 h1 h2 h3 h4
    calc ∫ x, (inner ℝ (dv x) (w x) +
          (‖a x‖ ^ 2 * (v x * ψ x) - inner ℝ (ψ x • dv x + v x • w x) (a x)))
        = ∫ x, (inner ℝ (w x) (A x) + ‖a x‖ ^ 2 * v x * ψ x -
            inner ℝ (dv x) (a x) * ψ x - inner ℝ (w x) (B x)) := by
          congr 1; funext x
          rw [inner_add_left, hptB w hw0 x, ← hptA w hw0 x, real_inner_smul_left]; ring
      _ = _ := by
          have h12 : Integrable (fun x => inner ℝ (w x) (A x) + ‖a x‖ ^ 2 * v x * ψ x) volume :=
            h1.add h2
          have h123 : Integrable (fun x => inner ℝ (w x) (A x) + ‖a x‖ ^ 2 * v x * ψ x -
              inner ℝ (dv x) (a x) * ψ x) volume := h12.sub h3
          rw [integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2]
  -- the scalar limits
  obtain ⟨hI2n, hI2, hL2⟩ := tendsto_integral_mul_molT haa hφi hM hφc
  obtain ⟨hI3n, hI3, hL3⟩ := tendsto_integral_mul_molT hdva hφi hM hφc
  obtain ⟨hI5n, hI5, hL5⟩ := tendsto_integral_mul_molT hs.lf hφi hM hφc
  have hL1 := tendsto_integral_inner_molG hA hdφ
  have hL4 := tendsto_integral_inner_molG hB hdφ
  -- the identity for the mollified tests
  have hid : ∀ᶠ n in atTop, (∫ x, inner ℝ (molG (bumpSeq n) dφ x) (A x)) +
      (∫ x, ‖a x‖ ^ 2 * v x * molT (bumpSeq n) φ x) -
      (∫ x, inner ℝ (dv x) (a x) * molT (bumpSeq n) φ x) -
      (∫ x, inner ℝ (molG (bumpSeq n) dφ x) (B x)) - (∫ x, f x * molT (bumpSeq n) φ x) = 0 := by
    filter_upwards [eventually_memLp_molG hdφ,
      eventually_tsupport_molT_subset hφc hG hφG] with n hn hnG
    have h := heq (molT (bumpSeq n) φ) (contDiff_molT _ hφl) (hasCompactSupport_molT _ hφc) hnG
    simp only [gradient_molT hφl hdφl hw n] at h
    rw [hsplit _ _ (hGK n) (integrable_inner_of_memLp hn hA)
      ((hI2n n).congr (Eventually.of_forall fun x => by ring)) (hI3n n)
      (integrable_inner_of_memLp hn hB)] at h
    rw [← h, sub_self]
  have hlim := ((((hL1.add hL2).sub hL3).sub hL4).sub hL5)
  have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hid.mono fun n hn => hn.symm))
  rw [hsplit φ dφ hdK (integrable_inner_of_memLp hdφ hA)
    (hI2.congr (Eventually.of_forall fun x => by ring)) hI3
    (integrable_inner_of_memLp hdφ hB)]
  linarith [h0]

/-- The equation tested with `χ W`, `W ∈ H¹(ℝ³)` possibly unbounded. -/
theorem HabLocSol.apply_mul_global {G : Set R3} {a : R3 → R3} {f v : R3 → ℝ}
    {dv : R3 → R3} (hs : HabLocSol G a f v dv) (hG : IsOpen G)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχG : tsupport χ ⊆ G)
    {W : R3 → ℝ} {dW : R3 → R3} (hW : MemLp W 2 volume) (hdW : MemLp dW 2 volume)
    (hWw : HasWeakGrad W dW)
    (hI1 : Integrable (fun x => W x * (‖a x‖ ^ 2 * v x * χ x)) volume)
    (hI2 : Integrable (fun x => W x * (χ x * inner ℝ (dv x) (a x))) volume)
    (hI3 : Integrable (fun x => W x * (f x * χ x)) volume) :
    Integrable (fun x => inner ℝ (dv x) (χ x • dW x + W x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * W x)) -
          inner ℝ ((χ x * W x) • dv x + v x • (χ x • dW x + W x • gradient χ x)) (a x)))
      volume ∧
    ∫ x, (inner ℝ (dv x) (χ x • dW x + W x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * W x)) -
          inner ℝ ((χ x * W x) • dv x + v x • (χ x • dW x + W x • gradient χ x)) (a x))) =
      ∫ x, f x * (χ x * W x) := by
  have hdvl := hs.ldv
  have haa := hs.laa
  have hdva := hs.ldva
  have hval := hs.lva
  have hdv2 := hs.dv2
  have hva := hs.va2
  have hg := continuous_gradient_of_contDiff hχ
  have hgc := hasCompactSupport_gradient hχc
  obtain ⟨Mχ, hMχ⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  set P : R3 → ℝ := fun x => χ x * (inner ℝ (dv x) (dW x) - inner ℝ (v x • a x) (dW x))
  set Q : R3 → ℝ := fun x => inner ℝ (dv x) (gradient χ x) + ‖a x‖ ^ 2 * v x * χ x -
    χ x * inner ℝ (dv x) (a x) - inner ℝ (v x • a x) (gradient χ x) - f x * χ x
  -- integrability of `P` and `W Q`
  have hA := hdv2 χ hχ.continuous hχc
  have hB := hva χ hχ.continuous hχc
  have hP : Integrable P volume := by
    refine ((integrable_inner_of_memLp hA hdW).sub (integrable_inner_of_memLp hB hdW)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [P, Pi.sub_apply, real_inner_smul_left]; ring
  have hQ1 := integrable_mul_of_memLp_two hW
    (memLp_inner_gradient hdv2 hdvl.aestronglyMeasurable hχ hχc)
  have hQ4 := integrable_mul_of_memLp_two hW
    (memLp_inner_gradient hva hval.aestronglyMeasurable hχ hχc)
  have hWQ : Integrable (fun x => W x * Q x) volume := by
    refine ((((hQ1.add hI1).sub hI2).sub hQ4).sub hI3).congr (Eventually.of_forall fun x => ?_)
    simp only [Q, Pi.add_apply, Pi.sub_apply]; ring
  -- the truncated tests
  have hgL : MemLp (gradient χ) 2 volume := hg.memLp_of_hasCompactSupport hgc
  have hk : ∀ k : ℕ, ∫ x, (inner ℝ (dv x) (χ x • (deriv (truncS k) (W x) • dW x) +
        truncS k (W x) • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * truncS k (W x))) -
          inner ℝ ((χ x * truncS k (W x)) • dv x + v x • (χ x • (deriv (truncS k) (W x) • dW x) +
            truncS k (W x) • gradient χ x)) (a x))) =
          ∫ x, f x * (χ x * truncS k (W x)) := by
    intro k
    have hSm : AEStronglyMeasurable (fun x => truncS k (W x)) volume :=
      (contDiff_truncS k).continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable
    have hSL : MemLp (fun x => truncS k (W x)) 2 volume :=
      hW.of_le hSm (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using abs_truncS_le k (W x))
    have hdSm : AEStronglyMeasurable (fun x => deriv (truncS k) (W x) • dW x) volume :=
      (((contDiff_truncS k).continuous_deriv (by simp)).comp_aestronglyMeasurable
        hW.aestronglyMeasurable).smul hdW.aestronglyMeasurable
    have hdSL : MemLp (fun x => deriv (truncS k) (W x) • dW x) 2 volume :=
      hdW.of_le hdSm (Eventually.of_forall fun x => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_deriv_truncS_le k _))
    have hcw := hasWeakGrad_comp (contDiff_truncS k) (abs_truncS_le_const k)
      (abs_deriv_truncS_le k) hW hdW hWw
    have hpw := hasWeakGrad_smooth_mul hχ (hSL.locallyIntegrable (by norm_num))
      (hdSL.locallyIntegrable (by norm_num)) hcw
    have hφi : Integrable (fun x => χ x * truncS k (W x)) volume := by
      simpa [smul_eq_mul] using
        (hSL.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
          hχ.continuous hχc
    have hφb : ∀ x, |χ x * truncS k (W x)| ≤ Mχ * (((k : ℝ) + 1) * (π / 2)) := fun x => by
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMχ x) (abs_truncS_le_const k _)
        (abs_nonneg _) ((norm_nonneg _).trans (hMχ x))
    have hdφL : MemLp (fun x => χ x • (deriv (truncS k) (W x) • dW x) +
        truncS k (W x) • gradient χ x) 2 volume := by
      refine MemLp.add ?_ ?_
      · exact hdSL.of_le_mul (c := Mχ) (hχ.continuous.aestronglyMeasurable.smul hdSm)
          (Eventually.of_forall fun x => by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMχ x) (norm_nonneg _))
      · exact hgL.of_le_mul (c := ((k : ℝ) + 1) * (π / 2)) (hSm.smul hg.aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (abs_truncS_le_const k _) (norm_nonneg _))
    have hdφc : HasCompactSupport (fun x => χ x • (deriv (truncS k) (W x) • dW x) +
        truncS k (W x) • gradient χ x) :=
      hχc.mono' fun x hx => by
        by_contra h
        apply hx
        simp [image_eq_zero_of_notMem_tsupport h, gradient_of_notMem_tsupport h]
    exact hs.apply_weak hG hφi hφb hχc.mul_right
      ((tsupport_mul_subset_left).trans hχG) hdφL hdφc hpw
  have hfk : ∀ k : ℕ, Integrable (fun x => f x * (χ x * truncS k (W x))) volume := fun k => by
    refine hI3.mono (hs.lf.aestronglyMeasurable.mul (hχ.continuous.aestronglyMeasurable.mul
      ((contDiff_truncS k).continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable)))
      (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    have := abs_truncS_le k (W x)
    calc |f x| * (|χ x| * |truncS k (W x)|) ≤ |f x| * (|χ x| * |W x|) := by gcongr
      _ = |W x| * (|f x| * |χ x|) := by ring
  have hQm : AEStronglyMeasurable Q volume :=
    ((((hdvl.aestronglyMeasurable.inner hg.aestronglyMeasurable).add
      (haa.aestronglyMeasurable.mul hχ.continuous.aestronglyMeasurable)).sub
      (hχ.continuous.aestronglyMeasurable.mul hdva.aestronglyMeasurable)).sub
      (hval.aestronglyMeasurable.inner hg.aestronglyMeasurable)).sub
      (hs.lf.aestronglyMeasurable.mul hχ.continuous.aestronglyMeasurable)
  have hk' : ∀ k : ℕ, ∫ x, (deriv (truncS k) (W x) * P x + truncS k (W x) * Q x) = 0 :=
    fun k => by
      have hpk : ∀ x, deriv (truncS k) (W x) * P x + truncS k (W x) * Q x =
          (inner ℝ (dv x) (χ x • (deriv (truncS k) (W x) • dW x) +
            truncS k (W x) • gradient χ x) +
          (‖a x‖ ^ 2 * (v x * (χ x * truncS k (W x))) -
            inner ℝ ((χ x * truncS k (W x)) • dv x + v x • (χ x • (deriv (truncS k) (W x) • dW x) +
              truncS k (W x) • gradient χ x)) (a x))) - f x * (χ x * truncS k (W x)) := fun x => by
        rw [brown_pointwise]; simp only [P, Q]; ring
      have hWk : Integrable (fun x => truncS k (W x) * Q x) volume :=
        hWQ.mono (((contDiff_truncS k).continuous.comp_aestronglyMeasurable
          hW.aestronglyMeasurable).mul hQm) (Eventually.of_forall fun x => by
            simp only [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_truncS_le k _) (abs_nonneg _))
      have hPk : Integrable (fun x => deriv (truncS k) (W x) * P x) volume :=
        hP.mono ((((contDiff_truncS k).continuous_deriv (by simp)).comp_aestronglyMeasurable
          hW.aestronglyMeasurable).mul hP.aestronglyMeasurable) (Eventually.of_forall fun x => by
            simp only [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (abs_deriv_truncS_le k _))
      have hI : Integrable (fun x => (inner ℝ (dv x) (χ x • (deriv (truncS k) (W x) • dW x) +
            truncS k (W x) • gradient χ x) +
          (‖a x‖ ^ 2 * (v x * (χ x * truncS k (W x))) -
            inner ℝ ((χ x * truncS k (W x)) • dv x + v x • (χ x • (deriv (truncS k) (W x) • dW x) +
              truncS k (W x) • gradient χ x)) (a x)))) volume :=
        ((hPk.add hWk).add (hfk k)).congr (Eventually.of_forall fun x => by
          simp only [Pi.add_apply]; rw [hpk x]; ring)
      rw [integral_congr_ae (Eventually.of_forall hpk), integral_sub hI (hfk k), hk k, sub_self]
  -- dominated convergence `k → ∞`
  have hFm : ∀ k : ℕ, AEStronglyMeasurable
      (fun x => deriv (truncS k) (W x) * P x + truncS k (W x) * Q x) volume := fun k =>
    ((((contDiff_truncS k).continuous_deriv (by simp)).comp_aestronglyMeasurable
      hW.aestronglyMeasurable).mul hP.aestronglyMeasurable).add
      (((contDiff_truncS k).continuous.comp_aestronglyMeasurable hW.aestronglyMeasurable).mul hQm)
  have hbound : ∀ k : ℕ, ∀ᵐ x ∂volume,
      ‖deriv (truncS k) (W x) * P x + truncS k (W x) * Q x‖ ≤ |P x| + |W x * Q x| := fun k =>
    Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_deriv_truncS_le k _)
      · rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (abs_truncS_le k _) (abs_nonneg _)
  have hlim : ∀ᵐ x ∂volume, Tendsto
      (fun k : ℕ => deriv (truncS k) (W x) * P x + truncS k (W x) * Q x) atTop
      (𝓝 (1 * P x + W x * Q x)) :=
    Eventually.of_forall fun x =>
      ((tendsto_deriv_truncS _).mul_const _).add ((tendsto_truncS _).mul_const _)
  have hT := tendsto_integral_of_dominated_convergence _ hFm (hP.abs.add hWQ.abs) hbound hlim
  have h0 : ∫ x, (P x + W x * Q x) = 0 := by
    have := tendsto_nhds_unique hT (tendsto_const_nhds.congr fun k => (hk' k).symm)
    simpa using this
  have hI3' : Integrable (fun x => f x * (χ x * W x)) volume :=
    hI3.congr (Eventually.of_forall fun x => by ring)
  have hpt : ∀ x, inner ℝ (dv x) (χ x • dW x + W x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * W x)) -
          inner ℝ ((χ x * W x) • dv x + v x • (χ x • dW x + W x • gradient χ x)) (a x)) =
      (P x + W x * Q x) + f x * (χ x * W x) := fun x => by
    rw [brown_pointwise_one]; simp only [P, Q]; ring
  refine ⟨((hP.add hWQ).add hI3').congr (Eventually.of_forall fun x => (hpt x).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  have := integral_add (hP.add hWQ) hI3'
  simp only [Pi.add_apply] at this
  rw [this, h0, zero_add]

/-- **The equation tested with `χ w`**, `supp χ ⊆ G` and `w ∈ H¹_loc` possibly unbounded. -/
theorem HabLocSol.apply_mul {G : Set R3} {a : R3 → R3} {f v : R3 → ℝ}
    {dv : R3 → R3} (hs : HabLocSol G a f v dv) (hG : IsOpen G)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχG : tsupport χ ⊆ G)
    {w : R3 → ℝ} {dw : R3 → R3} (hwl : LocallyIntegrable w volume)
    (hdwl : LocallyIntegrable dw volume) (hw2 : MemL2Loc w) (hdw2 : MemL2LocV dw)
    (hww : HasWeakGrad w dw)
    (hI1 : LocallyIntegrable (fun x => ‖a x‖ ^ 2 * (v x * w x)) volume)
    (hI2 : LocallyIntegrable (fun x => inner ℝ (dv x) (a x) * w x) volume)
    (hI3 : LocallyIntegrable (fun x => f x * w x) volume) :
    Integrable (fun x => inner ℝ (dv x) (χ x • dw x + w x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * w x)) -
          inner ℝ ((χ x * w x) • dv x + v x • (χ x • dw x + w x • gradient χ x)) (a x)))
      volume ∧
    ∫ x, (inner ℝ (dv x) (χ x • dw x + w x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * w x)) -
          inner ℝ ((χ x * w x) • dv x + v x • (χ x • dw x + w x • gradient χ x)) (a x))) =
      ∫ x, f x * (χ x * w x) := by
  obtain ⟨χ₀, hχ₀, hχ₀c, U, hU, hKU, hχ₀U⟩ := exists_smooth_cutoff hχc
  have hg₀ := continuous_gradient_of_contDiff hχ₀
  set W : R3 → ℝ := fun x => χ₀ x * w x with hW_def
  set dW : R3 → R3 := fun x => χ₀ x • dw x + w x • gradient χ₀ x with hdW_def
  have hWw : HasWeakGrad W dW := hasWeakGrad_smooth_mul hχ₀ hwl hdwl hww
  have hW : MemLp W 2 volume :=
    (hw2 χ₀ hχ₀.continuous hχ₀c).ae_eq (Eventually.of_forall fun x => mul_comm _ _)
  have hdW : MemLp dW 2 volume := by
    refine (hdw2 χ₀ hχ₀.continuous hχ₀c).add ?_
    have hm := hw2 (fun x => ‖gradient χ₀ x‖) hg₀.norm (hasCompactSupport_gradient hχ₀c).norm
    refine hm.of_le (hwl.aestronglyMeasurable.smul hg₀.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul, norm_mul, norm_norm]
  -- where `χ ≠ 0` or `∇χ ≠ 0`, `W = w` and `∇W = ∇w`
  have hcase : ∀ x, (W x = w x ∧ dW x = dw x) ∨ (χ x = 0 ∧ gradient χ x = 0) := by
    intro x
    by_cases hx : x ∈ tsupport χ
    · left
      have h1 := hχ₀U x (hKU hx)
      have h2 := gradient_eq_zero_of_eqOn_one hU hχ₀U (hKU hx)
      simp [W, dW, h1, h2]
    · exact Or.inr ⟨image_eq_zero_of_notMem_tsupport hx, gradient_of_notMem_tsupport hx⟩
  have hI1' : Integrable (fun x => W x * (‖a x‖ ^ 2 * v x * χ x)) volume := by
    refine (hI1.integrable_smul_left_of_hasCompactSupport hχ.continuous hχc).congr
      (Eventually.of_forall fun x => ?_)
    rcases hcase x with ⟨h1, -⟩ | ⟨h1, -⟩
    · simp only [smul_eq_mul, h1]; ring
    · simp [h1]
  have hI2' : Integrable (fun x => W x * (χ x * inner ℝ (dv x) (a x))) volume := by
    refine (hI2.integrable_smul_left_of_hasCompactSupport hχ.continuous hχc).congr
      (Eventually.of_forall fun x => ?_)
    rcases hcase x with ⟨h1, -⟩ | ⟨h1, -⟩
    · simp only [smul_eq_mul, h1]; ring
    · simp [h1]
  have hI3' : Integrable (fun x => W x * (f x * χ x)) volume := by
    refine (hI3.integrable_smul_left_of_hasCompactSupport hχ.continuous hχc).congr
      (Eventually.of_forall fun x => ?_)
    rcases hcase x with ⟨h1, -⟩ | ⟨h1, -⟩
    · simp only [smul_eq_mul, h1]; ring
    · simp [h1]
  obtain ⟨hint, h0⟩ := hs.apply_mul_global hG hχ hχc hχG hW hdW hWw hI1' hI2' hI3'
  have hpt : ∀ x, inner ℝ (dv x) (χ x • dW x + W x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * W x)) -
          inner ℝ ((χ x * W x) • dv x + v x • (χ x • dW x + W x • gradient χ x)) (a x)) =
      inner ℝ (dv x) (χ x • dw x + w x • gradient χ x) +
        (‖a x‖ ^ 2 * (v x * (χ x * w x)) -
          inner ℝ ((χ x * w x) • dv x + v x • (χ x • dw x + w x • gradient χ x)) (a x)) := by
    intro x
    rcases hcase x with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · simp [h1, h2]
  refine ⟨hint.congr (Eventually.of_forall hpt), ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall hpt), h0]
  congr 1; funext x
  rcases hcase x with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1]
  · simp [h1]

/-- The pointwise identity behind Green's formula: the `a`-terms cancel. -/
theorem green_pointwise (dv dw g a : R3) (v w χ : ℝ) :
    (inner ℝ dv (χ • dw + w • g) +
        (‖a‖ ^ 2 * (v * (χ * w)) - inner ℝ ((χ * w) • dv + v • (χ • dw + w • g)) a)) -
      (inner ℝ dw (χ • dv + v • g) +
        (‖a‖ ^ 2 * (w * (χ * v)) - inner ℝ ((χ * v) • dw + w • (χ • dv + v • g)) a)) =
    w * inner ℝ dv g - v * inner ℝ dw g := by
  simp only [inner_add_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm dv dw]
  ring

/-- **Green's identity** for two local solutions with the same `a`, in a neighbourhood of
`supp χ`: the pairing of the sources is a boundary term living on `supp ∇χ`. -/
theorem habLocSol_green {G : Set R3} (hG : IsOpen G) {a : R3 → R3} {f g v w : R3 → ℝ}
    {dv dw : R3 → R3} (hv : HabLocSol G a f v dv) (hw : HabLocSol G a g w dw)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχG : tsupport χ ⊆ G) (hfw : LocallyIntegrable (fun x => f x * w x) volume)
    (hgv : LocallyIntegrable (fun x => g x * v x) volume) :
    ∫ x, (w x * inner ℝ (dv x) (gradient χ x) - v x * inner ℝ (dw x) (gradient χ x)) =
      (∫ x, f x * (χ x * w x)) - ∫ x, g x * (χ x * v x) := by
  have h1 : LocallyIntegrable (fun x => ‖a x‖ ^ 2 * (v x * w x)) volume :=
    (locallyIntegrable_inner_of_memL2LocV hv.va2 hw.va2).congr (Eventually.of_forall fun x => by
      simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring)
  have h1' : LocallyIntegrable (fun x => ‖a x‖ ^ 2 * (w x * v x)) volume :=
    h1.congr (Eventually.of_forall fun x => by simp only []; ring)
  have h2 : LocallyIntegrable (fun x => inner ℝ (dv x) (a x) * w x) volume :=
    (locallyIntegrable_inner_of_memL2LocV hv.dv2 hw.va2).congr (Eventually.of_forall fun x => by
      simp only [real_inner_smul_right]; ring)
  have h2' : LocallyIntegrable (fun x => inner ℝ (dw x) (a x) * v x) volume :=
    (locallyIntegrable_inner_of_memL2LocV hw.dv2 hv.va2).congr (Eventually.of_forall fun x => by
      simp only [real_inner_smul_right]; ring)
  obtain ⟨i1, e1⟩ := hv.apply_mul hG hχ hχc hχG hw.lv hw.ldv hw.v2 hw.dv2 hw.weak h1 h2 hfw
  obtain ⟨i2, e2⟩ := hw.apply_mul hG hχ hχc hχG hv.lv hv.ldv hv.v2 hv.dv2 hv.weak h1' h2' hgv
  rw [← e1, ← e2, ← integral_sub i1 i2]
  congr 1; funext x; exact (green_pointwise _ _ _ _ _ _ _).symm

end MathlibExt.Analysis.Scattering.HabermanLocalSource3D
