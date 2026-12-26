/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighData3D
public import MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D

/-!
# The high part of the source as one Lemma aq pairing (assembly rung A2-3c-3)

Rung A2-3c of `haberman-mag-stab-3d/a2/HANDOFF_A2.md`. Wording: Theorem A is **possibly new**;
this file handles one term of the source, it does not prove the theorem.

* `lpLow_eq_add_sum`: `P_{≤2^K N} A = P_{≤N} A + Σ_{k<K} P_{2^{k+1}N} A` (finite telescoping);
* `qPair_finsetSum`: `qPair` is additive in the data;
* `tri_high_eq_qPair`: `∫ ψ (P_{≤2^K N} − P_{≤N}) A · b · v̄ = qPair g₀ g b v`, with the data the
  sums of the dyadic piece data;
* `dataNorm_high_le`: `dataNorm ≤ C N⁻¹ slobNorm A`;
* `habAqGood_high`: the averaged Lemma aq (`habAqGood`) for this pairing.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

open MeasureTheory Real Set
open scoped SchwartzMap ENNReal FourierTransform ComplexConjugate LineDeriv
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (tri dataNorm ampNorm)
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D (HabAqData HabAqLe HabAqAmp habAqGood)
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow lpBump lpBump_apply bumpF dBumpF
  bumpF_telescope integrable_piece)

theorem fourierInv_finsetSum {ι : Type*} (s : Finset ι) {G : ι → R3 → ℂ}
    (hG : ∀ i, Integrable (G i)) (x : R3) :
    𝓕⁻ (fun ξ => ∑ i ∈ s, G i ξ) x = ∑ i ∈ s, 𝓕⁻ (G i) x := by
  simp_rw [Real.fourierInv_eq]
  have hi : ∀ i ∈ s, Integrable (fun v : R3 => 𝐞 (inner ℝ v x) • G i v) := fun i _ => by
    have h := (Real.fourierIntegral_convergent_iff (-x)).2 (hG i)
    simpa [inner_neg_right] using h
  rw [← integral_finsetSum _ hi]
  congr 1; funext v
  simp only [Finset.smul_sum]

theorem fourierInv_add' {G H : R3 → ℂ} (hG : Integrable G) (hH : Integrable H) (x : R3) :
    𝓕⁻ (fun ξ => G ξ + H ξ) x = 𝓕⁻ G x + 𝓕⁻ H x := by
  have h := fourierInv_finsetSum (Finset.univ : Finset (Fin 2)) (G := ![G, H])
    (fun i => by fin_cases i <;> simpa) x
  simpa [Fin.sum_univ_two] using h

theorem lpLow_eq_mcut (N : ℝ) (A : R3 → ℂ) : lpLow N A = mcut lpBump N A := by
  unfold lpLow mcut; simp only [lpBump_apply]

theorem dBumpF_eq_lpPhiS (η : R3) : dBumpF η = lpPhiS η := by
  rw [lpPhiS_apply]; simp only [dBumpF, bumpF, lpPhi, Complex.ofReal_sub]; rfl

/-- **Finite telescoping.** `P_{≤2^K N} A = P_{≤N} A + Σ_{k<K} P_{2^{k+1}N} A`. -/
theorem lpLow_eq_add_sum {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) (K : ℕ)
    (x : R3) :
    lpLow ((2 : ℝ) ^ K * N) A x =
      lpLow N A x + ∑ k ∈ Finset.range K, mcut lpPhiS ((2 : ℝ) ^ (k + 1) * N) A x := by
  have hc : ∀ k : ℕ, 0 < (2 : ℝ) ^ k * N := fun k => by positivity
  rw [lpLow_eq_mcut, lpLow_eq_mcut]
  unfold mcut
  rw [← fourierInv_finsetSum _ (fun k => integrable_piece (hc (k + 1)) lpPhiS hA)]
  rw [← fourierInv_add' (integrable_piece hN lpBump hA)
    ((integrable_finsetSum _ fun k _ => integrable_piece (hc (k + 1)) lpPhiS hA))]
  refine congrArg (fun G : R3 → ℂ => 𝓕⁻ G x) (funext fun ξ => ?_)
  have ht := bumpF_telescope K (N⁻¹ • ξ)
  simp only [smul_smul, ← mul_inv] at ht
  simp only [lpBump_apply, ← dBumpF_eq_lpPhiS, ← Finset.sum_mul, ← add_mul]
  congr 1

/-! ## Additivity of `qPair` in the data -/

theorem exists_bdd_bmul_conj {b : R3 → ℂ} {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B) (v : 𝓢(R3, ℂ)) :
    ∃ C, ∀ x, ‖b x * conj (v x)‖ ≤ C := by
  obtain ⟨Cv, hCv⟩ : ∃ C, ∀ x, ‖v x‖ ≤ C := ⟨_, fun x => v.norm_le_seminorm ℝ x⟩
  refine ⟨B * Cv, fun x => ?_⟩
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (hB x) (hCv x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))

theorem exists_bdd_pd_bmul_conj {b : R3 → ℂ} (hbd : Differentiable ℝ b) {B B' : ℝ}
    (hB : ∀ x, ‖b x‖ ≤ B) (hB' : ∀ x, ‖fderiv ℝ b x‖ ≤ B') (v : 𝓢(R3, ℂ)) (j : Fin 3) :
    ∃ C, ∀ x, ‖pd j (fun y => b y * conj (v y)) x‖ ≤ C := by
  obtain ⟨Cv, hCv⟩ : ∃ C, ∀ x, ‖v x‖ ≤ C := ⟨_, fun x => v.norm_le_seminorm ℝ x⟩
  obtain ⟨Cv', hCv'⟩ : ∃ C, ∀ x, ‖(∂_{habE j} v : 𝓢(R3, ℂ)) x‖ ≤ C :=
    ⟨_, fun x => (∂_{habE j} v).norm_le_seminorm ℝ x⟩
  have hpdb : ∀ x, ‖pd j b x‖ ≤ B' := fun x => by
    simp only [pd]; refine ((fderiv ℝ b x).le_opNorm _).trans ?_
    rw [show EuclideanSpace.single j (1 : ℝ) = habE j from rfl, norm_habE, mul_one]; exact hB' x
  refine ⟨B' * Cv + B * Cv', fun x => ?_⟩
  rw [UnboundedMagneticAqPieces3D.pd_bmul_conj j hbd v x]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hpdb x) (hCv x) (norm_nonneg _) ((norm_nonneg _).trans (hpdb x))
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hB x) (hCv' x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))

/-- **`qPair` is additive in the data.** -/
theorem qPair_finsetSum {ι : Type*} (s : Finset ι) {g0 : ι → R3 → ℂ} {g : ι → Fin 3 → R3 → ℂ}
    (hg0 : ∀ i, Integrable (g0 i)) (hg : ∀ i j, Integrable (g i j)) {b : R3 → ℂ}
    (hbd : Differentiable ℝ b) {B B' : ℝ} (hB : ∀ x, ‖b x‖ ≤ B)
    (hB' : ∀ x, ‖fderiv ℝ b x‖ ≤ B') (v : 𝓢(R3, ℂ)) :
    qPair (fun x => ∑ i ∈ s, g0 i x) (fun j x => ∑ i ∈ s, g i j x) b v =
      ∑ i ∈ s, qPair (g0 i) (g i) b v := by
  obtain ⟨C0, hC0⟩ := exists_bdd_bmul_conj hB v
  choose C1 hC1 using exists_bdd_pd_bmul_conj hbd hB hB' v
  have hm0 : Measurable fun x => b x * conj (v x) :=
    hbd.continuous.measurable.mul (Complex.continuous_conj.comp v.continuous).measurable
  have hm1 : ∀ j, Measurable (pd j (fun y => b y * conj (v y))) := fun j =>
    measurable_fderiv_apply_const ℝ _ _
  have hI0 : ∀ i, Integrable fun x => g0 i x * b x * conj (v x) := fun i =>
    ((hg0 i).mul_bdd hm0.aestronglyMeasurable (Filter.Eventually.of_forall hC0)).congr
      (Filter.Eventually.of_forall fun x => by simp only; ring)
  have hI1 : ∀ i j, Integrable fun x => g i j x * pd j (fun y => b y * conj (v y)) x :=
    fun i j => (hg i j).mul_bdd (hm1 j).aestronglyMeasurable
      (Filter.Eventually.of_forall (hC1 j))
  unfold qPair
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => hI0 i]
  have h1 : ∀ j, ∫ x, ∑ i ∈ s, g i j x * pd j (fun y => b y * conj (v y)) x =
      ∑ i ∈ s, ∫ x, g i j x * pd j (fun y => b y * conj (v y)) x := fun j =>
    integral_finsetSum _ fun i _ => hI1 i j
  simp_rw [h1]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]

/-! ## The high part as one pairing -/

/-- The dyadic frequencies `c_k = 2^{k+1} N`. -/
def dyc (N : ℝ) (k : ℕ) : ℝ := (2 : ℝ) ^ (k + 1) * N

/-- The `g₀`-datum of the high part `P_{(N, 2^K N]}`, localized by `ψ`. -/
def highG0 (ψ : 𝓢(R3, ℂ)) (N : ℝ) (K : ℕ) (A : R3 → ℂ) (x : R3) : ℂ :=
  ∑ k ∈ Finset.range K, -∑ j, pd j ψ x * hPiece (dyc N k) A j x

/-- The `g`-datum of the high part `P_{(N, 2^K N]}`, localized by `ψ`. -/
def highG (ψ : 𝓢(R3, ℂ)) (N : ℝ) (K : ℕ) (A : R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  ∑ k ∈ Finset.range K, ψ x * hPiece (dyc N k) A j x

theorem integrable_hPiece {c : ℝ} (hc : 0 < c) {A : R3 → ℂ} (hA : Integrable A) (j : Fin 3) :
    Integrable (hPiece c A j) :=
  integrable_mcut hc (lpSym j) (hA.const_mul _)

theorem integrable_schwartz_mul {f : R3 → ℂ} (hf : Integrable f) (ψ : 𝓢(R3, ℂ)) :
    Integrable fun x => ψ x * f x :=
  (hf.bdd_mul ψ.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ψ.norm_le_seminorm ℝ x))

theorem integrable_pd_mul {f : R3 → ℂ} (hf : Integrable f) (ψ : 𝓢(R3, ℂ)) (j : Fin 3) :
    Integrable fun x => pd j ψ x * f x := by
  have h : ∀ x, ‖pd j ψ x‖ ≤ SchwartzMap.seminorm ℝ 0 1 ψ := fun x => by
    simp only [pd]; refine ((fderiv ℝ ψ x).le_opNorm _).trans ?_
    rw [show EuclideanSpace.single j (1 : ℝ) = habE j from rfl, norm_habE, mul_one]
    simpa using ψ.le_seminorm ℝ 0 1 x
  exact hf.bdd_mul (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
    (Filter.Eventually.of_forall h)

/-- **The localized high part as one Lemma aq pairing.** -/
theorem tri_high_eq_qPair {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) (K : ℕ)
    (ψ : 𝓢(R3, ℂ)) {b : R3 → ℂ} (hbd : Differentiable ℝ b) {B B' : ℝ} (hB : ∀ x, ‖b x‖ ≤ B)
    (hB' : ∀ x, ‖fderiv ℝ b x‖ ≤ B') (v : 𝓢(R3, ℂ)) :
    tri (fun x => ψ x * (lpLow ((2 : ℝ) ^ K * N) A x - lpLow N A x)) b v =
      qPair (highG0 ψ N K A) (highG ψ N K A) b v := by
  have hc : ∀ k, 0 < dyc N k := fun k => by unfold dyc; positivity
  obtain ⟨C0, hC0⟩ := exists_bdd_bmul_conj hB v
  have hm0 : Measurable fun x => b x * conj (v x) :=
    hbd.continuous.measurable.mul (Complex.continuous_conj.comp v.continuous).measurable
  have hpc : ∀ k, Integrable fun x => ψ x * mcut lpPhiS (dyc N k) A x := fun k =>
    integrable_schwartz_mul (integrable_mcut (hc k) lpPhiS hA) ψ
  have e1 : (fun x => ψ x * (lpLow ((2 : ℝ) ^ K * N) A x - lpLow N A x)) =
      fun x => ∑ k ∈ Finset.range K, ψ x * mcut lpPhiS (dyc N k) A x := by
    funext x
    rw [lpLow_eq_add_sum hN hA K x, add_sub_cancel_left, Finset.mul_sum]
    rfl
  have e2 : tri (fun x => ∑ k ∈ Finset.range K, ψ x * mcut lpPhiS (dyc N k) A x) b v =
      ∑ k ∈ Finset.range K, tri (fun x => ψ x * mcut lpPhiS (dyc N k) A x) b v := by
    unfold tri
    simp_rw [Finset.sum_mul]
    refine integral_finsetSum _ fun k _ => ?_
    exact ((hpc k).mul_bdd hm0.aestronglyMeasurable (Filter.Eventually.of_forall hC0)).congr
      (Filter.Eventually.of_forall fun x => by simp only; ring)
  rw [e1, e2]
  simp_rw [tri_piece_eq_qPair (hc _) hA ψ hbd hB hB' v]
  unfold highG0 highG
  rw [qPair_finsetSum _ (fun k => ?_) (fun k j => ?_) hbd hB hB' v]
  · exact (integrable_finsetSum _ fun j _ =>
      integrable_pd_mul (integrable_hPiece (hc k) hA j) ψ j).neg
  · exact integrable_schwartz_mul (integrable_hPiece (hc k) hA j) ψ

theorem sum_dyc_inv_le {N : ℝ} (hN : 0 < N) (K : ℕ) :
    ∑ k ∈ Finset.range K, (dyc N k)⁻¹ ≤ N⁻¹ := by
  have h : ∀ K : ℕ, ∑ k ∈ Finset.range K, (dyc N k)⁻¹ = N⁻¹ * (1 - (2 : ℝ)⁻¹ ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, dyc, mul_inv, ← inv_pow]
      ring
  rw [h]
  have : 0 ≤ (2 : ℝ)⁻¹ ^ K := by positivity
  nlinarith [inv_pos.2 hN]

/-- **Size of the high data.** `dataNorm σ (high data) ≤ C N⁻¹ slobNorm σ A`, `C` independent of
`N`, `K` and `A`. -/
theorem dataNorm_high_le {ψ : 𝓢(R3, ℂ)} (hψ : HasCompactSupport (ψ : R3 → ℂ)) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {N : ℝ}, 0 < N → ∀ (K : ℕ) {A : R3 → ℂ}, Integrable A →
      Measurable A →
      dataNorm σ (highG0 ψ N K A) (highG ψ N K A) ≤ C * ENNReal.ofReal N⁻¹ * slobNorm σ A := by
  obtain ⟨C, hC, hpc⟩ := dataNorm_piece_le hψ hσ0 hσ1
  refine ⟨C, hC, fun {N} hN K {A} hA hAm => ?_⟩
  have hc : ∀ k, 0 < dyc N k := fun k => by unfold dyc; positivity
  have hm := fun k => measurable_hPiece (hc k) hA
  have hpdm : ∀ j, Measurable (pd j ψ) := fun j => (contDiff_pd (ψ := ψ) j).continuous.measurable
  have hm0 : ∀ k, Measurable fun x => -∑ j, pd j ψ x * hPiece (dyc N k) A j x := fun k =>
    (Finset.measurable_sum _ fun j _ => (hpdm j).mul (hm k j)).neg
  have hm1 : ∀ k j, Measurable fun x => ψ x * hPiece (dyc N k) A j x := fun k j =>
    ψ.continuous.measurable.mul (hm k j)
  unfold dataNorm highG0 highG
  calc _ ≤ (∑ k ∈ Finset.range K,
          slobNorm σ (fun x => -∑ j, pd j ψ x * hPiece (dyc N k) A j x)) +
        ∑ j, ∑ k ∈ Finset.range K, slobNorm σ (fun x => ψ x * hPiece (dyc N k) A j x) :=
        add_le_add (slobNorm_finsetSum_le _ hm0 σ)
          (Finset.sum_le_sum fun j _ => slobNorm_finsetSum_le _ (fun k => hm1 k j) σ)
    _ = ∑ k ∈ Finset.range K, dataNorm σ (fun x => -∑ j, pd j ψ x * hPiece (dyc N k) A j x)
          (fun j x => ψ x * hPiece (dyc N k) A j x) := by
        unfold dataNorm; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    _ ≤ ∑ k ∈ Finset.range K, C * ENNReal.ofReal (dyc N k)⁻¹ * slobNorm σ A :=
        Finset.sum_le_sum fun k _ => hpc (hc k) hA hAm
    _ = C * ENNReal.ofReal (∑ k ∈ Finset.range K, (dyc N k)⁻¹) * slobNorm σ A := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => (inv_pos.2 (hc k)).le, Finset.mul_sum,
          Finset.sum_mul]
    _ ≤ _ := by gcongr; exact sum_dyc_inv_le hN K

/-! ## Lemma aq for the high part -/

theorem support_pd_subset (ψ : 𝓢(R3, ℂ)) (j : Fin 3) :
    Function.support (pd j ψ) ⊆ tsupport (ψ : R3 → ℂ) := fun x hx => by
  by_contra h
  apply hx
  simp only [pd, fderiv_of_notMem_tsupport (𝕜 := ℝ) h, zero_apply]

theorem habAqData_high {ψ : 𝓢(R3, ℂ)} {ρ : ℝ} (hψρ : tsupport (ψ : R3 → ℂ) ⊆ Metric.closedBall 0 ρ)
    {N : ℝ} (hN : 0 < N) (K : ℕ) {A : R3 → ℂ} (hA : Integrable A) :
    HabAqData ρ (highG0 ψ N K A) (highG ψ N K A) := by
  have hc : ∀ k, 0 < dyc N k := fun k => by unfold dyc; positivity
  have hm := fun k => measurable_hPiece (hc k) hA
  have hpdm : ∀ j, Measurable (pd j ψ) := fun j => measurable_fderiv_apply_const ℝ _ _
  refine ⟨?_, ?_, ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · exact integrable_finsetSum _ fun k _ => (integrable_finsetSum _ fun j _ =>
      integrable_pd_mul (integrable_hPiece (hc k) hA j) ψ j).neg
  · exact Finset.measurable_sum _ fun k _ =>
      (Finset.measurable_sum _ fun j _ => (hpdm j).mul (hm k j)).neg
  · intro x hx
    refine hψρ (Classical.byContradiction fun h => hx ?_)
    simp only [highG0]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pd j ψ x = 0 := Function.notMem_support.1 fun h' => h (support_pd_subset ψ j h')
    rw [this, zero_mul]
  · exact integrable_finsetSum _ fun k _ =>
      integrable_schwartz_mul (integrable_hPiece (hc k) hA i) ψ
  · exact Finset.measurable_sum _ fun k _ => ψ.continuous.measurable.mul (hm k i)
  · intro x hx
    refine hψρ (Classical.byContradiction fun h => hx ?_)
    simp only [highG]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : ψ x = 0 := image_eq_zero_of_notMem_tsupport h
    rw [this, zero_mul]

/-- **Averaged Lemma aq for the localized high part.** For `0 < t < 1` there are `C ≠ ⊤`, `c > 0`,
`T₀ ≥ 1` such that for every frame `F`, `N > 0`, `K`, integrable measurable `A`, window
`[T, 2T]` with `T₀ ≤ T` and `η ≠ 0`, a measurable `Bad` of mass `≤ T · C T^{-c} N⁻¹ slobNorm A / η`
has: off `Bad`, for every amplitude `b` and every `v`,
`‖∫ ψ (P_{≤2^K N} − P_{≤N}) A · b · v̄‖ ≤ (C τ^{-c} N⁻¹ slobNorm A + η) ampNorm τ b · X^{1/2}`. -/
theorem habAqGood_high {ψ : 𝓢(R3, ℂ)} (hψc : HasCompactSupport (ψ : R3 → ℂ))
    (hψ1 : tsupport (ψ : R3 → ℂ) ⊆ Metric.closedBall 0 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ (F : HabFrame) {N : ℝ}, 0 < N → ∀ (K : ℕ) {A : R3 → ℂ}, Integrable A → Measurable A →
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {η : ℝ≥0∞}, η ≠ 0 →
      ∃ Bad : Set (ℝ × Rot), MeasurableSet Bad ∧
        ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤
          ENNReal.ofReal T * (C * ENNReal.ofReal (T ^ (-c)) *
            (ENNReal.ofReal N⁻¹ * slobNorm t A)) / η ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, (τ, U) ∉ Bad → ∀ b : R3 → ℂ, HabAqAmp 1 b →
          ∀ v : 𝓢(R3, ℂ),
            ‖tri (fun x => ψ x * (lpLow ((2 : ℝ) ^ K * N) A x - lpLow N A x)) b v‖ₑ ≤
              (C * ENNReal.ofReal (τ ^ (-c)) * (ENNReal.ofReal N⁻¹ * slobNorm t A) + η) *
                ampNorm τ b * habX τ (F.map (rotU U)) (1 / 2) v ^ (1 / 2 : ℝ) := by
  obtain ⟨Cq, hCq, c, hc, T₀, hT₀, hq⟩ := habAqGood ht0 ht1.le
  obtain ⟨Cd, hCd, hd⟩ := dataNorm_high_le hψc ht0 ht1
  refine ⟨Cq * Cd, ENNReal.mul_ne_top hCq hCd, c, hc, T₀, hT₀, ?_⟩
  intro F N hN K A hA hAm T hT η hη
  have hD := hd hN K hA hAm
  obtain ⟨Bad, hBm, hBad, hgood⟩ := hq F le_rfl (habAqData_high hψ1 hN K hA) hT hη
  have e : ∀ x : ℝ≥0∞, Cq * x * (Cd * ENNReal.ofReal N⁻¹ * slobNorm t A) =
      Cq * Cd * x * (ENNReal.ofReal N⁻¹ * slobNorm t A) := fun x => by ring
  refine ⟨Bad, hBm, hBad.trans ?_, fun τ hτ U hU b hb v => ?_⟩
  · rw [← e]; gcongr
  · obtain ⟨B, hB⟩ := hb.2.2.2.2.2.1
    obtain ⟨B', hB'⟩ := hb.2.2.2.2.2.2
    rw [tri_high_eq_qPair hN hA K ψ hb.2.1 hB hB' v]
    refine (hgood τ hτ U hU b hb v).trans ?_
    rw [← e]; gcongr

end MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
