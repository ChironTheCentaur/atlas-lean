/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradUnique3D

/-!
# Different coefficients with δ-close Neumann maps (review follow-up F6)

For `ρ₀ ≤ min(ρ₁, uniqRad M)` and `r₀ ≤ uniqRad M` (so small solutions exist and are unique for
every coefficient set in the class), and every `δ > 0`, there are two *different* coefficient sets
`P₁ ≠ P₂` in the class whose Neumann maps are δ-close (`exists_ne_neumannClose`). The pair is
`P₁ = 0` (its solution is the datum itself) and `P₂ = ` a small bump in `q`; the gradient gap
`|∇(u₂ − v)| ≤ 320 C_W |M'| C_d² ρ²` of the forward problem goes to zero with the bump's size `M'`.

Also `neumannClose_self` (review suggestion G1): every equal pair has δ-close Neumann maps.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology MeasureTheory

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-- **Prop F with bounds, uniform in the coefficient size.** One radius `ρ₁` works for every
class `𝒞(a, M')` with `|M'| ≤ |M|`, and the gap is `≤ 320 C_W |M'| C_d² ρ²`. -/
theorem exists_isSmallSol_C3_bound_unif {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 ∧ ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ M' : ℝ, |M'| ≤ |M| →
      ∀ P : QGCoeff, QGClass a M' P →
      ∀ v : R3 → ℝ, IsEntireHarmonic v → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρ₁ → C3Le v ρ →
        ∃ u, IsSmallSol P r₀ v u ∧ ∀ x, ∀ j,
          |pd j u x - pd j v x| ≤ 32 * (10 * CW * |M'|) * Cd ^ 2 * ρ ^ 2 := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSize_le ha ha2
  set L := 10 * CW * |M|
  have hL0 : 0 ≤ L := by have := CW_nonneg; positivity
  have hcχ0 : 0 ≤ chiSize a := mul_nonneg CW_nonneg (Real.sqrt_nonneg _)
  set K1 := 64 * L * chiSize a * Cd
  set K2 := 32 * L * Cd ^ 2
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  set ρ₁ := min 1 (min (1 / (K1 + 1)) (r₀ / (K2 + 1)))
  have hρ1 : ρ₁ ≤ 1 := min_le_left _ _
  have hρ2 : ρ₁ ≤ 1 / (K1 + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ₁ ≤ r₀ / (K2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hρ0 : 0 < ρ₁ := by positivity
  refine ⟨ρ₁, hρ0, hρ1, Cd, hCd0, ?_⟩
  intro M' hM' P hP v hv ρ hρ hρρ hvρ
  obtain ⟨d, hrep, hreal, hχn, hVs, hLam⟩ := exists_fwdData ha ha2 hP hv.1
  have hLam' : LamOf d ≤ L := hLam.trans (by
    have := CW_nonneg; exact mul_le_mul_of_nonneg_left hM' (by positivity))
  have hm := hCd v ρ hv.1 hvρ
  have hm0 : 0 ≤ dataSize a v := (norm_nonneg _).trans (hVs 0)
  have hLd0 := LamOf_nonneg d
  have hmρ : dataSize a v ≤ Cd * ρ₁ := hm.trans (by gcongr)
  have hbound : 32 * LamOf d * dataSize a v ^ 2 ≤ 32 * (10 * CW * |M'|) * Cd ^ 2 * ρ ^ 2 := by
    have := CW_nonneg
    calc 32 * LamOf d * dataSize a v ^ 2 ≤ 32 * (10 * CW * |M'|) * (Cd * ρ) ^ 2 := by gcongr
      _ = 32 * (10 * CW * |M'|) * Cd ^ 2 * ρ ^ 2 := by ring
  have hs1 : 64 * LamOf d * chiSize a * dataSize a v ≤ 1 := by
    calc 64 * LamOf d * chiSize a * dataSize a v ≤ 64 * L * chiSize a * (Cd * ρ₁) := by gcongr
      _ = K1 * ρ₁ := by ring
      _ ≤ K1 * (1 / (K1 + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hs2 : 32 * LamOf d * dataSize a v ^ 2 ≤ r₀ := by
    calc 32 * LamOf d * dataSize a v ^ 2 ≤ 32 * L * (Cd * ρ₁) ^ 2 := by gcongr
      _ = K2 * ρ₁ * ρ₁ := by ring
      _ ≤ K2 * ρ₁ * 1 := by gcongr
      _ ≤ K2 * (r₀ / (K2 + 1)) := by rw [mul_one]; gcongr
      _ ≤ r₀ := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨u, hu, hb⟩ := exists_isSmallSol_bound_of_rep ha hrep hreal hv.1 hv.2 hχn hVs hs1 hs2
  exact ⟨u, hu, fun x j => ((hb x).2 j).trans hbound⟩

/-- With zero coefficients the datum itself is the small solution. -/
lemma isSmallSol_zero {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {v : R3 → ℝ} (hv : IsEntireHarmonic v) :
    IsSmallSol zeroCoeff r₀ v v := by
  refine ⟨hv.1.contDiffOn.of_le (by norm_num), fun x hx => ?_, fun _ _ => rfl, ?_⟩
  · rw [lapW_eq_lap _ hx, hv.2 x, bForm_zeroCoeff]; ring
  · have h0 : ∀ k, sineCoeff (fun x => v x - v x) k = 0 := fun k => by
      simp [sineCoeff]
    simp only [XNormLe, h0, abs_zero, mul_zero, tsum_zero]
    exact ⟨summable_zero, hr₀⟩

/-- A gradient bound in `Q` bounds `faceSq`. -/
lemma faceSq_le_of_pdW_le {w : R3 → ℝ} (hw : ContDiffOn ℝ 2 w cubeQc) {K : ℝ}
    (hK : ∀ x ∈ cubeQ, ∀ i, |pdW i w x| ≤ K) : faceSq w ≤ 6 * π ^ 2 * K ^ 2 := by
  have hcl : ∀ i, ∀ x ∈ cubeQc, |pdW i w x| ≤ K := fun i => by
    rw [← closure_cubeQ]
    refine le_on_closure (fun x hx => hK x hx i) ?_ continuousOn_const
    rw [closure_cubeQ]; exact (continuousOn_pdW hw i).abs
  have hK0 : 0 ≤ K := by
    have := hK (fun _ => π / 2) (fun _ _ => ⟨by positivity, by linarith [Real.pi_pos]⟩) 0
    exact (abs_nonneg _).trans this
  have hvol : volume.real (Icc (0 : Fin 2 → ℝ) (fun _ => π)) = π ^ 2 := by
    rw [measureReal_def]
    change (volume (Icc (fun _ : Fin 2 => (0 : ℝ)) fun _ => π)).toReal = _
    rw [Real.volume_Icc_pi_toReal (fun _ => Real.pi_pos.le)]; simp [sq]
  have hface : ∀ i, ∀ c ∈ Icc 0 π,
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (pdW i w (Fin.insertNth i c y)) ^ 2 ≤
        π ^ 2 * K ^ 2 :=
    fun i c hc => by
      have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Icc (0 : Fin 2 → ℝ) (fun _ => π)) (C := K ^ 2)
        (f := fun y => (pdW i w (Fin.insertNth i c y)) ^ 2) measure_Icc_lt_top
        (fun y hy => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcl i _ (insertNth_mem_cubeQc i hc hy)) 2)
      rw [hvol] at h
      exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; linarith)
  unfold faceSq
  calc _ ≤ ∑ _i : Fin 3, (π ^ 2 * K ^ 2 + π ^ 2 * K ^ 2) := Finset.sum_le_sum fun i _ =>
        add_le_add (hface i 0 ⟨le_rfl, Real.pi_pos.le⟩) (hface i π ⟨Real.pi_pos.le, le_rfl⟩)
    _ = 6 * π ^ 2 * K ^ 2 := by simp; ring

lemma qgClass_mono {a M' M : ℝ} {P : QGCoeff} (hP : QGClass a M' P) (h0 : 0 ≤ M') (h : M' ≤ M) :
    QGClass a M P := by
  have hsq : M' ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 h 2
  exact ⟨hP.1, fun i j => ⟨(hP.2.1 i j).1, (hP.2.1 i j).2.1, (hP.2.1 i j).2.2.trans hsq⟩,
    ⟨hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.trans hsq⟩⟩

lemma faceSq_sub_self (u : R3 → ℝ) : faceSq (fun x => u x - u x) = 0 := by
  simp [faceSq, pdW]

/-- **Every equal pair has δ-close Neumann maps** (review suggestion G1): for `ρ₀ ≤ ρ₁` (the
existence radius) and any `P` in the class, `QGNeumannClose ρ₀ r₀ δ P P` for every `δ`; with
`ρ₀, r₀ ≤ uniqRad M` also `QGDataClose ρ₀ r₀ δ P P`. -/
theorem neumannClose_self {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ₀, ρ₀ ≤ ρ₁ → ∀ P : QGCoeff, QGClass a M P → ∀ δ : ℝ,
      QGNeumannClose ρ₀ r₀ δ P P ∧
      (ρ₀ ≤ uniqRad M → r₀ ≤ uniqRad M → QGDataClose ρ₀ r₀ δ P P) := by
  obtain ⟨ρ₁, hρ₁, hex⟩ := exists_isSmallSol_C3 ha ha2 M hr₀
  have hN : ∀ ρ₀, ρ₀ ≤ ρ₁ → ∀ P : QGCoeff, QGClass a M P → ∀ δ : ℝ,
      QGNeumannClose ρ₀ r₀ δ P P := fun ρ₀ hρ P hP δ v hv hvρ => by
    obtain ⟨u, hu⟩ := hex P hP v hv (c3Le_mono hvρ hρ)
    exact ⟨u, u, hu, hu, by rw [faceSq_sub_self]; positivity⟩
  exact ⟨ρ₁, hρ₁, fun ρ₀ hρ P hP δ => ⟨hN ρ₀ hρ P hP δ, fun h1 h2 =>
    qgDataClose_of_neumannClose ha hP hP (small_of_le_uniqRad h1 h2) (hN ρ₀ hρ P hP δ)⟩⟩

/-- **Different coefficients with δ-close Neumann maps** (F6). For `r₀ ≤ uniqRad M` there is a
radius `ρ₁ > 0` such that for every `ρ₀ ∈ (0, min(ρ₁, uniqRad M)]`: small solutions exist for every
coefficient set of the class and every datum (and are unique, `isSmallSol_unique`), and for every
`δ > 0` there are `P₁ ≠ P₂` in the class whose Neumann maps are δ-close, so `QGDataClose` holds
too. Hence the hypothesis of `quadGradStab_neumannClose` is met by pairs of different
coefficient sets for every `δ`, in particular for every `δ ≤ δ₀`. -/
theorem exists_ne_neumannClose {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {M : ℝ} (hM : 0 < M)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ uniqRad M) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ₀, 0 < ρ₀ → ρ₀ ≤ ρ₁ → ρ₀ ≤ uniqRad M →
      (∀ P : QGCoeff, QGClass a M P → ∀ v, IsEntireHarmonic v → C3Le v ρ₀ →
        ∃ u, IsSmallSol P r₀ v u) ∧
      ∀ δ : ℝ, 0 < δ → ∃ P₁ P₂ : QGCoeff, QGClass a M P₁ ∧ QGClass a M P₂ ∧ P₁ ≠ P₂ ∧
        QGNeumannClose ρ₀ r₀ δ P₁ P₂ ∧ QGDataClose ρ₀ r₀ δ P₁ P₂ := by
  obtain ⟨ρ₁, hρ₁, hρ₁1, Cd, hCd, H⟩ := exists_isSmallSol_C3_bound_unif ha ha2 M hr₀
  refine ⟨ρ₁, hρ₁, fun ρ₀ hρ₀ hρ hρu => ⟨fun P hP v hv hvρ => ?_, fun δ hδ => ?_⟩⟩
  · obtain ⟨u, hu, -⟩ := H M le_rfl P hP v hv ρ₀ hρ₀.le hρ hvρ
    exact ⟨u, hu⟩
  have hCW := CW_nonneg
  set B := 32 * (10 * CW) * Cd ^ 2
  have hB : 0 ≤ B := by positivity
  set M' := min M (δ / (3 * π * (B + 1)))
  have hM'0 : 0 < M' := lt_min hM (by positivity)
  have hM'M : M' ≤ M := min_le_left _ _
  have hBM : B * M' ≤ δ / (3 * π) := by
    calc B * M' ≤ B * (δ / (3 * π * (B + 1))) := by gcongr; exact min_le_right _ _
      _ = δ / (3 * π) * (B / (B + 1)) := by field_simp
      _ ≤ δ / (3 * π) * 1 := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = δ / (3 * π) := mul_one _
  obtain ⟨P, hP, hq⟩ := exists_qgClass_q_ne_zero a M' ha ha2 hM'0
  have h₁ : QGClass a M zeroCoeff := qgClass_zero a M
  have h₂ : QGClass a M P := qgClass_mono hP hM'0.le hM'M
  have hN : QGNeumannClose ρ₀ r₀ δ zeroCoeff P := by
    intro v hv hvρ
    have hM'abs : |M'| ≤ |M| := by
      rw [abs_of_pos hM'0, abs_of_pos hM]; exact hM'M
    obtain ⟨u, hu, hb⟩ := H M' hM'abs P hP v hv ρ₀ hρ₀.le hρ hvρ
    refine ⟨v, u, isSmallSol_zero hr₀.le hv, hu, ?_⟩
    have hw : ContDiffOn ℝ 2 (fun x => v x - u x) cubeQc :=
      (hv.1.contDiffOn.of_le (by norm_num)).sub hu.1
    have hK : ∀ x ∈ cubeQ, ∀ i, |pdW i (fun x => v x - u x) x| ≤ B * M' := by
      intro x hx i
      have hdu : DifferentiableAt ℝ u x :=
        (hu.1.contDiffAt (cubeQc_mem_nhds hx)).differentiableAt (by norm_num)
      have hdv : DifferentiableAt ℝ v x := hv.1.differentiable (by norm_num) x
      have e : pdW i (fun x => v x - u x) x = -(pd i u x - pd i v x) := by
        rw [pdW_eq_pd _ _ hx]; simp only [pd]; rw [fderiv_fun_sub hdv hdu]
        simp only [_root_.sub_apply]; ring
      rw [e, abs_neg]
      refine (hb x i).trans ?_
      have hρ2 : ρ₀ ^ 2 ≤ 1 := by nlinarith
      calc 32 * (10 * CW * |M'|) * Cd ^ 2 * ρ₀ ^ 2 ≤ 32 * (10 * CW * |M'|) * Cd ^ 2 * 1 := by
            gcongr
        _ = B * M' := by rw [abs_of_pos hM'0]; ring
    have hfs := faceSq_le_of_pdW_le hw hK
    have hBM0 : 0 ≤ B * M' := mul_nonneg hB hM'0.le
    have hsq : (B * M') ^ 2 ≤ (δ / (3 * π)) ^ 2 := pow_le_pow_left₀ hBM0 hBM 2
    have e2 : 6 * π ^ 2 * (δ / (3 * π)) ^ 2 = 2 / 3 * δ ^ 2 := by
      field_simp; ring
    nlinarith [Real.pi_pos, sq_nonneg δ]
  refine ⟨zeroCoeff, P, h₁, h₂, fun h => hq ?_, hN,
    qgDataClose_of_neumannClose ha h₁ h₂ (small_of_le_uniqRad hρu hr) hN⟩
  rw [← h]; rfl

end MathlibExt.Analysis.Scattering.QuadGradForward3D
