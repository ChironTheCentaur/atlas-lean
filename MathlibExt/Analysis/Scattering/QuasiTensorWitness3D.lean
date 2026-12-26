/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuasiTensorAssembly3D
public import MathlibExt.Analysis.Scattering.QuadGradWitness3D

/-!
# Different `A₁` with δ-close Neumann maps (non-vacuity of the tensor hypothesis)

For `r₀ ≤ uniqRadT M` there is `ρ₁ > 0` such that for every `ρ₀ ∈ (0, min(ρ₁, uniqRadT M)]`, every
`N` and every `δ > 0` there are `P, P′` in `𝒯(a, M, N+1)` with **different `A₁`** whose Neumann
maps are δ-close (`TNeumannClose`, the frozen hypothesis of `QuasiTensorStabThmT`), and hence
also `TDataClose` (`exists_ne_neumannCloseT`). The pair is `P = 0` (its solution is the datum
itself) and `P′` = a small bump in `A₁`; the gradient gap of the forward problem is
`≤ 64√3·36 C_W |M′| C_d² ρ²`, which goes to zero with the bump's size `M′`.

Together with `quasiTensorStabThmT` this shows the theorem's hypothesis is met, for every
`δ ≤ δ₀`, by pairs with `A₁ ≠ A₁′`, so the estimate is not vacuous.
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuasiTensorForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D

lemma tClass_mono {a M' M : ℝ} {N : ℕ} {P : TCoeff N} (hP : TClass a M' N P) (h0 : 0 ≤ M')
    (h : M' ≤ M) : TClass a M N P := by
  have hsq : M' ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 h 2
  exact ⟨hP.1, fun k i j => ⟨(hP.2 k i j).1, (hP.2 k i j).2.1,
    (hP.2 k i j).2.2.1.trans hsq, fun l => ((hP.2 k i j).2.2.2 l).trans hsq⟩⟩

/-- **Prop F′ with bounds, uniform in the coefficient size.** One radius `ρ₁` works for every
class `𝒯(a, M′, N)` with `|M′| ≤ |M|`, and the solution is within `64√3·36 C_W |M′| C_d² ρ²`
of its data in `X₂`. -/
theorem exists_isSmallSolT_C4_bound_unif {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 ∧ ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ M' : ℝ, |M'| ≤ |M| →
      ∀ N : ℕ, ∀ P : TCoeff N, TClass a M' N P →
      ∀ v : R3 → ℝ, IsHarmData v → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρ₁ → C4Le v ρ →
        ∃ u, IsSmallSolT P (64 * √3 * (36 * CW * |M'|) * Cd ^ 2 * ρ ^ 2) v u := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeT_le ha ha2
  set L := 36 * CW * |M|
  have hL0 : 0 ≤ L := by have := CW_nonneg; positivity
  have hcχ0 : 0 ≤ chiSizeT a := wSize_nonneg _
  set K1 := 128 * √3 * L * chiSizeT a * Cd
  have hK1 : 0 ≤ K1 := by positivity
  set K3 := 3 * Cd
  have hK3 : 0 ≤ K3 := by positivity
  set ρ₁ := min 1 (min (1 / (K1 + 1)) (1 / (K3 + 1)))
  have hρ1 : ρ₁ ≤ 1 := min_le_left _ _
  have hρ2 : ρ₁ ≤ 1 / (K1 + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ₁ ≤ 1 / (K3 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hρ0 : 0 < ρ₁ := by positivity
  refine ⟨ρ₁, hρ0, hρ1, Cd, hCd0, ?_⟩
  intro M' hM' N P hP v hv ρ hρ hρρ hvρ
  have hCW := CW_nonneg
  have hL' : 36 * CW * |M'| ≤ L := by
    simp only [L]; exact mul_le_mul_of_nonneg_left hM' (by positivity)
  have hm := hCd v ρ hv.1 hvρ
  have hm1 : dataSizeT a v ≤ Cd * ρ₁ := hm.trans (by gcongr)
  have hm0 : 0 ≤ dataSizeT a v := Finset.sum_nonneg fun _ _ => wSize_nonneg _
  refine exists_isSmallSolT_wiener ha ha2 hP hv.1 hv.2 ?_ ?_ ?_
  · calc dataSizeT a v ≤ Cd * ρ₁ := hm1
      _ = K3 * ρ₁ / 3 := by ring
      _ ≤ K3 * (1 / (K3 + 1)) / 3 := by gcongr
      _ ≤ 1 / 3 := by
          rw [mul_one_div]
          have : K3 / (K3 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          linarith
  · calc 128 * √3 * (36 * CW * |M'|) * chiSizeT a * dataSizeT a v
        ≤ 128 * √3 * L * chiSizeT a * (Cd * ρ₁) := by gcongr
      _ = K1 * ρ₁ := by ring
      _ ≤ K1 * (1 / (K1 + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  · calc 64 * √3 * (36 * CW * |M'|) * dataSizeT a v ^ 2
        ≤ 64 * √3 * (36 * CW * |M'|) * (Cd * ρ) ^ 2 := by gcongr
      _ = 64 * √3 * (36 * CW * |M'|) * Cd ^ 2 * ρ ^ 2 := by ring

/-- **Different `A₁` with δ-close Neumann maps.** For `r₀ ≤ uniqRadT M` there is `ρ₁ > 0` such that
for every `ρ₀ ∈ (0, min(ρ₁, uniqRadT M)]`, every `N` and every `δ > 0` there are `P, P′` in the class
with `A₁ ≠ A₁′`, `TNeumannClose ρ₀ r₀ δ P P′` (the frozen hypothesis) and `TDataClose ρ₀ r₀ δ P P′`. -/
theorem exists_ne_neumannCloseT {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {M : ℝ} (hM : 0 < M)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ ≤ uniqRadT M) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ₀, 0 < ρ₀ → ρ₀ ≤ ρ₁ → ρ₀ ≤ uniqRadT M → ∀ N : ℕ, ∀ δ : ℝ, 0 < δ →
      ∃ P P' : TCoeff (N + 1), TClass a M (N + 1) P ∧ TClass a M (N + 1) P' ∧ P 0 ≠ P' 0 ∧
        TNeumannClose ρ₀ r₀ δ P P' ∧ TDataClose ρ₀ r₀ δ P P' := by
  obtain ⟨ρ₁', hρ₁', hρ₁'1, Cd, hCd, H⟩ := exists_isSmallSolT_C4_bound_unif ha ha2 M
  have hCW := CW_nonneg
  set B := 64 * √3 * (36 * CW) * Cd ^ 2
  have hB : 0 ≤ B := by positivity
  set ρ₁ := min ρ₁' (√(r₀ / (B * |M| + 1)))
  have hρ₁ : 0 < ρ₁ := lt_min hρ₁' (Real.sqrt_pos.mpr (by positivity))
  refine ⟨ρ₁, hρ₁, fun ρ₀ hρ₀ hρ hρu N δ hδ => ?_⟩
  have hρ' : ρ₀ ≤ ρ₁' := hρ.trans (min_le_left _ _)
  have hρ1 : ρ₀ ≤ 1 := hρ'.trans hρ₁'1
  have hρsq : ρ₀ ^ 2 ≤ r₀ / (B * |M| + 1) := by
    have h := hρ.trans (min_le_right _ _)
    calc ρ₀ ^ 2 ≤ (√(r₀ / (B * |M| + 1))) ^ 2 := pow_le_pow_left₀ hρ₀.le h 2
      _ = r₀ / (B * |M| + 1) := Real.sq_sqrt (by positivity)
  set M' := min M (δ / (3 * π * (B + 1)))
  have hM'0 : 0 < M' := lt_min hM (by positivity)
  have hM'M : M' ≤ M := min_le_left _ _
  have hM'abs : |M'| ≤ |M| := by rw [abs_of_pos hM'0, abs_of_pos hM]; exact hM'M
  have hBM : B * M' ≤ δ / (3 * π) := by
    calc B * M' ≤ B * (δ / (3 * π * (B + 1))) := by gcongr; exact min_le_right _ _
      _ = δ / (3 * π) * (B / (B + 1)) := by field_simp
      _ ≤ δ / (3 * π) * 1 := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = δ / (3 * π) := mul_one _
  obtain ⟨P, hP, hq⟩ := exists_tClass_ne_zero a M' ha ha2 hM'0 N
  have h₁ : TClass a M (N + 1) (tZero (N + 1)) := tClass_zero a M (N + 1)
  have h₂ : TClass a M (N + 1) P := tClass_mono hP hM'0.le hM'M
  have hN : TNeumannClose ρ₀ r₀ δ (tZero (N + 1)) P := by
    intro v hv hvρ
    obtain ⟨u, hu⟩ := H M' hM'abs (N + 1) P hP v hv ρ₀ hρ₀.le hρ' hvρ
    have hrad : 64 * √3 * (36 * CW * |M'|) * Cd ^ 2 * ρ₀ ^ 2 ≤ B * M' := by
      rw [abs_of_pos hM'0]
      have hρ2 : ρ₀ ^ 2 ≤ 1 := by nlinarith
      calc 64 * √3 * (36 * CW * M') * Cd ^ 2 * ρ₀ ^ 2 = B * M' * ρ₀ ^ 2 := by ring
        _ ≤ B * M' * 1 := by gcongr
        _ = B * M' := mul_one _
    have hr₀' : 64 * √3 * (36 * CW * |M'|) * Cd ^ 2 * ρ₀ ^ 2 ≤ r₀ := by
      calc 64 * √3 * (36 * CW * |M'|) * Cd ^ 2 * ρ₀ ^ 2 = B * |M'| * ρ₀ ^ 2 := by ring
        _ ≤ B * |M| * (r₀ / (B * |M| + 1)) := by gcongr
        _ ≤ r₀ := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [abs_nonneg M]
    refine ⟨v, u, isSmallSolT_zero hr₀.le hv, isSmallSolT_mono hu hr₀', ?_⟩
    have hw : ContDiffOn ℝ 2 (fun x => v x - u x) cubeQc :=
      (hv.1.contDiffOn.of_le (by norm_num)).sub hu.1
    have hK : ∀ x ∈ cubeQ, ∀ i, |pdW i (fun x => v x - u x) x| ≤ B * M' := by
      intro x hx i
      have hdu : DifferentiableAt ℝ u x :=
        (hu.1.contDiffAt (cubeQc_mem_nhds hx)).differentiableAt (by norm_num)
      have hdv : DifferentiableAt ℝ v x := hv.1.differentiable (by norm_num) x
      have e : pdW i (fun x => v x - u x) x = -(pdW i u x - pd i v x) := by
        rw [pdW_eq_pd _ _ hx, pdW_eq_pd _ _ hx]; simp only [pd]; rw [fderiv_fun_sub hdv hdu]
        simp only [_root_.sub_apply]; ring
      rw [e, abs_neg]
      exact ((sol_dev_bounds hv hu hx).2 i).trans hrad
    have hfs := faceSq_le_of_pdW_le hw hK
    have hBM0 : 0 ≤ B * M' := mul_nonneg hB hM'0.le
    have hsq : (B * M') ^ 2 ≤ (δ / (3 * π)) ^ 2 := pow_le_pow_left₀ hBM0 hBM 2
    have e2 : 6 * π ^ 2 * (δ / (3 * π)) ^ 2 = 2 / 3 * δ ^ 2 := by
      field_simp; ring
    nlinarith [Real.pi_pos, sq_nonneg δ]
  refine ⟨tZero (N + 1), P, h₁, h₂, fun h => hq ?_, hN,
    tDataClose_of_neumannClose ha h₁ h₂ (small_of_le_uniqRadT hρu hr).1
      (small_of_le_uniqRadT hρu hr).2 hN⟩
  have := congrFun (congrFun h 0) 0
  rw [← this]; rfl

end MathlibExt.Analysis.Scattering.QuasiTensorForward3D
