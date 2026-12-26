/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuasiTensorForward3DLink
public import MathlibExt.Analysis.Scattering.QuadGradPropF3D

/-!
# Forward problem for the quasilinear tensor equation, part 3: the data (rung R1c)

Weighted Wiener representations from #1419's Lemma W: for `f ∈ C³` supported in `K`,
`Σ (1+|k|₁)|f̂_k| ≤ C_W (‖Δf‖ + Σⱼ ‖Δ∂ⱼf‖)` (`exists_wienerRepW`), using `(∂ⱼf)^ = i kⱼ f̂`
(`cf_pd`). This gives the data of the contraction for every `P` in the frozen class
(`exists_fwdDataT`, `Λ = 36 C_W M`, independent of `N`) and Prop. F′ with the data measured by the
weighted Wiener sizes of `χv`, `χ∂ⱼv` (`exists_isSmallSolT_wiener`).
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuasiTensorForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D

/-- `(∂ⱼf)^_k = i kⱼ f̂_k` for compactly supported `C¹` functions. -/
theorem cf_pd {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (j : Fin 3)
    (k : Z3) : cf (pd j f) k = Complex.I * (k j : ℂ) * cf f k := by
  have hF : ContDiff ℝ 1 (fun x => (f x : ℂ)) := contDiff_ofReal_comp hf
  have hFc : HasCompactSupport (fun x => (f x : ℂ)) := hfc.comp_left Complex.ofReal_zero
  have h := integral_pdC_mul hF hFc ((contDiff_ex (-k)).of_le (by norm_num)) j
  rw [pdC_ofReal (hf.differentiable (by norm_num)), pdC_ex] at h
  rw [cf, cf, h]
  simp_rw [show ∀ x, (f x : ℂ) * (Complex.I * ((-k) j : ℤ) * ex (-k) x) =
    (Complex.I * ((-k) j : ℤ)) * ((f x : ℂ) * ex (-k) x) from fun x => by ring]
  rw [MeasureTheory.integral_const_mul]
  simp only [Pi.neg_apply, Int.cast_neg]
  ring

/-- Lemma W in tsum form: `Σ ‖f̂_k‖ ≤ C_W ‖Δf‖_{L²}` (from the proof of `exists_wienerRep`). -/
theorem tsum_norm_cf_le {a : ℝ} (ha : 0 < a) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : tsupport f ⊆ cubeK a) :
    Summable (fun k => ‖cf f k‖) ∧ ∑' k, ‖cf f k‖ ≤ CW * √(∫ x, lap f x ^ 2) := by
  have hfc := hasCompactSupport_of_cubeK hsupp
  have hzl : NearFaceZero a (lap f) :=
    nearFace_of_tsupport ha.le ((tsupport_lap_subset f).trans hsupp)
  obtain ⟨hS, hle⟩ := summable_norm_cf_and_le ha hf hfc hzl
  refine ⟨hS, ?_⟩
  have h0 := norm_cf_zero_le ha.le hf hsupp
  rw [Real.sqrt_mul (by positivity)] at hle
  have : 0 ≤ √(∫ x, lap f x ^ 2) := Real.sqrt_nonneg _
  calc ∑' k, ‖cf f k‖ ≤ _ := hle
    _ ≤ ((2 * π) ^ 3)⁻¹ * (π ^ 2 / 2) * √((2 * π) ^ 3) * √(∫ x, lap f x ^ 2) +
        2 * (√(∑' k, wK k ^ 2) * (√(((2 * π) ^ 3)⁻¹) * √(∫ x, lap f x ^ 2))) := by
      linarith
    _ = _ := by rw [CW]; ring

lemma norm_wt_cf_eq {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (k : Z3) :
    ‖(wt k : ℂ) * cf f k‖ = ‖cf f k‖ + ∑ j, ‖cf (pd j f) k‖ := by
  simp only [cf_pd hf hfc, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    Complex.norm_real, Real.norm_eq_abs, wt, k1, ← Finset.sum_mul]
  rw [abs_of_nonneg (by positivity)]
  ring

/-- Weighted coefficients `(1+|k|₁) f̂_k`. -/
lemma summable_wt_cf {a : ℝ} (ha : 0 < a) {f : R3 → ℝ} (hf : ContDiff ℝ 3 f)
    (hsupp : tsupport f ⊆ cubeK a) :
    Summable (fun k => ‖(wt k : ℂ) * cf f k‖) ∧
      ∑' k, ‖(wt k : ℂ) * cf f k‖ ≤
        CW * (√(∫ x, lap f x ^ 2) + ∑ j, √(∫ x, lap (pd j f) x ^ 2)) := by
  have hfc := hasCompactSupport_of_cubeK hsupp
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hpd : ∀ j, ContDiff ℝ 2 (pd j f) := fun j =>
    MathlibExt.Analysis.Scattering.QuadGradForward3D.contDiff_pd (n := 2) hf j
  have hpds : ∀ j, tsupport (pd j f) ⊆ cubeK a := fun j => (tsupport_pd_subset f j).trans hsupp
  obtain ⟨hS, hle⟩ := tsum_norm_cf_le ha hf2 hsupp
  have hSj := fun j => tsum_norm_cf_le ha (hpd j) (hpds j)
  have he := norm_wt_cf_eq (hf.of_le (by norm_num)) hfc
  have hsum : Summable fun k => ∑ j, ‖cf (pd j f) k‖ := summable_sum fun j _ => (hSj j).1
  simp_rw [he]
  refine ⟨hS.add hsum, ?_⟩
  rw [hS.tsum_add hsum, Summable.tsum_finsetSum fun j _ => (hSj j).1, mul_add, Finset.mul_sum]
  exact add_le_add hle (Finset.sum_le_sum fun j _ => (hSj j).2)

/-- **Lemma W, weighted form.** For `f ∈ C³` supported in `K` there is a real weighted family `b`
whose unweighted series is `f` on `[−π,π]³`, with `‖b‖ ≤ C_W (‖Δf‖ + Σⱼ ‖Δ∂ⱼf‖)`. -/
theorem exists_wienerRepW {a : ℝ} (ha : 0 < a) {f : R3 → ℝ} (hf : ContDiff ℝ 3 f)
    (hsupp : tsupport f ⊆ cubeK a) :
    ∃ b : L1 Z3, IsRealC b ∧ (∀ x ∈ boxB, serF ⇑(uwL b) x = f x) ∧
      ‖b‖ ≤ CW * (√(∫ x, lap f x ^ 2) + ∑ j, √(∫ x, lap (pd j f) x ^ 2)) := by
  obtain ⟨hS, hle⟩ := summable_wt_cf ha hf hsupp
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hz : NearFaceZero a f := nearFace_of_tsupport ha.le hsupp
  obtain ⟨hS0, -⟩ := tsum_norm_cf_le ha hf2 hsupp
  set b : L1 Z3 := L1.mk (fun k => (wt k : ℂ) * cf f k) hS
  have hub : uwL b = L1.mk (cf f) hS0 := by
    ext k
    have hwt : (wt k : ℂ) ≠ 0 := by exact_mod_cast (wt_pos k).ne'
    simp only [b, uwL, L1.mk_apply]
    field_simp
  refine ⟨b, fun k => ?_, fun x hx => ?_, ?_⟩
  · simp only [b, L1.mk_apply, wt_neg, map_mul, Complex.conj_ofReal, cf_neg]
  · rw [hub]; exact serF_cf_eq ha hf.continuous hz hS0 hx
  · rw [L1.norm_mk]; exact hle

/-! ### The data of the contraction for the frozen class -/

/-- Weighted Wiener size of a `C³` function: `C_W (‖Δf‖ + Σⱼ ‖Δ∂ⱼf‖)`. -/
def wSize (f : R3 → ℝ) : ℝ := CW * (√(∫ x, lap f x ^ 2) + ∑ j, √(∫ x, lap (pd j f) x ^ 2))

/-- The size of the cutoff. -/
def chiSizeT (a : ℝ) : ℝ := wSize (chiB a)

/-- The data size `M₁(v)`: weighted Wiener sizes of `χv` and `χ∂ⱼv`. -/
def dataSizeT (a : ℝ) (v : R3 → ℝ) : ℝ := ∑ n, wSize (dataFun (chiB a) v n)

lemma wSize_nonneg (f : R3 → ℝ) : 0 ≤ wSize f := by
  unfold wSize; have := CW_nonneg; positivity

lemma contDiff_dataFun3 {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {v : R3 → ℝ}
    (hv : ContDiff ℝ 4 v) (n : Fin 4) : ContDiff ℝ 3 (dataFun (chiB a) v n) := by
  cases n using Fin.cases with
  | zero => exact (contDiff_chiB ha ha2).mul (hv.of_le (by norm_num))
  | succ j =>
    exact (contDiff_chiB ha ha2).mul
      (MathlibExt.Analysis.Scattering.QuadGradForward3D.contDiff_pd (n := 3) hv j)

lemma wSize_le_of_entry {a M : ℝ} {f : R3 → ℝ} (hf : TEntryOK a M f) : wSize f ≤ 4 * CW * |M| := by
  obtain ⟨-, -, h0, hj⟩ := hf
  have h1 := sqrt_le_abs_of_le_sq h0
  have h2 : ∑ j, √(∫ x, lap (pd j f) x ^ 2) ≤ ∑ _j : Fin 3, |M| :=
    Finset.sum_le_sum fun j _ => sqrt_le_abs_of_le_sq (hj j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have hc := CW_nonneg
  unfold wSize
  push_cast at h2
  nlinarith

variable {N : ℕ}

/-- The data coefficients: weighted Wiener representations of `χ`, the `Aₖ` entries, `χv`,
`χ∂ⱼv`, with their sizes; `Σᵢⱼ ‖(Aₖ)ᵢⱼ‖ ≤ 36 C_W |M|` for every `k`. -/
theorem exists_fwdDataT {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {P : TCoeff N}
    (hP : TClass a M N P) {v : R3 → ℝ} (hv : ContDiff ℝ 4 v) :
    ∃ d : FwdDataT N, FourierRepT a P v (chiB a) d ∧ d.IsReal ∧ ‖d.chi‖ ≤ chiSizeT a ∧
      (∀ n, ‖d.V n‖ ≤ dataSizeT a v) ∧ ∀ k, ∑ i, ∑ j, ‖d.A k i j‖ ≤ 36 * CW * |M| := by
  obtain ⟨-, hA⟩ := hP
  have ha' : 0 < a / 2 := by linarith
  have hsub : cubeK a ⊆ cubeK (a / 2) := cubeK_mono (by linarith)
  obtain ⟨cχ, hχR, hχrep, hχn⟩ := exists_wienerRepW ha' (contDiff_chiB ha ha2 (n := 3))
    (tsupport_chiB ha ha2)
  have hAw := fun k i j => exists_wienerRepW ha' (hA k i j).1 ((hA k i j).2.1.trans hsub)
  choose α hαR hαrep hαn using hAw
  have hVw := fun n => exists_wienerRepW ha' (contDiff_dataFun3 ha ha2 hv n)
    (tsupport_dataFun ha ha2 v n)
  choose V hVR hVrep hVn using hVw
  set d : FwdDataT N := ⟨cχ, V, α⟩
  have hrep : FourierRepT a P v (chiB a) d :=
    { chi_one := fun x hx => chiB_one ha ha2 hx
      A_zero := fun k i j x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx ((hA k i j).2.1 h)
      rep_chi := hχrep
      rep_A := hαrep
      rep_V0 := fun x hx => by rw [hVrep 0 x hx]; simp [dataFun]
      rep_V := fun j x hx => by rw [hVrep j.succ x hx]; simp [dataFun] }
  refine ⟨d, hrep, ⟨hχR, hVR, hαR⟩, hχn, fun n => (hVn n).trans ?_, fun k => ?_⟩
  · exact Finset.single_le_sum (f := fun n => wSize (dataFun (chiB a) v n))
      (fun n _ => wSize_nonneg _) (Finset.mem_univ n)
  · have h1 : ∑ i, ∑ j, ‖α k i j‖ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, 4 * CW * |M| :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (hαn k i j).trans (wSize_le_of_entry (hA k i j))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    change ∑ i, ∑ j, ‖α k i j‖ ≤ _
    push_cast at h1
    linarith

/-- **Prop. F′ (forward problem), Wiener form.** For `P` in the frozen class (any `N`) and entire
harmonic `C⁴` data `v` with `M₁(v) = dataSizeT a v ≤ 1/3`,
`128√3 · 36 C_W |M| · C_χ · M₁(v) ≤ 1` and `64√3 · 36 C_W |M| · M₁(v)² ≤ r₀`, there is a small
solution. -/
theorem exists_isSmallSolT_wiener {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {P : TCoeff N}
    (hP : TClass a M N P) {v : R3 → ℝ} (hv : ContDiff ℝ 4 v) (hharm : ∀ x, lap v x = 0)
    {r₀ : ℝ} (hm : dataSizeT a v ≤ 1 / 3)
    (hsmall : 128 * √3 * (36 * CW * |M|) * chiSizeT a * dataSizeT a v ≤ 1)
    (hr₀ : 64 * √3 * (36 * CW * |M|) * dataSizeT a v ^ 2 ≤ r₀) :
    ∃ u, IsSmallSolT P r₀ v u := by
  obtain ⟨d, hrep, hreal, hχn, hVs, hLam⟩ := exists_fwdDataT ha ha2 hP hv
  have hΛ : 0 ≤ 36 * CW * |M| := by have := CW_nonneg; positivity
  exact exists_isSmallSolT_of_rep ha hrep hreal (hv.of_le (by norm_num)) hharm hΛ hLam hχn hVs
    hm hsmall hr₀

end MathlibExt.Analysis.Scattering.QuasiTensorForward3D
