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

/-! ### From `‖v‖_{C⁴(Q̄)}` to the weighted Wiener size -/

/-- `M₁(v) ≤ C ‖v‖_{C⁴(Q̄)}`. -/
theorem exists_dataSizeT_le {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : R3 → ℝ, ∀ ρ : ℝ, ContDiff ℝ 4 v → C4Le v ρ →
      dataSizeT a v ≤ C * ρ := by
  have hχ := contDiff_chiB ha ha2 (n := ⊤)
  have hχc : HasCompactSupport (chiB a) :=
    hasCompactSupport_of_cubeK (tsupport_chiB ha ha2)
  have hb : ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k (chiB a) x‖ ≤ C := fun k =>
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv k)
  choose Bk hBk using hb
  set Bχ := |Bk 0| + |Bk 1| + |Bk 2| + |Bk 3|
  have hBχ : ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k (chiB a) x‖ ≤ Bχ := by
    intro k hk x
    have e0 := le_abs_self (Bk 0); have e1 := le_abs_self (Bk 1); have e2 := le_abs_self (Bk 2)
    have e3 := le_abs_self (Bk 3)
    have n0 := abs_nonneg (Bk 0); have n1 := abs_nonneg (Bk 1); have n2 := abs_nonneg (Bk 2)
    have n3 := abs_nonneg (Bk 3)
    interval_cases k
    · exact (hBk 0 x).trans (by simp only [Bχ]; linarith)
    · exact (hBk 1 x).trans (by simp only [Bχ]; linarith)
    · exact (hBk 2 x).trans (by simp only [Bχ]; linarith)
    · exact (hBk 3 x).trans (by simp only [Bχ]; linarith)
  have hBχ0 : 0 ≤ Bχ := by positivity
  set V := √((2 * π) ^ 3)
  refine ⟨4 * (CW * (12 * Bχ * V + 3 * (24 * Bχ * V))), by have := CW_nonneg; positivity, ?_⟩
  intro v ρ hv hρ
  have hρ0 : 0 ≤ ρ := by
    have := hρ (fun _ => 0) (fun i _ => ⟨le_rfl, Real.pi_pos.le⟩) 0 (by norm_num)
    exact (norm_nonneg _).trans this
  have hχ3 : ContDiff ℝ 3 (chiB a) := contDiff_chiB ha ha2
  have hout : ∀ g : R3 → ℝ, ∀ x, x ∉ cubeQc → x ∉ tsupport (fun y => chiB a y * g y) :=
    fun g x hx h =>
      hx (cubeK_half_subset_cubeQc ha (tsupport_chiB ha ha2 (tsupport_mul_subset_left h)))
  -- pointwise bounds for `F = χ g`
  have key2 : ∀ g : R3 → ℝ, ContDiff ℝ 3 g →
      (∀ k ≤ 3, ∀ x ∈ cubeQc, ‖iteratedFDeriv ℝ k g x‖ ≤ ρ) →
      ∀ x, |lap (fun y => chiB a y * g y) x| ≤ 12 * Bχ * ρ := by
    intro g hg hgb x
    by_cases hx : x ∈ cubeQc
    · refine (abs_lap_le ((hχ3.of_le (by norm_num)).mul (hg.of_le (by norm_num))) x).trans ?_
      have hm := norm_iteratedFDeriv_mul_le (hχ3.of_le (by norm_num) : ContDiff ℝ 2 (chiB a))
        (hg.of_le (by norm_num) : ContDiff ℝ 2 g) x (n := 2) le_rfl
      have hs : ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i (chiB a) x‖ *
          ‖iteratedFDeriv ℝ (2 - i) g x‖ ≤ 4 * (Bχ * ρ) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
          Nat.choose_one_right, Nat.choose_self, Nat.sub_zero,
          Nat.cast_one, Nat.cast_ofNat, one_mul]
        have h0 := hBχ 0 (by norm_num) x; have h1 := hBχ 1 (by norm_num) x
        have h2 := hBχ 2 (by norm_num) x
        have g0 := hgb 0 (by norm_num) x hx; have g1 := hgb 1 (by norm_num) x hx
        have g2 := hgb 2 (by norm_num) x hx
        have := mul_le_mul h0 g2 (norm_nonneg _) hBχ0
        have := mul_le_mul h1 g1 (norm_nonneg _) hBχ0
        have := mul_le_mul h2 g0 (norm_nonneg _) hBχ0
        nlinarith
      linarith
    · rw [image_eq_zero_of_notMem_tsupport fun h => hout g x hx (tsupport_lap_subset _ h),
        abs_zero]
      positivity
  have key3 : ∀ g : R3 → ℝ, ContDiff ℝ 3 g →
      (∀ k ≤ 3, ∀ x ∈ cubeQc, ‖iteratedFDeriv ℝ k g x‖ ≤ ρ) →
      ∀ j : Fin 3, ∀ x, |lap (pd j (fun y => chiB a y * g y)) x| ≤ 24 * Bχ * ρ := by
    intro g hg hgb j x
    have hF : ContDiff ℝ 3 (fun y => chiB a y * g y) := hχ3.mul hg
    by_cases hx : x ∈ cubeQc
    · refine (abs_lap_le (MathlibExt.Analysis.Scattering.QuadGradForward3D.contDiff_pd
        (n := 2) hF j) x).trans ?_
      have h1 := norm_iteratedFDeriv_pd_le (n := 2) hF j x
      have hm := norm_iteratedFDeriv_mul_le hχ3 hg x (n := 3) le_rfl
      have hs : ∑ i ∈ Finset.range 4, ((3 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i (chiB a) x‖ *
          ‖iteratedFDeriv ℝ (3 - i) g x‖ ≤ 8 * (Bχ * ρ) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
          Nat.choose_self, Nat.sub_zero, Nat.cast_one, one_mul]
        have c1 : ((3 : ℕ).choose 1 : ℝ) = 3 := by norm_num [Nat.choose]
        have c2 : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num [Nat.choose]
        rw [c1, c2]
        have h0 := hBχ 0 (by norm_num) x; have h1 := hBχ 1 (by norm_num) x
        have h2 := hBχ 2 (by norm_num) x; have h3 := hBχ 3 (by norm_num) x
        have g0 := hgb 0 (by norm_num) x hx; have g1 := hgb 1 (by norm_num) x hx
        have g2 := hgb 2 (by norm_num) x hx; have g3 := hgb 3 (by norm_num) x hx
        have := mul_le_mul h0 g3 (norm_nonneg _) hBχ0
        have := mul_le_mul h1 g2 (norm_nonneg _) hBχ0
        have := mul_le_mul h2 g1 (norm_nonneg _) hBχ0
        have := mul_le_mul h3 g0 (norm_nonneg _) hBχ0
        simp only [Nat.reduceSub] at *
        linarith
      have : ‖iteratedFDeriv ℝ (2 + 1) (fun y => chiB a y * g y) x‖ ≤ 8 * (Bχ * ρ) :=
        hm.trans hs
      linarith
    · have hj : x ∉ tsupport (pd j (fun y => chiB a y * g y)) := fun h =>
        hout g x hx (tsupport_pd_subset _ j h)
      rw [image_eq_zero_of_notMem_tsupport fun h => hj (tsupport_lap_subset _ h), abs_zero]
      positivity
  -- the data functions satisfy the hypotheses
  have hg : ∀ n : Fin 4, ∃ g : R3 → ℝ, dataFun (chiB a) v n = (fun y => chiB a y * g y) ∧
      ContDiff ℝ 3 g ∧ ∀ k ≤ 3, ∀ x ∈ cubeQc, ‖iteratedFDeriv ℝ k g x‖ ≤ ρ := by
    intro n
    cases n using Fin.cases with
    | zero => exact ⟨v, rfl, hv.of_le (by norm_num), fun k hk x hx => hρ x hx k (by omega)⟩
    | succ j =>
      refine ⟨pd j v, rfl, MathlibExt.Analysis.Scattering.QuadGradForward3D.contDiff_pd
        (n := 3) hv j, fun k hk x hx => ?_⟩
      exact (norm_iteratedFDeriv_pd_le (n := k)
        (hv.of_le (by exact_mod_cast (by omega : k + 1 ≤ 4))) j x).trans (hρ x hx (k + 1) (by omega))
  have hint : ∀ (h : R3 → ℝ) (B : ℝ), Continuous h → tsupport h ⊆ cubeK (a / 2) →
      (∀ x, |h x| ≤ B) → √(∫ x, h x ^ 2) ≤ B * V := by
    intro h B hh hs hB
    have hls : tsupport h ⊆ boxB := hs.trans (cubeK_subset_boxB (by linarith))
    have hI := integral_sq_le_of_abs_le hh (hasCompactSupport_of_cubeK hs) hls hB
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    calc √(∫ x, h x ^ 2) ≤ √(B ^ 2 * (2 * π) ^ 3) := Real.sqrt_le_sqrt hI
      _ = B * V := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB0]
  have hn : ∀ n : Fin 4, wSize (dataFun (chiB a) v n) ≤
      CW * (12 * Bχ * V + 3 * (24 * Bχ * V)) * ρ := by
    intro n
    obtain ⟨g, hF, hgc, hgb⟩ := hg n
    have hsupp := tsupport_dataFun ha ha2 v n
    rw [hF] at hsupp ⊢
    have hFc : ContDiff ℝ 3 (fun y => chiB a y * g y) := hχ3.mul hgc
    have hV0 : 0 ≤ V := Real.sqrt_nonneg _
    have e1 : √(∫ x, lap (fun y => chiB a y * g y) x ^ 2) ≤ 12 * Bχ * ρ * V :=
      hint _ _ (continuous_lap_of_contDiff (hFc.of_le (by norm_num)))
        ((tsupport_lap_subset _).trans hsupp) (key2 g hgc hgb)
    have e2 : ∀ j, √(∫ x, lap (pd j (fun y => chiB a y * g y)) x ^ 2) ≤ 24 * Bχ * ρ * V :=
      fun j => hint _ _ (continuous_lap_of_contDiff
        (MathlibExt.Analysis.Scattering.QuadGradForward3D.contDiff_pd (n := 2) hFc j))
        ((tsupport_lap_subset _).trans ((tsupport_pd_subset _ j).trans hsupp)) (key3 g hgc hgb j)
    have e3 : ∑ j, √(∫ x, lap (pd j (fun y => chiB a y * g y)) x ^ 2) ≤
        ∑ _j : Fin 3, 24 * Bχ * ρ * V := Finset.sum_le_sum fun j _ => e2 j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e3
    unfold wSize
    have hc := CW_nonneg
    have : √(∫ x, lap (fun y => chiB a y * g y) x ^ 2) +
        ∑ j, √(∫ x, lap (pd j (fun y => chiB a y * g y)) x ^ 2) ≤
        (12 * Bχ * V + 3 * (24 * Bχ * V)) * ρ := by push_cast at e3; nlinarith
    calc CW * (√(∫ x, lap (fun y => chiB a y * g y) x ^ 2) +
          ∑ j, √(∫ x, lap (pd j (fun y => chiB a y * g y)) x ^ 2))
        ≤ CW * ((12 * Bχ * V + 3 * (24 * Bχ * V)) * ρ) := mul_le_mul_of_nonneg_left this hc
      _ = _ := by ring
  calc dataSizeT a v ≤ ∑ _n : Fin 4, CW * (12 * Bχ * V + 3 * (24 * Bχ * V)) * ρ :=
        Finset.sum_le_sum fun n _ => hn n
    _ = _ := by simp; ring

/-- **Prop. F′ (forward problem) for the frozen class and `C⁴` data.** For `0 < a < π/2`, `M` and
`r₀ > 0` there is `ρ₁ > 0`, **independent of `N`**, such that for every `N`, every `P` in the
frozen class and every entire harmonic `C⁴` datum `v` with `‖v‖_{C⁴(Q̄)} ≤ ρ₁` there is a small
solution in the sense of `IsSmallSolT`. -/
theorem exists_isSmallSolT_C4 {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ N : ℕ, ∀ P : TCoeff N, TClass a M N P → ∀ v : R3 → ℝ, IsHarmData v →
      C4Le v ρ₁ → ∃ u, IsSmallSolT P r₀ v u := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeT_le ha ha2
  set L := 36 * CW * |M|
  have hL0 : 0 ≤ L := by have := CW_nonneg; positivity
  have hcχ0 : 0 ≤ chiSizeT a := wSize_nonneg _
  set K1 := 128 * √3 * L * chiSizeT a * Cd
  set K2 := 64 * √3 * L * Cd ^ 2
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  set K3 := 3 * Cd
  have hK3 : 0 ≤ K3 := by positivity
  refine ⟨min 1 (min (1 / (K1 + 1)) (min (r₀ / (K2 + 1)) (1 / (K3 + 1)))), by positivity, ?_⟩
  set ρ₁ := min 1 (min (1 / (K1 + 1)) (min (r₀ / (K2 + 1)) (1 / (K3 + 1))))
  have hρ1 : ρ₁ ≤ 1 := min_le_left _ _
  have hρ2 : ρ₁ ≤ 1 / (K1 + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ₁ ≤ r₀ / (K2 + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ₁ ≤ 1 / (K3 + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ0 : 0 < ρ₁ := by positivity
  intro N P hP v hv hvρ
  have hm := hCd v ρ₁ hv.1 hvρ
  have hm0 : 0 ≤ dataSizeT a v := Finset.sum_nonneg fun _ _ => wSize_nonneg _
  refine exists_isSmallSolT_wiener ha ha2 hP hv.1 hv.2 ?_ ?_ ?_
  · calc dataSizeT a v ≤ Cd * ρ₁ := hm
      _ = K3 * ρ₁ / 3 := by ring
      _ ≤ K3 * (1 / (K3 + 1)) / 3 := by gcongr
      _ ≤ 1 / 3 := by
          rw [mul_one_div]
          have : K3 / (K3 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          linarith
  · calc 128 * √3 * L * chiSizeT a * dataSizeT a v
        ≤ 128 * √3 * L * chiSizeT a * (Cd * ρ₁) := by gcongr
      _ = K1 * ρ₁ := by ring
      _ ≤ K1 * (1 / (K1 + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  · calc 64 * √3 * L * dataSizeT a v ^ 2 ≤ 64 * √3 * L * (Cd * ρ₁) ^ 2 := by gcongr
      _ = K2 * ρ₁ * ρ₁ := by ring
      _ ≤ K2 * ρ₁ * 1 := by gcongr
      _ ≤ K2 * (r₀ / (K2 + 1)) := by rw [mul_one]; gcongr
      _ ≤ r₀ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

end MathlibExt.Analysis.Scattering.QuasiTensorForward3D
