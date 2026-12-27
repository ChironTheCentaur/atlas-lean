/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellForward3DLink
public import MathlibExt.Analysis.Scattering.QuasiTensorPropF3D

/-!
# Forward problem for `∇×∇×u − k²u + q|u|²u = 0`: the data (rung R1, target 7)

Second-order weighted Wiener representations from #1419's Lemma W: for `f ∈ C⁴` supported in
`K`, `Σ (1+|k|₁)²|f̂_k| ≤ C_W (‖Δf‖ + 2Σⱼ ‖Δ∂ⱼf‖ + Σᵢⱼ ‖Δ∂ᵢ∂ⱼf‖)` (`exists_wienerRepW2`).
For `q ∈ 𝒦(a, M)` this gives `Λ = 16 C_W |M|`. Complex data are split into real and imaginary
parts; the cutoff is `χ = chiB a` (`= 1` on `K = cubeK a`, support in `cubeK (a/2)`).
-/

@[expose] public section

noncomputable section

open Set Real
open scoped ComplexConjugate

namespace MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-! ### Lemma W, second-order weight -/

lemma hasCompactSupport_pd_of_cubeK {a : ℝ} {f : R3 → ℝ} (h : tsupport f ⊆ cubeK a) (j : Fin 3) :
    HasCompactSupport (pd j f) :=
  hasCompactSupport_of_cubeK ((tsupport_pd_subset f j).trans h)

lemma norm_wt2_cf_eq {a : ℝ} {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hs : tsupport f ⊆ cubeK a)
    (k : Z3) :
    ‖(wt2 k : ℂ) * cf f k‖ =
      ‖cf f k‖ + 2 * ∑ j, ‖cf (pd j f) k‖ + ∑ i, ∑ j, ‖cf (pd i (pd j f)) k‖ := by
  have hfc := hasCompactSupport_of_cubeK hs
  have hpd : ∀ j, ContDiff ℝ 1 (pd j f) := fun j =>
    MathlibExt.Analysis.Scattering.QuadGradForward3D.contDiff_pd (n := 1) hf j
  simp only [cf_pd (hpd _) (hasCompactSupport_pd_of_cubeK hs _), cf_pd (hf.of_le (by norm_num)) hfc,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (wt2_pos k)]
  simp only [wt2, wt, k1, Fin.sum_univ_three]
  ring

/-- Second-order weighted Wiener size: `C_W (‖Δf‖ + 2Σⱼ ‖Δ∂ⱼf‖ + Σᵢⱼ ‖Δ∂ᵢ∂ⱼf‖)`. -/
def wSize2 (f : R3 → ℝ) : ℝ :=
  CW * (√(∫ x, lap f x ^ 2) + 2 * ∑ j, √(∫ x, lap (pd j f) x ^ 2) +
    ∑ i, ∑ j, √(∫ x, lap (pd i (pd j f)) x ^ 2))

lemma wSize2_nonneg (f : R3 → ℝ) : 0 ≤ wSize2 f := by
  unfold wSize2; have := CW_nonneg; positivity

lemma summable_wt2_cf {a : ℝ} (ha : 0 < a) {f : R3 → ℝ} (hf : ContDiff ℝ 4 f)
    (hs : tsupport f ⊆ cubeK a) :
    Summable (fun k => ‖(wt2 k : ℂ) * cf f k‖) ∧ ∑' k, ‖(wt2 k : ℂ) * cf f k‖ ≤ wSize2 f := by
  have hpd : ∀ j, ContDiff ℝ 3 (pd j f) := fun j =>
    MathlibExt.Analysis.Scattering.QuadGradForward3D.contDiff_pd (n := 3) hf j
  have hpd2 : ∀ i j, ContDiff ℝ 2 (pd i (pd j f)) := fun i j =>
    MathlibExt.Analysis.Scattering.QuadGradForward3D.contDiff_pd (n := 2) (hpd j) i
  have hs1 : ∀ j, tsupport (pd j f) ⊆ cubeK a := fun j => (tsupport_pd_subset f j).trans hs
  have hs2 : ∀ i j, tsupport (pd i (pd j f)) ⊆ cubeK a := fun i j =>
    (tsupport_pd_subset _ i).trans (hs1 j)
  obtain ⟨hS0, h0⟩ := tsum_norm_cf_le ha (hf.of_le (by norm_num)) hs
  have hS1 := fun j => tsum_norm_cf_le ha ((hpd j).of_le (by norm_num)) (hs1 j)
  have hS2 := fun i j => tsum_norm_cf_le ha (hpd2 i j) (hs2 i j)
  have he := norm_wt2_cf_eq (hf.of_le (by norm_num)) hs
  have hsum1 : Summable fun k => ∑ j, ‖cf (pd j f) k‖ := summable_sum fun j _ => (hS1 j).1
  have hsum2 : Summable fun k => ∑ i, ∑ j, ‖cf (pd i (pd j f)) k‖ :=
    summable_sum fun i _ => summable_sum fun j _ => (hS2 i j).1
  simp_rw [he]
  refine ⟨(hS0.add (hsum1.mul_left 2)).add hsum2, ?_⟩
  rw [(hS0.add (hsum1.mul_left 2)).tsum_add hsum2, hS0.tsum_add (hsum1.mul_left 2),
    tsum_mul_left, Summable.tsum_finsetSum fun j _ => (hS1 j).1,
    Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => (hS2 i j).1]
  simp_rw [Summable.tsum_finsetSum fun j _ => (hS2 _ j).1]
  have h1 : ∑ j, ∑' k, ‖cf (pd j f) k‖ ≤ ∑ j, CW * √(∫ x, lap (pd j f) x ^ 2) :=
    Finset.sum_le_sum fun j _ => (hS1 j).2
  have h2 : ∑ i, ∑ j, ∑' k, ‖cf (pd i (pd j f)) k‖ ≤
      ∑ i, ∑ j, CW * √(∫ x, lap (pd i (pd j f)) x ^ 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hS2 i j).2
  calc _ ≤ CW * √(∫ x, lap f x ^ 2) + 2 * ∑ j, CW * √(∫ x, lap (pd j f) x ^ 2) +
        ∑ i, ∑ j, CW * √(∫ x, lap (pd i (pd j f)) x ^ 2) :=
        add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1 (by norm_num))) h2
    _ = wSize2 f := by
        unfold wSize2
        simp only [mul_add, Finset.mul_sum]
        ring_nf

/-- **Lemma W, second-order weighted form.** For `f ∈ C⁴` supported in `K` there is a weighted
family `b` whose series `Σ e^{in·x} bₙ/(1+|n|₁)²` is `f` on `[−π,π]³`, with `‖b‖ ≤ wSize2 f`. -/
theorem exists_wienerRepW2 {a : ℝ} (ha : 0 < a) {f : R3 → ℝ} (hf : ContDiff ℝ 4 f)
    (hs : tsupport f ⊆ cubeK a) :
    ∃ b : L1 Z3, (∀ x ∈ boxB, fn2 b x = f x) ∧ ‖b‖ ≤ wSize2 f := by
  obtain ⟨hS, hle⟩ := summable_wt2_cf ha hf hs
  have hz : NearFaceZero a f := nearFace_of_tsupport ha.le hs
  obtain ⟨hS0, -⟩ := tsum_norm_cf_le ha (hf.of_le (by norm_num)) hs
  set b : L1 Z3 := L1.mk (fun k => (wt2 k : ℂ) * cf f k) hS
  have hub : uw2 b = L1.mk (cf f) hS0 := by
    ext k
    have hw : (wt2 k : ℂ) ≠ 0 := by exact_mod_cast (wt2_pos k).ne'
    simp only [b, uw2_apply, L1.mk_apply]
    field_simp
  refine ⟨b, fun x hx => ?_, ?_⟩
  · rw [fn2, hub]; exact serF_cf_eq ha hf.continuous hz hS0 hx
  · rw [L1.norm_mk]; exact hle

lemma uw2_smul (c : ℂ) (x : L1 Z3) : uw2 (c • x) = c • uw2 x := by
  ext k; simp [uw2_apply, mul_div_assoc]

lemma fn2_smul (c : ℂ) (x : L1 Z3) (z : R3) : fn2 (c • x) z = c * fn2 x z := by
  rw [fn2, uw2_smul, serF_smul]; rfl

/-- Complex version: split into real and imaginary parts. -/
theorem exists_wienerRepW2C {a : ℝ} (ha : 0 < a) {g : R3 → ℂ}
    (h1 : ContDiff ℝ 4 fun x => (g x).re) (h2 : ContDiff ℝ 4 fun x => (g x).im)
    (s1 : tsupport (fun x => (g x).re) ⊆ cubeK a) (s2 : tsupport (fun x => (g x).im) ⊆ cubeK a) :
    ∃ b : L1 Z3, (∀ x ∈ boxB, fn2 b x = g x) ∧
      ‖b‖ ≤ wSize2 (fun x => (g x).re) + wSize2 (fun x => (g x).im) := by
  obtain ⟨b1, hb1, hn1⟩ := exists_wienerRepW2 ha h1 s1
  obtain ⟨b2, hb2, hn2⟩ := exists_wienerRepW2 ha h2 s2
  refine ⟨b1 + Complex.I • b2, fun x hx => ?_, ?_⟩
  · rw [fn2_add, fn2_smul, hb1 x hx, hb2 x hx]
    rw [mul_comm]; exact Complex.re_add_im (g x)
  · calc ‖b1 + Complex.I • b2‖ ≤ ‖b1‖ + ‖Complex.I • b2‖ := norm_add_le _ _
      _ = ‖b1‖ + ‖b2‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ _ := add_le_add hn1 hn2

/-! ### The coefficient `q` -/

lemma wSize2_le_of_kClass {a M : ℝ} {q : R3 → ℝ} (hq : KClass a M q) :
    wSize2 q ≤ 16 * CW * |M| := by
  obtain ⟨-, -, h0, h1, h2⟩ := hq
  have e0 := sqrt_le_abs_of_le_sq h0
  have e1 : ∑ j, √(∫ x, lap (pd j q) x ^ 2) ≤ ∑ _j : Fin 3, |M| :=
    Finset.sum_le_sum fun j _ => sqrt_le_abs_of_le_sq (h1 j)
  have e2 : ∑ i, ∑ j, √(∫ x, lap (pd i (pd j q)) x ^ 2) ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, |M| :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sqrt_le_abs_of_le_sq (h2 i j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 e2
  have hc := CW_nonneg
  unfold wSize2
  push_cast at e1 e2
  nlinarith

/-! ### The data functions `χ Re vⱼ`, `χ Im vⱼ` -/

/-- `χ Re vⱼ`. -/
def dRe (a : ℝ) (v : VF) (j : Fin 3) (x : R3) : ℝ := chiB a x * (v x j).re

/-- `χ Im vⱼ`. -/
def dIm (a : ℝ) (v : VF) (j : Fin 3) (x : R3) : ℝ := chiB a x * (v x j).im

/-- The data size `m(v) = Σⱼ (wSize2 (χ Re vⱼ) + wSize2 (χ Im vⱼ))`. -/
def dataSizeK (a : ℝ) (v : VF) : ℝ := ∑ j, (wSize2 (dRe a v j) + wSize2 (dIm a v j))

/-- The cutoff size. -/
def chiSizeK (a : ℝ) : ℝ := wSize2 (chiB a)

lemma contDiff_re_comp {n : WithTop ℕ∞} {v : VF} (hv : ContDiff ℝ n v) (j : Fin 3) :
    ContDiff ℝ n fun x => (v x j).re :=
  Complex.reCLM.contDiff.comp (contDiff_pi.1 hv j)

lemma contDiff_im_comp {n : WithTop ℕ∞} {v : VF} (hv : ContDiff ℝ n v) (j : Fin 3) :
    ContDiff ℝ n fun x => (v x j).im :=
  Complex.imCLM.contDiff.comp (contDiff_pi.1 hv j)

lemma tsupport_chi_mul_subset {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (g : R3 → ℝ) :
    tsupport (fun x => chiB a x * g x) ⊆ cubeK (a / 2) :=
  (tsupport_mul_subset_left).trans (tsupport_chiB ha ha2)

/-- **The data of the contraction** for `q ∈ 𝒦(a, M)` and `C⁴` data: `KRep` with `aK = a`,
`‖χ̂‖ ≤ chiSizeK a`, `‖V̂‖ ≤ dataSizeK a v`, `‖q̂‖ ≤ 16 C_W |M|`. -/
theorem exists_kFwdData {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {q : R3 → ℝ}
    (hq : KClass a M q) {k : ℝ} (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) {v : VF}
    (hv : ContDiff ℝ 4 v) :
    ∃ d : KFwdData, d.k = k ∧ KRep a q v d ∧ ‖d.chi‖ ≤ chiSizeK a ∧ ‖d.V‖ ≤ dataSizeK a v ∧
      ‖d.qt‖ ≤ 16 * CW * |M| := by
  have ha' : 0 < a / 2 := by linarith
  obtain ⟨cχ, hχrep, hχn⟩ := exists_wienerRepW2 ha' (contDiff_chiB ha ha2 (n := 4))
    (tsupport_chiB ha ha2)
  obtain ⟨cq, hqrep, hqn⟩ := exists_wienerRepW2 ha hq.1 hq.2.1
  have hVw : ∀ j, ∃ b : L1 Z3, (∀ x ∈ boxB, fn2 b x = ((chiB a x : ℂ) * v x j)) ∧
      ‖b‖ ≤ wSize2 (dRe a v j) + wSize2 (dIm a v j) := fun j => by
    have e1 : (fun x => ((chiB a x : ℂ) * v x j).re) = dRe a v j := by
      funext x; simp [dRe]
    have e2 : (fun x => ((chiB a x : ℂ) * v x j).im) = dIm a v j := by
      funext x; simp [dIm]
    have c1 : ContDiff ℝ 4 (dRe a v j) := (contDiff_chiB ha ha2).mul (contDiff_re_comp hv j)
    have c2 : ContDiff ℝ 4 (dIm a v j) := (contDiff_chiB ha ha2).mul (contDiff_im_comp hv j)
    have h := exists_wienerRepW2C ha' (g := fun x => (chiB a x : ℂ) * v x j)
      (by rw [e1]; exact c1) (by rw [e2]; exact c2)
      (by rw [e1]; exact tsupport_chi_mul_subset ha ha2 _)
      (by rw [e2]; exact tsupport_chi_mul_subset ha ha2 _)
    rw [e1, e2] at h
    exact h
  choose V hVrep hVn using hVw
  refine ⟨⟨k, hk, half_le_abs_sqn_sub hk2, cχ, WithLp.toLp 1 V, cq⟩, rfl, ?_, hχn, ?_, hqn.trans
    (wSize2_le_of_kClass hq)⟩
  · have hKB : cubeK a ⊆ boxB := cubeK_subset_boxB ha.le
    exact
      { q_zero := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hq.2.1 h)
        qt_rep := hqrep
        chi_one := fun x hx => by
          change fn2 cχ x = 1
          rw [hχrep x (hKB hx), chiB_one ha ha2 hx]; simp
        V_rep := fun x hx j => by
          change fn2 (V j) x = v x j
          rw [hVrep j x (hKB hx), chiB_one ha ha2 hx]; simp }
  · rw [norm_VC]
    exact Finset.sum_le_sum fun j _ => hVn j

/-! ### Small solutions, Wiener form -/

/-- **Prop. F_K (forward problem), Wiener form.** For `q ∈ 𝒦(a, M)`, `k > 0` with
`k² ∈ ℤ + ½`, and `C⁴` Maxwell data `v` with
`c_k (16 C_W |M|) C_χ m(v)² ≤ 1/64` and `16 c_k (16 C_W |M|) m(v)³ ≤ r₀`, there is a small
solution. -/
theorem exists_isSmallSolK_wiener {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {q : R3 → ℝ}
    (hq : KClass a M q) {k : ℝ} (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) {v : VF}
    (hv : IsMaxData k v) {r₀ : ℝ}
    (hsmall : ck k * (16 * CW * |M|) * chiSizeK a * dataSizeK a v ^ 2 ≤ 1 / 64)
    (hr₀ : 16 * ck k * (16 * CW * |M|) * dataSizeK a v ^ 3 ≤ r₀) :
    ∃ u, IsSmallSolK q k r₀ v u := by
  obtain ⟨d, rfl, hr, hχ, hV, hqn⟩ := exists_kFwdData ha ha2 hq hk hk2 hv.1
  exact exists_isSmallSolK_of_rep ha hr hv hχ hV hqn hsmall hr₀

/-! ### From `‖v‖_{C⁴(Q̄)}` to the data size -/

/-- `Re (yⱼ)` as a continuous `ℝ`-linear map. -/
def reJ (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j)

/-- `Im (yⱼ)` as a continuous `ℝ`-linear map. -/
def imJ (j : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j)

lemma norm_reJ_le (j : Fin 3) : ‖reJ j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    simp only [reJ, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Real.norm_eq_abs, one_mul]
    exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm y j)

lemma norm_imJ_le (j : Fin 3) : ‖imJ j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    simp only [imJ, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.imCLM_apply, Real.norm_eq_abs, one_mul]
    exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm y j)

lemma norm_iteratedFDeriv_clm_comp_le {L : (Fin 3 → ℂ) →L[ℝ] ℝ} (hL : ‖L‖ ≤ 1) {v : VF}
    (hv : ContDiff ℝ 4 v) {n : ℕ} (hn : n ≤ 4) (x : R3) :
    ‖iteratedFDeriv ℝ n (L ∘ v) x‖ ≤ ‖iteratedFDeriv ℝ n v x‖ :=
  (L.norm_iteratedFDeriv_comp_left hv.contDiffAt (by exact_mod_cast hn)).trans
    ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans (by rw [one_mul]))

/-- `m(v) ≤ C ‖v‖_{C⁴(Q̄)}`. -/
theorem exists_dataSizeK_le {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : VF, ∀ ρ : ℝ, ContDiff ℝ 4 v → C4LeV v ρ →
      dataSizeK a v ≤ C * ρ := by
  have hχ := contDiff_chiB ha ha2 (n := ⊤)
  have hχc : HasCompactSupport (chiB a) :=
    hasCompactSupport_of_cubeK (tsupport_chiB ha ha2)
  have hb : ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k (chiB a) x‖ ≤ C := fun k =>
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv k)
  choose Bk hBk using hb
  set Bχ := |Bk 0| + |Bk 1| + |Bk 2| + |Bk 3| + |Bk 4|
  have hBχ : ∀ k ≤ 4, ∀ x, ‖iteratedFDeriv ℝ k (chiB a) x‖ ≤ Bχ := by
    intro k hk x
    have e0 := le_abs_self (Bk 0); have e1 := le_abs_self (Bk 1); have e2 := le_abs_self (Bk 2)
    have e3 := le_abs_self (Bk 3); have e4 := le_abs_self (Bk 4)
    have n0 := abs_nonneg (Bk 0); have n1 := abs_nonneg (Bk 1); have n2 := abs_nonneg (Bk 2)
    have n3 := abs_nonneg (Bk 3); have n4 := abs_nonneg (Bk 4)
    interval_cases k
    · exact (hBk 0 x).trans (by simp only [Bχ]; linarith)
    · exact (hBk 1 x).trans (by simp only [Bχ]; linarith)
    · exact (hBk 2 x).trans (by simp only [Bχ]; linarith)
    · exact (hBk 3 x).trans (by simp only [Bχ]; linarith)
    · exact (hBk 4 x).trans (by simp only [Bχ]; linarith)
  have hBχ0 : 0 ≤ Bχ := by positivity
  set V := √((2 * π) ^ 3)
  set C1 := CW * (12 * Bχ * V + 2 * (3 * (24 * Bχ * V)) + 9 * (48 * Bχ * V))
  have hC1 : 0 ≤ C1 := by have := CW_nonneg; positivity
  refine ⟨6 * C1, by positivity, ?_⟩
  intro v ρ hv hρ
  have hχ4 : ContDiff ℝ 4 (chiB a) := contDiff_chiB ha ha2
  have hout : ∀ g : R3 → ℝ, ∀ x, x ∉ cubeQc → x ∉ tsupport (fun y => chiB a y * g y) :=
    fun g x hx h =>
      hx (cubeK_half_subset_cubeQc ha (tsupport_chiB ha ha2 (tsupport_mul_subset_left h)))
  -- Leibniz bounds for `F = χ g`
  have leib : ∀ g : R3 → ℝ, ContDiff ℝ 4 g →
      (∀ k ≤ 4, ∀ x ∈ cubeQc, ‖iteratedFDeriv ℝ k g x‖ ≤ ρ) → ∀ n ≤ 4, ∀ x ∈ cubeQc,
      ‖iteratedFDeriv ℝ n (fun y => chiB a y * g y) x‖ ≤ 2 ^ n * (Bχ * ρ) := by
    intro g hg hgb n hn x hx
    refine (norm_iteratedFDeriv_mul_le hχ4 hg x (n := n) (by exact_mod_cast hn)).trans ?_
    have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (chiB a) x‖ *
        ‖iteratedFDeriv ℝ (n - i) g x‖ ≤ (n.choose i : ℝ) * (Bχ * ρ) := fun i hi => by
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hBχ i (by omega) x)
        (hgb (n - i) (by omega) x hx) (norm_nonneg _) hBχ0) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast Nat.sum_range_choose n
  have hρ0 : 0 ≤ ρ := by
    have := hρ (fun _ => 0) (fun i _ => ⟨le_rfl, Real.pi_pos.le⟩) 0 (by norm_num)
    exact (norm_nonneg _).trans this
  have hint : ∀ (h : R3 → ℝ) (B : ℝ), Continuous h → tsupport h ⊆ cubeK (a / 2) →
      (∀ x, |h x| ≤ B) → √(∫ x, h x ^ 2) ≤ B * V := by
    intro h B hh hs hB
    have hls : tsupport h ⊆ boxB := hs.trans (cubeK_subset_boxB (by linarith))
    have hI := integral_sq_le_of_abs_le hh (hasCompactSupport_of_cubeK hs) hls hB
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    calc √(∫ x, h x ^ 2) ≤ √(B ^ 2 * (2 * π) ^ 3) := Real.sqrt_le_sqrt hI
      _ = B * V := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB0]
  have hF : ∀ g : R3 → ℝ, ContDiff ℝ 4 g →
      (∀ k ≤ 4, ∀ x ∈ cubeQc, ‖iteratedFDeriv ℝ k g x‖ ≤ ρ) →
      wSize2 (fun y => chiB a y * g y) ≤ C1 * ρ := by
    intro g hg hgb
    set F := fun y => chiB a y * g y with hFdef
    have hFc : ContDiff ℝ 4 F := hχ4.mul hg
    have hsupp : tsupport F ⊆ cubeK (a / 2) := tsupport_chi_mul_subset ha ha2 g
    have hL := leib g hg hgb
    have hpd1 : ∀ j, ContDiff ℝ 3 (pd j F) := fun j =>
      MathlibExt.Analysis.Scattering.QuadGradForward3D.contDiff_pd (n := 3) hFc j
    have hpd2 : ∀ i j, ContDiff ℝ 2 (pd i (pd j F)) := fun i j =>
      MathlibExt.Analysis.Scattering.QuadGradForward3D.contDiff_pd (n := 2) (hpd1 j) i
    have b0 : ∀ x, |lap F x| ≤ 12 * Bχ * ρ := by
      intro x
      by_cases hx : x ∈ cubeQc
      · refine (abs_lap_le (hFc.of_le (by norm_num)) x).trans ?_
        have := hL 2 (by norm_num) x hx
        norm_num at this; linarith
      · rw [image_eq_zero_of_notMem_tsupport fun h => hout g x hx (tsupport_lap_subset _ h),
          abs_zero]
        positivity
    have b1 : ∀ j x, |lap (pd j F) x| ≤ 24 * Bχ * ρ := by
      intro j x
      by_cases hx : x ∈ cubeQc
      · refine (abs_lap_le ((hpd1 j).of_le (by norm_num)) x).trans ?_
        have h1 := norm_iteratedFDeriv_pd_le (n := 2) (hFc.of_le (by norm_num)) j x
        have := hL 3 (by norm_num) x hx
        norm_num at this; linarith
      · have hj : x ∉ tsupport (pd j F) := fun h => hout g x hx (tsupport_pd_subset _ j h)
        rw [image_eq_zero_of_notMem_tsupport fun h => hj (tsupport_lap_subset _ h), abs_zero]
        positivity
    have b2 : ∀ i j x, |lap (pd i (pd j F)) x| ≤ 48 * Bχ * ρ := by
      intro i j x
      by_cases hx : x ∈ cubeQc
      · refine (abs_lap_le (hpd2 i j) x).trans ?_
        have h1 := norm_iteratedFDeriv_pd_le (n := 2) ((hpd1 j).of_le (by norm_num)) i x
        have h2 := norm_iteratedFDeriv_pd_le (n := 3) hFc j x
        have := hL 4 (by norm_num) x hx
        norm_num at this; linarith
      · have hj : x ∉ tsupport (pd i (pd j F)) := fun h =>
          hout g x hx (tsupport_pd_subset _ j (tsupport_pd_subset _ i h))
        rw [image_eq_zero_of_notMem_tsupport fun h => hj (tsupport_lap_subset _ h), abs_zero]
        positivity
    have hs1 : ∀ j, tsupport (pd j F) ⊆ cubeK (a / 2) := fun j =>
      (tsupport_pd_subset _ j).trans hsupp
    have hs2 : ∀ i j, tsupport (pd i (pd j F)) ⊆ cubeK (a / 2) := fun i j =>
      (tsupport_pd_subset _ i).trans (hs1 j)
    have e0 : √(∫ x, lap F x ^ 2) ≤ 12 * Bχ * ρ * V :=
      hint _ _ (continuous_lap_of_contDiff (hFc.of_le (by norm_num)))
        ((tsupport_lap_subset _).trans hsupp) b0
    have e1 : ∑ j, √(∫ x, lap (pd j F) x ^ 2) ≤ ∑ _j : Fin 3, 24 * Bχ * ρ * V :=
      Finset.sum_le_sum fun j _ => hint _ _ (continuous_lap_of_contDiff ((hpd1 j).of_le
        (by norm_num))) ((tsupport_lap_subset _).trans (hs1 j)) (b1 j)
    have e2 : ∑ i, ∑ j, √(∫ x, lap (pd i (pd j F)) x ^ 2) ≤
        ∑ _i : Fin 3, ∑ _j : Fin 3, 48 * Bχ * ρ * V :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hint _ _
        (continuous_lap_of_contDiff (hpd2 i j)) ((tsupport_lap_subset _).trans (hs2 i j)) (b2 i j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 e2
    push_cast at e1 e2
    have hc := CW_nonneg
    have : √(∫ x, lap F x ^ 2) + 2 * ∑ j, √(∫ x, lap (pd j F) x ^ 2) +
        ∑ i, ∑ j, √(∫ x, lap (pd i (pd j F)) x ^ 2) ≤
        (12 * Bχ * V + 2 * (3 * (24 * Bχ * V)) + 9 * (48 * Bχ * V)) * ρ := by nlinarith
    unfold wSize2
    calc CW * _ ≤ CW * ((12 * Bχ * V + 2 * (3 * (24 * Bχ * V)) + 9 * (48 * Bχ * V)) * ρ) :=
          mul_le_mul_of_nonneg_left this hc
      _ = C1 * ρ := by ring
  have hRe : ∀ j, wSize2 (dRe a v j) ≤ C1 * ρ := fun j =>
    hF _ ((reJ j).contDiff.comp hv) fun k hk x hx =>
      (norm_iteratedFDeriv_clm_comp_le (norm_reJ_le j) hv hk x).trans (hρ x hx k hk)
  have hIm : ∀ j, wSize2 (dIm a v j) ≤ C1 * ρ := fun j =>
    hF _ ((imJ j).contDiff.comp hv) fun k hk x hx =>
      (norm_iteratedFDeriv_clm_comp_le (norm_imJ_le j) hv hk x).trans (hρ x hx k hk)
  calc dataSizeK a v ≤ ∑ _j : Fin 3, (C1 * ρ + C1 * ρ) :=
        Finset.sum_le_sum fun j _ => add_le_add (hRe j) (hIm j)
    _ = 6 * C1 * ρ := by simp; ring

/-! ### Target 7: small solutions for `C⁴` data -/

/-- **Prop. F_K for `C⁴` data, explicit radius.** There is `C_d` (depending on `a` only) such
that, with `Λ = 16 C_W |M|`, for every `ρ ≥ 0` with `c_k Λ C_χ (C_d ρ)² ≤ 1/64`, every
`q ∈ 𝒦(a, M)` and every Maxwell datum `v` with `‖v‖_{C⁴(Q̄)} ≤ ρ` there is a small solution with
`‖u − v‖_{W²,𝒫} ≤ 16 c_k Λ (C_d ρ)³`. -/
theorem exists_isSmallSolK_C4_radius {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      ck k * (16 * CW * |M|) * chiSizeK a * (Cd * ρ) ^ 2 ≤ 1 / 64 →
      ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∃ u, IsSmallSolK q k (16 * ck k * (16 * CW * |M|) * (Cd * ρ) ^ 3) v u := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeK_le ha ha2
  refine ⟨Cd, hCd0, fun ρ hρ hsm q hq v hv hvρ => ?_⟩
  have hm := hCd v ρ hv.1 hvρ
  have hm0 : 0 ≤ dataSizeK a v :=
    Finset.sum_nonneg fun _ _ => add_nonneg (wSize2_nonneg _) (wSize2_nonneg _)
  have hL : 0 ≤ ck k * (16 * CW * |M|) := by
    have := CW_nonneg; have := ck_pos k; positivity
  have hχ0 : 0 ≤ chiSizeK a := wSize2_nonneg _
  refine exists_isSmallSolK_wiener ha ha2 hq hk hk2 hv ?_ ?_
  · calc ck k * (16 * CW * |M|) * chiSizeK a * dataSizeK a v ^ 2
        ≤ ck k * (16 * CW * |M|) * chiSizeK a * (Cd * ρ) ^ 2 := by gcongr
      _ ≤ 1 / 64 := hsm
  · have : 16 * ck k * (16 * CW * |M|) = 16 * (ck k * (16 * CW * |M|)) := by ring
    rw [this]
    gcongr

/-- **Prop. F_K for `C⁴` data** (HANDOFF_R1 target 7). For `0 < a < π/2`, `M`, `k > 0` with
`k² ∈ ℤ + ½` and `r₀ > 0` there is `ρ₁ > 0` such that every `q ∈ 𝒦(a, M)` and every Maxwell
datum `v` with `‖v‖_{C⁴(Q̄)} ≤ ρ₁` have a small solution in the sense of `IsSmallSolK`. -/
theorem exists_isSmallSolK {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v →
      C4LeV v ρ₁ → ∃ u, IsSmallSolK q k r₀ v u := by
  obtain ⟨Cd, hCd0, hC⟩ := exists_isSmallSolK_C4_radius ha ha2 M hk hk2
  set L := ck k * (16 * CW * |M|) with hLdef
  have hL : 0 ≤ L := by have := CW_nonneg; have := ck_pos k; positivity
  have hχ0 : 0 ≤ chiSizeK a := wSize2_nonneg _
  set K1 := 64 * L * chiSizeK a * Cd ^ 2
  set K2 := 16 * L * Cd ^ 3
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  set ρ₁ := min 1 (min (1 / (K1 + 1)) (r₀ / (K2 + 1)))
  have hρ1 : ρ₁ ≤ 1 := min_le_left _ _
  have hρ2 : ρ₁ ≤ 1 / (K1 + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ₁ ≤ r₀ / (K2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hρ0 : 0 < ρ₁ := by positivity
  refine ⟨ρ₁, hρ0, fun q hq v hv hvρ => ?_⟩
  have hsm : L * chiSizeK a * (Cd * ρ₁) ^ 2 ≤ 1 / 64 := by
    have h1 : K1 * ρ₁ ≤ 1 := by
      calc K1 * ρ₁ ≤ K1 * (1 / (K1 + 1)) := by gcongr
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have h2 : ρ₁ ^ 2 ≤ ρ₁ := by nlinarith
    have : L * chiSizeK a * (Cd * ρ₁) ^ 2 = K1 * ρ₁ ^ 2 / 64 := by ring
    rw [this]
    have : K1 * ρ₁ ^ 2 ≤ K1 * ρ₁ := mul_le_mul_of_nonneg_left h2 hK1
    linarith
  obtain ⟨u, hu⟩ := hC ρ₁ hρ0.le hsm q hq v hv hvρ
  refine ⟨u, hu.1, hu.2.1, hu.2.2.1, w2PNormLe_mono hu.2.2.2 ?_⟩
  have h3 : ρ₁ ^ 3 ≤ ρ₁ := by nlinarith [pow_le_one₀ hρ0.le hρ1 (n := 2)]
  calc 16 * ck k * (16 * CW * |M|) * (Cd * ρ₁) ^ 3 = K2 * ρ₁ ^ 3 := by ring
    _ ≤ K2 * ρ₁ := mul_le_mul_of_nonneg_left h3 hK2
    _ ≤ K2 * (r₀ / (K2 + 1)) := by gcongr
    _ ≤ r₀ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

end MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
