/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellPropF3D
public import MathlibExt.Analysis.Scattering.QuadGradGreen3D

/-!
# Non-vacuity of the Kerr–Maxwell data hypothesis with `q ≠ q′` (rung R6)

The hypothesis `KDataClose k ρ₀ r₀ δ q q′` of the frozen Theorem K (`KerrStabThmK`) is met by
pairs of **distinct** coefficients in `𝒦(a, M)`, for every `δ > 0`, at data and solution sizes
`ρ₀, r₀` below any prescribed `r₁ > 0` (`kerrNonVacuousK`, in the shape required by the R0
review: no choice of the radius `r₁` in Theorem K can make its hypothesis empty).

The pair is `q = 0` and `q′ = tφ`, with `φ ≠ 0` in `𝒦(a, M)` and `t ∈ (0, 1]` small.
* `kClass_const_mul`: `tφ ∈ 𝒦(a, |t| M)`. So the forward contraction for `q′` runs with
  `Λ = 16 C_W |t| M`, and its fixed point `w` has `‖ŵ‖ ≤ t · 16 c_k (16 C_W |M|) m³`.
  This is the Lipschitz dependence of the solution on `q` at `q = 0`, through R1's contraction.
* For `q = 0` the datum itself is the small solution (`isSmallSolK_zero`), so `u − u′ = −w`.
* `tanCurlSq_neg_wfunK_le`: `‖ν×∇×w‖²_{L²(∂Q)} ≤ 48 π² ‖ŵ‖²`, from
  `|∂ᵢ wₗ| ≤ ‖ŵₗ‖` pointwise (`norm_pdC_fn2_le`).
Then `t = min 1 (δ / (7π(B + 1)))` gives `tanCurlSq ≤ (48/49) δ² ≤ δ²`.
-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory
open scoped ComplexConjugate

namespace MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-! ### Pointwise derivative bounds for the correction field -/

lemma norm_serF_le {b : Z3 → ℂ} (hb : Summable fun k => ‖b k‖) (x : R3) :
    ‖serF b x‖ ≤ ∑' k, ‖b k‖ := by
  have hs : Summable fun k => ‖ex k x • b k‖ := by
    simpa only [norm_smul, norm_ex, one_mul] using hb
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
  congr 1 with k
  rw [norm_smul, norm_ex, one_mul]

/-- `|∂ⱼ fn2 c| ≤ ‖c‖` everywhere (the weight `(1+|n|₁)²` dominates `|nⱼ|`). -/
lemma norm_pdC_fn2_le (c : L1 Z3) (j : Fin 3) (x : R3) : ‖pdC j (fn2 c) x‖ ≤ ‖c‖ := by
  have hb : Summable fun k => ‖uw2 c k‖ := L1.summable _
  have e : pdC j (fn2 c) x = serF (fun k => Lk k (Pi.single j 1) • uw2 c k) x := by
    simp only [pdC, fn2]
    exact fderiv_serF_apply _ hb (summable_uw2_k1 c) x _
  have hle : ∀ k : Z3, ‖Lk k (Pi.single j 1) • uw2 c k‖ ≤ ‖c k‖ := fun k => by
    rw [norm_smul, Lk_single, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
      ← weight_mul_norm_uw2 c k]
    have h1 := abs_le_k1 k j
    have h0 := k1_nonneg k
    gcongr
    nlinarith
  have hs : Summable fun k : Z3 => ‖Lk k (Pi.single j 1) • uw2 c k‖ :=
    (L1.summable c).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [e, L1.norm_eq]
  exact (norm_serF_le hs x).trans (Summable.tsum_le_tsum hle hs (L1.summable c))

/-- On `Q̄`, derivatives within `Q̄` of a differentiable field are its global derivatives. -/
lemma pdWC_eq_pdC_of_mem {f : R3 → ℂ} (hf : Differentiable ℝ f) (i : Fin 3) {x : R3}
    (hx : x ∈ cubeQc) : pdWC i f x = pdC i f x := by
  rw [pdWC, pdC, fderivWithin_eq_fderiv (uniqueDiffOn_cubeQc x hx) (hf x)]

lemma norm_pdWC_neg_wfunK_le (a : VC) (i l : Fin 3) {x : R3} (hx : x ∈ cubeQc) :
    ‖pdWC i (fun y => -wfunK a y l) x‖ ≤ ‖a‖ := by
  have hd : Differentiable ℝ (fn2 (a l)) := differentiable_fn2 _
  have hdn : Differentiable ℝ (fun y => -wfunK a y l) := fun y => (hd y).neg
  rw [pdWC_eq_pdC_of_mem hdn i hx]
  have e : pdC i (fun y => -wfunK a y l) x = -pdC i (fn2 (a l)) x := by
    simp only [pdC, wfunK]
    rw [fderiv_fun_neg]
    rfl
  rw [e, norm_neg]
  exact (norm_pdC_fn2_le _ i x).trans (norm_VC_apply_le a l)

lemma norm_curlW_neg_wfunK_le (a : VC) {x : R3} (hx : x ∈ cubeQc) (j : Fin 3) :
    ‖curlW (fun y l => -wfunK a y l) x j‖ ≤ 2 * ‖a‖ := by
  have h : ∀ i l, ‖pdWC i (fun y => -wfunK a y l) x‖ ≤ ‖a‖ := fun i l =>
    norm_pdWC_neg_wfunK_le a i l hx
  rw [two_mul]
  fin_cases j <;>
  · simp only [curlW, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact (norm_sub_le _ _).trans (add_le_add (h _ _) (h _ _))

/-- A face integral of a function bounded by `B` on the face is at most `B π²`. -/
lemma face_integral_le {g : (Fin 2 → ℝ) → ℝ} {B : ℝ}
    (hg : ∀ y ∈ Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖g y‖ ≤ B) :
    (∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), g y) ≤ B * π ^ 2 := by
  have hfin : volume (Icc (0 : Fin 2 → ℝ) (fun _ => π)) < ⊤ := by
    rw [Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  have hvol : volume.real (Icc (0 : Fin 2 → ℝ) (fun _ => π)) = π ^ 2 := by
    simp [measureReal_def, Real.volume_Icc_pi,
      ENNReal.toReal_ofReal Real.pi_pos.le, sq]
  have h := norm_setIntegral_le_of_norm_le_const_ae' hfin
    (Filter.Eventually.of_forall fun y hy => hg y hy)
  rw [hvol] at h
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ h)

/-- **Trace bound.** `‖ν×∇×w‖²_{L²(∂Q)} ≤ 48 π² ‖ŵ‖²` for the correction field `w = wfunK a`. -/
theorem tanCurlSq_neg_wfunK_le (a : VC) :
    tanCurlSq (fun y l => -wfunK a y l) ≤ 48 * π ^ 2 * ‖a‖ ^ 2 := by
  have hpt : ∀ (i : Fin 3) (c : ℝ), c ∈ Icc 0 π → ∀ j : Fin 3,
      (∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
        ‖curlW (fun y l => -wfunK a y l) (Fin.insertNth i c y) j‖ ^ 2) ≤
        (2 * ‖a‖) ^ 2 * π ^ 2 := fun i c hc j => by
    refine face_integral_le fun y hy => ?_
    have hm := insertNth_mem_cubeQc i hc hy
    have h1 := norm_curlW_neg_wfunK_le a hm j
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have hπ : π ∈ Icc 0 π := ⟨Real.pi_pos.le, le_rfl⟩
  have hterm : ∀ i : Fin 3, ∀ j ∈ Finset.univ.erase i,
      ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
          ‖curlW (fun y l => -wfunK a y l) (Fin.insertNth i 0 y) j‖ ^ 2) +
        ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
          ‖curlW (fun y l => -wfunK a y l) (Fin.insertNth i π y) j‖ ^ 2) ≤
        8 * π ^ 2 * ‖a‖ ^ 2 := fun i j _ => by
    have := add_le_add (hpt i 0 h0 j) (hpt i π hπ j)
    nlinarith [this]
  calc tanCurlSq (fun y l => -wfunK a y l)
      ≤ ∑ i : Fin 3, ∑ _j ∈ Finset.univ.erase i, 8 * π ^ 2 * ‖a‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hterm i j hj
    _ = 48 * π ^ 2 * ‖a‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.mem_univ, Finset.card_erase_of_mem,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        ring

/-! ### The small solution, with its correction exposed -/

/-- As `exists_isSmallSolK_of_rep`, but naming the correction: `u = v + wfunK a` with
`‖a‖ ≤ 16 c_k Λ m³`. -/
theorem exists_isSmallSolK_wfunK_of_rep {aK : ℝ} (haK : 0 < aK) {q : R3 → ℝ} {v : VF}
    {d : KFwdData} (hr : KRep aK q v d) (hv : IsMaxData d.k v) {cχ m Λ r₀ : ℝ}
    (hχ : ‖d.chi‖ ≤ cχ) (hV : ‖d.V‖ ≤ m) (hq : ‖d.qt‖ ≤ Λ)
    (hsmall : ck d.k * Λ * cχ * m ^ 2 ≤ 1 / 64) (hr₀ : 16 * ck d.k * Λ * m ^ 3 ≤ r₀) :
    ∃ a : VC, ‖a‖ ≤ 16 * ck d.k * Λ * m ^ 3 ∧ IsSmallSolK q d.k r₀ v (v + wfunK a) := by
  obtain ⟨a, ha, hfix⟩ := exists_fixedPoint_PhiK d hχ hV hq hsmall
  refine ⟨a, ha, ((hv.1.of_le (by norm_num)).add (contDiff_wfunK a)).contDiffOn,
    fun x hx => kerr_eq_of_fixed haK hr hv hfix hx,
    fun x _ i hi j hij => tan_eq_of_fixed hfix hi hij, ?_⟩
  have e : (fun x => (v + wfunK a) x - v x) = wfunK a := by
    funext x; simp
  rw [e]
  exact w2PNormLe_mono (w2PNormLe_wfunK (isPEC_of_fixed hfix)) (ha.trans hr₀)

/-! ### Scaling inside the class -/

/-- `tφ ∈ 𝒦(a, |t| M)` for `φ ∈ 𝒦(a, M)`. -/
theorem kClass_const_mul {a M : ℝ} {φ : R3 → ℝ} (hφ : KClass a M φ) (t : ℝ) :
    KClass a (|t| * M) (fun x => t * φ x) := by
  have hf4 := hφ.1
  have hf2 : ContDiff ℝ 2 φ := hf4.of_le (by norm_num)
  have hd : Differentiable ℝ φ := hf4.differentiable (by norm_num)
  have hpd3 : ∀ j, ContDiff ℝ 3 (pd j φ) := fun j =>
    KerrMaxwellStability3D.contDiff_pd (n := 3) hf4 j
  have hpdd : ∀ j, Differentiable ℝ (pd j φ) := fun j =>
    (hpd3 j).differentiable (by norm_num)
  have hpp2 : ∀ i j, ContDiff ℝ 2 (pd i (pd j φ)) := fun i j =>
    KerrMaxwellStability3D.contDiff_pd (n := 2) (hpd3 j) i
  have key : ∀ X : ℝ, X ≤ M ^ 2 → t ^ 2 * X ≤ |t| ^ 2 * M ^ 2 := fun X hX => by
    rw [sq_abs]; exact mul_le_mul_of_nonneg_left hX (sq_nonneg t)
  refine ⟨contDiff_const.mul hf4, (tsupport_mul_subset_right).trans hφ.2.1, ?_, fun j => ?_,
    fun i j => ?_⟩
  · rw [lap_const_mul t hf2]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact key _ hφ.2.2.1
  · rw [pd_const_mul t hd, lap_const_mul t ((hpd3 j).of_le (by norm_num))]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact key _ (hφ.2.2.2.1 j)
  · rw [pd_const_mul t hd, pd_const_mul t (hpdd j), lap_const_mul t (hpp2 i j)]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact key _ (hφ.2.2.2.2 i j)

lemma kClass_mono {a M M' : ℝ} {q : R3 → ℝ} (h : KClass a M q) (h0 : 0 ≤ M) (hle : M ≤ M') :
    KClass a M' q := by
  have hs : M ^ 2 ≤ M' ^ 2 := pow_le_pow_left₀ h0 hle 2
  exact ⟨h.1, h.2.1, h.2.2.1.trans hs, fun j => (h.2.2.2.1 j).trans hs,
    fun i j => (h.2.2.2.2 i j).trans hs⟩

/-! ### Non-vacuity -/

/-- **Non-vacuity of Theorem K's hypothesis with `q ≠ q′`** (R0 review §4 shape): for every
radius `r₁ > 0` there are sizes `ρ₀, r₀ ∈ (0, r₁]` such that for every `δ > 0` some pair of
distinct coefficients in `𝒦(a, M)` has `δ`-close tangential-curl data. -/
def KerrNonVacuousK : Prop :=
  ∀ a : ℝ, 0 < a → a < π / 2 → ∀ M : ℝ, 0 < M → ∀ k : ℝ, 0 < k → (∃ m : ℤ, k ^ 2 = m + 1 / 2) →
    ∀ r₁ : ℝ, 0 < r₁ → ∃ ρ₀ r₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r₁ ∧ 0 < r₀ ∧ r₀ ≤ r₁ ∧
      ∀ δ : ℝ, 0 < δ → ∃ q q' : R3 → ℝ, KClass a M q ∧ KClass a M q' ∧ q ≠ q' ∧
        KDataClose k ρ₀ r₀ δ q q'

theorem kerrNonVacuousK : KerrNonVacuousK := by
  intro a ha ha2 M hM k hk hk2 r₁ hr₁
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeK_le ha ha2
  obtain ⟨φ, hφ, hφ0⟩ := exists_kClass_ne_zero a M ha ha2 hM
  have hCW := CW_nonneg
  have hck := ck_pos k
  have hχ0 : 0 ≤ chiSizeK a := wSize2_nonneg _
  have hL : 0 ≤ ck k * (16 * CW * |M|) := by positivity
  obtain ⟨K1, hK1d⟩ : ∃ K1, K1 = 64 * (ck k * (16 * CW * |M|)) * chiSizeK a * Cd ^ 2 := ⟨_, rfl⟩
  obtain ⟨K2, hK2d⟩ : ∃ K2, K2 = 16 * (ck k * (16 * CW * |M|)) * Cd ^ 3 := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by rw [hK1d]; positivity
  have hK2 : 0 ≤ K2 := by rw [hK2d]; positivity
  obtain ⟨ρ₀, hρd⟩ : ∃ ρ₀, ρ₀ = min r₁ (min 1 (min (1 / (K1 + 1)) (r₁ / (K2 + 1)))) := ⟨_, rfl⟩
  have hρr : ρ₀ ≤ r₁ := hρd ▸ min_le_left _ _
  have hρ1 : ρ₀ ≤ 1 := hρd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ₀ ≤ 1 / (K1 + 1) :=
    hρd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 : ρ₀ ≤ r₁ / (K2 + 1) :=
    hρd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ0 : 0 < ρ₀ := by rw [hρd]; positivity
  -- the smallness condition and the radius, at `t = 1`
  have hsm : ck k * (16 * CW * |M|) * chiSizeK a * (Cd * ρ₀) ^ 2 ≤ 1 / 64 := by
    have h1 : K1 * ρ₀ ≤ 1 := by
      calc K1 * ρ₀ ≤ K1 * (1 / (K1 + 1)) := by gcongr
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have h2 : ρ₀ ^ 2 ≤ ρ₀ := by nlinarith
    have e : ck k * (16 * CW * |M|) * chiSizeK a * (Cd * ρ₀) ^ 2 = K1 * ρ₀ ^ 2 / 64 := by
      rw [hK1d]; ring
    rw [e]
    have : K1 * ρ₀ ^ 2 ≤ K1 * ρ₀ := mul_le_mul_of_nonneg_left h2 hK1
    linarith
  obtain ⟨B, hBd⟩ : ∃ B, B = K2 * ρ₀ ^ 3 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBd]; positivity
  have hBr : B ≤ r₁ := by
    have h3 : ρ₀ ^ 3 ≤ ρ₀ := by nlinarith [pow_le_one₀ hρ0.le hρ1 (n := 2)]
    calc B = K2 * ρ₀ ^ 3 := hBd
      _ ≤ K2 * ρ₀ := mul_le_mul_of_nonneg_left h3 hK2
      _ ≤ K2 * (r₁ / (K2 + 1)) := by gcongr
      _ ≤ r₁ := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨ρ₀, r₁, hρ0, hρr, hr₁, le_rfl, fun δ hδ => ?_⟩
  obtain ⟨t, htd⟩ : ∃ t, t = min 1 (δ / (7 * π * (B + 1))) := ⟨_, rfl⟩
  have ht1 : t ≤ 1 := htd ▸ min_le_left _ _
  have ht2 : t ≤ δ / (7 * π * (B + 1)) := htd ▸ min_le_right _ _
  have ht0 : 0 < t := by rw [htd]; have := Real.pi_pos; positivity
  have htB : t * B ≤ δ / (7 * π) := by
    have hπ := Real.pi_pos
    calc t * B ≤ δ / (7 * π * (B + 1)) * B := by gcongr
      _ = δ / (7 * π) * (B / (B + 1)) := by field_simp
      _ ≤ δ / (7 * π) * 1 := by
          gcongr; rw [div_le_one (by positivity)]; linarith
      _ = δ / (7 * π) := mul_one _
  have hqt : KClass a (|t| * M) (fun x => t * φ x) := kClass_const_mul hφ t
  refine ⟨fun _ => 0, fun x => t * φ x, kClass_zero a M,
    kClass_mono hqt (by positivity) (by rw [abs_of_pos ht0]; nlinarith), ?_, ?_⟩
  · intro h
    apply hφ0
    funext x
    have hx := congrFun h x
    have : t * φ x = 0 := hx.symm
    simpa [ht0.ne'] using this
  · intro v hv hvρ
    obtain ⟨d, rfl, hr, hχ, hV, hqn⟩ := exists_kFwdData ha ha2 hqt hk hk2 hv.1
    have hm := hCd v ρ₀ hv.1 hvρ
    have hm0 : 0 ≤ dataSizeK a v :=
      Finset.sum_nonneg fun _ _ => add_nonneg (wSize2_nonneg _) (wSize2_nonneg _)
    have hΛ : 16 * CW * |(|t| * M)| = t * (16 * CW * |M|) := by
      rw [abs_mul, abs_abs, abs_of_pos ht0]; ring
    rw [hΛ] at hqn
    have hsmall : ck d.k * (t * (16 * CW * |M|)) * chiSizeK a * dataSizeK a v ^ 2 ≤ 1 / 64 := by
      calc ck d.k * (t * (16 * CW * |M|)) * chiSizeK a * dataSizeK a v ^ 2
          ≤ ck d.k * (1 * (16 * CW * |M|)) * chiSizeK a * (Cd * ρ₀) ^ 2 := by
            gcongr
        _ ≤ 1 / 64 := by rw [one_mul]; exact hsm
    have hrad : 16 * ck d.k * (t * (16 * CW * |M|)) * dataSizeK a v ^ 3 ≤ t * B := by
      rw [hBd, hK2d]
      have : 16 * ck d.k * (t * (16 * CW * |M|)) * dataSizeK a v ^ 3 =
          t * (16 * (ck d.k * (16 * CW * |M|)) * dataSizeK a v ^ 3) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ ht0.le
      calc 16 * (ck d.k * (16 * CW * |M|)) * dataSizeK a v ^ 3
          ≤ 16 * (ck d.k * (16 * CW * |M|)) * (Cd * ρ₀) ^ 3 := by gcongr
        _ = 16 * (ck d.k * (16 * CW * |M|)) * Cd ^ 3 * ρ₀ ^ 3 := by ring
    have hr0 : 16 * ck d.k * (t * (16 * CW * |M|)) * dataSizeK a v ^ 3 ≤ r₁ :=
      hrad.trans ((mul_le_of_le_one_left hB0 ht1).trans hBr)
    obtain ⟨w, hw, hsol⟩ := exists_isSmallSolK_wfunK_of_rep ha hr hv hχ hV hqn hsmall hr0
    refine ⟨v, v + wfunK w, isSmallSolK_zero hr₁.le hv, hsol, ?_⟩
    have e : (fun x => v x - (v + wfunK w) x) = fun y l => -wfunK w y l := by
      funext x l
      change v x l - (v x l + wfunK w x l) = -wfunK w x l
      ring
    rw [e]
    refine (tanCurlSq_neg_wfunK_le w).trans ?_
    have hw' : ‖w‖ ≤ δ / (7 * π) := hw.trans (hrad.trans htB)
    have hπ := Real.pi_pos
    have hwn : 0 ≤ ‖w‖ := norm_nonneg _
    have h7 : 7 * π * ‖w‖ ≤ δ := by
      have := mul_le_mul_of_nonneg_left hw' (by positivity : (0 : ℝ) ≤ 7 * π)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    nlinarith [mul_nonneg hπ.le hwn]

end MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
