/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellUnique3D
public import MathlibExt.Analysis.Scattering.KerrMaxwellPhase3D
public import MathlibExt.Analysis.Scattering.QuadGradPolar3D

/-!
# Lemma E_K and Lemma P_K (rung R3b of the Kerr-Maxwell line)

* `norm_sub_le_of_isSmallSolK`: on `Q`, a small solution is within `r₀` of its datum (sup norm),
  by the series lemma.
* `exists_sharp_size`: below a radius, every small solution for a datum of `C⁴` size `ρ` is
  within `C₃ ρ³` of the datum (R1's solution with `r₀ = O(ρ³)`, plus uniqueness).
* **Lemma E_K** (`lemmaEK`): `|∫_Q q(|u|²u − |v|²v)·v₀| ≤ E₃ ρ⁵ sup|v₀|`.
* **Lemma P_K** (`lemmaPK`): from R0's data hypothesis, the 64-phase average and Lemma G_K,
  `ε³ |IK q − IK q′| ≤ δ √‖E₀‖²_{L²(∂Q)} + 2 E₃ (ε m)⁵ sup|E₀|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped ComplexConjugate

namespace MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-! ### Pointwise size of a small solution -/

/-- A `W²,𝒫`-small field with `ν×w = 0` is small pointwise on `Q`: `Σⱼ |wⱼ(x)| ≤ r`. -/
theorem sum_norm_le_of_w2PNormLe {w : VF} {r : ℝ} (hw : ContinuousOn w cubeQc)
    (hwt : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → w x j = 0)
    (hW : W2PNormLe w r) {x : R3} (hx : x ∈ cubeQ) : ∑ j, ‖w x j‖ ≤ r := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hW.2
  have hs := summable_norm_pecCoeff hW.1 j
  rw [eq_serF_pecCoeff hw hwt j hs hx, serF]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · exact hs.congr fun n => by rw [norm_smul, norm_ex, one_mul, norm_neg]
  · refine (hs.congr fun n => by rw [norm_smul, norm_ex, one_mul, norm_neg]).tsum_le_tsum
      (fun n => ?_) (hW.1 j)
    rw [norm_smul, norm_ex, one_mul, norm_neg]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))

lemma norm_le_sum_norm (z : Fin 3 → ℂ) : ‖z‖ ≤ ∑ j, ‖z j‖ :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun j =>
    Finset.single_le_sum (f := fun j => ‖z j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

/-- On `Q`, a small solution is within `r₀` of its datum. -/
theorem norm_sub_le_of_isSmallSolK {q : R3 → ℝ} {k r₀ : ℝ} {v u : VF} (hv : IsMaxData k v)
    (hu : IsSmallSolK q k r₀ v u) {x : R3} (hx : x ∈ cubeQ) : ‖u x - v x‖ ≤ r₀ := by
  have hvC : ContinuousOn v cubeQc := hv.1.continuous.continuousOn
  refine (norm_le_sum_norm _).trans ?_
  exact sum_norm_le_of_w2PNormLe (w := fun x => u x - v x) (hu.1.continuousOn.sub hvC)
    (fun x hx i hi j hj => by simp [hu.2.2.1 x hx i hi j hj]) hu.2.2.2 hx

lemma isSmallSolK_mono {q : R3 → ℝ} {k r₀ r₀' : ℝ} {v u : VF} (hu : IsSmallSolK q k r₀ v u)
    (hr : r₀ ≤ r₀') : IsSmallSolK q k r₀' v u :=
  ⟨hu.1, hu.2.1, hu.2.2.1, w2PNormLe_mono hu.2.2.2 hr⟩

/-- **Sharp size.** Below a radius `r₁`, every small solution for a datum with
`‖v‖_{C⁴(Q̄)} ≤ ρ` is within `C₃ ρ³` of `v` on `Q`. -/
theorem exists_sharp_size {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ C₃ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ 0 ≤ C₃ ∧ ∀ ρ r₀ : ℝ, 0 ≤ ρ → 0 ≤ r₀ → ρ ≤ r₁ → r₀ ≤ r₁ →
      ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∀ u : VF, IsSmallSolK q k r₀ v u → ∀ x ∈ cubeQ, ‖u x - v x‖ ≤ C₃ * ρ ^ 3 := by
  obtain ⟨r₁u, hr₁u, hU⟩ := isSmallSolK_unique ha ha2 M hk hk2
  obtain ⟨Cd, hCd0, hC⟩ := exists_isSmallSolK_C4_radius ha ha2 M hk hk2
  set L := ck k * (16 * CW * |M|) with hLdef
  have hL : 0 ≤ L := by have := CW_nonneg; have := ck_pos k; positivity
  set cχ := chiSizeK a
  have hχ0 : 0 ≤ cχ := wSize2_nonneg _
  set C₃ := 16 * L * Cd ^ 3 with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  set A := 8 * (L * cχ + 1) * (Cd + 1) with hA
  have hA1 : 1 ≤ A := by
    have : 1 ≤ (L * cχ + 1) * (Cd + 1) := one_le_mul_of_one_le_of_one_le
      (by have := mul_nonneg hL hχ0; linarith) (by linarith)
    linarith
  set r₁ := min (min 1 r₁u) (min (1 / A) (r₁u / (C₃ + 1)))
  have h1 : r₁ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : r₁ ≤ r₁u := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : r₁ ≤ 1 / A := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : r₁ ≤ r₁u / (C₃ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hr₁ : 0 < r₁ := by
    have : 0 < A := by linarith
    positivity
  refine ⟨r₁, C₃, hr₁, h1, hC₃0, fun ρ r₀ hρ hr hρ₁ hr₀₁ q hq v hv hvρ u hu x hx => ?_⟩
  have hsm : L * cχ * (Cd * ρ) ^ 2 ≤ 1 / 64 := by
    have hA0 : 0 < A := by linarith
    have hb : (Cd + 1) * ρ * (8 * (L * cχ + 1)) ≤ 1 := by
      have : ρ * A ≤ 1 := by
        calc ρ * A ≤ 1 / A * A := by gcongr; exact hρ₁.trans h3
          _ = 1 := by field_simp
      calc (Cd + 1) * ρ * (8 * (L * cχ + 1)) = ρ * A := by rw [hA]; ring
        _ ≤ 1 := this
    have hc : Cd * ρ ≤ (Cd + 1) * ρ := by nlinarith
    have hd : 0 ≤ Cd * ρ := by positivity
    have he : (Cd * ρ * (8 * (L * cχ + 1))) ^ 2 ≤ 1 := by
      have : Cd * ρ * (8 * (L * cχ + 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 8 * (L * cχ + 1))
        linarith
      have h0 : 0 ≤ Cd * ρ * (8 * (L * cχ + 1)) := by positivity
      nlinarith
    have hLc : 0 ≤ L * cχ := mul_nonneg hL hχ0
    have : L * cχ * (Cd * ρ) ^ 2 * (64 * (L * cχ + 1) ^ 2) ≤ (L * cχ + 1) ^ 2 * 1 := by
      have e : L * cχ * (Cd * ρ) ^ 2 * (64 * (L * cχ + 1) ^ 2) =
          L * cχ * (Cd * ρ * (8 * (L * cχ + 1))) ^ 2 := by ring
      rw [e]
      calc L * cχ * (Cd * ρ * (8 * (L * cχ + 1))) ^ 2 ≤ L * cχ * 1 := by gcongr
        _ ≤ (L * cχ + 1) ^ 2 * 1 := by nlinarith
    have hpos : 0 < 64 * (L * cχ + 1) ^ 2 := by positivity
    have := (le_div_iff₀ hpos).2 this
    calc L * cχ * (Cd * ρ) ^ 2 ≤ (L * cχ + 1) ^ 2 * 1 / (64 * (L * cχ + 1) ^ 2) := this
      _ = 1 / 64 := by field_simp
  obtain ⟨u₀, hu₀⟩ := hC ρ hρ hsm q hq v hv hvρ
  have hsize : 16 * ck k * (16 * CW * |M|) * (Cd * ρ) ^ 3 = C₃ * ρ ^ 3 := by
    rw [hC₃, hLdef]; ring
  rw [hsize] at hu₀
  have hρ1 : ρ ≤ 1 := hρ₁.trans h1
  have hρ3 : ρ ^ 3 ≤ ρ := by nlinarith [pow_le_one₀ hρ hρ1 (n := 2)]
  have hR : C₃ * ρ ^ 3 ≤ r₁u := by
    calc C₃ * ρ ^ 3 ≤ (C₃ + 1) * ρ := by nlinarith
      _ ≤ (C₃ + 1) * (r₁u / (C₃ + 1)) := by gcongr; exact hρ₁.trans h4
      _ = r₁u := by field_simp
  set R := max r₀ (C₃ * ρ ^ 3)
  have hRle : R ≤ r₁u := max_le (hr₀₁.trans h2) hR
  have heq := hU ρ R hρ (le_max_of_le_left hr) (hρ₁.trans h2) hRle q hq v hv hvρ u u₀
    (isSmallSolK_mono hu (le_max_left _ _)) (isSmallSolK_mono hu₀ (le_max_right _ _))
  rw [heq (cubeQ_subset_cubeQc hx)]
  exact norm_sub_le_of_isSmallSolK hv hu₀ hx

/-! ### Lemma E_K -/

lemma nsq_le (z : Fin 3 → ℂ) : nsq z ≤ 3 * ‖z‖ ^ 2 := by
  unfold nsq
  calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : Fin 3, ‖z‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
    _ = 3 * ‖z‖ ^ 2 := by simp

lemma abs_nsq_sub_le (a b : Fin 3 → ℂ) {s : ℝ} (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) :
    |nsq a - nsq b| ≤ 6 * s * ‖a - b‖ := by
  unfold nsq
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |‖a i‖ ^ 2 - ‖b i‖ ^ 2| ≤ ∑ _i : Fin 3, 2 * s * ‖a - b‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hai := (norm_le_pi_norm a i).trans ha
        have hbi := (norm_le_pi_norm b i).trans hb
        have hd : |‖a i‖ - ‖b i‖| ≤ ‖a - b‖ :=
          (abs_norm_sub_norm_le _ _).trans (by simpa using norm_le_pi_norm (a - b) i)
        rw [show ‖a i‖ ^ 2 - ‖b i‖ ^ 2 = (‖a i‖ + ‖b i‖) * (‖a i‖ - ‖b i‖) by ring, abs_mul,
          abs_of_nonneg (by positivity)]
        have : ‖a i‖ + ‖b i‖ ≤ 2 * s := by linarith
        exact mul_le_mul this hd (abs_nonneg _) (by linarith [norm_nonneg (a i)])
    _ = 6 * s * ‖a - b‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- `‖|a|²a − |b|²b‖ ≤ 9 s² ‖a − b‖` in the sup norm of `ℂ³`. -/
lemma norm_cub_sub_le (a b : Fin 3 → ℂ) {s : ℝ} (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) :
    ‖((nsq a : ℝ) : ℂ) • a - ((nsq b : ℝ) : ℂ) • b‖ ≤ 9 * s ^ 2 * ‖a - b‖ := by
  have hs : 0 ≤ s := (norm_nonneg _).trans ha
  have e : ((nsq a : ℝ) : ℂ) • a - ((nsq b : ℝ) : ℂ) • b =
      ((nsq a : ℝ) : ℂ) • (a - b) + ((nsq a - nsq b : ℝ) : ℂ) • b := by
    rw [smul_sub]; push_cast; rw [sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  have h1 : nsq a ≤ 3 * s ^ 2 := (nsq_le a).trans (by gcongr)
  have h2 := abs_nsq_sub_le a b ha hb
  calc nsq a * ‖a - b‖ + |nsq a - nsq b| * ‖b‖ ≤ 3 * s ^ 2 * ‖a - b‖ + 6 * s * ‖a - b‖ * s := by
        gcongr
    _ = 9 * s ^ 2 * ‖a - b‖ := by ring

lemma norm_dotC_le (a b : Fin 3 → ℂ) : ‖dotC a b‖ ≤ 3 * ‖a‖ * ‖b‖ := by
  unfold dotC
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖a i * b i‖ ≤ ∑ _i : Fin 3, ‖a‖ * ‖b‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b i)
          (norm_nonneg _) (norm_nonneg _)
    _ = 3 * ‖a‖ * ‖b‖ := by simp; ring

/-- `|q| ≤ 16 C_W |M|` for `q ∈ 𝒦(a, M)`. -/
lemma abs_le_of_kClass {a M : ℝ} (ha : 0 < a) {q : R3 → ℝ} (hq : KClass a M q) (x : R3) :
    |q x| ≤ 16 * CW * |M| := by
  obtain ⟨b, hrep, hb⟩ := exists_wienerRepW2 ha hq.1 hq.2.1
  have hC : 0 ≤ 16 * CW * |M| := by have := CW_nonneg; positivity
  by_cases hx : x ∈ boxB
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hrep x hx]
    refine (norm_serF_le _ x).trans ?_
    refine le_trans ?_ (hb.trans (wSize2_le_of_kClass hq))
    rw [L1.norm_eq, L1.norm_eq]
    refine (L1.summable _).tsum_le_tsum (fun n => ?_) (L1.summable _)
    rw [norm_uw2_apply]
    exact div_le_self (norm_nonneg _) (one_le_wt2 n)
  · have hK : x ∉ cubeK a := fun h => hx (cubeK_subset_boxB ha.le h)
    rw [image_eq_zero_of_notMem_tsupport fun h => hK (hq.2.1 h), abs_zero]
    exact hC

/-- **Lemma E_K (third-order expansion).** Below a radius `r₁`, for `q ∈ 𝒦(a, M)`, a datum `v`
with `‖v‖_{C⁴(Q̄)} ≤ ρ`, a small solution `u` and any `v₀` with `|v₀| ≤ S₀` on `Q`,
`|∫_Q q(|u|²u − |v|²v)·v₀| ≤ E₃ ρ⁵ S₀`. -/
theorem lemmaEK {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ E₃ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ 0 ≤ E₃ ∧ ∀ ρ r₀ : ℝ, 0 ≤ ρ → 0 ≤ r₀ → ρ ≤ r₁ → r₀ ≤ r₁ →
      ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∀ u : VF, IsSmallSolK q k r₀ v u → ∀ (v₀ : VF) (S₀ : ℝ), (∀ x ∈ cubeQ, ‖v₀ x‖ ≤ S₀) →
          ‖∫ x in cubeQ, dotC (((q x * nsq (u x) : ℝ) : ℂ) • u x -
            ((q x * nsq (v x) : ℝ) : ℂ) • v x) (v₀ x)‖ ≤ E₃ * ρ ^ 5 * S₀ := by
  obtain ⟨r₁, C₃, hr₁, hr₁1, hC₃, hS⟩ := exists_sharp_size ha ha2 M hk hk2
  set Λ := 16 * CW * |M|
  have hΛ : 0 ≤ Λ := by have := CW_nonneg; positivity
  set V := volume.real cubeQ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨r₁, 27 * Λ * (1 + C₃) ^ 2 * C₃ * V, hr₁, hr₁1,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ) (sq_nonneg _)) hC₃) hV,
    fun ρ r₀ hρ hr hρ₁ hr₀₁ q hq v hv hvρ u hu v₀ S₀ hv₀ => ?_⟩
  have hρ1 : ρ ≤ 1 := hρ₁.trans hr₁1
  have hpt : ∀ x ∈ cubeQ, ‖dotC (((q x * nsq (u x) : ℝ) : ℂ) • u x -
      ((q x * nsq (v x) : ℝ) : ℂ) • v x) (v₀ x)‖ ≤ 27 * Λ * (1 + C₃) ^ 2 * C₃ * ρ ^ 5 * S₀ := by
    intro x hx
    have hS0 : 0 ≤ S₀ := (norm_nonneg _).trans (hv₀ x hx)
    have hw := hS ρ r₀ hρ hr hρ₁ hr₀₁ q hq v hv hvρ u hu x hx
    have hvx : ‖v x‖ ≤ ρ := by
      have := hvρ x (cubeQ_subset_cubeQc hx) 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero] at this
    have hρ3 : C₃ * ρ ^ 3 ≤ C₃ * ρ := by
      gcongr; nlinarith [pow_le_one₀ hρ hρ1 (n := 2)]
    have hux : ‖u x‖ ≤ (1 + C₃) * ρ := by
      have : ‖u x‖ ≤ ‖v x‖ + ‖u x - v x‖ := by
        simpa using norm_add_le (v x) (u x - v x)
      nlinarith
    have hvx' : ‖v x‖ ≤ (1 + C₃) * ρ := by nlinarith
    have e : ((q x * nsq (u x) : ℝ) : ℂ) • u x - ((q x * nsq (v x) : ℝ) : ℂ) • v x =
        (q x : ℂ) • (((nsq (u x) : ℝ) : ℂ) • u x - ((nsq (v x) : ℝ) : ℂ) • v x) := by
      rw [smul_sub, smul_smul, smul_smul]; push_cast; rfl
    rw [e]
    refine (norm_dotC_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hc := norm_cub_sub_le (u x) (v x) hux hvx'
    have hq' := abs_le_of_kClass ha hq x
    calc 3 * (|q x| * ‖((nsq (u x) : ℝ) : ℂ) • u x - ((nsq (v x) : ℝ) : ℂ) • v x‖) * ‖v₀ x‖
        ≤ 3 * (Λ * (9 * ((1 + C₃) * ρ) ^ 2 * (C₃ * ρ ^ 3))) * S₀ := by
          gcongr
          · exact hc.trans (by gcongr)
          · exact hv₀ x hx
      _ = 27 * Λ * (1 + C₃) ^ 2 * C₃ * ρ ^ 5 * S₀ := by ring
  refine (norm_setIntegral_le_of_norm_le_const volume_cubeQ_lt_top hpt).trans (le_of_eq ?_)
  ring

/-! ### Phase combinations of data -/

lemma curlG_smul (c : ℂ) {E : VF} (hE : ContDiff ℝ 1 E) (y : R3) :
    curlG (c • E) y = c • curlG E y := by
  have hd : ∀ j, DifferentiableAt ℝ (fun y => E y j) y := fun j =>
    ((contDiff_comp_apply hE j).differentiable one_ne_zero) y
  have e : ∀ j, (fun y => (c • E) y j) = fun y => c * E y j := fun j => rfl
  simp only [curlG, e, pdC_const_mul c (hd _)]
  ext p
  fin_cases p <;> simp <;> ring

theorem isMaxData_smul {k : ℝ} (c : ℂ) {E : VF} (h : IsMaxData k E) : IsMaxData k (c • E) := by
  refine ⟨contDiff_const.smul h.1, fun y => ?_⟩
  have h1 : curlG (c • E) = c • curlG E := funext (curlG_smul c (h.1.of_le (by norm_num)))
  rw [h1, curlG_smul c (contDiff_curlG (n := 1) (h.1.of_le (by norm_num))) y, h.2 y]
  simp only [Pi.smul_apply]
  rw [smul_comm]

theorem isMaxData_add {k : ℝ} {E F : VF} (hE : IsMaxData k E) (hF : IsMaxData k F) :
    IsMaxData k (E + F) := by
  refine ⟨hE.1.add hF.1, fun y => ?_⟩
  rw [curlG_curlG_add (hE.1.of_le (by norm_num)) (hF.1.of_le (by norm_num)), hE.2 y, hF.2 y]
  simp only [Pi.add_apply, smul_add]

lemma c4LeV_add {E F : VF} (hE : ContDiff ℝ 4 E) (hF : ContDiff ℝ 4 F) {r s : ℝ}
    (h1 : C4LeV E r) (h2 : C4LeV F s) : C4LeV (E + F) (r + s) := fun x hx n hn => by
  rw [iteratedFDeriv_add_apply (hE.of_le (by exact_mod_cast hn)).contDiffAt
    (hF.of_le (by exact_mod_cast hn)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (h1 x hx n hn) (h2 x hx n hn))

lemma c4LeV_smul {E : VF} (hE : ContDiff ℝ 4 E) {r : ℝ} (c : ℂ) (h : C4LeV E r) :
    C4LeV (c • E) (‖c‖ * r) := fun x hx n hn => by
  rw [iteratedFDeriv_const_smul_apply (hE.of_le (by exact_mod_cast hn)).contDiffAt, norm_smul]
  exact mul_le_mul_of_nonneg_left (h x hx n hn) (norm_nonneg _)

lemma norm_phI (m : Fin 4) : ‖phI m‖ = 1 := by
  rw [phI, norm_pow, Complex.norm_I, one_pow]

lemma norm_wTh (θ : Fin 4 × Fin 4 × Fin 4) : ‖wTh θ‖ = 1 := by
  rw [wTh, norm_mul, norm_mul, norm_star, norm_star, norm_phI, norm_phI, norm_phI]; ring

/-- The datum `ε v_θ = ε(i^{θa} Ea + i^{θb} Eb + i^{θc} Ec)`. -/
def dTh (ε : ℝ) (Ea Eb Ec : VF) (θ : Fin 4 × Fin 4 × Fin 4) : VF :=
  ((ε : ℂ) * phI θ.1) • Ea + ((ε : ℂ) * phI θ.2.1) • Eb + ((ε : ℂ) * phI θ.2.2) • Ec

lemma dTh_apply (ε : ℝ) (Ea Eb Ec : VF) (θ : Fin 4 × Fin 4 × Fin 4) (x : R3) :
    dTh ε Ea Eb Ec θ x = (ε : ℂ) • vTh (Ea x) (Eb x) (Ec x) θ := by
  funext i
  simp only [dTh, vTh, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem isMaxData_dTh {k ε : ℝ} {Ea Eb Ec : VF} (ha : IsMaxData k Ea) (hb : IsMaxData k Eb)
    (hc : IsMaxData k Ec) (θ : Fin 4 × Fin 4 × Fin 4) : IsMaxData k (dTh ε Ea Eb Ec θ) :=
  isMaxData_add (isMaxData_add (isMaxData_smul _ ha) (isMaxData_smul _ hb)) (isMaxData_smul _ hc)

theorem c4LeV_dTh {k ε m : ℝ} (hε : 0 ≤ ε) {Ea Eb Ec : VF} (ha : IsMaxData k Ea)
    (hb : IsMaxData k Eb) (hc : IsMaxData k Ec) (ha' : C4LeV Ea m) (hb' : C4LeV Eb m)
    (hc' : C4LeV Ec m) (θ : Fin 4 × Fin 4 × Fin 4) : C4LeV (dTh ε Ea Eb Ec θ) (3 * ε * m) := by
  have hn : ∀ t : Fin 4, ‖(ε : ℂ) * phI t‖ = ε := fun t => by
    rw [norm_mul, norm_phI, mul_one, Complex.norm_real, Real.norm_of_nonneg hε]
  set ca : ℂ := (ε : ℂ) * phI θ.1
  set cb : ℂ := (ε : ℂ) * phI θ.2.1
  set cc : ℂ := (ε : ℂ) * phI θ.2.2
  have hA : ContDiff ℝ 4 (ca • Ea) := contDiff_const.smul ha.1
  have hB : ContDiff ℝ 4 (cb • Eb) := contDiff_const.smul hb.1
  have hC : ContDiff ℝ 4 (cc • Ec) := contDiff_const.smul hc.1
  have h1 : C4LeV (ca • Ea) (ε * m) := by simpa only [ca, hn] using c4LeV_smul ha.1 ca ha'
  have h2 : C4LeV (cb • Eb) (ε * m) := by simpa only [cb, hn] using c4LeV_smul hb.1 cb hb'
  have h3 : C4LeV (cc • Ec) (ε * m) := by simpa only [cc, hn] using c4LeV_smul hc.1 cc hc'
  have h := c4LeV_add (hA.add hB) hC (c4LeV_add hA hB h1 h2) h3
  intro x hx n hn'
  exact (h x hx n hn').trans (le_of_eq (by ring))

/-- `|εw|²(εw)·E0 = ε³ |w|²(w·E0)`, with the coefficient `q`. -/
lemma dotC_cub_smul (r ε : ℝ) (w E0 : Fin 3 → ℂ) :
    dotC (((r * nsq ((ε : ℂ) • w) : ℝ) : ℂ) • ((ε : ℂ) • w)) E0 =
      (ε : ℂ) ^ 3 * ((r : ℂ) * cubK w E0) := by
  have hn : nsq ((ε : ℂ) • w) = ε ^ 2 * nsq w := by
    simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, Finset.mul_sum]
  rw [hn]
  simp only [cubK, dotC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Continuity and integrability of the Kerr terms -/

lemma continuous_nsq : Continuous nsq := by unfold nsq; fun_prop

lemma continuous_dotC : Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => dotC p.1 p.2 := by
  unfold dotC; fun_prop

lemma continuousOn_kerrT {q : R3 → ℝ} (hq : Continuous q) {f g : VF}
    (hf : ContinuousOn f cubeQc) (hg : ContinuousOn g cubeQc) :
    ContinuousOn (fun x => dotC (((q x * nsq (f x) : ℝ) : ℂ) • f x) (g x)) cubeQc := by
  have h1 : ContinuousOn (fun x => ((q x * nsq (f x) : ℝ) : ℂ)) cubeQc :=
    Complex.continuous_ofReal.comp_continuousOn (hq.continuousOn.mul
      (continuous_nsq.comp_continuousOn hf))
  exact continuous_dotC.comp_continuousOn ((h1.smul hf).prodMk hg)

lemma integrableOn_kerrT {q : R3 → ℝ} (hq : Continuous q) {f g : VF}
    (hf : ContinuousOn f cubeQc) (hg : ContinuousOn g cubeQc) :
    IntegrableOn (fun x => dotC (((q x * nsq (f x) : ℝ) : ℂ) • f x) (g x)) cubeQ :=
  ((continuousOn_kerrT hq hf hg).integrableOn_compact isCompact_cubeQc).mono_set
    cubeQ_subset_cubeQc

lemma dotC_sub_left (a b c : Fin 3 → ℂ) : dotC (a - b) c = dotC a c - dotC b c := by
  simp only [dotC, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-! ### The boundary size of a datum -/

/-- The area of a face. -/
def faceA : ℝ := volume.real (Icc (0 : Fin 2 → ℝ) (fun _ => π))

lemma faceA_nonneg : 0 ≤ faceA := measureReal_nonneg

lemma tanSqV_le {E0 : VF} {B : ℝ} (h : ∀ x ∈ cubeQc, ‖E0 x‖ ≤ B) :
    tanSqV E0 ≤ 12 * (B ^ 2 * faceA) := by
  have hface : ∀ i : Fin 3, ∀ j : Fin 3, ∀ c ∈ Icc (0 : ℝ) π,
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖E0 (Fin.insertNth i c y) j‖ ^ 2 ≤
        B ^ 2 * faceA := by
    intro i j c hc
    refine (Real.le_norm_self _).trans ?_
    refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun y hy => ?_
    have hx := h _ (insertNth_mem_cubeQc i hc hy)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ j).trans hx) 2
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have hπ : π ∈ Icc 0 π := ⟨Real.pi_pos.le, le_rfl⟩
  unfold tanSqV
  calc ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖E0 (Fin.insertNth i 0 y) j‖ ^ 2) +
          ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖E0 (Fin.insertNth i π y) j‖ ^ 2)
      ≤ ∑ i : Fin 3, ∑ _j ∈ Finset.univ.erase i, 2 * (B ^ 2 * faceA) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          linarith [hface i j 0 h0, hface i j π hπ]
    _ = 12 * (B ^ 2 * faceA) := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num; ring

/-! ### Lemma P_K -/

lemma continuous_cubK : Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => cubK p.1 p.2 := by
  unfold cubK
  exact (Complex.continuous_ofReal.comp (continuous_nsq.comp continuous_fst)).mul continuous_dotC

lemma continuous_vTh {Ea Eb Ec : VF} (ha : Continuous Ea) (hb : Continuous Eb) (hc : Continuous Ec)
    (θ : Fin 4 × Fin 4 × Fin 4) : Continuous fun x => vTh (Ea x) (Eb x) (Ec x) θ :=
  continuous_pi fun i => by
    have h1 := (continuous_apply i).comp ha
    have h2 := (continuous_apply i).comp hb
    have h3 := (continuous_apply i).comp hc
    simp only [vTh]
    exact ((continuous_const.mul h1).add (continuous_const.mul h2)).add (continuous_const.mul h3)

lemma origin_mem_cubeQc : (0 : R3) ∈ cubeQc := fun _ _ => ⟨le_rfl, Real.pi_pos.le⟩

lemma nonneg_of_c4LeV {v : VF} {ρ : ℝ} (h : C4LeV v ρ) : 0 ≤ ρ :=
  (norm_nonneg _).trans (h 0 origin_mem_cubeQc 0 (by norm_num))

lemma norm_le_of_c4LeV {v : VF} {ρ : ℝ} (h : C4LeV v ρ) {x : R3} (hx : x ∈ cubeQc) :
    ‖v x‖ ≤ ρ := by
  simpa [norm_iteratedFDeriv_zero] using h x hx 0 (by norm_num)

/-- **Lemma P_K** (in the form R5 consumes, `KerrPKInput`). With R0's data hypothesis
`KDataClose` at level `δ = ε⁵`, data `Ea, Eb, Ec` of `C⁴` size `m` and a test datum `E0` of
`C⁴` size `B`, `|IK q − IK q′| ≤ ε² E (1 + (3m)⁵) B`. -/
theorem lemmaPK {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ E : ℝ, 0 ≤ E ∧
      ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
      ∀ δ : ℝ, 0 < δ → KDataClose k ρ₀ r₀ δ q q' →
      ∀ ε : ℝ, 0 < ε → ε ^ 5 = δ →
      ∀ Ea Eb Ec E0 : VF, IsMaxData k Ea → IsMaxData k Eb → IsMaxData k Ec → IsMaxData k E0 →
      ∀ m B : ℝ, C4LeV Ea m → C4LeV Eb m → C4LeV Ec m → C4LeV E0 B →
      3 * ε * m ≤ ρ₀ → 3 * ε * m ≤ ρ₁ →
      ‖IK q Ea Eb Ec E0 - IK q' Ea Eb Ec E0‖ ≤ ε ^ 2 * E * (1 + (3 * m) ^ 5) * B := by
  obtain ⟨r₁, E₃, hr₁, hr₁1, hE₃, hEK⟩ := lemmaEK ha ha2 M hk hk2
  have hfA := faceA_nonneg
  refine ⟨r₁, hr₁, r₁, hr₁, √(12 * faceA) + 2 * E₃, by positivity, ?_⟩
  intro ρ₀ r₀ hρ₀ hr₀ hρ₀₁ hr₀₁ q q' hq hq' δ hδ hD ε hε hεδ Ea Eb Ec E0 hEa hEb hEc hE0 m B
    hma hmb hmc hB h3 h3'
  have hm0 : 0 ≤ m := nonneg_of_c4LeV hma
  have hB0 : 0 ≤ B := nonneg_of_c4LeV hB
  have hE0B : ∀ x ∈ cubeQc, ‖E0 x‖ ≤ B := fun x hx => norm_le_of_c4LeV hB hx
  have hE0c : ContinuousOn E0 cubeQc := hE0.1.continuous.continuousOn
  set ρ := 3 * ε * m with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set J : (R3 → ℝ) → (Fin 4 × Fin 4 × Fin 4) → ℂ := fun p θ =>
    ∫ x in cubeQ, (p x : ℂ) * cubK (vTh (Ea x) (Eb x) (Ec x) θ) (E0 x) with hJdef
  have hcont : ∀ p : R3 → ℝ, Continuous p → ∀ θ,
      Continuous fun x => (p x : ℂ) * cubK (vTh (Ea x) (Eb x) (Ec x) θ) (E0 x) :=
    fun p hp θ => (Complex.continuous_ofReal.comp hp).mul (continuous_cubK.comp
      ((continuous_vTh hEa.1.continuous hEb.1.continuous hEc.1.continuous θ).prodMk
        hE0.1.continuous))
  have hint : ∀ p : R3 → ℝ, Continuous p → ∀ θ, IntegrableOn
      (fun x => (p x : ℂ) * cubK (vTh (Ea x) (Eb x) (Ec x) θ) (E0 x)) cubeQ := fun p hp θ =>
    ((hcont p hp θ).continuousOn.integrableOn_compact isCompact_cubeQc).mono_set
      cubeQ_subset_cubeQc
  have hqc : Continuous q := hq.1.continuous
  have hqc' : Continuous q' := hq'.1.continuous
  have hsq : √(tanSqV E0) ≤ B * √(12 * faceA) := by
    calc √(tanSqV E0) ≤ √(12 * (B ^ 2 * faceA)) := Real.sqrt_le_sqrt (tanSqV_le hE0B)
      _ = B * √(12 * faceA) := by
          rw [show 12 * (B ^ 2 * faceA) = B ^ 2 * (12 * faceA) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB0]
  have hθ : ∀ θ, ‖J q θ - J q' θ‖ ≤ ε ^ 2 * (√(12 * faceA) + 2 * E₃) * (1 + (3 * m) ^ 5) * B := by
    intro θ
    set W := dTh ε Ea Eb Ec θ
    have hW : IsMaxData k W := isMaxData_dTh hEa hEb hEc θ
    have hWc : C4LeV W ρ := c4LeV_dTh hε.le hEa hEb hEc hma hmb hmc θ
    obtain ⟨u, u', hu, hu', hδ2⟩ := hD W hW (c4LeV_mono hWc h3)
    have hWo : ContinuousOn W cubeQc := hW.1.continuous.continuousOn
    have huo : ContinuousOn u cubeQc := hu.1.continuousOn
    have huo' : ContinuousOn u' cubeQc := hu'.1.continuousOn
    set T : (R3 → ℝ) → VF → ℂ := fun p f =>
      ∫ x in cubeQ, dotC (((p x * nsq (f x) : ℝ) : ℂ) • f x) (E0 x) with hTdef
    have hTsub : ∀ p p' : R3 → ℝ, Continuous p → Continuous p' → ∀ f f' : VF,
        ContinuousOn f cubeQc → ContinuousOn f' cubeQc →
        ∫ x in cubeQ, dotC (((p x * nsq (f x) : ℝ) : ℂ) • f x -
          ((p' x * nsq (f' x) : ℝ) : ℂ) • f' x) (E0 x) = T p f - T p' f' := by
      intro p p' hp hp' f f' hf hf'
      simp only [hTdef, dotC_sub_left]
      exact integral_sub (integrableOn_kerrT hp hf hE0c) (integrableOn_kerrT hp' hf' hE0c)
    have hJ : ∀ p : R3 → ℝ, (ε : ℂ) ^ 3 * J p θ = T p W := by
      intro p
      simp only [hJdef, hTdef, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [W, dTh_apply, dotC_cub_smul]
    have hA : ‖T q u - T q' u'‖ ≤ δ * √(tanSqV E0) := by
      rw [← hTsub q q' hqc hqc' u u' huo huo']
      refine (norm_greenK_data_le_of_maxData hu hu' hE0).trans ?_
      gcongr
      calc √(tanCurlSq fun x => u x - u' x) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt hδ2
        _ = δ := Real.sqrt_sq hδ.le
    have hE0Q : ∀ x ∈ cubeQ, ‖E0 x‖ ≤ B := fun x hx => hE0B x (cubeQ_subset_cubeQc hx)
    have hBq : ‖T q u - T q W‖ ≤ E₃ * ρ ^ 5 * B := by
      rw [← hTsub q q hqc hqc u W huo hWo]
      exact hEK ρ r₀ hρ0 hr₀.le h3' hr₀₁ q hq W hW hWc u hu E0 B hE0Q
    have hBq' : ‖T q' u' - T q' W‖ ≤ E₃ * ρ ^ 5 * B := by
      rw [← hTsub q' q' hqc' hqc' u' W huo' hWo]
      exact hEK ρ r₀ hρ0 hr₀.le h3' hr₀₁ q' hq' W hW hWc u' hu' E0 B hE0Q
    have hkey : (ε : ℂ) ^ 3 * (J q θ - J q' θ) =
        (T q u - T q' u') - (T q u - T q W) + (T q' u' - T q' W) := by
      rw [mul_sub, hJ, hJ]; ring
    have hn : ε ^ 3 * ‖J q θ - J q' θ‖ ≤ δ * √(tanSqV E0) + 2 * (E₃ * ρ ^ 5 * B) := by
      have := congrArg norm hkey
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le] at this
      rw [this]
      have h1 := norm_add_le (T q u - T q' u' - (T q u - T q W)) (T q' u' - T q' W)
      have h2 := norm_sub_le (T q u - T q' u') (T q u - T q W)
      linarith
    have hε3 : 0 < ε ^ 3 := by positivity
    have hX : 0 ≤ (3 * m) ^ 5 := by positivity
    have hS0 : 0 ≤ √(12 * faceA) := Real.sqrt_nonneg _
    rw [← hεδ] at hn
    have hρ5 : ρ ^ 5 = ε ^ 5 * (3 * m) ^ 5 := by rw [hρdef]; ring
    rw [hρ5] at hn
    have h2 : ε ^ 3 * ‖J q θ - J q' θ‖ ≤
        ε ^ 3 * (ε ^ 2 * ((√(12 * faceA) + 2 * E₃) * (1 + (3 * m) ^ 5) * B)) := by
      refine hn.trans ?_
      have : ε ^ 5 * √(tanSqV E0) ≤ ε ^ 5 * (B * √(12 * faceA)) := by gcongr
      have e : ε ^ 3 * (ε ^ 2 * ((√(12 * faceA) + 2 * E₃) * (1 + (3 * m) ^ 5) * B)) =
          ε ^ 5 * (B * √(12 * faceA)) + 2 * (E₃ * (ε ^ 5 * (3 * m) ^ 5) * B) +
            ε ^ 5 * B * (√(12 * faceA) * (3 * m) ^ 5 + 2 * E₃) := by ring
      rw [e]
      have : 0 ≤ ε ^ 5 * B * (√(12 * faceA) * (3 * m) ^ 5 + 2 * E₃) := by positivity
      linarith
    have := le_of_mul_le_mul_left h2 hε3
    linarith
  rw [← phase_avg_IK q Ea Eb Ec E0 (hint q hqc), ← phase_avg_IK q' Ea Eb Ec E0 (hint q' hqc'),
    ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  simp only [norm_mul, norm_wTh, one_mul]
  calc ‖(1 / 64 : ℂ)‖ * ∑ θ : Fin 4 × Fin 4 × Fin 4, ‖J q θ - J q' θ‖
      ≤ ‖(1 / 64 : ℂ)‖ * ∑ _θ : Fin 4 × Fin 4 × Fin 4,
          ε ^ 2 * (√(12 * faceA) + 2 * E₃) * (1 + (3 * m) ^ 5) * B := by
        gcongr with θ; exact hθ θ
    _ = ε ^ 2 * (√(12 * faceA) + 2 * E₃) * (1 + (3 * m) ^ 5) * B := by
        have h64 : ‖(1 / 64 : ℂ)‖ = 1 / 64 := by simp
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, h64]
        push_cast; ring

end MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
