/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellPolar3D

/-!
# Kerr Maxwell, increasing stability in `k`: forward constants fixed before `k`

Rung R1 of `kerr-k` (`diffraction-tomography/kerr-k/PLAN.md` §4). Theorem K's forward
constants depend on `k` only through `ck k = 8 + 3/k²` and the gap `|sqn n − k²| ≥ ½`. The gap
at `n = 0` forces `k² ≥ ½`, so `ck k ≤ 14` (`ck_le_fourteen`). All statements here take the gap
condition `KGap k` instead of `k² ∈ ℤ + ½` (which implies it, `kGap_of_halfInt`).

Each lemma here restates one of Theorem K's forward lemmas with
its constants chosen **before** `∀ k`:
* `exists_isSmallSolK_C4_radius_unif`, `exists_isSmallSolK_unif` (Prop. F_K for `C⁴` data);
* `isSmallSolK_unique_unif` (uniqueness of small solutions), `existsUnique_smallSolK_unif`;
* `exists_sharp_size_unif`, `lemmaEK_unif`, `lemmaPK_unif` (sharp size, Lemma E_K, Lemma P_K).
The proofs are those of Theorem K's files with `ck k` replaced by `14`; those files are not
changed.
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

/-- **The gap condition**: `k²` is at distance at least `½` from every `|n|²`, `n ∈ ℤ³`. It is
what Theorem K's forward problem uses; `k² ∈ ℤ + ½` is one way to get it (`kGap_of_halfInt`),
and so is, e.g., `k² ∈ [6.5, 7.5]` (7 is not a sum of three squares). -/
def KGap (k : ℝ) : Prop := ∀ n : Z3, 1 / 2 ≤ |sqn n - k ^ 2|

lemma kGap_of_halfInt {k : ℝ} (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) : KGap k :=
  half_le_abs_sqn_sub hk2

/-- The gap at `n = 0` forces `k² ≥ ½`. -/
lemma half_le_sq_of_kGap {k : ℝ} (hk2 : KGap k) : 1 / 2 ≤ k ^ 2 := by
  have h := hk2 0
  have e : sqn (0 : Z3) = 0 := by simp [sqn]
  rw [e, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg k)] at h
  exact h

/-- **`c_k ≤ 14`** under the gap condition. -/
lemma ck_le_fourteen {k : ℝ} (hk2 : KGap k) : ck k ≤ 14 := by
  have h := half_le_sq_of_kGap hk2
  have hk2' : 0 < k ^ 2 := by linarith
  unfold ck
  have : 3 / k ^ 2 ≤ 6 := by rw [div_le_iff₀ hk2']; linarith
  linarith

/-- `exists_kFwdData` under the gap condition. -/
theorem exists_kFwdData_gap {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {q : R3 → ℝ}
    (hq : KClass a M q) {k : ℝ} (hk : 0 < k) (hk2 : KGap k) {v : VF}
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
  refine ⟨⟨k, hk, hk2, cχ, WithLp.toLp 1 V, cq⟩, rfl, ?_, hχn, ?_, hqn.trans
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

/-- `exists_isSmallSolK_wiener` under the gap condition. -/
theorem exists_isSmallSolK_wiener_gap {a M : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {q : R3 → ℝ}
    (hq : KClass a M q) {k : ℝ} (hk : 0 < k) (hk2 : KGap k) {v : VF}
    (hv : IsMaxData k v) {r₀ : ℝ}
    (hsmall : ck k * (16 * CW * |M|) * chiSizeK a * dataSizeK a v ^ 2 ≤ 1 / 64)
    (hr₀ : 16 * ck k * (16 * CW * |M|) * dataSizeK a v ^ 3 ≤ r₀) :
    ∃ u, IsSmallSolK q k r₀ v u := by
  obtain ⟨d, rfl, hr, hχ, hV, hqn⟩ := exists_kFwdData_gap ha ha2 hq hk hk2 hv.1
  exact exists_isSmallSolK_of_rep ha hr hv hχ hV hqn hsmall hr₀

/-- **Prop. F_K for `C⁴` data, radius fixed before `k`.** -/
theorem exists_isSmallSolK_C4_radius_unif {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ k : ℝ, 0 < k → KGap k → ∀ ρ : ℝ, 0 ≤ ρ →
      14 * (16 * CW * |M|) * chiSizeK a * (Cd * ρ) ^ 2 ≤ 1 / 64 →
      ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∃ u, IsSmallSolK q k (16 * 14 * (16 * CW * |M|) * (Cd * ρ) ^ 3) v u := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeK_le ha ha2
  refine ⟨Cd, hCd0, fun k hk hk2 ρ hρ hsm q hq v hv hvρ => ?_⟩
  have hm := hCd v ρ hv.1 hvρ
  have hm0 : 0 ≤ dataSizeK a v :=
    Finset.sum_nonneg fun _ _ => add_nonneg (wSize2_nonneg _) (wSize2_nonneg _)
  have hΛ : 0 ≤ 16 * CW * |M| := by have := CW_nonneg; positivity
  have hck := ck_le_fourteen hk2
  have hck0 := (ck_pos k).le
  have hχ0 : 0 ≤ chiSizeK a := wSize2_nonneg _
  refine exists_isSmallSolK_wiener_gap ha ha2 hq hk hk2 hv ?_ ?_
  · calc ck k * (16 * CW * |M|) * chiSizeK a * dataSizeK a v ^ 2
        ≤ 14 * (16 * CW * |M|) * chiSizeK a * (Cd * ρ) ^ 2 := by gcongr
      _ ≤ 1 / 64 := hsm
  · calc 16 * ck k * (16 * CW * |M|) * dataSizeK a v ^ 3
        ≤ 16 * 14 * (16 * CW * |M|) * (Cd * ρ) ^ 3 := by gcongr

/-- **Prop. F_K for `C⁴` data, `ρ₁` fixed before `k`.** -/
theorem exists_isSmallSolK_unif {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ k : ℝ, 0 < k → KGap k →
      ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v →
      C4LeV v ρ₁ → ∃ u, IsSmallSolK q k r₀ v u := by
  obtain ⟨Cd, hCd0, hC⟩ := exists_isSmallSolK_C4_radius_unif ha ha2 M
  set L := 14 * (16 * CW * |M|) with hLdef
  have hL : 0 ≤ L := by have := CW_nonneg; positivity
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
  refine ⟨ρ₁, hρ0, fun k hk hk2 q hq v hv hvρ => ?_⟩
  have hsm : L * chiSizeK a * (Cd * ρ₁) ^ 2 ≤ 1 / 64 := by
    have h1 : K1 * ρ₁ ≤ 1 := by
      calc K1 * ρ₁ ≤ K1 * (1 / (K1 + 1)) := by gcongr
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have h2 : ρ₁ ^ 2 ≤ ρ₁ := by nlinarith
    have : L * chiSizeK a * (Cd * ρ₁) ^ 2 = K1 * ρ₁ ^ 2 / 64 := by ring
    rw [this]
    have : K1 * ρ₁ ^ 2 ≤ K1 * ρ₁ := mul_le_mul_of_nonneg_left h2 hK1
    linarith
  obtain ⟨u, hu⟩ := hC k hk hk2 ρ₁ hρ0.le hsm q hq v hv hvρ
  refine ⟨u, hu.1, hu.2.1, hu.2.2.1, w2PNormLe_mono hu.2.2.2 ?_⟩
  have h3 : ρ₁ ^ 3 ≤ ρ₁ := by nlinarith [pow_le_one₀ hρ0.le hρ1 (n := 2)]
  calc 16 * 14 * (16 * CW * |M|) * (Cd * ρ₁) ^ 3 = K2 * ρ₁ ^ 3 := by ring
    _ ≤ K2 * ρ₁ := mul_le_mul_of_nonneg_left h3 hK2
    _ ≤ K2 * (r₀ / (K2 + 1)) := by gcongr
    _ ≤ r₀ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-- The uniqueness radius with `c_k` replaced by `14`. -/
def uniqRadU (M Cd cχ : ℝ) : ℝ := 1 / (5 * (Cd + cχ + 1) * (14 * (16 * CW * |M|) * cχ + 1))

lemma uniqRadU_pos {M Cd cχ : ℝ} (hCd : 0 ≤ Cd) (hχ : 0 ≤ cχ) : 0 < uniqRadU M Cd cχ := by
  have := CW_nonneg
  unfold uniqRadU; positivity

lemma uniqRadU_le {k M Cd cχ : ℝ} (hk2 : KGap k)
    (hCd : 0 ≤ Cd) (hχ : 0 ≤ cχ) : uniqRadU M Cd cχ ≤ uniqRadK k M Cd cχ := by
  have := CW_nonneg
  have hck := ck_le_fourteen hk2
  have hck0 := (ck_pos k).le
  unfold uniqRadU uniqRadK
  gcongr

/-- **Uniqueness of small solutions, radius fixed before `k`.** -/
theorem isSmallSolK_unique_unif {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ k : ℝ, 0 < k → KGap k →
      ∀ ρ₀ r₀ : ℝ, 0 ≤ ρ₀ → 0 ≤ r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v → C4LeV v ρ₀ →
        ∀ u u' : VF, IsSmallSolK q k r₀ v u → IsSmallSolK q k r₀ v u' → EqOn u u' cubeQc := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeK_le ha ha2
  have hχ0 : 0 ≤ chiSizeK a := wSize2_nonneg _
  refine ⟨uniqRadU M Cd (chiSizeK a), uniqRadU_pos hCd0 hχ0,
    fun k hk hk2 ρ₀ r₀ _hρ hr hρ₁ hr₁ q hq v hv hvρ u u' hu hu' => ?_⟩
  have hle := uniqRadU_le (M := M) hk2 hCd0 hχ0
  obtain ⟨d, rfl, hrep, hχ, hV, hqn⟩ := exists_kFwdData_gap ha ha2 hq hk hk2 hv.1
  have hm0 : 0 ≤ dataSizeK a v :=
    Finset.sum_nonneg fun _ _ => add_nonneg (wSize2_nonneg _) (wSize2_nonneg _)
  exact eqOn_of_isSmallSolK_rep ha hrep hv hχ hV hqn
    (small_of_le_uniqRadK hCd0 hχ0 hr (hρ₁.trans hle) (hr₁.trans hle) hm0
      (hCd v ρ₀ hv.1 hvρ)) hu hu'

/-- **Existence and uniqueness, radii fixed before `k`.** -/
theorem existsUnique_smallSolK_unif {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ r₁ ∧
      ∀ k : ℝ, 0 < k → KGap k →
      
      ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v → C4LeV v ρ₁ →
        ∃ u, IsSmallSolK q k r₀ v u ∧ ∀ u', IsSmallSolK q k r₀ v u' → EqOn u u' cubeQc := by
  obtain ⟨r₁, hr₁, hU⟩ := isSmallSolK_unique_unif ha ha2 M
  refine ⟨r₁, hr₁, fun r₀ hr₀ hr₀₁ => ?_⟩
  obtain ⟨ρ, hρ, hE⟩ := exists_isSmallSolK_unif ha ha2 M hr₀
  refine ⟨min ρ r₁, lt_min hρ hr₁, min_le_right _ _, fun k hk hk2 q hq v hv hvρ => ?_⟩
  obtain ⟨u, hu⟩ := hE k hk hk2 q hq v hv (c4LeV_mono hvρ (min_le_left _ _))
  exact ⟨u, hu, fun u' hu' => hU k hk hk2 _ r₀ (lt_min hρ hr₁).le hr₀.le (min_le_right _ _)
    hr₀₁ q hq v hv hvρ u u' hu hu'⟩

/-- **Sharp size, radius and constant fixed before `k`.** -/
theorem exists_sharp_size_unif {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) :
    ∃ r₁ C₃ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ 0 ≤ C₃ ∧ ∀ k : ℝ, 0 < k → KGap k →
      ∀ ρ r₀ : ℝ, 0 ≤ ρ → 0 ≤ r₀ → ρ ≤ r₁ → r₀ ≤ r₁ →
      ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∀ u : VF, IsSmallSolK q k r₀ v u → ∀ x ∈ cubeQ, ‖u x - v x‖ ≤ C₃ * ρ ^ 3 := by
  obtain ⟨r₁u, hr₁u, hU⟩ := isSmallSolK_unique_unif ha ha2 M
  obtain ⟨Cd, hCd0, hC⟩ := exists_isSmallSolK_C4_radius_unif ha ha2 M
  set L := 14 * (16 * CW * |M|) with hLdef
  have hL : 0 ≤ L := by have := CW_nonneg; positivity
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
  refine ⟨r₁, C₃, hr₁, h1, hC₃0, fun k hk hk2 ρ r₀ hρ hr hρ₁ hr₀₁ q hq v hv hvρ u hu x hx => ?_⟩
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
  obtain ⟨u₀, hu₀⟩ := hC k hk hk2 ρ hρ hsm q hq v hv hvρ
  have hsize : 16 * 14 * (16 * CW * |M|) * (Cd * ρ) ^ 3 = C₃ * ρ ^ 3 := by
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
  have heq := hU k hk hk2 ρ R hρ (le_max_of_le_left hr) (hρ₁.trans h2) hRle q hq v hv hvρ u u₀
    (isSmallSolK_mono hu (le_max_left _ _)) (isSmallSolK_mono hu₀ (le_max_right _ _))
  rw [heq (cubeQ_subset_cubeQc hx)]
  exact norm_sub_le_of_isSmallSolK hv hu₀ hx


/-- **Lemma E_K, radius and constant fixed before `k`.** -/
theorem lemmaEK_unif {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) :
    ∃ r₁ E₃ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ 0 ≤ E₃ ∧ ∀ k : ℝ, 0 < k → KGap k →
      ∀ ρ r₀ : ℝ, 0 ≤ ρ → 0 ≤ r₀ → ρ ≤ r₁ → r₀ ≤ r₁ →
      ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v → C4LeV v ρ →
        ∀ u : VF, IsSmallSolK q k r₀ v u → ∀ (v₀ : VF) (S₀ : ℝ), (∀ x ∈ cubeQ, ‖v₀ x‖ ≤ S₀) →
          ‖∫ x in cubeQ, dotC (((q x * nsq (u x) : ℝ) : ℂ) • u x -
            ((q x * nsq (v x) : ℝ) : ℂ) • v x) (v₀ x)‖ ≤ E₃ * ρ ^ 5 * S₀ := by
  obtain ⟨r₁, C₃, hr₁, hr₁1, hC₃, hS⟩ := exists_sharp_size_unif ha ha2 M
  set Λ := 16 * CW * |M|
  have hΛ : 0 ≤ Λ := by have := CW_nonneg; positivity
  set V := volume.real cubeQ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨r₁, 27 * Λ * (1 + C₃) ^ 2 * C₃ * V, hr₁, hr₁1,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ) (sq_nonneg _)) hC₃) hV,
    fun k hk hk2 ρ r₀ hρ hr hρ₁ hr₀₁ q hq v hv hvρ u hu v₀ S₀ hv₀ => ?_⟩
  have hρ1 : ρ ≤ 1 := hρ₁.trans hr₁1
  have hpt : ∀ x ∈ cubeQ, ‖dotC (((q x * nsq (u x) : ℝ) : ℂ) • u x -
      ((q x * nsq (v x) : ℝ) : ℂ) • v x) (v₀ x)‖ ≤ 27 * Λ * (1 + C₃) ^ 2 * C₃ * ρ ^ 5 * S₀ := by
    intro x hx
    have hS0 : 0 ≤ S₀ := (norm_nonneg _).trans (hv₀ x hx)
    have hw := hS k hk hk2 ρ r₀ hρ hr hρ₁ hr₀₁ q hq v hv hvρ u hu x hx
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


/-- **Lemma P_K, radii and constant fixed before `k`.** -/
theorem lemmaPK_unif {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ E : ℝ, 0 ≤ E ∧
      ∀ k : ℝ, 0 < k → KGap k →
      
      ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
      ∀ δ : ℝ, 0 < δ → KDataClose k ρ₀ r₀ δ q q' →
      ∀ ε : ℝ, 0 < ε → ε ^ 5 = δ →
      ∀ Ea Eb Ec E0 : VF, IsMaxData k Ea → IsMaxData k Eb → IsMaxData k Ec → IsMaxData k E0 →
      ∀ m B : ℝ, C4LeV Ea m → C4LeV Eb m → C4LeV Ec m → C4LeV E0 B →
      3 * ε * m ≤ ρ₀ → 3 * ε * m ≤ ρ₁ →
      ‖IK q Ea Eb Ec E0 - IK q' Ea Eb Ec E0‖ ≤ ε ^ 2 * E * (1 + (3 * m) ^ 5) * B := by
  obtain ⟨r₁, E₃, hr₁, hr₁1, hE₃, hEK⟩ := lemmaEK_unif ha ha2 M
  have hfA := faceA_nonneg
  refine ⟨r₁, hr₁, r₁, hr₁, √(12 * faceA) + 2 * E₃, by positivity, ?_⟩
  intro k hk hk2 ρ₀ r₀ hρ₀ hr₀ hρ₀₁ hr₀₁ q q' hq hq' δ hδ hD ε hε hεδ Ea Eb Ec E0
    hEa hEb hEc hE0 m B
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
      exact hEK k hk hk2 ρ r₀ hρ0 hr₀.le h3' hr₀₁ q hq W hW hWc u hu E0 B hE0Q
    have hBq' : ‖T q' u' - T q' W‖ ≤ E₃ * ρ ^ 5 * B := by
      rw [← hTsub q' q' hqc' hqc' u' W huo' hWo]
      exact hEK k hk hk2 ρ r₀ hρ0 hr₀.le h3' hr₀₁ q' hq' W hW hWc u' hu' E0 B hE0Q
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
