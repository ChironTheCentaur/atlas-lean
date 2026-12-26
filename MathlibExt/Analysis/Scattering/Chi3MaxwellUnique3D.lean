/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellUnique3D
public import MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D

/-!
# Uniqueness of small solutions with a χ⁽³⁾ tensor (χ⁽³⁾ line, rung R2)

Theorem K's Part C (`KerrMaxwellUnique3D`) with the Kerr term replaced by `P(u)`: the series
lemma, the PEC coefficients of `∇×∇×w − k²w` and the symbol are reused unchanged; only the
fixed-point identification and the constants change (Lipschitz constant `72 c_k Λ c_χ s²`,
uniqueness radius `1 / (9 (C_d + C_χ + 1)(c_k Λ C_χ + 1))`).

* `phiC_coefK_of_sol`: a small solution gives a fixed point of R1's `PhiC`.
* `isSmallSolC_unique`, `existsUnique_smallSolC`: uniqueness below `r₁`, and existence and
  uniqueness.
* `cDataClose_of_neumannClose`: R0's ∃-form data hypothesis `TDataClose` bounds every pair of
  small solutions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped ComplexConjugate

namespace MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D

/-- **A small solution gives a fixed point.** If `u` is a small solution for `χ` with datum `v`
and the data coefficients represent `χ`, the cutoff, `χv` (`CRep`), then the weighted
coefficient family of `u − v` is a fixed point of `Φ`. -/
theorem phiC_coefK_of_sol {aK : ℝ} (haK : 0 < aK) {χ : Tens4} {v : VF} {d : CFwdData}
    (hr : CRep aK χ v d) (hv : IsMaxData d.base.k v) {r₀ : ℝ} {u : VF}
    (hu : IsSmallSolT χ d.base.k r₀ v u) :
    PhiC d (coefK (fun x => u x - v x) hu.2.2.2.1) = coefK (fun x => u x - v x) hu.2.2.2.1 := by
  set w : VF := fun x => u x - v x with hwdef
  set a := coefK w hu.2.2.2.1
  have hvC : ContDiffOn ℝ 2 v cubeQc := (hv.1.of_le (by norm_num)).contDiffOn
  have hwC : ContDiffOn ℝ 2 w cubeQc := hu.1.sub hvC
  have hwt : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → w x j = 0 :=
    fun x hx i hi j hj => by simp [w, hu.2.2.1 x hx i hi j hj]
  have hrep : ∀ x ∈ cubeQ, u x = v x + wfunK a x := fun x hx => by
    rw [wfunK_coefK hwC.continuousOn hwt hx]; simp [w]
  have hF : ∀ l, ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (FC d a l) x = 0 := fun l x hx hK => by
    rw [fn2_FC_eq hr a l hx]; simp [polT, hr.chi_zero x hK]
  set G : VF := wfunK (RV (FC d a))
  have hG : ∀ x ∈ cubeQ, (curlW (curlW w) x - ((d.base.k ^ 2 : ℝ) : ℂ) • w x) = -G x := by
    intro x hx
    have e1 := curlW_curlW_sub hu.1 hvC (cubeQ_subset_cubeQc hx)
    rw [curlW_curlW_eq v hx, hv.2 x] at e1
    have e2 := hu.2.1 x hx
    funext l
    have e3 : G x l = polT χ x (u x) l := by
      change fn2 (Rm l (FC d a l)) x = _
      rw [fn2_Rm_of_vanish haK l _ (hF l) hx, fn2_FC_eq hr a l (mem_boxB_of_mem_cubeQ hx),
        ← hrep x hx]
    have e1l := congrFun e1 l
    have e2l := congrFun e2 l
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Pi.neg_apply] at e1l e2l ⊢
    rw [e1l, e3]
    simp only [w, Pi.sub_apply]
    linear_combination e2l
  have hkey : ∀ l n, ∑ j, (Lsym d.base.k n l j : ℂ) * uw2 (a j) n = -uw2 (RV (FC d a) l) n := by
    intro l n
    have h1 := pecCoeff_maxwell hwC hwt d.base.k l n
    rw [pecCoeff_congr hG, pecCoeff_neg, pecCoeff_wfunK (isPEC_RV _)] at h1
    simp only [symbol_eq_Lsym] at h1
    have h2 : ∀ j, pecCoeff w j n = -uw2 (a j) n := fun j => by rw [uw2_coefK, neg_neg]
    simp only [h2, mul_neg, Finset.sum_neg_distrib, neg_neg] at h1
    linear_combination h1
  ext1 l; ext n
  have hw2 : (wt2 n : ℂ) ≠ 0 := by exact_mod_cast (wt2_pos n).ne'
  have hb : uw2 (a l) n = ∑ m, (Linv d.base.k n l m : ℂ) * (-uw2 (RV (FC d a) m) n) := by
    simp only [← hkey, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, Linv_mul_Lsym_C d.base n, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have ha : a l n = (wt2 n : ℂ) * uw2 (a l) n := by
    rw [uw2_apply]; field_simp
  rw [ha, hb]
  simp only [PhiC, PiLp.neg_apply, lp.coeFn_neg, Pi.neg_apply, LinvV_apply, uw2_apply]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

/-! ### Uniqueness -/

/-- **Two small solutions with a common representation agree on `Q̄`**, when
`72 c_k Λ c_χ (m + c_χ r₀)² < 1`. -/
theorem eqOn_of_isSmallSolC_rep {aK : ℝ} (haK : 0 < aK) {χ : Tens4} {v : VF} {d : CFwdData}
    (hr : CRep aK χ v d) (hv : IsMaxData d.base.k v) {cχ m Λ r₀ : ℝ}
    (hχ : ‖d.base.chi‖ ≤ cχ) (hV : ‖d.base.V‖ ≤ m) (hq : ∀ l j k m, ‖d.xt l j k m‖ ≤ Λ)
    (hsmall : 72 * ck d.base.k * Λ * cχ * (m + cχ * r₀) ^ 2 < 1) {u u' : VF}
    (hu : IsSmallSolT χ d.base.k r₀ v u) (hu' : IsSmallSolT χ d.base.k r₀ v u') :
    EqOn u u' cubeQc := by
  set a := coefK (fun x => u x - v x) hu.2.2.2.1
  set b := coefK (fun x => u' x - v x) hu'.2.2.2.1
  have hc0 : 0 ≤ cχ := (norm_nonneg _).trans hχ
  have hUa : ‖UK d.base a‖ ≤ m + cχ * r₀ :=
    (norm_UK_le hχ hV a).trans (by gcongr; exact norm_coefK_le hu.2.2.2)
  have hUb : ‖UK d.base b‖ ≤ m + cχ * r₀ :=
    (norm_UK_le hχ hV b).trans (by gcongr; exact norm_coefK_le hu'.2.2.2)
  have hab : a = b := by
    have h := norm_PhiC_sub_le hq hχ hUa hUb
    rw [phiC_coefK_of_sol haK hr hv hu, phiC_coefK_of_sol haK hr hv hu'] at h
    have h0 : ‖a - b‖ = 0 := by
      have := norm_nonneg (a - b)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hvC : ContDiffOn ℝ 2 v cubeQc := (hv.1.of_le (by norm_num)).contDiffOn
  have hwt : ∀ {u : VF}, IsSmallSolT χ d.base.k r₀ v u →
      ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → (fun x => u x - v x) x j = 0 :=
    fun hu x hx i hi j hj => by simp [hu.2.2.1 x hx i hi j hj]
  have hQ : EqOn u u' cubeQ := fun x hx => by
    have e1 := wfunK_coefK ((hu.1.sub hvC).continuousOn) (hwt hu) (hs := hu.2.2.2.1) hx
    have e2 := wfunK_coefK ((hu'.1.sub hvC).continuousOn) (hwt hu') (hs := hu'.2.2.2.1) hx
    change wfunK a x = _ at e1
    change wfunK b x = _ at e2
    rw [hab] at e1
    have := e1.symm.trans e2
    simpa using this
  refine hQ.of_subset_closure hu.1.continuousOn hu'.1.continuousOn cubeQ_subset_cubeQc ?_
  rw [closure_cubeQ]

/-- The uniqueness radius: `1 / (9 (C_d + C_χ + 1) (c_k Λ C_χ + 1))` with `Λ = 16 C_W |M|`. -/
def uniqRadC (k M Cd cχ : ℝ) : ℝ := 1 / (9 * (Cd + cχ + 1) * (ck k * (16 * CW * |M|) * cχ + 1))

lemma uniqRadC_pos {k M Cd cχ : ℝ} (hCd : 0 ≤ Cd) (hχ : 0 ≤ cχ) : 0 < uniqRadC k M Cd cχ := by
  have := CW_nonneg; have := ck_pos k
  unfold uniqRadC; positivity

lemma small_of_le_uniqRadC {k M Cd cχ ρ₀ r₀ m : ℝ} (hCd : 0 ≤ Cd) (hχ : 0 ≤ cχ)
    (hr : 0 ≤ r₀) (hρ₁ : ρ₀ ≤ uniqRadC k M Cd cχ) (hr₁ : r₀ ≤ uniqRadC k M Cd cχ) (hm0 : 0 ≤ m)
    (hm : m ≤ Cd * ρ₀) : 72 * ck k * (16 * CW * |M|) * cχ * (m + cχ * r₀) ^ 2 < 1 := by
  have := CW_nonneg; have := ck_pos k
  set P := ck k * (16 * CW * |M|) * cχ + 1 with hP
  set T := Cd + cχ + 1 with hT'
  have hP1 : 1 ≤ P := by
    have : 0 ≤ ck k * (16 * CW * |M|) * cχ := by positivity
    linarith
  have hT : 0 < T := by positivity
  set R := uniqRadC k M Cd cχ with hR'
  have hRpos : 0 < R := uniqRadC_pos hCd hχ
  have hR : R * (9 * T * P) = 1 := by
    rw [hR', uniqRadC, ← hT', ← hP]; field_simp
  have hs0 : 0 ≤ m + cχ * r₀ := by positivity
  have hs : m + cχ * r₀ ≤ T * R := by
    have h1 : Cd * ρ₀ ≤ Cd * R := mul_le_mul_of_nonneg_left hρ₁ hCd
    have h2 : cχ * r₀ ≤ cχ * R := mul_le_mul_of_nonneg_left hr₁ hχ
    have : T * R = Cd * R + cχ * R + R := by rw [hT']; ring
    linarith
  have hs' : (m + cχ * r₀) * (9 * P) ≤ 1 := by
    calc (m + cχ * r₀) * (9 * P) ≤ T * R * (9 * P) := by gcongr
      _ = 1 := by rw [← hR]; ring
  have hsq : ((m + cχ * r₀) * (9 * P)) ^ 2 ≤ 1 := by
    have : 0 ≤ (m + cχ * r₀) * (9 * P) := by positivity
    nlinarith
  have e : 72 * ck k * (16 * CW * |M|) * cχ * (m + cχ * r₀) ^ 2 =
      72 / 81 * ((P - 1) / P ^ 2) * ((m + cχ * r₀) * (9 * P)) ^ 2 := by
    rw [hP]; field_simp; ring
  rw [e]
  have hfrac : (P - 1) / P ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hfrac0 : 0 ≤ (P - 1) / P ^ 2 := div_nonneg (by linarith) (by positivity)
  calc 72 / 81 * ((P - 1) / P ^ 2) * ((m + cχ * r₀) * (9 * P)) ^ 2
      ≤ 72 / 81 * ((P - 1) / P ^ 2) * 1 := by gcongr
    _ < 1 := by nlinarith

/-- **Uniqueness of small solutions** (HANDOFF_R2 Part C). For `0 < a < π/2`, `M`, `k > 0` with
`k² ∈ ℤ + ½` there is `r₁ > 0` such that for `ρ₀, r₀ ∈ [0, r₁]`, every `χ ∈ TClass a M` and every
Maxwell datum `v` with `‖v‖_{C⁴(Q̄)} ≤ ρ₀`, two small solutions agree on `Q̄`. -/
theorem isSmallSolC_unique {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 ≤ ρ₀ → 0 ≤ r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∀ χ : Tens4, TClass a M χ → ∀ v : VF, IsMaxData k v → C4LeV v ρ₀ →
        ∀ u u' : VF, IsSmallSolT χ k r₀ v u → IsSmallSolT χ k r₀ v u' → EqOn u u' cubeQc := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeK_le ha ha2
  have hχ0 : 0 ≤ chiSizeK a := wSize2_nonneg _
  refine ⟨uniqRadC k M Cd (chiSizeK a), uniqRadC_pos hCd0 hχ0,
    fun ρ₀ r₀ _hρ hr hρ₁ hr₁ q hq v hv hvρ u u' hu hu' => ?_⟩
  obtain ⟨d, rfl, hrep, hχ, hV, hqn⟩ := exists_cFwdData ha ha2 hq hk hk2 hv.1
  have hm0 : 0 ≤ dataSizeK a v :=
    Finset.sum_nonneg fun _ _ => add_nonneg (wSize2_nonneg _) (wSize2_nonneg _)
  exact eqOn_of_isSmallSolC_rep ha hrep hv hχ hV hqn
    (small_of_le_uniqRadC hCd0 hχ0 hr hρ₁ hr₁ hm0 (hCd v ρ₀ hv.1 hvρ)) hu hu'

/-! ### Corollaries -/

/-- **Existence and uniqueness.** Below `r₁`, for each `r₀` there is `ρ₁ ≤ r₁` such that every
datum with `‖v‖_{C⁴(Q̄)} ≤ ρ₁` has a small solution, unique on `Q̄`: the data map is well
defined. -/
theorem existsUnique_smallSolC {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ r₁ ∧
      ∀ χ : Tens4, TClass a M χ → ∀ v : VF, IsMaxData k v → C4LeV v ρ₁ →
        ∃ u, IsSmallSolT χ k r₀ v u ∧ ∀ u', IsSmallSolT χ k r₀ v u' → EqOn u u' cubeQc := by
  obtain ⟨r₁, hr₁, hU⟩ := isSmallSolC_unique ha ha2 M hk hk2
  refine ⟨r₁, hr₁, fun r₀ hr₀ hr₀₁ => ?_⟩
  obtain ⟨ρ, hρ, hE⟩ := exists_isSmallSolC ha ha2 M hk hk2 hr₀
  refine ⟨min ρ r₁, lt_min hρ hr₁, min_le_right _ _, fun q hq v hv hvρ => ?_⟩
  obtain ⟨u, hu⟩ := hE q hq v hv (c4LeV_mono hvρ (min_le_left _ _))
  exact ⟨u, hu, fun u' hu' => hU _ r₀ (lt_min hρ hr₁).le hr₀.le (min_le_right _ _) hr₀₁ q hq v
    hv hvρ u u' hu hu'⟩

/-- **The data hypothesis bounds every pair** (discharges R0 decision 4). Below `r₁`, if the
Neumann maps are `δ`-close in R0's ∃-form (`TDataClose`), then **every** pair of small
solutions `u` (for `χ`) and `u′` (for `χ′`) with the same datum has
`‖ν×∇×(u − u′)‖²_{L²(∂Q)} ≤ δ²`. -/
theorem cDataClose_of_neumannClose {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ δ : ℝ, 0 ≤ ρ₀ → 0 ≤ r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∀ χ χ' : Tens4, TClass a M χ → TClass a M χ' → TDataClose k ρ₀ r₀ δ χ χ' →
      ∀ v : VF, IsMaxData k v → C4LeV v ρ₀ → ∀ u u' : VF, IsSmallSolT χ k r₀ v u →
        IsSmallSolT χ' k r₀ v u' → tanCurlSq (fun x => u x - u' x) ≤ δ ^ 2 := by
  obtain ⟨r₁, hr₁, hU⟩ := isSmallSolC_unique ha ha2 M hk hk2
  refine ⟨r₁, hr₁, fun ρ₀ r₀ δ hρ hr hρ₁ hr₀₁ q q' hq hq' hD v hv hvρ u u' hu hu' => ?_⟩
  obtain ⟨u₀, u₀', hu₀, hu₀', hδ⟩ := hD v hv hvρ
  have e1 := hU ρ₀ r₀ hρ hr hρ₁ hr₀₁ q hq v hv hvρ u u₀ hu hu₀
  have e2 := hU ρ₀ r₀ hρ hr hρ₁ hr₀₁ q' hq' v hv hvρ u' u₀' hu' hu₀'
  rw [tanCurlSq_congr (g := fun x => u₀ x - u₀' x) fun x hx => by
    simp only [e1 hx, e2 hx]]
  exact hδ

end MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D
