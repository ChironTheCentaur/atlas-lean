/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuasiTensorUnique3D
public import MathlibExt.Analysis.Scattering.QuadGradPolar3D

/-!
# Second-order expansion and polarization (Lemmas E′ and P′, rung R3)

* `exists_isSmallSolT_C4_bound`: Prop. F′ with the quadratic bound `‖u − v‖_{X₂} ≤ K ρ²` for
  `‖v‖_{C⁴(Q̄)} ≤ ρ ≤ ρ₁`; `ρ₁, K` independent of `N`.
* `abs_tFlux_sub_qFlux_le`, `lemmaET` (Lemma E′): `F_P(u) = V (A₁∇V) + O(ρ³)` pointwise in `Q`, so
  `|∫_Q Σᵢ (F_P(u) − V (A₁∇V))ᵢ ∂ᵢv₀| ≤ 3 C ρ³ S |Q|` for `|∇v₀| ≤ S`; the higher terms
  `Σ_{k≥2} u^k Aₖ∇u` are summed with `|u| ≤ ½`, so `N` does not enter.
* `abs_pairingT_le` (Lemma G′ + Cauchy–Schwarz on the faces) and its data-hypothesis form.
* `lemmaPT` (Lemma P′, real data): the trilinear form `I_P(v₀; v₁, v₂) = ∫_Q ∇v₀ᵀA₁∇(v₁v₂)`
  satisfies `2ε² |I_P − I_{P′}| ≤ 2δ‖v₀‖_{L²(∂Q)} + 4E(2ερ)³S`. Polarization needs no symmetry
  here: `F = u A∇u` polarizes to `v₁A∇v₂ + v₂A∇v₁`.
-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory

namespace MathlibExt.Analysis.Scattering.QuasiTensorForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D

/-! ### Data -/

lemma isHarmData_lin {f g : R3 → ℝ} (hf : IsHarmData f) (hg : IsHarmData g) (s t : ℝ) :
    IsHarmData (fun x => s * f x + t * g x) := by
  refine ⟨(contDiff_const.mul hf.1).add (contDiff_const.mul hg.1), fun x => ?_⟩
  have h2f : ContDiff ℝ 2 f := hf.1.of_le (by norm_num)
  have h2g : ContDiff ℝ 2 g := hg.1.of_le (by norm_num)
  rw [lap_add (contDiff_const.mul h2f) (contDiff_const.mul h2g), lap_const_mul s h2f,
    lap_const_mul t h2g]
  simp [hf.2 x, hg.2 x]

lemma c4Le_lin {f g : R3 → ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) {ρ ρ' : ℝ}
    (hfρ : C4Le f ρ) (hgρ : C4Le g ρ') (s t : ℝ) :
    C4Le (fun x => s * f x + t * g x) (|s| * ρ + |t| * ρ') := by
  intro x hx n hn
  have e : (fun x => s * f x + t * g x) = s • f + t • g := by funext y; simp [smul_eq_mul]
  have hfn : ContDiffAt ℝ n f x := (hf.of_le (by exact_mod_cast hn)).contDiffAt
  have hgn : ContDiffAt ℝ n g x := (hg.of_le (by exact_mod_cast hn)).contDiffAt
  rw [e, iteratedFDeriv_add_apply (f := s • f) (g := t • g) (hfn.const_smul s)
    (hgn.const_smul t),
    iteratedFDeriv_const_smul_apply hfn, iteratedFDeriv_const_smul_apply hgn]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr
  exacts [hfρ x hx n hn, hgρ x hx n hn]

lemma isSmallSolT_mono {N : ℕ} {P : TCoeff N} {r r' : ℝ} {v u : R3 → ℝ}
    (h : IsSmallSolT P r v u) (hr : r ≤ r') : IsSmallSolT P r' v u :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hr⟩

/-- **Prop. F′ with a quadratic bound.** There are `0 < ρ₁ ≤ 1` and `K ≥ 0`, independent of `N`,
such that every datum with `‖v‖_{C⁴(Q̄)} ≤ ρ ≤ ρ₁` has a small solution with
`‖u − v‖_{X₂} ≤ K ρ²`. -/
theorem exists_isSmallSolT_C4_bound {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ∀ P : TCoeff N, TClass a M N P →
      ∀ v : R3 → ℝ, IsHarmData v → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρ₁ → C4Le v ρ →
        ∃ u, IsSmallSolT P (K * ρ ^ 2) v u := by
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
  set ρ₁ := min 1 (min (1 / (K1 + 1)) (1 / (K3 + 1)))
  have hρ1 : ρ₁ ≤ 1 := min_le_left _ _
  have hρ2 : ρ₁ ≤ 1 / (K1 + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ₁ ≤ 1 / (K3 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hρ0 : 0 < ρ₁ := by positivity
  refine ⟨ρ₁, hρ0, hρ1, K2, hK2, ?_⟩
  intro N P hP v hv ρ hρ hρρ hvρ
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
  · calc 128 * √3 * L * chiSizeT a * dataSizeT a v
        ≤ 128 * √3 * L * chiSizeT a * (Cd * ρ₁) := by gcongr
      _ = K1 * ρ₁ := by ring
      _ ≤ K1 * (1 / (K1 + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  · calc 64 * √3 * L * dataSizeT a v ^ 2 ≤ 64 * √3 * L * (Cd * ρ) ^ 2 := by gcongr
      _ = K2 * ρ ^ 2 := by ring

/-- A small solution is within `r` of its data in `C¹(Q)`. -/
theorem sol_dev_bounds {N : ℕ} {P : TCoeff N} {r : ℝ} {v u : R3 → ℝ} (hv : IsHarmData v)
    (hu : IsSmallSolT P r v u) {x : R3} (hx : x ∈ cubeQ) :
    |u x - v x| ≤ r ∧ ∀ j, |pdW j u x - pd j v x| ≤ r := by
  set z : R3 → ℝ := fun y => u y - v y
  have hzc : ContinuousOn z cubeQc := hu.1.continuousOn.sub hv.1.continuous.continuousOn
  have hzb : ∀ y ∈ cubeQc \ cubeQ, z y = 0 := fun y hy => by simp [z, hu.2.2.1 y hy]
  have hX := xNormLe_of_x2NormLe hu.2.2.2
  refine ⟨abs_le_of_xNormLe hzc hzb hX (cubeQ_subset_cubeQc hx), fun j => ?_⟩
  have hdu : DifferentiableAt ℝ u x :=
    (hu.1.contDiffAt (cubeQc_mem_nhds hx)).differentiableAt (by norm_num)
  have hdv : DifferentiableAt ℝ v x := hv.1.differentiable (by norm_num) x
  have e : pd j z x = pd j u x - pd j v x := by
    simp only [pd, z]; rw [fderiv_fun_sub hdu hdv]; rfl
  rw [pdW_eq_pd _ _ hx, ← e]
  exact abs_pd_le_of_xNormLe hzc hzb hX hx j

/-! ### Lemma E′ -/

/-- The quadratic part of the flux, `f (A₁ ∇g)ᵢ` (so `F_P(V) = qFlux P V V + O(V³)`). -/
def qFlux {N : ℕ} (P : TCoeff (N + 1)) (f g : R3 → ℝ) (i : Fin 3) (x : R3) : ℝ :=
  ∑ j, f x * P 0 i j x * pd j g x

lemma abs_prod_sub_le {a b e f K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ha : |a| ≤ ρ)
    (hb : |b| ≤ ρ) (he : |e| ≤ K * ρ ^ 2) (hf : |f| ≤ K * ρ ^ 2) :
    |(a + e) * (b + f) - a * b| ≤ (2 * K + K ^ 2) * ρ ^ 3 := by
  have e1 : (a + e) * (b + f) - a * b = a * f + e * b + e * f := by ring
  rw [e1]
  have h1 : |a * f| ≤ ρ * (K * ρ ^ 2) := by
    rw [abs_mul]; exact mul_le_mul ha hf (abs_nonneg _) hρ
  have h2 : |e * b| ≤ (K * ρ ^ 2) * ρ := by
    rw [abs_mul]; exact mul_le_mul he hb (abs_nonneg _) (by positivity)
  have h3 : |e * f| ≤ (K * ρ ^ 2) * (K * ρ ^ 2) := by
    rw [abs_mul]; exact mul_le_mul he hf (abs_nonneg _) (by positivity)
  have h4 : (K * ρ ^ 2) * (K * ρ ^ 2) ≤ K ^ 2 * ρ ^ 3 := by
    have : ρ ^ 4 ≤ ρ ^ 3 := pow_le_pow_of_le_one hρ hρ1 (by norm_num)
    nlinarith [sq_nonneg K]
  calc |a * f + e * b + e * f| ≤ |a * f| + |e * b| + |e * f| := abs_add_three _ _ _
    _ ≤ _ := by nlinarith

/-- **Lemma E′, pointwise.** If `|A| ≤ c`, `V` and `∇V` are `≤ ρ`, `u` is within `Kρ²` of `V` in
`C¹`, and `(1 + K)ρ ≤ ½`, then `|F_P(u)ᵢ − V (A₁∇V)ᵢ| ≤ (3c(2K + K²) + 6c(1 + K)³) ρ³`, any `N`. -/
lemma abs_tFlux_sub_qFlux_le {N : ℕ} {P : TCoeff (N + 1)} {u V : R3 → ℝ} {x : R3} {c K ρ : ℝ}
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hs : (1 + K) * ρ ≤ 1 / 2)
    (hA : ∀ k i j, |P k i j x| ≤ c) (hV : |V x| ≤ ρ) (hdV : ∀ j, |pd j V x| ≤ ρ)
    (hw : |u x - V x| ≤ K * ρ ^ 2) (hdw : ∀ j, |pdW j u x - pd j V x| ≤ K * ρ ^ 2) (i : Fin 3) :
    |tFlux P u i x - qFlux P V V i x| ≤ (3 * c * (2 * K + K ^ 2) + 6 * c * (1 + K) ^ 3) * ρ ^ 3 := by
  set s := (1 + K) * ρ
  have hs0 : 0 ≤ s := by positivity
  have hKρ : K * ρ ^ 2 ≤ K * ρ := by
    have : ρ ^ 2 ≤ ρ := by nlinarith
    exact mul_le_mul_of_nonneg_left this hK
  have hu : |u x| ≤ s := by
    have : u x = V x + (u x - V x) := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_; simp only [s]; nlinarith
  have hdu : ∀ j, |pdW j u x| ≤ s := fun j => by
    have : pdW j u x = pd j V x + (pdW j u x - pd j V x) := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_; simp only [s]; nlinarith [hdV j, hdw j]
  have hsplit : tFlux P u i x = (∑ j, u x * P 0 i j x * pdW j u x) +
      ∑ k : Fin N, ∑ j, u x ^ (k.val + 2) * P k.succ i j x * pdW j u x := by
    unfold tFlux
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ]
  have h1 : |(∑ j, u x * P 0 i j x * pdW j u x) - qFlux P V V i x| ≤
      3 * (c * ((2 * K + K ^ 2) * ρ ^ 3)) := by
    unfold qFlux
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |u x * P 0 i j x * pdW j u x - V x * P 0 i j x * pd j V x|
        ≤ ∑ _j : Fin 3, c * ((2 * K + K ^ 2) * ρ ^ 3) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := abs_prod_sub_le hK hρ hρ1 hV (hdV j) hw (hdw j)
          simp only [add_sub_cancel] at this
          rw [show u x * P 0 i j x * pdW j u x - V x * P 0 i j x * pd j V x =
            P 0 i j x * (u x * pdW j u x - V x * pd j V x) by ring, abs_mul]
          exact mul_le_mul (hA 0 i j) this (abs_nonneg _) hc
      _ = _ := by simp
  have h2 : |∑ k : Fin N, ∑ j, u x ^ (k.val + 2) * P k.succ i j x * pdW j u x| ≤
      6 * c * s ^ 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin N, |∑ j, u x ^ (k.val + 2) * P k.succ i j x * pdW j u x|
        ≤ ∑ k : Fin N, (3 * c * s ^ 3) * s ^ k.val := by
          refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j, |u x ^ (k.val + 2) * P k.succ i j x * pdW j u x|
              ≤ ∑ _j : Fin 3, s ^ (k.val + 2) * c * s := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, abs_mul, abs_pow]
                gcongr
                · exact hA k.succ i j
                · exact hdu j
            _ = (3 * c * s ^ 3) * s ^ k.val := by simp; ring
      _ = (3 * c * s ^ 3) * ∑ k : Fin N, s ^ k.val := by rw [Finset.mul_sum]
      _ ≤ (3 * c * s ^ 3) * 2 := by
          gcongr
          exact sum_pow_le_two hs0 hs
      _ = 6 * c * s ^ 3 := by ring
  rw [hsplit]
  calc |(∑ j, u x * P 0 i j x * pdW j u x) +
        (∑ k : Fin N, ∑ j, u x ^ (k.val + 2) * P k.succ i j x * pdW j u x) - qFlux P V V i x|
      ≤ |(∑ j, u x * P 0 i j x * pdW j u x) - qFlux P V V i x| +
          |∑ k : Fin N, ∑ j, u x ^ (k.val + 2) * P k.succ i j x * pdW j u x| := by
        rw [add_sub_right_comm]; exact abs_add_le _ _
    _ ≤ 3 * (c * ((2 * K + K ^ 2) * ρ ^ 3)) + 6 * c * s ^ 3 := add_le_add h1 h2
    _ = _ := by simp only [s]; ring

/-- The constant of Lemma E′. -/
noncomputable def cET (M K : ℝ) : ℝ :=
  3 * (CW * |M|) * (2 * K + K ^ 2) + 6 * (CW * |M|) * (1 + K) ^ 3

lemma cET_nonneg (M : ℝ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ cET M K := by
  have := CW_nonneg; unfold cET; positivity

/-- **Lemma E′.** For a small solution with `‖u − V‖_{X₂} ≤ Kρ²`, `‖V‖_{C⁴} ≤ ρ ≤ 1`,
`(1 + K)ρ ≤ ½` and `|∇v₀| ≤ S` on `Q`:
`|∫_Q Σᵢ (F_P(u) − V(A₁∇V))ᵢ ∂ᵢv₀| ≤ 3 cET ρ³ S |Q|`, any `N`. -/
theorem lemmaET {a M : ℝ} (ha : 0 < a) {N : ℕ} {P : TCoeff (N + 1)} (hP : TClass a M (N + 1) P)
    {u V v₀ : R3 → ℝ} {K ρ S : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hs : (1 + K) * ρ ≤ 1 / 2) (hV : IsHarmData V) (hVρ : C4Le V ρ)
    (hu : IsSmallSolT P (K * ρ ^ 2) V u) (hS : ∀ x ∈ cubeQ, ∀ i, |pdW i v₀ x| ≤ S) :
    |∫ x in cubeQ, ∑ i, (tFlux P u i x - qFlux P V V i x) * pdW i v₀ x| ≤
      3 * cET M K * ρ ^ 3 * S * volume.real cubeQ := by
  have hc : 0 ≤ CW * |M| := mul_nonneg CW_nonneg (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const volume_cubeQ_lt_top fun x hx => ?_
  have hxc := cubeQ_subset_cubeQc hx
  have hV3 := c3Le_of_c4Le hVρ
  obtain ⟨hw, hdw⟩ := sol_dev_bounds hV hu hx
  have hpt : ∀ i, |tFlux P u i x - qFlux P V V i x| ≤ cET M K * ρ ^ 3 := fun i =>
    abs_tFlux_sub_qFlux_le hc hK hρ hρ1 hs (fun k i j => abs_entryT_le ha (hP.2 k i j) x)
      (abs_le_of_C3Le hV3 hxc) (abs_pd_le_of_C3Le hV3 hxc) hw hdw i
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS x hx 0)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(tFlux P u i x - qFlux P V V i x) * pdW i v₀ x| ≤ ∑ _i : Fin 3, cET M K * ρ ^ 3 * S :=
        Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hpt i) (hS x hx i) (abs_nonneg _)
            (mul_nonneg (cET_nonneg M hK) (pow_nonneg hρ 3))
    _ = 3 * cET M K * ρ ^ 3 * S := by simp; ring

/-! ### Lemma G′ with Cauchy–Schwarz -/

/-- **Pairing bound.**
`|∫_Q Σᵢ (F_P(u) − F_{P′}(u′))ᵢ ∂ᵢv₀| ≤ ‖∂_ν(u − u′)‖_{L²(∂Q)} ‖v₀‖_{L²(∂Q)}`. -/
theorem abs_pairingT_le {a M : ℝ} (ha : 0 < a) {N : ℕ} {P P' : TCoeff N} (hP : TClass a M N P)
    (hP' : TClass a M N P') {r₀ : ℝ} {v u u' : R3 → ℝ} (h₁ : IsSmallSolT P r₀ v u)
    (h₂ : IsSmallSolT P' r₀ v u') {v₀ : R3 → ℝ} (hv₀ : ContDiff ℝ 2 v₀)
    (hharm : ∀ x, lap v₀ x = 0) :
    |∫ x in cubeQ, ∑ i, (tFlux P u i x - tFlux P' u' i x) * pdW i v₀ x| ≤
      √(faceSq (fun x => u x - u' x)) * √(faceL2Sq v₀) := by
  rw [lemmaGT ha hP hP' h₁ h₂ hv₀ hharm]
  set F := Icc (0 : Fin 2 → ℝ) (fun _ => π)
  set d : R3 → ℝ := fun x => u x - u' x
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have hπ : π ∈ Icc 0 π := ⟨Real.pi_pos.le, le_rfl⟩
  set a : Fin 3 → ℝ := fun i => √(∫ y in F, pdW i d (Fin.insertNth i π y) ^ 2)
  set b : Fin 3 → ℝ := fun i => √(∫ y in F, v₀ (Fin.insertNth i π y) ^ 2)
  set c : Fin 3 → ℝ := fun i => √(∫ y in F, pdW i d (Fin.insertNth i 0 y) ^ 2)
  set e : Fin 3 → ℝ := fun i => √(∫ y in F, v₀ (Fin.insertNth i 0 y) ^ 2)
  have hface : ∀ i (t : ℝ), t ∈ Icc 0 π →
      |∫ y in F, pdW i d (Fin.insertNth i t y) * v₀ (Fin.insertNth i t y)| ≤
        √(∫ y in F, pdW i d (Fin.insertNth i t y) ^ 2) *
          √(∫ y in F, v₀ (Fin.insertNth i t y) ^ 2) := fun i t ht =>
    abs_integral_face_mul_le (continuousOn_comp_insertNth (continuousOn_pdW (h₁.1.sub h₂.1) i) i ht)
      (continuousOn_comp_insertNth hv₀.continuous.continuousOn i ht)
  have step1 : |∑ i : Fin 3, ((∫ y in F, pdW i d (Fin.insertNth i π y) * v₀ (Fin.insertNth i π y)) -
      ∫ y in F, pdW i d (Fin.insertNth i 0 y) * v₀ (Fin.insertNth i 0 y))| ≤
      ∑ i, (a i * b i + c i * e i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (abs_sub _ _).trans (add_le_add (hface i π hπ) (hface i 0 h0))
  have step2 : ∑ i, (a i * b i + c i * e i) ≤
      √(∑ i, (a i ^ 2 + c i ^ 2)) * √(∑ i, (b i ^ 2 + e i ^ 2)) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (Sum.elim a c) (Sum.elim b e)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact this
  have hsq : ∀ (g : (Fin 2 → ℝ) → ℝ), √(∫ y in F, g y ^ 2) ^ 2 = ∫ y in F, g y ^ 2 := fun g =>
    Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun y _ => sq_nonneg _)
  have e1 : ∑ i, (a i ^ 2 + c i ^ 2) = faceSq d := by
    simp only [a, c, hsq, faceSq]
    exact Finset.sum_congr rfl fun i _ => add_comm _ _
  have e2 : ∑ i, (b i ^ 2 + e i ^ 2) = faceL2Sq v₀ := by
    simp only [b, e, hsq, faceL2Sq]
    exact Finset.sum_congr rfl fun i _ => add_comm _ _
  rw [e1, e2] at step2
  exact step1.trans step2

/-- **Lemma G′ with the data hypothesis.** -/
theorem abs_pairingT_le_of_dataClose {a M : ℝ} (ha : 0 < a) {N : ℕ} {P P' : TCoeff N}
    (hP : TClass a M N P) (hP' : TClass a M N P') {ρ₀ r₀ δ : ℝ} (hD : TDataClose ρ₀ r₀ δ P P')
    (hδ : 0 ≤ δ) {v : R3 → ℝ} (hv : IsHarmData v) (hvρ : C4Le v ρ₀) {u u' : R3 → ℝ}
    (h₁ : IsSmallSolT P r₀ v u) (h₂ : IsSmallSolT P' r₀ v u') {v₀ : R3 → ℝ}
    (hv₀ : ContDiff ℝ 2 v₀) (hharm : ∀ x, lap v₀ x = 0) :
    |∫ x in cubeQ, ∑ i, (tFlux P u i x - tFlux P' u' i x) * pdW i v₀ x| ≤
      δ * √(faceL2Sq v₀) := by
  refine (abs_pairingT_le ha hP hP' h₁ h₂ hv₀ hharm).trans ?_
  gcongr
  calc √(faceSq fun x => u x - u' x) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt (hD v hv hvρ u u' h₁ h₂)
    _ = δ := Real.sqrt_sq hδ

/-! ### Lemma P′ -/

/-- `I_P(v₀; v₁, v₂) = ∫_Q ∇v₀ᵀ A₁ ∇(v₁v₂) = ∫_Q Σᵢ (v₁(A₁∇v₂)ᵢ + v₂(A₁∇v₁)ᵢ) ∂ᵢv₀`. -/
def tTrilin {N : ℕ} (P : TCoeff (N + 1)) (v₀ v₁ v₂ : R3 → ℝ) : ℝ :=
  ∫ x in cubeQ, ∑ i, (qFlux P v₁ v₂ i x + qFlux P v₂ v₁ i x) * pdW i v₀ x

/-- Polarization, pointwise: `q(εf + εg) − q(εf − εg) = 2ε² (q(f, g) + q(g, f))`. -/
lemma qFlux_polar {N : ℕ} (P : TCoeff (N + 1)) {f g : R3 → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (ε : ℝ) (i : Fin 3) (x : R3) :
    qFlux P (fun y => ε * f y + ε * g y) (fun y => ε * f y + ε * g y) i x -
      qFlux P (fun y => ε * f y + -ε * g y) (fun y => ε * f y + -ε * g y) i x =
      2 * ε ^ 2 * (qFlux P f g i x + qFlux P g f i x) := by
  simp only [qFlux, pd_lin hf hg, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma continuous_qFlux {a M : ℝ} {N : ℕ} {P : TCoeff (N + 1)} (hP : TClass a M (N + 1) P)
    {f g : R3 → ℝ} (hf : Continuous f) (hg : ContDiff ℝ 2 g) (i : Fin 3) :
    Continuous (qFlux P f g i) :=
  continuous_finsetSum _ fun j _ =>
    (hf.mul (hP.2 0 i j).1.continuous).mul (differentiable_pd hg j).continuous

/-- **Lemma P′** (real data). Under the data hypothesis (all-pairs form), for harmonic `C⁴` data
`v₁, v₂` with `C⁴` size `≤ ρ` and a scale `ε > 0` with `2ερ ≤ min(ρ₁, ρ₀)`, and harmonic `v₀`
with `|∇v₀| ≤ S` on `Q`: `2ε² |I_P − I_{P′}| ≤ 2δ‖v₀‖_{L²(∂Q)} + 4E(2ερ)³S`. `ρ₁` and `E`
depend only on `a, M, r₀`, not on `N`. -/
theorem lemmaPT {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ E : ℝ, 0 ≤ E ∧ ∀ N : ℕ, ∀ P P' : TCoeff (N + 1),
      TClass a M (N + 1) P → TClass a M (N + 1) P' →
      ∀ ρ₀ δ : ℝ, 0 ≤ δ → TDataClose ρ₀ r₀ δ P P' →
      ∀ v₁ v₂ : R3 → ℝ, IsHarmData v₁ → IsHarmData v₂ →
      ∀ ρ ε : ℝ, 0 ≤ ρ → 0 < ε → C4Le v₁ ρ → C4Le v₂ ρ → 2 * ε * ρ ≤ ρ₁ → 2 * ε * ρ ≤ ρ₀ →
      ∀ (v₀ : R3 → ℝ) (S : ℝ), ContDiff ℝ 2 v₀ → (∀ x, lap v₀ x = 0) →
        (∀ x ∈ cubeQ, ∀ i, |pdW i v₀ x| ≤ S) →
        2 * ε ^ 2 * |tTrilin P v₀ v₁ v₂ - tTrilin P' v₀ v₁ v₂| ≤
          2 * δ * √(faceL2Sq v₀) + 4 * E * (2 * ε * ρ) ^ 3 * S := by
  obtain ⟨ρ₂, hρ₂, hρ₂1, K, hK, hex⟩ := exists_isSmallSolT_C4_bound ha ha2 M
  set ρ₁ := min ρ₂ (min (1 / (2 * (1 + K))) (r₀ / (K + 1)))
  have hρ₁₂ : ρ₁ ≤ ρ₂ := min_le_left _ _
  have hρ₁s : ρ₁ ≤ 1 / (2 * (1 + K)) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₁r : ρ₁ ≤ r₀ / (K + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hρ₁0 : 0 < ρ₁ := by positivity
  set E := 3 * cET M K * volume.real cubeQ
  have hE : 0 ≤ E := by have := cET_nonneg M hK; positivity
  refine ⟨ρ₁, hρ₁0, E, hE, ?_⟩
  intro N P P' hP hP' ρ₀ δ hδ hD v₁ v₂ hv₁ hv₂ ρ ε hρ hε hv₁ρ hv₂ρ hρ₁' hρ₀' v₀ S hv₀ hharm hS
  set ρ' := 2 * ε * ρ
  have hρ' : 0 ≤ ρ' := by positivity
  have hρ'1 : ρ' ≤ 1 := hρ₁'.trans (hρ₁₂.trans hρ₂1)
  have hs : (1 + K) * ρ' ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (hρ₁'.trans hρ₁s) (by positivity : (0 : ℝ) ≤ 1 + K)
    calc (1 + K) * ρ' ≤ (1 + K) * (1 / (2 * (1 + K))) := h
      _ = 1 / 2 := by field_simp
  have hKr : K * ρ' ^ 2 ≤ r₀ := by
    have h1 : ρ' ^ 2 ≤ ρ' := by nlinarith
    have h2 : ρ' ≤ r₀ / (K + 1) := hρ₁'.trans hρ₁r
    calc K * ρ' ^ 2 ≤ K * ρ' := mul_le_mul_of_nonneg_left h1 hK
      _ ≤ K * (r₀ / (K + 1)) := mul_le_mul_of_nonneg_left h2 hK
      _ ≤ r₀ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hpv : ∀ i, ContinuousOn (pdW i v₀) cubeQc := fun i => continuousOn_pdW hv₀.contDiffOn i
  have hP1 : ∀ k i j, ContDiff ℝ 1 (P k i j) := fun k i j => (hP.2 k i j).1.of_le (by norm_num)
  have hP1' : ∀ k i j, ContDiff ℝ 1 (P' k i j) := fun k i j =>
    (hP'.2 k i j).1.of_le (by norm_num)
  -- one datum `V`: the difference of the two quadratic fluxes is small
  have key : ∀ V, IsHarmData V → C4Le V ρ' →
      IntegrableOn (fun x => ∑ i, (qFlux P V V i x - qFlux P' V V i x) * pdW i v₀ x) cubeQ ∧
      |∫ x in cubeQ, ∑ i, (qFlux P V V i x - qFlux P' V V i x) * pdW i v₀ x| ≤
        δ * √(faceL2Sq v₀) + 2 * (E * ρ' ^ 3 * S) := by
    intro V hV hVρ
    obtain ⟨u₁, hu₁⟩ := hex (N + 1) P hP V hV ρ' hρ' (hρ₁'.trans hρ₁₂) hVρ
    obtain ⟨u₂, hu₂⟩ := hex (N + 1) P' hP' V hV ρ' hρ' (hρ₁'.trans hρ₁₂) hVρ
    have hV2 : ContDiff ℝ 2 V := hV.1.of_le (by norm_num)
    have hq : ∀ i, Continuous (qFlux P V V i) := continuous_qFlux hP hV.1.continuous hV2
    have hq' : ∀ i, Continuous (qFlux P' V V i) := continuous_qFlux hP' hV.1.continuous hV2
    have hF₁ : ∀ i, ContinuousOn (tFlux P u₁ i) cubeQc := fun i =>
      (contDiffOn_tFlux hP1 hu₁.1 i).continuousOn
    have hF₂ : ∀ i, ContinuousOn (tFlux P' u₂ i) cubeQc := fun i =>
      (contDiffOn_tFlux hP1' hu₂.1 i).continuousOn
    have iG : IntegrableOn
        (fun x => ∑ i, (tFlux P u₁ i x - tFlux P' u₂ i x) * pdW i v₀ x) cubeQ :=
      integrableOn_cubeQ_of_continuousOn
        (continuousOn_finsetSum _ fun i _ => ((hF₁ i).sub (hF₂ i)).mul (hpv i))
    have iE₁ : IntegrableOn
        (fun x => ∑ i, (tFlux P u₁ i x - qFlux P V V i x) * pdW i v₀ x) cubeQ :=
      integrableOn_cubeQ_of_continuousOn
        (continuousOn_finsetSum _ fun i _ => ((hF₁ i).sub (hq i).continuousOn).mul (hpv i))
    have iE₂ : IntegrableOn
        (fun x => ∑ i, (tFlux P' u₂ i x - qFlux P' V V i x) * pdW i v₀ x) cubeQ :=
      integrableOn_cubeQ_of_continuousOn
        (continuousOn_finsetSum _ fun i _ => ((hF₂ i).sub (hq' i).continuousOn).mul (hpv i))
    have iD : IntegrableOn
        (fun x => ∑ i, (qFlux P V V i x - qFlux P' V V i x) * pdW i v₀ x) cubeQ :=
      integrableOn_cubeQ_of_continuousOn
        (continuousOn_finsetSum _ fun i _ => ((hq i).continuousOn.sub (hq' i).continuousOn).mul
          (hpv i))
    refine ⟨iD, ?_⟩
    have hsplit : ∫ x in cubeQ, ∑ i, (qFlux P V V i x - qFlux P' V V i x) * pdW i v₀ x =
        (∫ x in cubeQ, ∑ i, (tFlux P u₁ i x - tFlux P' u₂ i x) * pdW i v₀ x) -
          (∫ x in cubeQ, ∑ i, (tFlux P u₁ i x - qFlux P V V i x) * pdW i v₀ x) +
          ∫ x in cubeQ, ∑ i, (tFlux P' u₂ i x - qFlux P' V V i x) * pdW i v₀ x := by
      rw [← integral_sub iG iE₁, ← integral_add (iG.fun_sub iE₁) iE₂]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    have hG := abs_pairingT_le_of_dataClose ha hP hP' hD hδ hV (c4Le_mono hVρ hρ₀')
      (isSmallSolT_mono hu₁ hKr) (isSmallSolT_mono hu₂ hKr) hv₀ hharm
    have hL₁ := lemmaET ha hP hK hρ' hρ'1 hs hV hVρ hu₁ hS
    have hL₂ := lemmaET ha hP' hK hρ' hρ'1 hs hV hVρ hu₂ hS
    have e : 3 * cET M K * ρ' ^ 3 * S * volume.real cubeQ = E * ρ' ^ 3 * S := by
      simp only [E]; ring
    rw [e] at hL₁ hL₂
    calc _ ≤ |(∫ x in cubeQ, ∑ i, (tFlux P u₁ i x - tFlux P' u₂ i x) * pdW i v₀ x) -
            (∫ x in cubeQ, ∑ i, (tFlux P u₁ i x - qFlux P V V i x) * pdW i v₀ x)| +
          |∫ x in cubeQ, ∑ i, (tFlux P' u₂ i x - qFlux P' V V i x) * pdW i v₀ x| :=
          abs_add_le _ _
      _ ≤ (|∫ x in cubeQ, ∑ i, (tFlux P u₁ i x - tFlux P' u₂ i x) * pdW i v₀ x| +
            |∫ x in cubeQ, ∑ i, (tFlux P u₁ i x - qFlux P V V i x) * pdW i v₀ x|) +
          |∫ x in cubeQ, ∑ i, (tFlux P' u₂ i x - qFlux P' V V i x) * pdW i v₀ x| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith
  -- the two polarization data `ε v₁ ± ε v₂`
  have hab : |ε| * ρ + |ε| * ρ = ρ' := by rw [abs_of_pos hε]; ring
  have hab' : |ε| * ρ + |-ε| * ρ = ρ' := by rw [abs_neg, hab]
  have hplus := key _ (isHarmData_lin hv₁ hv₂ ε ε) (hab ▸ c4Le_lin hv₁.1 hv₂.1 hv₁ρ hv₂ρ ε ε)
  have hminus := key _ (isHarmData_lin hv₁ hv₂ ε (-ε))
    (hab' ▸ c4Le_lin hv₁.1 hv₂.1 hv₁ρ hv₂ρ ε (-ε))
  have hd₁ : Differentiable ℝ v₁ := hv₁.1.differentiable (by norm_num)
  have hd₂ : Differentiable ℝ v₂ := hv₂.1.differentiable (by norm_num)
  have hv12 : ContDiff ℝ 2 v₁ := hv₁.1.of_le (by norm_num)
  have hv22 : ContDiff ℝ 2 v₂ := hv₂.1.of_le (by norm_num)
  have hpol : 2 * ε ^ 2 * (tTrilin P v₀ v₁ v₂ - tTrilin P' v₀ v₁ v₂) =
      (∫ x in cubeQ, ∑ i, (qFlux P (fun y => ε * v₁ y + ε * v₂ y)
          (fun y => ε * v₁ y + ε * v₂ y) i x - qFlux P' (fun y => ε * v₁ y + ε * v₂ y)
          (fun y => ε * v₁ y + ε * v₂ y) i x) * pdW i v₀ x) -
        ∫ x in cubeQ, ∑ i, (qFlux P (fun y => ε * v₁ y + -ε * v₂ y)
          (fun y => ε * v₁ y + -ε * v₂ y) i x - qFlux P' (fun y => ε * v₁ y + -ε * v₂ y)
          (fun y => ε * v₁ y + -ε * v₂ y) i x) * pdW i v₀ x := by
    have i₁ : IntegrableOn
        (fun x => ∑ i, (qFlux P v₁ v₂ i x + qFlux P v₂ v₁ i x) * pdW i v₀ x) cubeQ :=
      integrableOn_cubeQ_of_continuousOn (continuousOn_finsetSum _ fun i _ =>
        ((continuous_qFlux hP hv₁.1.continuous hv22 i).add
          (continuous_qFlux hP hv₂.1.continuous hv12 i)).continuousOn.mul (hpv i))
    have i₂ : IntegrableOn
        (fun x => ∑ i, (qFlux P' v₁ v₂ i x + qFlux P' v₂ v₁ i x) * pdW i v₀ x) cubeQ :=
      integrableOn_cubeQ_of_continuousOn (continuousOn_finsetSum _ fun i _ =>
        ((continuous_qFlux hP' hv₁.1.continuous hv22 i).add
          (continuous_qFlux hP' hv₂.1.continuous hv12 i)).continuousOn.mul (hpv i))
    rw [tTrilin, tTrilin, ← integral_sub i₁ i₂, ← integral_const_mul,
      ← integral_sub hplus.1 hminus.1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := qFlux_polar P hd₁ hd₂ ε i x
    have h2 := qFlux_polar P' hd₁ hd₂ ε i x
    linear_combination (-pdW i v₀ x) * h1 + pdW i v₀ x * h2
  have h4 : 0 ≤ 2 * ε ^ 2 := by positivity
  rw [← abs_of_nonneg h4, ← abs_mul, hpol]
  refine (abs_sub _ _).trans ?_
  linarith [hplus.2, hminus.2]

end MathlibExt.Analysis.Scattering.QuasiTensorForward3D
