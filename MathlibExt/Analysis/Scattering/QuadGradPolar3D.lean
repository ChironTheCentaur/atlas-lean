/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradPropF3D
public import MathlibExt.Analysis.Scattering.QuadGradGreen3D

/-!
# Quadratic expansion and polarization (Lemmas E and P)

Rung R4 of `quadgrad-stab-3d` (`PAPER_STEP.md` §3 Lemma E, §4 Lemma P).
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-! ### Pointwise bounds -/

lemma norm_serF_le (b : L1 Z3) (x : R3) : ‖serF ⇑b x‖ ≤ ‖b‖ := by
  rw [serF, L1.norm_eq b]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · simpa [norm_smul, norm_ex] using L1.summable b
  · congr 1; funext k; rw [norm_smul, norm_ex, one_mul]

/-- Sup bounds on the class: `|Aᵢⱼ|, |q| ≤ C_W |M|`. -/
lemma abs_entry_le {a M : ℝ} (ha : 0 < a) {f : R3 → ℝ} (hf : EntryOK a M f) (x : R3) :
    |f x| ≤ CW * |M| := by
  obtain ⟨c, -, hrep, hn⟩ := exists_wienerRep ha hf.1 hf.2.1
  have hc : ‖c‖ ≤ CW * |M| :=
    hn.trans (mul_le_mul_of_nonneg_left (sqrt_le_abs_of_le_sq hf.2.2) CW_nonneg)
  by_cases hx : x ∈ boxB
  · have := norm_serF_le c x
    rw [hrep x hx, Complex.norm_real, Real.norm_eq_abs] at this
    exact this.trans hc
  · have hx' : x ∉ tsupport f := fun h => hx (cubeK_subset_boxB ha.le (hf.2.1 h))
    rw [image_eq_zero_of_notMem_tsupport hx', abs_zero]
    exact mul_nonneg CW_nonneg (abs_nonneg _)

/-- Prop F from the representation, with pointwise bounds on `w = u − v` and `∇w`. -/
theorem exists_isSmallSol_bound_of_rep {aK : ℝ} (haK : 0 < aK) {P : QGCoeff} {v χ : R3 → ℝ}
    {d : FwdData} (hr : FourierRep aK P v χ d) (hd : d.IsReal) (hv : ContDiff ℝ 3 v)
    (hharm : ∀ x, lap v x = 0) {cχ m r₀ : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m)
    (hsmall : 64 * LamOf d * cχ * m ≤ 1) (hr₀ : 32 * LamOf d * m ^ 2 ≤ r₀) :
    ∃ u, IsSmallSol P r₀ v u ∧ ∀ x, |u x - v x| ≤ 32 * LamOf d * m ^ 2 ∧
      ∀ j, |pd j u x - pd j v x| ≤ 32 * LamOf d * m ^ 2 := by
  obtain ⟨a, hao, har, ha, hfix⟩ := exists_fixedPoint_Phi_oddReal d hd hχ hV hsmall
  refine ⟨ufun v a, ⟨(contDiff_ufun hfix hv).contDiffOn, fun x hx => ufun_solves haK hfix har hr hv
    hharm hx, fun x hx => ufun_eq_on_boundary hao hx, ?_⟩, fun x => ⟨?_, fun j => ?_⟩⟩
  · have hw : (fun x => ufun v a x - v x) = wfun a := funext fun x => by simp [ufun]
    rw [hw]
    obtain ⟨hs, hle⟩ := xNormLe_wfun hao
    exact ⟨hs, hle.trans (ha.trans hr₀)⟩
  · have : ufun v a x - v x = wfun a x := by simp [ufun]
    rw [this, wfun]
    exact (Complex.abs_re_le_norm _).trans ((norm_serF_le _ x).trans
      ((norm_mulE_le _ _ _).trans ha))
  · have hdu : pd j (ufun v a) = fun x => pd j v x + pd j (wfun a) x :=
      pd_add j (hv.differentiable (by norm_num)) ((contDiff_wfun hfix).differentiable (by norm_num))
    rw [hdu]
    simp only [add_sub_cancel_left]
    rw [pd_wfun hfix]
    exact (Complex.abs_re_le_norm _).trans ((norm_serF_le _ x).trans
      ((norm_Dop_le _ _).trans ha))


/-- **Prop F with bounds.** For `0 < a < π/2`, `M`, `r₀ > 0` there are `0 < ρ₁ ≤ 1` and `K ≥ 0`
such that every frozen-class `P` and entire harmonic `v` with `‖v‖_{C³(Q̄)} ≤ ρ ≤ ρ₁` has a small
solution with `|u − v| ≤ Kρ²` and `|∂ⱼu − ∂ⱼv| ≤ Kρ²` everywhere. -/
theorem exists_isSmallSol_C3_bound {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ P : QGCoeff, QGClass a M P →
      ∀ v : R3 → ℝ, IsEntireHarmonic v → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρ₁ → C3Le v ρ →
        ∃ u, IsSmallSol P r₀ v u ∧ ∀ x, |u x - v x| ≤ K * ρ ^ 2 ∧
          ∀ j, |pd j u x - pd j v x| ≤ K * ρ ^ 2 := by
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
  refine ⟨ρ₁, hρ0, hρ1, K2, hK2, ?_⟩
  intro P hP v hv ρ hρ hρρ hvρ
  obtain ⟨d, hrep, hreal, hχn, hVs, hLam⟩ := exists_fwdData ha ha2 hP hv.1
  have hm := hCd v ρ hv.1 hvρ
  have hm0 : 0 ≤ dataSize a v := (norm_nonneg _).trans (hVs 0)
  have hLd0 := LamOf_nonneg d
  have hmρ : dataSize a v ≤ Cd * ρ₁ := hm.trans (by gcongr)
  have hbound : 32 * LamOf d * dataSize a v ^ 2 ≤ K2 * ρ ^ 2 := by
    calc 32 * LamOf d * dataSize a v ^ 2 ≤ 32 * L * (Cd * ρ) ^ 2 := by gcongr
      _ = K2 * ρ ^ 2 := by ring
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
  exact ⟨u, hu, fun x => ⟨(hb x).1.trans hbound, fun j => ((hb x).2 j).trans hbound⟩⟩

/-! ### Lemma E -/

/-- The symmetric bilinear form `B_P(f, g) = Σ Aᵢⱼ ∂ᵢf ∂ⱼg + q f g`. -/
def bBil (P : QGCoeff) (f g : R3 → ℝ) (x : R3) : ℝ :=
  (∑ i, ∑ j, P.A i j x * pd i f x * pd j g x) + P.q x * f x * g x

lemma bForm_eq_bBil (P : QGCoeff) (u : R3 → ℝ) {x : R3} (hx : x ∈ cubeQ) :
    bForm P u x = bBil P u u x := by
  simp only [bForm, bBil, pdW_eq_pd _ _ hx]; ring

lemma abs_le_of_C3Le {v : R3 → ℝ} {ρ : ℝ} (hv : C3Le v ρ) {x : R3} (hx : x ∈ cubeQc) :
    |v x| ≤ ρ := by
  have := hv x hx 0 (by norm_num)
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this

lemma abs_pd_le_of_C3Le {v : R3 → ℝ} {ρ : ℝ} (hv : C3Le v ρ) {x : R3} (hx : x ∈ cubeQc)
    (i : Fin 3) : |pd i v x| ≤ ρ := by
  have := hv x hx 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at this
  calc |pd i v x| = ‖fderiv ℝ v x (Pi.single i 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ v x‖ * ‖(Pi.single i (1 : ℝ) : R3)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ρ := by rw [norm_single_one, mul_one]; exact this

/-- Pointwise quadratic expansion: `|B(u) − B(V)| ≤ E₀ ρ³` when `|V|, |∇V| ≤ ρ ≤ 1` and
`|u − V|, |∇(u − V)| ≤ Kρ²`, with `|Aᵢⱼ|, |q| ≤ c`. -/
lemma abs_bBil_sub_le {P : QGCoeff} {u V : R3 → ℝ} {x : R3} {c K ρ : ℝ} (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hA : ∀ i j, |P.A i j x| ≤ c) (hq : |P.q x| ≤ c) (hV : |V x| ≤ ρ) (hdV : ∀ i, |pd i V x| ≤ ρ)
    (hw : |u x - V x| ≤ K * ρ ^ 2) (hdw : ∀ i, |pd i u x - pd i V x| ≤ K * ρ ^ 2) :
    |bBil P u u x - bBil P V V x| ≤ 10 * c * (2 * K + K ^ 2) * ρ ^ 3 := by
  have hprod : ∀ a b e f : ℝ, |a| ≤ ρ → |b| ≤ ρ → |e| ≤ K * ρ ^ 2 → |f| ≤ K * ρ ^ 2 →
      |(a + e) * (b + f) - a * b| ≤ (2 * K + K ^ 2) * ρ ^ 3 := by
    intro a b e f ha hb he hf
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
  have hterm : ∀ i j, |P.A i j x * pd i u x * pd j u x - P.A i j x * pd i V x * pd j V x| ≤
      c * ((2 * K + K ^ 2) * ρ ^ 3) := fun i j => by
    have := hprod (pd i V x) (pd j V x) (pd i u x - pd i V x) (pd j u x - pd j V x) (hdV i)
      (hdV j) (hdw i) (hdw j)
    simp only [add_sub_cancel] at this
    rw [show P.A i j x * pd i u x * pd j u x - P.A i j x * pd i V x * pd j V x =
      P.A i j x * (pd i u x * pd j u x - pd i V x * pd j V x) by ring, abs_mul]
    exact mul_le_mul (hA i j) this (abs_nonneg _) hc
  have hqt : |P.q x * u x * u x - P.q x * V x * V x| ≤ c * ((2 * K + K ^ 2) * ρ ^ 3) := by
    have := hprod (V x) (V x) (u x - V x) (u x - V x) hV hV hw hw
    simp only [add_sub_cancel] at this
    rw [show P.q x * u x * u x - P.q x * V x * V x = P.q x * (u x * u x - V x * V x) by ring,
      abs_mul]
    exact mul_le_mul hq this (abs_nonneg _) hc
  have hsum : |(∑ i, ∑ j, P.A i j x * pd i u x * pd j u x) -
      ∑ i, ∑ j, P.A i j x * pd i V x * pd j V x| ≤ 9 * (c * ((2 * K + K ^ 2) * ρ ^ 3)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, P.A i j x * pd i u x * pd j u x - ∑ j, P.A i j x * pd i V x * pd j V x|
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, c * ((2 * K + K ^ 2) * ρ ^ 3) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
      _ = _ := by simp; ring
  rw [bBil, bBil]
  calc |(∑ i, ∑ j, P.A i j x * pd i u x * pd j u x) + P.q x * u x * u x -
        ((∑ i, ∑ j, P.A i j x * pd i V x * pd j V x) + P.q x * V x * V x)|
      = |((∑ i, ∑ j, P.A i j x * pd i u x * pd j u x) -
          ∑ i, ∑ j, P.A i j x * pd i V x * pd j V x) +
          (P.q x * u x * u x - P.q x * V x * V x)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 9 * (c * ((2 * K + K ^ 2) * ρ ^ 3)) + c * ((2 * K + K ^ 2) * ρ ^ 3) := add_le_add hsum hqt
    _ = _ := by ring


open MeasureTheory in
/-- **Lemma E** (single-integral form): for `u` within `Kρ²` of `V` in `C¹` and `|v₀| ≤ S` on `Q`,
`|∫_Q (B_P(u) − B_P(V)) v₀| ≤ 10 c (2K + K²) ρ³ S |Q|`. -/
theorem lemmaE {a M : ℝ} (ha : 0 < a) {P : QGCoeff} (hP : QGClass a M P) {u V v₀ : R3 → ℝ}
    {K ρ S : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hV : C3Le V ρ)
    (hb : ∀ x, |u x - V x| ≤ K * ρ ^ 2 ∧ ∀ j, |pd j u x - pd j V x| ≤ K * ρ ^ 2)
    (hS : ∀ x ∈ cubeQ, |v₀ x| ≤ S) :
    |∫ x in cubeQ, (bForm P u x - bBil P V V x) * v₀ x| ≤
      10 * (CW * |M|) * (2 * K + K ^ 2) * ρ ^ 3 * S * volume.real cubeQ := by
  have hc : 0 ≤ CW * |M| := mul_nonneg CW_nonneg (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const volume_cubeQ_lt_top fun x hx => ?_
  have hxc := cubeQ_subset_cubeQc hx
  rw [Real.norm_eq_abs, abs_mul, bForm_eq_bBil P u hx]
  refine mul_le_mul (abs_bBil_sub_le hc hK hρ hρ1 (fun i j => abs_entry_le ha (hP.2.1 i j) x)
    (abs_entry_le ha hP.2.2 x) (abs_le_of_C3Le hV hxc) (abs_pd_le_of_C3Le hV hxc) (hb x).1
    (hb x).2) (hS x hx) (abs_nonneg _) (by positivity)

/-! ### Linear combinations of data -/

lemma pd_lin {f g : R3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (s t : ℝ)
    (i : Fin 3) : pd i (fun x => s * f x + t * g x) = fun x => s * pd i f x + t * pd i g x := by
  have h1 : Differentiable ℝ (fun x => s * f x) := (differentiable_const s).mul hf
  have h2 : Differentiable ℝ (fun x => t * g x) := (differentiable_const t).mul hg
  rw [pd_add i h1 h2, pd_const_mul s hf, pd_const_mul t hg]

lemma isEntireHarmonic_lin {f g : R3 → ℝ} (hf : IsEntireHarmonic f) (hg : IsEntireHarmonic g)
    (s t : ℝ) : IsEntireHarmonic (fun x => s * f x + t * g x) := by
  refine ⟨(contDiff_const.mul hf.1).add (contDiff_const.mul hg.1), fun x => ?_⟩
  have h2f : ContDiff ℝ 2 f := hf.1.of_le (by norm_num)
  have h2g : ContDiff ℝ 2 g := hg.1.of_le (by norm_num)
  rw [lap_add (contDiff_const.mul h2f) (contDiff_const.mul h2g), lap_const_mul s h2f,
    lap_const_mul t h2g]
  simp [hf.2 x, hg.2 x]

lemma c3Le_lin {f g : R3 → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) {ρ ρ' : ℝ}
    (hfρ : C3Le f ρ) (hgρ : C3Le g ρ') (s t : ℝ) :
    C3Le (fun x => s * f x + t * g x) (|s| * ρ + |t| * ρ') := by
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

lemma c3Le_mono {f : R3 → ℝ} {ρ ρ' : ℝ} (h : C3Le f ρ) (hle : ρ ≤ ρ') : C3Le f ρ' :=
  fun x hx n hn => (h x hx n hn).trans hle

/-- Polarization, pointwise: `B(εv₁ + εv₂) − B(εv₁ − εv₂) = 4ε² B(v₁, v₂)` for symmetric `A`. -/
lemma bBil_polar {P : QGCoeff} (hsym : ∀ i j, P.A i j = P.A j i) {f g : R3 → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (ε : ℝ) (x : R3) :
    bBil P (fun y => ε * f y + ε * g y) (fun y => ε * f y + ε * g y) x -
      bBil P (fun y => ε * f y + -ε * g y) (fun y => ε * f y + -ε * g y) x =
      4 * ε ^ 2 * bBil P f g x := by
  simp only [bBil, pd_lin hf hg]
  have hswap : (∑ i, ∑ j, P.A i j x * pd i g x * pd j f x) =
      ∑ i, ∑ j, P.A i j x * pd i f x * pd j g x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]; ring
  have expand : (∑ i, ∑ j, P.A i j x * (ε * pd i f x + ε * pd i g x) *
        (ε * pd j f x + ε * pd j g x)) -
      (∑ i, ∑ j, P.A i j x * (ε * pd i f x + -ε * pd i g x) * (ε * pd j f x + -ε * pd j g x)) =
      2 * ε ^ 2 * (∑ i, ∑ j, P.A i j x * pd i f x * pd j g x) +
        2 * ε ^ 2 * (∑ i, ∑ j, P.A i j x * pd i g x * pd j f x) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hswap] at expand
  linear_combination expand


/-! ### Lemma P -/

lemma isCompact_cubeQc : IsCompact cubeQc := by rw [cubeQc_eq_Icc]; exact isCompact_Icc

lemma continuous_entry {a M : ℝ} {P : QGCoeff} (hP : QGClass a M P) :
    (∀ i j, Continuous (P.A i j)) ∧ Continuous P.q :=
  ⟨fun i j => (hP.2.1 i j).1.continuous, hP.2.2.1.continuous⟩

lemma continuousOn_bForm {a M : ℝ} {P : QGCoeff} (hP : QGClass a M P) {u : R3 → ℝ}
    (hu : ContDiffOn ℝ 2 u cubeQc) : ContinuousOn (bForm P u) cubeQc := by
  have hc := continuous_entry hP
  unfold bForm
  refine ContinuousOn.add (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((hc.1 i j).continuousOn.mul (continuousOn_pdW hu i)).mul (continuousOn_pdW hu j))
    (hc.2.continuousOn.mul (hu.continuousOn.pow 2))

lemma continuous_bBil {a M : ℝ} {P : QGCoeff} (hP : QGClass a M P) {f g : R3 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) : Continuous (bBil P f g) := by
  have hc := continuous_entry hP
  have hf' : ∀ i, Continuous (pd i f) := fun i => (differentiable_pd hf i).continuous
  have hg' : ∀ i, Continuous (pd i g) := fun i => (differentiable_pd hg i).continuous
  unfold bBil
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hc.1 i j).mul (hf' i)).mul (hg' j)).add ((hc.2.mul hf.continuous).mul hg.continuous)

lemma integrableOn_cubeQ_of_continuousOn {g : R3 → ℝ} (hg : ContinuousOn g cubeQc) :
    MeasureTheory.IntegrableOn g cubeQ :=
  (hg.integrableOn_compact isCompact_cubeQc).mono_set cubeQ_subset_cubeQc

/-- The trilinear form `I_P(v₀, v₁, v₂) = ∫_Q B_P(v₁, v₂) v₀`. -/
def trilin (P : QGCoeff) (v₀ v₁ v₂ : R3 → ℝ) : ℝ := ∫ x in cubeQ, bBil P v₁ v₂ x * v₀ x

open MeasureTheory in
/-- **Lemma P** (real data). Under `D(δ)`, for entire harmonic `v₁, v₂` with `C³` size `≤ ρ` and a
scale `ε > 0` with `2ερ ≤ min(ρ₁, ρ₀)`, the trilinear forms of `P₁, P₂` against a harmonic `v₀`
with `|v₀| ≤ S` on `Q` satisfy `4ε²|ΔI| ≤ 2δ‖v₀‖_{L²(∂Q)} + 4E(2ερ)³S`. `ρ₁` and `E` depend only
on `a, M, r₀`. -/
theorem lemmaP {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∃ E : ℝ, 0 ≤ E ∧ ∀ P₁ P₂ : QGCoeff, QGClass a M P₁ → QGClass a M P₂ →
      ∀ ρ₀ δ : ℝ, 0 ≤ δ → QGDataClose ρ₀ r₀ δ P₁ P₂ →
      ∀ v₁ v₂ : R3 → ℝ, IsEntireHarmonic v₁ → IsEntireHarmonic v₂ →
      ∀ ρ ε : ℝ, 0 ≤ ρ → 0 < ε → C3Le v₁ ρ → C3Le v₂ ρ → 2 * ε * ρ ≤ ρ₁ → 2 * ε * ρ ≤ ρ₀ →
      ∀ (v₀ : R3 → ℝ) (S : ℝ), ContDiff ℝ 2 v₀ → (∀ x, lap v₀ x = 0) →
        (∀ x ∈ cubeQ, |v₀ x| ≤ S) →
        4 * ε ^ 2 * |trilin P₁ v₀ v₁ v₂ - trilin P₂ v₀ v₁ v₂| ≤
          2 * δ * √(faceL2Sq v₀) + 4 * E * (2 * ε * ρ) ^ 3 * S := by
  obtain ⟨ρ₁, hρ₁, hρ₁1, K, hK, hE0⟩ := exists_isSmallSol_C3_bound ha ha2 M hr₀
  set E := 10 * (CW * |M|) * (2 * K + K ^ 2) * volume.real cubeQ
  have hE : 0 ≤ E := by have := CW_nonneg; positivity
  refine ⟨ρ₁, hρ₁, E, hE, ?_⟩
  intro P₁ P₂ hP₁ hP₂ ρ₀ δ hδ hD v₁ v₂ hv₁ hv₂ ρ ε hρ hε hv₁ρ hv₂ρ hρ₁' hρ₀' v₀ S hv₀ hharm hS
  set ρ' := 2 * ε * ρ
  have hρ' : 0 ≤ ρ' := by positivity
  -- one datum `V`: the difference of the two quadratic forms is small
  have key : ∀ V, IsEntireHarmonic V → C3Le V ρ' →
      IntegrableOn (fun x => (bBil P₁ V V x - bBil P₂ V V x) * v₀ x) cubeQ ∧
      |∫ x in cubeQ, (bBil P₁ V V x - bBil P₂ V V x) * v₀ x| ≤
        δ * √(faceL2Sq v₀) + 2 * (E * ρ' ^ 3 * S) := by
    intro V hV hVρ
    obtain ⟨u₁, hu₁, hb₁⟩ := hE0 P₁ hP₁ V hV ρ' hρ' hρ₁' hVρ
    obtain ⟨u₂, hu₂, hb₂⟩ := hE0 P₂ hP₂ V hV ρ' hρ' hρ₁' hVρ
    have hV2 : ContDiff ℝ 2 V := hV.1.of_le (by norm_num)
    have hcV₁ := continuous_bBil hP₁ hV2 hV2
    have hcV₂ := continuous_bBil hP₂ hV2 hV2
    have hcu₁ := continuousOn_bForm hP₁ hu₁.1
    have hcu₂ := continuousOn_bForm hP₂ hu₂.1
    have hc0 := hv₀.continuous.continuousOn (s := cubeQc)
    have iG : IntegrableOn (fun x => (bForm P₁ u₁ x - bForm P₂ u₂ x) * v₀ x) cubeQ :=
      integrableOn_cubeQ_of_continuousOn ((hcu₁.sub hcu₂).mul hc0)
    have iE₁ : IntegrableOn (fun x => (bForm P₁ u₁ x - bBil P₁ V V x) * v₀ x) cubeQ :=
      integrableOn_cubeQ_of_continuousOn ((hcu₁.sub hcV₁.continuousOn).mul hc0)
    have iE₂ : IntegrableOn (fun x => (bForm P₂ u₂ x - bBil P₂ V V x) * v₀ x) cubeQ :=
      integrableOn_cubeQ_of_continuousOn ((hcu₂.sub hcV₂.continuousOn).mul hc0)
    have iD : IntegrableOn (fun x => (bBil P₁ V V x - bBil P₂ V V x) * v₀ x) cubeQ :=
      integrableOn_cubeQ_of_continuousOn
      (((hcV₁.sub hcV₂).mul hv₀.continuous).continuousOn (s := cubeQc))
    refine ⟨iD, ?_⟩
    have hsplit : ∫ x in cubeQ, (bBil P₁ V V x - bBil P₂ V V x) * v₀ x =
        (∫ x in cubeQ, (bForm P₁ u₁ x - bForm P₂ u₂ x) * v₀ x) -
          (∫ x in cubeQ, (bForm P₁ u₁ x - bBil P₁ V V x) * v₀ x) +
          ∫ x in cubeQ, (bForm P₂ u₂ x - bBil P₂ V V x) * v₀ x := by
      rw [← integral_sub iG iE₁, ← integral_add (iG.fun_sub iE₁) iE₂]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring
    rw [hsplit]
    have hG := abs_pairing_le_of_dataClose hD hδ hV (c3Le_mono hVρ hρ₀') hu₁ hu₂ hv₀ hharm
    have hL₁ := lemmaE ha hP₁ hK hρ' (hρ₁'.trans hρ₁1) hVρ hb₁ hS
    have hL₂ := lemmaE ha hP₂ hK hρ' (hρ₁'.trans hρ₁1) hVρ hb₂ hS
    have e : 10 * (CW * |M|) * (2 * K + K ^ 2) * ρ' ^ 3 * S * volume.real cubeQ =
      E * ρ' ^ 3 * S := by simp only [E]; ring
    rw [e] at hL₁ hL₂
    calc _ ≤ |(∫ x in cubeQ, (bForm P₁ u₁ x - bForm P₂ u₂ x) * v₀ x) -
            (∫ x in cubeQ, (bForm P₁ u₁ x - bBil P₁ V V x) * v₀ x)| +
          |∫ x in cubeQ, (bForm P₂ u₂ x - bBil P₂ V V x) * v₀ x| := abs_add_le _ _
      _ ≤ (|∫ x in cubeQ, (bForm P₁ u₁ x - bForm P₂ u₂ x) * v₀ x| +
            |∫ x in cubeQ, (bForm P₁ u₁ x - bBil P₁ V V x) * v₀ x|) +
          |∫ x in cubeQ, (bForm P₂ u₂ x - bBil P₂ V V x) * v₀ x| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by linarith
  -- the two polarization data `ε v₁ ± ε v₂`
  have hab : |ε| * ρ + |ε| * ρ = ρ' := by rw [abs_of_pos hε]; ring
  have hab' : |ε| * ρ + |-ε| * ρ = ρ' := by rw [abs_neg, hab]
  have hplus := key _ (isEntireHarmonic_lin hv₁ hv₂ ε ε) (hab ▸ c3Le_lin hv₁.1 hv₂.1 hv₁ρ hv₂ρ ε ε)
  have hminus := key _ (isEntireHarmonic_lin hv₁ hv₂ ε (-ε))
    (hab' ▸ c3Le_lin hv₁.1 hv₂.1 hv₁ρ hv₂ρ ε (-ε))
  have hd₁ : Differentiable ℝ v₁ := hv₁.1.differentiable (by norm_num)
  have hd₂ : Differentiable ℝ v₂ := hv₂.1.differentiable (by norm_num)
  have hpol : 4 * ε ^ 2 * (trilin P₁ v₀ v₁ v₂ - trilin P₂ v₀ v₁ v₂) =
      (∫ x in cubeQ, (bBil P₁ (fun y => ε * v₁ y + ε * v₂ y) (fun y => ε * v₁ y + ε * v₂ y) x -
          bBil P₂ (fun y => ε * v₁ y + ε * v₂ y) (fun y => ε * v₁ y + ε * v₂ y) x) * v₀ x) -
        ∫ x in cubeQ, (bBil P₁ (fun y => ε * v₁ y + -ε * v₂ y) (fun y => ε * v₁ y + -ε * v₂ y) x -
          bBil P₂ (fun y => ε * v₁ y + -ε * v₂ y) (fun y => ε * v₁ y + -ε * v₂ y) x) * v₀ x := by
    have hv12 : ContDiff ℝ 2 v₁ := hv₁.1.of_le (by norm_num)
    have hv22 : ContDiff ℝ 2 v₂ := hv₂.1.of_le (by norm_num)
    have i₁ : IntegrableOn (fun x => bBil P₁ v₁ v₂ x * v₀ x) cubeQ :=
      integrableOn_cubeQ_of_continuousOn
      (((continuous_bBil hP₁ hv12 hv22).mul hv₀.continuous).continuousOn (s := cubeQc))
    have i₂ : IntegrableOn (fun x => bBil P₂ v₁ v₂ x * v₀ x) cubeQ :=
      integrableOn_cubeQ_of_continuousOn
      (((continuous_bBil hP₂ hv12 hv22).mul hv₀.continuous).continuousOn (s := cubeQc))
    rw [trilin, trilin, ← integral_sub i₁ i₂, ← integral_const_mul, ← integral_sub hplus.1 hminus.1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h1 := bBil_polar hP₁.1 hd₁ hd₂ ε x
    have h2 := bBil_polar hP₂.1 hd₁ hd₂ ε x
    linear_combination (-v₀ x) * h1 + v₀ x * h2
  have h4 : 0 ≤ 4 * ε ^ 2 := by positivity
  rw [← abs_of_nonneg h4, ← abs_mul, hpol]
  refine (abs_sub _ _).trans ?_
  linarith [hplus.2, hminus.2]

end MathlibExt.Analysis.Scattering.QuadGradForward3D
