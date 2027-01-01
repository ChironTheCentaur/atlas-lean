/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarBoxSystem3D

/-!
# Arbitrary-Scale (`L = R`) Polar Box Family and `BxR` for Tier 3 Absorption (`P3-B`)

`PolarBoxFamily3D` (#1796) fixes the box scale at `L = famL K ≤ 1/8`, so its bump gradient
`GφK` cannot be made small by sending `L = R → ∞`. Meanwhile
`ScatStarSolBound3D.starSolBoundOn_of_boxes` requires
`R ≥ solR0 Cs M (Cc + Cn + Ct) (G + Cz + C1 + C1 * τ) Co`.

Because `LocalInjectivity3D.BoxSystem K` takes `(c : ChartAt K) (F : ℝ)` and `StarSolBound` /
`NormalUpperBound` quantify `∃ F₀, ∀ F ≥ F₀, ∃ η₁ > 0, ...`, we can parameterize the polar box
family by an ARBITRARY positive box scale `R = Rof F > 0` while shrinking the height threshold to
`etaLarge K R ~ c(K) / R²`:

* **Scaled bumps (`phiScale R`, `psiScale R`):** `phiUnit (R⁻¹ • Z)` and `psiUnit (R⁻¹ • Z)` built
  from fixed unit-scale bumps on `boxSet (1/2) ⊂ boxSet (3/4) ⊂ boxSet 1`, giving EXACT `1 / R`
  gradient bounds `Gφ₁ / R` and `Gψ₁ / R` with universal constants `Gφ₁, Gψ₁`.
* **Exact `R`-independent overlap:** `PolarBoxCover3D.ovlNum = 2673` holds for EVERY `R > 0`.
* **Exact `R`-independent Christoffel & coefficient bounds:** `etaLarge K R ≤ etaChr K / (2 R + 1)`
  keeps every box point inside the same reference set `refSet (etaChr K) (chrX K) (chrY K)`, so
  `X0K K`, `X1K K`, `famA K`, and `famM K` are completely independent of `R`.
* **`BxR K Rof δ : BoxSystem K` and `hZero_BxR`:** `HZero K (BxR K Rof δ)` holds with
  `F₀ = 1`, `η₁ = 1`, and `Λ = ovlNum = 2673` (independent of `K`, `F`, `Rof`, `δ`).

No mathematical novelty is claimed; this is the large-`R` box scaling of Stefanov–Uhlmann–Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PolarBoxLargeScale3D

open Real MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt BoxData BoxSystem)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc Ψ pullMetric region s₀)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet BoxScalar PolarBoxData
  a1C a2C bC)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.PolarBoxData (ofPointwise)
open MathlibExt.Analysis.Scattering.BoxDataTransport3D (sT AffBox)
open MathlibExt.Analysis.Scattering.BoxChainPolar3D (PolarBoxFamily polarAff polarAff_map
  s_eq_of_place)
open MathlibExt.Analysis.Scattering.BendPositivity3D (budK1 budK2 placeP placeSig etaY
  contDiff_bumpBox abs_bumpBox_le exists_fderiv_bumpBox_le mem_boxSet_of_bumpBox_ne
  bumpBox_eq_one polarBox_mem_region_class xc_le_of_region ρc_le_of_region coef_le)
open MathlibExt.Analysis.Scattering.PolarBoxOne3D (phi0 psi0 phi0_mul_psi0)
open MathlibExt.Analysis.Scattering.PolarBoxCover3D (rowT ctrOf xc_ctrOf rowT_pos
  exists_ctr_cover ctr_level_class ovlFinset ovlNum card_ovlFinset_le mem_ovlFinset)
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (boxH1 chrSig chrSig_nonneg etaChr
  etaChr_pos chrX chrY X0K X1K chr_pt_class famEps famEta famEta_facts famEta_pos famA famSet
  famM famM_pos bend_floor_at ynorm_le_of_region)
open MathlibExt.Analysis.Scattering.PolarBoxSystem3D (emptyBoxData boxA hm1_one_le
  tsum_boxA_sq_le)
open MathlibExt.Analysis.Scattering.HeadlineInputReductions3D (HZeroBoxes hZero_of_boxes)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)

/-! ## 1. Unit-scale bumps and exact `1 / R` scaled bumps -/

/-- Unit-scale inner bump on `boxSet (1/2) ⊂ boxSet (3/4)`. -/
def phiUnit : E3 → ℝ := phi0 (L := 1) one_pos

/-- Unit-scale outer bump on `boxSet (3/4) ⊂ boxSet 1`. -/
def psiUnit : E3 → ℝ := psi0 (L := 1) one_pos

/-- Universal gradient bound of `phiUnit`. -/
def GφUnit : ℝ := (exists_fderiv_bumpBox_le (a := (1 : ℝ) / 2) (b := 3 * 1 / 4)
  (by norm_num) (by norm_num)).choose

/-- Universal gradient bound of `psiUnit`. -/
def GψUnit : ℝ := (exists_fderiv_bumpBox_le (a := 3 * (1 : ℝ) / 4) (b := 1)
  (by norm_num) (by norm_num)).choose

lemma GφUnit_spec (Z : E3) : ‖fderiv ℝ phiUnit Z‖ ≤ GφUnit :=
  (exists_fderiv_bumpBox_le (a := (1 : ℝ) / 2) (b := 3 * 1 / 4)
    (by norm_num) (by norm_num)).choose_spec Z

lemma GψUnit_spec (Z : E3) : ‖fderiv ℝ psiUnit Z‖ ≤ GψUnit :=
  (exists_fderiv_bumpBox_le (a := 3 * (1 : ℝ) / 4) (b := 1)
    (by norm_num) (by norm_num)).choose_spec Z

lemma GφUnit_nonneg : 0 ≤ GφUnit := (norm_nonneg _).trans (GφUnit_spec 0)

lemma GψUnit_nonneg : 0 ≤ GψUnit := (norm_nonneg _).trans (GψUnit_spec 0)

/-- Inner bump scaled to box radius `R`: `φ_R(Z) = phiUnit (R⁻¹ • Z)`. -/
def phiScale (R : ℝ) (Z : E3) : ℝ := phiUnit (R⁻¹ • Z)

/-- Outer bump scaled to box radius `R`: `ψ_R(Z) = psiUnit (R⁻¹ • Z)`. -/
def psiScale (R : ℝ) (Z : E3) : ℝ := psiUnit (R⁻¹ • Z)

lemma contDiff_phiScale (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (phiScale R) :=
  (contDiff_bumpBox _ _).comp (contDiff_id.const_smul R⁻¹)

lemma contDiff_psiScale (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (psiScale R) :=
  (contDiff_bumpBox _ _).comp (contDiff_id.const_smul R⁻¹)

lemma abs_phiScale_le (R : ℝ) (Z : E3) : |phiScale R Z| ≤ 1 :=
  abs_bumpBox_le _ _ _

lemma abs_psiScale_le (R : ℝ) (Z : E3) : |psiScale R Z| ≤ 1 :=
  abs_bumpBox_le _ _ _

lemma phiScale_mul_psiScale (R : ℝ) (Z : E3) :
    phiScale R Z * psiScale R Z = phiScale R Z :=
  phi0_mul_psi0 one_pos (R⁻¹ • Z)

lemma mem_boxSet_of_psiScale_ne {R : ℝ} (hR : 0 < R) {Z : E3} (h : psiScale R Z ≠ 0) :
    Z ∈ boxSet R := by
  have h1 : R⁻¹ • Z ∈ boxSet 1 := mem_boxSet_of_bumpBox_ne _ _ h
  intro i
  have hi := h1 i
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hR] at hi
  rwa [inv_mul_le_iff₀ hR, mul_one] at hi

lemma phiScale_eq_one {R : ℝ} (hR : 0 < R) {Z : E3} (hZ : Z ∈ boxSet (R / 2)) :
    phiScale R Z = 1 := by
  apply bumpBox_eq_one
  intro i
  have hi := hZ i
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hR]
  rw [inv_mul_le_iff₀ hR]
  linarith

private lemma fderiv_comp_inv_smul {f : E3 → ℝ} (hf : Differentiable ℝ f) {R G : ℝ}
    (hR : 0 < R) (hG : ∀ W, ‖fderiv ℝ f W‖ ≤ G) (Z : E3) :
    ‖fderiv ℝ (fun W : E3 => f (R⁻¹ • W)) Z‖ ≤ G / R := by
  set L : E3 →L[ℝ] E3 := R⁻¹ • ContinuousLinearMap.id ℝ E3
  have hL : HasFDerivAt (fun W : E3 => R⁻¹ • W) L Z := (hasFDerivAt_id Z).const_smul R⁻¹
  have hcomp : HasFDerivAt (fun W : E3 => f (R⁻¹ • W)) ((fderiv ℝ f (R⁻¹ • Z)).comp L) Z :=
    (hf (R⁻¹ • Z)).hasFDerivAt.comp Z hL
  rw [hcomp.fderiv]
  have hLn : ‖L‖ ≤ R⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hR.le) fun v => ?_
    simp [L, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
  calc ‖(fderiv ℝ f (R⁻¹ • Z)).comp L‖
      ≤ ‖fderiv ℝ f (R⁻¹ • Z)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ G * R⁻¹ := mul_le_mul (hG _) hLn (norm_nonneg _) ((norm_nonneg _).trans (hG 0))
    _ = G / R := (div_eq_mul_inv G R).symm

/-- **Exact `1 / R` gradient bound for `phiScale R`.** -/
theorem norm_fderiv_phiScale_le {R : ℝ} (hR : 0 < R) (Z : E3) :
    ‖fderiv ℝ (phiScale R) Z‖ ≤ GφUnit / R :=
  fderiv_comp_inv_smul ((contDiff_bumpBox _ _).differentiable (by simp)) hR GφUnit_spec Z

/-- **Exact `1 / R` gradient bound for `psiScale R`.** -/
theorem norm_fderiv_psiScale_le {R : ℝ} (hR : 0 < R) (Z : E3) :
    ‖fderiv ℝ (psiScale R) Z‖ ≤ GψUnit / R :=
  fderiv_comp_inv_smul ((contDiff_bumpBox _ _).differentiable (by simp)) hR GψUnit_spec Z

/-! ## 2. Height threshold `etaLarge K R ~ c(K) / R²` -/

section Threshold

variable (K : ChartClass)

/-- Placement budget constant `K₁` at box scale `R`. -/
def famK1R (R : ℝ) : ℝ := budK1 (1 + K.l₂) R (placeP K.rhi K.l₂) (K.rlo / 2)

/-- Placement budget constant `K₂` at box scale `R`. -/
def famK2R (R : ℝ) : ℝ := budK2 (1 + K.l₂) R (placeP K.rhi K.l₂) (K.rlo / 2)

/-- Placement height threshold at box scale `R`: scales as `O(1 / R²)`. -/
def etaPlaceR (R : ℝ) : ℝ :=
  min (min (famEps K / (famK1R K R + 1))
      (famEps K ^ 2 / (famK2R K R ^ 2 * placeSig K.rlo K.rhi K.dlo K.l₂ + 1)))
    (min (1 / (4 * (1 + K.l₂) * R + 1))
      (min (K.rlo / (K.lw + 1)) (etaChr K / (2 * R + 1))))

/-- **Large-scale height threshold** `etaLarge K R ≤ famEta K` for arbitrary box scale `R > 0`. -/
def etaLarge (R : ℝ) : ℝ := min (famEta K) (etaPlaceR K R)

variable {K}

lemma etaLarge_le_famEta (R : ℝ) : etaLarge K R ≤ famEta K := min_le_left _ _

lemma etaLarge_pos {R : ℝ} (hR : 0 < R) : 0 < etaLarge K R := by
  have hf : 0 < famEta K := famEta_pos K.d_ceiling
  have hr := K.rlo_pos
  have hw := K.lw_pos
  have hl := K.l₂_pos
  have hσ : 0 ≤ placeSig K.rlo K.rhi K.dlo K.l₂ := chrSig_nonneg (K := K)
  have hK1 : 0 ≤ famK1R K R := by
    unfold famK1R budK1 placeP
    have : 0 ≤ K.rhi := K.rlo_pos.le.trans K.rlo_le
    positivity
  have hE : 0 < famEps K := by unfold famEps; positivity
  have hP : 0 < etaPlaceR K R := by
    unfold etaPlaceR
    refine lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity)
        (lt_min (by positivity) (div_pos (etaChr_pos (K := K)) (by positivity))))
  exact lt_min hf hP

private lemma le_of_le_div_add_one {η a b : ℝ} (hη : 0 ≤ η) (hb : 0 ≤ b) (h : η ≤ a / (b + 1)) :
    η * b ≤ a := by
  have h' := (le_div_iff₀ (by linarith : 0 < b + 1)).1 h
  nlinarith

theorem etaLarge_facts {R η : ℝ} (hR : 0 < R) (hη0 : 0 ≤ η) (hη : η ≤ etaLarge K R) :
    η * famK1R K R ≤ famEps K ∧
    famK2R K R ^ 2 * (placeSig K.rlo K.rhi K.dlo K.l₂ * η) ≤ famEps K ^ 2 ∧
    4 * ((1 + K.l₂) * η) * R ≤ 1 ∧ K.lw * η ≤ K.rlo ∧
    2 * η * R ≤ etaChr K ∧
    η ≤ etaY K.rlo K.dlo K.l₂ ∧ η ≤ K.rlo / 2 ∧ η ≤ etaChr K := by
  have hf := famEta_facts hη0 (hη.trans (etaLarge_le_famEta R))
  have hP : η ≤ etaPlaceR K R := hη.trans (min_le_right _ _)
  have hl := K.l₂_pos
  have hσ : 0 ≤ placeSig K.rlo K.rhi K.dlo K.l₂ := chrSig_nonneg (K := K)
  have hK1 : 0 ≤ famK1R K R := by
    unfold famK1R budK1 placeP
    have : 0 ≤ K.rhi := K.rlo_pos.le.trans K.rlo_le
    positivity
  refine ⟨le_of_le_div_add_one hη0 hK1 (hP.trans ((min_le_left _ _).trans (min_le_left _ _))),
    ?_, ?_, ?_, ?_, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩
  · have := le_of_le_div_add_one hη0 (by positivity)
      (hP.trans ((min_le_left _ _).trans (min_le_right _ _)))
    nlinarith
  · have := le_of_le_div_add_one hη0 (by positivity)
      (hP.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith
  · have := le_of_le_div_add_one hη0 K.lw_pos.le
      (hP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    nlinarith
  · have := le_of_le_div_add_one hη0 (by positivity)
      (hP.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    nlinarith

end Threshold

/-! ## 3. The scale-`R` polar box family and its facts -/

section FamilyR

variable {K : ChartClass}

/-- Kept grid indices at scale `R` and height cut `δ`. -/
def GoodR (c : ChartAt K) (R δ : ℝ) (k : ℕ × ℤ × ℤ) : Prop :=
  ctrOf c.rr c.d c.η R k ∈ region c.O c.rr c.d c.η (K.l₂ * c.η) ∧
    ‖Ψ c.O c.rr c.d c.η (ctrOf c.rr c.d c.η R k)‖ <
      c.rr + K.l₂ * c.η - K.lw * c.η / 6 ∧
    xc c.rr c.d c.η (ctrOf c.rr c.d c.η R k) ≤ 2 * δ

lemma GoodR.row_pos {c : ChartAt K} {R δ : ℝ} {k : ℕ × ℤ × ℤ} (hk : GoodR c R δ k) : 0 < k.1 := by
  rcases Nat.eq_zero_or_pos k.1 with h | h
  · exfalso
    have h0 : rowT R k.1 = 0 := by simp [rowT, h]
    have := hk.1.1
    rw [xc_ctrOf c.s₀_pos k (by rw [h0])] at this
    linarith
  · exact h

lemma GoodR.xc_eq {c : ChartAt K} {R δ : ℝ} (hR : 0 < R) {k : ℕ × ℤ × ℤ} (hk : GoodR c R δ k) :
    xc c.rr c.d c.η (ctrOf c.rr c.d c.η R k) = rowT R k.1 :=
  xc_ctrOf c.s₀_pos k (rowT_pos hR hk.row_pos).le

lemma GoodR.boxScalar {c : ChartAt K} {R δ : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {k : ℕ × ℤ × ℤ} (hk : GoodR c R δ k) :
    BoxScalar (ρc c.rr c.d c.η (ctrOf c.rr c.d c.η R k))
      (xc c.rr c.d c.η (ctrOf c.rr c.d c.η R k)) R := by
  have hf := etaLarge_facts hR c.η_pos.le hη
  have hx := xc_le_of_region (O := c.O) c.mem.rr_pos.le c.mem.d_pos.le c.s₀_pos hk.1
  refine ⟨hk.1.1, ?_, hR.le, ?_⟩
  · rw [PolarCapScatChart3D.ρc_eq]; linarith [c.s₀_pos]
  · have : 4 * xc c.rr c.d c.η (ctrOf c.rr c.d c.η R k) * R ≤
        4 * ((1 + K.l₂) * c.η) * R := by gcongr; linarith
    linarith [hf.2.2.1]

theorem GoodR.place {c : ChartAt K} {R δ : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {k : ℕ × ℤ × ℤ} (hk : GoodR c R δ k) :
    ∀ Z ∈ boxSet R, polarBox c.rr c.d c.η (ctrOf c.rr c.d c.η R k) Z ∈ c.ch.region := by
  have hf := etaLarge_facts hR c.η_pos.le hη
  have hm := c.mem
  intro Z hZ
  exact polarBox_mem_region_class K.rlo_pos hm.rr_mem.1 hm.rr_mem.2 K.dlo_pos hm.d_mem.1
    hm.d_le_one K.l₂_pos.le K.lw_pos.le hR.le c.η_pos.le hf.2.2.2.2.2.1
    hf.2.2.2.2.2.2.1 (by nlinarith [hf.2.2.2.1, hm.rr_mem.1, K.lw_pos, K.rlo_pos])
    hf.2.2.1 hf.1 hf.2.1 hk.1 hk.2.1 hZ

theorem GoodR.data {c : ChartAt K} {R δ : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {k : ℕ × ℤ × ℤ} (hk : GoodR c R δ k) :
    PolarBoxData c.O c.rr c.d c.η c.G (ctrOf c.rr c.d c.η R k) R (K.r - 2)
      ((polarAff (hk.boxScalar hR hη)).jac ^ (1 / 2 : ℝ)) (X0K K) (X1K K)
      (GφUnit / R) (GψUnit / R)
      (sT c.ch K.r (polarAff (hk.boxScalar hR hη))) (phiScale R) (psiScale R) := by
  have hf := etaLarge_facts hR c.η_pos.le hη
  have hb := hk.boxScalar hR hη
  have hx := xc_le_of_region (O := c.O) c.mem.rr_pos.le c.mem.d_pos.le c.s₀_pos hk.1
  have hηc : c.η ≤ etaChr K := hf.2.2.2.2.2.2.2
  have hηf : c.η ≤ famEta K := hη.trans (etaLarge_le_famEta R)
  refine ofPointwise hb (Real.rpow_pos_of_pos (polarAff hb).jac_pos _).ne'
    (s_eq_of_place hb (hk.place hR hη)) (X := chrX K) (Ymax := chrY K) ?_ ?_
    (chr_pt_class c hηc)
    ((contDiff_phiScale R).of_le (by simp)) (abs_phiScale_le R)
    (norm_fderiv_phiScale_le hR)
    ((contDiff_psiScale R).of_le (by simp)) (abs_psiScale_le R)
    (norm_fderiv_psiScale_le hR)
    (fun Z h => mem_boxSet_of_psiScale_ne hR h) (phiScale_mul_psiScale R)
  · unfold chrX
    have : xc c.rr c.d c.η (ctrOf c.rr c.d c.η R k) ≤ (1 + K.l₂) * etaChr K := by
      have := K.l₂_pos; nlinarith
    linarith
  · have hy := ynorm_le_of_region hηf hk.1
    have hy2 : √(chrSig K * c.η) ≤ √(chrSig K * etaChr K) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hηc chrSig_nonneg)
    have hs2 : √2 ≤ 2 := by
      rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hxp := hk.1.1
    have h3 : √2 * xc c.rr c.d c.η (ctrOf c.rr c.d c.η R k) * R ≤
        (1 + K.l₂) * etaChr K := by
      have hx' : xc c.rr c.d c.η (ctrOf c.rr c.d c.η R k) ≤ (1 + K.l₂) * c.η := by linarith
      have h1 : √2 * xc c.rr c.d c.η (ctrOf c.rr c.d c.η R k) * R ≤
          2 * ((1 + K.l₂) * c.η) * R := by gcongr
      have h2 : 2 * ((1 + K.l₂) * c.η) * R = (1 + K.l₂) * (2 * c.η * R) := by ring
      have h3' : (1 + K.l₂) * (2 * c.η * R) ≤ (1 + K.l₂) * etaChr K :=
        mul_le_mul_of_nonneg_left hf.2.2.2.2.1 (by linarith [K.l₂_pos])
      linarith
    unfold chrY; linarith

/-- **The scale-`R` polar box family** with exact `Gφ = GφUnit / R`, `Gψ = GψUnit / R`. -/
@[reducible] def familyR (c : ChartAt K) {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    (F : ℝ) (hF : 0 < F) (δ : ℝ) : PolarBoxFamily c F where
  ι := {k : ℕ × ℤ × ℤ // GoodR c R δ k}
  hF := hF
  φ₀ := phiScale R
  ψ₀ := psiScale R
  hφ₀ := contDiff_phiScale R
  L := R
  q := K.r - 2
  σ j := (polarAff (j.2.boxScalar hR hη)).jac ^ (1 / 2 : ℝ)
  X0 := X0K K
  X1 := X1K K
  Gφ := GφUnit / R
  Gψ := GψUnit / R
  ctr j := ctrOf c.rr c.d c.η R j.1
  hb j := j.2.boxScalar hR hη
  place j := j.2.place hR hη
  data j := j.2.data hR hη
  h1L2 _ v := boxH1 v
  h1L2_nonneg _ _ := Real.sqrt_nonneg _

/-- Facts exported by `familyR` at arbitrary scale `R > 0`. -/
structure FamilyRFacts {c : ChartAt K} {F : ℝ} (P : PolarBoxFamily c F) (R δ : ℝ) : Prop where
  countable : Countable P.ι
  covers : ∀ w ∈ famSet c δ, ∃ j, (P.box j).χ w = 1
  overlap : ∀ w, {j | P.ψ₀ ((P.box j).B.inv w) ≠ 0}.ncard ≤ ovlNum
  overlap_fin : ∀ w, {j | P.ψ₀ ((P.box j).B.inv w) ≠ 0}.Finite
  x_small : ∀ j, xc c.rr c.d c.η (P.ctr j) ≤ 2 * δ
  L_eq : P.L = R
  q_eq : P.q = K.r - 2
  h1_pin : ∀ j v, P.h1L2 j v = boxH1 v
  X0_eq : P.X0 = X0K K
  X1_eq : P.X1 = X1K K
  Gφ_eq : P.Gφ = GφUnit / R
  Gψ_eq : P.Gψ = GψUnit / R
  coef_le : ∀ j, |a1C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (P.ctr j)| +
    |a2C c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (P.ctr j)| +
    |bC c.rr c.d c.η (pullMetric c.O c.rr c.d c.η c.G) (P.ctr j)| ≤ famA K

theorem familyR_χ_eq_one {c : ChartAt K} {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    (F : ℝ) (hF0 : 0 < F) {δ : ℝ} {k : ℕ × ℤ × ℤ} (hk : GoodR c R δ k)
    {Z : E3} (hZ : Z ∈ boxSet (R / 2)) :
    ((familyR c hR hη F hF0 δ).box (Subtype.mk k hk)).χ
      (polarBox c.rr c.d c.η (ctrOf c.rr c.d c.η R k) Z) = 1 := by
  have h := MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_map
    (familyR c hR hη F hF0 δ) (Subtype.mk k hk)
  rw [MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_χ]
  have e : ((familyR c hR hη F hF0 δ).box (Subtype.mk k hk)).B.inv
      (polarBox c.rr c.d c.η (ctrOf c.rr c.d c.η R k) Z) = Z := by
    have h' : polarBox c.rr c.d c.η (ctrOf c.rr c.d c.η R k) Z =
        ((familyR c hR hη F hF0 δ).box (Subtype.mk k hk)).B.map Z := by rw [h]
    rw [h']; exact AffBox.inv_map _ Z
  rw [e]
  exact phiScale_eq_one hR hZ

/-- **All cover, overlap (`≤ 2673`), gradient (`GφUnit / R`), and Christoffel facts for
`familyR`.** -/
theorem familyR_facts (c : ChartAt K) {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    (F : ℝ) (hF : 1 ≤ F) (δ : ℝ) (_hδ : 0 < δ) :
    FamilyRFacts (familyR c hR hη F (one_pos.trans_le hF) δ) R δ := by
  have hF0 : 0 < F := one_pos.trans_le hF
  have hf := etaLarge_facts hR c.η_pos.le hη
  have hm := c.mem
  have hs := c.s₀_pos
  set P := familyR c hR hη F hF0 δ with hP
  have hmapinv : ∀ (j : P.ι) (w : E3),
      polarBox c.rr c.d c.η (P.ctr j) ((P.box j).B.inv w) = w := by
    intro j w
    rw [← MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_map P j]
    exact AffBox.map_inv' _ w
  refine
    { countable := by
        change Countable {k : ℕ × ℤ × ℤ // GoodR c R δ k}; infer_instance
      covers := ?_
      overlap := ?_
      overlap_fin := ?_
      x_small := fun j => j.2.2.2
      L_eq := rfl
      q_eq := rfl
      h1_pin := fun _ _ => rfl
      X0_eq := rfl
      X1_eq := rfl
      Gφ_eq := rfl
      Gψ_eq := rfl
      coef_le := ?_ }
  · rintro w ⟨hw, hlev, hxδ⟩
    have hx0 : 0 < xc c.rr c.d c.η w := hw.1
    have hxw := xc_le_of_region (O := c.O) hm.rr_pos.le hm.d_pos.le hs hw
    have hxL : xc c.rr c.d c.η w * R ≤ 4 := by nlinarith [hf.2.2.1]
    obtain ⟨k, hk0, htx, -, Z, hZ, hwZ⟩ := exists_ctr_cover hs hR hx0 hxL
    have hxc := xc_ctrOf hs k (rowT_pos hR hk0).le
    have hZL : Z ∈ boxSet R := fun i => (hZ i).trans (by linarith)
    have hlev' : ‖Ψ c.O c.rr c.d c.η w‖ < c.rr + K.l₂ * c.η - K.lw * c.η / 3 := by linarith
    have ht : 0 < xc c.rr c.d c.η (ctrOf c.rr c.d c.η R k) := by
      rw [hxc]; exact rowT_pos hR hk0
    have htx' : xc c.rr c.d c.η (ctrOf c.rr c.d c.η R k) ≤ xc c.rr c.d c.η w := by
      rw [hxc]; exact htx
    obtain ⟨hlc, hrc⟩ := ctr_level_class (O := c.O) K.rlo_pos hm.rr_mem.1 hm.rr_mem.2 K.dlo_pos
      hm.d_mem.1 hm.d_le_one K.l₂_pos.le K.lw_pos.le
      (by linarith [K.lateral_room, K.lt_pos, K.lw_pos]) hR.le c.η_pos.le hf.2.2.2.2.2.1
      hf.2.2.2.2.2.2.1 hf.2.2.1 hf.1 hf.2.1 hwZ hw hlev' ht htx' hZL
    have hgood : GoodR c R δ k := ⟨hrc, hlc, by rw [hxc]; linarith⟩
    refine ⟨Subtype.mk k hgood, ?_⟩
    rw [← hwZ]
    exact familyR_χ_eq_one hR hη F hF0 hgood hZ
  · intro w
    have hsub : Subtype.val '' {j : P.ι | P.ψ₀ ((P.box j).B.inv w) ≠ 0} ⊆
        ↑(ovlFinset R (xc c.rr c.d c.η w) w) := by
      rintro _ ⟨j, hj, rfl⟩
      have hZ : (P.box j).B.inv w ∈ boxSet R := mem_boxSet_of_psiScale_ne hR hj
      have hb := j.2.boxScalar hR hη
      have hsmall := hb.small
      rw [j.2.xc_eq hR] at hsmall
      exact mem_ovlFinset hs hR j.2.row_pos hsmall hZ (hmapinv j w)
    have hinj : Set.InjOn (Subtype.val : {k // GoodR c R δ k} → ℕ × ℤ × ℤ)
        {j : P.ι | P.ψ₀ ((P.box j).B.inv w) ≠ 0} :=
      Subtype.val_injective.injOn
    rw [← Set.InjOn.ncard_image hinj]
    calc (Subtype.val '' {j : P.ι | P.ψ₀ ((P.box j).B.inv w) ≠ 0}).ncard
        ≤ (↑(ovlFinset R (xc c.rr c.d c.η w) w) : Set (ℕ × ℤ × ℤ)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (ovlFinset R (xc c.rr c.d c.η w) w).card := Set.ncard_coe_finset _
      _ ≤ ovlNum := card_ovlFinset_le _ _ _
  · intro w
    have hsub : Subtype.val '' {j : P.ι | P.ψ₀ ((P.box j).B.inv w) ≠ 0} ⊆
        ↑(ovlFinset R (xc c.rr c.d c.η w) w) := by
      rintro _ ⟨j, hj, rfl⟩
      have hZ : (P.box j).B.inv w ∈ boxSet R := mem_boxSet_of_psiScale_ne hR hj
      have hb := j.2.boxScalar hR hη
      have hsmall := hb.small
      rw [j.2.xc_eq hR] at hsmall
      exact mem_ovlFinset hs hR j.2.row_pos hsmall hZ (hmapinv j w)
    exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub)
      Subtype.val_injective.injOn
  · intro j
    have h := coef_le (P.data j) hs
    have hρ : ρc c.rr c.d c.η (P.ctr j) ≤ c.rr + K.l₂ * c.η + c.d * c.rr :=
      ρc_le_of_region (O := c.O) hm.rr_pos.le hm.d_pos.le hs j.2.1
    have hX0 : 0 ≤ X0K K := by
      have := (P.data j).chr0 0 (MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.zero_mem_boxSet
        hR.le) 0 0 0
      exact (abs_nonneg _).trans this
    have hρP : ρc c.rr c.d c.η (P.ctr j) ≤ placeP K.rhi K.l₂ := by
      unfold placeP
      have hd1 := hm.d_le_one
      have hr := hm.rr_mem.2
      have hr0 := hm.rr_pos
      have hηr : c.η ≤ c.rr := by linarith [hf.2.2.2.2.2.2.1, hm.rr_mem.1, K.rlo_pos]
      have hl := K.l₂_pos
      have h1 := mul_le_mul_of_nonneg_left (hηr.trans hr) hl.le
      have h2 := mul_le_mul hd1 hr hr0.le zero_le_one
      linarith
    unfold famA
    calc _ ≤ 3 / 2 * (ρc c.rr c.d c.η (P.ctr j) * X0K K) := h
      _ ≤ 3 / 2 * (placeP K.rhi K.l₂ * X0K K) := by gcongr

/-! ## 4. The `F`-dependent scale box system `BxR` and `HZero` -/

/-- Pointwise overlap `Σ_j χ_j(z)² ≤ ovlNum` for `familyR` at any scale `R > 0`. -/
theorem tsum_chi_sq_le_R {c : ChartAt K} {R : ℝ} (hR : 0 < R) (hη : c.η ≤ etaLarge K R)
    {F : ℝ} (hF : 1 ≤ F) {δ : ℝ} (hδ : 0 < δ) (z : E3) :
    ∑' j, ENNReal.ofReal
      (((familyR c hR hη F (one_pos.trans_le hF) δ).toBoxFamily.X j).χ z ^ 2) ≤
        (ovlNum : ℝ≥0∞) := by
  classical
  set P := familyR c hR hη F (one_pos.trans_le hF) δ with hP
  have hfa := familyR_facts c hR hη F hF δ hδ
  set S := {j | P.ψ₀ ((P.box j).B.inv z) ≠ 0} with hS
  have hfin : S.Finite := hfa.overlap_fin z
  change ∑' j : P.ι, ENNReal.ofReal ((P.box j).χ z ^ 2) ≤ _
  have hsupp : ∀ j ∉ hfin.toFinset, ENNReal.ofReal ((P.box j).χ z ^ 2) = 0 := by
    intro j hj
    have hj' : P.ψ₀ ((P.box j).B.inv z) = 0 := by simpa [S, hfin.mem_toFinset] using hj
    have hφ : (P.box j).χ z = 0 := by
      rw [MathlibExt.Analysis.Scattering.BoxChainPolar3D.PolarBoxFamily.box_χ]
      have e := phiScale_mul_psiScale R ((P.box j).B.inv z)
      change P.φ₀ _ * P.ψ₀ _ = P.φ₀ _ at e
      rw [hj', mul_zero] at e
      exact e.symm
    rw [hφ]; simp
  rw [tsum_eq_sum hsupp]
  calc ∑ j ∈ hfin.toFinset, ENNReal.ofReal ((P.box j).χ z ^ 2)
      ≤ ∑ _j ∈ hfin.toFinset, (1 : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) ((P.box j).le_one z)
    _ = (hfin.toFinset.card : ℝ≥0∞) := by simp
    _ ≤ (ovlNum : ℝ≥0∞) := by
        have h1 : hfin.toFinset.card = S.ncard := (Set.ncard_eq_toFinset_card S hfin).symm
        exact_mod_cast h1 ▸ hfa.overlap z

end FamilyR

section BxR

variable (K : ChartClass)

/-- **The `F`-parameterized large-scale box system `BxR`** (scale `Rof F`, height cut `δ F`). -/
def BxR (Rof δ : ℝ → ℝ) : BoxSystem K := fun c F =>
  if h : 0 < Rof F ∧ c.η ≤ etaLarge K (Rof F) ∧ 1 ≤ F then
    (familyR c h.1 h.2.1 F (one_pos.trans_le h.2.2) (δ F)).toBoxFamily.toBoxData
  else emptyBoxData c F

variable {K}

theorem BxR_eq (Rof δ : ℝ → ℝ) {c : ChartAt K} {F : ℝ} (hR : 0 < Rof F)
    (hη : c.η ≤ etaLarge K (Rof F)) (hF : 1 ≤ F) :
    BxR K Rof δ c F =
      (familyR c hR hη F (one_pos.trans_le hF) (δ F)).toBoxFamily.toBoxData := by
  unfold BxR; split_ifs with h
  · rfl
  · exact absurd ⟨hR, hη, hF⟩ h

theorem BxR_of_not (Rof δ : ℝ → ℝ) {c : ChartAt K} {F : ℝ}
    (h : ¬ (0 < Rof F ∧ c.η ≤ etaLarge K (Rof F) ∧ 1 ≤ F)) :
    BxR K Rof δ c F = emptyBoxData c F := by
  unfold BxR; split_ifs
  rfl

/-- **`HZeroBoxes K (BxR K Rof δ)`** with `F₀ = 1`, `η₁ = 1`, `Λ = ovlNum = 2673`
(completely independent of `K`, `F`, `Rof`, `δ`). -/
theorem hZeroBoxes_BxR (Rof δ : ℝ → ℝ) (hδ : ∀ F, 1 ≤ F → 0 < δ F) :
    HZeroBoxes K (BxR K Rof δ) := by
  refine ⟨1, one_pos, fun F hF => ⟨1, one_pos, (ovlNum : ℝ), Nat.cast_nonneg _, fun c _ h => ?_⟩⟩
  by_cases hc : 0 < Rof F ∧ c.η ≤ etaLarge K (Rof F) ∧ 1 ≤ F
  · rw [BxR_eq Rof δ hc.1 hc.2.1 hc.2.2]
    set Y := (familyR c hc.1 hc.2.1 F (one_pos.trans_le hc.2.2) (δ F)).toBoxFamily
    have : Countable Y.ι := (familyR_facts c hc.1 hc.2.1 F hc.2.2 (δ F) (hδ F hF)).countable
    refine ⟨(boxA Y · h), fun j => hm1_one_le Y j h, ?_⟩
    have := tsum_boxA_sq_le Y (N := (ovlNum : ℝ≥0∞))
      (tsum_chi_sq_le_R hc.1 hc.2.1 hc.2.2 (hδ F hF)) h
    rw [ENNReal.ofReal_natCast]
    exact this
  · rw [BxR_of_not Rof δ hc]
    have : IsEmpty (emptyBoxData c F).ι := (inferInstance : IsEmpty Empty)
    exact ⟨fun j => j.elim, fun j => j.elim, by rw [tsum_empty]; exact bot_le⟩

/-- **Input 5 (`HZero`) for `BxR`** (`Λ = 2673`, `R`-independent). -/
theorem hZero_BxR (Rof δ : ℝ → ℝ) (hδ : ∀ F, 1 ≤ F → 0 < δ F) :
    MathlibExt.Analysis.Scattering.LocalInjectivity3D.HZero K (BxR K Rof δ) :=
  hZero_of_boxes (hZeroBoxes_BxR (K := K) Rof δ hδ)

end BxR

end MathlibExt.Analysis.Scattering.PolarBoxLargeScale3D
