/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradForward3DLink

/-!
# Forward problem, part 3: Wiener bounds (Lemma W)

Rung R1 of `quadgrad-stab-3d` (`PAPER_STEP.md` §3, Lemma W). Main result `exists_wienerRep`: a
`C²` function `f` supported in `K = [a, π−a]³` equals, on `[−π, π]³`, an absolutely convergent
Fourier series `Σ ĉ_k e^{ik·x}` with real-symmetric coefficients and `‖ĉ‖₁ ≤ C_W ‖Δf‖_{L²}`.

Route: integration by parts gives `(Δf)^_k = −|k|² f̂_k` and `∫ f = ∫ Δf · |x|²/6`; Parseval on
the unit torus (Mathlib `UnitAddTorus.hasSum_sq_mFourierCoeff`, after rescaling by `2π`) and
Cauchy–Schwarz with `Σ(1+|k|²)⁻² < ∞` give summability; pointwise inversion is Mathlib's
`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`.
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-- Products of a summable nonnegative sequence over `Fin n → ℤ` are summable. -/
theorem summable_prod_fin (g : ℤ → ℝ) (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n) :
    ∀ n : ℕ, Summable fun k : Fin n → ℤ => ∏ j, g (k j)
  | 0 => Summable.of_finite
  | n + 1 => by
      have h := Summable.mul_of_nonneg hg (summable_prod_fin g hg hg0 n) (fun x => hg0 x)
        (fun k => Finset.prod_nonneg fun j _ => hg0 _)
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).summable_iff]
      convert h using 2 with p
      simp [Fin.consEquiv, Fin.prod_univ_succ]

lemma summable_one_add_sq_rpow : Summable fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) := by
  refine (Real.summable_abs_int_rpow (b := 4 / 3) (by norm_num)).of_norm_bounded_eventually ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  calc (1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) ≤ ((n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h1 (by linarith) (by norm_num)
    _ = |(n : ℝ)| ^ (-(4 / 3 : ℝ)) := by
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        norm_num

/-- `Σ_{k ∈ ℤ³} (1 + |k|²)⁻² < ∞`. -/
theorem summable_one_add_kn_sq_inv_sq : Summable fun k : Z3 => ((1 + kn k ^ 2) ^ 2)⁻¹ := by
  have hP := summable_prod_fin _ summable_one_add_sq_rpow (fun n => by positivity) 3
  refine hP.of_nonneg_of_le (fun k => by positivity) fun k => ?_
  have hkn : kn k ^ 2 = ∑ j, ((k j : ℝ)) ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : ∏ j, (1 + ((k j : ℝ)) ^ 2) ≤ (1 + kn k ^ 2) ^ 3 := by
    have : (1 + kn k ^ 2) ^ 3 = ∏ _j : Fin 3, (1 + kn k ^ 2) := by simp
    rw [this]
    exact Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => by
      have := Finset.single_le_sum (f := fun i => ((k i : ℝ)) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
      linarith
  have hpos : 0 < ∏ j, (1 + ((k j : ℝ)) ^ 2) := Finset.prod_pos fun j _ => by positivity
  rw [Real.finsetProd_rpow _ _ (fun j _ => by positivity)]
  have hb : 0 < 1 + kn k ^ 2 := by positivity
  calc ((1 + kn k ^ 2) ^ 2)⁻¹ = ((1 + kn k ^ 2) ^ 3) ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast (1 + kn k ^ 2) 3, ← Real.rpow_mul hb.le,
          show ((3 : ℕ) : ℝ) * (-(2 / 3)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hb.le,
          Real.rpow_natCast]
    _ ≤ (∏ j, (1 + ((k j : ℝ)) ^ 2)) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos hprod (by norm_num)

/-! ### Integration by parts for the Laplacian (compact support) -/

/-- Complex partial derivative. -/
def pdC (j : Fin 3) (F : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ F x (Pi.single j 1)

lemma contDiff_pdC {n : ℕ} {F : R3 → ℂ} (hF : ContDiff ℝ (n + 1) F) (j : Fin 3) :
    ContDiff ℝ n (pdC j F) :=
  (hF.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

lemma hasCompactSupport_pdC {F : R3 → ℂ} (hF : HasCompactSupport F) (j : Fin 3) :
    HasCompactSupport (pdC j F) :=
  (hF.fderiv (𝕜 := ℝ)).comp_left (g := fun L : R3 →L[ℝ] ℂ => L (Pi.single j 1)) (by simp)

/-- One integration by parts in direction `j`: `∫ (∂_j F) G = −∫ F (∂_j G)`, `F` compactly
supported. -/
lemma integral_pdC_mul {F G : R3 → ℂ} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hG : ContDiff ℝ 1 G) (j : Fin 3) :
    ∫ x, pdC j F x * G x = -∫ x, F x * pdC j G x := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := MeasureTheory.volume) (f := F) (g := G) (v := Pi.single j 1)
    ((contDiff_pdC (n := 0) (by simpa using hF) j).continuous.mul hG.continuous
      |>.integrable_of_hasCompactSupport ((hasCompactSupport_pdC hFc j).mul_right))
    (hF.continuous.mul (contDiff_pdC (n := 0) (by simpa using hG) j).continuous
      |>.integrable_of_hasCompactSupport hFc.mul_right)
    (hF.continuous.mul hG.continuous |>.integrable_of_hasCompactSupport hFc.mul_right)
    (fun x _ => (hF.differentiable (by norm_num)) x)
    (fun x _ => (hG.differentiable (by norm_num)) x)
  simp only [pdC] at h ⊢
  rw [h, neg_neg]

/-- Green's identity on `ℝ³` for compact support: `∫ (∂_j∂_j F) G = ∫ F (∂_j∂_j G)`. -/
lemma integral_pdC_pdC_mul {F G : R3 → ℂ} (hF : ContDiff ℝ 2 F) (hFc : HasCompactSupport F)
    (hG : ContDiff ℝ 2 G) (j : Fin 3) :
    ∫ x, pdC j (pdC j F) x * G x = ∫ x, F x * pdC j (pdC j G) x := by
  have hF1 : ContDiff ℝ 1 (pdC j F) := contDiff_pdC (n := 1) hF j
  have hG1 : ContDiff ℝ 1 (pdC j G) := contDiff_pdC (n := 1) hG j
  rw [integral_pdC_mul hF1 (hasCompactSupport_pdC hFc j) (hG.of_le (by norm_num)) j]
  have h2 := integral_pdC_mul (hF.of_le (by norm_num)) hFc hG1 j
  -- ∫ ∂F ∂G = −∫ F ∂∂G
  have h3 : ∫ x, pdC j F x * pdC j G x = -∫ x, F x * pdC j (pdC j G) x := h2
  rw [h3, neg_neg]

/-! ### Real Laplacian versus complex partials -/

lemma pdC_ofReal {f : R3 → ℝ} (hf : Differentiable ℝ f) (j : Fin 3) :
    pdC j (fun x => (f x : ℂ)) = fun x => (pd j f x : ℂ) := by
  funext x
  have h := Complex.ofRealCLM.hasFDerivAt.comp x (hf x).hasFDerivAt
  simp only [pdC, pd]
  rw [show (fun x => (f x : ℂ)) = Complex.ofRealCLM ∘ f from rfl, h.fderiv]
  rfl

lemma sum_pdC_pdC_ofReal {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (x : R3) :
    ∑ j, pdC j (pdC j (fun y => (f y : ℂ))) x = (lap f x : ℂ) := by
  rw [lap]; push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : Differentiable ℝ (pd j f) := by
    have : ContDiff ℝ 1 (fun y => fderiv ℝ f y) := hf.fderiv_right (m := 1) (by norm_num)
    exact (this.clm_apply contDiff_const).differentiable (by norm_num)
  rw [pdC_ofReal (hf.differentiable (by norm_num)) j, pdC_ofReal h1 j]

lemma contDiff_ofReal_comp {n : ℕ} {f : R3 → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

/-- `∫ (Δf) G = ∫ f (Σ_j ∂_j∂_j G)` for real `f ∈ C²_c` and complex `G ∈ C²`. -/
theorem integral_lap_mul {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {G : R3 → ℂ} (hG : ContDiff ℝ 2 G) :
    ∫ x, (lap f x : ℂ) * G x = ∫ x, (f x : ℂ) * ∑ j, pdC j (pdC j G) x := by
  have hF := contDiff_ofReal_comp hf
  have hFc : HasCompactSupport fun x => (f x : ℂ) := hfc.comp_left Complex.ofReal_zero
  have hint1 : ∀ j, MeasureTheory.Integrable fun x => pdC j (pdC j fun y => (f y : ℂ)) x * G x :=
    fun j => ((contDiff_pdC (n := 0) (contDiff_pdC (n := 1) hF j) j).continuous.mul
      hG.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_pdC (hasCompactSupport_pdC hFc j) j).mul_right)
  have hint2 : ∀ j, MeasureTheory.Integrable fun x => (f x : ℂ) * pdC j (pdC j G) x :=
    fun j => (hF.continuous.mul (contDiff_pdC (n := 0) (contDiff_pdC (n := 1) hG j) j).continuous)
      |>.integrable_of_hasCompactSupport hFc.mul_right
  simp_rw [← sum_pdC_pdC_ofReal hf, Finset.sum_mul, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum _ fun j _ => hint1 j,
    MeasureTheory.integral_finsetSum _ fun j _ => hint2 j]
  exact Finset.sum_congr rfl fun j _ => integral_pdC_pdC_mul hF hFc hG j

/-! ### The characters are eigenfunctions -/

lemma pdC_ex (l : Z3) (j : Fin 3) : pdC j (ex l) = fun x => (Complex.I * l j) * ex l x := by
  funext x
  rw [pdC, (hasFDerivAt_ex l x).fderiv]
  simp [Lk_single, mul_comm]

lemma sum_pdC_pdC_ex (l : Z3) (x : R3) :
    ∑ j, pdC j (pdC j (ex l)) x = -((kn l : ℂ) ^ 2) * ex l x := by
  have h : ∀ j, pdC j (pdC j (ex l)) = fun x => (Complex.I * l j) ^ 2 * ex l x := by
    intro j
    rw [pdC_ex]
    funext y
    have : pdC j (fun x => (Complex.I * l j) * ex l x) y =
        (Complex.I * l j) * pdC j (ex l) y := by
      simp only [pdC]
      rw [fderiv_const_mul ((hasFDerivAt_ex l y).differentiableAt)]
      rfl
    rw [this, pdC_ex]; ring
  simp only [h]
  rw [← Finset.sum_mul, kn_sq_eq]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring_nf; rw [Complex.I_sq]; ring

lemma contDiff_ex (l : Z3) : ContDiff ℝ 2 (ex l) :=
  Complex.contDiff_exp.comp (Lk l).contDiff

/-- Fourier coefficient on the `2π`-torus of a compactly supported function. -/
def cf (f : R3 → ℝ) (k : Z3) : ℂ := (1 / (2 * π) ^ 3 : ℂ) * ∫ x, (f x : ℂ) * ex (-k) x

/-- `(Δf)^_k = −|k|² f̂_k`. -/
theorem cf_lap {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (k : Z3) :
    cf (lap f) k = -((kn k : ℂ) ^ 2) * cf f k := by
  rw [cf, cf, integral_lap_mul hf hfc (contDiff_ex (-k))]
  simp_rw [sum_pdC_pdC_ex, kn_neg]
  rw [show (fun x => (f x : ℂ) * (-((kn k : ℂ) ^ 2) * ex (-k) x)) =
    fun x => -((kn k : ℂ) ^ 2) * ((f x : ℂ) * ex (-k) x) from funext fun x => by ring,
    MeasureTheory.integral_const_mul]
  ring

/-! ### The zero mode: `∫ f = ∫ Δf · |x|²/6` -/

/-- `φ(x) = |x|²/6`, so that `Δφ = 1`. -/
def phi6 (x : R3) : ℂ := (1 / 6 : ℂ) * ∑ i, (x i : ℂ) * (x i : ℂ)

lemma hasFDerivAt_coordC (i : Fin 3) (x : R3) :
    HasFDerivAt (fun y : R3 => (y i : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) x :=
  (Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).hasFDerivAt

lemma pdC_coordC (i j : Fin 3) :
    pdC j (fun y : R3 => (y i : ℂ)) = fun _ => if j = i then 1 else 0 := by
  funext x
  rw [pdC, (hasFDerivAt_coordC i x).fderiv]
  by_cases h : j = i
  · subst h; simp
  · simp [Ne.symm h, h]

lemma pdC_phi6 (j : Fin 3) : pdC j phi6 = fun x => (1 / 3 : ℂ) * (x j : ℂ) := by
  funext x
  have hs : HasFDerivAt (fun y : R3 => ∑ i, (y i : ℂ) * (y i : ℂ))
      (∑ i, ((x i : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)) +
        (x i : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)))) x :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_coordC i x).mul (hasFDerivAt_coordC i x)
  have h := hs.const_mul (1 / 6 : ℂ)
  rw [pdC, show phi6 = fun y => (1 / 6 : ℂ) * ∑ i, (y i : ℂ) * (y i : ℂ) from rfl, h.fderiv]
  simp only [one_div, _root_.smul_apply, _root_.sum_apply,
    _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp; ring

lemma sum_pdC_pdC_phi6 (x : R3) : ∑ j, pdC j (pdC j phi6) x = 1 := by
  have h : ∀ j : Fin 3, pdC j (pdC j phi6) x = 1 / 3 := by
    intro j
    rw [pdC_phi6]
    have := (hasFDerivAt_coordC j x).const_mul (1 / 3 : ℂ)
    rw [pdC, this.fderiv]
    simp
  simp only [h]; norm_num

lemma contDiff_phi6 : ContDiff ℝ 2 phi6 := by
  unfold phi6
  refine contDiff_const.mul (ContDiff.sum fun i _ => ?_)
  have : ContDiff ℝ 2 (fun y : R3 => (y i : ℂ)) :=
    (Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).contDiff
  exact this.mul this

/-- `∫ f = ∫ Δf · φ` for `f ∈ C²_c`. -/
theorem integral_eq_integral_lap_mul_phi6 {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) : ∫ x, (f x : ℂ) = ∫ x, (lap f x : ℂ) * phi6 x := by
  rw [integral_lap_mul hf hfc contDiff_phi6]
  simp [sum_pdC_pdC_phi6]


/-! ### Transport to the unit torus -/

-- Mathlib's measure on `UnitAddCircle`
-- (a local instance in `Mathlib.Analysis.Fourier.AddCircleMulti`).
local instance : MeasureTheory.MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : MeasureTheory.Measure.IsAddHaarMeasure
    (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
  inferInstanceAs (MeasureTheory.Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : MeasureTheory.IsProbabilityMeasure
    (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
  inferInstanceAs (MeasureTheory.IsProbabilityMeasure AddCircle.haarAddCircle)

lemma mFourier_coe (n : Z3) (x : R3) :
    UnitAddTorus.mFourier n (fun i => ((x i : ℝ) : UnitAddCircle)) = ex n ((2 * π) • x) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ex, Lk_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `|t| ≥ 1/2 − |s − t₀|` near the seam `t₀ ≡ −1/2`. -/
lemma seam_bound {t₀ s : ℝ} (h : t₀ ≡ -1 / 2 [PMOD (1 : ℝ)]) :
    1 / 2 - |s - t₀| ≤ |toIocMod one_pos (-1 / 2) s| := by
  obtain ⟨z, hz⟩ := ((toIocMod_eq_iff one_pos (a := (-1 / 2 : ℝ)) (b := s)).1 rfl).2
  obtain ⟨m, hm⟩ := AddCommGroup.modEq_iff_zsmul.1 h
  simp only [zsmul_eq_mul, mul_one] at hz hm
  set t := toIocMod one_pos (-1 / 2) s
  have hj : (1 / 2 : ℝ) ≤ |((-(m + z) : ℤ) : ℝ) - 1 / 2| := by
    rcases le_or_gt (-(m + z)) 0 with hmz | hmz
    · have : ((-(m + z) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hmz
      rw [abs_of_neg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ ((-(m + z) : ℤ) : ℝ) := by exact_mod_cast hmz
      rw [abs_of_pos (by linarith)]; linarith
  have : ((-(m + z) : ℤ) : ℝ) - 1 / 2 = t - (s - t₀) := by push_cast; linarith
  rw [this] at hj
  have := abs_sub t (s - t₀)
  linarith

/-- The `2π`-periodization of `h`, as a function on the unit torus (representatives in
`(−π, π]`). -/
def perT (h : R3 → ℝ) (z : UnitAddTorus (Fin 3)) : ℂ :=
  (h fun i => 2 * π * (AddCircle.equivIoc 1 (-1 / 2) (z i) : ℝ) : ℂ)

lemma perT_coe (h : R3 → ℝ) (x : R3) :
    perT h (fun i => ((x i : ℝ) : UnitAddCircle)) =
      (h fun i => 2 * π * toIocMod one_pos (-1 / 2) (x i) : ℂ) := rfl

/-- Vanishing near the faces of `[−π, π]³`. -/
def NearFaceZero (a : ℝ) (h : R3 → ℝ) : Prop := ∀ x, (∃ i, π - a < |x i|) → h x = 0

lemma continuous_perT {a : ℝ} (ha : 0 < a) {h : R3 → ℝ} (hc : Continuous h)
    (hz : NearFaceZero a h) : Continuous (perT h) := by
  rw [← (IsOpenQuotientMap.piMap fun _ : Fin 3 =>
    (QuotientAddGroup.isOpenQuotientMap_mk
      (N := AddSubgroup.zmultiples (1 : ℝ)))).continuous_comp_iff]
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hs : ∃ i, y i ≡ -1 / 2 [PMOD (1 : ℝ)]
  · obtain ⟨i, hi⟩ := hs
    have hval : ∀ y' : R3, |y' i - y i| < a / (2 * π) →
        (perT h ∘ Pi.map fun _ => QuotientAddGroup.mk) y' = 0 := by
      intro y' hy'
      change (h fun i => 2 * π * toIocMod one_pos (-1 / 2) (y' i) : ℂ) = 0
      rw [hz _ ⟨i, ?_⟩, Complex.ofReal_zero]
      have hb := seam_bound (s := y' i) hi
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have hpi : 0 < 2 * π := by positivity
      have : 2 * π * |y' i - y i| < a := by
        rw [lt_div_iff₀ hpi] at hy'; linarith
      nlinarith
    have hev : (fun _ => (0 : ℂ)) =ᶠ[nhds y] (perT h ∘ Pi.map fun _ => QuotientAddGroup.mk) := by
      have : ∀ᶠ y' in nhds y, |y' i - y i| < a / (2 * π) := by
        have hc' : Continuous fun y' : R3 => |y' i - y i| := by fun_prop
        have h0 : |y i - y i| < a / (2 * π) := by
          rw [sub_self, abs_zero]; positivity
        exact hc'.continuousAt (x := y) |>.eventually (gt_mem_nhds h0)
      filter_upwards [this] with y' hy' using (hval y' hy').symm
    exact continuousAt_const.congr hev
  · push Not at hs
    have hcomp : ContinuousAt (fun y' : R3 => fun i => 2 * π * toIocMod one_pos (-1 / 2) (y' i))
        y := by
      refine continuousAt_pi.2 fun i => ?_
      have h1 : ContinuousAt (fun y' : R3 => toIocMod one_pos (-1 / 2) (y' i)) y :=
        ContinuousAt.comp (f := fun p : R3 => p i) (x := y)
          (continuousAt_toIocMod one_pos (-1 / 2) (hs i)) (continuous_apply i).continuousAt
      exact h1.const_mul _
    exact Complex.continuous_ofReal.continuousAt.comp (hc.continuousAt.comp hcomp)


/-- The periodization as a continuous function on the torus. -/
def perC {a : ℝ} (ha : 0 < a) {h : R3 → ℝ} (hc : Continuous h) (hz : NearFaceZero a h) :
    C(UnitAddTorus (Fin 3), ℂ) := ⟨perT h, continuous_perT ha hc hz⟩

/-- The box `(−1/2, 1/2]³` used to compute torus integrals. -/
def boxS : Set R3 := {x | ∀ i, x i ∈ Ioc ((fun _ : Fin 3 => (-1 / 2 : ℝ)) i)
  ((fun _ : Fin 3 => (-1 / 2 : ℝ)) i + 1)}

lemma measurableSet_boxS : MeasurableSet boxS := by
  have : boxS = Set.pi univ fun _ => Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    ext x; simp [boxS]
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma perT_coe_of_mem {h : R3 → ℝ} {x : R3} (hx : x ∈ boxS) :
    perT h (fun i => ((x i : ℝ) : UnitAddCircle)) = (h ((2 * π) • x) : ℂ) := by
  rw [perT_coe]
  congr 2
  funext i
  rw [(toIocMod_eq_self one_pos).2 (hx i)]
  rfl

lemma nearFace_of_not_mem_boxS {a : ℝ} (ha : 0 < a) {h : R3 → ℝ} (hz : NearFaceZero a h) {x : R3}
    (hx : x ∉ boxS) : h ((2 * π) • x) = 0 := by
  simp only [boxS, Set.mem_ofPred_eq, not_forall, Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
  obtain ⟨i, hi⟩ := hx
  refine hz _ ⟨i, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rcases hi with hi | hi
  · have : 1 / 2 ≤ |x i| := by rw [abs_of_neg (by linarith)]; linarith
    nlinarith [Real.pi_pos]
  · have : 1 / 2 < |x i| := by rw [abs_of_pos (by linarith)]; linarith
    nlinarith [Real.pi_pos]

lemma integral_comp_two_pi_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : R3 → E) :
    ∫ x, F ((2 * π) • x) = ((2 * π) ^ 3)⁻¹ • ∫ x, F x := by
  rw [MeasureTheory.Measure.integral_comp_smul, Module.finrank_fin_fun,
    abs_of_pos (by positivity)]

/-- The torus Fourier coefficients of the periodization are the `cf`. -/
theorem mFourierCoeff_perT {a : ℝ} (ha : 0 < a) {h : R3 → ℝ} (hz : NearFaceZero a h) (n : Z3) :
    UnitAddTorus.mFourierCoeff (perT h) n = cf h n := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n (fun _ => -1 / 2)]
  change ∫ x in boxS, _ = _
  have h1 : ∫ x in boxS, UnitAddTorus.mFourier (-n) (fun i => ((x i : ℝ) : UnitAddCircle)) •
      perT h (fun i => ((x i : ℝ) : UnitAddCircle)) =
      ∫ x in boxS, (fun y => (h y : ℂ) * ex (-n) y) ((2 * π) • x) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_boxS fun x hx => ?_
    simp only [perT_coe_of_mem hx, mFourier_coe, smul_eq_mul]
    ring
  rw [h1, MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [nearFace_of_not_mem_boxS ha hz hx]),
    integral_comp_two_pi_smul (fun y => (h y : ℂ) * ex (-n) y), cf]
  rw [Complex.real_smul]
  push_cast
  ring

/-- Parseval for the periodization. -/
theorem hasSum_norm_cf_sq {a : ℝ} (ha : 0 < a) {h : R3 → ℝ} (hc : Continuous h)
    (hz : NearFaceZero a h) :
    HasSum (fun n => ‖cf h n‖ ^ 2) (((2 * π) ^ 3)⁻¹ * ∫ x, h x ^ 2) := by
  have H := UnitAddTorus.hasSum_sq_mFourierCoeff
    (ContinuousMap.toLp 2 MeasureTheory.volume ℂ (perC ha hc hz))
  simp only [UnitAddTorus.mFourierCoeff_toLp] at H
  have e1 : (fun n => ‖UnitAddTorus.mFourierCoeff (perC ha hc hz) n‖ ^ 2) =
      fun n => ‖cf h n‖ ^ 2 := by
    funext n; rw [← mFourierCoeff_perT ha hz n]; rfl
  rw [e1] at H
  convert H using 1
  have e2 : ∫ t, ‖(ContinuousMap.toLp 2 MeasureTheory.volume ℂ (perC ha hc hz)) t‖ ^ 2 =
      ∫ t, ‖perT h t‖ ^ 2 := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) MeasureTheory.volume
      (perC ha hc hz)] with t ht
    rw [ht]; rfl
  rw [e2, UnitAddTorus.integral_preimage (fun t => ‖perT h t‖ ^ 2) (fun _ => -1 / 2)]
  change _ = ∫ x in boxS, _
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_boxS (g := fun x => h ((2 * π) • x) ^ 2)
    fun x hx => by
      simp only
      rw [perT_coe_of_mem hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]]
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [nearFace_of_not_mem_boxS ha hz hx]), integral_comp_two_pi_smul (fun x => h x ^ 2),
    smul_eq_mul]


/-- **Pointwise inversion** on `[−π, π]³` when the coefficients are summable. -/
theorem serF_cf_eq {a : ℝ} (ha : 0 < a) {h : R3 → ℝ} (hc : Continuous h) (hz : NearFaceZero a h)
    (hs : Summable fun n => ‖cf h n‖) {x : R3} (hx : x ∈ boxB) : serF (cf h) x = h x := by
  have hcoef : UnitAddTorus.mFourierCoeff (perC ha hc hz) = cf h :=
    funext fun n => mFourierCoeff_perT ha hz n
  set z : UnitAddTorus (Fin 3) := fun i => ((x i / (2 * π) : ℝ) : UnitAddCircle)
  have H := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := perC ha hc hz)
    (by rw [hcoef]; exact hs.of_norm) z
  rw [hcoef] at H
  have hx2 : (2 * π) • (fun i => x i / (2 * π)) = x := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  have hm : ∀ n, UnitAddTorus.mFourier n z = ex n x := fun n => by
    rw [show z = fun i => (((fun i => x i / (2 * π)) i : ℝ) : UnitAddCircle) from rfl,
      mFourier_coe, hx2]
  simp only [hm, smul_eq_mul] at H
  rw [serF]
  rw [show (fun k => ex k x • cf h k) = fun k => cf h k * ex k x from
    funext fun k => by rw [smul_eq_mul, mul_comm], H.tsum_eq]
  change perT h z = _
  have hpi : 0 < 2 * π := by positivity
  by_cases hb : ∀ i, x i ≠ -π
  · have : (fun i => 2 * π * toIocMod one_pos (-1 / 2) (x i / (2 * π))) = x := by
      funext i
      have hxi := hx i (Set.mem_univ i)
      rw [(toIocMod_eq_self one_pos).2 ⟨?_, ?_⟩]
      · field_simp
      · rw [lt_div_iff₀ hpi]
        have := lt_of_le_of_ne hxi.1 (Ne.symm (hb i)); linarith
      · rw [div_le_iff₀ hpi]; linarith [hxi.2]
    change (h fun i => 2 * π * toIocMod one_pos (-1 / 2) (x i / (2 * π)) : ℂ) = _
    rw [this]
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    have hpa : π - a < π := by linarith
    rw [hz x ⟨i, by rw [hi, abs_neg, abs_of_pos Real.pi_pos]; exact hpa⟩]
    change (h fun i => 2 * π * toIocMod one_pos (-1 / 2) (x i / (2 * π)) : ℂ) = _
    rw [hz _ ⟨i, ?_⟩, Complex.ofReal_zero]
    have : toIocMod one_pos (-1 / 2) (x i / (2 * π)) = 1 / 2 := by
      rw [hi, show -π / (2 * π) = -1 / 2 by field_simp]
      have := (AddCommGroup.modEq_iff_toIocMod_eq_right one_pos).1
        (AddCommGroup.modEq_refl (p := (1 : ℝ)) (-1 / 2 : ℝ))
      rw [this]; norm_num
    simp only [this]
    rw [show 2 * π * (1 / 2) = π by ring, abs_of_pos Real.pi_pos]; exact hpa


lemma kn_nonneg' (k : Z3) : 0 ≤ kn k := Real.sqrt_nonneg _

lemma contDiff_pd {n : ℕ} {f : R3 → ℝ} (hf : ContDiff ℝ (n + 1) f) (i : Fin 3) :
    ContDiff ℝ n (pd i f) := by
  unfold pd
  exact (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

lemma contDiff_lap {n : ℕ} {f : R3 → ℝ} (hf : ContDiff ℝ (n + 2) f) : ContDiff ℝ n (lap f) := by
  unfold lap
  exact ContDiff.sum fun i _ => contDiff_pd (contDiff_pd (n := n + 1) hf i) i

lemma continuous_lap_of_contDiff {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (lap f) :=
  (contDiff_lap (n := 0) hf).continuous

/-- Cauchy–Schwarz for nonnegative sequences with square-summable factors. -/
lemma summable_and_tsum_mul_le_sqrt {f g : Z3 → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf2 : Summable fun i => f i ^ 2) (hg2 : Summable fun i => g i ^ 2) :
    Summable (fun i => f i * g i) ∧
      ∑' i, f i * g i ≤ √(∑' i, f i ^ 2) * √(∑' i, g i ^ 2) := by
  have e : ∀ u : Z3 → ℝ, (fun i => u i ^ (2 : ℝ)) = fun i => u i ^ 2 := fun u =>
    funext fun i => Real.rpow_two (u i)
  have H := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two hf hg
    (by rw [e]; exact hf2) (by rw [e]; exact hg2)
  rw [e, e] at H
  simpa only [← Real.sqrt_eq_rpow] using H

/-- The weight `(1 + |k|²)⁻¹`. -/
def wK (k : Z3) : ℝ := (1 + kn k ^ 2)⁻¹

lemma wK_pos (k : Z3) : 0 < wK k := by unfold wK; positivity

lemma summable_wK_sq : Summable fun k => wK k ^ 2 := by
  simpa [wK, inv_pow] using summable_one_add_kn_sq_inv_sq

/-- `‖f̂_k‖ ≤ 2 (1+|k|²)⁻¹ ‖(Δf)^_k‖` for `k ≠ 0`. -/
lemma norm_cf_le_of_ne {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {k : Z3}
    (hk : k ≠ 0) : ‖cf f k‖ ≤ 2 * (wK k * ‖cf (lap f) k‖) := by
  rw [cf_lap hf hfc, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (kn_nonneg' k), wK]
  have h1 := one_le_kn hk
  have hpos : 0 < 1 + kn k ^ 2 := by positivity
  have : 1 ≤ 2 * (1 + kn k ^ 2)⁻¹ * kn k ^ 2 := by
    rw [mul_assoc, inv_mul_eq_div, mul_div_assoc', le_div_iff₀ hpos]; nlinarith
  calc ‖cf f k‖ = 1 * ‖cf f k‖ := (one_mul _).symm
    _ ≤ 2 * (1 + kn k ^ 2)⁻¹ * kn k ^ 2 * ‖cf f k‖ :=
        mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := by ring

/-- **Wiener bound**: the coefficients of `f` are absolutely summable, with
`Σ‖f̂_k‖ ≤ ‖f̂_0‖ + 2 √(Σ(1+|k|²)⁻²) √((2π)⁻³ ∫ (Δf)²)`. -/
theorem summable_norm_cf_and_le {a : ℝ} (ha : 0 < a) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (hzl : NearFaceZero a (lap f)) :
    Summable (fun k => ‖cf f k‖) ∧
      ∑' k, ‖cf f k‖ ≤ ‖cf f 0‖ + 2 * (√(∑' k, wK k ^ 2) *
        √(((2 * π) ^ 3)⁻¹ * ∫ x, lap f x ^ 2)) := by
  have hcl : Continuous (lap f) := continuous_lap_of_contDiff hf
  have hP := hasSum_norm_cf_sq ha hcl hzl
  obtain ⟨hsm, hle⟩ := summable_and_tsum_mul_le_sqrt (fun k => (wK_pos k).le)
    (fun k => norm_nonneg (cf (lap f) k)) summable_wK_sq hP.summable
  rw [hP.tsum_eq] at hle
  have hdom : ∀ k, ‖cf f k‖ ≤ (if k = 0 then ‖cf f 0‖ else 0) + 2 * (wK k * ‖cf (lap f) k‖) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp only [ite_true]
      have : 0 ≤ 2 * (wK 0 * ‖cf (lap f) 0‖) := by
        have := (wK_pos 0).le; positivity
      linarith
    · simp only [hk, ite_false, zero_add]; exact norm_cf_le_of_ne hf hfc hk
  have hs1 : Summable fun k : Z3 => if k = 0 then ‖cf f 0‖ else 0 :=
    (hasSum_ite_eq (0 : Z3) ‖cf f 0‖).summable
  have hs2 : Summable fun k => 2 * (wK k * ‖cf (lap f) k‖) := hsm.mul_left 2
  have hS : Summable fun k => ‖cf f k‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hdom (hs1.add hs2)
  refine ⟨hS, ?_⟩
  calc ∑' k, ‖cf f k‖ ≤ ∑' k, ((if k = 0 then ‖cf f 0‖ else 0) + 2 * (wK k * ‖cf (lap f) k‖)) :=
        hS.tsum_le_tsum hdom (hs1.add hs2)
    _ = ‖cf f 0‖ + 2 * ∑' k, wK k * ‖cf (lap f) k‖ := by
        rw [hs1.tsum_add hs2, tsum_ite_eq, tsum_mul_left]
    _ ≤ _ := by linarith


/-! ### Supports and the zero mode -/

lemma tsupport_pd_subset (f : R3 → ℝ) (i : Fin 3) : tsupport (pd i f) ⊆ tsupport f := by
  refine (closure_mono fun x hx => ?_).trans (tsupport_fderiv_subset (𝕜 := ℝ) (f := f))
  intro h0
  apply hx
  simp only [pd]
  rw [show fderiv ℝ f x = 0 from h0]; rfl

lemma tsupport_lap_subset (f : R3 → ℝ) : tsupport (lap f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact tsupport_pd_subset f i (tsupport_pd_subset (pd i f) i (subset_tsupport _ hi))

lemma hasCompactSupport_of_cubeK {a : ℝ} {f : R3 → ℝ} (h : tsupport f ⊆ cubeK a) :
    HasCompactSupport f :=
  IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) (isClosed_tsupport f) h

lemma cubeK_subset_boxB {a : ℝ} (ha : 0 ≤ a) : cubeK a ⊆ boxB := fun x hx i _ => by
  have := hx i (mem_univ i)
  exact ⟨by linarith [this.1, Real.pi_pos], by linarith [this.2]⟩

lemma nearFace_of_tsupport {a : ℝ} (ha : 0 ≤ a) {f : R3 → ℝ} (h : tsupport f ⊆ cubeK a) :
    NearFaceZero a f := fun x ⟨i, hi⟩ => image_eq_zero_of_notMem_tsupport fun hx => by
  have := (h hx) i (mem_univ i)
  rw [abs_of_nonneg (by linarith [this.1])] at hi
  linarith [this.2]

lemma ex_zero (x : R3) : ex 0 x = 1 := by
  simp [ex, Lk_apply]

lemma norm_phi6_le {x : R3} (hx : x ∈ boxB) : ‖phi6 x‖ ≤ π ^ 2 / 2 := by
  have e : phi6 x = (((1 / 6 : ℝ) * ∑ i, x i ^ 2 : ℝ) : ℂ) := by
    simp only [phi6]; push_cast; simp only [sq]
  have hs : ∀ i, x i ^ 2 ≤ π ^ 2 := fun i => by
    have := hx i (mem_univ i)
    exact sq_le_sq' this.1 this.2
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : ∑ i, x i ^ 2 ≤ ∑ _i : Fin 3, π ^ 2 := Finset.sum_le_sum fun i _ => hs i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

lemma volume_real_boxB : MeasureTheory.volume.real boxB = (2 * π) ^ 3 := by
  rw [MeasureTheory.measureReal_def, boxB, Set.pi_univ_Icc, Real.volume_Icc_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : (0 : ℝ) ≤ π - -π)]
  ring

lemma measurableSet_boxB : MeasurableSet boxB :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- `∫|g| ≤ √((2π)³) √(∫ g²)` for continuous `g` supported in `[−π, π]³`. -/
lemma integral_abs_le_sqrt {g : R3 → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hsupp : tsupport g ⊆ boxB) :
    ∫ x, |g x| ≤ √((2 * π) ^ 3) * √(∫ x, g x ^ 2) := by
  set ψ : R3 → ℝ := boxB.indicator 1
  have e1 : ∫ x, |g x| = ∫ x, |g x| * ψ x := by
    congr 1; funext x
    by_cases hx : x ∈ boxB
    · simp [ψ, hx]
    · simp [ψ, hx, image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)]
  have hm1 : MeasureTheory.MemLp (fun x => |g x|) (ENNReal.ofReal 2) := by
    exact (hg.memLp_of_hasCompactSupport hgc).norm
  have hm2 : MeasureTheory.MemLp ψ (ENNReal.ofReal 2) :=
    MeasureTheory.memLp_indicator_const _ measurableSet_boxB.nullMeasurableSet 1
      (Or.inr (by
        rw [boxB, Set.pi_univ_Icc, Real.volume_Icc_pi]
        exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top))
  have H := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => abs_nonneg (g x))
    (Filter.Eventually.of_forall fun x => by
      simp only [Pi.zero_apply, ψ]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x) hm1 hm2
  have e2 : (fun x => |g x| ^ (2 : ℝ)) = fun x => g x ^ 2 := funext fun x => by
    rw [Real.rpow_two, sq_abs]
  have e3 : (fun x => ψ x ^ (2 : ℝ)) = ψ := funext fun x => by
    rw [Real.rpow_two]
    by_cases hx : x ∈ boxB <;> simp [ψ, hx]
  rw [e2, e3, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    MeasureTheory.integral_indicator_one measurableSet_boxB, volume_real_boxB] at H
  rw [e1]; linarith

/-- **Zero mode**: `‖f̂_0‖ ≤ (2π)⁻³ (π²/2) √((2π)³) √(∫(Δf)²)`. -/
theorem norm_cf_zero_le {a : ℝ} (ha : 0 ≤ a) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : tsupport f ⊆ cubeK a) :
    ‖cf f 0‖ ≤ ((2 * π) ^ 3)⁻¹ * (π ^ 2 / 2) * √((2 * π) ^ 3) * √(∫ x, lap f x ^ 2) := by
  have hfc := hasCompactSupport_of_cubeK hsupp
  have hcl := continuous_lap_of_contDiff hf
  have hlc : HasCompactSupport (lap f) :=
    hfc.mono' ((subset_tsupport _).trans (tsupport_lap_subset f))
  have hls : tsupport (lap f) ⊆ boxB :=
    (tsupport_lap_subset f).trans (hsupp.trans (cubeK_subset_boxB ha))
  have e0 : cf f 0 = (1 / (2 * π) ^ 3 : ℂ) * ∫ x, (lap f x : ℂ) * phi6 x := by
    rw [cf, ← integral_eq_integral_lap_mul_phi6 hf hfc]
    simp [ex_zero]
  rw [e0, norm_mul]
  have hn : ‖(1 / (2 * π) ^ 3 : ℂ)‖ = ((2 * π) ^ 3)⁻¹ := by
    rw [one_div, norm_inv, norm_pow, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hn]
  have hb : ‖∫ x, (lap f x : ℂ) * phi6 x‖ ≤ (π ^ 2 / 2) * ∫ x, |lap f x| := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => norm_nonneg _)
      ((hcl.integrable_of_hasCompactSupport hlc).norm.const_mul _) (Filter.Eventually.of_forall
        fun x => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport (lap f)
    · rw [mul_comm (π ^ 2 / 2)]
      exact mul_le_mul_of_nonneg_left (norm_phi6_le (hls hx)) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hI := integral_abs_le_sqrt hcl hlc hls
  have h1 : 0 ≤ ((2 * π) ^ 3)⁻¹ := by positivity
  calc ((2 * π) ^ 3)⁻¹ * ‖∫ x, (lap f x : ℂ) * phi6 x‖
      ≤ ((2 * π) ^ 3)⁻¹ * ((π ^ 2 / 2) * (√((2 * π) ^ 3) * √(∫ x, lap f x ^ 2))) := by
        gcongr
        exact hb.trans (mul_le_mul_of_nonneg_left hI (by positivity))
    _ = _ := by ring


/-! ### The packaged Wiener representation -/

/-- The Wiener constant `C_W`. -/
def CW : ℝ := ((2 * π) ^ 3)⁻¹ * (π ^ 2 / 2) * √((2 * π) ^ 3) +
  2 * (√(∑' k, wK k ^ 2) * √(((2 * π) ^ 3)⁻¹))

lemma cf_neg (f : R3 → ℝ) (k : Z3) : cf f (-k) = (starRingEnd ℂ) (cf f k) := by
  rw [cf, cf, map_mul, ← integral_conj]
  congr 1
  · simp [map_ofNat]
  · congr 1; funext x
    rw [map_mul, Complex.conj_ofReal, neg_neg, ex_neg k, Complex.conj_conj]

/-- **Lemma W.** A `C²` function supported in `K = [a, π−a]³` is the sum of an absolutely
convergent Fourier series on `[−π, π]³`, with real-symmetric coefficients and
`‖ĉ‖₁ ≤ C_W ‖Δf‖_{L²}`. -/
theorem exists_wienerRep {a : ℝ} (ha : 0 < a) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : tsupport f ⊆ cubeK a) :
    ∃ c : L1 Z3, IsRealC c ∧ (∀ x ∈ boxB, serF ⇑c x = f x) ∧
      ‖c‖ ≤ CW * √(∫ x, lap f x ^ 2) := by
  have hfc := hasCompactSupport_of_cubeK hsupp
  have hzl : NearFaceZero a (lap f) :=
    nearFace_of_tsupport ha.le ((tsupport_lap_subset f).trans hsupp)
  have hz : NearFaceZero a f := nearFace_of_tsupport ha.le hsupp
  obtain ⟨hS, hle⟩ := summable_norm_cf_and_le ha hf hfc hzl
  refine ⟨L1.mk (cf f) hS, fun k => by rw [L1.mk_apply, L1.mk_apply, cf_neg], fun x hx => ?_, ?_⟩
  · exact serF_cf_eq ha hf.continuous hz hS hx
  · rw [L1.norm_mk]
    have h0 := norm_cf_zero_le ha.le hf hsupp
    rw [Real.sqrt_mul (by positivity)] at hle
    have : 0 ≤ √(∫ x, lap f x ^ 2) := Real.sqrt_nonneg _
    calc ∑' k, ‖cf f k‖ ≤ _ := hle
      _ ≤ ((2 * π) ^ 3)⁻¹ * (π ^ 2 / 2) * √((2 * π) ^ 3) * √(∫ x, lap f x ^ 2) +
          2 * (√(∑' k, wK k ^ 2) * (√(((2 * π) ^ 3)⁻¹) * √(∫ x, lap f x ^ 2))) := by
        linarith
      _ = _ := by rw [CW]; ring

end MathlibExt.Analysis.Scattering.QuadGradForward3D
