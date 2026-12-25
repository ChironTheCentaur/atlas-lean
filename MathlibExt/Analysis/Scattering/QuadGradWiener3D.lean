/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradForward3DLink

/-!
# Forward problem, part 3: Wiener bounds (Lemma W)

Rung R1 of `quadgrad-stab-3d` (`PAPER_STEP.md` §3, Lemma W). Work in progress: the lattice sum
`Σ_{k ∈ ℤ³} (1 + |k|²)⁻² < ∞` used in the Cauchy–Schwarz step.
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
  (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).hasFDerivAt

lemma pdC_coordC (i j : Fin 3) : pdC j (fun y : R3 => (y i : ℂ)) = fun _ => if j = i then 1 else 0 := by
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
  simp [Pi.single_apply]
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
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).contDiff
  exact this.mul this

/-- `∫ f = ∫ Δf · φ` for `f ∈ C²_c`. -/
theorem integral_eq_integral_lap_mul_phi6 {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) : ∫ x, (f x : ℂ) = ∫ x, (lap f x : ℂ) * phi6 x := by
  rw [integral_lap_mul hf hfc contDiff_phi6]
  simp [sum_pdC_pdC_phi6]

end MathlibExt.Analysis.Scattering.QuadGradForward3D
