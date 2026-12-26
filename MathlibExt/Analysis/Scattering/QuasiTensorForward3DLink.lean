/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuasiTensorForward3D
public import MathlibExt.Analysis.Scattering.QuadGradForward3DLink
public import MathlibExt.Analysis.Scattering.QuasiTensorStability3D

/-!
# Forward problem for the quasilinear tensor equation, part 2: the series `w` (rung R1b)

From the `X₂` form `a` of a fixed point of `PhiT` we build `w(x) = Re Σ ŵ_k e^{ik·x}`,
`ŵ = a / ((1+|k|₁)|k|₁)`, and show: `w` is `C²` (`contDiff_wfunT`), `∂ⱼw` is the series of
`uwL (DopT j.succ a)` (`pd_wfunT`), and at the fixed point
`Δw = −Σᵢ ∂ᵢ Gᵢ` with `Gᵢ` the series of `uwL (Rm i F̃ᵢ)` (`lap_wfunT`). The boundary values and the
sine coefficients are reduced to #1419's lemmas through `Wt a = Wof a'` (`Wt_eq_Wof`).
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology
open scoped ComplexConjugate

namespace MathlibExt.Analysis.Scattering.QuasiTensorForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-- Fourier coefficients `ŵ_k = a_k / ((1+|k|₁)|k|₁)` of the correction `w`. -/
def Wt (a : L1 Z3) : L1 Z3 := uwL (DopT 0 a)

/-- The correction `w(x) = Re Σ_k ŵ_k e^{ik·x}`. -/
def wfunT (a : L1 Z3) (x : R3) : ℝ := (serF ⇑(Wt a) x).re

lemma Wt_apply (a : L1 Z3) (k : Z3) : Wt a k = m0 k * a k / (wt k : ℂ) := by
  simp [Wt, uwL, DopT, mulE]

lemma Wt_zero (a : L1 Z3) : Wt a 0 = 0 := by simp [Wt_apply, m0]

lemma norm_Wt_weight_le (a : L1 Z3) (k : Z3) : (1 + k1 k) ^ 2 * ‖Wt a k‖ ≤ 2 * ‖a k‖ := by
  by_cases hk : k = 0
  · subst hk; simp [Wt_zero]
  · have h1 := one_le_k1 hk
    rw [Wt_apply, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (wt_pos k)]
    simp only [m0, hk, ite_false, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / k1 k)]
    have hw : wt k = 1 + k1 k := rfl
    rw [hw]
    have e : (1 + k1 k) ^ 2 * (1 / k1 k * ‖a k‖ / (1 + k1 k)) = (1 + 1 / k1 k) * ‖a k‖ := by
      field_simp; ring
    rw [e]
    have : 1 / k1 k ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
    nlinarith [norm_nonneg (a k)]

lemma summable_Wt_weight (a : L1 Z3) : Summable fun k => (1 + k1 k) ^ 2 * ‖Wt a k‖ :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (by linarith [k1_nonneg k]) _)
    (norm_nonneg _)) (norm_Wt_weight_le a) ((L1.summable a).mul_left 2)

lemma summable_k1_of_weight {b : Z3 → ℂ} (hb : Summable fun k => (1 + k1 k) ^ 2 * ‖b k‖) :
    Summable fun k => k1 k * ‖b k‖ :=
  hb.of_nonneg_of_le (fun k => mul_nonneg (k1_nonneg k) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (by nlinarith [k1_nonneg k]) (norm_nonneg _))

lemma contDiff_serF_Wt (a : L1 Z3) : ContDiff ℝ 2 (serF ⇑(Wt a)) := by
  have := contDiff_serF 2 (⇑(Wt a)) (summable_Wt_weight a)
  exact_mod_cast this

/-- `w ∈ C²`. -/
theorem contDiff_wfunT (a : L1 Z3) : ContDiff ℝ 2 (wfunT a) :=
  Complex.reCLM.contDiff.comp (contDiff_serF_Wt a)

lemma hasFDerivAt_serF_Wt (a : L1 Z3) (x : R3) :
    HasFDerivAt (serF ⇑(Wt a)) (fderiv ℝ (serF ⇑(Wt a)) x) x :=
  ((hasFDerivAt_serF _ (L1.summable _) (summable_k1_of_weight (summable_Wt_weight a))
    x).differentiableAt).hasFDerivAt

lemma fderiv_wfunT_apply (a : L1 Z3) (x v : R3) :
    fderiv ℝ (wfunT a) x v = (fderiv ℝ (serF ⇑(Wt a)) x v).re := by
  have h := Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_serF_Wt a x)
  rw [show wfunT a = Complex.reCLM ∘ serF ⇑(Wt a) from rfl, h.fderiv]
  rfl

/-- `∂ⱼ` of the series of `ŵ` is the series of `uwL (DopT j.succ a)` (`= i kⱼ ŵ`). -/
theorem fderiv_serF_Wt (a : L1 Z3) (j : Fin 3) (x : R3) :
    fderiv ℝ (serF ⇑(Wt a)) x (Pi.single j 1) = serF ⇑(uwL (DopT j.succ a)) x := by
  rw [fderiv_serF_apply _ (L1.summable _) (summable_k1_of_weight (summable_Wt_weight a)) x]
  simp only [serF]
  congr 1 with k
  rw [Lk_single, Wt_apply]
  simp only [uwL, DopT, Fin.cases_succ, Fin.cases_zero, mulE, L1.mk_apply, smul_eq_mul, m0, mD]
  split_ifs with hk
  · simp
  · have h1 := one_le_k1 hk
    have hne : (k1 k : ℂ) ≠ 0 := by exact_mod_cast (by linarith : k1 k ≠ 0)
    push_cast
    field_simp

theorem pd_wfunT (a : L1 Z3) (j : Fin 3) (x : R3) :
    pd j (wfunT a) x = (serF ⇑(uwL (DopT j.succ a)) x).re := by
  rw [pd, fderiv_wfunT_apply, fderiv_serF_Wt]

/-! ### The Laplacian at a fixed point -/

variable {N : ℕ}

/-- Coefficients `Gᵢ = uwL (Rm i F̃ᵢ)` of the (reflected) flux. -/
def Gc (d : FwdDataT N) (i : Fin 3) (a : L1 Z3) : L1 Z3 := uwL (Rm i (fluxT d i a))

lemma k1_mul_norm_uwL_le (x : L1 Z3) (k : Z3) : k1 k * ‖uwL x k‖ ≤ ‖x k‖ := by
  rw [norm_uwL_apply]
  have hw := wt_pos k
  rw [mul_div_assoc', div_le_iff₀ hw, wt]
  nlinarith [norm_nonneg (x k)]

lemma summable_k1_uwL (x : L1 Z3) : Summable fun k => k1 k * ‖uwL x k‖ :=
  (L1.summable x).of_nonneg_of_le (fun k => mul_nonneg (k1_nonneg k) (norm_nonneg _))
    (k1_mul_norm_uwL_le x)

lemma lap_coeff {d : FwdDataT N} {a : L1 Z3} (hfix : PhiT d a = a) (k : Z3) :
    -(∑ j, ((k j : ℂ)) ^ 2) * Wt a k = -∑ i, (Complex.I * (k i : ℂ)) * Gc d i a k := by
  by_cases hk : k = 0
  · subst hk; simp [Wt_zero]
  · have h1 := one_le_k1 hk
    have h2 := one_le_kn hk
    have ha : a k = (√3 : ℂ) * ∑ i, mG i k * Rm i (fluxT d i a) k := by
      conv_lhs => rw [← hfix]
      exact PhiT_apply d a k
    have hk1 : (k1 k : ℂ) ≠ 0 := by exact_mod_cast (by linarith : k1 k ≠ 0)
    have hkn : (kn k : ℂ) ≠ 0 := by exact_mod_cast (by linarith : kn k ≠ 0)
    have hwt : (wt k : ℂ) ≠ 0 := by exact_mod_cast (wt_pos k).ne'
    have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √3).ne'
    rw [Wt_apply, ha, ← kn_sq_eq]
    simp only [Gc, uwL, L1.mk_apply, m0, mG, hk, ite_false]
    simp only [Fin.sum_univ_three]
    push_cast
    field_simp

/-- `∂ᵢ` of the series of `Gᵢ`. -/
def gfun (d : FwdDataT N) (i : Fin 3) (a : L1 Z3) (x : R3) : ℝ := (serF ⇑(Gc d i a) x).re

lemma differentiable_serF_uwL (x : L1 Z3) : Differentiable ℝ (serF ⇑(uwL x)) := fun y =>
  (hasFDerivAt_serF _ (L1.summable _) (summable_k1_uwL x) y).differentiableAt

lemma pd_gfun (d : FwdDataT N) (i : Fin 3) (a : L1 Z3) (x : R3) :
    pd i (gfun d i a) x =
      (serF (fun k => (Complex.I * (k i : ℂ)) * Gc d i a k) x).re := by
  rw [pd, show gfun d i a = fun y => (serF ⇑(Gc d i a) y).re from rfl,
    fderiv_re_apply (g := serF ⇑(Gc d i a)) ((differentiable_serF_uwL (Rm i (fluxT d i a))) x),
    fderiv_serF_apply (⇑(Gc d i a)) (L1.summable (Gc d i a))
      (summable_k1_uwL (Rm i (fluxT d i a)) : Summable fun k => k1 k * ‖Gc d i a k‖) x]
  simp only [Lk_single, smul_eq_mul]

lemma differentiable_fderiv_serF_Wt (a : L1 Z3) (v : R3) :
    Differentiable ℝ fun y => fderiv ℝ (serF ⇑(Wt a)) y v := by
  have h2 := contDiff_serF_Wt a
  have h1 : ContDiff ℝ 1 (fun y => fderiv ℝ (serF ⇑(Wt a)) y) :=
    h2.fderiv_right (m := 1) (by norm_num)
  exact (h1.clm_apply contDiff_const).differentiable (by norm_num)

/-- **`Δw = −Σᵢ ∂ᵢGᵢ`** at a fixed point (pointwise on `ℝ³`). -/
theorem lap_wfunT {d : FwdDataT N} {a : L1 Z3} (hfix : PhiT d a = a) (x : R3) :
    lap (wfunT a) x = -∑ i, pd i (gfun d i a) x := by
  have hW := summable_Wt_weight a
  have hpd : ∀ j : Fin 3, pd j (wfunT a) = fun y => (fderiv ℝ (serF ⇑(Wt a)) y
      (Pi.single j 1)).re := fun j => funext fun y => by rw [pd, fderiv_wfunT_apply]
  have hterm : ∀ j : Fin 3, pd j (pd j (wfunT a)) x =
      (serF (fun k => Lk k (Pi.single j 1) • Lk k (Pi.single j 1) • Wt a k) x).re := by
    intro j
    rw [hpd j, pd, fderiv_re_apply ((differentiable_fderiv_serF_Wt a _) x),
      fderiv_fderiv_serF _ hW]
  simp only [lap, hterm, pd_gfun]
  rw [← Complex.re_sum, ← Complex.re_sum, ← Complex.neg_re]
  congr 1
  have hs : ∀ j : Fin 3, Summable fun k =>
      ex k x • (Lk k (Pi.single j 1) • Lk k (Pi.single j 1) • Wt a k) := by
    intro j
    refine Summable.of_norm_bounded hW fun k => ?_
    simp only [norm_smul, norm_ex, one_mul, Lk_single, norm_mul, Complex.norm_I,
      Complex.norm_intCast]
    have hj : |(k j : ℝ)| ≤ 1 + k1 k := by linarith [abs_le_k1 k j]
    have h0 : 0 ≤ |(k j : ℝ)| := abs_nonneg _
    have h1 := k1_nonneg k
    calc |(k j : ℝ)| * (|(k j : ℝ)| * ‖Wt a k‖) ≤ (1 + k1 k) * ((1 + k1 k) * ‖Wt a k‖) := by
          gcongr
      _ = (1 + k1 k) ^ 2 * ‖Wt a k‖ := by ring
  have hg : ∀ i : Fin 3, Summable fun k =>
      ex k x • ((Complex.I * (k i : ℂ)) * Gc d i a k) := by
    intro i
    refine Summable.of_norm_bounded (L1.summable (Rm i (fluxT d i a))) fun k => ?_
    simp only [norm_smul, norm_ex, one_mul, norm_mul, Complex.norm_I, Complex.norm_intCast]
    calc |(k i : ℝ)| * ‖Gc d i a k‖ ≤ k1 k * ‖Gc d i a k‖ :=
          mul_le_mul_of_nonneg_right (abs_le_k1 k i) (norm_nonneg _)
      _ ≤ ‖Rm i (fluxT d i a) k‖ := k1_mul_norm_uwL_le _ k
  simp only [serF]
  rw [← Summable.tsum_finsetSum fun j _ => hs j, ← Summable.tsum_finsetSum fun i _ => hg i,
    ← tsum_neg]
  congr 1 with k
  rw [← Finset.smul_sum, ← Finset.smul_sum, ← smul_neg]
  congr 1
  have h := lap_coeff hfix k
  simp only [Lk_single, smul_eq_mul]
  rw [← h, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring_nf; rw [Complex.I_sq]; ring

end MathlibExt.Analysis.Scattering.QuasiTensorForward3D
