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
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D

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

/-! ### Boundary values and sine coefficients, via #1419 -/

lemma kn_le_k1 (k : Z3) : kn k ≤ k1 k := by
  have h2 : (∑ i, ((k i : ℝ)) ^ 2) ≤ k1 k ^ 2 := by
    rw [k1]
    simp only [Fin.sum_univ_three]
    have e0 := sq_abs ((k 0 : ℝ)); have e1 := sq_abs ((k 1 : ℝ)); have e2 := sq_abs ((k 2 : ℝ))
    nlinarith [mul_nonneg (abs_nonneg (k 0 : ℝ)) (abs_nonneg (k 1 : ℝ)),
      mul_nonneg (abs_nonneg (k 1 : ℝ)) (abs_nonneg (k 2 : ℝ)),
      mul_nonneg (abs_nonneg (k 0 : ℝ)) (abs_nonneg (k 2 : ℝ))]
  rw [kn]
  calc √(∑ i, ((k i : ℝ)) ^ 2) ≤ √(k1 k ^ 2) := Real.sqrt_le_sqrt h2
    _ = k1 k := Real.sqrt_sq (k1_nonneg k)

/-- `|k| / ((1+|k|₁)|k|₁)` (`0` at `k = 0`). -/
def gA (k : Z3) : ℂ := if k = 0 then 0 else ((kn k / (wt k * k1 k) : ℝ) : ℂ)

lemma norm_gA_le (k : Z3) : ‖gA k‖ ≤ 1 := by
  unfold gA
  split_ifs with hk
  · simp
  · have h1 := one_le_k1 hk
    have hw := one_le_wt k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (show (0:ℝ) ≤ kn k from Real.sqrt_nonneg _),
      abs_of_pos (by positivity : (0:ℝ) < wt k * k1 k), div_le_one (by positivity)]
    calc kn k ≤ k1 k := kn_le_k1 k
      _ ≤ wt k * k1 k := le_mul_of_one_le_left (by linarith) hw

/-- The `#1419` variable of `w`: `Wof (aPr a) = Wt a`. -/
def aPr (a : L1 Z3) : L1 Z3 := mulE gA norm_gA_le a

lemma Wt_eq_Wof (a : L1 Z3) : Wt a = Wof (aPr a) := by
  ext k
  rw [Wt_apply]
  simp only [Wof, aPr, mulE, L1.mk_apply, invK, gA, m0]
  split_ifs with hk
  · simp
  · have h1 := one_le_k1 hk
    have h2 := one_le_kn hk
    have hk1 : (k1 k : ℂ) ≠ 0 := by exact_mod_cast (by linarith : k1 k ≠ 0)
    have hkn : (kn k : ℂ) ≠ 0 := by exact_mod_cast (by linarith : kn k ≠ 0)
    have hwt : (wt k : ℂ) ≠ 0 := by exact_mod_cast (wt_pos k).ne'
    push_cast
    field_simp

lemma wt_flipE (s : Fin 3 → Bool) (k : Z3) : wt (flipE s k) = wt k := by
  simp [wt, k1_flipE]

lemma isOddC_aPr {a : L1 Z3} (ha : IsOddC a) : IsOddC (aPr a) := by
  intro s k
  simp only [aPr, mulE, L1.mk_apply, ha s k, gA, flipE_eq_zero, kn_flipE, k1_flipE, wt_flipE]
  ring

lemma wfunT_eq_wfun (a : L1 Z3) : wfunT a = wfun (aPr a) := by
  funext x; simp only [wfunT, wfun, Wt_eq_Wof]

theorem wfunT_eq_zero_of_boundary {a : L1 Z3} (ha : IsOddC a) {x : R3}
    (hx : x ∈ cubeQc \ cubeQ) : wfunT a x = 0 := by
  rw [wfunT_eq_wfun]; exact wfun_eq_zero_of_boundary (isOddC_aPr ha) hx

lemma norm_Wt_X2_eq (a : L1 Z3) (k : Z3) : (1 + k1 k) * k1 k * ‖Wt a k‖ ≤ ‖a k‖ := by
  by_cases hk : k = 0
  · subst hk; simp [Wt_zero]
  · have h1 := one_le_k1 hk
    rw [Wt_apply, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wt_pos k)]
    simp only [m0, hk, ite_false, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / k1 k)]
    have hw : wt k = 1 + k1 k := rfl
    rw [hw]
    apply le_of_eq
    field_simp

/-- **`‖w‖_{X₂} ≤ ‖a‖₁`** in the frozen statement's sine-coefficient form. -/
theorem x2NormLe_wfunT {a : L1 Z3} (ha : IsOddC a) : X2NormLe (wfunT a) ‖a‖ := by
  have hb : ∀ k, (1 + k1Norm k) * k1Norm k * |sineCoeff (wfunT a) k| ≤ ‖a k‖ := by
    intro k
    have hk1 : k1Norm k = k1 k := rfl
    rw [hk1, wfunT_eq_wfun, sineCoeff_wfun (isOddC_aPr ha)]
    calc (1 + k1 k) * k1 k * |βc (aPr a) k| ≤ (1 + k1 k) * k1 k * ‖Wof (aPr a) k‖ :=
          mul_le_mul_of_nonneg_left (abs_βc_le _ k)
            (mul_nonneg (by linarith [k1_nonneg k]) (k1_nonneg k))
      _ = (1 + k1 k) * k1 k * ‖Wt a k‖ := by rw [Wt_eq_Wof]
      _ ≤ ‖a k‖ := norm_Wt_X2_eq a k
  have h0 : ∀ k, 0 ≤ (1 + k1Norm k) * k1Norm k * |sineCoeff (wfunT a) k| := fun k =>
    mul_nonneg (mul_nonneg (by linarith [k1_nonneg k, show k1Norm k = k1 k from rfl])
      (k1_nonneg k)) (abs_nonneg _)
  have hs : Summable fun k => (1 + k1Norm k) * k1Norm k * |sineCoeff (wfunT a) k| :=
    (L1.summable a).of_nonneg_of_le h0 hb
  refine ⟨hs, ?_⟩
  rw [L1.norm_eq a]
  exact Summable.tsum_le_tsum hb hs (L1.summable a)

/-! ### The equation in `Q` -/

/-- The data coefficients (weighted forms) represent `χ`, the `Aₖ` entries, `χv`, `χ∂ⱼv` on
`[−π, π]³`; `χ = 1` on `K`; the `Aₖ` vanish off `K`. -/
structure FourierRepT (aK : ℝ) (P : TCoeff N) (v χ : R3 → ℝ) (d : FwdDataT N) : Prop where
  chi_one : ∀ x ∈ cubeK aK, χ x = 1
  A_zero : ∀ k i j x, x ∉ cubeK aK → P k i j x = 0
  rep_chi : ∀ x ∈ boxB, serF ⇑(uwL d.chi) x = χ x
  rep_A : ∀ k i j, ∀ x ∈ boxB, serF ⇑(uwL (d.A k i j)) x = P k i j x
  rep_V0 : ∀ x ∈ boxB, serF ⇑(uwL (d.V 0)) x = χ x * v x
  rep_V : ∀ j : Fin 3, ∀ x ∈ boxB, serF ⇑(uwL (d.V j.succ)) x = χ x * pd j v x

/-- `u = v + w`. -/
def ufunT (v : R3 → ℝ) (a : L1 Z3) (x : R3) : ℝ := v x + wfunT a x

lemma uwL_add (x y : L1 Z3) : uwL (x + y) = uwL x + uwL y := by
  ext k; simp [uwL, add_div]

lemma uwL_cvw (x y : L1 Z3) : uwL (cvw x y) = cv (uwL x) (uwL y) := by
  ext k
  have hwt : (wt k : ℂ) ≠ 0 := by exact_mod_cast (wt_pos k).ne'
  simp only [uwL, cvw, L1.mk_apply]
  field_simp

lemma serF_uwL_cvw (x y : L1 Z3) (z : R3) :
    serF ⇑(uwL (cvw x y)) z = serF ⇑(uwL x) z * serF ⇑(uwL y) z := by
  rw [uwL_cvw, serF_cv]

lemma serF_uwL_pwS (x : L1 Z3) (n : ℕ) (z : R3) :
    serF ⇑(uwL (pwS x n)) z = serF ⇑(uwL x) z ^ (n + 1) := by
  induction n with
  | zero => simp [pwS]
  | succ n ih => rw [pwS, serF_uwL_cvw, ih, pow_succ' _ (n + 1)]

lemma uwL_Rm (i : Fin 3) (x : L1 Z3) : uwL (Rm i x) = Rm i (uwL x) := by
  ext k
  rw [Rm_apply]
  simp only [uwL, L1.mk_apply, Rm_apply, Finset.sum_div, wt_flipE, mul_div_assoc]

lemma serF_Rm (i : Fin 3) (c : L1 Z3) (z : R3) :
    serF ⇑(Rm i c) z = ∑ s : Fin 3 → Bool, sgnEx i s * serF ⇑c (flipPt s z) := by
  rw [Rm, serF_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [serF_smul, serF_reix_flipE]

/-- The localized flux `Σₖ Σⱼ (Aₖ)ᵢⱼ (χu)^(k+1) (χ∂ⱼu)`. -/
def floc (P : TCoeff N) (χ u : R3 → ℝ) (i : Fin 3) (x : R3) : ℝ :=
  ∑ k : Fin N, ∑ j, P k i j x * ((χ x * u x) ^ (k.val + 1) * (χ x * pd j u x))

section pde

variable {aK : ℝ} {P : TCoeff N} {v χ : R3 → ℝ} {d : FwdDataT N} {a : L1 Z3}

lemma serF_UopT_zero (har : IsRealC a) (hr : FourierRepT aK P v χ d) {x : R3} (hx : x ∈ boxB) :
    serF ⇑(uwL (UopT d 0 a)) x = ((χ x * ufunT v a x : ℝ) : ℂ) := by
  have hR : IsRealC (Wt a) := isRealC_uwL (isRealC_DopT 0 har)
  rw [UopT, uwL_add, serF_add, serF_uwL_cvw, hr.rep_V0 x hx, hr.rep_chi x hx]
  change _ + _ * serF ⇑(Wt a) x = _
  rw [← re_serF_eq hR x]
  simp only [ufunT, wfunT, Wt]; push_cast; ring

lemma serF_UopT_succ (har : IsRealC a) (hr : FourierRepT aK P v χ d) (hv : ContDiff ℝ 2 v)
    (j : Fin 3) {x : R3} (hx : x ∈ boxB) :
    serF ⇑(uwL (UopT d j.succ a)) x = ((χ x * pd j (ufunT v a) x : ℝ) : ℂ) := by
  rw [UopT, uwL_add, serF_add, serF_uwL_cvw, hr.rep_V j x hx, hr.rep_chi x hx,
    ← re_serF_eq (isRealC_uwL (isRealC_DopT j.succ har)) x, ← pd_wfunT a j x]
  have h := congrFun (pd_add j (f := v) (g := wfunT a) (hv.differentiable (by norm_num))
    ((contDiff_wfunT a).differentiable (by norm_num))) x
  rw [show ufunT v a = fun y => v y + wfunT a y from rfl, h]
  push_cast; ring

lemma serF_fluxT (har : IsRealC a) (hr : FourierRepT aK P v χ d) (hv : ContDiff ℝ 2 v)
    (i : Fin 3) {x : R3} (hx : x ∈ boxB) :
    serF ⇑(uwL (fluxT d i a)) x = ((floc P χ (ufunT v a) i x : ℝ) : ℂ) := by
  have hsum : ∀ (t : Finset (Fin N)) (f : Fin N → L1 Z3),
      uwL (∑ k ∈ t, f k) = ∑ k ∈ t, uwL (f k) := by
    intro t f
    induction t using Finset.induction_on with
    | empty => ext k; simp [uwL]
    | insert b t hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, uwL_add, ih]
  have hsum3 : ∀ f : Fin 3 → L1 Z3, uwL (∑ j, f j) = ∑ j, uwL (f j) := by
    intro f; simp only [Fin.sum_univ_three, uwL_add]
  rw [fluxT, hsum, serF_sum]
  simp only [hsum3, serF_sum, termT, serF_uwL_cvw, serF_uwL_pwS, hr.rep_A _ _ _ x hx,
    serF_UopT_zero har hr hx, serF_UopT_succ har hr hv _ hx, floc]
  push_cast
  rfl

lemma floc_eq_zero_of_not_mem (hr : FourierRepT aK P v χ d) {u : R3 → ℝ} {i : Fin 3} {x : R3}
    (hx : x ∉ cubeK aK) : floc P χ u i x = 0 := by
  simp [floc, hr.A_zero _ _ _ x hx]

lemma floc_eq_tFlux (hr : FourierRepT aK P v χ d) {u : R3 → ℝ} (i : Fin 3) {x : R3}
    (hx : x ∈ cubeQ) : floc P χ u i x = tFlux P u i x := by
  by_cases hK : x ∈ cubeK aK
  · simp only [floc, tFlux, hr.chi_one x hK, one_mul, pdW_eq_pd _ _ hx]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [floc_eq_zero_of_not_mem hr hK]
    simp [tFlux, hr.A_zero _ _ _ x hK]

/-- On `Q` the reflected flux series is the flux. -/
lemma gfun_eq_tFlux (haK : 0 < aK) (har : IsRealC a) (hr : FourierRepT aK P v χ d)
    (hv : ContDiff ℝ 2 v) (i : Fin 3) {x : R3} (hx : x ∈ cubeQ) :
    gfun d i a x = tFlux P (ufunT v a) i x := by
  have hR : serF ⇑(Gc d i a) x = ((tFlux P (ufunT v a) i x : ℝ) : ℂ) := by
    rw [Gc, uwL_Rm, serF_Rm, Finset.sum_eq_single (fun _ => false)]
    · rw [flipPt_false, serF_fluxT har hr hv i (flipPt_false x ▸ flipPt_mem_boxB _ hx),
        floc_eq_tFlux hr i hx]
      simp [sgnEx, sg]
    · intro s _ hs
      rw [serF_fluxT har hr hv i (flipPt_mem_boxB s hx),
        floc_eq_zero_of_not_mem hr (flipPt_not_mem_cubeK haK hs hx)]
      simp
    · simp
  rw [gfun, hR, Complex.ofReal_re]

/-- **Prop. F′ (ii).** At an odd, real fixed point, `u = v + w` solves the divergence-form
equation `Δu + ∇·F_P(u) = 0` in `Q`. -/
theorem ufunT_solves (haK : 0 < aK) (hfix : PhiT d a = a) (har : IsRealC a)
    (hr : FourierRepT aK P v χ d) (hv : ContDiff ℝ 2 v) (hharm : ∀ x, lap v x = 0)
    {x : R3} (hx : x ∈ cubeQ) :
    lapW (ufunT v a) x + ∑ i, pdW i (tFlux P (ufunT v a) i) x = 0 := by
  have hu : lapW (ufunT v a) x = -∑ i, pd i (gfun d i a) x := by
    rw [lapW_eq_lap _ hx, show ufunT v a = fun y => v y + wfunT a y from rfl,
      lap_add hv (contDiff_wfunT a), hharm, zero_add, lap_wfunT hfix]
  have hg : ∀ i, pd i (gfun d i a) x = pdW i (tFlux P (ufunT v a) i) x := by
    intro i
    rw [pdW_eq_pd _ _ hx, pd, pd]
    have hev : gfun d i a =ᶠ[𝓝 x] tFlux P (ufunT v a) i :=
      Filter.eventually_of_mem (isOpen_cubeQ.mem_nhds hx) fun y hy =>
        gfun_eq_tFlux haK har hr hv i hy
    rw [hev.fderiv_eq]
  rw [hu]
  simp only [hg]
  ring

end pde

theorem contDiff_ufunT {v : R3 → ℝ} (a : L1 Z3) (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 2 (ufunT v a) :=
  hv.add (contDiff_wfunT a)

theorem ufunT_eq_on_boundary {v : R3 → ℝ} {a : L1 Z3} (ha : IsOddC a) {x : R3}
    (hx : x ∈ cubeQc \ cubeQ) : ufunT v a x = v x := by
  simp [ufunT, wfunT_eq_zero_of_boundary ha hx]

/-- **Prop. F′, conditional on the Fourier representation.** For real represented data with
`‖χ‖ ≤ c_χ`, `‖V n‖ ≤ m ≤ 1/3`, `Σᵢⱼ‖(Aₖ)ᵢⱼ‖ ≤ Λ`, `128√3 Λ c_χ m ≤ 1` and `64√3 Λ m² ≤ r₀`,
the Dirichlet problem has a small solution in the sense of `IsSmallSolT`. -/
theorem exists_isSmallSolT_of_rep {aK : ℝ} (haK : 0 < aK) {P : TCoeff N} {v χ : R3 → ℝ}
    {d : FwdDataT N} (hr : FourierRepT aK P v χ d) (hd : d.IsReal) (hv : ContDiff ℝ 2 v)
    (hharm : ∀ x, lap v x = 0) {cχ m Λ r₀ : ℝ} (hΛ : 0 ≤ Λ)
    (hA : ∀ k, ∑ i, ∑ j, ‖d.A k i j‖ ≤ Λ) (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m)
    (hm : m ≤ 1 / 3) (hsmall : 128 * √3 * Λ * cχ * m ≤ 1) (hr₀ : 64 * √3 * Λ * m ^ 2 ≤ r₀) :
    ∃ u, IsSmallSolT P r₀ v u := by
  obtain ⟨a, hao, har, ha, hfix⟩ := exists_fixedPoint_PhiT_oddReal d hd hΛ hA hχ hV hm hsmall
  refine ⟨ufunT v a, (contDiff_ufunT a hv).contDiffOn, fun x hx => ufunT_solves haK hfix har hr
    hv hharm hx, fun x hx => ufunT_eq_on_boundary hao hx, ?_⟩
  have hw : (fun x => ufunT v a x - v x) = wfunT a := funext fun x => by simp [ufunT]
  rw [hw]
  obtain ⟨hs, hle⟩ := x2NormLe_wfunT hao
  exact ⟨hs, hle.trans (ha.trans hr₀)⟩

end MathlibExt.Analysis.Scattering.QuasiTensorForward3D
