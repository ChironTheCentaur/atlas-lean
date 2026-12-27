/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellModes3D
public import MathlibExt.Analysis.Scattering.KerrMaxwellPropF3D
public import MathlibExt.Analysis.Scattering.QuadGradUnique3D

/-!
# Uniqueness of small Kerr solutions (rung R2, Part C)

* **Series lemma** (`eq_serF_pecCoeff`): a field `w` continuous on `Q̄` with `ν×w = 0` and
  summable mixed coefficients equals, on `Q`, the series `Σₙ (−pecCoeff w j n) e^{in·x}`
  componentwise. Proof: the extension of `wⱼ` that is even in `xⱼ` and odd in the other
  variables is continuous and `2π`-periodic, with torus coefficients `−pecCoeff w j n`.
* **A small solution is a fixed point** (`phiK_coefK_of_sol`): if `u` is a small solution, the
  weighted coefficients `a` of `u − v` satisfy `Φ(a) = a` for R1's map `Φ`, because
  `pecCoeff(∇×∇×w − k²w) = A(n) pecCoeff(w)` (Part B) and `A(n)` is invertible
  (`k² ∈ ℤ + ½`). Energy uniqueness is not available for Maxwell.
* **Uniqueness** (`isSmallSolK_unique`): below an explicit radius `Φ` is a contraction on the
  ball, so two small solutions with the same datum agree on `Q̄`. Corollaries:
  `existsUnique_smallSolK` and `kDataClose_of_neumannClose` (R0's ∃-form data hypothesis bounds
  every pair of small solutions).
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

/-! ### The mixed extension -/

/-- `Π_{i ≠ j} sgn(sin xᵢ)`. -/
def mixS (j : Fin 3) (x : R3) : ℝ := ∏ i, if i = j then 1 else Real.sign (Real.sin (x i))

/-- The extension of `f` that is even in `xⱼ`, odd in the other variables and `2π`-periodic. -/
def mixP (j : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ :=
  (mixS j x : ℂ) * f (fun i => Real.arccos (Real.cos (x i)))

lemma abs_mixS_le (j : Fin 3) (x : R3) : |mixS j x| ≤ 1 := by
  rw [mixS, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  split_ifs
  · simp
  · exact abs_sign_le _

lemma mixP_eq_of_mem (j : Fin 3) (f : R3 → ℂ) {x : R3} (hx : x ∈ cubeQ) : mixP j f x = f x := by
  have hx' : ∀ i, 0 < x i ∧ x i < π := fun i => hx i (mem_univ i)
  have h1 : mixS j x = 1 := Finset.prod_eq_one fun i _ => by
    split_ifs
    · rfl
    · exact Real.sign_of_pos (Real.sin_pos_of_pos_of_lt_pi (hx' i).1 (hx' i).2)
  have h2 : (fun i => Real.arccos (Real.cos (x i))) = x := funext fun i =>
    Real.arccos_cos (hx' i).1.le (hx' i).2.le
  simp [mixP, h1, h2]

lemma mixP_periodic (j : Fin 3) (f : R3 → ℂ) (x : R3) (n : Fin 3 → ℤ) :
    mixP j f (fun i => x i + n i * (2 * π)) = mixP j f x := by
  simp only [mixP, mixS, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

lemma mixS_flipPt (j : Fin 3) (s : Fin 3 → Bool) (x : R3) :
    mixS j (flipPt s x) = (∏ i, if i = j then (1 : ℝ) else (sg (s i) : ℝ)) * mixS j x := by
  rw [mixS, mixS, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · simp
  · simp only [flipPt]
    cases s i <;> simp [sg, Real.sin_neg, Real.sign_neg]

lemma mixP_flipPt (j : Fin 3) (f : R3 → ℂ) (s : Fin 3 → Bool) (x : R3) :
    mixP j f (flipPt s x) = sgnEx j s * mixP j f x := by
  have hc : (fun i => Real.arccos (Real.cos (flipPt s x i))) =
      fun i => Real.arccos (Real.cos (x i)) := funext fun i => by
    simp only [flipPt]
    cases s i <;> simp [sg, Real.cos_neg]
  rw [mixP, mixP, hc, mixS_flipPt, sgnEx_eq_prod]
  push_cast
  rw [← mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma arccos_cos_face {t : ℝ} (h : Real.sin t = 0) :
    Real.arccos (Real.cos t) = 0 ∨ Real.arccos (Real.cos t) = π := by
  have hc : Real.cos t = 1 ∨ Real.cos t = -1 := by
    have := Real.sin_sq_add_cos_sq t
    rw [h] at this
    have : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  rcases hc with hc | hc
  · left; rw [hc, Real.arccos_one]
  · right; rw [hc, Real.arccos_neg_one]

/-- The extension is continuous when `f` is continuous on `Q̄` and zero on the faces
`xᵢ ∈ {0, π}`, `i ≠ j`. -/
theorem continuous_mixP {j : Fin 3} {f : R3 → ℂ} (hw : ContinuousOn f cubeQc)
    (hb : ∀ x ∈ cubeQc, ∀ i, i ≠ j → (x i = 0 ∨ x i = π) → f x = 0) :
    Continuous (mixP j f) := by
  set G : R3 → ℂ := fun x => f (fun i => Real.arccos (Real.cos (x i)))
  have hfold : Continuous fun x : R3 => fun i => Real.arccos (Real.cos (x i)) := by fun_prop
  have hG : Continuous G := hw.comp_continuous hfold fold_mem_cubeQc
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hz : ∀ i, i ≠ j → Real.sin (x₀ i) ≠ 0
  · have hsg : ∀ i, ContinuousAt (fun x : R3 =>
        if i = j then (1 : ℝ) else Real.sign (Real.sin (x i))) x₀ := fun i => by
      by_cases hij : i = j
      · simp only [hij, ite_true]; exact continuousAt_const
      simp only [hij, ite_false]
      have hc : ContinuousAt (fun x : R3 => Real.sin (x i)) x₀ :=
        (Real.continuous_sin.comp (continuous_apply i)).continuousAt
      rcases lt_or_gt_of_ne (hz i hij) with h | h
      · refine (continuousAt_const (y := (-1 : ℝ))).congr ?_
        filter_upwards [hc.eventually (gt_mem_nhds h)] with x hx
        exact (Real.sign_of_neg hx).symm
      · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [hc.eventually (lt_mem_nhds h)] with x hx
        exact (Real.sign_of_pos hx).symm
    have hp : ContinuousAt (mixS j) x₀ := tendsto_finsetProd _ fun i _ => hsg i
    exact (Complex.continuous_ofReal.continuousAt.comp hp).mul hG.continuousAt
  · push Not at hz
    obtain ⟨i, hij, hi⟩ := hz
    have hG0 : G x₀ = 0 := hb _ (fold_mem_cubeQc x₀) i hij (arccos_cos_face hi)
    have hval : mixP j f x₀ = 0 := by
      simp only [mixP]; rw [show f _ = G x₀ from rfl, hG0, mul_zero]
    rw [ContinuousAt, hval]
    refine squeeze_zero_norm (fun x => ?_) (by simpa [hG0] using hG.norm.tendsto x₀)
    rw [mixP, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_mixS_le j x)

/-! ### On the torus -/

/-- The `2π`-periodization of a complex function on the unit torus. -/
def perTC (h : R3 → ℂ) (z : UnitAddTorus (Fin 3)) : ℂ :=
  h fun i => 2 * π * (AddCircle.equivIoc 1 (-1 / 2) (z i) : ℝ)

lemma perTC_mixP_comp (j : Fin 3) (f : R3 → ℂ) (y : R3) :
    perTC (mixP j f) (fun i => ((y i : ℝ) : UnitAddCircle)) = mixP j f ((2 * π) • y) := by
  change mixP j f (fun i => 2 * π * toIocMod one_pos (-1 / 2) (y i)) = _
  have : (fun i => 2 * π * toIocMod one_pos (-1 / 2) (y i)) =
      fun i => ((2 * π) • y) i + ((-(toIocDiv one_pos (-1 / 2) (y i)) : ℤ) : ℝ) * (2 * π) := by
    funext i
    rw [toIocMod, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast; ring
  rw [this]
  exact mixP_periodic j f _ (fun i => -(toIocDiv one_pos (-1 / 2) (y i)))

theorem continuous_perTC_mixP {j : Fin 3} {f : R3 → ℂ} (hw : ContinuousOn f cubeQc)
    (hb : ∀ x ∈ cubeQc, ∀ i, i ≠ j → (x i = 0 ∨ x i = π) → f x = 0) :
    Continuous (perTC (mixP j f)) := by
  rw [← (IsOpenQuotientMap.piMap fun _ : Fin 3 =>
    (QuotientAddGroup.isOpenQuotientMap_mk
      (N := AddSubgroup.zmultiples (1 : ℝ)))).continuous_comp_iff]
  have : (perTC (mixP j f) ∘ Pi.map fun _ => QuotientAddGroup.mk) =
      fun y : R3 => mixP j f ((2 * π) • y) := funext fun y => perTC_mixP_comp j f y
  rw [this]
  exact (continuous_mixP hw hb).comp (continuous_const_smul _)

/-- The mixed coefficient of a scalar function (the kernel of `pecCoeff`). -/
def pecCo (f : R3 → ℂ) (j : Fin 3) (n : Z3) : ℂ :=
  ((1 / π ^ 3 : ℝ) : ℂ) * ∫ x in cubeQ, f x * pecTest j n x

lemma pecCoeff_eq_pecCo (w : VF) (j : Fin 3) (n : Z3) :
    pecCoeff w j n = pecCo (fun x => w x j) j n := rfl

lemma pecProd_neg (j : Fin 3) (n : Z3) (x : R3) : pecProd j (-n) x = -pecTest j n x := by
  simp only [pecProd, pecTest, Pi.neg_apply, Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg,
    Fin.prod_univ_three]
  fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq]

/-- **The torus coefficients of the mixed extension are `−pecCo f j n`.** -/
theorem mFourierCoeff_perTC_mixP {j : Fin 3} {f : R3 → ℂ} (hw : ContinuousOn f cubeQc)
    (hb : ∀ x ∈ cubeQc, ∀ i, i ≠ j → (x i = 0 ∨ x i = π) → f x = 0) (n : Z3) :
    UnitAddTorus.mFourierCoeff (perTC (mixP j f)) n = -pecCo f j n := by
  set g : R3 → ℂ := fun y => mixP j f y * ex (-n) y
  have hgc : Continuous g := (continuous_mixP hw hb).mul (continuous_ex _)
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n (fun _ => -1 / 2)]
  change ∫ x in boxS, _ = _
  have h1 : ∫ x in boxS, UnitAddTorus.mFourier (-n) (fun i => ((x i : ℝ) : UnitAddCircle)) •
      perTC (mixP j f) (fun i => ((x i : ℝ) : UnitAddCircle)) =
      ∫ x, (boxBo.indicator g) ((2 * π) • x) := by
    rw [← integral_indicator measurableSet_boxS]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change _ = boxBo.indicator g ((2 * π) • x)
    by_cases hx : x ∈ boxS
    · rw [indicator_of_mem hx, indicator_of_mem ((mem_boxS_iff x).1 hx), perTC_mixP_comp,
        mFourier_coe, smul_eq_mul]
      simp only [g]; ring
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((mem_boxS_iff x).2 h))]
  rw [h1, integral_comp_two_pi_smul, integral_indicator measurableSet_boxBo,
    setIntegral_congr_set boxBo_ae_eq,
    integral_boxB_eq_sum (hgc.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc))]
  have hterm : ∀ s : Fin 3 → Bool, ∀ x ∈ cubeQ, g (flipPt s x) =
      f x * (sgnEx j s * ex (-n) (flipPt s x)) := fun s x hx => by
    simp only [g, mixP_flipPt, mixP_eq_of_mem j f hx]
    ring
  have hint : ∀ s : Fin 3 → Bool,
      IntegrableOn (fun x => f x * (sgnEx j s * ex (-n) (flipPt s x))) cubeQ := fun s =>
    ((hw.mul (continuous_const.mul ((continuous_ex _).comp (continuous_flipPt s))).continuousOn)
      |>.integrableOn_compact isCompact_cubeQc).mono_set cubeQ_subset_cubeQc
  have hS : ∑ s : Fin 3 → Bool, ∫ x in cubeQ, g (flipPt s x) =
      ∫ x in cubeQ, -8 * (f x * pecTest j n x) := by
    rw [Finset.sum_congr rfl fun s _ => setIntegral_congr_fun isOpen_cubeQ.measurableSet
      (hterm s), ← integral_finsetSum _ fun s _ => hint s]
    refine setIntegral_congr_fun isOpen_cubeQ.measurableSet fun x _ => ?_
    rw [← Finset.mul_sum, sum_sgnEx_ex_flipPt, pecProd_neg]
    ring
  rw [hS, integral_const_mul, pecCo, Complex.real_smul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- **Inversion.** With summable mixed coefficients the extension equals its series. -/
theorem mixP_eq_serF {j : Fin 3} {f : R3 → ℂ} (hw : ContinuousOn f cubeQc)
    (hb : ∀ x ∈ cubeQc, ∀ i, i ≠ j → (x i = 0 ∨ x i = π) → f x = 0)
    (hs : Summable fun n => ‖pecCo f j n‖) (x : R3) :
    mixP j f x = serF (fun n => -pecCo f j n) x := by
  set F : C(UnitAddTorus (Fin 3), ℂ) := ⟨perTC (mixP j f), continuous_perTC_mixP hw hb⟩
  have hcoef : UnitAddTorus.mFourierCoeff F = fun n => -pecCo f j n :=
    funext fun n => mFourierCoeff_perTC_mixP hw hb n
  set z : UnitAddTorus (Fin 3) := fun i => ((x i / (2 * π) : ℝ) : UnitAddCircle)
  have H := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F)
    (by rw [hcoef]; exact (hs.congr fun n => (norm_neg _).symm).of_norm) z
  rw [hcoef] at H
  have hx2 : (2 * π) • (fun i => x i / (2 * π)) = x := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  have hm : ∀ n, UnitAddTorus.mFourier n z = ex n x := fun n => by
    rw [show z = fun i => (((fun i => x i / (2 * π)) i : ℝ) : UnitAddCircle) from rfl,
      mFourier_coe, hx2]
  simp only [hm] at H
  have hfz : F z = mixP j f x := by
    change perTC (mixP j f) (fun i => (((fun i => x i / (2 * π)) i : ℝ) : UnitAddCircle)) = _
    rw [perTC_mixP_comp, hx2]
  rw [← hfz, serF, ← H.tsum_eq]
  exact tsum_congr fun k => by rw [smul_eq_mul, smul_eq_mul, mul_comm]

/-- **Series lemma.** A field continuous on `Q̄`, with `ν×w = 0` on `∂Q` and summable mixed
coefficients in slot `j`, equals `Σₙ (−pecCoeff w j n) e^{in·x}` in that slot on `Q`. -/
theorem eq_serF_pecCoeff {w : VF} (hw : ContinuousOn w cubeQc)
    (hwt : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → w x j = 0) (j : Fin 3)
    (hs : Summable fun n => ‖pecCoeff w j n‖) {x : R3} (hx : x ∈ cubeQ) :
    w x j = serF (fun n => -pecCoeff w j n) x := by
  have hc : ContinuousOn (fun y => w y j) cubeQc := (continuous_apply j).comp_continuousOn hw
  rw [← mixP_eq_of_mem j (fun y => w y j) hx]
  exact mixP_eq_serF hc (fun y hy i hij hi => hwt y hy i hi j (Ne.symm hij)) hs x

/-! ### The weighted coefficients of a field -/

lemma norm_wt2_mul (n : Z3) (p : ℂ) : ‖(wt2 n : ℂ) * -p‖ = (1 + n1Norm n) ^ 2 * ‖p‖ := by
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (wt2_pos n).le, wt2_eq,
    n1Norm_eq_k1]

/-- The weighted coefficient family `aⱼ(n) = (1+|n|₁)² (−pecCoeff w j n)` of a field with
finite `W²,𝒫` norm. -/
def coefK (w : VF) (hs : ∀ j, Summable fun n => (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖) : VC :=
  WithLp.toLp 1 fun j => L1.mk (fun n => (wt2 n : ℂ) * -pecCoeff w j n)
    ((hs j).congr fun n => (norm_wt2_mul n _).symm)

variable {w : VF} {hs : ∀ j, Summable fun n => (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖}

lemma coefK_apply (j : Fin 3) (n : Z3) : coefK w hs j n = (wt2 n : ℂ) * -pecCoeff w j n := rfl

lemma uw2_coefK (j : Fin 3) (n : Z3) : uw2 (coefK w hs j) n = -pecCoeff w j n := by
  rw [uw2_apply, coefK_apply]
  have : (wt2 n : ℂ) ≠ 0 := by exact_mod_cast (wt2_pos n).ne'
  field_simp

lemma norm_coefK_le {r : ℝ} (hW : W2PNormLe w r) : ‖coefK w hW.1‖ ≤ r := by
  rw [norm_VC]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hW.2
  rw [L1.norm_eq]
  exact tsum_congr fun n => by rw [coefK_apply, norm_wt2_mul]

lemma summable_norm_pecCoeff (hs : ∀ j, Summable fun n => (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖)
    (j : Fin 3) : Summable fun n => ‖pecCoeff w j n‖ :=
  (hs j).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ =>
    le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))

/-- On `Q`, the field is the series of its coefficient family. -/
theorem wfunK_coefK (hw : ContinuousOn w cubeQc)
    (hwt : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → w x j = 0) {x : R3}
    (hx : x ∈ cubeQ) : wfunK (coefK w hs) x = w x := by
  funext j
  change serF ⇑(uw2 (coefK w hs j)) x = w x j
  rw [eq_serF_pecCoeff hw hwt j (summable_norm_pecCoeff hs j) hx]
  congr 1
  funext n
  exact uw2_coefK j n

/-! ### A small solution is a fixed point of `Φ` -/

lemma pecCoeff_congr {f g : VF} (h : ∀ x ∈ cubeQ, f x = g x) (j : Fin 3) (n : Z3) :
    pecCoeff f j n = pecCoeff g j n := by
  unfold pecCoeff
  congr 1
  exact setIntegral_congr_fun isOpen_cubeQ.measurableSet fun x hx => by rw [h x hx]

lemma pecCoeff_neg (f : VF) (j : Fin 3) (n : Z3) :
    pecCoeff (fun x => -f x) j n = -pecCoeff f j n := by
  unfold pecCoeff
  rw [← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.neg_apply, neg_mul]

lemma Lsym_symm (k : ℝ) (n : Z3) (l m : Fin 3) : Lsym k n l m = Lsym k n m l := by
  unfold Lsym
  rw [mul_comm]
  by_cases h : l = m
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte]

lemma Linv_symm (k : ℝ) (n : Z3) (l m : Fin 3) : Linv k n l m = Linv k n m l := by
  unfold Linv
  rw [mul_comm ((n l : ℝ))]
  by_cases h : l = m
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte]

lemma Linv_mul_Lsym_C (d : KFwdData) (n : Z3) (l p : Fin 3) :
    ∑ m, (Linv d.k n l m : ℂ) * (Lsym d.k n m p : ℂ) = if l = p then 1 else 0 := by
  have h := Lsym_mul_Linv_C d n p l
  rw [show (if l = p then (1 : ℂ) else 0) = if p = l then 1 else 0 by
    by_cases hh : l = p
    · subst hh; rfl
    · simp only [hh, Ne.symm hh, ↓reduceIte]]
  rw [← h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Linv_symm d.k n l m, Lsym_symm d.k n m p, mul_comm]

lemma symbol_eq_Lsym (k : ℝ) (n : Z3) (j l : Fin 3) :
    ((if j = l then nsqZ n - ((k ^ 2 : ℝ) : ℂ) else 0) - (n j : ℂ) * (n l : ℂ)) =
      (Lsym k n l j : ℂ) := by
  unfold Lsym sqn nsqZ
  by_cases h : j = l
  · subst h; simp only [ite_true]; push_cast; ring
  · simp only [h, Ne.symm h, ↓reduceIte]; push_cast; ring

/-- **A small solution gives a fixed point.** If `u` is a small solution for `q` with datum `v`
and the data coefficients represent `q`, `χ`, `χv` (`KRep`), then the weighted coefficient family
of `u − v` is a fixed point of `Φ`. -/
theorem phiK_coefK_of_sol {aK : ℝ} (haK : 0 < aK) {q : R3 → ℝ} {v : VF} {d : KFwdData}
    (hr : KRep aK q v d) (hv : IsMaxData d.k v) {r₀ : ℝ} {u : VF}
    (hu : IsSmallSolK q d.k r₀ v u) :
    PhiK d (coefK (fun x => u x - v x) hu.2.2.2.1) = coefK (fun x => u x - v x) hu.2.2.2.1 := by
  set w : VF := fun x => u x - v x with hwdef
  set a := coefK w hu.2.2.2.1
  have hvC : ContDiffOn ℝ 2 v cubeQc := (hv.1.of_le (by norm_num)).contDiffOn
  have hwC : ContDiffOn ℝ 2 w cubeQc := hu.1.sub hvC
  have hwt : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → w x j = 0 :=
    fun x hx i hi j hj => by simp [w, hu.2.2.1 x hx i hi j hj]
  have hrep : ∀ x ∈ cubeQ, u x = v x + wfunK a x := fun x hx => by
    rw [wfunK_coefK hwC.continuousOn hwt hx]; simp [w]
  have hF : ∀ l, ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (FK d a l) x = 0 := fun l x hx hK => by
    rw [fn2_FK_eq hr a l hx, hr.q_zero x hK]; simp
  set G : VF := wfunK (RV (FK d a))
  have hG : ∀ x ∈ cubeQ, (curlW (curlW w) x - ((d.k ^ 2 : ℝ) : ℂ) • w x) = -G x := by
    intro x hx
    have e1 := curlW_curlW_sub hu.1 hvC (cubeQ_subset_cubeQc hx)
    rw [curlW_curlW_eq v hx, hv.2 x] at e1
    have e2 := hu.2.1 x hx
    funext l
    have e3 : G x l = ((q x * nsq (u x) : ℝ) : ℂ) * u x l := by
      change fn2 (Rm l (FK d a l)) x = _
      rw [fn2_Rm_of_vanish haK l _ (hF l) hx, fn2_FK_eq hr a l (mem_boxB_of_mem_cubeQ hx),
        hrep x hx]
      rfl
    have e1l := congrFun e1 l
    have e2l := congrFun e2 l
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Pi.neg_apply] at e1l e2l ⊢
    rw [e1l, e3]
    simp only [w, Pi.sub_apply]
    linear_combination e2l
  have hkey : ∀ l n, ∑ j, (Lsym d.k n l j : ℂ) * uw2 (a j) n = -uw2 (RV (FK d a) l) n := by
    intro l n
    have h1 := pecCoeff_maxwell hwC hwt d.k l n
    rw [pecCoeff_congr hG, pecCoeff_neg, pecCoeff_wfunK (isPEC_RV _)] at h1
    simp only [symbol_eq_Lsym] at h1
    have h2 : ∀ j, pecCoeff w j n = -uw2 (a j) n := fun j => by rw [uw2_coefK, neg_neg]
    simp only [h2, mul_neg, Finset.sum_neg_distrib, neg_neg] at h1
    linear_combination h1
  ext1 l; ext n
  have hw2 : (wt2 n : ℂ) ≠ 0 := by exact_mod_cast (wt2_pos n).ne'
  have hb : uw2 (a l) n = ∑ m, (Linv d.k n l m : ℂ) * (-uw2 (RV (FK d a) m) n) := by
    simp only [← hkey, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, Linv_mul_Lsym_C, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have ha : a l n = (wt2 n : ℂ) * uw2 (a l) n := by
    rw [uw2_apply]; field_simp
  rw [ha, hb]
  simp only [PhiK, PiLp.neg_apply, lp.coeFn_neg, Pi.neg_apply, LinvV_apply, uw2_apply]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

/-! ### Uniqueness -/

/-- **Two small solutions with a common representation agree on `Q̄`**, when
`24 c_k Λ c_χ (m + c_χ r₀)² < 1`. -/
theorem eqOn_of_isSmallSolK_rep {aK : ℝ} (haK : 0 < aK) {q : R3 → ℝ} {v : VF} {d : KFwdData}
    (hr : KRep aK q v d) (hv : IsMaxData d.k v) {cχ m Λ r₀ : ℝ}
    (hχ : ‖d.chi‖ ≤ cχ) (hV : ‖d.V‖ ≤ m) (hq : ‖d.qt‖ ≤ Λ)
    (hsmall : 24 * ck d.k * Λ * cχ * (m + cχ * r₀) ^ 2 < 1) {u u' : VF}
    (hu : IsSmallSolK q d.k r₀ v u) (hu' : IsSmallSolK q d.k r₀ v u') : EqOn u u' cubeQc := by
  set a := coefK (fun x => u x - v x) hu.2.2.2.1
  set b := coefK (fun x => u' x - v x) hu'.2.2.2.1
  have hc0 : 0 ≤ cχ := (norm_nonneg _).trans hχ
  have hUa : ‖UK d a‖ ≤ m + cχ * r₀ :=
    (norm_UK_le hχ hV a).trans (by gcongr; exact norm_coefK_le hu.2.2.2)
  have hUb : ‖UK d b‖ ≤ m + cχ * r₀ :=
    (norm_UK_le hχ hV b).trans (by gcongr; exact norm_coefK_le hu'.2.2.2)
  have hab : a = b := by
    have h := norm_PhiK_sub_le hq hχ hUa hUb
    rw [phiK_coefK_of_sol haK hr hv hu, phiK_coefK_of_sol haK hr hv hu'] at h
    have h0 : ‖a - b‖ = 0 := by
      have := norm_nonneg (a - b)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hvC : ContDiffOn ℝ 2 v cubeQc := (hv.1.of_le (by norm_num)).contDiffOn
  have hwt : ∀ {u : VF}, IsSmallSolK q d.k r₀ v u →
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

/-- The uniqueness radius: `1 / (5 (C_d + C_χ + 1) (c_k Λ C_χ + 1))` with `Λ = 16 C_W |M|`. -/
def uniqRadK (k M Cd cχ : ℝ) : ℝ := 1 / (5 * (Cd + cχ + 1) * (ck k * (16 * CW * |M|) * cχ + 1))

lemma uniqRadK_pos {k M Cd cχ : ℝ} (hCd : 0 ≤ Cd) (hχ : 0 ≤ cχ) : 0 < uniqRadK k M Cd cχ := by
  have := CW_nonneg; have := ck_pos k
  unfold uniqRadK; positivity

lemma small_of_le_uniqRadK {k M Cd cχ ρ₀ r₀ m : ℝ} (hCd : 0 ≤ Cd) (hχ : 0 ≤ cχ)
    (hr : 0 ≤ r₀) (hρ₁ : ρ₀ ≤ uniqRadK k M Cd cχ) (hr₁ : r₀ ≤ uniqRadK k M Cd cχ) (hm0 : 0 ≤ m)
    (hm : m ≤ Cd * ρ₀) : 24 * ck k * (16 * CW * |M|) * cχ * (m + cχ * r₀) ^ 2 < 1 := by
  have := CW_nonneg; have := ck_pos k
  set P := ck k * (16 * CW * |M|) * cχ + 1 with hP
  set T := Cd + cχ + 1 with hT'
  have hP1 : 1 ≤ P := by
    have : 0 ≤ ck k * (16 * CW * |M|) * cχ := by positivity
    linarith
  have hT : 0 < T := by positivity
  set R := uniqRadK k M Cd cχ with hR'
  have hRpos : 0 < R := uniqRadK_pos hCd hχ
  have hR : R * (5 * T * P) = 1 := by
    rw [hR', uniqRadK, ← hT', ← hP]; field_simp
  have hs0 : 0 ≤ m + cχ * r₀ := by positivity
  have hs : m + cχ * r₀ ≤ T * R := by
    have h1 : Cd * ρ₀ ≤ Cd * R := mul_le_mul_of_nonneg_left hρ₁ hCd
    have h2 : cχ * r₀ ≤ cχ * R := mul_le_mul_of_nonneg_left hr₁ hχ
    have : T * R = Cd * R + cχ * R + R := by rw [hT']; ring
    linarith
  have hs' : (m + cχ * r₀) * (5 * P) ≤ 1 := by
    calc (m + cχ * r₀) * (5 * P) ≤ T * R * (5 * P) := by gcongr
      _ = 1 := by rw [← hR]; ring
  have hsq : ((m + cχ * r₀) * (5 * P)) ^ 2 ≤ 1 := by
    have : 0 ≤ (m + cχ * r₀) * (5 * P) := by positivity
    nlinarith
  have e : 24 * ck k * (16 * CW * |M|) * cχ * (m + cχ * r₀) ^ 2 =
      24 / 25 * ((P - 1) / P ^ 2) * ((m + cχ * r₀) * (5 * P)) ^ 2 := by
    rw [hP]; field_simp; ring
  rw [e]
  have hfrac : (P - 1) / P ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hfrac0 : 0 ≤ (P - 1) / P ^ 2 := div_nonneg (by linarith) (by positivity)
  calc 24 / 25 * ((P - 1) / P ^ 2) * ((m + cχ * r₀) * (5 * P)) ^ 2
      ≤ 24 / 25 * ((P - 1) / P ^ 2) * 1 := by gcongr
    _ < 1 := by nlinarith

/-- **Uniqueness of small solutions** (HANDOFF_R2 Part C). For `0 < a < π/2`, `M`, `k > 0` with
`k² ∈ ℤ + ½` there is `r₁ > 0` such that for `ρ₀, r₀ ∈ [0, r₁]`, every `q ∈ 𝒦(a, M)` and every
Maxwell datum `v` with `‖v‖_{C⁴(Q̄)} ≤ ρ₀`, two small solutions agree on `Q̄`. -/
theorem isSmallSolK_unique {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 ≤ ρ₀ → 0 ≤ r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v → C4LeV v ρ₀ →
        ∀ u u' : VF, IsSmallSolK q k r₀ v u → IsSmallSolK q k r₀ v u' → EqOn u u' cubeQc := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_dataSizeK_le ha ha2
  have hχ0 : 0 ≤ chiSizeK a := wSize2_nonneg _
  refine ⟨uniqRadK k M Cd (chiSizeK a), uniqRadK_pos hCd0 hχ0,
    fun ρ₀ r₀ _hρ hr hρ₁ hr₁ q hq v hv hvρ u u' hu hu' => ?_⟩
  obtain ⟨d, rfl, hrep, hχ, hV, hqn⟩ := exists_kFwdData ha ha2 hq hk hk2 hv.1
  have hm0 : 0 ≤ dataSizeK a v :=
    Finset.sum_nonneg fun _ _ => add_nonneg (wSize2_nonneg _) (wSize2_nonneg _)
  exact eqOn_of_isSmallSolK_rep ha hrep hv hχ hV hqn
    (small_of_le_uniqRadK hCd0 hχ0 hr hρ₁ hr₁ hm0 (hCd v ρ₀ hv.1 hvρ)) hu hu'

/-! ### Corollaries -/

lemma c4LeV_mono {v : VF} {ρ ρ' : ℝ} (h : C4LeV v ρ) (hρ : ρ ≤ ρ') : C4LeV v ρ' :=
  fun x hx n hn => (h x hx n hn).trans hρ

/-- **Existence and uniqueness.** Below `r₁`, for each `r₀` there is `ρ₁ ≤ r₁` such that every
datum with `‖v‖_{C⁴(Q̄)} ≤ ρ₁` has a small solution, unique on `Q̄`: the data map is well
defined. -/
theorem existsUnique_smallSolK {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ r₁ ∧
      ∀ q : R3 → ℝ, KClass a M q → ∀ v : VF, IsMaxData k v → C4LeV v ρ₁ →
        ∃ u, IsSmallSolK q k r₀ v u ∧ ∀ u', IsSmallSolK q k r₀ v u' → EqOn u u' cubeQc := by
  obtain ⟨r₁, hr₁, hU⟩ := isSmallSolK_unique ha ha2 M hk hk2
  refine ⟨r₁, hr₁, fun r₀ hr₀ hr₀₁ => ?_⟩
  obtain ⟨ρ, hρ, hE⟩ := exists_isSmallSolK ha ha2 M hk hk2 hr₀
  refine ⟨min ρ r₁, lt_min hρ hr₁, min_le_right _ _, fun q hq v hv hvρ => ?_⟩
  obtain ⟨u, hu⟩ := hE q hq v hv (c4LeV_mono hvρ (min_le_left _ _))
  exact ⟨u, hu, fun u' hu' => hU _ r₀ (lt_min hρ hr₁).le hr₀.le (min_le_right _ _) hr₀₁ q hq v
    hv hvρ u u' hu hu'⟩

lemma tanCurlSq_congr {f g : VF} (h : EqOn f g cubeQc) : tanCurlSq f = tanCurlSq g := by
  unfold tanCurlSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hc : ∀ c : ℝ, c ∈ Icc 0 π → ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
      ‖curlW f (Fin.insertNth i c y) j‖ ^ 2 =
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW g (Fin.insertNth i c y) j‖ ^ 2 :=
    fun c hc => setIntegral_congr_fun measurableSet_Icc fun y hy => by
      rw [curlW_congr h (insertNth_mem_cubeQc i hc hy)]
  rw [hc 0 ⟨le_rfl, Real.pi_pos.le⟩, hc π ⟨Real.pi_pos.le, le_rfl⟩]

/-- **The data hypothesis bounds every pair** (discharges R0 decision 4). Below `r₁`, if the
Neumann maps are `δ`-close in R0's ∃-form (`KDataClose`), then **every** pair of small
solutions `u` (for `q`) and `u′` (for `q′`) with the same datum has
`‖ν×∇×(u − u′)‖²_{L²(∂Q)} ≤ δ²`. -/
theorem kDataClose_of_neumannClose {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) {k : ℝ}
    (hk : 0 < k) (hk2 : ∃ m : ℤ, k ^ 2 = m + 1 / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ δ : ℝ, 0 ≤ ρ₀ → 0 ≤ r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' → KDataClose k ρ₀ r₀ δ q q' →
      ∀ v : VF, IsMaxData k v → C4LeV v ρ₀ → ∀ u u' : VF, IsSmallSolK q k r₀ v u →
        IsSmallSolK q' k r₀ v u' → tanCurlSq (fun x => u x - u' x) ≤ δ ^ 2 := by
  obtain ⟨r₁, hr₁, hU⟩ := isSmallSolK_unique ha ha2 M hk hk2
  refine ⟨r₁, hr₁, fun ρ₀ r₀ δ hρ hr hρ₁ hr₀₁ q q' hq hq' hD v hv hvρ u u' hu hu' => ?_⟩
  obtain ⟨u₀, u₀', hu₀, hu₀', hδ⟩ := hD v hv hvρ
  have e1 := hU ρ₀ r₀ hρ hr hρ₁ hr₀₁ q hq v hv hvρ u u₀ hu hu₀
  have e2 := hU ρ₀ r₀ hρ hr hρ₁ hr₀₁ q' hq' v hv hvρ u' u₀' hu' hu₀'
  rw [tanCurlSq_congr (g := fun x => u₀ x - u₀' x) fun x hx => by
    simp only [e1 hx, e2 hx]]
  exact hδ

end MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
