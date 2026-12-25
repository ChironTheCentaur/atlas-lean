/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradStability3D
public import MathlibExt.Analysis.Scattering.QuadGradForward3D

/-!
# Forward problem, part 2: the fixed point solves the boundary value problem

Rung R1 of `quadgrad-stab-3d` (`PAPER_STEP.md` §3, Prop. F (ii)). From the coefficient-space fixed
point of `QuadGradForward3D` we build `w(x) = Re Σ ŵ_k e^{ik·x}` and show, under the hypothesis
`FourierRep` that the data coefficients represent `A_ij`, `q`, `χ`, `χv`, `χ∂_jv` on `[−π,π]³`
(discharged in a later part by the Wiener bound), that `u = v + w` is `C²`, solves
`−Δu + B_P(u,u) = 0` in `Q` and equals `v` on `∂Q`.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology
open scoped ComplexConjugate

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D

/-- The fixed-point correction `w(x) = Re Σ_k ŵ_k e^{ik·x}`. -/
def wfun (a : L1 Z3) (x : R3) : ℝ := (serF ⇑(Wof a) x).re

lemma isRealC_Wof {a : L1 Z3} (ha : IsRealC a) : IsRealC (Wof a) :=
  isRealC_mulE _ norm_invK_le (fun k => by rw [invK_neg, conj_invK]) ha

lemma isOddC_Wof {a : L1 Z3} (ha : IsOddC a) : IsOddC (Wof a) := by
  intro s k
  simp only [Wof, mulE, L1.mk_apply, invK_flipE, ha s k]
  ring

lemma re_serF_eq {c : L1 Z3} (hc : IsRealC c) (x : R3) :
    ((serF ⇑c x).re : ℂ) = serF ⇑c x :=
  Complex.conj_eq_iff_re.1 (conj_serF_of_isRealC hc x)

lemma Lk_single (k : Z3) (j : Fin 3) : Lk k (Pi.single j 1) = Complex.I * (k j : ℂ) := by
  rw [Lk_apply]; simp [Pi.single_apply]

section fixed

variable {d : FwdData} {a : L1 Z3} (hfix : Phi d a = a)
include hfix

lemma summable_Wof_k1 : Summable fun k => k1 k * ‖Wof a k‖ :=
  (summable_Wof_weight hfix).of_nonneg_of_le (fun k => mul_nonneg (k1_nonneg k) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (by nlinarith [k1_nonneg k]) (norm_nonneg _))

lemma hasFDerivAt_serF_Wof (x : R3) :
    HasFDerivAt (serF ⇑(Wof a)) (fderiv ℝ (serF ⇑(Wof a)) x) x :=
  ((hasFDerivAt_serF _ (L1.summable _) (summable_Wof_k1 hfix) x).differentiableAt).hasFDerivAt

lemma contDiff_serF_Wof : ContDiff ℝ 2 (serF ⇑(Wof a)) := by
  have := contDiff_serF 2 (⇑(Wof a)) (summable_Wof_weight hfix)
  exact_mod_cast this

theorem contDiff_wfun : ContDiff ℝ 2 (wfun a) :=
  Complex.reCLM.contDiff.comp (contDiff_serF_Wof hfix)

lemma fderiv_wfun_apply (x v : R3) :
    fderiv ℝ (wfun a) x v = (fderiv ℝ (serF ⇑(Wof a)) x v).re := by
  have h := Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_serF_Wof hfix x)
  rw [show wfun a = Complex.reCLM ∘ serF ⇑(Wof a) from rfl, h.fderiv]
  rfl

theorem pd_wfun (j : Fin 3) (x : R3) : pd j (wfun a) x = (serF ⇑(Dop j.succ a) x).re := by
  rw [pd, fderiv_wfun_apply hfix, fderiv_serF_Wof hfix]

end fixed

lemma fderiv_re_apply {g : R3 → ℂ} {x : R3} (hg : DifferentiableAt ℝ g x) (v : R3) :
    fderiv ℝ (fun y => (g y).re) x v = (fderiv ℝ g x v).re := by
  have h := Complex.reCLM.hasFDerivAt.comp x hg.hasFDerivAt
  rw [show (fun y => (g y).re) = Complex.reCLM ∘ g from rfl, h.fderiv]
  rfl

lemma kn_sq_eq (k : Z3) : (kn k : ℂ) ^ 2 = ∑ j, ((k j : ℂ)) ^ 2 := by
  have h : kn k ^ 2 = ∑ j, ((k j : ℝ)) ^ 2 := Real.sq_sqrt (by positivity)
  rw [← Complex.ofReal_pow, h]; push_cast; rfl

section fixed2

variable {d : FwdData} {a : L1 Z3} (hfix : Phi d a = a)
include hfix

lemma differentiable_fderiv_serF_Wof (v : R3) :
    Differentiable ℝ fun y => fderiv ℝ (serF ⇑(Wof a)) y v := by
  have h2 := contDiff_serF_Wof hfix
  have h1 : ContDiff ℝ 1 (fun y => fderiv ℝ (serF ⇑(Wof a)) y) :=
    h2.fderiv_right (m := 1) (by norm_num)
  exact (h1.clm_apply contDiff_const).differentiable (by norm_num)

theorem lap_wfun (x : R3) : lap (wfun a) x = (serF ⇑(Rf (bop d a)) x).re := by
  have hW := summable_Wof_weight hfix
  have hpd : ∀ j : Fin 3, pd j (wfun a) = fun y => (fderiv ℝ (serF ⇑(Wof a)) y
      (Pi.single j 1)).re := fun j => funext fun y => by rw [pd, fderiv_wfun_apply hfix]
  have hterm : ∀ j : Fin 3, pd j (pd j (wfun a)) x =
      (serF (fun k => Lk k (Pi.single j 1) • Lk k (Pi.single j 1) • Wof a k) x).re := by
    intro j
    rw [hpd j, pd, fderiv_re_apply ((differentiable_fderiv_serF_Wof hfix _) x),
      fderiv_fderiv_serF _ hW]
  simp only [lap, hterm]
  rw [← Complex.re_sum]
  congr 1
  have hs : ∀ j : Fin 3, Summable fun k =>
      ex k x • (Lk k (Pi.single j 1) • Lk k (Pi.single j 1) • Wof a k) := by
    intro j
    refine Summable.of_norm_bounded hW fun k => ?_
    simp only [norm_smul, norm_ex, one_mul, Lk_single, norm_mul, Complex.norm_I,
      Complex.norm_intCast]
    have hj : |(k j : ℝ)| ≤ 1 + k1 k := by
      have : |(k j : ℝ)| ≤ k1 k := Finset.single_le_sum (f := fun i => |(k i : ℝ)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      linarith
    have h0 : 0 ≤ |(k j : ℝ)| := abs_nonneg _
    have h1 := k1_nonneg k
    calc |(k j : ℝ)| * (|(k j : ℝ)| * ‖Wof a k‖) ≤ (1 + k1 k) * ((1 + k1 k) * ‖Wof a k‖) := by
          gcongr
      _ = (1 + k1 k) ^ 2 * ‖Wof a k‖ := by ring
  simp only [serF]
  rw [← Summable.tsum_finsetSum fun j _ => hs j]
  congr 1 with k
  rw [← Finset.smul_sum, ← neg_kn_sq_Wof hfix k, kn_sq_eq]
  simp only [Lk_single, smul_eq_mul]
  congr 1
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring_nf; rw [Complex.I_sq]; ring

end fixed2

/-! ### `w` vanishes on `∂Q` -/

lemma serF_flipPt_of_isOddC {c : L1 Z3} (hc : IsOddC c) (s : Fin 3 → Bool) (x : R3) :
    serF ⇑c (flipPt s x) = sgnProd s * serF ⇑c x := by
  rw [← serF_reix_flipE, ← serF_smul]
  congr 1
  ext k
  simp [reix, hc s k]

/-- Flip only the `i`-th coordinate. -/
def flip1 (i : Fin 3) : Fin 3 → Bool := fun j => decide (j = i)

lemma sgnProd_flip1 (i : Fin 3) : sgnProd (flip1 i) = -1 := by
  fin_cases i <;> simp [sgnProd, flip1, sg]

lemma ex_sub_two_pi (k : Z3) (x : R3) (i : Fin 3) :
    ex k (x - Pi.single i (2 * π)) = ex k x := by
  rw [ex, ex, Lk_apply, Lk_apply]
  have : (∑ j, (k j : ℝ) * (x - Pi.single i (2 * π) : R3) j) =
      (∑ j, (k j : ℝ) * x j) - (k i : ℝ) * (2 * π) := by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [this]
  push_cast
  rw [mul_sub, Complex.exp_sub]
  have h2 : Complex.exp (Complex.I * ((k i : ℂ) * (2 * π))) = 1 := by
    rw [show Complex.I * ((k i : ℂ) * (2 * π)) = (k i : ℂ) * (2 * π * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I (k i)
  rw [h2, div_one]

lemma serF_sub_two_pi (c : L1 Z3) (x : R3) (i : Fin 3) :
    serF ⇑c (x - Pi.single i (2 * π)) = serF ⇑c x := by
  simp only [serF, ex_sub_two_pi]

theorem serF_eq_zero_of_face {c : L1 Z3} (hc : IsOddC c) {x : R3} {i : Fin 3}
    (hx : x i = 0 ∨ x i = π) : serF ⇑c x = 0 := by
  have h := serF_flipPt_of_isOddC hc (flip1 i) x
  rw [sgnProd_flip1] at h
  rcases hx with h0 | hπ
  · have hfx : flipPt (flip1 i) x = x := by
      funext j; by_cases hj : j = i
      · subst hj; simp [flipPt, flip1, sg, h0]
      · simp [flipPt, flip1, sg, hj]
    rw [hfx] at h
    linear_combination h / 2
  · have hfx : flipPt (flip1 i) x = x - Pi.single i (2 * π) := by
      funext j; by_cases hj : j = i
      · subst hj; simp [flipPt, flip1, sg, hπ]; ring
      · simp [flipPt, flip1, sg, hj]
    rw [hfx, serF_sub_two_pi] at h
    linear_combination h / 2

lemma exists_face_of_mem_boundary {x : R3} (hx : x ∈ cubeQc \ cubeQ) :
    ∃ i, x i = 0 ∨ x i = π := by
  obtain ⟨hc, hnq⟩ := hx
  simp only [cubeQc, cubeQ, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
    Set.mem_Ioo, not_forall] at hc hnq
  obtain ⟨i, hi⟩ := hnq
  refine ⟨i, ?_⟩
  rcases (hc i).1.eq_or_lt with h | h
  · exact Or.inl h.symm
  · rcases (hc i).2.eq_or_lt with h' | h'
    · exact Or.inr h'
    · exact absurd ⟨h, h'⟩ hi

theorem wfun_eq_zero_of_boundary {a : L1 Z3} (ha : IsOddC a) {x : R3} (hx : x ∈ cubeQc \ cubeQ) :
    wfun a x = 0 := by
  obtain ⟨i, hi⟩ := exists_face_of_mem_boundary hx
  simp [wfun, serF_eq_zero_of_face (isOddC_Wof ha) hi]

end MathlibExt.Analysis.Scattering.QuadGradForward3D
