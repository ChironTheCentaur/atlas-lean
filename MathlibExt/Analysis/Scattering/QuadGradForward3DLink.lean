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

/-! ### Interior derivatives and the Laplacian of a sum -/

lemma isOpen_cubeQ : IsOpen cubeQ :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

lemma cubeQ_subset_cubeQc : cubeQ ⊆ cubeQc :=
  Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self

lemma cubeQc_mem_nhds {x : R3} (hx : x ∈ cubeQ) : cubeQc ∈ 𝓝 x :=
  Filter.mem_of_superset (isOpen_cubeQ.mem_nhds hx) cubeQ_subset_cubeQc

lemma pdW_eq_pd (i : Fin 3) (f : R3 → ℝ) {x : R3} (hx : x ∈ cubeQ) : pdW i f x = pd i f x := by
  rw [pdW, pd, fderivWithin_of_mem_nhds (cubeQc_mem_nhds hx)]

lemma lapW_eq_lap (f : R3 → ℝ) {x : R3} (hx : x ∈ cubeQ) : lapW f x = lap f x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev : pdW i f =ᶠ[𝓝 x] pd i f :=
    Filter.eventually_of_mem (isOpen_cubeQ.mem_nhds hx) fun y hy => pdW_eq_pd i f hy
  rw [pdW, fderivWithin_of_mem_nhds (cubeQc_mem_nhds hx), hev.fderiv_eq, pd]

lemma differentiable_pd {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    Differentiable ℝ (pd i f) := by
  have h1 : ContDiff ℝ 1 (fun y => fderiv ℝ f y) := hf.fderiv_right (m := 1) (by norm_num)
  exact (h1.clm_apply contDiff_const).differentiable (by norm_num)

lemma pd_add (i : Fin 3) {f g : R3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    pd i (fun x => f x + g x) = fun x => pd i f x + pd i g x := by
  funext x; simp only [pd]
  rw [show (fun x => f x + g x) = f + g from rfl, fderiv_add (hf x) (hg x)]; rfl

lemma lap_add {f g : R3 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : R3) :
    lap (fun y => f y + g y) x = lap f x + lap g x := by
  simp only [lap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_add i (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
    pd_add i (differentiable_pd hf i) (differentiable_pd hg i)]

/-! ### The equation in `Q` -/

/-- The box `[−π, π]³` (one period cell, closed). -/
def boxB : Set R3 := Set.pi univ fun _ => Icc (-π) π

/-- The data coefficients represent the coefficients and the localized data on `[−π, π]³`:
`χ = 1` on `K`, `A_ij, q = 0` off `K`, and `Σ ĉ_k e^{ik·x}` equals `χ`, `A_ij`, `q`, `χv`, `χ∂_jv` there. -/
structure FourierRep (aK : ℝ) (P : QGCoeff) (v χ : R3 → ℝ) (d : FwdData) : Prop where
  chi_one : ∀ x ∈ cubeK aK, χ x = 1
  A_zero : ∀ i j x, x ∉ cubeK aK → P.A i j x = 0
  q_zero : ∀ x, x ∉ cubeK aK → P.q x = 0
  rep_chi : ∀ x ∈ boxB, serF ⇑d.chi x = χ x
  rep_A : ∀ i j, ∀ x ∈ boxB, serF ⇑(d.α i j) x = P.A i j x
  rep_q : ∀ x ∈ boxB, serF ⇑d.κ x = P.q x
  rep_V0 : ∀ x ∈ boxB, serF ⇑(d.V 0) x = χ x * v x
  rep_V : ∀ j : Fin 3, ∀ x ∈ boxB, serF ⇑(d.V j.succ) x = χ x * pd j v x

/-- `u = v + w`. -/
def ufun (v : R3 → ℝ) (a : L1 Z3) (x : R3) : ℝ := v x + wfun a x

section pde

variable {aK : ℝ} {P : QGCoeff} {v χ : R3 → ℝ} {d : FwdData} {a : L1 Z3}

lemma serF_Uop_zero (_hfix : Phi d a = a) (har : IsRealC a) (hr : FourierRep aK P v χ d)
    {x : R3} (hx : x ∈ boxB) : serF ⇑(Uop d 0 a) x = ((χ x * ufun v a x : ℝ) : ℂ) := by
  have hD : Dop 0 a = Wof a := rfl
  rw [Uop, serF_add, serF_cv, hr.rep_V0 x hx, hr.rep_chi x hx, hD,
    ← re_serF_eq (isRealC_Wof har) x]
  simp only [ufun, wfun]; push_cast; ring

lemma serF_Uop_succ (hfix : Phi d a = a) (har : IsRealC a) (hr : FourierRep aK P v χ d)
    (hv : ContDiff ℝ 3 v) (j : Fin 3) {x : R3} (hx : x ∈ boxB) :
    serF ⇑(Uop d j.succ a) x = ((χ x * pd j (ufun v a) x : ℝ) : ℂ) := by
  rw [Uop, serF_add, serF_cv, hr.rep_V j x hx, hr.rep_chi x hx,
    ← re_serF_eq (isRealC_Dop j.succ har) x, ← pd_wfun hfix j x]
  have h := congrFun (pd_add j (f := v) (g := wfun a) (hv.differentiable (by norm_num))
    ((contDiff_wfun hfix).differentiable (by norm_num))) x
  rw [show ufun v a = fun y => v y + wfun a y from rfl, h]
  push_cast; ring

/-- The localized nonlinearity `Σ A_ij (χ∂_iu)(χ∂_ju) + q (χu)²`. -/
def bloc (P : QGCoeff) (χ u : R3 → ℝ) (x : R3) : ℝ :=
  (∑ i, ∑ j, P.A i j x * (χ x * pd i u x) * (χ x * pd j u x)) + P.q x * (χ x * u x) ^ 2

lemma serF_bop (hfix : Phi d a = a) (har : IsRealC a) (hr : FourierRep aK P v χ d)
    (hv : ContDiff ℝ 3 v) {x : R3} (hx : x ∈ boxB) :
    serF ⇑(bop d a) x = ((bloc P χ (ufun v a) x : ℝ) : ℂ) := by
  rw [bop, serF_add, serF_sum, serF_cv, serF_cv, hr.rep_q x hx, serF_Uop_zero hfix har hr hx]
  simp only [serF_sum, serF_cv, hr.rep_A _ _ x hx, serF_Uop_succ hfix har hr hv _ hx, bloc]
  push_cast
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · ring

lemma flipPt_mem_boxB (s : Fin 3 → Bool) {x : R3} (hx : x ∈ cubeQ) : flipPt s x ∈ boxB := by
  simp only [cubeQ, boxB, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo, Set.mem_Icc] at hx ⊢
  intro i
  have := hx i
  simp only [flipPt]
  cases s i <;> simp [sg] <;> constructor <;> linarith [Real.pi_pos]

lemma flipPt_not_mem_cubeK (haK : 0 < aK) {s : Fin 3 → Bool} (hs : s ≠ fun _ => false)
    {x : R3} (hx : x ∈ cubeQ) : flipPt s x ∉ cubeK aK := by
  obtain ⟨i, hi⟩ : ∃ i, s i = true := by
    by_contra h
    exact hs (funext fun i => by simpa using fun h' => h ⟨i, h'⟩)
  intro hK
  simp only [cubeK, cubeQ, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
    Set.mem_Ioo] at hK hx
  have h1 := (hK i).1
  simp only [flipPt, hi, sg] at h1
  have := (hx i).1
  norm_num at h1
  linarith

lemma flipPt_false (x : R3) : flipPt (fun _ => false) x = x := by
  funext i; simp [flipPt, sg]

lemma bloc_eq_zero_of_not_mem {u : R3 → ℝ} (hr : FourierRep aK P v χ d) {x : R3}
    (hx : x ∉ cubeK aK) : bloc P χ u x = 0 := by
  simp [bloc, hr.A_zero _ _ x hx, hr.q_zero x hx]

lemma bloc_eq_bForm (hr : FourierRep aK P v χ d) {u : R3 → ℝ} {x : R3} (hx : x ∈ cubeQ) :
    bloc P χ u x = bForm P u x := by
  by_cases hK : x ∈ cubeK aK
  · simp only [bloc, bForm, hr.chi_one x hK, one_mul, pdW_eq_pd _ _ hx]
  · rw [bloc_eq_zero_of_not_mem hr hK]
    simp [bForm, hr.A_zero _ _ x hK, hr.q_zero x hK]

/-- **Prop. F (ii).** At an odd, real fixed point, `u = v + w` solves `−Δu + B_P(u,u) = 0` in `Q`. -/
theorem ufun_solves (haK : 0 < aK) (hfix : Phi d a = a) (har : IsRealC a)
    (hr : FourierRep aK P v χ d) (hv : ContDiff ℝ 3 v) (hharm : ∀ x, lap v x = 0)
    {x : R3} (hx : x ∈ cubeQ) : -lapW (ufun v a) x + bForm P (ufun v a) x = 0 := by
  have hu : lapW (ufun v a) x = (serF ⇑(Rf (bop d a)) x).re := by
    rw [lapW_eq_lap _ hx, show ufun v a = fun y => v y + wfun a y from rfl,
      lap_add (hv.of_le (by norm_num)) (contDiff_wfun hfix), hharm, zero_add, lap_wfun hfix]
  have hR : serF ⇑(Rf (bop d a)) x = ((bForm P (ufun v a) x : ℝ) : ℂ) := by
    rw [serF_Rf, Finset.sum_eq_single (fun _ => false)]
    · rw [flipPt_false, serF_bop hfix har hr hv (flipPt_false x ▸ flipPt_mem_boxB _ hx),
        bloc_eq_bForm hr hx]
      simp [sgnProd, sg]
    · intro s _ hs
      rw [serF_bop hfix har hr hv (flipPt_mem_boxB s hx),
        bloc_eq_zero_of_not_mem hr (flipPt_not_mem_cubeK haK hs hx)]
      simp
    · simp
  rw [hu, hR, Complex.ofReal_re]; ring

end pde

theorem contDiff_ufun {v : R3 → ℝ} {d : FwdData} {a : L1 Z3} (hfix : Phi d a = a)
    (hv : ContDiff ℝ 3 v) : ContDiff ℝ 2 (ufun v a) :=
  (hv.of_le (by norm_num)).add (contDiff_wfun hfix)

theorem ufun_eq_on_boundary {v : R3 → ℝ} {a : L1 Z3} (ha : IsOddC a) {x : R3}
    (hx : x ∈ cubeQc \ cubeQ) : ufun v a x = v x := by
  simp [ufun, wfun_eq_zero_of_boundary ha hx]

/-! ### Sine-series form of `w` -/

/-- `S_l(x) = Π_j sin(l_j x_j)`. -/
def sinProd (l : Z3) (x : R3) : ℝ := ∏ j, Real.sin (l j * x j)

lemma ex_eq_prod (l : Z3) (x : R3) :
    ex l x = ∏ j, Complex.exp (Complex.I * ((l j : ℝ) * x j : ℝ)) := by
  rw [ex, Lk_apply, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

/-- `Σ_σ (Πσ) e_l(σx) = (2i)³ S_l(x)`. -/
lemma sum_sgnProd_ex_flipPt (l : Z3) (x : R3) :
    ∑ s : Fin 3 → Bool, sgnProd s * ex l (flipPt s x) =
      (2 * Complex.I) ^ 3 * (sinProd l x : ℂ) := by
  have hterm : ∀ s : Fin 3 → Bool, sgnProd s * ex l (flipPt s x) =
      ∏ j, ((sg (s j) : ℂ) * Complex.exp (Complex.I * ((l j : ℝ) * ((sg (s j) : ℝ) * x j) : ℝ))) := by
    intro s
    rw [sgnProd, ex_eq_prod, ← Finset.prod_mul_distrib]
    rfl
  simp only [hterm]
  rw [← Fintype.prod_sum (fun j b => ((sg b : ℂ) * Complex.exp (Complex.I *
    ((l j : ℝ) * ((sg b : ℝ) * x j) : ℝ))))]
  rw [sinProd, Complex.ofReal_prod, show (2 * Complex.I) ^ 3 = ∏ _j : Fin 3, (2 * Complex.I) by
    simp [Finset.prod_const], ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, sg, ite_true]
  push_cast
  rw [Complex.sin]
  ring_nf
  rw [Complex.I_sq]
  ring_nf

theorem serF_odd_eq_sin {c : L1 Z3} (hc : IsOddC c) (x : R3) :
    serF ⇑c x = -Complex.I * ∑' l, c l * (sinProd l x : ℂ) := by
  have h8 : (8 : ℂ) * serF ⇑c x = ∑ s : Fin 3 → Bool, sgnProd s * serF ⇑c (flipPt s x) := by
    simp only [serF_flipPt_of_isOddC hc, ← mul_assoc]
    have : ∀ s : Fin 3 → Bool, sgnProd s * sgnProd s = 1 := fun s => by
      simp only [sgnProd, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by cases s i <;> simp [sg]
    simp only [this, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hsw : ∑ s : Fin 3 → Bool, sgnProd s * serF ⇑c (flipPt s x) =
      ∑' l, c l * ∑ s : Fin 3 → Bool, sgnProd s * ex l (flipPt s x) := by
    simp only [serF, smul_eq_mul, Finset.mul_sum, ← tsum_mul_left]
    rw [Summable.tsum_finsetSum fun s _ => ?_]
    · exact Finset.sum_congr rfl fun s _ => tsum_congr fun l => by ring
    · exact Summable.of_norm_bounded (L1.summable c) fun k => by
        rw [norm_mul, norm_mul, norm_sgnProd, norm_ex, one_mul, mul_one]
  rw [hsw] at h8
  simp only [sum_sgnProd_ex_flipPt] at h8
  have h8' : (8 : ℂ) * serF ⇑c x = (2 * Complex.I) ^ 3 * ∑' l, c l * (sinProd l x : ℂ) := by
    rw [h8, ← tsum_mul_left]; congr 1 with l; ring
  have hI : (2 * Complex.I) ^ 3 = 8 * (-Complex.I) := by
    ring_nf; rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring
  rw [hI, mul_assoc] at h8'
  exact mul_left_cancel₀ (by norm_num) h8'

end MathlibExt.Analysis.Scattering.QuadGradForward3D
