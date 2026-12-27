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
`χ = 1` on `K`, `A_ij, q = 0` off `K`, and `Σ ĉ_k e^{ik·x}` equals `χ`, `A_ij`, `q`, `χv`, `χ∂_jv`
there. -/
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

/-- **Prop. F (ii).** At an odd, real fixed point, `u = v + w` solves `−Δu + B_P(u,u) = 0`
in `Q`. -/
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
      ∏ j, ((sg (s j) : ℂ) *
        Complex.exp (Complex.I * ((l j : ℝ) * ((sg (s j) : ℝ) * x j) : ℝ))) := by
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

/-! ### Sine orthogonality on `[0, π]` and the sine coefficients of `w` -/

lemma integral_cos_int_mul (p : ℤ) :
    ∫ t in (0 : ℝ)..π, Real.cos (p * t) = if p = 0 then π else 0 := by
  split_ifs with hp
  · subst hp; simp
  · have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hp', integral_cos]
    simp [Real.sin_int_mul_pi]

lemma integral_sin_mul_sin (m n : ℤ) :
    ∫ t in Ioo 0 π, Real.sin (m * t) * Real.sin (n * t) =
      π / 2 * ((if m = n then 1 else 0) - (if m = -n then 1 else 0)) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have h : ∀ t : ℝ, Real.sin (m * t) * Real.sin (n * t) =
      (Real.cos (((m - n : ℤ) : ℝ) * t) - Real.cos (((m + n : ℤ) : ℝ) * t)) / 2 := by
    intro t
    push_cast
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    integral_cos_int_mul, integral_cos_int_mul]
  have e1 : (if m - n = 0 then π else 0) = π * (if m = n then 1 else 0) := by
    by_cases h : m = n
    · simp [h]
    · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]
  have e2 : (if m + n = 0 then π else 0) = π * (if m = -n then 1 else 0) := by
    by_cases h : m = -n
    · rw [ite_eq_left (by omega), ite_eq_left h, mul_one]
    · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]
  rw [e1, e2]; ring

lemma integral_cubeQ_prod (f : Fin 3 → ℝ → ℝ) :
    ∫ x in cubeQ, ∏ j, f j (x j) = ∏ j, ∫ t in Ioo 0 π, f j t := by
  rw [cubeQ, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  exact MeasureTheory.integral_fintype_prod_eq_prod (𝕜 := ℝ) f

/-- Real sine coefficients `β_l = Im ŵ_l`, so that `w = Σ_l β_l S_l`. -/
def βc (a : L1 Z3) (l : Z3) : ℝ := (Wof a l).im

/-- `Π σ_i` as a real number. -/
def sgR (s : Fin 3 → Bool) : ℝ := ∏ i, (sg (s i) : ℝ)

lemma sgnProd_eq_sgR (s : Fin 3 → Bool) : sgnProd s = (sgR s : ℂ) := by
  simp [sgnProd, sgR]

lemma sgR_mul_self (s : Fin 3 → Bool) : sgR s * sgR s = 1 := by
  simp only [sgR, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by cases s i <;> simp [sg]

lemma abs_sinProd_le (l : Z3) (x : R3) : |sinProd l x| ≤ 1 := by
  rw [sinProd, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_sin_le_one _

lemma abs_βc_le (a : L1 Z3) (l : Z3) : |βc a l| ≤ ‖Wof a l‖ := Complex.abs_im_le_norm _

lemma summable_βc (a : L1 Z3) : Summable fun l => |βc a l| :=
  (L1.summable (Wof a)).of_nonneg_of_le (fun _ => abs_nonneg _) (abs_βc_le a)

theorem wfun_eq_tsum_sin {a : L1 Z3} (ha : IsOddC a) (x : R3) :
    wfun a x = ∑' l, βc a l * sinProd l x := by
  have hs : Summable fun l => Wof a l * (sinProd l x : ℂ) :=
    Summable.of_norm_bounded (L1.summable (Wof a)) fun l => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_sinProd_le l x)
  rw [wfun, serF_odd_eq_sin (isOddC_Wof ha)]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    one_mul, zero_sub, neg_neg]
  rw [Complex.im_tsum hs]
  congr 1 with l
  simp [βc, Complex.mul_im]

lemma βc_flipE {a : L1 Z3} (ha : IsOddC a) (s : Fin 3 → Bool) (k : Z3) :
    βc a (flipE s k) = sgR s * βc a k := by
  simp only [βc, isOddC_Wof ha s k, sgnProd_eq_sgR, Complex.im_ofReal_mul]

lemma prod_indicator_expand (l k : Z3) :
    ∏ j, ((if l j = k j then (1 : ℝ) else 0) - (if l j = -k j then 1 else 0)) =
      ∑ s : Fin 3 → Bool, sgR s * (if l = flipE s k then 1 else 0) := by
  have h1 : ∀ j, ((if l j = k j then (1 : ℝ) else 0) - (if l j = -k j then 1 else 0)) =
      ∑ b : Bool, (sg b : ℝ) * (if l j = sg b * k j then 1 else 0) := by
    intro j; rw [Fintype.sum_bool]; simp only [sg, ite_true, Bool.false_eq_true, ite_false,
      neg_one_mul, one_mul]; ring
  simp only [h1]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_boole]
  simp only [sgR, Finset.mem_univ, true_implies]
  congr 2
  apply propext
  constructor
  · intro h; funext j; exact h j
  · intro h j; rw [h]; rfl

lemma integral_sinProd_mul (l k : Z3) :
    ∫ x in cubeQ, sinProd l x * sinProd k x =
      (π / 2) ^ 3 * ∑ s : Fin 3 → Bool, sgR s * (if l = flipE s k then 1 else 0) := by
  have h : ∀ x, sinProd l x * sinProd k x =
      ∏ j, Real.sin (l j * x j) * Real.sin (k j * x j) := fun x => by
    rw [sinProd, sinProd, ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [integral_cubeQ_prod (fun j t => Real.sin (l j * t) * Real.sin (k j * t))]
  simp only [integral_sin_mul_sin]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_indicator_expand]

lemma volume_cubeQ_lt_top : MeasureTheory.volume cubeQ < ⊤ := by
  refine (MeasureTheory.measure_mono cubeQ_subset_cubeQc).trans_lt ?_
  exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top

lemma integrableOn_cubeQ_of_continuous {f : R3 → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : MeasureTheory.IntegrableOn f cubeQ := by
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) volume_cubeQ_lt_top.ne
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using hM x

lemma continuous_sinProd (l : Z3) : Continuous (sinProd l) := by
  unfold sinProd; fun_prop

/-- **The sine coefficients of `w` are `β_k`.** -/
theorem sineCoeff_wfun {a : L1 Z3} (ha : IsOddC a) (k : Z3) : sineCoeff (wfun a) k = βc a k := by
  have hprod : ∀ x, wfun a x * ∏ i, Real.sin (k i * x i) =
      ∑' l, βc a l * sinProd l x * sinProd k x := fun x => by
    rw [wfun_eq_tsum_sin ha, ← tsum_mul_right]; rfl
  have hV := volume_cubeQ_lt_top
  set V := (MeasureTheory.volume cubeQ).toReal with hVdef
  have hint : ∀ l, MeasureTheory.Integrable (fun x => βc a l * sinProd l x * sinProd k x)
      (MeasureTheory.volume.restrict cubeQ) := fun l =>
    integrableOn_cubeQ_of_continuous (M := |βc a l|)
      ((continuous_const.mul (continuous_sinProd l)).mul (continuous_sinProd k)) fun x => by
        rw [abs_mul, abs_mul]
        have h1 := abs_sinProd_le l x; have h2 := abs_sinProd_le k x
        calc |βc a l| * |sinProd l x| * |sinProd k x| ≤ |βc a l| * 1 * 1 := by gcongr
          _ = |βc a l| := by ring
  have hnorm : Summable fun l => ∫ x in cubeQ, ‖βc a l * sinProd l x * sinProd k x‖ := by
    refine ((summable_βc a).mul_right V).of_nonneg_of_le
      (fun l => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) fun l => ?_
    have : ∀ x, ‖βc a l * sinProd l x * sinProd k x‖ ≤ |βc a l| := fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := abs_sinProd_le l x; have h2 := abs_sinProd_le k x
      calc |βc a l| * |sinProd l x| * |sinProd k x| ≤ |βc a l| * 1 * 1 := by gcongr
        _ = |βc a l| := by ring
    calc ∫ x in cubeQ, ‖βc a l * sinProd l x * sinProd k x‖ ≤ ∫ x in cubeQ, |βc a l| :=
          MeasureTheory.setIntegral_mono_on (hint l).norm
            (MeasureTheory.integrableOn_const hV.ne) (isOpen_cubeQ.measurableSet)
            fun x _ => this x
      _ = |βc a l| * V := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
          simp [hVdef, MeasureTheory.measureReal_def]
  rw [sineCoeff]
  simp_rw [hprod]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hnorm]
  simp_rw [mul_assoc, MeasureTheory.integral_const_mul, integral_sinProd_mul]
  have hfin : ∀ s : Fin 3 → Bool, Summable fun l =>
      βc a l * ((π / 2) ^ 3 * (sgR s * (if l = flipE s k then 1 else 0))) := by
    intro s
    refine summable_of_ne_finset_zero (s := {flipE s k}) fun l hl => ?_
    rw [Finset.mem_singleton] at hl
    simp [hl]
  have hsum : (∑' l, βc a l * ((π / 2) ^ 3 *
      ∑ s : Fin 3 → Bool, sgR s * (if l = flipE s k then 1 else 0))) =
      ∑ s : Fin 3 → Bool, (π / 2) ^ 3 * (sgR s * βc a (flipE s k)) := by
    simp only [Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun s _ => hfin s]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [tsum_eq_single (flipE s k) fun l hl => by simp [hl]]
    simp; ring
  rw [hsum]
  simp only [βc_flipE ha, ← mul_assoc, sgR_mul_self, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  norm_num

/-- **`‖w‖_X ≤ ‖a‖₁`** in the frozen statement's sine-coefficient form. -/
theorem xNormLe_wfun {a : L1 Z3} (ha : IsOddC a) : XNormLe (wfun a) ‖a‖ := by
  have hb : ∀ k, kNorm k * |sineCoeff (wfun a) k| ≤ ‖a k‖ := by
    intro k
    rw [sineCoeff_wfun ha]
    by_cases hk : k = 0
    · subst hk; simp [kNorm]
    · have h1 := one_le_kn hk
      calc kNorm k * |βc a k| ≤ kn k * ‖Wof a k‖ :=
            mul_le_mul_of_nonneg_left (abs_βc_le a k) (Real.sqrt_nonneg _)
        _ = ‖a k‖ := by
            simp only [Wof, mulE, L1.mk_apply, invK, hk, ite_false, norm_mul, Complex.norm_real,
              Real.norm_eq_abs]
            rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / kn k)]
            field_simp
  have hs : Summable fun k => kNorm k * |sineCoeff (wfun a) k| :=
    (L1.summable a).of_nonneg_of_le (fun k => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hb
  refine ⟨hs, ?_⟩
  rw [L1.norm_eq a]
  exact Summable.tsum_le_tsum hb hs (L1.summable a)

/-! ### Prop. F in the frozen statement's terms -/

/-- **Prop. F (forward problem, small data), conditional on the Fourier representation.**
If the data coefficients represent `A_ij`, `q`, `χ`, `χv`, `χ∂_jv` on `[−π,π]³` (`FourierRep`),
are real, and `64 Λ c_χ m ≤ 1` with `‖χ̂‖₁ ≤ c_χ`, `‖V n‖₁ ≤ m`, `32 Λ m² ≤ r₀`, then the Dirichlet
problem has a small solution in the sense of `IsSmallSol`. -/
theorem exists_isSmallSol_of_rep {aK : ℝ} (haK : 0 < aK) {P : QGCoeff} {v χ : R3 → ℝ}
    {d : FwdData} (hr : FourierRep aK P v χ d) (hd : d.IsReal) (hv : ContDiff ℝ 3 v)
    (hharm : ∀ x, lap v x = 0) {cχ m r₀ : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m)
    (hsmall : 64 * LamOf d * cχ * m ≤ 1) (hr₀ : 32 * LamOf d * m ^ 2 ≤ r₀) :
    ∃ u, IsSmallSol P r₀ v u := by
  obtain ⟨a, hao, har, ha, hfix⟩ := exists_fixedPoint_Phi_oddReal d hd hχ hV hsmall
  refine ⟨ufun v a, (contDiff_ufun hfix hv).contDiffOn, fun x hx => ufun_solves haK hfix har hr hv
    hharm hx, fun x hx => ufun_eq_on_boundary hao hx, ?_⟩
  have hw : (fun x => ufun v a x - v x) = wfun a := funext fun x => by simp [ufun]
  rw [hw]
  obtain ⟨hs, hle⟩ := xNormLe_wfun hao
  exact ⟨hs, hle.trans (ha.trans hr₀)⟩

end MathlibExt.Analysis.Scattering.QuadGradForward3D
