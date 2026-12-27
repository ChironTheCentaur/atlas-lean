/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
public import MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
public import MathlibExt.Analysis.Scattering.QuasiTensorForward3DLink

/-!
# Forward problem for `∇×∇×u − k²u + q|u|²u = 0` on the PEC cube: the link (rung R1)

From the fixed point of `KerrMaxwellForward3D.PhiK` to a field: `w = Σₙ ŵₙ e^{in·x}`
(componentwise, `ŵ = a/(1+|n|₁)²`) is `C²`, `∇×∇×w − k²w` is the series of `L(n)ŵₙ`
(termwise differentiation), so on `Q` it equals `−q|u|²u` (`u = v + w`) because the reflections
of `K` miss `Q`; and the tangential components of `w` vanish on `∂Q` by the PEC parities.
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology
open scoped ComplexConjugate BigOperators

namespace MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

/-! ### Series of weighted families -/

/-- The function of a weighted family: `Σₙ e^{in·x} bₙ/(1+|n|₁)²`. -/
def fn2 (c : L1 Z3) : R3 → ℂ := serF ⇑(uw2 c)

/-- The correction field `w`, componentwise. -/
def wfunK (a : VC) : VF := fun x j => fn2 (a j) x

lemma wt2_eq (k : Z3) : wt2 k = (1 + k1 k) ^ 2 := rfl

lemma weight_mul_norm_uw2 (c : L1 Z3) (k : Z3) : (1 + k1 k) ^ 2 * ‖uw2 c k‖ = ‖c k‖ := by
  rw [norm_uw2_apply, ← wt2_eq]
  field_simp [(wt2_pos k).ne']

lemma summable_uw2_weight (c : L1 Z3) : Summable fun k => (1 + k1 k) ^ 2 * ‖uw2 c k‖ := by
  simp_rw [weight_mul_norm_uw2]; exact L1.summable c

lemma summable_uw2_k1 (c : L1 Z3) : Summable fun k => k1 k * ‖uw2 c k‖ :=
  (summable_uw2_weight c).of_nonneg_of_le (fun k => mul_nonneg (k1_nonneg k) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (by nlinarith [k1_nonneg k]) (norm_nonneg _))

lemma contDiff_fn2 (c : L1 Z3) : ContDiff ℝ 2 (fn2 c) :=
  contDiff_serF 2 _ (summable_uw2_weight c)

lemma contDiff_wfunK (a : VC) : ContDiff ℝ 2 (wfunK a) :=
  contDiff_pi.2 fun j => contDiff_fn2 (a j)

lemma hasSum_serF {b : Z3 → ℂ} (hb : Summable fun k => ‖b k‖) (x : R3) :
    HasSum (fun k => ex k x • b k) (serF b x) :=
  (Summable.of_norm_bounded hb fun k => by rw [norm_smul, norm_ex, one_mul]).hasSum

/-- Second derivatives: `∂ᵢ∂ⱼ fn2 c = Σ e^{in·x} (−nᵢnⱼ) ĉₙ`. -/
lemma pdC_pdC_fn2 (c : L1 Z3) (i j : Fin 3) (x : R3) :
    pdC i (pdC j (fn2 c)) x = serF (fun k => (-((k i : ℂ) * k j)) * uw2 c k) x := by
  have h := fderiv_fderiv_serF (⇑(uw2 c)) (summable_uw2_weight c) x (Pi.single j 1)
    (Pi.single i 1)
  simp only [pdC, fn2]
  refine h.trans ?_
  congr 1 with k
  rw [Lk_single, Lk_single, smul_eq_mul, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]; ring

lemma summable_mul_uw2 (c : L1 Z3) (i j : Fin 3) :
    Summable fun k : Z3 => ‖(-((k i : ℂ) * k j)) * uw2 c k‖ := by
  refine (summable_uw2_weight c).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [norm_mul, norm_neg, norm_mul]
  have hi : ‖(k i : ℂ)‖ ≤ k1 k := by rw [Complex.norm_intCast]; exact abs_le_k1 k i
  have hj : ‖(k j : ℂ)‖ ≤ k1 k := by rw [Complex.norm_intCast]; exact abs_le_k1 k j
  have h0 := k1_nonneg k
  calc ‖(k i : ℂ)‖ * ‖(k j : ℂ)‖ * ‖uw2 c k‖ ≤ k1 k * k1 k * ‖uw2 c k‖ := by gcongr
    _ ≤ (1 + k1 k) ^ 2 * ‖uw2 c k‖ := by gcongr; nlinarith

lemma differentiable_fn2 (c : L1 Z3) : Differentiable ℝ (fn2 c) :=
  (contDiff_fn2 c).differentiable (by norm_num)

lemma differentiable_pdC_fn2 (c : L1 Z3) (j : Fin 3) : Differentiable ℝ (pdC j (fn2 c)) :=
  (contDiff_pdC (n := 1) (contDiff_fn2 c) j).differentiable (by norm_num)

lemma pdC_sub {F G : R3 → ℂ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (i : Fin 3)
    (x : R3) : pdC i (fun y => F y - G y) x = pdC i F x - pdC i G x := by
  simp only [pdC]
  rw [fderiv_fun_sub (hF x) (hG x)]
  rfl

lemma pdC_add {F G : R3 → ℂ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (i : Fin 3)
    (x : R3) : pdC i (fun y => F y + G y) x = pdC i F x + pdC i G x := by
  simp only [pdC]
  rw [fderiv_fun_add (hF x) (hG x)]
  rfl

/-- **Termwise curl curl.** `(∇×∇×w − k²w)ₗ = Σₙ e^{in·x} Σₘ L(n)ₗₘ ŵₘ(n)`. -/
theorem hasSum_curlG_curlG_wfunK (k : ℝ) (a : VC) (x : R3) (l : Fin 3) :
    HasSum (fun n => ex n x • ∑ m, (Lsym k n l m : ℂ) * uw2 (a m) n)
      (curlG (curlG (wfunK a)) x l - ((k ^ 2 : ℝ) : ℂ) * wfunK a x l) := by
  have hdd := fun i j => differentiable_pdC_fn2 (a j) i
  have hS : ∀ i j m, HasSum (fun n => ex n x • ((-((n i : ℂ) * n j)) * uw2 (a m) n))
      (pdC i (pdC j (fn2 (a m))) x) := fun i j m => by
    rw [pdC_pdC_fn2]; exact hasSum_serF (summable_mul_uw2 _ i j) x
  have h0 : ∀ m, HasSum (fun n => ex n x • uw2 (a m) n) (wfunK a x m) := fun m =>
    hasSum_serF (L1.summable _) x
  have hc : ∀ (p : Fin 3), (fun y => curlG (wfunK a) y p) =
      ![fun y => pdC 1 (fn2 (a 2)) y - pdC 2 (fn2 (a 1)) y,
        fun y => pdC 2 (fn2 (a 0)) y - pdC 0 (fn2 (a 2)) y,
        fun y => pdC 0 (fn2 (a 1)) y - pdC 1 (fn2 (a 0)) y] p := by
    intro p; funext y; fin_cases p <;> rfl
  have e : curlG (curlG (wfunK a)) x =
      ![pdC 1 (fun y => curlG (wfunK a) y 2) x - pdC 2 (fun y => curlG (wfunK a) y 1) x,
        pdC 2 (fun y => curlG (wfunK a) y 0) x - pdC 0 (fun y => curlG (wfunK a) y 2) x,
        pdC 0 (fun y => curlG (wfunK a) y 1) x - pdC 1 (fun y => curlG (wfunK a) y 0) x] := rfl
  rw [e, hc 0, hc 1, hc 2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  simp only [pdC_sub (hdd _ _) (hdd _ _)]
  fin_cases l
  · convert (((hS 1 0 1).sub (hS 1 1 0)).sub ((hS 2 2 0).sub (hS 2 0 2))).sub
      ((h0 0).mul_left ((k ^ 2 : ℝ) : ℂ)) using 1
    · funext n
      simp only [Lsym, sqn, Fin.sum_univ_three, smul_eq_mul]
      push_cast
      simp
      ring
    · rfl
  · convert (((hS 2 1 2).sub (hS 2 2 1)).sub ((hS 0 0 1).sub (hS 0 1 0))).sub
      ((h0 1).mul_left ((k ^ 2 : ℝ) : ℂ)) using 1
    · funext n
      simp only [Lsym, sqn, Fin.sum_univ_three, smul_eq_mul]
      push_cast
      simp
      ring
    · rfl
  · convert (((hS 0 2 0).sub (hS 0 0 2)).sub ((hS 1 1 2).sub (hS 1 2 1))).sub
      ((h0 2).mul_left ((k ^ 2 : ℝ) : ℂ)) using 1
    · funext n
      simp only [Lsym, sqn, Fin.sum_univ_three, smul_eq_mul]
      push_cast
      simp
      ring
    · rfl

theorem curlG_curlG_wfunK (k : ℝ) (a : VC) (x : R3) (l : Fin 3) :
    curlG (curlG (wfunK a)) x l - ((k ^ 2 : ℝ) : ℂ) * wfunK a x l =
      serF (fun n => ∑ m, (Lsym k n l m : ℂ) * uw2 (a m) n) x :=
  (hasSum_curlG_curlG_wfunK k a x l).tsum_eq.symm

/-! ### Products, conjugation and reflections of weighted families -/

lemma fn2_add (x y : L1 Z3) (z : R3) : fn2 (x + y) z = fn2 x z + fn2 y z := by
  rw [fn2, uw2_add, serF_add]; rfl

lemma fn2_cvw2 (x y : L1 Z3) (z : R3) : fn2 (cvw2 x y) z = fn2 x z * fn2 y z := by
  rw [fn2, uw2_cvw2, serF_cv]; rfl

lemma serF_conjL (c : L1 Z3) (x : R3) : serF ⇑(conjL c) x = conj (serF ⇑c x) := by
  simp only [serF, smul_eq_mul, Complex.conj_tsum, map_mul, conjL_apply]
  rw [← (Equiv.neg Z3).tsum_eq]
  congr 1 with k
  simp only [Equiv.neg_apply, neg_neg, ex_neg]

lemma fn2_conjL (c : L1 Z3) (z : R3) : fn2 (conjL c) z = conj (fn2 c z) := by
  rw [fn2, uw2_conjL, serF_conjL]; rfl

lemma fn2_dotc (x y : VC) (z : R3) :
    fn2 (dotc x y) z = ∑ j, fn2 (x j) z * conj (fn2 (y j) z) := by
  simp only [dotc, Fin.sum_univ_three, fn2_add, fn2_cvw2, fn2_conjL]

lemma wt2_flipE (s : Fin 3 → Bool) (k : Z3) : wt2 (flipE s k) = wt2 k := by
  simp [wt2, wt_flipE]

lemma uw2_Rm (i : Fin 3) (x : L1 Z3) : uw2 (Rm i x) = Rm i (uw2 x) := by
  ext k
  rw [Rm_apply]
  simp only [uw2_apply, Rm_apply, Finset.sum_div, wt2_flipE, mul_div_assoc]

lemma fn2_Rm (i : Fin 3) (c : L1 Z3) (z : R3) :
    fn2 (Rm i c) z = ∑ s : Fin 3 → Bool, sgnEx i s * fn2 c (flipPt s z) := by
  rw [fn2, uw2_Rm, serF_Rm]; rfl

lemma sgnEx_false (i : Fin 3) : sgnEx i (fun _ => false) = 1 := by
  simp [sgnEx, sg]

/-- On `Q`, only the identity reflection survives when the family vanishes off `K`. -/
lemma fn2_Rm_of_vanish {aK : ℝ} (haK : 0 < aK) (i : Fin 3) (c : L1 Z3)
    (hc : ∀ x ∈ boxB, x ∉ cubeK aK → fn2 c x = 0) {z : R3} (hz : z ∈ cubeQ) :
    fn2 (Rm i c) z = fn2 c z := by
  rw [fn2_Rm, Finset.sum_eq_single (fun _ => false)]
  · rw [sgnEx_false, flipPt_false, one_mul]
  · intro s _ hs
    rw [hc _ (flipPt_mem_boxB s hz) (flipPt_not_mem_cubeK haK hs hz), mul_zero]
  · simp

/-! ### PEC parity of the series -/

lemma uw2_parity {c : L1 Z3} {σ : ℂ} {t : Fin 3 → Bool} (hc : ∀ k, c (flipE t k) = σ * c k)
    (k : Z3) : uw2 c (flipE t k) = σ * uw2 c k := by
  rw [uw2_apply, uw2_apply, wt2_flipE, hc, mul_div_assoc]

lemma serF_flipPt_of_parity {c : L1 Z3} {σ : ℂ} {t : Fin 3 → Bool}
    (hc : ∀ k, c (flipE t k) = σ * c k) (x : R3) : serF ⇑c (flipPt t x) = σ * serF ⇑c x := by
  rw [← serF_reix_flipE, ← serF_smul]
  congr 1
  ext k
  simp [reix, hc k]

lemma sgnEx_flip1 {i j : Fin 3} (hij : j ≠ i) : sgnEx j (flip1 i) = -1 := by
  fin_cases i <;> fin_cases j <;> simp_all [sgnEx, flip1, sg]

/-- A family odd under the flip of `xᵢ` has a series vanishing on the faces `xᵢ ∈ {0, π}`. -/
theorem serF_eq_zero_of_odd1 {c : L1 Z3} {i : Fin 3} (hc : ∀ k, c (flipE (flip1 i) k) = -c k)
    {x : R3} (hx : x i = 0 ∨ x i = π) : serF ⇑c x = 0 := by
  have h := serF_flipPt_of_parity (σ := -1) (fun k => by rw [hc, neg_one_mul]) x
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

/-- **Tangential trace.** For a PEC family, `wⱼ = 0` on the faces `xᵢ ∈ {0, π}`, `j ≠ i`. -/
theorem wfunK_eq_zero_of_face {a : VC} (ha : IsPEC a) {x : R3} {i j : Fin 3} (hij : j ≠ i)
    (hx : x i = 0 ∨ x i = π) : wfunK a x j = 0 := by
  refine serF_eq_zero_of_odd1 (fun k => ?_) hx
  rw [uw2_parity (fun k => ha j (flip1 i) k), sgnEx_flip1 hij, neg_one_mul]

/-! ### The equation on `Q` -/

lemma mem_boxB_of_mem_cubeQ {z : R3} (hz : z ∈ cubeQ) : z ∈ boxB := by
  simpa [flipPt_false] using flipPt_mem_boxB (fun _ => false) hz

section fixedK

variable (d : KFwdData)

lemma gap_ne (n : Z3) : sqn n - d.k ^ 2 ≠ 0 := by
  intro h
  have := d.hgap n
  rw [h, abs_zero] at this
  norm_num at this

lemma Lsym_mul_Linv_C (n : Z3) (l p : Fin 3) :
    ∑ m, (Lsym d.k n l m : ℂ) * (Linv d.k n m p : ℂ) = if l = p then 1 else 0 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) (Lsym_mul_Linv d.hk.ne' (gap_ne d n) l p)
  norm_num at h
  rw [h]
  split_ifs <;> simp

/-- At a fixed point, `Σₘ L(n)ₗₘ ŵₘ(n) = −(RV F)ₗ(n)/(1+|n|₁)²`. -/
lemma Lsym_sum_of_fixed {a : VC} (hfix : PhiK d a = a) (n : Z3) (l : Fin 3) :
    ∑ m, (Lsym d.k n l m : ℂ) * uw2 (a m) n = -uw2 (RV (FK d a) l) n := by
  have hm : ∀ m, a m n = -∑ p, (Linv d.k n m p : ℂ) * RV (FK d a) p n := fun m => by
    conv_lhs => rw [← hfix]
    simp only [PhiK, PiLp.neg_apply, lp.coeFn_neg, Pi.neg_apply, LinvV_apply]
  simp only [uw2_apply, hm]
  have h0 := Lsym_mul_Linv_C d n l 0
  have h1 := Lsym_mul_Linv_C d n l 1
  have h2 := Lsym_mul_Linv_C d n l 2
  simp only [Fin.sum_univ_three] at h0 h1 h2 ⊢
  have hw : (wt2 n : ℂ) ≠ 0 := by exact_mod_cast (wt2_pos n).ne'
  field_simp
  fin_cases l <;> simp at h0 h1 h2 ⊢ <;>
    linear_combination (-RV (FK d a) 0 n) * h0 + (-RV (FK d a) 1 n) * h1 +
      (-RV (FK d a) 2 n) * h2

/-- **The PDE for the correction, coefficient form.** On `Q`, if `F_l` vanishes on
`[−π, π]³ \ K`, then `(∇×∇×w − k²w)ₗ = −F_l`. -/
theorem curlG_curlG_wfunK_of_fixed {a : VC} (hfix : PhiK d a = a) {aK : ℝ} (haK : 0 < aK)
    (l : Fin 3) (hF : ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (FK d a l) x = 0) {z : R3}
    (hz : z ∈ cubeQ) :
    curlG (curlG (wfunK a)) z l - ((d.k ^ 2 : ℝ) : ℂ) * wfunK a z l = -fn2 (FK d a l) z := by
  rw [curlG_curlG_wfunK]
  simp_rw [Lsym_sum_of_fixed d hfix]
  have : (fun n => -uw2 (RV (FK d a) l) n) = ⇑(-uw2 (RV (FK d a) l)) := by
    ext n; simp
  rw [this, serF_neg, ← fn2, RV_apply, fn2_Rm_of_vanish haK l _ hF hz]

end fixedK

/-- Representation of the data on `[−π, π]³`: `q = 0` off `K`, `Σ q̂ e^{in·x} = q`,
`Σ χ̂ e^{in·x} = 1` on `K`, `Σ V̂ⱼ e^{in·x} = vⱼ` on `K`. -/
structure KRep (aK : ℝ) (q : R3 → ℝ) (v : VF) (d : KFwdData) : Prop where
  q_zero : ∀ x, x ∉ cubeK aK → q x = 0
  qt_rep : ∀ x ∈ boxB, fn2 d.qt x = q x
  chi_one : ∀ x ∈ cubeK aK, fn2 d.chi x = 1
  V_rep : ∀ x ∈ cubeK aK, ∀ j, fn2 (d.V j) x = v x j

lemma fn2_UK (d : KFwdData) (a : VC) (j : Fin 3) (z : R3) :
    fn2 (UK d a j) z = fn2 (d.V j) z + fn2 d.chi z * wfunK a z j := by
  rw [UK_apply, fn2_add, fn2_cvw2]; rfl

lemma fn2_FK (d : KFwdData) (a : VC) (l : Fin 3) (z : R3) :
    fn2 (FK d a l) z = fn2 d.qt z * (∑ j, fn2 (UK d a j) z * conj (fn2 (UK d a j) z)) *
      fn2 (UK d a l) z := by
  rw [FK_apply, fn2_cvw2, fn2_cvw2, fn2_dotc, mul_assoc]

lemma mul_conj_sum (u : Fin 3 → ℂ) : ∑ j, u j * conj (u j) = ((nsq u : ℝ) : ℂ) := by
  simp only [nsq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

/-- On `[−π, π]³`, the Kerr term of the series is `q |u|² u` with `u = v + w`. -/
theorem fn2_FK_eq {aK : ℝ} {q : R3 → ℝ} {v : VF} {d : KFwdData} (hr : KRep aK q v d) (a : VC)
    (l : Fin 3) {z : R3} (hz : z ∈ boxB) :
    fn2 (FK d a l) z = ((q z * nsq (v z + wfunK a z) : ℝ) : ℂ) * (v z l + wfunK a z l) := by
  by_cases hK : z ∈ cubeK aK
  · have hu : ∀ j, fn2 (UK d a j) z = (v z + wfunK a z) j := fun j => by
      rw [fn2_UK, hr.V_rep z hK, hr.chi_one z hK, one_mul]; rfl
    rw [fn2_FK, hr.qt_rep z hz]
    simp only [hu, mul_conj_sum]
    push_cast; rfl
  · rw [fn2_FK, hr.qt_rep z hz, hr.q_zero z hK]
    simp

/-! ### Linearity of `∇×` and the full equation -/

lemma contDiff_comp_apply {n : WithTop ℕ∞} {E : VF} (h : ContDiff ℝ n E) (j : Fin 3) :
    ContDiff ℝ n (fun y => E y j) :=
  contDiff_pi.1 h j

lemma contDiff_curlG {n : ℕ} {E : VF} (h : ContDiff ℝ (n + 1) E) : ContDiff ℝ n (curlG E) := by
  refine contDiff_pi.2 fun p => ?_
  have hc := fun i j => contDiff_pdC (n := n) (contDiff_comp_apply h j) i
  fin_cases p
  · exact (hc 1 2).sub (hc 2 1)
  · exact (hc 2 0).sub (hc 0 2)
  · exact (hc 0 1).sub (hc 1 0)

lemma curlG_add {E F : VF} (hE : ContDiff ℝ 1 E) (hF : ContDiff ℝ 1 F) (y : R3) :
    curlG (E + F) y = curlG E y + curlG F y := by
  have hd : ∀ (G : VF), ContDiff ℝ 1 G → ∀ j, Differentiable ℝ (fun y => G y j) :=
    fun G hG j => (contDiff_comp_apply hG j).differentiable one_ne_zero
  have e : ∀ j, (fun y => (E + F) y j) = fun y => (fun y => E y j) y + (fun y => F y j) y :=
    fun j => rfl
  simp only [curlG, e, pdC_add (hd E hE _) (hd F hF _)]
  ext p
  fin_cases p <;> simp <;> ring

lemma curlG_curlG_add {E F : VF} (hE : ContDiff ℝ 2 E) (hF : ContDiff ℝ 2 F) (y : R3) :
    curlG (curlG (E + F)) y = curlG (curlG E) y + curlG (curlG F) y := by
  have h1 : curlG (E + F) = curlG E + curlG F :=
    funext (curlG_add (hE.of_le (by norm_num)) (hF.of_le (by norm_num)))
  rw [h1, curlG_add (contDiff_curlG (n := 1) hE) (contDiff_curlG (n := 1) hF)]

/-- **The Kerr equation on `Q`** for `u = v + w`, `w` from a fixed point of `Φ`. -/
theorem kerr_eq_of_fixed {aK : ℝ} (haK : 0 < aK) {q : R3 → ℝ} {v : VF} {d : KFwdData}
    (hr : KRep aK q v d) (hv : IsMaxData d.k v) {a : VC} (hfix : PhiK d a = a) {z : R3}
    (hz : z ∈ cubeQ) :
    curlW (curlW (v + wfunK a)) z - ((d.k ^ 2 : ℝ) : ℂ) • (v + wfunK a) z +
      ((q z * nsq ((v + wfunK a) z) : ℝ) : ℂ) • (v + wfunK a) z = 0 := by
  rw [curlW_curlW_eq _ hz, curlG_curlG_add (hv.1.of_le (by norm_num)) (contDiff_wfunK a)]
  have hF : ∀ l, ∀ x ∈ boxB, x ∉ cubeK aK → fn2 (FK d a l) x = 0 := fun l x hx hK => by
    rw [fn2_FK_eq hr a l hx, hr.q_zero x hK]; simp
  funext l
  have h1 := congrFun (hv.2 z) l
  have h2 := curlG_curlG_wfunK_of_fixed d hfix haK l (hF l) hz
  rw [fn2_FK_eq hr a l (mem_boxB_of_mem_cubeQ hz)] at h2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
  linear_combination h1 + h2

/-- The fixed point has PEC parity. -/
lemma isPEC_of_fixed {d : KFwdData} {a : VC} (hfix : PhiK d a = a) : IsPEC a :=
  hfix ▸ isPEC_PhiK d a

/-- **Tangential data.** `u = v + w` has the tangential trace of `v` on `∂Q`. -/
theorem tan_eq_of_fixed {d : KFwdData} {v : VF} {a : VC} (hfix : PhiK d a = a) {x : R3} {i : Fin 3}
    (hx : x i = 0 ∨ x i = π) {j : Fin 3} (hij : j ≠ i) : (v + wfunK a) x j = v x j := by
  simp [wfunK_eq_zero_of_face (isPEC_of_fixed hfix) hij hx]

/-! ### The mixed (PEC) coefficients of `w` -/

/-- `ψ_m(x) = cos(mⱼxⱼ) Π_{i≠j} i sin(mᵢxᵢ)`. -/
def pecProd (j : Fin 3) (m : Z3) (x : R3) : ℂ :=
  ∏ i, (if i = j then (Real.cos (m i * x i) : ℂ) else Complex.I * Real.sin (m i * x i))

/-- The test function of `pecCoeff`. -/
def pecTest (j : Fin 3) (n : Z3) (x : R3) : ℂ :=
  ∏ i, (((if i = j then Real.cos (n i * x i) else Real.sin (n i * x i)) : ℝ) : ℂ)

lemma sgnEx_eq_prod (j : Fin 3) (t : Fin 3 → Bool) :
    sgnEx j t = ∏ l, (if l = j then (1 : ℂ) else (sg (t l) : ℂ)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl, one_mul, sgnEx]
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hl)]

lemma sgnEx_mul_self (j : Fin 3) (t : Fin 3 → Bool) : sgnEx j t * sgnEx j t = 1 := by
  simp only [sgnEx, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by cases t i <;> simp [sg]

/-- `Σ_t sgnEx j t · e_m(t x) = 8 ψ_m(x)`. -/
lemma sum_sgnEx_ex_flipPt (j : Fin 3) (m : Z3) (x : R3) :
    ∑ t : Fin 3 → Bool, sgnEx j t * ex m (flipPt t x) = 8 * pecProd j m x := by
  have hterm : ∀ t : Fin 3 → Bool, sgnEx j t * ex m (flipPt t x) =
      ∏ l, ((if l = j then (1 : ℂ) else (sg (t l) : ℂ)) *
        Complex.exp (Complex.I * ((m l : ℝ) * ((sg (t l) : ℝ) * x l) : ℝ))) := by
    intro t
    rw [sgnEx_eq_prod, ex_eq_prod, ← Finset.prod_mul_distrib]
    rfl
  simp only [hterm]
  rw [← Fintype.prod_sum (fun l b => (if l = j then (1 : ℂ) else (sg b : ℂ)) *
    Complex.exp (Complex.I * ((m l : ℝ) * ((sg b : ℝ) * x l) : ℝ)))]
  rw [pecProd, show (8 : ℂ) = ∏ _l : Fin 3, (2 : ℂ) by norm_num [Finset.prod_const],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Fintype.sum_bool]
  simp only [sg, ite_true, Bool.false_eq_true, ite_false]
  by_cases hl : l = j
  · simp only [hl, ite_true, one_mul]
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  · simp only [hl, ite_false]
    rw [Complex.ofReal_sin, Complex.sin]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring_nf

lemma norm_pecProd_le (j : Fin 3) (m : Z3) (x : R3) : ‖pecProd j m x‖ ≤ 1 := by
  rw [pecProd, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _

lemma norm_pecTest_le (j : Fin 3) (n : Z3) (x : R3) : ‖pecTest j n x‖ ≤ 1 := by
  rw [pecTest, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

/-- **Mixed series.** A family with PEC parity `sgnEx j` has `Σ cₘ e_m = Σ cₘ ψ_m`. -/
theorem serF_pec_eq {c : L1 Z3} {j : Fin 3} (hc : ∀ t k, c (flipE t k) = sgnEx j t * c k)
    (x : R3) : serF ⇑c x = ∑' m, c m * pecProd j m x := by
  have h8 : (8 : ℂ) * serF ⇑c x = ∑ t : Fin 3 → Bool, sgnEx j t * serF ⇑c (flipPt t x) := by
    simp only [serF_flipPt_of_parity (hc _), ← mul_assoc, sgnEx_mul_self, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hsw : ∑ t : Fin 3 → Bool, sgnEx j t * serF ⇑c (flipPt t x) =
      ∑' m, c m * ∑ t : Fin 3 → Bool, sgnEx j t * ex m (flipPt t x) := by
    simp only [serF, smul_eq_mul, Finset.mul_sum, ← tsum_mul_left]
    rw [Summable.tsum_finsetSum fun t _ => ?_]
    · exact Finset.sum_congr rfl fun t _ => tsum_congr fun l => by ring
    · exact Summable.of_norm_bounded (L1.summable c) fun k => by
        rw [norm_mul, norm_mul, norm_sgnEx, norm_ex, one_mul, mul_one]
  rw [hsw] at h8
  simp only [sum_sgnEx_ex_flipPt] at h8
  have h8' : (8 : ℂ) * serF ⇑c x = 8 * ∑' m, c m * pecProd j m x := by
    rw [h8, ← tsum_mul_left]; congr 1 with l; ring
  exact mul_left_cancel₀ (by norm_num) h8'

lemma integral_cos_mul_cos (m n : ℤ) :
    ∫ t in Ioo 0 π, Real.cos (m * t) * Real.cos (n * t) =
      π / 2 * ((if m = n then 1 else 0) + (if m = -n then 1 else 0)) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  have h : ∀ t : ℝ, Real.cos (m * t) * Real.cos (n * t) =
      (Real.cos (((m - n : ℤ) : ℝ) * t) + Real.cos (((m + n : ℤ) : ℝ) * t)) / 2 := by
    intro t
    push_cast
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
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

/-- Weight of coordinate `i` in the PEC orthogonality: `1` for `i = j`, `σ` otherwise. -/
def pw (j i : Fin 3) (b : Bool) : ℂ := if i = j then 1 else (sg b : ℂ)

lemma integral_pec1 (j i : Fin 3) (m n : ℤ) :
    ∫ t in Ioo 0 π, (if i = j then (Real.cos (m * t) : ℂ) else Complex.I * Real.sin (m * t)) *
      (((if i = j then Real.cos (n * t) else Real.sin (n * t)) : ℝ) : ℂ) =
      (π / 2 : ℂ) * (if i = j then 1 else Complex.I) *
        ∑ b : Bool, pw j i b * (if m = sg b * n then 1 else 0) := by
  rw [Fintype.sum_bool]
  simp only [pw, sg, ite_true, Bool.false_eq_true, ite_false, neg_one_mul, one_mul]
  by_cases hij : i = j
  · simp only [hij, ite_true, one_mul]
    simp_rw [← Complex.ofReal_mul]
    rw [integral_complex_ofReal, integral_cos_mul_cos]
    push_cast; split_ifs <;> push_cast <;> ring
  · simp only [hij, ite_false]
    simp_rw [mul_assoc, ← Complex.ofReal_mul]
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, integral_sin_mul_sin]
    push_cast; split_ifs <;> push_cast <;> ring

lemma integral_cubeQ_prodC (f : Fin 3 → ℝ → ℂ) :
    ∫ x in cubeQ, ∏ j, f j (x j) = ∏ j, ∫ t in Ioo 0 π, f j t := by
  rw [cubeQ, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  exact MeasureTheory.integral_fintype_prod_eq_prod (𝕜 := ℂ) f

lemma prod_pw_expand (j : Fin 3) (m n : Z3) :
    ∏ i, ∑ b : Bool, pw j i b * (if m i = sg b * n i then (1 : ℂ) else 0) =
      ∑ t : Fin 3 → Bool, sgnEx j t * (if m = flipE t n then 1 else 0) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_boole, sgnEx_eq_prod]
  simp only [pw, Finset.mem_univ, true_implies]
  congr 2
  apply propext
  constructor
  · intro h; funext i; exact h i
  · intro h i; rw [h]; rfl

lemma prod_I_erase (j : Fin 3) : ∏ i, (if i = j then (1 : ℂ) else Complex.I) = -1 := by
  fin_cases j <;> simp [Fin.prod_univ_three, Complex.I_mul_I]

lemma integral_pecProd_mul (j : Fin 3) (m n : Z3) :
    ∫ x in cubeQ, pecProd j m x * pecTest j n x =
      -(π / 2 : ℂ) ^ 3 * ∑ t : Fin 3 → Bool, sgnEx j t * (if m = flipE t n then 1 else 0) := by
  have h : ∀ x, pecProd j m x * pecTest j n x =
      ∏ i, (if i = j then (Real.cos (m i * x i) : ℂ) else Complex.I * Real.sin (m i * x i)) *
        (((if i = j then Real.cos (n i * x i) else Real.sin (n i * x i)) : ℝ) : ℂ) := fun x => by
    rw [pecProd, pecTest, ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [integral_cubeQ_prodC (fun i t =>
    (if i = j then (Real.cos (m i * t) : ℂ) else Complex.I * Real.sin (m i * t)) *
      (((if i = j then Real.cos (n i * t) else Real.sin (n i * t)) : ℝ) : ℂ))]
  simp only [integral_pec1]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, prod_I_erase, prod_pw_expand]
  ring

lemma continuous_pecProd (j : Fin 3) (m : Z3) : Continuous (pecProd j m) := by
  unfold pecProd
  refine continuous_finsetProd _ fun i _ => ?_
  split_ifs <;> fun_prop

lemma continuous_pecTest (j : Fin 3) (n : Z3) : Continuous (pecTest j n) := by
  unfold pecTest
  refine continuous_finsetProd _ fun i _ => ?_
  split_ifs <;> fun_prop

/-- **The mixed coefficients of a PEC series**: `pecCoeff (Σ cₘ e_m) j n = −c_n`. -/
theorem pecCoeff_serF {c : L1 Z3} {j : Fin 3} (hc : ∀ t k, c (flipE t k) = sgnEx j t * c k)
    {w : VF} (hw : ∀ x, w x j = serF ⇑c x) (n : Z3) : pecCoeff w j n = -c n := by
  have hV := volume_cubeQ_lt_top
  set V := (MeasureTheory.volume cubeQ).toReal with hVdef
  have hprod : ∀ x, w x j * pecTest j n x = ∑' m, c m * pecProd j m x * pecTest j n x :=
    fun x => by rw [hw, serF_pec_eq hc, ← tsum_mul_right]
  have hbd : ∀ m x, ‖c m * pecProd j m x * pecTest j n x‖ ≤ ‖c m‖ := fun m x => by
    rw [norm_mul, norm_mul]
    have h1 := norm_pecProd_le j m x; have h2 := norm_pecTest_le j n x
    calc ‖c m‖ * ‖pecProd j m x‖ * ‖pecTest j n x‖ ≤ ‖c m‖ * 1 * 1 := by gcongr
      _ = ‖c m‖ := by ring
  have hint : ∀ m, MeasureTheory.Integrable (fun x => c m * pecProd j m x * pecTest j n x)
      (MeasureTheory.volume.restrict cubeQ) := fun m =>
    MeasureTheory.Measure.integrableOn_of_bounded (M := ‖c m‖) hV.ne
      ((continuous_const.mul (continuous_pecProd j m)).mul
        (continuous_pecTest j n)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hbd m x)
  have hnorm : Summable fun m => ∫ x in cubeQ, ‖c m * pecProd j m x * pecTest j n x‖ := by
    refine ((L1.summable c).mul_right V).of_nonneg_of_le
      (fun m => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) fun m => ?_
    calc ∫ x in cubeQ, ‖c m * pecProd j m x * pecTest j n x‖ ≤ ∫ x in cubeQ, ‖c m‖ :=
          MeasureTheory.setIntegral_mono_on (hint m).norm
            (MeasureTheory.integrableOn_const hV.ne) (isOpen_cubeQ.measurableSet)
            fun x _ => hbd m x
      _ = ‖c m‖ * V := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
          simp [hVdef, MeasureTheory.measureReal_def]
  have e : pecCoeff w j n = ((1 / π ^ 3 : ℝ) : ℂ) * ∫ x in cubeQ, w x j * pecTest j n x := rfl
  rw [e]
  simp_rw [hprod]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hnorm]
  simp_rw [mul_assoc, MeasureTheory.integral_const_mul, integral_pecProd_mul]
  have hfin : ∀ t : Fin 3 → Bool, Summable fun m =>
      c m * (-(π / 2 : ℂ) ^ 3 * (sgnEx j t * (if m = flipE t n then 1 else 0))) := by
    intro t
    refine summable_of_ne_finset_zero (s := {flipE t n}) fun m hm => ?_
    rw [Finset.mem_singleton] at hm
    simp [hm]
  have hsum : (∑' m, c m * (-(π / 2 : ℂ) ^ 3 *
      ∑ t : Fin 3 → Bool, sgnEx j t * (if m = flipE t n then 1 else 0))) =
      ∑ t : Fin 3 → Bool, -(π / 2 : ℂ) ^ 3 * (sgnEx j t * c (flipE t n)) := by
    simp only [Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun t _ => hfin t]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [tsum_eq_single (flipE t n) fun m hm => by simp [hm]]
    simp; ring
  rw [hsum]
  simp only [hc, ← mul_assoc, sgnEx_mul_self, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin,
    nsmul_eq_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  norm_num

/-- The mixed coefficients of `w`: `pecCoeff w j n = −ŵⱼ(n)`. -/
theorem pecCoeff_wfunK {a : VC} (ha : IsPEC a) (j : Fin 3) (n : Z3) :
    pecCoeff (wfunK a) j n = -uw2 (a j) n :=
  pecCoeff_serF (fun t k => uw2_parity (ha j t) k) (fun _ => rfl) n

lemma n1Norm_eq_k1 (n : Z3) : n1Norm n = k1 n := rfl

/-- **`‖w‖_{W²,𝒫} ≤ ‖a‖`.** -/
theorem w2PNormLe_wfunK {a : VC} (ha : IsPEC a) : W2PNormLe (wfunK a) ‖a‖ := by
  have hb : ∀ j n, (1 + n1Norm n) ^ 2 * ‖pecCoeff (wfunK a) j n‖ = ‖a j n‖ := fun j n => by
    rw [pecCoeff_wfunK ha, norm_neg, n1Norm_eq_k1, weight_mul_norm_uw2]
  refine ⟨fun j => ?_, ?_⟩
  · simp_rw [hb]; exact L1.summable _
  · simp_rw [hb]
    rw [norm_VC]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => (L1.norm_eq _).symm)

/-! ### Target 6: small solutions from a representation of the data -/

lemma w2PNormLe_mono {w : VF} {r r' : ℝ} (h : W2PNormLe w r) (hr : r ≤ r') : W2PNormLe w r' :=
  ⟨h.1, h.2.trans hr⟩

/-- **Prop. F_K, conditional on the Fourier representation.** If the data coefficients
represent `q`, `χ`, `χv` on `[−π, π]³` (`KRep`), `‖χ̂‖ ≤ c_χ`, `‖V̂‖ ≤ m`, `‖q̂‖ ≤ Λ`,
`c_k Λ c_χ m² ≤ 1/64` and `16 c_k Λ m³ ≤ r₀`, then there is a small solution `u = v + w` in the
frozen statement's sense, with `‖u − v‖_{W²,𝒫} ≤ 16 c_k Λ m³`. -/
theorem exists_isSmallSolK_of_rep {aK : ℝ} (haK : 0 < aK) {q : R3 → ℝ} {v : VF}
    {d : KFwdData} (hr : KRep aK q v d) (hv : IsMaxData d.k v) {cχ m Λ r₀ : ℝ}
    (hχ : ‖d.chi‖ ≤ cχ) (hV : ‖d.V‖ ≤ m) (hq : ‖d.qt‖ ≤ Λ)
    (hsmall : ck d.k * Λ * cχ * m ^ 2 ≤ 1 / 64) (hr₀ : 16 * ck d.k * Λ * m ^ 3 ≤ r₀) :
    ∃ u, IsSmallSolK q d.k r₀ v u := by
  obtain ⟨a, ha, hfix⟩ := exists_fixedPoint_PhiK d hχ hV hq hsmall
  refine ⟨v + wfunK a, ((hv.1.of_le (by norm_num)).add (contDiff_wfunK a)).contDiffOn,
    fun x hx => kerr_eq_of_fixed haK hr hv hfix hx,
    fun x _ i hi j hij => tan_eq_of_fixed hfix hi hij, ?_⟩
  have e : (fun x => (v + wfunK a) x - v x) = wfunK a := by
    funext x; simp
  rw [e]
  exact w2PNormLe_mono (w2PNormLe_wfunK (isPEC_of_fixed hfix)) (ha.trans hr₀)

end MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
