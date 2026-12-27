/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellGreen3D
public import MathlibExt.Analysis.Scattering.QuadGradDesign3D

/-!
# Plane waves, formula (4.1) and Lemma S (Kerr line, rung R4)

* `IK q Ea Eb Ec E0 = ∫_Q q [(Ea·Ēb)(Ec·E0) + (Ec·Ēb)(Ea·E0)]`, the four-linear form of Lemma P_K.
* (4.1) `IK_planeWave`: for plane waves `pₓ e^{iζₓ·x}`,
  `IK = S · ∫_Q q e^{i(ζa − ζ̄b + ζc + ζ0)·x}`, `S = (pa·p̄b)(pc·p0) + (pc·p̄b)(pa·p0)` (`symK`).
* Lemma S (`lemmaS`): for every `ξ ∈ ℝ³` an explicit design of four data plane waves with
  frequency `ζa − ζ̄b + ζc + ζ0 = −ξ`, unit polarizations and `S = 2b²/(b²+t²) ≥ 6/7`
  (`t = |ξ| + 1`, `b = √(k² + t² − |ξ|²/4)`), checked in `complex_zeta_check.py`.
* `norm_fourier_le_IK`: `|∫_Q q e^{−iξ·x}| ≤ (7/6) |IK q …|` for that design.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D

/-- Componentwise complex conjugate. -/
def conjV (p : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => star (p i)

/-- The symbol `S = (pa·p̄b)(pc·p0) + (pc·p̄b)(pa·p0)`. -/
def symK (pa pb pc p0 : Fin 3 → ℂ) : ℂ :=
  dotC pa (conjV pb) * dotC pc p0 + dotC pc (conjV pb) * dotC pa p0

/-- The four-linear form `∫_Q q [(Ea·Ēb)(Ec·E0) + (Ec·Ēb)(Ea·E0)]`. -/
def IK (q : R3 → ℝ) (Ea Eb Ec E0 : VF) : ℂ :=
  ∫ x in cubeQ, (q x : ℂ) * (dotC (Ea x) (conjV (Eb x)) * dotC (Ec x) (E0 x) +
    dotC (Ec x) (conjV (Eb x)) * dotC (Ea x) (E0 x))

/-- The frequency `ζa − ζ̄b + ζc + ζ0`. -/
def freqK (ζa ζb ζc ζ0 : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => ζa i - star (ζb i) + ζc i + ζ0 i

lemma star_pwL (ζ : Fin 3 → ℂ) (x : R3) : star (pwL ζ x) = -pwL (conjV ζ) x := by
  simp only [pwL_apply, Fin.sum_univ_three, conjV, star_add, star_mul', Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal]
  ring

lemma exp_prod_planeWave (ζa ζb ζc ζ0 : Fin 3 → ℂ) (x : R3) :
    Complex.exp (pwL ζa x) * star (Complex.exp (pwL ζb x)) * Complex.exp (pwL ζc x) *
      Complex.exp (pwL ζ0 x) = Complex.exp (pwL (freqK ζa ζb ζc ζ0) x) := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.star_def, star_pwL, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [pwL_apply, Fin.sum_univ_three, freqK, conjV]
  ring

/-- **(4.1)** For plane waves the four-linear form is the symbol times a Fourier integral of `q`. -/
theorem IK_planeWave (q : R3 → ℝ) (ζa ζb ζc ζ0 pa pb pc p0 : Fin 3 → ℂ) :
    IK q (planeWave ζa pa) (planeWave ζb pb) (planeWave ζc pc) (planeWave ζ0 p0) =
      symK pa pb pc p0 * ∫ x in cubeQ, (q x : ℂ) * Complex.exp (pwL (freqK ζa ζb ζc ζ0) x) := by
  rw [IK, ← integral_const_mul]
  congr 1
  funext x
  rw [← exp_prod_planeWave]
  simp only [symK, dotC, conjV, planeWave, Fin.sum_univ_three, star_mul']
  ring

/-- (4.1) at a real frequency `−ξ`: the kernel is `e^{−iξ·x}`. -/
theorem IK_planeWave_real (q : R3 → ℝ) {ζa ζb ζc ζ0 pa pb pc p0 : Fin 3 → ℂ} {ξ : R3}
    (hf : ∀ i, freqK ζa ζb ζc ζ0 i = ((-ξ i : ℝ) : ℂ)) :
    IK q (planeWave ζa pa) (planeWave ζb pb) (planeWave ζc pc) (planeWave ζ0 p0) =
      symK pa pb pc p0 *
        ∫ x in cubeQ, (q x : ℂ) * Complex.exp (-(Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ))) := by
  rw [IK_planeWave]
  congr 2
  funext x
  congr 2
  simp only [pwL_apply, hf, Fin.sum_univ_three]
  push_cast
  ring

/-! ### Frame invariance -/

lemma isFrame_cast {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (a b : Fin 3) :
    ∑ i, ((e a i : ℝ) : ℂ) * (e b i : ℂ) = if a = b then 1 else 0 := by
  have := congrArg (fun r : ℝ => (r : ℂ)) (he a b)
  push_cast at this
  rw [this]; split_ifs <;> simp

lemma dotC_toStd {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (z w : Fin 3 → ℂ) :
    dotC (toStd e z) (toStd e w) = ∑ a, z a * w a := by
  have h := fun a b => isFrame_cast he a b
  simp only [Fin.sum_univ_three] at h
  simp only [dotC, toStd, Fin.sum_univ_three] at *
  linear_combination (norm := skip)
    (z 0 * w 0) * h 0 0 + (z 0 * w 1) * h 0 1 + (z 0 * w 2) * h 0 2 +
    (z 1 * w 0) * h 1 0 + (z 1 * w 1) * h 1 1 + (z 1 * w 2) * h 1 2 +
    (z 2 * w 0) * h 2 0 + (z 2 * w 1) * h 2 1 + (z 2 * w 2) * h 2 2
  simp
  ring

lemma conjV_toStd (e : Fin 3 → Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    conjV (toStd e z) = toStd e (conjV z) := by
  funext i
  simp only [conjV, toStd, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]

lemma nsq_eq_dotC (u : Fin 3 → ℂ) : (nsq u : ℂ) = dotC u (conjV u) := by
  simp only [nsq, dotC, conjV, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

lemma nsq_toStd {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (z : Fin 3 → ℂ) :
    nsq (toStd e z) = nsq z := by
  have h := nsq_eq_dotC (toStd e z)
  rw [conjV_toStd, dotC_toStd he, ← dotC, ← nsq_eq_dotC] at h
  exact_mod_cast h


lemma freqK_toStd (e : Fin 3 → Fin 3 → ℝ) (a b c d : Fin 3 → ℂ) :
    freqK (toStd e a) (toStd e b) (toStd e c) (toStd e d) = toStd e (freqK a b c d) := by
  funext i
  simp only [freqK, toStd, Fin.sum_univ_three, star_add, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  ring

lemma symK_toStd {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (pa pb pc p0 : Fin 3 → ℂ) :
    symK (toStd e pa) (toStd e pb) (toStd e pc) (toStd e p0) =
      (∑ i, pa i * star (pb i)) * (∑ i, pc i * p0 i) +
        (∑ i, pc i * star (pb i)) * (∑ i, pa i * p0 i) := by
  simp only [symK, conjV_toStd, dotC_toStd he, conjV]

lemma sum_sq_toStd {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (z : Fin 3 → ℂ) :
    ∑ i, toStd e z i ^ 2 = ∑ a, z a ^ 2 := by
  have := dotC_toStd he z z
  simp only [dotC, ← sq] at this
  exact this

lemma sum_mul_toStd {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (p z : Fin 3 → ℂ) :
    ∑ i, toStd e p i * toStd e z i = ∑ a, p a * z a :=
  dotC_toStd he p z

/-- Every `ξ` (also `ξ = 0`) has a real orthonormal frame with `ξ = |ξ| e₀`. -/
lemma exists_frame' (ξ : R3) : ∃ e : Fin 3 → Fin 3 → ℝ, IsFrame e ∧
    ∀ i, ξ i = QuadGradForward3D.eNorm ξ * e 0 i := by
  by_cases h : ξ = 0
  · subst h
    refine ⟨fun a i => if a = i then 1 else 0, fun a b => ?_, fun i => by
      simp [QuadGradForward3D.eNorm]⟩
    fin_cases a <;> fin_cases b <;> simp
  · exact exists_frame h

/-! ### The design (frame coordinates) -/

/-- `b = √(k² + t² − r²/4)`. -/
def bK (r t k : ℝ) : ℝ := √(k ^ 2 + t ^ 2 - r ^ 2 / 4)

/-- `N = √(b² + t²)`. -/
def nK (r t k : ℝ) : ℝ := √(bK r t k ^ 2 + t ^ 2)

/-- `ζa = (−r/2, i t, b)` in frame coordinates (frequency along `e₀`). -/
def zA (r t k : ℝ) : Fin 3 → ℂ := ![((-(r / 2) : ℝ) : ℂ), Complex.I * t, (bK r t k : ℂ)]

/-- `ζc = (−r/2, −i t, −b)`. -/
def zC (r t k : ℝ) : Fin 3 → ℂ := ![((-(r / 2) : ℝ) : ℂ), -(Complex.I * t), -(bK r t k : ℂ)]

/-- `ζb = ζ0 = (−k, 0, 0)` (real plane waves). -/
def zB (k : ℝ) : Fin 3 → ℂ := ![((-k : ℝ) : ℂ), 0, 0]

/-- `q̃ = (0, b, −i t)/N`, the polarization of the two complex waves. -/
def pA (r t k : ℝ) : Fin 3 → ℂ :=
  ![0, (bK r t k : ℂ) / (nK r t k : ℂ), -(Complex.I * t) / (nK r t k : ℂ)]

/-- `e₁`, the polarization of the two real waves. -/
def pB : Fin 3 → ℂ := ![0, 1, 0]

section design

variable {r t k : ℝ}

lemma bK_sq (hr : 0 ≤ r) (hrt : r ≤ t) : bK r t k ^ 2 = k ^ 2 + t ^ 2 - r ^ 2 / 4 :=
  Real.sq_sqrt (by nlinarith)

lemma nK_sq (hr : 0 ≤ r) (hrt : r ≤ t) : nK r t k ^ 2 = bK r t k ^ 2 + t ^ 2 :=
  Real.sq_sqrt (by have := bK_sq (k := k) hr hrt; positivity)

lemma nK_pos (_hr : 0 ≤ r) (_hrt : r ≤ t) (ht : 0 < t) : 0 < nK r t k :=
  Real.sqrt_pos.mpr (by positivity)

lemma bK_sq_ge (hr : 0 ≤ r) (hrt : r ≤ t) : 3 * t ^ 2 / 4 ≤ bK r t k ^ 2 := by
  rw [bK_sq hr hrt]; nlinarith

lemma zA_sq (hr : 0 ≤ r) (hrt : r ≤ t) : ∑ a, zA r t k a ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (bK_sq (k := k) hr hrt)
  simp only [Fin.sum_univ_three, zA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast at h ⊢
  linear_combination h + (t : ℂ) ^ 2 * Complex.I_sq

lemma zC_sq (hr : 0 ≤ r) (hrt : r ≤ t) : ∑ a, zC r t k a ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (bK_sq (k := k) hr hrt)
  simp only [Fin.sum_univ_three, zC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast at h ⊢
  linear_combination h + (t : ℂ) ^ 2 * Complex.I_sq

lemma zB_sq : ∑ a, zB k a ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by
  simp [Fin.sum_univ_three, zB]

lemma pA_zA : ∑ a, pA r t k a * zA r t k a = 0 := by
  simp only [Fin.sum_univ_three, pA, zA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma pA_zC : ∑ a, pA r t k a * zC r t k a = 0 := by
  simp only [Fin.sum_univ_three, pA, zC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma pB_zB : ∑ a, pB a * zB k a = 0 := by
  simp [Fin.sum_univ_three, pB, zB]

lemma freqK_design : freqK (zA r t k) (zB k) (zC r t k) (zB k) = ![((-r : ℝ) : ℂ), 0, 0] := by
  funext i
  fin_cases i <;> first | (simp [freqK, zA, zB, zC]; done) | (simp [freqK, zA, zB, zC]; ring)

lemma nsq_pA (hr : 0 ≤ r) (hrt : r ≤ t) (ht : 0 < t) : nsq (pA r t k) = 1 := by
  have hN := nK_pos (k := k) hr hrt ht
  have hN2 := nK_sq (k := k) hr hrt
  simp only [nsq, Fin.sum_univ_three, pA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_zero, norm_div, norm_neg,
    norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  have hD : bK r t k ^ 2 + t ^ 2 ≠ 0 := by positivity
  rw [div_pow, div_pow, abs_of_pos hN, abs_of_pos ht, hN2]
  field_simp
  rw [sq_abs]; ring

lemma nsq_pB : nsq pB = 1 := by simp [nsq, Fin.sum_univ_three, pB]

lemma nsq_zA (hr : 0 ≤ r) (hrt : r ≤ t) : nsq (zA r t k) = 2 * t ^ 2 + k ^ 2 := by
  have h := bK_sq (k := k) hr hrt
  simp only [nsq, Fin.sum_univ_three, zA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, one_mul, sq_abs]
  nlinarith [h]

lemma nsq_zC (hr : 0 ≤ r) (hrt : r ≤ t) : nsq (zC r t k) = 2 * t ^ 2 + k ^ 2 := by
  have h := bK_sq (k := k) hr hrt
  simp only [nsq, Fin.sum_univ_three, zC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_mul, norm_neg, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, one_mul, sq_abs]
  nlinarith [h]

lemma nsq_zB : nsq (zB k) = k ^ 2 := by simp [nsq, Fin.sum_univ_three, zB]

/-- **Lemma S (iv)** `S = 2b²/(b²+t²)`. -/
lemma symK_design (hr : 0 ≤ r) (hrt : r ≤ t) (ht : 0 < t) :
    (∑ i, pA r t k i * star (pB i)) * (∑ i, pA r t k i * pB i) +
        (∑ i, pA r t k i * star (pB i)) * (∑ i, pA r t k i * pB i) =
      ((2 * bK r t k ^ 2 / (bK r t k ^ 2 + t ^ 2) : ℝ) : ℂ) := by
  have hN := nK_pos (k := k) hr hrt ht
  have hN2 := congrArg (fun x : ℝ => (x : ℂ)) (nK_sq (k := k) hr hrt)
  have hNc : (nK r t k : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hD : ((bK r t k ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← nK_sq hr hrt]; exact_mod_cast (pow_pos hN 2).ne'
  simp only [Fin.sum_univ_three, pA, pB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_zero, star_one, mul_zero,
    mul_one, zero_add, add_zero]
  push_cast at hN2 hD ⊢
  rw [← hN2]
  field_simp
  ring

/-- **Lemma S (v)** for `t ≥ r`: `S ≥ 6/7`. -/
lemma six_sevenths_le (hr : 0 ≤ r) (hrt : r ≤ t) (ht : 0 < t) :
    6 / 7 ≤ 2 * bK r t k ^ 2 / (bK r t k ^ 2 + t ^ 2) := by
  have h := bK_sq_ge (k := k) hr hrt
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end design

/-- **Lemma S.** For every `ξ ∈ ℝ³` there are four data plane waves `pₓ e^{iζₓ·x}` (`ζ·ζ = k²`,
`p·ζ = 0`) with frequency `ζa − ζ̄b + ζc + ζ0 = −ξ`, unit polarizations, `|ζa|² = |ζc|² = 2t² + k²`
(`t = |ξ| + 1`), `|ζb|² = |ζ0|² = k²`, and symbol `|S| ≥ 6/7`. Hence, by (4.1),
`|∫_Q q e^{−iξ·x}| ≤ (7/6) |IK q Ea Eb Ec E0|` for every `q`. -/
theorem lemmaS (k : ℝ) (ξ : R3) : ∃ ζa ζb ζc ζ0 pa pb pc p0 : Fin 3 → ℂ,
    IsMaxData k (planeWave ζa pa) ∧ IsMaxData k (planeWave ζb pb) ∧
    IsMaxData k (planeWave ζc pc) ∧ IsMaxData k (planeWave ζ0 p0) ∧
    (∀ i, freqK ζa ζb ζc ζ0 i = ((-ξ i : ℝ) : ℂ)) ∧
    nsq pa = 1 ∧ nsq pb = 1 ∧ nsq pc = 1 ∧ nsq p0 = 1 ∧
    nsq ζa = 2 * (QuadGradForward3D.eNorm ξ + 1) ^ 2 + k ^ 2 ∧ nsq ζb = k ^ 2 ∧
    nsq ζc = 2 * (QuadGradForward3D.eNorm ξ + 1) ^ 2 + k ^ 2 ∧ nsq ζ0 = k ^ 2 ∧
    6 / 7 ≤ ‖symK pa pb pc p0‖ ∧
    ∀ q : R3 → ℝ,
      ‖∫ x in cubeQ, (q x : ℂ) * Complex.exp (-(Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ)))‖ ≤
      7 / 6 * ‖IK q (planeWave ζa pa) (planeWave ζb pb) (planeWave ζc pc) (planeWave ζ0 p0)‖ := by
  obtain ⟨e, he, hξ⟩ := exists_frame' ξ
  set r := QuadGradForward3D.eNorm ξ
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  set t := r + 1
  have hrt : r ≤ t := by simp [t]
  have ht : 0 < t := by positivity
  have hS : symK (toStd e (pA r t k)) (toStd e pB) (toStd e (pA r t k)) (toStd e pB) =
      ((2 * bK r t k ^ 2 / (bK r t k ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    rw [symK_toStd he, symK_design hr hrt ht]
  have hS67 :
      6 / 7 ≤ ‖symK (toStd e (pA r t k)) (toStd e pB) (toStd e (pA r t k)) (toStd e pB)‖ := by
    rw [hS, Complex.norm_real, Real.norm_eq_abs]
    exact (six_sevenths_le hr hrt ht).trans (le_abs_self _)
  have hf : ∀ i, freqK (toStd e (zA r t k)) (toStd e (zB k)) (toStd e (zC r t k)) (toStd e (zB k)) i
      = ((-ξ i : ℝ) : ℂ) := fun i => by
    rw [freqK_toStd, freqK_design, hξ i]
    simp [toStd, Fin.sum_univ_three]
  refine ⟨toStd e (zA r t k), toStd e (zB k), toStd e (zC r t k), toStd e (zB k),
    toStd e (pA r t k), toStd e pB, toStd e (pA r t k), toStd e pB,
    isMaxData_planeWave (by rw [sum_sq_toStd he, zA_sq hr hrt]) (by rw [sum_mul_toStd he, pA_zA]),
    isMaxData_planeWave (by rw [sum_sq_toStd he, zB_sq]) (by rw [sum_mul_toStd he, pB_zB]),
    isMaxData_planeWave (by rw [sum_sq_toStd he, zC_sq hr hrt]) (by rw [sum_mul_toStd he, pA_zC]),
    isMaxData_planeWave (by rw [sum_sq_toStd he, zB_sq]) (by rw [sum_mul_toStd he, pB_zB]),
    hf, by rw [nsq_toStd he, nsq_pA hr hrt ht], by rw [nsq_toStd he, nsq_pB],
    by rw [nsq_toStd he, nsq_pA hr hrt ht], by rw [nsq_toStd he, nsq_pB],
    by rw [nsq_toStd he, nsq_zA hr hrt], by rw [nsq_toStd he, nsq_zB],
    by rw [nsq_toStd he, nsq_zC hr hrt], by rw [nsq_toStd he, nsq_zB], hS67, fun q => ?_⟩
  rw [IK_planeWave_real q hf, norm_mul]
  have hpos : 0 < ‖symK (toStd e (pA r t k)) (toStd e pB) (toStd e (pA r t k)) (toStd e pB)‖ :=
    lt_of_lt_of_le (by norm_num) hS67
  set F := ‖∫ x in cubeQ, (q x : ℂ) * Complex.exp (-(Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ)))‖
  have hF : 0 ≤ F := norm_nonneg _
  nlinarith

end MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
