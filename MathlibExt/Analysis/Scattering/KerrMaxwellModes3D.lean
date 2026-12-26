/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellGreen3D

/-!
# PEC modes on the cube (Kerr line, rung R2 part B)

The mixed PEC basis `φ⁽ˡ⁾ₙ := e_l · cos(n_l x_l) Π_{i≠l} sin(n_i x_i)` (`pecMode`) is the kernel of
R0's `pecCoeff`. We prove, by exact calculus:
* (B1) `ν×φ⁽ˡ⁾ₙ = 0` on every face (`pecMode_tan_zero`);
* (B2) `∇×∇×φ⁽ˡ⁾ₙ = Σ_j (|n|²δ_{jl} − n_j n_l) φ⁽ʲ⁾ₙ` (`curlG_curlG_pecMode`);
* with Part A's mode form, for `w ∈ C²(Q̄)` with `ν×w = 0`:
  `pecCoeff (∇×∇×w) l n = Σ_j (|n|²δ_{jl} − n_j n_l) pecCoeff w j n` (`pecCoeff_curlW_curlW`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D

/-- `t ↦ sin(m t)`, complex-valued. -/
def sn (m : ℤ) (t : ℝ) : ℂ := ((Real.sin (m * t) : ℝ) : ℂ)

/-- `t ↦ cos(m t)`, complex-valued. -/
def cs (m : ℤ) (t : ℝ) : ℂ := ((Real.cos (m * t) : ℝ) : ℂ)

lemma hasDerivAt_sn (m : ℤ) (t : ℝ) : HasDerivAt (sn m) ((m : ℂ) * cs m t) t := by
  have h := ((Real.hasDerivAt_sin ((m : ℝ) * t)).comp t
    ((hasDerivAt_id t).const_mul (m : ℝ))).ofReal_comp
  exact h.congr_deriv (by rw [cs]; push_cast; ring)

lemma hasDerivAt_cs (m : ℤ) (t : ℝ) : HasDerivAt (cs m) (-((m : ℂ) * sn m t)) t := by
  have h := ((Real.hasDerivAt_cos ((m : ℝ) * t)).comp t
    ((hasDerivAt_id t).const_mul (m : ℝ))).ofReal_comp
  exact h.congr_deriv (by rw [sn]; push_cast; ring)

@[fun_prop] lemma differentiable_sn (m : ℤ) : Differentiable ℝ (sn m) := fun t =>
  (hasDerivAt_sn m t).differentiableAt

@[fun_prop] lemma differentiable_cs (m : ℤ) : Differentiable ℝ (cs m) := fun t =>
  (hasDerivAt_cs m t).differentiableAt

lemma pdC_comp_apply {f : ℝ → ℂ} {f' : ℂ} {x : R3} (k : Fin 3) (hf : HasDerivAt f f' (x k))
    (i : Fin 3) : pdC i (fun y => f (y k)) x = if i = k then f' else 0 := by
  have h := HasFDerivAt.comp (f := fun y : R3 => y k) x hf.hasFDerivAt (hasFDerivAt_apply k x)
  rw [pdC, show (fun y : R3 => f (y k)) = f ∘ fun y => y k from rfl, h.fderiv]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, Ne.symm hik]

lemma pdC_sn (m : ℤ) (k i : Fin 3) (x : R3) :
    pdC i (fun y => sn m (y k)) x = if i = k then (m : ℂ) * cs m (x k) else 0 :=
  pdC_comp_apply k (hasDerivAt_sn m _) i

lemma pdC_cs (m : ℤ) (k i : Fin 3) (x : R3) :
    pdC i (fun y => cs m (y k)) x = if i = k then -((m : ℂ) * sn m (x k)) else 0 :=
  pdC_comp_apply k (hasDerivAt_cs m _) i

lemma pdC_zero' (i : Fin 3) (x : R3) : pdC i (fun _ => (0 : ℂ)) x = 0 := by
  simp [pdC]

lemma pdC_const_mul {f : R3 → ℂ} {x : R3} (c : ℂ) (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    pdC i (fun y => c * f y) x = c * pdC i f x := by
  rw [pdC_fun_mul (differentiableAt_const c) hf]
  simp [pdC]

lemma pdC_neg {f : R3 → ℂ} {x : R3} (i : Fin 3) :
    pdC i (fun y => -f y) x = -pdC i f x := by
  simp [pdC]

/-- The mixed PEC mode `φ⁽ˡ⁾ₙ = e_l cos(n_l x_l) Π_{i≠l} sin(n_i x_i)`: the kernel of `pecCoeff`. -/
def pecMode (l : Fin 3) (n : Fin 3 → ℤ) : VF := fun x j =>
  if j = l then
    ((∏ i, (if i = l then Real.cos (n i * x i) else Real.sin (n i * x i)) : ℝ) : ℂ)
  else 0

lemma pecMode_zero (n : Fin 3 → ℤ) : pecMode 0 n =
    fun y => ![cs (n 0) (y 0) * sn (n 1) (y 1) * sn (n 2) (y 2), 0, 0] := by
  funext y j; fin_cases j <;> simp [pecMode, Fin.prod_univ_three, sn, cs]

lemma pecMode_one (n : Fin 3 → ℤ) : pecMode 1 n =
    fun y => ![0, sn (n 0) (y 0) * cs (n 1) (y 1) * sn (n 2) (y 2), 0] := by
  funext y j; fin_cases j <;> simp [pecMode, Fin.prod_univ_three, sn, cs]

lemma pecMode_two (n : Fin 3 → ℤ) : pecMode 2 n =
    fun y => ![0, 0, sn (n 0) (y 0) * sn (n 1) (y 1) * cs (n 2) (y 2)] := by
  funext y j; fin_cases j <;> simp [pecMode, Fin.prod_univ_three, sn, cs]

/-- `|n|² = Σ nᵢ²`, complex. -/
def nsqZ (n : Fin 3 → ℤ) : ℂ := ∑ i, ((n i : ℂ)) ^ 2

lemma pdC_const' (c : ℂ) (i : Fin 3) (x : R3) : pdC i (fun _ => c) x = 0 := by
  simp [pdC]

/-- The simp set that differentiates trigonometric products. -/
macro "pec_simp" : tactic => `(tactic| (simp (disch := fun_prop) only [curlG,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pdC_zero', pdC_const',
    pdC_fun_mul, pdC_fun_sub, pdC_neg, pdC_sn, pdC_cs]))

lemma curlG_pecMode_zero (n : Fin 3 → ℤ) : curlG (pecMode 0 n) = fun y =>
    ![0, (n 2 : ℂ) * cs (n 0) (y 0) * sn (n 1) (y 1) * cs (n 2) (y 2),
      -((n 1 : ℂ) * cs (n 0) (y 0) * cs (n 1) (y 1) * sn (n 2) (y 2))] := by
  funext y m
  rw [pecMode_zero]
  fin_cases m <;> pec_simp <;> first | (simp; done) | (simp; ring1) | (simp; ring_nf; simp)

lemma curlG_pecMode_one (n : Fin 3 → ℤ) : curlG (pecMode 1 n) = fun y =>
    ![-((n 2 : ℂ) * sn (n 0) (y 0) * cs (n 1) (y 1) * cs (n 2) (y 2)), 0,
      (n 0 : ℂ) * cs (n 0) (y 0) * cs (n 1) (y 1) * sn (n 2) (y 2)] := by
  funext y m
  rw [pecMode_one]
  fin_cases m <;> pec_simp <;> first | (simp; done) | (simp; ring1)

lemma curlG_pecMode_two (n : Fin 3 → ℤ) : curlG (pecMode 2 n) = fun y =>
    ![(n 1 : ℂ) * sn (n 0) (y 0) * cs (n 1) (y 1) * cs (n 2) (y 2),
      -((n 0 : ℂ) * cs (n 0) (y 0) * sn (n 1) (y 1) * cs (n 2) (y 2)), 0] := by
  funext y m
  rw [pecMode_two]
  fin_cases m <;> pec_simp <;> first | (simp; done) | (simp; ring_nf; simp)

/-- **(B2)** `∇×∇×φ⁽ˡ⁾ₙ = Σ_j (|n|²δ_{jl} − n_j n_l) φ⁽ʲ⁾ₙ`, componentwise. -/
theorem curlG_curlG_pecMode (l : Fin 3) (n : Fin 3 → ℤ) (y : R3) (c : Fin 3) :
    curlG (curlG (pecMode l n)) y c =
      ((if c = l then nsqZ n else 0) - (n c : ℂ) * (n l : ℂ)) * pecMode c n y c := by
  fin_cases l
  · change curlG (curlG (pecMode 0 n)) y c =
      ((if c = 0 then nsqZ n else 0) - (n c : ℂ) * (n 0 : ℂ)) * pecMode c n y c
    rw [curlG_pecMode_zero]
    fin_cases c <;> pec_simp <;> simp [pecMode_zero, pecMode_one, pecMode_two, nsqZ,
      Fin.sum_univ_three] <;> ring
  · change curlG (curlG (pecMode 1 n)) y c =
      ((if c = 1 then nsqZ n else 0) - (n c : ℂ) * (n 1 : ℂ)) * pecMode c n y c
    rw [curlG_pecMode_one]
    fin_cases c <;> pec_simp <;> simp [pecMode_zero, pecMode_one, pecMode_two, nsqZ,
      Fin.sum_univ_three] <;> ring
  · change curlG (curlG (pecMode 2 n)) y c =
      ((if c = 2 then nsqZ n else 0) - (n c : ℂ) * (n 2 : ℂ)) * pecMode c n y c
    rw [curlG_pecMode_two]
    fin_cases c <;> pec_simp <;> simp [pecMode_zero, pecMode_one, pecMode_two, nsqZ,
      Fin.sum_univ_three] <;> ring

/-! ### (B1) and the coefficient identity -/

/-- **(B1)** `ν×φ⁽ˡ⁾ₙ = 0` on every face of `Q`. -/
theorem pecMode_tan_zero (l : Fin 3) (n : Fin 3 → ℤ) {x : R3} (i : Fin 3)
    (hx : x i = 0 ∨ x i = π) (j : Fin 3) (hj : j ≠ i) : pecMode l n x j = 0 := by
  unfold pecMode
  split_ifs with hjl
  · subst hjl
    rw [Complex.ofReal_eq_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [Ne.symm hj, ↓reduceIte]
    rcases hx with h | h
    · simp [h]
    · rw [h]; exact Real.sin_int_mul_pi (n i)
  · rfl

lemma contDiff_sn (m : ℤ) : ContDiff ℝ 2 (sn m) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

lemma contDiff_cs (m : ℤ) : ContDiff ℝ 2 (cs m) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

lemma contDiff_pecMode (l : Fin 3) (n : Fin 3 → ℤ) : ContDiff ℝ 2 (pecMode l n) := by
  have s : ∀ (m : ℤ) (k : Fin 3), ContDiff ℝ 2 (fun y : R3 => sn m (y k)) := fun m k =>
    (contDiff_sn m).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff
  have c : ∀ (m : ℤ) (k : Fin 3), ContDiff ℝ 2 (fun y : R3 => cs m (y k)) := fun m k =>
    (contDiff_cs m).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff
  refine contDiff_pi.mpr fun j => ?_
  fin_cases l
  · change ContDiff ℝ 2 fun x => pecMode 0 n x j
    rw [pecMode_zero]
    fin_cases j
    · exact ((c _ 0).mul (s _ 1)).mul (s _ 2)
    · exact contDiff_const
    · exact contDiff_const
  · change ContDiff ℝ 2 fun x => pecMode 1 n x j
    rw [pecMode_one]
    fin_cases j
    · exact contDiff_const
    · exact ((s _ 0).mul (c _ 1)).mul (s _ 2)
    · exact contDiff_const
  · change ContDiff ℝ 2 fun x => pecMode 2 n x j
    rw [pecMode_two]
    fin_cases j
    · exact contDiff_const
    · exact contDiff_const
    · exact ((s _ 0).mul (s _ 1)).mul (c _ 2)

lemma dotC_pecMode (a : Fin 3 → ℂ) (l : Fin 3) (n : Fin 3 → ℤ) (x : R3) :
    dotC a (pecMode l n x) = a l * pecMode l n x l := by
  unfold dotC
  rw [Finset.sum_eq_single l (fun j _ hj => by simp [pecMode, hj]) (by simp)]

lemma pecCoeff_eq (w : VF) (j : Fin 3) (n : Fin 3 → ℤ) :
    pecCoeff w j n = ((1 / π ^ 3 : ℝ) : ℂ) * ∫ x in cubeQ, w x j * pecMode j n x j := by
  simp only [pecCoeff, pecMode, ↓reduceIte, Complex.ofReal_prod]

lemma integrableOn_cubeQ {f : R3 → ℂ} (hf : ContinuousOn f cubeQc) : IntegrableOn f cubeQ :=
  (hf.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
    cubeQ_subset_cubeQc

/-- **Mode identity.** For `w ∈ C²(Q̄)` with `ν×w = 0` on `∂Q`:
`pecCoeff (∇×∇×w) l n = Σ_j (|n|²δ_{jl} − n_j n_l) pecCoeff w j n`. -/
theorem pecCoeff_curlW_curlW {w : VF} (hw : ContDiffOn ℝ 2 w cubeQc)
    (hwt : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → w x j = 0)
    (l : Fin 3) (n : Fin 3 → ℤ) :
    pecCoeff (curlW (curlW w)) l n =
      ∑ j, ((if j = l then nsqZ n else 0) - (n j : ℂ) * (n l : ℂ)) * pecCoeff w j n := by
  set φ := pecMode l n
  have hφ : ContDiffOn ℝ 2 φ cubeQc := (contDiff_pecMode l n).contDiffOn
  have hφt : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → φ x j = 0 :=
    fun x _ i hx j hj => pecMode_tan_zero l n i hx j hj
  have g := greenK_mode hw hφ hwt hφt
  have cP : ∀ c, ContinuousOn (fun x => pecMode c n x c) cubeQc := fun c =>
    ((continuous_apply c).comp (contDiff_pecMode c n).continuous).continuousOn
  have cW : ∀ c, ContinuousOn (fun x => w x c) cubeQc := fun c =>
    (contDiffOn_comp hw c).continuousOn
  have cCC : ∀ m, ContinuousOn (fun x => curlW (curlW w) x m) cubeQc :=
    continuousOn_curlW_curlW hw
  have cCCφ : ∀ m, ContinuousOn (fun x => curlW (curlW φ) x m) cubeQc :=
    continuousOn_curlW_curlW hφ
  have i1 : IntegrableOn (fun x => dotC (curlW (curlW w) x) (φ x)) cubeQ := by
    simp only [φ, dotC_pecMode]
    exact integrableOn_cubeQ ((cCC l).mul (cP l))
  have i2 : IntegrableOn (fun x => dotC (w x) (curlW (curlW φ) x)) cubeQ := by
    simp only [dotC, Fin.sum_univ_three]
    exact integrableOn_cubeQ ((((cW 0).mul (cCCφ 0)).add ((cW 1).mul (cCCφ 1))).add
      ((cW 2).mul (cCCφ 2)))
  rw [integral_sub i1 i2, sub_eq_zero] at g
  have hmeas : MeasurableSet cubeQ := isOpen_cubeQ.measurableSet
  have e2 : ∀ x ∈ cubeQ, dotC (w x) (curlW (curlW φ) x) =
      ∑ j, ((if j = l then nsqZ n else 0) - (n j : ℂ) * (n l : ℂ)) * (w x j * pecMode j n x j) :=
    fun x hx => by
      rw [curlW_curlW_eq _ hx]
      unfold dotC
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [curlG_curlG_pecMode]; ring
  have iT : ∀ j, IntegrableOn (fun x => w x j * pecMode j n x j) cubeQ := fun j =>
    integrableOn_cubeQ ((cW j).mul (cP j))
  rw [setIntegral_congr_fun hmeas e2, integral_finsetSum _ fun j _ => (iT j).const_mul _] at g
  simp only [integral_const_mul] at g
  rw [pecCoeff_eq, ← setIntegral_congr_fun hmeas (fun x _ => dotC_pecMode _ l n x), g,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pecCoeff_eq]; ring

/-- **Mode identity with `k²`** (`A(n) = |n|²I − nnᵀ − k²I`): for `w ∈ C²(Q̄)` with `ν×w = 0`,
`pecCoeff (∇×∇×w − k²w) l n = Σ_j (|n|²δ_{jl} − n_j n_l − k²δ_{jl}) pecCoeff w j n`. -/
theorem pecCoeff_maxwell {w : VF} (hw : ContDiffOn ℝ 2 w cubeQc)
    (hwt : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → w x j = 0)
    (k : ℝ) (l : Fin 3) (n : Fin 3 → ℤ) :
    pecCoeff (fun x => curlW (curlW w) x - ((k ^ 2 : ℝ) : ℂ) • w x) l n =
      ∑ j, ((if j = l then nsqZ n - ((k ^ 2 : ℝ) : ℂ) else 0) - (n j : ℂ) * (n l : ℂ)) *
        pecCoeff w j n := by
  have cP : ContinuousOn (fun x => pecMode l n x l) cubeQc :=
    ((continuous_apply l).comp (contDiff_pecMode l n).continuous).continuousOn
  have i1 : IntegrableOn (fun x => curlW (curlW w) x l * pecMode l n x l) cubeQ :=
    integrableOn_cubeQ ((continuousOn_curlW_curlW hw l).mul cP)
  have i2 : IntegrableOn (fun x => w x l * pecMode l n x l) cubeQ :=
    integrableOn_cubeQ (((contDiffOn_comp hw l).continuousOn).mul cP)
  have e : pecCoeff (fun x => curlW (curlW w) x - ((k ^ 2 : ℝ) : ℂ) • w x) l n =
      pecCoeff (curlW (curlW w)) l n - ((k ^ 2 : ℝ) : ℂ) * pecCoeff w l n := by
    rw [pecCoeff_eq, pecCoeff_eq, pecCoeff_eq]
    have : (fun x => (curlW (curlW w) x - ((k ^ 2 : ℝ) : ℂ) • w x) l * pecMode l n x l) =
        fun x => curlW (curlW w) x l * pecMode l n x l -
          ((k ^ 2 : ℝ) : ℂ) * (w x l * pecMode l n x l) := by
      funext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, integral_sub i1 (i2.const_mul _), integral_const_mul]
    ring
  rw [e, pecCoeff_curlW_curlW hw hwt, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases l <;> simp <;> ring

end MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
