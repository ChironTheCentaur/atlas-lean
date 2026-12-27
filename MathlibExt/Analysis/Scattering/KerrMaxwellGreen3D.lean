/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
public import MathlibExt.Analysis.Scattering.QuadGradGreen3D

/-!
# Green's identity for `∇×∇×` on the cube (Kerr line, rung R2 part A)

For `u, φ ∈ C²(Q̄; ℂ³)` (bilinear dot product, no conjugate):

`∫_Q (∇×∇×u)·φ − u·(∇×∇×φ) = Σᵢ (∫_{xᵢ=π} − ∫_{xᵢ=0}) gK u φ i`,
`gK u φ = (∇×u)×φ − (∇×φ)×u` (`greenK`).

Proof: `div(A×B) = B·∇×A − A·∇×B` pointwise in `Q` (`div_gKG`, mixed partials commute for `C²`
fields) and the divergence theorem on the box (Mathlib's
`integral_divergence_of_hasFDerivAt_off_countable'`, `ℂ`-valued).

On the face `xᵢ ∈ {0, π}` the flux `gK u φ i` only sees the tangential components `ν×∇×u`,
`ν×φ`, `ν×∇×φ`, `ν×u` (`gK_face`, `crossC_eq_zero`). Hence:
* `greenK_data` (Lemma G_K, data form): two solutions with the same tangential trace give
  `∫_Q (q|u|²u − q′|u′|²u′)·v₀ = −Σ_faces ∫ (ν×∇×(u−u′))·v₀`;
* `norm_greenK_data_le`: its size is at most `√(tanCurlSq (u−u′)) · √(tanSqV v₀)`
  (Cauchy–Schwarz on each face; `tanCurlSq` is R0's data quantity);
* `greenK_mode`: if `ν×w = ν×φ = 0` both boundary terms vanish (used for uniqueness, Part C).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace MathlibExt.Analysis.Scattering.KerrMaxwellStability3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D

/-- Cross product in `ℂ³`. -/
def crossC (a b : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Bilinear dot product in `ℂ³`. -/
def dotC (a b : Fin 3 → ℂ) : ℂ := ∑ i, a i * b i

/-- The Green flux `(∇×u)×φ − (∇×φ)×u` (derivatives within `Q̄`). -/
def gK (u φ : VF) (i : Fin 3) (x : R3) : ℂ :=
  crossC (curlW u x) (φ x) i - crossC (curlW φ x) (u x) i

/-- The same flux with global derivatives. -/
def gKG (u φ : VF) (i : Fin 3) (x : R3) : ℂ :=
  crossC (curlG u x) (φ x) i - crossC (curlG φ x) (u x) i

/-! ### Calculus helpers -/

lemma pdC_fun_mul {f g : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pdC i (fun y => f y * g y) x = pdC i f x * g x + f x * pdC i g x := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [pdC, show (fun y => f y * g y) = f * g from rfl, h.fderiv, pdC, pdC]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma pdC_fun_sub {f g : R3 → ℂ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pdC i (fun y => f y - g y) x = pdC i f x - pdC i g x := by
  rw [pdC, fderiv_fun_sub hf hg, pdC, pdC]; rfl

lemma differentiableAt_pdC {f : R3 → ℂ} {x : R3} (hf : ContDiffAt ℝ 2 f x) (j : Fin 3) :
    DifferentiableAt ℝ (pdC j f) x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  exact (h.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

/-- Mixed partials commute for `C²` fields. -/
lemma pdC_comm {f : R3 → ℂ} {x : R3} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    pdC i (pdC j f) x = pdC j (pdC i f) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have e : ∀ v w : R3, fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v :=
    fun v w => by rw [fderiv_clm_apply hd (differentiableAt_const v)]; simp
  change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1) =
    fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1)
  rw [e, e, hsymm]

lemma contDiffAt_comp {u : VF} {x : R3} (hu : ContDiffAt ℝ 2 u x) (l : Fin 3) :
    ContDiffAt ℝ 2 (fun y => u y l) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) l).contDiff.contDiffAt.comp x hu

/-! ### Pointwise divergence identity -/

lemma gK_eventuallyEq (u φ : VF) (i : Fin 3) {x : R3} (hx : x ∈ cubeQ) :
    gK u φ i =ᶠ[𝓝 x] gKG u φ i :=
  Filter.eventually_of_mem (isOpen_cubeQ.mem_nhds hx) fun y hy => by
    simp only [gK, gKG, curlW_eq_curlG _ hy]

/-- `div((∇×u)×φ − (∇×φ)×u) = (∇×∇×u)·φ − u·(∇×∇×φ)` at points where both are `C²`. -/
theorem div_gKG {u φ : VF} {x : R3} (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x) :
    ∑ i, pdC i (gKG u φ i) x = dotC (curlG (curlG u) x) (φ x) - dotC (u x) (curlG (curlG φ) x) := by
  have hU : ∀ l, ContDiffAt ℝ 2 (fun y => u y l) x := contDiffAt_comp hu
  have hP : ∀ l, ContDiffAt ℝ 2 (fun y => φ y l) x := contDiffAt_comp hφ
  have dU : ∀ l, DifferentiableAt ℝ (fun y => u y l) x := fun l =>
    (hU l).differentiableAt (by norm_num)
  have dP : ∀ l, DifferentiableAt ℝ (fun y => φ y l) x := fun l =>
    (hP l).differentiableAt (by norm_num)
  have dDU : ∀ j l, DifferentiableAt ℝ (pdC j (fun y => u y l)) x := fun j l =>
    differentiableAt_pdC (hU l) j
  have dDP : ∀ j l, DifferentiableAt ℝ (pdC j (fun y => φ y l)) x := fun j l =>
    differentiableAt_pdC (hP l) j
  have cU : ∀ i j l, pdC i (pdC j (fun y => u y l)) x = pdC j (pdC i (fun y => u y l)) x :=
    fun i j l => pdC_comm (hU l) i j
  have cP : ∀ i j l, pdC i (pdC j (fun y => φ y l)) x = pdC j (pdC i (fun y => φ y l)) x :=
    fun i j l => pdC_comm (hP l) i j
  unfold gKG
  simp only [crossC, curlG, Fin.sum_univ_three, dotC, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp (disch := fun_prop) only [pdC_fun_sub, pdC_fun_mul]
  simp only [cU 1 0, cU 2 0, cU 2 1, cP 1 0, cP 2 0, cP 2 1]
  ring

/-! ### Regularity on `Q̄` -/

lemma contDiffOn_comp {n : WithTop ℕ∞} {u : VF} (hu : ContDiffOn ℝ n u cubeQc) (l : Fin 3) :
    ContDiffOn ℝ n (fun y => u y l) cubeQc :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) l).contDiff.comp_contDiffOn hu

lemma contDiffOn_pdWC {n : ℕ} {f : R3 → ℂ} (hf : ContDiffOn ℝ (n + 1) f cubeQc) (i : Fin 3) :
    ContDiffOn ℝ n (pdWC i f) cubeQc :=
  (hf.fderivWithin uniqueDiffOn_cubeQc le_rfl).clm_apply contDiffOn_const

lemma contDiffOn_curlW {n : ℕ} {u : VF} (hu : ContDiffOn ℝ (n + 1) u cubeQc) (m : Fin 3) :
    ContDiffOn ℝ n (fun y => curlW u y m) cubeQc := by
  fin_cases m
  · exact (contDiffOn_pdWC (contDiffOn_comp hu 2) 1).sub (contDiffOn_pdWC (contDiffOn_comp hu 1) 2)
  · exact (contDiffOn_pdWC (contDiffOn_comp hu 0) 2).sub (contDiffOn_pdWC (contDiffOn_comp hu 2) 0)
  · exact (contDiffOn_pdWC (contDiffOn_comp hu 1) 0).sub (contDiffOn_pdWC (contDiffOn_comp hu 0) 1)

lemma continuousOn_curlW_curlW {u : VF} (hu : ContDiffOn ℝ 2 u cubeQc) (m : Fin 3) :
    ContinuousOn (fun y => curlW (curlW u) y m) cubeQc := by
  have h1 : ContDiffOn ℝ 1 (curlW u) cubeQc :=
    contDiffOn_pi.mpr fun l => contDiffOn_curlW (n := 1) hu l
  exact (contDiffOn_curlW (n := 0) (by simpa using h1) m).continuousOn

lemma continuousOn_gK {u φ : VF} (hu : ContDiffOn ℝ 2 u cubeQc) (hφ : ContDiffOn ℝ 2 φ cubeQc)
    (i : Fin 3) : ContinuousOn (gK u φ i) cubeQc := by
  have cu : ∀ m, ContinuousOn (fun y => curlW u y m) cubeQc := fun m =>
    (contDiffOn_curlW (n := 1) hu m).continuousOn
  have cp : ∀ m, ContinuousOn (fun y => curlW φ y m) cubeQc := fun m =>
    (contDiffOn_curlW (n := 1) hφ m).continuousOn
  have uu : ∀ m, ContinuousOn (fun y => u y m) cubeQc := fun m =>
    (contDiffOn_comp hu m).continuousOn
  have pp : ∀ m, ContinuousOn (fun y => φ y m) cubeQc := fun m =>
    (contDiffOn_comp hφ m).continuousOn
  fin_cases i
  · exact (((cu 1).mul (pp 2)).sub ((cu 2).mul (pp 1))).sub
      (((cp 1).mul (uu 2)).sub ((cp 2).mul (uu 1)))
  · exact (((cu 2).mul (pp 0)).sub ((cu 0).mul (pp 2))).sub
      (((cp 2).mul (uu 0)).sub ((cp 0).mul (uu 2)))
  · exact (((cu 0).mul (pp 1)).sub ((cu 1).mul (pp 0))).sub
      (((cp 0).mul (uu 1)).sub ((cp 1).mul (uu 0)))

lemma differentiableAt_gKG {u φ : VF} {x : R3} (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiffAt ℝ 2 φ x)
    (i : Fin 3) : DifferentiableAt ℝ (gKG u φ i) x := by
  have hU : ∀ l, ContDiffAt ℝ 2 (fun y => u y l) x := contDiffAt_comp hu
  have hP : ∀ l, ContDiffAt ℝ 2 (fun y => φ y l) x := contDiffAt_comp hφ
  have dU : ∀ l, DifferentiableAt ℝ (fun y => u y l) x := fun l =>
    (hU l).differentiableAt (by norm_num)
  have dP : ∀ l, DifferentiableAt ℝ (fun y => φ y l) x := fun l =>
    (hP l).differentiableAt (by norm_num)
  have dDU : ∀ j l, DifferentiableAt ℝ (pdC j (fun y => u y l)) x := fun j l =>
    differentiableAt_pdC (hU l) j
  have dDP : ∀ j l, DifferentiableAt ℝ (pdC j (fun y => φ y l)) x := fun j l =>
    differentiableAt_pdC (hP l) j
  unfold gKG
  fin_cases i <;> simp only [crossC, curlG, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> fun_prop

/-! ### Linearity of `curlW` on `Q̄` -/

lemma pdWC_sub {f g : R3 → ℂ} {x : R3} (hf : DifferentiableOn ℝ f cubeQc)
    (hg : DifferentiableOn ℝ g cubeQc) (hx : x ∈ cubeQc) (i : Fin 3) :
    pdWC i (fun y => f y - g y) x = pdWC i f x - pdWC i g x := by
  unfold pdWC
  rw [fderivWithin_fun_sub (uniqueDiffOn_cubeQc x hx) (hf x hx) (hg x hx)]
  rfl

lemma pdWC_congr {f g : R3 → ℂ} {x : R3} (h : EqOn f g cubeQc) (hx : x ∈ cubeQc) (i : Fin 3) :
    pdWC i f x = pdWC i g x := by
  unfold pdWC
  rw [fderivWithin_congr h (h hx)]

lemma curlW_sub {u u' : VF} {x : R3} (hu : DifferentiableOn ℝ u cubeQc)
    (hu' : DifferentiableOn ℝ u' cubeQc) (hx : x ∈ cubeQc) :
    curlW (fun y => u y - u' y) x = curlW u x - curlW u' x := by
  have c : ∀ {v : VF}, DifferentiableOn ℝ v cubeQc →
      ∀ l, DifferentiableOn ℝ (fun y => v y l) cubeQc := fun hv l =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) l).differentiable
      |>.comp_differentiableOn hv
  have e : ∀ i l, pdWC i (fun y => (fun y => u y - u' y) y l) x =
      pdWC i (fun y => u y l) x - pdWC i (fun y => u' y l) x := fun i l =>
    pdWC_sub (c hu l) (c hu' l) hx i
  funext m
  fin_cases m <;> simp only [curlW, e] <;> simp <;> ring

lemma curlW_congr {u u' : VF} {x : R3} (h : EqOn u u' cubeQc) (hx : x ∈ cubeQc) :
    curlW u x = curlW u' x := by
  have e : ∀ i l, pdWC i (fun y => u y l) x = pdWC i (fun y => u' y l) x := fun i l =>
    pdWC_congr (fun y hy => by simp only [h hy]) hx i
  simp only [curlW, e]

lemma differentiableOn_curlW {u : VF} (hu : ContDiffOn ℝ 2 u cubeQc) :
    DifferentiableOn ℝ (curlW u) cubeQc :=
  (contDiffOn_pi.mpr fun l => contDiffOn_curlW (n := 1) hu l).differentiableOn (by norm_num)

lemma curlW_curlW_sub {u u' : VF} {x : R3} (hu : ContDiffOn ℝ 2 u cubeQc)
    (hu' : ContDiffOn ℝ 2 u' cubeQc) (hx : x ∈ cubeQc) :
    curlW (curlW (fun y => u y - u' y)) x = curlW (curlW u) x - curlW (curlW u') x := by
  rw [curlW_congr (u' := fun y => curlW u y - curlW u' y)
    (fun y hy => curlW_sub (hu.differentiableOn (by norm_num))
      (hu'.differentiableOn (by norm_num)) hy) hx]
  exact curlW_sub (differentiableOn_curlW hu) (differentiableOn_curlW hu') hx

/-! ### Green's identity -/

/-- **Green's identity for `∇×∇×` on the cube.** For `u, φ ∈ C²(Q̄; ℂ³)`:
`∫_Q (∇×∇×u)·φ − u·(∇×∇×φ) = Σᵢ (∫_{xᵢ=π} − ∫_{xᵢ=0}) ((∇×u)×φ − (∇×φ)×u)ᵢ`. -/
theorem greenK {u φ : VF} (hu : ContDiffOn ℝ 2 u cubeQc) (hφ : ContDiffOn ℝ 2 φ cubeQc) :
    ∫ x in cubeQ, (dotC (curlW (curlW u) x) (φ x) - dotC (u x) (curlW (curlW φ) x)) =
      ∑ i : Fin 3, ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), gK u φ i (Fin.insertNth i π y)) -
        ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), gK u φ i (Fin.insertNth i 0 y)) := by
  set h : R3 → ℂ := fun x => dotC (curlW (curlW u) x) (φ x) - dotC (u x) (curlW (curlW φ) x)
  set f' : Fin 3 → R3 → R3 →L[ℝ] ℂ := fun i x => fderiv ℝ (gKG u φ i) x
  have hcQ : ∀ x ∈ cubeQ, ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 φ x := fun x hx =>
    ⟨hu.contDiffAt (cubeQc_mem_nhds hx), hφ.contDiffAt (cubeQc_mem_nhds hx)⟩
  have hdiv : ∀ x ∈ cubeQ, ∑ i, f' i x (Pi.single i 1) = h x := by
    intro x hx
    obtain ⟨hux, hφx⟩ := hcQ x hx
    have := div_gKG hux hφx
    simp only [pdC] at this
    simp only [f', this, h, curlW_curlW_eq _ hx]
  have hpi : (Set.pi univ fun i => Ioo ((0 : R3) i) ((fun _ => π : R3) i)) = cubeQ := rfl
  have hcont : ContinuousOn h cubeQc := by
    have cuu := continuousOn_curlW_curlW hu
    have cpp := continuousOn_curlW_curlW hφ
    have uu : ∀ m, ContinuousOn (fun y => u y m) cubeQc := fun m =>
      (contDiffOn_comp hu m).continuousOn
    have pp : ∀ m, ContinuousOn (fun y => φ y m) cubeQc := fun m =>
      (contDiffOn_comp hφ m).continuousOn
    simp only [h, dotC, Fin.sum_univ_three]
    exact ((((cuu 0).mul (pp 0)).add ((cuu 1).mul (pp 1))).add ((cuu 2).mul (pp 2))).sub
      ((((uu 0).mul (cpp 0)).add ((uu 1).mul (cpp 1))).add ((uu 2).mul (cpp 2)))
  have hhint : IntegrableOn h cubeQc :=
    hcont.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hae : cubeQ =ᵐ[volume] Icc (0 : R3) (fun _ => π) := by
    rw [← hpi]; exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hmeas : MeasurableSet cubeQ := isOpen_cubeQ.measurableSet
  have Hi : IntegrableOn (fun x => ∑ i, f' i x (Pi.single i 1)) (Icc (0 : R3) (fun _ => π)) := by
    rw [← integrableOn_congr_set_ae hae]
    exact ((hhint.mono_set cubeQ_subset_cubeQc).congr_fun (fun x hx => (hdiv x hx).symm) hmeas)
  have key := integral_divergence_of_hasFDerivAt_off_countable' (0 : R3)
    (fun _ => π) (fun _ => Real.pi_pos.le) (gK u φ) f' ∅ Set.countable_empty
    (fun i => by rw [← cubeQc_eq_Icc]; exact continuousOn_gK hu hφ i)
    (fun x hx i => by
      rw [Set.sdiff_empty, hpi] at hx
      obtain ⟨hux, hφx⟩ := hcQ x hx
      exact (differentiableAt_gKG hux hφx i).hasFDerivAt.congr_of_eventuallyEq
        (gK_eventuallyEq u φ i hx))
    Hi
  rw [setIntegral_congr_set hae.symm, setIntegral_congr_fun hmeas hdiv] at key
  rw [key]
  rfl

/-! ### The data form (Lemma G_K) -/

/-- `Σ_faces ∫ |ν×f|²`: the squared `L²(∂Q)` norm of the tangential part of `f`. -/
def tanSqV (f : VF) : ℝ :=
  ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖f (Fin.insertNth i 0 y) j‖ ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖f (Fin.insertNth i π y) j‖ ^ 2)

/-- On the face `xᵢ ∈ {0, π}`, if `ν×w = 0` then the `u`-part of the flux drops out. -/
lemma gK_face {w φ : VF} {x : R3} (i : Fin 3) (hw : ∀ j, j ≠ i → w x j = 0) :
    gK w φ i x = crossC (curlW w x) (φ x) i := by
  unfold gK
  fin_cases i
  · simp [crossC, hw 1 (by decide), hw 2 (by decide)]
  · simp [crossC, hw 0 (by decide), hw 2 (by decide)]
  · simp [crossC, hw 0 (by decide), hw 1 (by decide)]

lemma two_mul_le_of_pos {x y t : ℝ} (ht : 0 < t) : 2 * x * y ≤ t * x ^ 2 + y ^ 2 / t := by
  have h : t * x ^ 2 + y ^ 2 / t - 2 * x * y = (t * x - y) ^ 2 / t := by
    field_simp; ring
  have : 0 ≤ (t * x - y) ^ 2 / t := by positivity
  linarith

/-- Pointwise: `2‖(a×b)ᵢ‖ ≤ t Σ_{j≠i} ‖aⱼ‖² + (Σ_{j≠i} ‖bⱼ‖²)/t`. -/
lemma two_norm_crossC_le (a b : Fin 3 → ℂ) (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    2 * ‖crossC a b i‖ ≤
      t * (∑ j ∈ Finset.univ.erase i, ‖a j‖ ^ 2) + (∑ j ∈ Finset.univ.erase i, ‖b j‖ ^ 2) / t := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  have key : ∀ a₁ a₂ b₁ b₂ : ℂ, 2 * ‖a₁ * b₂ - a₂ * b₁‖ ≤
      t * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) + (‖b₁‖ ^ 2 + ‖b₂‖ ^ 2) / t := by
    intro a₁ a₂ b₁ b₂
    have h1 : ‖a₁ * b₂ - a₂ * b₁‖ ≤ ‖a₁‖ * ‖b₂‖ + ‖a₂‖ * ‖b₁‖ :=
      (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
    have h2 := two_mul_le_of_pos (x := ‖a₁‖) (y := ‖b₂‖) ht
    have h3 := two_mul_le_of_pos (x := ‖a₂‖) (y := ‖b₁‖) ht
    have e : (‖b₁‖ ^ 2 + ‖b₂‖ ^ 2) / t = ‖b₂‖ ^ 2 / t + ‖b₁‖ ^ 2 / t := by ring
    rw [e]; nlinarith
  fin_cases i <;> simp only [crossC, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  · have := key (a 1) (a 2) (b 1) (b 2)
    convert this using 2 <;> ring
  · have := key (a 2) (a 0) (b 2) (b 0)
    convert this using 2 <;> ring
  · have := key (a 0) (a 1) (b 0) (b 1)
    convert this using 2 <;> ring

lemma continuous_crossC (i : Fin 3) :
    Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => crossC p.1 p.2 i := by
  fin_cases i <;> simp only [crossC, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> fun_prop

/-- One face: `2‖∫_F (a×b)ᵢ‖ ≤ t Σ_{j≠i} ∫_F ‖aⱼ‖² + (Σ_{j≠i} ∫_F ‖bⱼ‖²)/t`. -/
lemma two_norm_integral_face_le {a b : (Fin 2 → ℝ) → Fin 3 → ℂ}
    (ha : ContinuousOn a (Icc (0 : Fin 2 → ℝ) (fun _ => π)))
    (hb : ContinuousOn b (Icc (0 : Fin 2 → ℝ) (fun _ => π))) (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    2 * ‖∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), crossC (a y) (b y) i‖ ≤
      t * (∑ j ∈ Finset.univ.erase i, ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖a y j‖ ^ 2) +
        (∑ j ∈ Finset.univ.erase i, ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖b y j‖ ^ 2) / t := by
  set F := Icc (0 : Fin 2 → ℝ) (fun _ => π)
  have hK : IsCompact F := isCompact_Icc
  have hab : ContinuousOn (fun y => crossC (a y) (b y) i) F :=
    (continuous_crossC i).comp_continuousOn (ha.prodMk hb)
  have hA : ∀ j, IntegrableOn (fun y => ‖a y j‖ ^ 2) F := fun j =>
    ((((continuous_apply j).comp_continuousOn ha).norm).pow 2).integrableOn_compact hK
  have hB : ∀ j, IntegrableOn (fun y => ‖b y j‖ ^ 2) F := fun j =>
    ((((continuous_apply j).comp_continuousOn hb).norm).pow 2).integrableOn_compact hK
  have hSA : IntegrableOn (fun y => ∑ j ∈ Finset.univ.erase i, ‖a y j‖ ^ 2) F :=
    integrable_finsetSum _ fun j _ => hA j
  have hSB : IntegrableOn (fun y => ∑ j ∈ Finset.univ.erase i, ‖b y j‖ ^ 2) F :=
    integrable_finsetSum _ fun j _ => hB j
  calc 2 * ‖∫ y in F, crossC (a y) (b y) i‖ ≤ 2 * ∫ y in F, ‖crossC (a y) (b y) i‖ := by
        gcongr; exact norm_integral_le_integral_norm _
    _ = ∫ y in F, 2 * ‖crossC (a y) (b y) i‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ y in F, (t * (∑ j ∈ Finset.univ.erase i, ‖a y j‖ ^ 2) +
          (∑ j ∈ Finset.univ.erase i, ‖b y j‖ ^ 2) / t) :=
        setIntegral_mono ((hab.norm.integrableOn_compact hK).const_mul 2)
          ((hSA.const_mul t).add (hSB.div_const t)) fun y => two_norm_crossC_le _ _ i ht
    _ = _ := by
        rw [integral_add (hSA.const_mul t) (hSB.div_const t), integral_const_mul, integral_div,
          integral_finsetSum _ fun j _ => hA j, integral_finsetSum _ fun j _ => hB j]

lemma continuousOn_face {f : VF} (hf : ContinuousOn f cubeQc) (i : Fin 3) {c : ℝ}
    (hc : c ∈ Icc 0 π) :
    ContinuousOn (fun y => f (Fin.insertNth i c y)) (Icc (0 : Fin 2 → ℝ) (fun _ => π)) :=
  hf.comp (Continuous.continuousOn (by fun_prop)) fun y hy => insertNth_mem_cubeQc i hc hy

/-- **Lemma G_K, data form.** If `u, u′` solve the Kerr equation for `q, q′` with the same
tangential trace `ν×u = ν×u′ = ν×v`, and `∇×∇×v₀ = k²v₀` in `Q`, then
`∫_Q (q|u|²u − q′|u′|²u′)·v₀ = −Σ_faces ∫ (ν×∇×(u−u′))·v₀` (bilinear dot, no conjugate). -/
theorem greenK_data {q q' : R3 → ℝ} {k r₀ r₀' : ℝ} {v u u' v₀ : VF}
    (h : IsSmallSolK q k r₀ v u) (h' : IsSmallSolK q' k r₀' v u')
    (hv₀ : ContDiffOn ℝ 2 v₀ cubeQc)
    (hH : ∀ x ∈ cubeQ, curlW (curlW v₀) x = ((k ^ 2 : ℝ) : ℂ) • v₀ x) :
    ∫ x in cubeQ, dotC (((q x * nsq (u x) : ℝ) : ℂ) • u x - ((q' x * nsq (u' x) : ℝ) : ℂ) • u' x)
        (v₀ x) =
      -∑ i : Fin 3,
        ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW (fun x => u x - u' x) (Fin.insertNth i π y))
              (v₀ (Fin.insertNth i π y)) i) -
          ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW (fun x => u x - u' x) (Fin.insertNth i 0 y))
              (v₀ (Fin.insertNth i 0 y)) i) := by
  set w : VF := fun x => u x - u' x
  have hw : ContDiffOn ℝ 2 w cubeQc := h.1.sub h'.1
  have g := greenK hw hv₀
  have hmeas : MeasurableSet cubeQ := isOpen_cubeQ.measurableSet
  have hbulk : ∀ x ∈ cubeQ, dotC (curlW (curlW w) x) (v₀ x) - dotC (w x) (curlW (curlW v₀) x) =
      -dotC (((q x * nsq (u x) : ℝ) : ℂ) • u x - ((q' x * nsq (u' x) : ℝ) : ℂ) • u' x) (v₀ x) := by
    intro x hx
    rw [curlW_curlW_sub h.1 h'.1 (cubeQ_subset_cubeQc hx), hH x hx]
    have e1 : ∀ l, curlW (curlW u) x l =
        ((k ^ 2 : ℝ) : ℂ) * u x l - ((q x * nsq (u x) : ℝ) : ℂ) * u x l := fun l => by
      have := congrFun (h.2.1 x hx) l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      linear_combination this
    have e2 : ∀ l, curlW (curlW u') x l =
        ((k ^ 2 : ℝ) : ℂ) * u' x l - ((q' x * nsq (u' x) : ℝ) : ℂ) * u' x l := fun l => by
      have := congrFun (h'.2.1 x hx) l
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      linear_combination this
    simp only [dotC, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e1, e2, w]
    ring
  rw [setIntegral_congr_fun hmeas hbulk, integral_neg] at g
  rw [← neg_eq_iff_eq_neg.mpr g.symm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hface : ∀ c : ℝ, c ∈ Icc 0 π → (c = 0 ∨ c = π) →
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), gK w v₀ i (Fin.insertNth i c y) =
        ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
          crossC (curlW w (Fin.insertNth i c y)) (v₀ (Fin.insertNth i c y)) i := by
    intro c hc hc'
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => gK_face i fun j hj => ?_
    have hx := insertNth_mem_cubeQc i hc hy
    have hxi : (Fin.insertNth i c y : R3) i = 0 ∨ (Fin.insertNth i c y : R3) i = π := by
      simpa using hc'
    change u _ j - u' _ j = 0
    rw [h.2.2.1 _ hx i hxi j hj, h'.2.2.1 _ hx i hxi j hj, sub_self]
  rw [hface π ⟨Real.pi_pos.le, le_rfl⟩ (Or.inr rfl), hface 0 ⟨le_rfl, Real.pi_pos.le⟩ (Or.inl rfl)]

lemma mul_add_sum_two {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, (2 * f i + 2 * g i) = 2 * ∑ i ∈ s, (f i + g i) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

lemma tanCurlSq_nonneg (f : VF) : 0 ≤ tanCurlSq f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg
    (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)
    (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)

lemma tanSqV_nonneg (f : VF) : 0 ≤ tanSqV f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg
    (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)
    (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)

/-- **Lemma G_K, bound.**
`|∫_Q (q|u|²u − q′|u′|²u′)·v₀| ≤ ‖ν×∇×(u−u′)‖_{L²(∂Q)} ‖ν×v₀‖_{L²(∂Q)}`. -/
theorem norm_greenK_data_le {q q' : R3 → ℝ} {k r₀ r₀' : ℝ} {v u u' v₀ : VF}
    (h : IsSmallSolK q k r₀ v u) (h' : IsSmallSolK q' k r₀' v u')
    (hv₀ : ContDiffOn ℝ 2 v₀ cubeQc)
    (hH : ∀ x ∈ cubeQ, curlW (curlW v₀) x = ((k ^ 2 : ℝ) : ℂ) • v₀ x) :
    ‖∫ x in cubeQ, dotC (((q x * nsq (u x) : ℝ) : ℂ) • u x - ((q' x * nsq (u' x) : ℝ) : ℂ) • u' x)
        (v₀ x)‖ ≤ √(tanCurlSq (fun x => u x - u' x)) * √(tanSqV v₀) := by
  rw [greenK_data h h' hv₀ hH, norm_neg]
  set w : VF := fun x => u x - u' x
  have hcw : ContinuousOn (curlW w) cubeQc := (differentiableOn_curlW (h.1.sub h'.1)).continuousOn
  have hcv : ContinuousOn v₀ cubeQc := hv₀.continuousOn
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have hπ : π ∈ Icc 0 π := ⟨Real.pi_pos.le, le_rfl⟩
  refine le_sqrt_mul_sqrt_of_forall (tanCurlSq_nonneg w) (tanSqV_nonneg v₀) fun t ht => ?_
  have hf := fun i c (hc : c ∈ Icc 0 π) =>
    two_norm_integral_face_le (continuousOn_face hcw i hc) (continuousOn_face hcv i hc) i ht
  calc 2 * ‖∑ i : Fin 3, ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW w (Fin.insertNth i π y)) (v₀ (Fin.insertNth i π y)) i) -
          ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW w (Fin.insertNth i 0 y)) (v₀ (Fin.insertNth i 0 y)) i)‖
      ≤ ∑ i : Fin 3, (2 * ‖∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW w (Fin.insertNth i π y)) (v₀ (Fin.insertNth i π y)) i‖ +
          2 * ‖∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
            crossC (curlW w (Fin.insertNth i 0 y)) (v₀ (Fin.insertNth i 0 y)) i‖) := by
        have := (norm_sum_le Finset.univ _).trans
          (Finset.sum_le_sum fun (i : Fin 3) _ => norm_sub_le
            (∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
              crossC (curlW w (Fin.insertNth i π y)) (v₀ (Fin.insertNth i π y)) i)
            (∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
              crossC (curlW w (Fin.insertNth i 0 y)) (v₀ (Fin.insertNth i 0 y)) i))
        rw [mul_add_sum_two]
        linarith
    _ ≤ ∑ i : Fin 3, ((t * (∑ j ∈ Finset.univ.erase i, ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
              ‖curlW w (Fin.insertNth i π y) j‖ ^ 2) +
            (∑ j ∈ Finset.univ.erase i, ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
              ‖v₀ (Fin.insertNth i π y) j‖ ^ 2) / t) +
          (t * (∑ j ∈ Finset.univ.erase i, ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
              ‖curlW w (Fin.insertNth i 0 y) j‖ ^ 2) +
            (∑ j ∈ Finset.univ.erase i, ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π),
              ‖v₀ (Fin.insertNth i 0 y) j‖ ^ 2) / t)) :=
        Finset.sum_le_sum fun i _ => add_le_add (hf i π hπ) (hf i 0 h0)
    _ = t * tanCurlSq w + tanSqV v₀ / t := by
        simp only [tanCurlSq, tanSqV, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Data fields `v₀ ∈ 𝓗` (`IsMaxData k v₀`) are admissible test fields in Lemma G_K. -/
theorem norm_greenK_data_le_of_maxData {q q' : R3 → ℝ} {k r₀ r₀' : ℝ} {v u u' v₀ : VF}
    (h : IsSmallSolK q k r₀ v u) (h' : IsSmallSolK q' k r₀' v u') (hv₀ : IsMaxData k v₀) :
    ‖∫ x in cubeQ, dotC (((q x * nsq (u x) : ℝ) : ℂ) • u x - ((q' x * nsq (u' x) : ℝ) : ℂ) • u' x)
        (v₀ x)‖ ≤ √(tanCurlSq (fun x => u x - u' x)) * √(tanSqV v₀) :=
  norm_greenK_data_le h h' (hv₀.1.contDiffOn.of_le (by norm_num)) fun x hx => by
    rw [curlW_curlW_eq v₀ hx, hv₀.2 x]

lemma crossC_eq_zero {a b : Fin 3 → ℂ} (i : Fin 3) (hb : ∀ j, j ≠ i → b j = 0) :
    crossC a b i = 0 := by
  fin_cases i
  · simp [crossC, hb 1 (by decide), hb 2 (by decide)]
  · simp [crossC, hb 0 (by decide), hb 2 (by decide)]
  · simp [crossC, hb 0 (by decide), hb 1 (by decide)]

/-- **Lemma G_K, mode form** (used in Part C). If `ν×w = 0` and `ν×φ = 0` on `∂Q`, both boundary
terms vanish: `∫_Q (∇×∇×w)·φ − w·(∇×∇×φ) = 0`. -/
theorem greenK_mode {w φ : VF} (hw : ContDiffOn ℝ 2 w cubeQc) (hφ : ContDiffOn ℝ 2 φ cubeQc)
    (hwt : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → w x j = 0)
    (hφt : ∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → φ x j = 0) :
    ∫ x in cubeQ, (dotC (curlW (curlW w) x) (φ x) - dotC (w x) (curlW (curlW φ) x)) = 0 := by
  rw [greenK hw hφ]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : ∀ c : ℝ, c ∈ Icc 0 π → (c = 0 ∨ c = π) →
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), gK w φ i (Fin.insertNth i c y) = 0 := by
    intro c hc hc'
    rw [← integral_zero (Fin 2 → ℝ) ℂ]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    have hx := insertNth_mem_cubeQc i hc hy
    have hxi : (Fin.insertNth i c y : R3) i = 0 ∨ (Fin.insertNth i c y : R3) i = π := by
      simpa using hc'
    simp only [gK, crossC_eq_zero i (hφt _ hx i hxi), crossC_eq_zero i (hwt _ hx i hxi), sub_zero]
  rw [hz π ⟨Real.pi_pos.le, le_rfl⟩ (Or.inr rfl), hz 0 ⟨le_rfl, Real.pi_pos.le⟩ (Or.inl rfl),
    sub_zero]

end MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
