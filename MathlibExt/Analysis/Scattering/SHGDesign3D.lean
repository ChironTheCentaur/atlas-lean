/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SHGDesignBound3D
public import MathlibExt.Analysis.Scattering.SHGMaxwellPolar3D
public import MathlibExt.Analysis.Scattering.KerrMaxwellPlane3D

/-!
# SHG plane-wave design, rung R4c: Lemma S₂ at every frequency and every wave number

Plan: `diffraction-tomography/shg/LEAN_PLAN.md`, rung R4, and `PAPER_STEP.md` §4–§5.1.

For every `k > 0` and every `ξ ∈ ℝ³`, `lemmaS2` gives 32 triples of complex plane waves
`p e^{iζ·x}`, `p′ e^{iζ′·x}` (`ζ·ζ = ζ′·ζ′ = k²`) and `q e^{iη·x}` (`η·η = 4k²`), all transverse,
with `ζ + ζ′ + η = −ξ`, bounded polarizations and `|ζ|², |ζ′|² ≤ 2(|ξ|/2 + k)² + k²`, such
that every tensor `χ` symmetric in its last two indices has
`‖χ̂_{ijl}(ξ)‖ ≤ 27·KD·max_{m,r} |JS χ (triple m r)|`.

Construction (design units `k₀² = 9/8`, then scaled by `κ = k/k₀`, which leaves the
polarizations, hence the pairing, unchanged):
* `u = uOf (|ξ|/κ) ∈ (0,1]` solves `3(1 − u)² = 4σu`;
* `ζ = (it, −3/4, h)`, `ζ′ = (−it, −3/4, h)`, `η = (0, 3/2, −3/2)` with `t = 3(1−u²)/(8u)`,
  `h = 3(1+u²)/(8u)`, so `ζ + ζ′ + η = σ e₃`;
* the 4 rotations by `90°` about `e₃` and the 8 polarization triples of R4a;
* a real frame sending `e₃` to `−ξ/|ξ|`.
The bound is R4b's `norm_le_of_pairing`, applied to the frame components of `χ̂(ξ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace MathlibExt.Analysis.Scattering.SHGDesign3D

open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.SHGMaxwellStability3D
open MathlibExt.Analysis.Scattering.SHGDesignCore3D
open MathlibExt.Analysis.Scattering.SHGDesignBound3D

/-! ### The design parameter -/

/-- `u(σ) = a − √(a² − 1)`, `a = 1 + 2σ/3`: the root in `(0,1]` of `3(1 − u)² = 4σu`. -/
def uOf (σ : ℝ) : ℝ := 1 + 2 * σ / 3 - √((1 + 2 * σ / 3) ^ 2 - 1)

lemma uOf_spec {σ : ℝ} (hσ : 0 ≤ σ) :
    0 < uOf σ ∧ uOf σ ≤ 1 ∧ 3 * (1 - uOf σ) ^ 2 = 4 * σ * uOf σ := by
  set a := 1 + 2 * σ / 3 with ha
  have ha1 : 1 ≤ a := by linarith
  have hd : 0 ≤ a ^ 2 - 1 := by nlinarith
  have hr0 : 0 ≤ √(a ^ 2 - 1) := Real.sqrt_nonneg _
  have hr2 : √(a ^ 2 - 1) ^ 2 = a ^ 2 - 1 := Real.sq_sqrt hd
  have hu : uOf σ = a - √(a ^ 2 - 1) := rfl
  rw [hu]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hσa : σ = 3 * (a - 1) / 2 := by rw [ha]; ring
    rw [hσa]
    linear_combination 3 * hr2

/-- `t = 3(1 − u²)/(8u)`. -/
def tD (u : ℝ) : ℝ := 3 * (1 - u ^ 2) / (8 * u)

/-- `h = 3(1 + u²)/(8u)`. -/
def hD (u : ℝ) : ℝ := 3 * (1 + u ^ 2) / (8 * u)

lemma hD_sq_sub {u : ℝ} (hu : u ≠ 0) : hD u ^ 2 - tD u ^ 2 = 9 / 16 := by
  unfold hD tD; field_simp; ring

lemma two_u_hD {u : ℝ} (hu : u ≠ 0) : 2 * u * hD u = 3 / 4 * (u ^ 2 + 1) := by
  unfold hD; field_simp; ring

lemma tD_hD {u : ℝ} (hu : u ≠ 0) : (u ^ 2 + 1) * tD u + (u ^ 2 - 1) * hD u = 0 := by
  unfold hD tD; field_simp; ring

/-- The design waves (frame coordinates, `k₀² = 9/8`). -/
def zD (u : ℝ) : Fin 3 → ℂ := ![Complex.I * (tD u : ℂ), -3 / 4, (hD u : ℂ)]

def zD' (u : ℝ) : Fin 3 → ℂ := ![-(Complex.I * (tD u : ℂ)), -3 / 4, (hD u : ℂ)]

def eD : Fin 3 → ℂ := ![0, 3 / 2, -3 / 2]

/-- Rotation by `m · 90°` about `e₃`. -/
def rotV (m : Fin 4) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![![v 0, v 1, v 2], ![-v 1, v 0, v 2], ![-v 0, -v 1, v 2], ![v 1, -v 0, v 2]] m

lemma dot_rotV (m : Fin 4) (a b : Fin 3 → ℂ) :
    ∑ i, rotV m a i * rotV m b i = ∑ i, a i * b i := by
  fin_cases m <;> simp [rotV, Fin.sum_univ_three] <;> ring

lemma nsq_rotV (m : Fin 4) (v : Fin 3 → ℂ) : nsq (rotV m v) = nsq v := by
  fin_cases m <;> simp [nsq, rotV, Fin.sum_univ_three, norm_neg] <;> ring

lemma qV_rot (u : ℂ) (m : Fin 4) (r : Fin 8) : qV u m r = rotV m (qV u 0 r) := by
  fin_cases m <;> fin_cases r <;> funext i <;> fin_cases i <;> simp [qV, rotV]

lemma pV_rot (J u : ℂ) (m : Fin 4) (r : Fin 8) : pV J u m r = rotV m (pV J u 0 r) := by
  fin_cases m <;> fin_cases r <;> funext i <;> fin_cases i <;> simp [pV, rotV] <;> ring

lemma ppV_rot (J u : ℂ) (m : Fin 4) (r : Fin 8) : ppV J u m r = rotV m (ppV J u 0 r) := by
  fin_cases m <;> fin_cases r <;> funext i <;> fin_cases i <;> simp [ppV, rotV] <;> ring

/-! ### Exact relations of the design -/

lemma sq_zD {u : ℝ} (hu : u ≠ 0) : ∑ i, zD u i ^ 2 = 9 / 8 := by
  have hc : ((hD u : ℝ) : ℂ) ^ 2 - (tD u : ℂ) ^ 2 = 9 / 16 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) (hD_sq_sub hu)
    push_cast at this
    exact this
  simp only [zD, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (tD u : ℂ) ^ 2 * Complex.I_sq + hc

lemma sq_zD' {u : ℝ} (hu : u ≠ 0) : ∑ i, zD' u i ^ 2 = 9 / 8 := by
  have hc : ((hD u : ℝ) : ℂ) ^ 2 - (tD u : ℂ) ^ 2 = 9 / 16 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) (hD_sq_sub hu)
    push_cast at this
    exact this
  simp only [zD', Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (tD u : ℂ) ^ 2 * Complex.I_sq + hc

lemma sq_eD : ∑ i, eD i ^ 2 = 9 / 2 := by
  simp [eD, Fin.sum_univ_three]; norm_num

set_option linter.flexible false in
lemma pV_zD {u : ℝ} (hu : u ≠ 0) (r : Fin 8) :
    ∑ i, pV Complex.I u 0 r i * zD u i = 0 := by
  have h1 : (2 : ℂ) * u * (hD u : ℂ) = 3 / 4 * ((u : ℂ) ^ 2 + 1) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) (two_u_hD hu)
    push_cast at this
    exact this
  have h2 : ((u : ℂ) ^ 2 + 1) * (tD u : ℂ) + ((u : ℂ) ^ 2 - 1) * (hD u : ℂ) = 0 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) (tD_hD hu)
    push_cast at this
    exact this
  fin_cases r <;>
    simp [pV, zD, Fin.sum_univ_three] <;>
    first | linear_combination h1 | linear_combination Complex.I * h2

set_option linter.flexible false in
lemma ppV_zD' {u : ℝ} (hu : u ≠ 0) (r : Fin 8) :
    ∑ i, ppV Complex.I u 0 r i * zD' u i = 0 := by
  have h1 : (2 : ℂ) * u * (hD u : ℂ) = 3 / 4 * ((u : ℂ) ^ 2 + 1) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) (two_u_hD hu)
    push_cast at this
    exact this
  have h2 : ((u : ℂ) ^ 2 + 1) * (tD u : ℂ) + ((u : ℂ) ^ 2 - 1) * (hD u : ℂ) = 0 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) (tD_hD hu)
    push_cast at this
    exact this
  fin_cases r <;>
    simp [ppV, zD', Fin.sum_univ_three] <;>
    first | linear_combination h1 | linear_combination -Complex.I * h2

lemma qV_eD (u : ℂ) (r : Fin 8) : ∑ i, qV u 0 r i * eD i = 0 := by
  fin_cases r <;> simp [qV, eD, Fin.sum_univ_three] <;> norm_num

set_option linter.unusedTactic false in
lemma freq_design (m : Fin 4) (u : ℝ) (a : Fin 3) :
    rotV m (zD u) a + rotV m (zD' u) a + rotV m eD a =
      ![0, 0, ((2 * hD u - 3 / 2 : ℝ) : ℂ)] a := by
  fin_cases m <;> fin_cases a <;> simp [rotV, zD, zD', eD] <;> push_cast <;> ring

/-! ### Sizes -/

lemma nsq_smulR (κ : ℝ) (v : Fin 3 → ℂ) : nsq (fun a => (κ : ℂ) * v a) = κ ^ 2 * nsq v := by
  simp only [nsq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

lemma nsq_zD (u : ℝ) : nsq (zD u) = tD u ^ 2 + 9 / 16 + hD u ^ 2 := by
  simp only [nsq, zD, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  norm_num

lemma nsq_zD' (u : ℝ) : nsq (zD' u) = tD u ^ 2 + 9 / 16 + hD u ^ 2 := by
  simp only [nsq, zD', Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_neg]
  norm_num

lemma nsq_eD : nsq eD = 9 / 2 := by
  simp only [nsq, eD, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_zero]
  norm_num

lemma norm_u2p1 (u : ℝ) : ‖(u : ℂ) ^ 2 + 1‖ = u ^ 2 + 1 := by
  rw [show (u : ℂ) ^ 2 + 1 = ((u ^ 2 + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

lemma norm_2u {u : ℝ} (h0 : 0 ≤ u) : ‖2 * (u : ℂ)‖ = 2 * u := by
  rw [show 2 * (u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

lemma norm_Iu2 (u : ℝ) : ‖Complex.I * (u : ℂ) ^ 2 - Complex.I‖ = |u ^ 2 - 1| := by
  rw [show Complex.I * (u : ℂ) ^ 2 - Complex.I = Complex.I * ((u ^ 2 - 1 : ℝ) : ℂ) by
    push_cast; ring, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma norm_Iu2' (u : ℝ) : ‖-Complex.I * (u : ℂ) ^ 2 + Complex.I‖ = |u ^ 2 - 1| := by
  rw [show -Complex.I * (u : ℂ) ^ 2 + Complex.I = -(Complex.I * ((u ^ 2 - 1 : ℝ) : ℂ)) by
    push_cast; ring, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

lemma norm_Iu2'' (u : ℝ) : ‖-(Complex.I * (u : ℂ) ^ 2) + Complex.I‖ = |u ^ 2 - 1| := by
  rw [show -(Complex.I * (u : ℂ) ^ 2) + Complex.I = -(Complex.I * ((u ^ 2 - 1 : ℝ) : ℂ)) by
    push_cast; ring, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

lemma nsq_pV {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (m : Fin 4) (r : Fin 8) :
    nsq (pV Complex.I u m r) ≤ 8 := by
  rw [pV_rot, nsq_rotV]
  have ha : |u ^ 2 - 1| ^ 2 = (u ^ 2 - 1) ^ 2 := sq_abs _
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu4 : u ^ 4 ≤ 1 := by nlinarith
  fin_cases r <;>
    simp [nsq, pV, Fin.sum_univ_three, norm_u2p1, abs_of_nonneg h0, norm_Iu2] <;>
    nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]

lemma nsq_ppV {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (m : Fin 4) (r : Fin 8) :
    nsq (ppV Complex.I u m r) ≤ 8 := by
  rw [ppV_rot, nsq_rotV]
  have ha : |u ^ 2 - 1| ^ 2 = (u ^ 2 - 1) ^ 2 := sq_abs _
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu4 : u ^ 4 ≤ 1 := by nlinarith
  fin_cases r <;>
    simp [nsq, ppV, Fin.sum_univ_three, norm_u2p1, abs_of_nonneg h0, norm_Iu2''] <;>
    nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]

lemma nsq_qV (u : ℂ) (m : Fin 4) (r : Fin 8) : nsq (qV u m r) ≤ 2 := by
  rw [qV_rot, nsq_rotV]
  fin_cases r <;> simp [nsq, qV, Fin.sum_univ_three] <;> norm_num

/-! ### The frame -/

/-- The frame `(e₁, e₂, −e₀)`, sending the design axis `e₃` to `−ξ/|ξ|`. -/
def frameS (e : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := ![e 1, e 2, -e 0]

lemma isFrame_frameS {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) : IsFrame (frameS e) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [frameS, he 0 0, he 0 1, he 0 2, he 1 0, he 1 1, he 1 2, he 2 0, he 2 1, he 2 2,
      Finset.sum_neg_distrib]

lemma col_ortho {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (i j : Fin 3) :
    ∑ a, e a i * e a j = if i = j then 1 else 0 := by
  have h1 : (Matrix.of e) * Matrix.transpose (Matrix.of e) = 1 := by
    ext a b
    simp [Matrix.mul_apply, he a b, Matrix.one_apply]
  have h2 : Matrix.transpose (Matrix.of e) * Matrix.of e = 1 := mul_eq_one_comm.1 h1
  have h3 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) h2
  simpa [Matrix.mul_apply, Matrix.one_apply] using h3

lemma abs_frame_le {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (a i : Fin 3) : |e a i| ≤ 1 := by
  have h1 : e a i ^ 2 ≤ ∑ j, e a j ^ 2 :=
    Finset.single_le_sum (f := fun j => e a j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ j, e a j ^ 2 = 1 := by simpa [sq] using he a a
  rw [h2] at h1
  exact (sq_le_one_iff_abs_le_one _).1 h1

/-- Frame components `T^e_{abc} = Σ T_{ijl} e_{ai} e_{bj} e_{cl}`. -/
def pull (e : Fin 3 → Fin 3 → ℝ) (T : Fin 3 → Fin 3 → Fin 3 → ℂ) (a b c : Fin 3) : ℂ :=
  ∑ i, ∑ j, ∑ l, T i j l * (e a i : ℂ) * (e b j : ℂ) * (e c l : ℂ)

lemma sum_toStd_pull (e : Fin 3 → Fin 3 → ℝ) (T : Fin 3 → Fin 3 → Fin 3 → ℂ)
    (q p p' : Fin 3 → ℂ) :
    ∑ i, ∑ j, ∑ l, T i j l * toStd e q i * toStd e p j * toStd e p' l =
      ∑ a, ∑ b, ∑ c, pull e T a b c * q a * p b * p' c := by
  simp only [toStd, pull, Fin.sum_univ_three]
  ring

lemma unpull {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (T : Fin 3 → Fin 3 → Fin 3 → ℂ)
    (i j l : Fin 3) :
    T i j l = ∑ a, ∑ b, ∑ c, pull e T a b c * (e a i : ℂ) * (e b j : ℂ) * (e c l : ℂ) := by
  have hc : ∀ i' i : Fin 3, ∑ a, ((e a i' : ℝ) : ℂ) * (e a i : ℂ) = if i' = i then 1 else 0 := by
    intro i' i
    have := congrArg (fun r : ℝ => (r : ℂ)) (col_ortho he i' i)
    push_cast at this
    rw [this]; split_ifs <;> simp
  have key : ∑ a, ∑ b, ∑ c, pull e T a b c * (e a i : ℂ) * (e b j : ℂ) * (e c l : ℂ) =
      ∑ i', ∑ j', ∑ l', T i' j' l' * (∑ a, (e a i' : ℂ) * (e a i : ℂ)) *
        (∑ b, (e b j' : ℂ) * (e b j : ℂ)) * (∑ c, (e c l' : ℂ) * (e c l : ℂ)) := by
    simp only [pull, Fin.sum_univ_three]
    ring
  rw [key]
  simp only [hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma pull_symm (e : Fin 3 → Fin 3 → ℝ) {T : Fin 3 → Fin 3 → Fin 3 → ℂ}
    (hT : ∀ i j l, T i j l = T i l j) (a b c : Fin 3) : pull e T a b c = pull e T a c b := by
  simp only [pull, Fin.sum_univ_three]
  rw [hT 0 1 0, hT 0 2 0, hT 0 2 1, hT 1 1 0, hT 1 2 0, hT 1 2 1, hT 2 1 0, hT 2 2 0, hT 2 2 1]
  ring

lemma norm_le_of_pull {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (T : Fin 3 → Fin 3 → Fin 3 → ℂ)
    {B : ℝ} (hB : ∀ a b c, ‖pull e T a b c‖ ≤ B) (i j l : Fin 3) : ‖T i j l‖ ≤ 27 * B := by
  have hb : ∀ a b c, ‖pull e T a b c * (e a i : ℂ) * (e b j : ℂ) * (e c l : ℂ)‖ ≤ B := by
    intro a b c
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := abs_frame_le he a i
    have h2 := abs_frame_le he b j
    have h3 := abs_frame_le he c l
    have hp := norm_nonneg (pull e T a b c)
    calc ‖pull e T a b c‖ * |e a i| * |e b j| * |e c l| ≤ ‖pull e T a b c‖ * 1 * 1 * 1 := by
          gcongr
      _ ≤ B := by simpa using hB a b c
  rw [unpull he T i j l]
  calc ‖∑ a, ∑ b, ∑ c, pull e T a b c * (e a i : ℂ) * (e b j : ℂ) * (e c l : ℂ)‖
      ≤ ∑ a, ∑ b, ∑ c, ‖pull e T a b c * (e a i : ℂ) * (e b j : ℂ) * (e c l : ℂ)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun b _ => norm_sum_le _ _))
    _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, ∑ _c : Fin 3, B :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => hb a b c
    _ = 27 * B := by simp; ring

/-! ### Plane waves and the data functional -/

/-- The Fourier coefficient `∫_Q χ_{ijl} e^{−iξ·x}`. -/
def fourS (χ : Tens) (ξ : R3) (i j l : Fin 3) : ℂ :=
  ∫ x in cubeQ, (χ i j l x : ℂ) * Complex.exp (-(Complex.I * ∑ n, (ξ n : ℂ) * (x n : ℂ)))

lemma fourS_symm {χ : Tens} (hχ : ∀ i j l x, χ i j l x = χ i l j x) (ξ : R3) (i j l : Fin 3) :
    fourS χ ξ i j l = fourS χ ξ i l j := by
  unfold fourS
  congr 1
  funext x
  rw [hχ i j l x]

/-- **(4.1) for SHG.** For plane waves with real total frequency `−ξ`,
`JS χ = Σ χ̂_{ijl}(ξ) q_i p_j p′_l`. -/
theorem JS_planeWave {χ : Tens} (hχ : ∀ i j l, Continuous (χ i j l)) {ζ ζ' η p p' q : Fin 3 → ℂ}
    {ξ : R3} (hf : ∀ n, ζ n + ζ' n + η n = -(ξ n : ℂ)) :
    JS χ (planeWave ζ p) (planeWave ζ' p') (planeWave η q) =
      ∑ i, ∑ j, ∑ l, fourS χ ξ i j l * q i * p j * p' l := by
  set E : R3 → ℂ := fun x => Complex.exp (-(Complex.I * ∑ n, (ξ n : ℂ) * (x n : ℂ))) with hE
  have hexp : ∀ x,
      Complex.exp (pwL ζ x) * Complex.exp (pwL ζ' x) * Complex.exp (pwL η x) = E x := by
    intro x
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [pwL_apply, Fin.sum_univ_three]
    linear_combination Complex.I * (x 0 : ℂ) * hf 0 + Complex.I * (x 1 : ℂ) * hf 1 +
      Complex.I * (x 2 : ℂ) * hf 2
  have hpt : ∀ x, dotC (tAct χ x (planeWave ζ p x) (planeWave ζ' p' x)) (planeWave η q x) =
      ∑ i, ∑ j, ∑ l, (q i * p j * p' l) * ((χ i j l x : ℂ) * E x) := by
    intro x
    rw [← hexp x]
    simp only [dotC, tAct, planeWave, Fin.sum_univ_three]
    ring
  have hint : ∀ i j l, Integrable (fun x => (q i * p j * p' l) * ((χ i j l x : ℂ) * E x))
      (volume.restrict cubeQ) := by
    intro i j l
    refine KerrMaxwellStability3D.integrableOn_cubeQ (Continuous.continuousOn ?_)
    refine continuous_const.mul ((Complex.continuous_ofReal.comp (hχ i j l)).mul ?_)
    simp only [hE]
    fun_prop
  unfold JS
  simp only [hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun l _ => hint i j l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint i j l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => hint i j l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]
  unfold fourS
  ring

/-! ### Lemma S₂ -/

/-- `κ = k/k₀ = 2√2 k/3`. -/
def kappaS (k : ℝ) : ℝ := 2 * √2 * k / 3

lemma kappaS_sq (k : ℝ) : kappaS k ^ 2 = 8 * k ^ 2 / 9 := by
  unfold kappaS
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

lemma kappaS_pos {k : ℝ} (hk : 0 < k) : 0 < kappaS k := by unfold kappaS; positivity

lemma kappaS_le {k : ℝ} (hk : 0 < k) : 3 / 4 * kappaS k ≤ k := by
  have h2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  unfold kappaS
  nlinarith

/-- The constant of Lemma S₂. -/
def KS : ℝ := 27 * KD

/-- **Lemma S₂ (Lean form), every `k > 0`, every `ξ`.** -/
theorem lemmaS2 {k : ℝ} (hk : 0 < k) (ξ : R3) :
    ∃ Z Z' H P P' Q : Fin 4 → Fin 8 → Fin 3 → ℂ,
      (∀ m r, IsMaxData k (planeWave (Z m r) (P m r)) ∧
        IsMaxData k (planeWave (Z' m r) (P' m r)) ∧
        IsMaxData (2 * k) (planeWave (H m r) (Q m r)) ∧
        (∀ n, Z m r n + Z' m r n + H m r n = -(ξ n : ℂ)) ∧
        nsq (P m r) ≤ 8 ∧ nsq (P' m r) ≤ 8 ∧ nsq (Q m r) ≤ 2 ∧
        nsq (Z m r) ≤ 2 * (QuadGradForward3D.eNorm ξ / 2 + k) ^ 2 + k ^ 2 ∧
        nsq (Z' m r) ≤ 2 * (QuadGradForward3D.eNorm ξ / 2 + k) ^ 2 + k ^ 2 ∧
        nsq (H m r) = 4 * k ^ 2) ∧
      ∀ χ : Tens, (∀ i j l, Continuous (χ i j l)) → (∀ i j l x, χ i j l x = χ i l j x) →
      ∀ Mx : ℝ, (∀ m r, ‖JS χ (planeWave (Z m r) (P m r)) (planeWave (Z' m r) (P' m r))
          (planeWave (H m r) (Q m r))‖ ≤ Mx) →
      ∀ i j l, ‖fourS χ ξ i j l‖ ≤ KS * Mx := by
  obtain ⟨e0, he0, hξ⟩ := exists_frame' ξ
  set e := frameS e0 with he_def
  have he : IsFrame e := isFrame_frameS he0
  set κ := kappaS k with hκ
  have hκ0 : 0 < κ := kappaS_pos hk
  have hκ2 : κ ^ 2 = 8 * k ^ 2 / 9 := kappaS_sq k
  have hκk : 3 / 4 * κ ≤ k := kappaS_le hk
  set σ := QuadGradForward3D.eNorm ξ / κ with hσ
  have hE0 : 0 ≤ QuadGradForward3D.eNorm ξ := Real.sqrt_nonneg _
  have hσ0 : 0 ≤ σ := div_nonneg hE0 hκ0.le
  have hκσ : κ * σ = QuadGradForward3D.eNorm ξ := by rw [hσ]; field_simp
  obtain ⟨hu0, hu1, hus⟩ := uOf_spec hσ0
  set u := uOf σ with hu_def
  have hun : u ≠ 0 := hu0.ne'
  have h2h : 2 * hD u - 3 / 2 = σ := by
    unfold hD; field_simp; nlinarith [hus]
  have htD : tD u = σ / 2 + 3 * (1 - u) / 4 := by
    unfold tD; field_simp; nlinarith [hus]
  have ht0 : 0 ≤ tD u := by
    unfold tD; apply div_nonneg <;> nlinarith
  have hhh : hD u ^ 2 = tD u ^ 2 + 9 / 16 := by linarith [hD_sq_sub hun]
  -- the waves
  let Z : Fin 4 → Fin 8 → Fin 3 → ℂ := fun m _ => toStd e (fun a => (κ : ℂ) * rotV m (zD u) a)
  let Z' : Fin 4 → Fin 8 → Fin 3 → ℂ := fun m _ => toStd e (fun a => (κ : ℂ) * rotV m (zD' u) a)
  let H : Fin 4 → Fin 8 → Fin 3 → ℂ := fun m _ => toStd e (fun a => (κ : ℂ) * rotV m eD a)
  let P : Fin 4 → Fin 8 → Fin 3 → ℂ := fun m r => toStd e (pV Complex.I u m r)
  let P' : Fin 4 → Fin 8 → Fin 3 → ℂ := fun m r => toStd e (ppV Complex.I u m r)
  let Q : Fin 4 → Fin 8 → Fin 3 → ℂ := fun m r => toStd e (qV u m r)
  have hsqS : ∀ (m : Fin 4) (v : Fin 3 → ℂ),
      ∑ i, toStd e (fun a => (κ : ℂ) * rotV m v a) i ^ 2 = (κ : ℂ) ^ 2 * ∑ i, v i ^ 2 := by
    intro m v
    rw [sum_sq_toStd he]
    have := dot_rotV m v v
    simp only [← sq] at this
    simp only [mul_pow, ← Finset.mul_sum, this]
  have hdotS : ∀ (m : Fin 4) (p v : Fin 3 → ℂ), ∑ i, p i * v i = 0 →
      ∑ i, toStd e (rotV m p) i * toStd e (fun a => (κ : ℂ) * rotV m v a) i = 0 := by
    intro m p v h
    rw [sum_mul_toStd he]
    have := dot_rotV m p v
    simp only [mul_left_comm _ (κ : ℂ), ← Finset.mul_sum, this, h, mul_zero]
  have hnsqS : ∀ (m : Fin 4) (v : Fin 3 → ℂ),
      nsq (toStd e (fun a => (κ : ℂ) * rotV m v a)) = κ ^ 2 * nsq v := by
    intro m v
    rw [nsq_toStd he, nsq_smulR, nsq_rotV]
  have hZb : κ ^ 2 * (tD u ^ 2 + 9 / 16 + hD u ^ 2) ≤
      2 * (QuadGradForward3D.eNorm ξ / 2 + k) ^ 2 + k ^ 2 := by
    have hkt : κ * tD u ≤ QuadGradForward3D.eNorm ξ / 2 + k := by
      rw [htD]
      nlinarith
    have hkt0 : 0 ≤ κ * tD u := mul_nonneg hκ0.le ht0
    have : κ ^ 2 * (tD u ^ 2 + 9 / 16 + hD u ^ 2) = 2 * (κ * tD u) ^ 2 + k ^ 2 := by
      rw [hhh]; nlinarith [hκ2]
    rw [this]
    nlinarith
  have hfreq : ∀ (m : Fin 4) (r : Fin 8) (n : Fin 3),
      Z m r n + Z' m r n + H m r n = -(ξ n : ℂ) := by
    intro m r n
    change toStd e (fun a => (κ : ℂ) * rotV m (zD u) a) n +
      toStd e (fun a => (κ : ℂ) * rotV m (zD' u) a) n +
      toStd e (fun a => (κ : ℂ) * rotV m eD a) n = -(ξ n : ℂ)
    have hfd := freq_design m u
    simp only [toStd, Fin.sum_univ_three] at hfd ⊢
    have h0' := hfd 0
    have h1' := hfd 1
    have h2' := hfd 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0' h1' h2'
    rw [h2h] at h2'
    have hx : (ξ n : ℂ) = ((κ * σ : ℝ) : ℂ) * (e0 0 n : ℂ) := by rw [hκσ, hξ n]; push_cast; ring
    rw [hx]
    simp only [he_def, frameS, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.neg_apply]
    push_cast
    linear_combination (κ : ℂ) * (e0 1 n : ℂ) * h0' + (κ : ℂ) * (e0 2 n : ℂ) * h1' -
      (κ : ℂ) * (e0 0 n : ℂ) * h2'
  refine ⟨Z, Z', H, P, P', Q, fun m r => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine isMaxData_planeWave ?_ ?_
    · change ∑ i, toStd e (fun a => (κ : ℂ) * rotV m (zD u) a) i ^ 2 = _
      rw [hsqS, sq_zD hun]
      have : ((κ ^ 2 : ℝ) : ℂ) = ((8 * k ^ 2 / 9 : ℝ) : ℂ) := by rw [hκ2]
      push_cast at this ⊢
      rw [this]; ring
    · change ∑ i, toStd e (pV Complex.I u m r) i *
        toStd e (fun a => (κ : ℂ) * rotV m (zD u) a) i = 0
      rw [pV_rot]
      exact hdotS m _ _ (pV_zD hun r)
  · refine isMaxData_planeWave ?_ ?_
    · change ∑ i, toStd e (fun a => (κ : ℂ) * rotV m (zD' u) a) i ^ 2 = _
      rw [hsqS, sq_zD' hun]
      have : ((κ ^ 2 : ℝ) : ℂ) = ((8 * k ^ 2 / 9 : ℝ) : ℂ) := by rw [hκ2]
      push_cast at this ⊢
      rw [this]; ring
    · change ∑ i, toStd e (ppV Complex.I u m r) i *
        toStd e (fun a => (κ : ℂ) * rotV m (zD' u) a) i = 0
      rw [ppV_rot]
      exact hdotS m _ _ (ppV_zD' hun r)
  · refine isMaxData_planeWave ?_ ?_
    · change ∑ i, toStd e (fun a => (κ : ℂ) * rotV m eD a) i ^ 2 = _
      rw [hsqS, sq_eD]
      have : ((κ ^ 2 : ℝ) : ℂ) = ((8 * k ^ 2 / 9 : ℝ) : ℂ) := by rw [hκ2]
      push_cast at this ⊢
      rw [this]; ring
    · change ∑ i, toStd e (qV (u : ℂ) m r) i * toStd e (fun a => (κ : ℂ) * rotV m eD a) i = 0
      rw [qV_rot]
      exact hdotS m _ _ (qV_eD _ r)
  · exact hfreq m r
  · change nsq (toStd e (pV Complex.I u m r)) ≤ 8
    rw [nsq_toStd he]; exact nsq_pV hu0.le hu1 m r
  · change nsq (toStd e (ppV Complex.I u m r)) ≤ 8
    rw [nsq_toStd he]; exact nsq_ppV hu0.le hu1 m r
  · change nsq (toStd e (qV (u : ℂ) m r)) ≤ 2
    rw [nsq_toStd he]; exact nsq_qV _ m r
  · change nsq (toStd e (fun a => (κ : ℂ) * rotV m (zD u) a)) ≤ _
    rw [hnsqS, nsq_zD]; exact hZb
  · change nsq (toStd e (fun a => (κ : ℂ) * rotV m (zD' u) a)) ≤ _
    rw [hnsqS, nsq_zD']; exact hZb
  · change nsq (toStd e (fun a => (κ : ℂ) * rotV m eD a)) = _
    rw [hnsqS, nsq_eD, hκ2]; ring
  · intro χ hχ hsym Mx hJS i j l
    have hT : ∀ i j l, pull e (fourS χ ξ) i j l = pull e (fourS χ ξ) i l j :=
      fun a b c => pull_symm e (fourS_symm hsym ξ) a b c
    have hP : ∀ m r, ‖pairing Complex.I u m r (pull e (fourS χ ξ))‖ ≤ Mx := by
      intro m r
      have h := JS_planeWave (p := P m r) (p' := P' m r) (q := Q m r) hχ (hfreq m r)
      rw [sum_toStd_pull] at h
      have hpair : pairing Complex.I u m r (pull e (fourS χ ξ)) =
          ∑ a, ∑ b, ∑ c, pull e (fourS χ ξ) a b c * qV u m r a * pV Complex.I u m r b *
            ppV Complex.I u m r c := rfl
      rw [hpair, ← h]
      exact hJS m r
    have hB : ∀ a b c, ‖pull e (fourS χ ξ) a b c‖ ≤ KD * Mx :=
      fun a b c => norm_le_of_pairing hu0.le hu1 _ hT hP a b c
    have := norm_le_of_pull he (fourS χ ξ) hB i j l
    unfold KS
    linarith

end MathlibExt.Analysis.Scattering.SHGDesign3D

