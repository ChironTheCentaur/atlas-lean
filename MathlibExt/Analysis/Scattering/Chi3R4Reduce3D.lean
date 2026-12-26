/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.Chi3R4Export

/-!
# χ⁽³⁾ R4 glue: the normalized core of Lemma T₂ and the reduction to it

`lemmaT2CoreStmt` is Lemma T₂ at wave number 1 for `ξ = s e₃`, `s ≥ 0`, with the plane-wave
conditions in algebraic form (`IsAdm1`). `reduceStmt : lemmaT2CoreStmt → lemmaT2Stmt` is the
rotation and scaling step. Statements frozen in `chi3/r4/Chi3R4Reduce_STMT.lean` (sha 497a9dd2).
-/

@[expose] public section

open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D

namespace MathlibExt.Analysis.Scattering.Chi3R4

/-- Admissible plane wave at wave number 1, algebraic form. -/
def IsAdm1 (ζ p : Fin 3 → ℂ) : Prop := ∑ i, ζ i ^ 2 = 1 ∧ ∑ i, p i * ζ i = 0

/-- **Lemma T₂, normalized core.** Wave number 1, `ξ = s e₃` with `s ≥ 0`. -/
def lemmaT2CoreStmt : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ n : ℕ, ∃ ζa ζb ζc ζ0 pa pb pc p0 : Fin n → Fin 3 → ℂ,
    (∀ r, IsAdm1 (ζa r) (pa r) ∧ IsAdm1 (ζb r) (pb r) ∧ IsAdm1 (ζc r) (pc r) ∧
      IsAdm1 (ζ0 r) (p0 r)) ∧
    (∀ r, freqK (ζa r) (ζb r) (ζc r) (ζ0 r) = ![0, 0, -((s : ℝ) : ℂ)]) ∧
    (∀ r, nsq (pa r) = 1 ∧ nsq (pb r) = 1 ∧ nsq (pc r) = 1 ∧ nsq (p0 r) = 1) ∧
    (∀ r, nsq (ζa r) ≤ (s + 2) ^ 2 ∧ nsq (ζb r) ≤ (s + 2) ^ 2 ∧
      nsq (ζc r) ≤ (s + 2) ^ 2 ∧ nsq (ζ0 r) ≤ (s + 2) ^ 2) ∧
    ∀ X : CTens4, IsSymJL X → ∀ B : ℝ, (∀ r, ‖symT X (pa r) (pb r) (pc r) (p0 r)‖ ≤ B) →
      Real.sqrt (frobSq X) ≤ KT * B

/-- The reduction VTTmaH proves, as a `Prop` so this file compiles without a proof. -/
def reduceStmt : Prop := lemmaT2CoreStmt → lemmaT2Stmt

end MathlibExt.Analysis.Scattering.Chi3R4

/-! ## The reduction `lemmaT2_of_core` (rotation and scaling)

Given `k > 0` and `ξ`, take a real orthonormal frame `e` with `ξ = |ξ| e₀` and the frame
`f = (e₁, e₂, e₀)`, which sends the core's axis `e₃` to `ξ/|ξ|`. Every core wave `ζ` becomes
`f(kζ)`, every polarization `p` becomes `f p`, and a tensor `X` is tested through its frame
components `pull4 f X`, which have the same Frobenius norm and the same `(j,l)` symmetry. -/

namespace MathlibExt.Analysis.Scattering.Chi3R4

/-- The frame `(e₁, e₂, e₀)`: the core's axis `e₃` goes to `e₀`. -/
def frameR (e : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := ![e 1, e 2, e 0]

lemma isFrame_frameR {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) : IsFrame (frameR e) := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [frameR, he 0 0, he 0 1, he 0 2, he 1 0, he 1 1, he 1 2, he 2 0, he 2 1, he 2 2]

/-- The columns of a frame are orthonormal too. -/
lemma colOrtho {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (i j : Fin 3) :
    ∑ a, e a i * e a j = if i = j then 1 else 0 := by
  have h1 : (Matrix.of e) * Matrix.transpose (Matrix.of e) = 1 := by
    ext a b
    simp [Matrix.mul_apply, he a b, Matrix.one_apply]
  have h2 : Matrix.transpose (Matrix.of e) * Matrix.of e = 1 := mul_eq_one_comm.1 h1
  have h3 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) h2
  simpa [Matrix.mul_apply, Matrix.one_apply] using h3

lemma isFrame_transpose {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) : IsFrame (fun i a => e a i) :=
  fun i j => colOrtho he i j

lemma sum_norm_sq_pull {f : Fin 3 → Fin 3 → ℝ} (hf : IsFrame f) (z : Fin 3 → ℂ) :
    ∑ a, ‖∑ i, z i * (f a i : ℂ)‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
  have h := nsq_toStd (isFrame_transpose hf) z
  simp only [nsq, toStd] at h
  exact h

/-! ### The four-linear form and the slot pulls -/

/-- The plain four-linear form `Σ X_ijkl u_i v_j w_k y_l`. -/
def qF (X : CTens4) (u v w y : Fin 3 → ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, X i j k l * u i * v j * w k * y l

lemma symT_eq_qF (X : CTens4) (pa pb pc p0 : Fin 3 → ℂ) :
    symT X pa pb pc p0 = qF X p0 pa (conjV pb) pc + qF X p0 pc (conjV pb) pa := by
  simp only [symT, qF, conjV, Fin.sum_univ_three]
  ring

/-- Frame components in slot 1. -/
def pl1 (f : Fin 3 → Fin 3 → ℝ) (X : CTens4) : CTens4 :=
  fun a j k l => ∑ i, X i j k l * (f a i : ℂ)

/-- Frame components in slot 2. -/
def pl2 (f : Fin 3 → Fin 3 → ℝ) (X : CTens4) : CTens4 :=
  fun i b k l => ∑ j, X i j k l * (f b j : ℂ)

/-- Frame components in slot 3. -/
def pl3 (f : Fin 3 → Fin 3 → ℝ) (X : CTens4) : CTens4 :=
  fun i j c l => ∑ k, X i j k l * (f c k : ℂ)

/-- Frame components in slot 4. -/
def pl4 (f : Fin 3 → Fin 3 → ℝ) (X : CTens4) : CTens4 :=
  fun i j k d => ∑ l, X i j k l * (f d l : ℂ)

/-- All frame components `Σ X_ijkl f_ai f_bj f_ck f_dl`. -/
def pull4 (f : Fin 3 → Fin 3 → ℝ) (X : CTens4) : CTens4 := pl4 f (pl3 f (pl2 f (pl1 f X)))

lemma qF_toStd1 (f : Fin 3 → Fin 3 → ℝ) (X : CTens4) (u v w y : Fin 3 → ℂ) :
    qF X (toStd f u) v w y = qF (pl1 f X) u v w y := by
  simp only [qF, pl1, toStd, Fin.sum_univ_three]
  ring

lemma qF_toStd2 (f : Fin 3 → Fin 3 → ℝ) (X : CTens4) (u v w y : Fin 3 → ℂ) :
    qF X u (toStd f v) w y = qF (pl2 f X) u v w y := by
  simp only [qF, pl2, toStd, Fin.sum_univ_three]
  ring

lemma qF_toStd3 (f : Fin 3 → Fin 3 → ℝ) (X : CTens4) (u v w y : Fin 3 → ℂ) :
    qF X u v (toStd f w) y = qF (pl3 f X) u v w y := by
  simp only [qF, pl3, toStd, Fin.sum_univ_three]
  ring

lemma qF_toStd4 (f : Fin 3 → Fin 3 → ℝ) (X : CTens4) (u v w y : Fin 3 → ℂ) :
    qF X u v w (toStd f y) = qF (pl4 f X) u v w y := by
  simp only [qF, pl4, toStd, Fin.sum_univ_three]
  ring

lemma qF_toStd (f : Fin 3 → Fin 3 → ℝ) (X : CTens4) (u v w y : Fin 3 → ℂ) :
    qF X (toStd f u) (toStd f v) (toStd f w) (toStd f y) = qF (pull4 f X) u v w y := by
  rw [qF_toStd1, qF_toStd2, qF_toStd3, qF_toStd4, pull4]

/-- The symbol of rotated polarizations is the symbol of the frame components. -/
lemma symT_toStd (f : Fin 3 → Fin 3 → ℝ) (X : CTens4) (pa pb pc p0 : Fin 3 → ℂ) :
    symT X (toStd f pa) (toStd f pb) (toStd f pc) (toStd f p0) = symT (pull4 f X) pa pb pc p0 := by
  rw [symT_eq_qF, symT_eq_qF, conjV_toStd, qF_toStd, qF_toStd]

lemma pull4_apply (f : Fin 3 → Fin 3 → ℝ) (X : CTens4) (a b c d : Fin 3) :
    pull4 f X a b c d = ∑ i, ∑ j, ∑ k, ∑ l,
      X i j k l * (f a i : ℂ) * (f b j : ℂ) * (f c k : ℂ) * (f d l : ℂ) := by
  simp only [pull4, pl1, pl2, pl3, pl4, Fin.sum_univ_three]
  ring

lemma isSymJL_pull4 (f : Fin 3 → Fin 3 → ℝ) {X : CTens4} (hX : IsSymJL X) :
    IsSymJL (pull4 f X) := by
  intro a b c d
  rw [pull4_apply, pull4_apply]
  have h : ∑ i, ∑ j, ∑ k, ∑ l,
      X i j k l * (f a i : ℂ) * (f b j : ℂ) * (f c k : ℂ) * (f d l : ℂ) =
      ∑ i, ∑ j, ∑ k, ∑ l,
      X i l k j * (f a i : ℂ) * (f b j : ℂ) * (f c k : ℂ) * (f d l : ℂ) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hX i j k l]
  rw [h]
  simp only [Fin.sum_univ_three]
  ring

/-! ### Frobenius invariance -/

lemma reord1 (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ a, ∑ j, ∑ k, ∑ l, F a j k l = ∑ j, ∑ k, ∑ l, ∑ a, F a j k l := by
  simp only [Fin.sum_univ_three]
  ring

lemma reord2 (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ b, ∑ k, ∑ l, F i b k l = ∑ i, ∑ k, ∑ l, ∑ b, F i b k l := by
  simp only [Fin.sum_univ_three]
  ring

lemma reord3 (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, ∑ c, ∑ l, F i j c l = ∑ i, ∑ j, ∑ l, ∑ c, F i j c l := by
  simp only [Fin.sum_univ_three]
  ring

lemma frobSq_pl1 {f : Fin 3 → Fin 3 → ℝ} (hf : IsFrame f) (X : CTens4) :
    frobSq (pl1 f X) = frobSq X := by
  unfold frobSq
  calc ∑ a, ∑ j, ∑ k, ∑ l, ‖pl1 f X a j k l‖ ^ 2
      = ∑ j, ∑ k, ∑ l, ∑ a, ‖pl1 f X a j k l‖ ^ 2 := reord1 fun a j k l => ‖pl1 f X a j k l‖ ^ 2
    _ = ∑ j, ∑ k, ∑ l, ∑ i, ‖X i j k l‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun l _ => sum_norm_sq_pull hf fun i => X i j k l
    _ = ∑ i, ∑ j, ∑ k, ∑ l, ‖X i j k l‖ ^ 2 := (reord1 fun i j k l => ‖X i j k l‖ ^ 2).symm

lemma frobSq_pl2 {f : Fin 3 → Fin 3 → ℝ} (hf : IsFrame f) (X : CTens4) :
    frobSq (pl2 f X) = frobSq X := by
  unfold frobSq
  calc ∑ i, ∑ b, ∑ k, ∑ l, ‖pl2 f X i b k l‖ ^ 2
      = ∑ i, ∑ k, ∑ l, ∑ b, ‖pl2 f X i b k l‖ ^ 2 := reord2 fun i b k l => ‖pl2 f X i b k l‖ ^ 2
    _ = ∑ i, ∑ k, ∑ l, ∑ j, ‖X i j k l‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun l _ => sum_norm_sq_pull hf fun j => X i j k l
    _ = ∑ i, ∑ j, ∑ k, ∑ l, ‖X i j k l‖ ^ 2 := (reord2 fun i j k l => ‖X i j k l‖ ^ 2).symm

lemma frobSq_pl3 {f : Fin 3 → Fin 3 → ℝ} (hf : IsFrame f) (X : CTens4) :
    frobSq (pl3 f X) = frobSq X := by
  unfold frobSq
  calc ∑ i, ∑ j, ∑ c, ∑ l, ‖pl3 f X i j c l‖ ^ 2
      = ∑ i, ∑ j, ∑ l, ∑ c, ‖pl3 f X i j c l‖ ^ 2 := reord3 fun i j c l => ‖pl3 f X i j c l‖ ^ 2
    _ = ∑ i, ∑ j, ∑ l, ∑ k, ‖X i j k l‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => sum_norm_sq_pull hf fun k => X i j k l
    _ = ∑ i, ∑ j, ∑ k, ∑ l, ‖X i j k l‖ ^ 2 := (reord3 fun i j k l => ‖X i j k l‖ ^ 2).symm

lemma frobSq_pl4 {f : Fin 3 → Fin 3 → ℝ} (hf : IsFrame f) (X : CTens4) :
    frobSq (pl4 f X) = frobSq X := by
  unfold frobSq
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => sum_norm_sq_pull hf fun l => X i j k l

lemma frobSq_pull4 {f : Fin 3 → Fin 3 → ℝ} (hf : IsFrame f) (X : CTens4) :
    frobSq (pull4 f X) = frobSq X := by
  rw [pull4, frobSq_pl4 hf, frobSq_pl3 hf, frobSq_pl2 hf, frobSq_pl1 hf]

/-! ### Waves -/

/-- The rotated and scaled wave `f(kζ)`. -/
def waveR (f : Fin 3 → Fin 3 → ℝ) (k : ℝ) (ζ : Fin 3 → ℂ) : Fin 3 → ℂ :=
  toStd f fun a => (k : ℂ) * ζ a

lemma isMaxData_waveR {f : Fin 3 → Fin 3 → ℝ} (hf : IsFrame f) (k : ℝ) {ζ p : Fin 3 → ℂ}
    (h : IsAdm1 ζ p) : IsMaxData k (planeWave (waveR f k ζ) (toStd f p)) := by
  refine isMaxData_planeWave ?_ ?_
  · rw [waveR, sum_sq_toStd hf]
    have : ∑ a, ((k : ℂ) * ζ a) ^ 2 = (k : ℂ) ^ 2 * ∑ a, ζ a ^ 2 := by
      simp only [mul_pow, Finset.mul_sum]
    rw [this, h.1]
    push_cast; ring
  · rw [waveR, sum_mul_toStd hf]
    have : ∑ a, p a * ((k : ℂ) * ζ a) = (k : ℂ) * ∑ a, p a * ζ a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, h.2, mul_zero]

lemma nsq_smul (k : ℝ) (z : Fin 3 → ℂ) : nsq (fun a => (k : ℂ) * z a) = k ^ 2 * nsq z := by
  simp only [nsq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

lemma nsq_waveR {f : Fin 3 → Fin 3 → ℝ} (hf : IsFrame f) (k : ℝ) (ζ : Fin 3 → ℂ) :
    nsq (waveR f k ζ) = k ^ 2 * nsq ζ := by
  rw [waveR, nsq_toStd hf, nsq_smul]

lemma freqK_waveR (f : Fin 3 → Fin 3 → ℝ) (k : ℝ) (a b c d : Fin 3 → ℂ) :
    freqK (waveR f k a) (waveR f k b) (waveR f k c) (waveR f k d) =
      toStd f fun i => (k : ℂ) * freqK a b c d i := by
  rw [waveR, waveR, waveR, waveR, freqK_toStd]
  congr 1
  funext i
  simp only [freqK, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-! ### The reduction -/

/-- **Rotation and scaling**: the normalized core of Lemma T₂ gives Lemma T₂. -/
theorem lemmaT2_of_core : reduceStmt := by
  intro hcore k hk ξ
  obtain ⟨e, he, hξ⟩ := exists_frame' ξ
  have hf : IsFrame (frameR e) := isFrame_frameR he
  have hr : 0 ≤ QuadGradForward3D.eNorm ξ := Real.sqrt_nonneg _
  obtain ⟨n, ζa, ζb, ζc, ζ0, pa, pb, pc, p0, hadm, hfreq, hnp, hnz, hB⟩ :=
    hcore (QuadGradForward3D.eNorm ξ / k) (div_nonneg hr hk.le)
  refine ⟨n, fun q => waveR (frameR e) k (ζa q), fun q => waveR (frameR e) k (ζb q),
    fun q => waveR (frameR e) k (ζc q), fun q => waveR (frameR e) k (ζ0 q),
    fun q => toStd (frameR e) (pa q), fun q => toStd (frameR e) (pb q),
    fun q => toStd (frameR e) (pc q), fun q => toStd (frameR e) (p0 q), ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨h1, h2, h3, h4⟩ := hadm q
    exact ⟨isMaxData_waveR hf k h1, isMaxData_waveR hf k h2, isMaxData_waveR hf k h3,
      isMaxData_waveR hf k h4⟩
  · intro q i
    rw [freqK_waveR, hfreq q]
    have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    simp only [toStd, Fin.sum_univ_three, frameR, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, zero_add]
    rw [hξ i]
    push_cast
    field_simp
  · intro q
    obtain ⟨h1, h2, h3, h4⟩ := hnp q
    exact ⟨(nsq_toStd hf _).trans h1, (nsq_toStd hf _).trans h2, (nsq_toStd hf _).trans h3,
      (nsq_toStd hf _).trans h4⟩
  · have key : ∀ ζ : Fin 3 → ℂ, nsq ζ ≤ (QuadGradForward3D.eNorm ξ / k + 2) ^ 2 →
        nsq (waveR (frameR e) k ζ) ≤ (QuadGradForward3D.eNorm ξ + 2 * k) ^ 2 := by
      intro ζ hζ
      rw [nsq_waveR hf]
      have e1 : (QuadGradForward3D.eNorm ξ + 2 * k) ^ 2 =
          k ^ 2 * (QuadGradForward3D.eNorm ξ / k + 2) ^ 2 := by
        field_simp
      rw [e1]
      exact mul_le_mul_of_nonneg_left hζ (sq_nonneg k)
    intro q
    obtain ⟨h1, h2, h3, h4⟩ := hnz q
    exact ⟨key _ h1, key _ h2, key _ h3, key _ h4⟩
  · intro X hX B hXB
    rw [← frobSq_pull4 hf X]
    refine hB (pull4 (frameR e) X) (isSymJL_pull4 _ hX) B fun q => ?_
    rw [← symT_toStd]
    exact hXB q

end MathlibExt.Analysis.Scattering.Chi3R4
