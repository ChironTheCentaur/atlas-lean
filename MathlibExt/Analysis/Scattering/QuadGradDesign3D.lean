/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradExp3D

/-!
# The seven-triple design (`PAPER_STEP.md` §5)

In frame coordinates (`e₀ = ξ/ρ, e₁, e₂`), seven admissible triples of null vectors with
`ζ₀ + ζ₁ + ζ₂ = −iρe₀` determine `c = q̂(ξ)` and all six entries of the symmetric `S = Â(ξ)` from
the seven numbers `m_k = ζ₁ᵀSζ₂ + c`, with `|S_ab| ≤ 8μ/ρ`, `|c| ≤ μ` when `|m_k| ≤ μ`.
-/

@[expose] public section

noncomputable section

open Complex

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

/-- Bilinear form `uᵀ S v`. -/
def bil (S : Fin 3 → Fin 3 → ℂ) (u v : Fin 3 → ℂ) : ℂ := ∑ i, ∑ j, u i * S i j * v j

/-- `β(ρ, K) = ρ(ρ − 2i) / (2(K + iρ))`. -/
def betaK (ρ K : ℝ) : ℂ := ρ * (ρ - 2 * I) / (2 * (K + I * ρ))

/-- The second-slot directions `w(n) = e₀ + i n` and their partners (frame coordinates). -/
def wA : Fin 7 → Fin 3 → ℂ :=
  ![0, ![1, I, 0], ![1, 0, I], ![1, I, 0], ![1, -I, 0], ![1, I, 0], ![1, 0, I]]

def wB : Fin 7 → Fin 3 → ℂ :=
  ![0, ![1, -I, 0], ![1, 0, -I], ![1, 0, I], ![1, 0, -I], ![1, 0, -I], ![1, -I, 0]]

/-- `K_k = w(φ_k) · w(ψ_k)`. -/
def Kk : Fin 7 → ℝ := ![0, 2, 2, 1, 1, 1, 1]

/-- The triples `(ζ₀, ζ₁, ζ₂)` in frame coordinates. -/
def z1 (k : Fin 7) : Fin 3 → ℂ := wA k

def z2 (ρ : ℝ) (k : Fin 7) : Fin 3 → ℂ :=
  if k = 0 then ![-I * ρ / 2, ρ / 2, 0] else betaK ρ (Kk k) • wB k

def z0 (ρ : ℝ) (k : Fin 7) : Fin 3 → ℂ := ![-I * ρ, 0, 0] - z1 k - z2 ρ k

lemma z_sum (ρ : ℝ) (k : Fin 7) : z0 ρ k + z1 k + z2 ρ k = ![-I * ρ, 0, 0] := by
  simp only [z0]; abel

lemma two_add_I_ne (ρ K : ℝ) (hρ : 0 < ρ) : (K : ℂ) + I * ρ ≠ 0 := by
  intro h
  have : ((K : ℂ) + I * ρ).im = 0 := by rw [h]; rfl
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add] at this
  exact hρ.ne' this

lemma isNull_z1 (k : Fin 7) : IsNull (z1 k) := by
  fin_cases k <;> simp [IsNull, z1, wA, Fin.sum_univ_three]

lemma isNull_z2 (ρ : ℝ) (k : Fin 7) : IsNull (z2 ρ k) := by
  fin_cases k <;> simp [IsNull, z2, wB, Fin.sum_univ_three] <;> ring_nf <;> simp [I_sq]

lemma betaK_mul {ρ K : ℝ} (hρ : 0 < ρ) :
    2 * betaK ρ K * (K + I * ρ) = ρ * (ρ - 2 * I) := by
  have := two_add_I_ne ρ K hρ
  have h' : (K : ℂ) + ρ * I ≠ 0 := by rw [mul_comm]; exact this
  rw [betaK]; field_simp

lemma null_base_sub {ρ K : ℝ} (w w' : Fin 3 → ℂ) (β : ℂ) (hw : IsNull w) (hw' : IsNull w')
    (hK : ∑ i, w i * w' i = K) (h0 : w 0 = 1) (h0' : w' 0 = 1)
    (hβ : 2 * β * (K + I * ρ) = ρ * (ρ - 2 * I)) : IsNull (![-I * ρ, 0, 0] - w - β • w') := by
  simp only [IsNull, Fin.sum_univ_three] at hw hw' hK ⊢
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h0, h0'] at hw hw' hK ⊢
  linear_combination hw + β ^ 2 * hw' + 2 * β * hK + hβ + (ρ : ℂ) ^ 2 * I_sq

lemma wA_props (k : Fin 7) (hk : k ≠ 0) : IsNull (wA k) ∧ IsNull (wB k) ∧
    ∑ i, wA k i * wB k i = Kk k ∧ wA k 0 = 1 ∧ wB k 0 = 1 := by
  fin_cases k <;> simp_all [IsNull, wA, wB, Kk, Fin.sum_univ_three] <;> norm_num

lemma isNull_z0 {ρ : ℝ} (hρ : 0 < ρ) (k : Fin 7) : IsNull (z0 ρ k) := by
  by_cases hk : k = 0
  · subst hk
    simp only [IsNull, z0, z1, z2, wA, Fin.sum_univ_three]
    simp
    linear_combination ((ρ : ℂ) ^ 2 / 4) * I_sq
  · obtain ⟨h1, h2, h3, h4, h5⟩ := wA_props k hk
    have e : z0 ρ k = ![-I * ρ, 0, 0] - wA k - betaK ρ (Kk k) • wB k := by
      simp [z0, z1, z2, hk]
    rw [e]
    exact null_base_sub _ _ _ h1 h2 h3 h4 h5 (betaK_mul hρ)

/-! ### Values and inversion -/

/-- `m_k = ζ₁ᵀ S ζ₂ + c` for the `k`-th triple. -/
def mval (S : Fin 3 → Fin 3 → ℂ) (c : ℂ) (ρ : ℝ) (k : Fin 7) : ℂ := bil S (z1 k) (z2 ρ k) + c

/-- `V_k = S(w(φ_k), w(ψ_k))`. -/
def Vk (S : Fin 3 → Fin 3 → ℂ) (k : Fin 7) : ℂ := bil S (wA k) (wB k)

lemma bil_smul_right (S : Fin 3 → Fin 3 → ℂ) (u v : Fin 3 → ℂ) (t : ℂ) :
    bil S u (t • v) = t * bil S u v := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma mval_zero (S : Fin 3 → Fin 3 → ℂ) (c : ℂ) (ρ : ℝ) : mval S c ρ 0 = c := by
  simp [mval, bil, z1, wA]

lemma mval_ne {S : Fin 3 → Fin 3 → ℂ} (c : ℂ) (ρ : ℝ) {k : Fin 7} (hk : k ≠ 0) :
    mval S c ρ k = betaK ρ (Kk k) * Vk S k + c := by
  simp only [mval, z1, z2, hk, ↓reduceIte, bil_smul_right, Vk]

section inversion

variable {S : Fin 3 → Fin 3 → ℂ} (hs : ∀ a b, S a b = S b a)
include hs

lemma inv_S00 : 4 * S 0 0 = Vk S 3 + Vk S 4 + Vk S 5 + Vk S 6 := by
  simp only [Vk, bil, wA, wB, Fin.sum_univ_three]
  simp [hs 1 0, hs 2 0, hs 2 1]
  ring_nf

lemma inv_S12 : 4 * S 1 2 = Vk S 5 + Vk S 6 - Vk S 3 - Vk S 4 := by
  simp only [Vk, bil, wA, wB, Fin.sum_univ_three]
  simp [hs 1 0, hs 2 0, hs 2 1]
  ring_nf; simp only [I_sq]; ring

lemma inv_S01 : 4 * I * S 0 1 = Vk S 3 - Vk S 4 + Vk S 5 - Vk S 6 := by
  simp only [Vk, bil, wA, wB, Fin.sum_univ_three]
  simp [hs 1 0, hs 2 0, hs 2 1]
  ring_nf

lemma inv_S02 : 4 * I * S 0 2 = Vk S 3 - Vk S 4 - Vk S 5 + Vk S 6 := by
  simp only [Vk, bil, wA, wB, Fin.sum_univ_three]
  simp [hs 1 0, hs 2 0, hs 2 1]
  ring_nf

lemma inv_S11 : S 1 1 = Vk S 1 - S 0 0 := by
  simp only [Vk, bil, wA, wB, Fin.sum_univ_three]
  simp [hs 1 0, hs 2 0, hs 2 1]
  ring_nf; simp only [I_sq]; ring

lemma inv_S22 : S 2 2 = Vk S 2 - S 0 0 := by
  simp only [Vk, bil, wA, wB, Fin.sum_univ_three]
  simp [hs 1 0, hs 2 0, hs 2 1]
  ring_nf; simp only [I_sq]; ring

end inversion

/-! ### Bounds -/

lemma norm_betaK_ge {ρ K : ℝ} (hρ : 0 < ρ) (hK0 : 0 ≤ K) (hK2 : K ≤ 2) :
    ρ / 2 ≤ ‖betaK ρ K‖ := by
  have hne := two_add_I_ne ρ K hρ
  have hle : ‖(K : ℂ) + I * ρ‖ ≤ ‖(ρ : ℂ) - 2 * I‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  have hpos : 0 < ‖(K : ℂ) + I * ρ‖ := norm_pos_iff.mpr hne
  rw [betaK, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
    Complex.norm_ofNat, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg ((ρ : ℂ) - 2 * I)]

lemma Kk_bounds (k : Fin 7) : 0 ≤ Kk k ∧ Kk k ≤ 2 := by
  fin_cases k <;> simp [Kk]

/-- **The design bound.** If `|m_k| ≤ μ` for the seven triples, then `|c| ≤ μ` and every entry of
the symmetric `S` (in frame coordinates) has `|S_ab| ≤ 8μ/ρ`. -/
theorem design_bound {ρ : ℝ} (hρ : 0 < ρ) {S : Fin 3 → Fin 3 → ℂ} (hs : ∀ a b, S a b = S b a)
    (c : ℂ) {μ : ℝ} (hμ : ∀ k, ‖mval S c ρ k‖ ≤ μ) :
    ‖c‖ ≤ μ ∧ ∀ a b, ‖S a b‖ ≤ 8 * μ / ρ := by
  have hc : ‖c‖ ≤ μ := by simpa [mval_zero] using hμ 0
  have hμ0 : 0 ≤ μ := (norm_nonneg _).trans hc
  have hV : ∀ k, k ≠ 0 → ‖Vk S k‖ ≤ 4 * μ / ρ := by
    intro k hk
    have hb := norm_betaK_ge hρ (Kk_bounds k).1 (Kk_bounds k).2
    have hbpos : 0 < ‖betaK ρ (Kk k)‖ := lt_of_lt_of_le (by positivity) hb
    have e : Vk S k = (mval S c ρ k - mval S c ρ 0) / betaK ρ (Kk k) := by
      rw [mval_ne c ρ hk, mval_zero, add_sub_cancel_right, mul_div_cancel_left₀ _
        (norm_pos_iff.mp hbpos)]
    rw [e, norm_div, div_le_iff₀ hbpos]
    calc ‖mval S c ρ k - mval S c ρ 0‖ ≤ μ + μ := (norm_sub_le _ _).trans (add_le_add (hμ k) (hμ 0))
      _ = 4 * μ / ρ * (ρ / 2) := by field_simp; ring
      _ ≤ 4 * μ / ρ * ‖betaK ρ (Kk k)‖ := by gcongr
  have h1 := hV 1 (by decide); have h2 := hV 2 (by decide); have h3 := hV 3 (by decide)
  have h4 := hV 4 (by decide); have h5 := hV 5 (by decide); have h6 := hV 6 (by decide)
  have q : 4 * μ / ρ ≤ 8 * μ / ρ := by gcongr; norm_num
  have four : ∀ w x y z : ℂ, ‖w‖ ≤ 4 * μ / ρ → ‖x‖ ≤ 4 * μ / ρ → ‖y‖ ≤ 4 * μ / ρ →
      ‖z‖ ≤ 4 * μ / ρ → ‖(w + x + y + z) / 4‖ ≤ 4 * μ / ρ := by
    intro w x y z hw hx hy hz
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
    calc ‖w + x + y + z‖ ≤ ‖w‖ + ‖x‖ + ‖y‖ + ‖z‖ := norm_add₄_le
      _ ≤ _ := by linarith
  have h00 : ‖S 0 0‖ ≤ 4 * μ / ρ := by
    have e : S 0 0 = (Vk S 3 + Vk S 4 + Vk S 5 + Vk S 6) / 4 := by
      linear_combination (1 / 4 : ℂ) * inv_S00 hs
    rw [e]
    exact four _ _ _ _ h3 h4 h5 h6
  have h12 : ‖S 1 2‖ ≤ 4 * μ / ρ := by
    have e : S 1 2 = (Vk S 5 + Vk S 6 + -Vk S 3 + -Vk S 4) / 4 := by
      linear_combination (1 / 4 : ℂ) * inv_S12 hs
    rw [e]
    exact four _ _ _ _ h5 h6 (by rwa [norm_neg]) (by rwa [norm_neg])
  have hI : ∀ z : ℂ, ‖z / I‖ = ‖z‖ := fun z => by rw [norm_div, Complex.norm_I, div_one]
  have h01 : ‖S 0 1‖ ≤ 4 * μ / ρ := by
    have e : S 0 1 = (Vk S 3 + -Vk S 4 + Vk S 5 + -Vk S 6) / 4 / I := by
      rw [eq_div_iff I_ne_zero]
      linear_combination (1 / 4 : ℂ) * inv_S01 hs
    rw [e, hI]
    exact four _ _ _ _ h3 (by rwa [norm_neg]) h5 (by rwa [norm_neg])
  have h02 : ‖S 0 2‖ ≤ 4 * μ / ρ := by
    have e : S 0 2 = (Vk S 3 + -Vk S 4 + -Vk S 5 + Vk S 6) / 4 / I := by
      rw [eq_div_iff I_ne_zero]
      linear_combination (1 / 4 : ℂ) * inv_S02 hs
    rw [e, hI]
    exact four _ _ _ _ h3 (by rwa [norm_neg]) (by rwa [norm_neg]) h6
  have h11 : ‖S 1 1‖ ≤ 8 * μ / ρ := by
    rw [inv_S11 hs]
    calc ‖Vk S 1 - S 0 0‖ ≤ ‖Vk S 1‖ + ‖S 0 0‖ := norm_sub_le _ _
      _ ≤ 4 * μ / ρ + 4 * μ / ρ := add_le_add h1 h00
      _ = 8 * μ / ρ := by ring
  have h22 : ‖S 2 2‖ ≤ 8 * μ / ρ := by
    rw [inv_S22 hs]
    calc ‖Vk S 2 - S 0 0‖ ≤ ‖Vk S 2‖ + ‖S 0 0‖ := norm_sub_le _ _
      _ ≤ 4 * μ / ρ + 4 * μ / ρ := add_le_add h2 h00
      _ = 8 * μ / ρ := by ring
  refine ⟨hc, fun a b => ?_⟩
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals first
    | exact h00.trans q | exact h01.trans q | exact h02.trans q | exact h11 | exact h22
    | exact h12.trans q | (rw [hs]; exact h01.trans q) | (rw [hs]; exact h02.trans q)
    | (rw [hs]; exact h12.trans q)

/-! ### From frame coordinates to standard coordinates -/

/-- A real orthonormal frame (rows `e a`). -/
def IsFrame (e : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ a b, ∑ i, e a i * e b i = if a = b then 1 else 0

/-- The vector with frame coordinates `z`. -/
def toStd (e : Fin 3 → Fin 3 → ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => ∑ a, z a * e a i

/-- Frame components `S_ab = e_aᵀ S e_b`. -/
def frameS (e : Fin 3 → Fin 3 → ℝ) (S : Fin 3 → Fin 3 → ℂ) (a b : Fin 3) : ℂ :=
  bil S (fun i => e a i) (fun i => e b i)

lemma IsFrame.complete {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (i j : Fin 3) :
    ∑ a, e a i * e a j = if i = j then 1 else 0 := by
  set O : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of e
  have h1 : O * O.transpose = 1 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, O, Matrix.of_apply, he a b,
      Matrix.one_apply]
  have h2 : O.transpose * O = 1 := mul_eq_one_comm.mp h1
  have := congrFun (congrFun h2 i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, O, Matrix.of_apply, Matrix.one_apply] using this

lemma IsFrame.abs_le_one {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (a i : Fin 3) : |e a i| ≤ 1 := by
  have h := he a a
  simp only [ite_true] at h
  have : e a i ^ 2 ≤ 1 := by
    rw [← h, sq]
    exact Finset.single_le_sum (f := fun j => e a j * e a j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have h1 : |e a i| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs, one_pow]; exact this
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) zero_le_one (by norm_num)).mp h1

lemma dot_toStd {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (z z' : Fin 3 → ℂ) :
    ∑ i, toStd e z i * toStd e z' i = ∑ a, z a * z' a := by
  have hc : ∀ a b, ∑ i, (e a i : ℂ) * e b i = if a = b then 1 else 0 := fun a b => by
    have := congrArg (fun t : ℝ => (t : ℂ)) (he a b)
    push_cast at this; rw [this]; split_ifs <;> simp
  have key : ∑ i, toStd e z i * toStd e z' i =
      ∑ a, ∑ b, z a * z' b * ∑ i, (e a i : ℂ) * e b i := by
    simp only [toStd, Fin.sum_univ_three]
    ring
  rw [key]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma isNull_toStd {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) {z : Fin 3 → ℂ} (hz : IsNull z) :
    IsNull (toStd e z) := by
  simp only [IsNull, sq] at hz ⊢
  rw [dot_toStd he]; exact hz

lemma bil_toStd (e : Fin 3 → Fin 3 → ℝ) (S : Fin 3 → Fin 3 → ℂ) (z z' : Fin 3 → ℂ) :
    bil S (toStd e z) (toStd e z') = bil (frameS e S) z z' := by
  simp only [bil, toStd, frameS, Fin.sum_univ_three]
  ring

lemma frameS_symm (e : Fin 3 → Fin 3 → ℝ) {S : Fin 3 → Fin 3 → ℂ} (hs : ∀ a b, S a b = S b a)
    (a b : Fin 3) : frameS e S a b = frameS e S b a := by
  simp only [frameS, bil, Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1]
  ring

lemma std_of_frame {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) (S : Fin 3 → Fin 3 → ℂ) (i j : Fin 3) :
    S i j = ∑ a, ∑ b, (e a i : ℂ) * frameS e S a b * e b j := by
  set O : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun a i => (e a i : ℂ)
  have h1 : O * O.transpose = 1 := by
    ext a b
    have := congrArg (fun t : ℝ => (t : ℂ)) (he a b)
    push_cast at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, O, Matrix.of_apply, Matrix.one_apply, this]
    split_ifs <;> simp
  have h2 : O.transpose * O = 1 := mul_eq_one_comm.mp h1
  have hS : Matrix.of S = O.transpose * (O * Matrix.of S * O.transpose) * O := by
    simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have := congrFun (congrFun hS i) j
  simp only [Matrix.of_apply] at this
  rw [this]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, O, Matrix.of_apply, frameS, bil,
    Fin.sum_univ_three]
  ring

/-- The seven triples in standard coordinates: `(Z₀, Z₁, Z₂)`. -/
def Zt (e : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (k : Fin 7) : Fin 3 → Fin 3 → ℂ :=
  ![toStd e (z0 ρ k), toStd e (z1 k), toStd e (z2 ρ k)]

lemma toStd_add (e : Fin 3 → Fin 3 → ℝ) (z z' : Fin 3 → ℂ) :
    toStd e (z + z') = toStd e z + toStd e z' := by
  funext i; simp only [toStd, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma isNull_Zt {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) {ρ : ℝ} (hρ : 0 < ρ) (k : Fin 7)
    (t : Fin 3) : IsNull (Zt e ρ k t) := by
  fin_cases t
  · exact isNull_toStd he (isNull_z0 hρ k)
  · exact isNull_toStd he (isNull_z1 k)
  · exact isNull_toStd he (isNull_z2 ρ k)

/-- The triples are admissible: `ζ₀ + ζ₁ + ζ₂ = −iξ` with `ξ = ρ e₀`. -/
lemma Zt_sum (e : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (k : Fin 7) :
    Zt e ρ k 0 + Zt e ρ k 1 + Zt e ρ k 2 = fun i => -I * ((ρ * e 0 i : ℝ) : ℂ) := by
  simp only [Zt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ← toStd_add, z_sum]
  funext i
  simp [toStd, Fin.sum_univ_three]
  ring

/-- **Design, standard coordinates.** If `|ζ₁ᵀSζ₂ + c| ≤ μ` for the seven triples at `ξ = ρe₀`,
then `|c| ≤ μ` and `|S_ij| ≤ 72μ/ρ` for every entry of the symmetric `S`. -/
theorem design_std {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) {ρ : ℝ} (hρ : 0 < ρ)
    {S : Fin 3 → Fin 3 → ℂ} (hs : ∀ a b, S a b = S b a) (c : ℂ) {μ : ℝ}
    (hμ : ∀ k, ‖bil S (Zt e ρ k 1) (Zt e ρ k 2) + c‖ ≤ μ) :
    ‖c‖ ≤ μ ∧ ∀ i j, ‖S i j‖ ≤ 72 * μ / ρ := by
  have hμ' : ∀ k, ‖mval (frameS e S) c ρ k‖ ≤ μ := fun k => by
    have e1 : Zt e ρ k 1 = toStd e (z1 k) := rfl
    have e2 : Zt e ρ k 2 = toStd e (z2 ρ k) := rfl
    have := hμ k
    rwa [e1, e2, bil_toStd] at this
  obtain ⟨hc, hF⟩ := design_bound hρ (frameS_symm e hs) c hμ'
  refine ⟨hc, fun i j => ?_⟩
  rw [std_of_frame he S i j]
  have hterm : ∀ a b, ‖(e a i : ℂ) * frameS e S a b * e b j‖ ≤ 8 * μ / ρ := fun a b => by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h1 := he.abs_le_one a i
    have h2 := he.abs_le_one b j
    have := hF a b
    have h0 : 0 ≤ 8 * μ / ρ := (norm_nonneg _).trans this
    calc |e a i| * ‖frameS e S a b‖ * |e b j| ≤ 1 * (8 * μ / ρ) * 1 := by gcongr
      _ = 8 * μ / ρ := by ring
  calc ‖∑ a, ∑ b, (e a i : ℂ) * frameS e S a b * e b j‖
      ≤ ∑ a, ∑ b, ‖(e a i : ℂ) * frameS e S a b * e b j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
    _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, 8 * μ / ρ :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = 72 * μ / ρ := by simp; ring

/-- Euclidean length `|ξ|`. -/
def eNorm (ξ : Fin 3 → ℝ) : ℝ := √(∑ i, ξ i ^ 2)

/-- Every `ξ ≠ 0` has a real orthonormal frame with `ξ = |ξ| e₀`. -/
theorem exists_frame {ξ : Fin 3 → ℝ} (hξ : ξ ≠ 0) :
    ∃ e : Fin 3 → Fin 3 → ℝ, IsFrame e ∧ ∀ i, ξ i = eNorm ξ * e 0 i := by
  set X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ξ
  have hX : ‖X‖ = eNorm ξ := by simp [X, EuclideanSpace.norm_eq, eNorm]
  have hX0 : X ≠ 0 := by
    intro h; apply hξ; funext i
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y i) h
    simpa [X] using this
  have hpos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
  set u : EuclideanSpace ℝ (Fin 3) := ‖X‖⁻¹ • X
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hon : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ : Fin 3 => u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp only [Set.domRestrict_apply, real_inner_self_eq_norm_sq, hu, ite_true]; norm_num
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp) hon
  refine ⟨fun a i => b a i, fun a c => ?_, fun i => ?_⟩
  · have := (orthonormal_iff_ite.mp b.orthonormal) a c
    rw [← this]
    simp [PiLp.inner_apply, mul_comm]
  · have h0 : b 0 = u := hb 0 rfl
    simp only [h0, u, PiLp.smul_apply, smul_eq_mul, X]
    rw [← hX, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

end MathlibExt.Analysis.Scattering.QuadGradForward3D
