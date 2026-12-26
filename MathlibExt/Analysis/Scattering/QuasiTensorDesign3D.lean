/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuasiTensorExp3D
public import MathlibExt.Analysis.Scattering.QuadGradDesign3D
public import MathlibExt.Analysis.Scattering.QuadGradSize3D

/-!
# The eight-triple design for the tensor coefficient (rung R4b, `PAPER_STEP.md` §5)

In frame coordinates (`e₀ = ξ/ρ, e₁, e₂`) take `w ∈ {e₀ + ie₁, e₀ − ie₁, e₀ + ie₂,
e₀ + i(3e₁ + 4e₂)/5}` (null) and `ζ₀ = ±w`. By `tTrilinC_eq` the trilinear form only sees
`ζ₀ᵀ S η` with `η = −iρe₀ − ζ₀` (`S = Â₁(ξ)` symmetric), and
`m_± = ζ₀ᵀSη = −wᵀSw ∓ iρ wᵀSe₀`. The sign flip separates `E(w) = wᵀSw` and `O(w) = wᵀSe₀`,
and the eight numbers determine all six entries: `|S_ab| ≤ 11μ/ρ + 3μ` when `|m| ≤ μ`
(`designT_frame`, `designT_std`). The paper's fourth direction `(e₁ + e₂)/√2` is replaced by
`(3e₁ + 4e₂)/5` (any real unit vector `⊥ e₀` other than `±e₁, ±e₂` works), to avoid `√2`.

`split_null` (Lemma D): every `η` with a real-unit-like `n` (`n·n = 1`, `η·n = 0`) is a sum of two
null vectors of `ℓ¹` size `≤ |η|₁(1 + |n|₁)/2`; the triples' second and third vectors come from it.
-/

@[expose] public section

noncomputable section

open Set Real

namespace MathlibExt.Analysis.Scattering.QuasiTensorForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.QuasiTensorStability3D

/-! ### Lemma D: splitting into two null vectors -/

lemma sum_sq_norm_le_sq_l1 (z : Fin 3 → ℂ) : ∑ a, ‖z a‖ ^ 2 ≤ l1 z ^ 2 := by
  simp only [l1, Fin.sum_univ_three]
  nlinarith [norm_nonneg (z 0), norm_nonneg (z 1), norm_nonneg (z 2),
    mul_nonneg (norm_nonneg (z 0)) (norm_nonneg (z 1)),
    mul_nonneg (norm_nonneg (z 0)) (norm_nonneg (z 2)),
    mul_nonneg (norm_nonneg (z 1)) (norm_nonneg (z 2))]

lemma l1_nonneg (z : Fin 3 → ℂ) : 0 ≤ l1 z := Finset.sum_nonneg fun a _ => norm_nonneg _

/-- **Lemma D.** If `n · n = 1` and `η · n = 0`, then `η = ζ₁ + ζ₂` with `ζ₁, ζ₂` null and
`|ζ₁|₁, |ζ₂|₁ ≤ |η|₁ (1 + |n|₁) / 2`. -/
theorem split_null (η n : Fin 3 → ℂ) (hn : ∑ a, n a ^ 2 = 1) (hηn : ∑ a, η a * n a = 0) :
    ∃ z₁ z₂ : Fin 3 → ℂ, IsNull z₁ ∧ IsNull z₂ ∧ z₁ + z₂ = η ∧
      l1 z₁ ≤ l1 η * (1 + l1 n) / 2 ∧ l1 z₂ ≤ l1 η * (1 + l1 n) / 2 := by
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (-(∑ a, η a ^ 2) / 4) (n := 2) two_pos
  have hl2 : ‖l‖ ≤ l1 η / 2 := by
    have h1 : ‖l‖ ^ 2 ≤ (l1 η / 2) ^ 2 := by
      rw [← norm_pow, hl, norm_div, norm_neg]
      have h4 : ‖(4 : ℂ)‖ = 4 := by simp
      rw [h4]
      have : ‖∑ a, η a ^ 2‖ ≤ l1 η ^ 2 :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => (norm_pow (η a) 2).le).trans
          (sum_sq_norm_le_sq_l1 η))
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by have := l1_nonneg η; positivity)).mp h1
  refine ⟨(1 / 2 : ℂ) • η + l • n, (1 / 2 : ℂ) • η - l • n, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [IsNull, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hn hηn ⊢
    simp only [Fin.sum_univ_three] at hn hηn hl ⊢
    linear_combination l * hηn + l ^ 2 * hn + hl
  · simp only [IsNull, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hn hηn ⊢
    simp only [Fin.sum_univ_three] at hn hηn hl ⊢
    linear_combination -l * hηn + l ^ 2 * hn + hl
  · funext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hb : ∀ a, ‖(1 / 2 : ℂ) * η a + l * n a‖ ≤ ‖η a‖ / 2 + ‖l‖ * ‖n a‖ := fun a => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [this]; linarith
    calc l1 ((1 / 2 : ℂ) • η + l • n) ≤ ∑ a, (‖η a‖ / 2 + ‖l‖ * ‖n a‖) :=
          Finset.sum_le_sum fun a _ => by simpa using hb a
      _ = l1 η / 2 + ‖l‖ * l1 n := by
          simp only [l1, Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
      _ ≤ l1 η / 2 + l1 η / 2 * l1 n := by
          gcongr
          exact l1_nonneg n
      _ = l1 η * (1 + l1 n) / 2 := by ring
  · have hb : ∀ a, ‖(1 / 2 : ℂ) * η a - l * n a‖ ≤ ‖η a‖ / 2 + ‖l‖ * ‖n a‖ := fun a => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [this]; linarith
    calc l1 ((1 / 2 : ℂ) • η - l • n) ≤ ∑ a, (‖η a‖ / 2 + ‖l‖ * ‖n a‖) :=
          Finset.sum_le_sum fun a _ => by simpa using hb a
      _ = l1 η / 2 + ‖l‖ * l1 n := by
          simp only [l1, Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
      _ ≤ l1 η / 2 + l1 η / 2 * l1 n := by
          gcongr
          exact l1_nonneg n
      _ = l1 η * (1 + l1 n) / 2 := by ring

/-! ### The eight triples (frame coordinates) -/

/-- The four null directions `w = e₀ + i n`. -/
def wT : Fin 4 → Fin 3 → ℂ :=
  ![![1, Complex.I, 0], ![1, -Complex.I, 0], ![1, 0, Complex.I],
    ![1, 3 / 5 * Complex.I, 4 / 5 * Complex.I]]

/-- Unit vectors `⊥ e₀, n` used to split `η`. -/
def nP : Fin 4 → Fin 3 → ℂ := ![![0, 0, 1], ![0, 0, 1], ![0, 1, 0], ![0, -4 / 5, 3 / 5]]

/-- The sign `t = ±1`. -/
def sgnT (s : Bool) : ℂ := if s then 1 else -1

/-- `ζ₀ = t w`. -/
def y0 (s : Bool) (k : Fin 4) : Fin 3 → ℂ := sgnT s • wT k

/-- `η = −iρe₀ − ζ₀`. -/
def etaT (ρ : ℝ) (s : Bool) (k : Fin 4) : Fin 3 → ℂ := ![-Complex.I * ρ, 0, 0] - y0 s k

/-- The value `m = ζ₀ᵀ S η`. -/
def mT (S : Fin 3 → Fin 3 → ℂ) (ρ : ℝ) (s : Bool) (k : Fin 4) : ℂ := bil S (y0 s k) (etaT ρ s k)

/-- `O(w) = wᵀ S e₀`. -/
def oT (S : Fin 3 → Fin 3 → ℂ) (w : Fin 3 → ℂ) : ℂ := ∑ a, w a * S a 0

lemma sgnT_sq (s : Bool) : sgnT s ^ 2 = 1 := by cases s <;> simp [sgnT]

lemma isNull_wT (k : Fin 4) : IsNull (wT k) := by
  fin_cases k <;> simp [IsNull, wT, Fin.sum_univ_three] <;> ring_nf <;> simp [Complex.I_sq] <;>
    ring

lemma isNull_y0 (s : Bool) (k : Fin 4) : IsNull (y0 s k) := by
  have h := isNull_wT k
  simp only [IsNull, y0, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, sgnT_sq,
    one_mul] at h ⊢
  exact h

lemma nP_sq (k : Fin 4) : ∑ a, nP k a ^ 2 = 1 := by
  fin_cases k <;> simp [nP, Fin.sum_univ_three] <;> norm_num

lemma etaT_nP (ρ : ℝ) (s : Bool) (k : Fin 4) : ∑ a, etaT ρ s k a * nP k a = 0 := by
  fin_cases k <;> cases s <;> simp [etaT, y0, wT, nP, sgnT, Fin.sum_univ_three] <;> ring

lemma l1_wT_le (k : Fin 4) : l1 (wT k) ≤ 12 / 5 := by
  fin_cases k <;> simp [l1, wT, Fin.sum_univ_three] <;> norm_num

lemma l1_nP_le (k : Fin 4) : l1 (nP k) ≤ 7 / 5 := by
  fin_cases k <;> simp [l1, nP, Fin.sum_univ_three] <;> norm_num

lemma l1_y0 (s : Bool) (k : Fin 4) : l1 (y0 s k) = l1 (wT k) := by
  simp only [l1, y0, Pi.smul_apply, smul_eq_mul, norm_mul]
  have : ‖sgnT s‖ = 1 := by cases s <;> simp [sgnT]
  simp [this]

lemma l1_sub_le (z z' : Fin 3 → ℂ) : l1 (z - z') ≤ l1 z + l1 z' := by
  simp only [l1, Pi.sub_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => norm_sub_le _ _

lemma l1_etaT_le {ρ : ℝ} (hρ : 0 ≤ ρ) (s : Bool) (k : Fin 4) : l1 (etaT ρ s k) ≤ ρ + 12 / 5 := by
  refine (l1_sub_le _ _).trans ?_
  have h0 : l1 (![-Complex.I * ρ, 0, 0] : Fin 3 → ℂ) = ρ := by
    simp [l1, Fin.sum_univ_three, abs_of_nonneg hρ]
  rw [h0, l1_y0]; linarith [l1_wT_le k]

/-- **The triples.** For every sign and direction, `η = −iρe₀ − ζ₀` splits into two null vectors
of `ℓ¹` size `≤ 2(ρ + 3)`. -/
theorem exists_split_etaT {ρ : ℝ} (hρ : 0 ≤ ρ) (s : Bool) (k : Fin 4) :
    ∃ z₁ z₂ : Fin 3 → ℂ, IsNull z₁ ∧ IsNull z₂ ∧ z₁ + z₂ = etaT ρ s k ∧
      l1 z₁ ≤ 2 * (ρ + 3) ∧ l1 z₂ ≤ 2 * (ρ + 3) := by
  obtain ⟨z₁, z₂, h₁, h₂, hs, hl₁, hl₂⟩ := split_null (etaT ρ s k) (nP k) (nP_sq k)
    (etaT_nP ρ s k)
  have hb : l1 (etaT ρ s k) * (1 + l1 (nP k)) / 2 ≤ 2 * (ρ + 3) := by
    have := l1_etaT_le hρ s k
    have := l1_nP_le k
    have := l1_nonneg (etaT ρ s k)
    have := l1_nonneg (nP k)
    nlinarith
  exact ⟨z₁, z₂, h₁, h₂, hs, hl₁.trans hb, hl₂.trans hb⟩

/-! ### Values and inversion -/

lemma bil_smul_sub (S : Fin 3 → Fin 3 → ℂ) (w v : Fin 3 → ℂ) (t : ℂ) :
    bil S (t • w) (v - t • w) = t * bil S w v - t ^ 2 * bil S w w := by
  simp only [bil, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

lemma bil_e0 (S : Fin 3 → Fin 3 → ℂ) (w : Fin 3 → ℂ) (c : ℂ) :
    bil S w ![c, 0, 0] = c * oT S w := by
  simp [bil, oT, Fin.sum_univ_three]; ring

lemma mT_eq (S : Fin 3 → Fin 3 → ℂ) (ρ : ℝ) (s : Bool) (k : Fin 4) :
    mT S ρ s k = sgnT s * (-Complex.I * ρ) * oT S (wT k) - bil S (wT k) (wT k) := by
  rw [mT, etaT, y0, bil_smul_sub, bil_e0, sgnT_sq]; ring

lemma mT_sub (S : Fin 3 → Fin 3 → ℂ) (ρ : ℝ) (k : Fin 4) :
    mT S ρ false k - mT S ρ true k = 2 * Complex.I * ρ * oT S (wT k) := by
  rw [mT_eq, mT_eq]; simp [sgnT]; ring

lemma mT_add (S : Fin 3 → Fin 3 → ℂ) (ρ : ℝ) (k : Fin 4) :
    mT S ρ true k + mT S ρ false k = -2 * bil S (wT k) (wT k) := by
  rw [mT_eq, mT_eq]; simp [sgnT]; ring

section inversion

variable {S : Fin 3 → Fin 3 → ℂ}

lemma oT_w0 : oT S (wT 0) = S 0 0 + Complex.I * S 1 0 := by simp [oT, wT, Fin.sum_univ_three]
lemma oT_w1 : oT S (wT 1) = S 0 0 - Complex.I * S 1 0 := by
  simp [oT, wT, Fin.sum_univ_three]; ring
lemma oT_w2 : oT S (wT 2) = S 0 0 + Complex.I * S 2 0 := by simp [oT, wT, Fin.sum_univ_three]

lemma eT_w0 (hs : ∀ a b, S a b = S b a) :
    bil S (wT 0) (wT 0) = S 0 0 + 2 * Complex.I * S 0 1 - S 1 1 := by
  simp [bil, wT, Fin.sum_univ_three]
  rw [hs 1 0]; linear_combination S 1 1 * Complex.I_sq

lemma eT_w2 (hs : ∀ a b, S a b = S b a) :
    bil S (wT 2) (wT 2) = S 0 0 + 2 * Complex.I * S 0 2 - S 2 2 := by
  simp [bil, wT, Fin.sum_univ_three]
  rw [hs 2 0]; linear_combination S 2 2 * Complex.I_sq

lemma eT_w3 (hs : ∀ a b, S a b = S b a) :
    bil S (wT 3) (wT 3) = S 0 0 + 6 / 5 * Complex.I * S 0 1 + 8 / 5 * Complex.I * S 0 2 -
      9 / 25 * S 1 1 - 24 / 25 * S 1 2 - 16 / 25 * S 2 2 := by
  simp [bil, wT, Fin.sum_univ_three]
  rw [hs 1 0, hs 2 0, hs 2 1]
  linear_combination (9 / 25 * S 1 1 + 24 / 25 * S 1 2 + 16 / 25 * S 2 2) * Complex.I_sq

end inversion

lemma norm_cI (c : ℝ) (z : ℂ) : ‖(c : ℂ) * Complex.I * z‖ = |c| * ‖z‖ := by
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]

lemma norm_c (c : ℝ) (z : ℂ) : ‖(c : ℂ) * z‖ = |c| * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- **Design, frame coordinates.** If the eight values satisfy `|m| ≤ μ`, every entry of the
symmetric `S` satisfies `|S_ab| ≤ 11μ/ρ + 3μ`. -/
theorem designT_frame {ρ : ℝ} (hρ : 0 < ρ) {S : Fin 3 → Fin 3 → ℂ} (hs : ∀ a b, S a b = S b a)
    {μ : ℝ} (hμ : ∀ s k, ‖mT S ρ s k‖ ≤ μ) : ∀ a b, ‖S a b‖ ≤ 11 * μ / ρ + 3 * μ := by
  have hμ0 : 0 ≤ μ := (norm_nonneg _).trans (hμ true 0)
  set q := μ / ρ
  have hq0 : 0 ≤ q := div_nonneg hμ0 hρ.le
  have hO : ∀ k, ‖oT S (wT k)‖ ≤ q := fun k => by
    have h := mT_sub S ρ k
    have h2 : ‖2 * Complex.I * ρ * oT S (wT k)‖ ≤ 2 * μ := by
      rw [← h]; exact (norm_sub_le _ _).trans (by linarith [hμ false k, hμ true k])
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ] at h2
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this] at h2
    rw [le_div_iff₀ hρ]; nlinarith
  have hE : ∀ k, ‖bil S (wT k) (wT k)‖ ≤ μ := fun k => by
    have h := mT_add S ρ k
    have h2 : ‖-2 * bil S (wT k) (wT k)‖ ≤ 2 * μ := by
      rw [← h]; exact (norm_add_le _ _).trans (by linarith [hμ false k, hμ true k])
    rw [norm_mul] at h2
    have : ‖(-2 : ℂ)‖ = 2 := by simp
    rw [this] at h2; linarith
  -- S₀₀, S₁₀, S₂₀
  have h00 : ‖S 0 0‖ ≤ q := by
    have e : S 0 0 = (1 / 2 : ℝ) * (oT S (wT 0) + oT S (wT 1)) := by
      rw [oT_w0, oT_w1]; push_cast; ring
    rw [e, norm_c, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_add_le (oT S (wT 0)) (oT S (wT 1)), hO 0, hO 1]
  have h10 : ‖S 1 0‖ ≤ q := by
    have e : S 1 0 = (-1 / 2 : ℝ) * Complex.I * (oT S (wT 0) - oT S (wT 1)) := by
      rw [oT_w0, oT_w1]; push_cast; linear_combination (S 1 0) * Complex.I_sq
    rw [e, norm_cI, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]
    linarith [norm_sub_le (oT S (wT 0)) (oT S (wT 1)), hO 0, hO 1]
  have h20 : ‖S 2 0‖ ≤ 2 * q := by
    have e : S 2 0 = (-1 : ℝ) * Complex.I * (oT S (wT 2) - S 0 0) := by
      rw [oT_w2]; push_cast; linear_combination (S 2 0) * Complex.I_sq
    rw [e, norm_cI, abs_neg, abs_one, one_mul]
    linarith [norm_sub_le (oT S (wT 2)) (S 0 0), hO 2]
  have h01 : ‖S 0 1‖ ≤ q := by rw [hs]; exact h10
  have h02 : ‖S 0 2‖ ≤ 2 * q := by rw [hs]; exact h20
  -- S₁₁, S₂₂
  have h11 : ‖S 1 1‖ ≤ 3 * q + μ := by
    have e : S 1 1 = S 0 0 + (2 : ℝ) * Complex.I * S 0 1 - bil S (wT 0) (wT 0) := by
      rw [eT_w0 hs]; push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (S 0 0) ((2 : ℝ) * Complex.I * S 0 1)
    rw [norm_cI, abs_two] at this
    linarith [hE 0]
  have h22 : ‖S 2 2‖ ≤ 5 * q + μ := by
    have e : S 2 2 = S 0 0 + (2 : ℝ) * Complex.I * S 0 2 - bil S (wT 2) (wT 2) := by
      rw [eT_w2 hs]; push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (S 0 0) ((2 : ℝ) * Complex.I * S 0 2)
    rw [norm_cI, abs_two] at this
    linarith [hE 2]
  -- S₁₂
  have h12 : ‖S 1 2‖ ≤ 11 * q + 3 * μ := by
    have e : (24 / 25 : ℝ) * S 1 2 = S 0 0 + (6 / 5 : ℝ) * Complex.I * S 0 1 +
        (8 / 5 : ℝ) * Complex.I * S 0 2 - (9 / 25 : ℝ) * S 1 1 - (16 / 25 : ℝ) * S 2 2 -
          bil S (wT 3) (wT 3) := by
      rw [eT_w3 hs]; push_cast; ring
    have h := congrArg norm e
    rw [norm_c, abs_of_pos (by norm_num : (0 : ℝ) < 24 / 25)] at h
    have t1 := norm_sub_le (S 0 0 + (6 / 5 : ℝ) * Complex.I * S 0 1 +
        (8 / 5 : ℝ) * Complex.I * S 0 2 - (9 / 25 : ℝ) * S 1 1 - (16 / 25 : ℝ) * S 2 2)
      (bil S (wT 3) (wT 3))
    have t2 := norm_sub_le (S 0 0 + (6 / 5 : ℝ) * Complex.I * S 0 1 +
        (8 / 5 : ℝ) * Complex.I * S 0 2 - (9 / 25 : ℝ) * S 1 1) ((16 / 25 : ℝ) * S 2 2)
    have t3 := norm_sub_le (S 0 0 + (6 / 5 : ℝ) * Complex.I * S 0 1 +
        (8 / 5 : ℝ) * Complex.I * S 0 2) ((9 / 25 : ℝ) * S 1 1)
    have t4 := norm_add_le (S 0 0 + (6 / 5 : ℝ) * Complex.I * S 0 1)
        ((8 / 5 : ℝ) * Complex.I * S 0 2)
    have t5 := norm_add_le (S 0 0) ((6 / 5 : ℝ) * Complex.I * S 0 1)
    rw [norm_c, abs_of_pos (by norm_num : (0 : ℝ) < 16 / 25)] at t2
    rw [norm_c, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 25)] at t3
    rw [norm_cI, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 5)] at t4
    rw [norm_cI, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)] at t5
    have := hE 3
    nlinarith
  have h21 : ‖S 2 1‖ ≤ 11 * q + 3 * μ := by rw [hs]; exact h12
  have hq : q = μ / ρ := rfl
  have hmain : ∀ a b, ‖S a b‖ ≤ 11 * q + 3 * μ := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | linarith [h00] | linarith [h01] | linarith [h02] | linarith [h10] | linarith [h11]
      | linarith [h12] | linarith [h20] | linarith [h21] | linarith [h22]
  intro a b
  have := hmain a b
  rw [hq] at this
  calc ‖S a b‖ ≤ 11 * (μ / ρ) + 3 * μ := this
    _ = 11 * μ / ρ + 3 * μ := by ring

/-! ### Standard coordinates -/

/-- **Design, standard coordinates.** For a frame `e` with `ξ = ρe₀` and the symmetric `S`, if the
eight values `ζ₀ᵀSη` (`ζ₀ = toStd e (y0 s k)`, `η = toStd e (etaT ρ s k)`) are `≤ μ`, then
`|S_ij| ≤ 9(11μ/ρ + 3μ)`. -/
theorem designT_std {e : Fin 3 → Fin 3 → ℝ} (he : IsFrame e) {ρ : ℝ} (hρ : 0 < ρ)
    {S : Fin 3 → Fin 3 → ℂ} (hs : ∀ a b, S a b = S b a) {μ : ℝ}
    (hμ : ∀ s k, ‖bil S (toStd e (y0 s k)) (toStd e (etaT ρ s k))‖ ≤ μ) :
    ∀ i j, ‖S i j‖ ≤ 9 * (11 * μ / ρ + 3 * μ) := by
  have hμ' : ∀ s k, ‖mT (frameS e S) ρ s k‖ ≤ μ := fun s k => by
    have := hμ s k; rwa [bil_toStd] at this
  have hF := designT_frame hρ (frameS_symm e hs) hμ'
  intro i j
  rw [std_of_frame he S i j]
  have hterm : ∀ a b, ‖(e a i : ℂ) * frameS e S a b * e b j‖ ≤ 11 * μ / ρ + 3 * μ := fun a b => by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h1 := he.abs_le_one a i
    have h2 := he.abs_le_one b j
    have := hF a b
    calc |e a i| * ‖frameS e S a b‖ * |e b j| ≤ 1 * ‖frameS e S a b‖ * 1 := by gcongr
      _ ≤ 11 * μ / ρ + 3 * μ := by linarith
  calc ‖∑ a, ∑ b, (e a i : ℂ) * frameS e S a b * e b j‖
      ≤ ∑ a, ∑ b, ‖(e a i : ℂ) * frameS e S a b * e b j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
    _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, (11 * μ / ρ + 3 * μ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = 9 * (11 * μ / ρ + 3 * μ) := by simp; ring

/-- The triples in standard coordinates are admissible: `ζ₀ + η = −iξ` with `ξ = ρe₀`, and `η` splits
into two null vectors (`exists_split_etaT`, mapped by `toStd`). -/
lemma toStd_y0_add_etaT (e : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (s : Bool) (k : Fin 4) :
    toStd e (y0 s k) + toStd e (etaT ρ s k) = fun i => -Complex.I * ((ρ * e 0 i : ℝ) : ℂ) := by
  rw [← toStd_add]
  funext i
  simp [etaT, toStd, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
  ring

end MathlibExt.Analysis.Scattering.QuasiTensorForward3D
