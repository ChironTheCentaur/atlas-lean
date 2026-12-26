/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuasiTensorForward3D

/-!
# Forward problem for `∇×∇×u − k²u + q|u|²u = 0` on the PEC cube, coefficient layer (rung R1)

Rung R1 (kill test) of the Kerr–Maxwell line (`diffraction-tomography/kerr/PAPER_STEP.md`, §3,
Prop. F_K), in coefficient space. It reuses the `ℓ¹` layer of #1419 / #1422 and works in
**weighted representations** with the weight `(1+|n|₁)²` (`wt2`):

* a scalar `f ∈ W²` is stored as `b_n = (1+|n|₁)² f̂_n ∈ ℓ¹`; products become `cvw2`
  (`norm_cvw2_le`), conjugation becomes `conjL` (`b ↦ conj b(−n)`, an isometry);
* a vector field is stored componentwise in `VC = PiLp 1 (Fin 3 → ℓ¹)`, whose norm is
  `Σⱼ ‖bⱼ‖` (the paper's `‖F‖ = Σⱼ ‖Fⱼ‖_{W²}`); `‖(a·b̄)c‖ ≤ ‖a‖‖b‖‖c‖`;
* the PEC reflections `RV` (component `j` even in `nⱼ`, odd in the others), norm `≤ 8`;
* the inverse of the symbol `L(n) = (|n|² − k²)I − nnᵀ`, `Linv`, an explicit `3 × 3` real matrix
  for every `n` (no case split: the formula uses `x/0 = 0`), with `L(n) Linv(n) = I` when
  `|n|² − k²` never vanishes, column sums `≤ c_k = 8 + 3/k²` when `||n|² − k²| ≥ 1/2`, and it
  preserves the PEC parities.

Main result `exists_fixedPoint_PhiK`: with `‖χ‖ ≤ c_χ`, data `‖V‖ ≤ m`, `‖q‖ ≤ Λ` and
`c_k Λ c_χ m² ≤ 1/64`, the map `Φ(a) = −L⁻¹ RV[q (U·Ū) U]`, `U = V + χ a`, has a fixed point of
norm `≤ 16 c_k Λ m³` (ratio `37.5/64`), and every value of `Φ` has the PEC parities.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate

namespace MathlibExt.Analysis.Scattering.KerrMaxwellForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuasiTensorForward3D

/-! ### The weight `(1 + |n|₁)²` and the weighted product -/

/-- The weight `(1 + |n|₁)²`. -/
def wt2 (k : Z3) : ℝ := wt k ^ 2

lemma one_le_wt2 (k : Z3) : 1 ≤ wt2 k := one_le_pow₀ (one_le_wt k)

lemma wt2_pos (k : Z3) : 0 < wt2 k := by linarith [one_le_wt2 k]

lemma wt2_le_mul (k l : Z3) : wt2 k ≤ wt2 l * wt2 (k - l) := by
  unfold wt2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (wt_pos k).le (wt_le_mul k l) 2

lemma wt2_neg (k : Z3) : wt2 (-k) = wt2 k := by simp [wt2, wt_neg]

/-- Unweighting `b ↦ b/(1+|n|₁)²` (norm non-increasing). -/
def uw2 (x : L1 Z3) : L1 Z3 :=
  L1.mk (fun k => x k / (wt2 k : ℂ))
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wt2_pos k)]
        exact div_le_self (norm_nonneg _) (one_le_wt2 k))
      (L1.summable x))

lemma uw2_apply (x : L1 Z3) (k : Z3) : uw2 x k = x k / (wt2 k : ℂ) := rfl

lemma norm_uw2_apply (x : L1 Z3) (k : Z3) : ‖uw2 x k‖ = ‖x k‖ / wt2 k := by
  rw [uw2_apply, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wt2_pos k)]

lemma uw2_sub (x y : L1 Z3) : uw2 (x - y) = uw2 x - uw2 y := by
  ext k; simp [uw2_apply, sub_div]

lemma uw2_add (x y : L1 Z3) : uw2 (x + y) = uw2 x + uw2 y := by
  ext k; simp [uw2_apply, add_div]

lemma norm_cvw2_apply_le (x y : L1 Z3) (k : Z3) :
    ‖(wt2 k : ℂ) * cv (uw2 x) (uw2 y) k‖ ≤ ∑' l, ‖x l‖ * ‖y (k - l)‖ := by
  have hs : Summable fun l => ‖x l‖ * ‖y (k - l)‖ :=
    (summable_pair_norm (L1.summable x) (L1.summable y)).prod_factor k
  have hs2 : Summable fun l => ‖uw2 x l‖ * ‖uw2 y (k - l)‖ :=
    (summable_pair_norm (L1.summable (uw2 x)) (L1.summable (uw2 y))).prod_factor k
  have h1 : ‖cv (uw2 x) (uw2 y) k‖ ≤ ∑' l, ‖uw2 x l‖ * ‖uw2 y (k - l)‖ :=
    norm_conv_le (L1.summable (uw2 x)) (L1.summable (uw2 y)) k
  have key : ∀ l, wt2 k * (‖uw2 x l‖ * ‖uw2 y (k - l)‖) ≤ ‖x l‖ * ‖y (k - l)‖ := by
    intro l
    rw [norm_uw2_apply, norm_uw2_apply]
    have hl := wt2_pos l
    have hkl := wt2_pos (k - l)
    have hw := wt2_le_mul k l
    have e : wt2 k * (‖x l‖ / wt2 l * (‖y (k - l)‖ / wt2 (k - l))) =
        ‖x l‖ * ‖y (k - l)‖ * (wt2 k / (wt2 l * wt2 (k - l))) := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hw)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wt2_pos k)]
  calc wt2 k * ‖cv (uw2 x) (uw2 y) k‖ ≤ wt2 k * ∑' l, ‖uw2 x l‖ * ‖uw2 y (k - l)‖ :=
        mul_le_mul_of_nonneg_left h1 (wt2_pos k).le
    _ = ∑' l, wt2 k * (‖uw2 x l‖ * ‖uw2 y (k - l)‖) := tsum_mul_left.symm
    _ ≤ ∑' l, ‖x l‖ * ‖y (k - l)‖ := Summable.tsum_le_tsum key (hs2.mul_left _) hs

/-- The product in the `W²` representation: `cvw2 x y = wt2 · ((x/wt2) ⋆ (y/wt2))`. -/
def cvw2 (x y : L1 Z3) : L1 Z3 :=
  L1.mk (fun k => (wt2 k : ℂ) * cv (uw2 x) (uw2 y) k)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_cvw2_apply_le x y)
      (summable_pair_norm (L1.summable x) (L1.summable y)).prod)

/-- **`W²` is a Banach algebra:** `‖cvw2 x y‖ ≤ ‖x‖ ‖y‖`. -/
theorem norm_cvw2_le (x y : L1 Z3) : ‖cvw2 x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [cvw2, L1.norm_mk, ← tsum_tsum_pair_eq]
  exact Summable.tsum_le_tsum (norm_cvw2_apply_le x y)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_cvw2_apply_le x y)
      (summable_pair_norm (L1.summable x) (L1.summable y)).prod)
    (summable_pair_norm (L1.summable x) (L1.summable y)).prod

lemma cvw2_sub_left (x x' y : L1 Z3) : cvw2 (x - x') y = cvw2 x y - cvw2 x' y := by
  ext k
  simp only [cvw2, L1.mk_apply, uw2_sub, cv_sub_left, lp.coeFn_sub, Pi.sub_apply, mul_sub]

lemma cvw2_sub_right (x y y' : L1 Z3) : cvw2 x (y - y') = cvw2 x y - cvw2 x y' := by
  ext k
  simp only [cvw2, L1.mk_apply, uw2_sub, cv_sub_right, lp.coeFn_sub, Pi.sub_apply, mul_sub]

lemma cvw2_add_right (x y y' : L1 Z3) : cvw2 x (y + y') = cvw2 x y + cvw2 x y' := by
  have h := cvw2_sub_right x (y + y') y
  rw [add_sub_cancel_left] at h
  rw [h]; abel

lemma uw2_cvw2 (x y : L1 Z3) : uw2 (cvw2 x y) = cv (uw2 x) (uw2 y) := by
  ext k
  simp only [uw2_apply, cvw2, L1.mk_apply]
  have : (wt2 k : ℂ) ≠ 0 := by exact_mod_cast (wt2_pos k).ne'
  field_simp

/-! ### Conjugation -/

lemma summable_conjL (x : L1 Z3) : Summable fun k => ‖conj (x (-k))‖ := by
  simp only [RCLike.norm_conj]
  exact (L1.summable x).comp_injective neg_injective

/-- Conjugation of the function: `b ↦ conj b(−n)` (an isometry, also in the weighted form). -/
def conjL (x : L1 Z3) : L1 Z3 := L1.mk (fun k => conj (x (-k))) (summable_conjL x)

lemma conjL_apply (x : L1 Z3) (k : Z3) : conjL x k = conj (x (-k)) := rfl

lemma norm_conjL (x : L1 Z3) : ‖conjL x‖ = ‖x‖ := by
  rw [conjL, L1.norm_mk, L1.norm_eq]
  simp only [RCLike.norm_conj]
  exact (Equiv.neg Z3).tsum_eq (fun k => ‖x k‖)

lemma conjL_sub (x y : L1 Z3) : conjL (x - y) = conjL x - conjL y := by
  ext k; simp [conjL_apply]

lemma uw2_conjL (x : L1 Z3) : uw2 (conjL x) = conjL (uw2 x) := by
  ext k
  simp only [uw2_apply, conjL_apply, map_div₀, Complex.conj_ofReal, wt2_neg]

/-! ### Vector fields -/

/-- Vector coefficient families with the norm `Σⱼ ‖bⱼ‖`. -/
abbrev VC := PiLp 1 (fun _ : Fin 3 => L1 Z3)

lemma norm_VC (x : VC) : ‖x‖ = ∑ j, ‖x j‖ := PiLp.norm_eq_of_L1 x

lemma norm_VC_apply_le (x : VC) (j : Fin 3) : ‖x j‖ ≤ ‖x‖ := by
  rw [norm_VC]
  exact Finset.single_le_sum (f := fun j => ‖x j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

/-- The bilinear-sesquilinear dot product `x · ȳ` in the weighted algebra. -/
def dotc (x y : VC) : L1 Z3 := ∑ j, cvw2 (x j) (conjL (y j))

lemma norm_dotc_le (x y : VC) : ‖dotc x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [dotc]
  calc ‖∑ j, cvw2 (x j) (conjL (y j))‖ ≤ ∑ j, ‖cvw2 (x j) (conjL (y j))‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖x j‖ * ‖y‖ := by
        refine Finset.sum_le_sum fun j _ => (norm_cvw2_le _ _).trans ?_
        rw [norm_conjL]
        exact mul_le_mul_of_nonneg_left (norm_VC_apply_le y j) (norm_nonneg _)
    _ = ‖x‖ * ‖y‖ := by rw [← Finset.sum_mul, ← norm_VC]

lemma dotc_sub_left (x x' y : VC) : dotc (x - x') y = dotc x y - dotc x' y := by
  simp only [dotc, PiLp.sub_apply, cvw2_sub_left, Finset.sum_sub_distrib]

lemma dotc_sub_right (x y y' : VC) : dotc x (y - y') = dotc x y - dotc x y' := by
  simp only [dotc, PiLp.sub_apply, conjL_sub, cvw2_sub_right, Finset.sum_sub_distrib]

/-- `‖(a·b̄)c‖ ≤ ‖a‖‖b‖‖c‖` (componentwise products). -/
lemma norm_cub_le (s : L1 Z3) (c : VC) :
    ∑ l, ‖cvw2 s (c l)‖ ≤ ‖s‖ * ‖c‖ := by
  calc ∑ l, ‖cvw2 s (c l)‖ ≤ ∑ l, ‖s‖ * ‖c l‖ := Finset.sum_le_sum fun l _ => norm_cvw2_le _ _
    _ = ‖s‖ * ‖c‖ := by rw [← Finset.mul_sum, norm_VC]

/-! ### PEC reflections -/

/-- Componentwise PEC reflection: component `l` even in `nₗ`, odd in the other two. -/
def RV (x : VC) : VC := WithLp.toLp 1 fun l => Rm l (x l)

lemma RV_apply (x : VC) (l : Fin 3) : RV x l = Rm l (x l) := rfl

lemma norm_RV_le (x : VC) : ‖RV x‖ ≤ 8 * ‖x‖ := by
  rw [norm_VC, norm_VC, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => norm_Rm_le l (x l)

lemma RV_sub (x y : VC) : RV (x - y) = RV x - RV y := by
  ext1 l
  simp only [RV_apply, PiLp.sub_apply, Rm_sub]

/-- The PEC parity class `𝒫`: component `j` is even in `nⱼ` and odd in the other frequencies. -/
def IsPEC (x : VC) : Prop := ∀ j t k, x j (flipE t k) = sgnEx j t * x j k

lemma isPEC_RV (x : VC) : IsPEC (RV x) := fun j t k => by rw [RV_apply, Rm_flipE]

/-! ### The symbol `L(n) = (|n|² − k²)I − nnᵀ` and its inverse -/

/-- `|n|²`. -/
def sqn (n : Z3) : ℝ := ∑ i, ((n i : ℝ)) ^ 2

lemma sqn_nonneg (n : Z3) : 0 ≤ sqn n := by unfold sqn; positivity

/-- The symbol of `∇×∇× − k²` on `e^{in·x}`: `L(n) = (|n|² − k²)I − nnᵀ`. -/
def Lsym (k : ℝ) (n : Z3) (l m : Fin 3) : ℝ :=
  (if l = m then sqn n - k ^ 2 else 0) - (n l : ℝ) * n m

/-- The explicit inverse: `αI + (β − α) nnᵀ/|n|²`, `α = (|n|² − k²)⁻¹`, `β = −k⁻²`
(at `n = 0` this is `α I = −k⁻² I`). -/
def Linv (k : ℝ) (n : Z3) (l m : Fin 3) : ℝ :=
  (if l = m then (sqn n - k ^ 2)⁻¹ else 0) +
    (-(k ^ 2)⁻¹ - (sqn n - k ^ 2)⁻¹) * ((n l : ℝ) * n m / sqn n)

/-- **Gap.** If `k² = m + 1/2` with `m ∈ ℤ`, then `||n|² − k²| ≥ 1/2` for every `n ∈ ℤ³`. -/
lemma half_le_abs_sqn_sub {k : ℝ} (hk : ∃ m : ℤ, k ^ 2 = m + 1 / 2) (n : Z3) :
    1 / 2 ≤ |sqn n - k ^ 2| := by
  obtain ⟨m, hm⟩ := hk
  have hz : ∃ z : ℤ, sqn n = z := ⟨∑ i, n i ^ 2, by simp [sqn]⟩
  obtain ⟨z, hz⟩ := hz
  rw [hz, hm]
  rcases le_or_gt z m with h | h
  · have : (z : ℝ) ≤ m := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith
  · have : (m : ℝ) + 1 ≤ z := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith

/-- **Plant (resonance).** For `k² = 9` the gap fails at `n = (3,0,0)`. -/
lemma not_gap_nine : ¬ ∀ n : Z3, 1 / 2 ≤ |sqn n - 9| := by
  intro h
  have := h ![3, 0, 0]
  simp [sqn, Fin.sum_univ_three] at this
  norm_num at this

lemma sq_le_sqn (n : Z3) (i : Fin 3) : ((n i : ℝ)) ^ 2 ≤ sqn n :=
  Finset.single_le_sum (f := fun i => ((n i : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma abs_mul_le_sqn (n : Z3) (l m : Fin 3) : |(n l : ℝ) * n m| ≤ sqn n := by
  rw [abs_mul]
  nlinarith [sq_le_sqn n l, sq_le_sqn n m, sq_abs ((n l : ℝ)), sq_abs ((n m : ℝ)),
    sq_nonneg (|(n l : ℝ)| - |(n m : ℝ)|), sq_nonneg (|(n l : ℝ)| + |(n m : ℝ)|)]

lemma abs_div_sqn_le (n : Z3) (l m : Fin 3) : |(n l : ℝ) * n m / sqn n| ≤ 1 := by
  rcases (sqn_nonneg n).eq_or_lt with h | h
  · rw [← h, div_zero, abs_zero]; exact zero_le_one
  · rw [abs_div, abs_of_pos h, div_le_one h]; exact abs_mul_le_sqn n l m

lemma sqn_eq_zero {n : Z3} (h : sqn n = 0) (i : Fin 3) : (n i : ℝ) = 0 := by
  have := sq_le_sqn n i
  rw [h] at this
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))

/-- **`L(n) Linv(n) = I`** whenever `|n|² ≠ k²` and `k ≠ 0`. -/
theorem Lsym_mul_Linv {k : ℝ} (hk : k ≠ 0) {n : Z3} (hn : sqn n - k ^ 2 ≠ 0) (l p : Fin 3) :
    ∑ m, Lsym k n l m * Linv k n m p = if l = p then 1 else 0 := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  rcases (sqn_nonneg n).eq_or_lt with h0 | hpos
  · have hz : ∀ i, (n i : ℝ) = 0 := sqn_eq_zero h0.symm
    simp only [Lsym, Linv, ← h0, hz, mul_zero, div_zero, sub_zero, add_zero,
      Fin.sum_univ_three]
    fin_cases l <;> fin_cases p <;> simp <;> field_simp
  · have hs : sqn n = (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2 := by
      simp [sqn, Fin.sum_univ_three]
    have hs0 : sqn n ≠ 0 := hpos.ne'
    simp only [Lsym, Linv, Fin.sum_univ_three]
    fin_cases l <;> fin_cases p <;> simp <;> field_simp <;> rw [hs] <;> ring

/-- `c_k = 8 + 3/k²`. -/
def ck (k : ℝ) : ℝ := 8 + 3 / k ^ 2

lemma ck_pos (k : ℝ) : 0 < ck k := by unfold ck; positivity

/-- Entry bound of `Linv` under the gap. -/
lemma abs_Linv_le {k : ℝ} {n : Z3} (hg : 1 / 2 ≤ |sqn n - k ^ 2|) (l m : Fin 3) :
    |Linv k n l m| ≤ (if l = m then 2 else 0) + (2 + 1 / k ^ 2) := by
  have hα : |(sqn n - k ^ 2)⁻¹| ≤ 2 := by
    rw [abs_inv]
    have hp : 0 < |sqn n - k ^ 2| := by linarith
    rw [inv_le_comm₀ hp (by norm_num)]; linarith
  have hβ : |-(k ^ 2)⁻¹ - (sqn n - k ^ 2)⁻¹| ≤ 2 + 1 / k ^ 2 := by
    calc |-(k ^ 2)⁻¹ - (sqn n - k ^ 2)⁻¹| ≤ |-(k ^ 2)⁻¹| + |(sqn n - k ^ 2)⁻¹| := abs_sub _ _
      _ ≤ 1 / k ^ 2 + 2 := by
          gcongr
          rw [abs_neg, abs_inv, abs_of_nonneg (sq_nonneg k), one_div]
      _ = 2 + 1 / k ^ 2 := by ring
  unfold Linv
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · exact hα
    · simp
  · rw [abs_mul]
    calc |-(k ^ 2)⁻¹ - (sqn n - k ^ 2)⁻¹| * |(n l : ℝ) * n m / sqn n|
        ≤ (2 + 1 / k ^ 2) * 1 :=
          mul_le_mul hβ (abs_div_sqn_le n l m) (abs_nonneg _) (by positivity)
      _ = 2 + 1 / k ^ 2 := mul_one _

/-- Column sums of `Linv` are at most `c_k`. -/
lemma sum_abs_Linv_le {k : ℝ} {n : Z3} (hg : 1 / 2 ≤ |sqn n - k ^ 2|) (m : Fin 3) :
    ∑ l, |Linv k n l m| ≤ ck k := by
  calc ∑ l, |Linv k n l m| ≤ ∑ l, ((if l = m then 2 else 0) + (2 + 1 / k ^ 2)) :=
        Finset.sum_le_sum fun l _ => abs_Linv_le hg l m
    _ = ck k := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ m]
        simp [ck]; ring

/-- Entry bound used for summability (no gap needed in the statement, only in the bound). -/
lemma abs_Linv_le' {k : ℝ} {n : Z3} (hg : 1 / 2 ≤ |sqn n - k ^ 2|) (l m : Fin 3) :
    |Linv k n l m| ≤ ck k := by
  refine (abs_Linv_le hg l m).trans ?_
  have : 0 ≤ 1 / k ^ 2 := by positivity
  have e : 3 / k ^ 2 = 3 * (1 / k ^ 2) := by ring
  unfold ck; rw [e]; split_ifs <;> linarith

/-- Parity: `Linv(σn)ₗₘ = σₗσₘ Linv(n)ₗₘ`. -/
lemma Linv_flipE (k : ℝ) (t : Fin 3 → Bool) (n : Z3) (l m : Fin 3) :
    Linv k (flipE t n) l m = (sg (t l) : ℝ) * sg (t m) * Linv k n l m := by
  have hsq : sqn (flipE t n) = sqn n := by
    simp only [sqn, flipE_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases t i <;> simp [sg]
  simp only [Linv, hsq, flipE_apply]
  by_cases h : l = m
  · subst h
    simp only [ite_true]
    push_cast
    cases t l <;> simp [sg]
  · simp only [h, ite_false]
    push_cast
    ring

/-! ### The multiplier `L⁻¹` on vector coefficient families -/

/-- The data of the forward map: wave number with its gap, and the weighted coefficient families
of `χ`, of `χv` (componentwise) and of `q`. -/
structure KFwdData where
  k : ℝ
  hk : 0 < k
  hgap : ∀ n : Z3, 1 / 2 ≤ |sqn n - k ^ 2|
  chi : L1 Z3
  V : VC
  qt : L1 Z3

variable (d : KFwdData)

lemma norm_LinvV_term_le (x : VC) (l : Fin 3) (n : Z3) :
    ‖∑ m, (Linv d.k n l m : ℂ) * x m n‖ ≤ ck d.k * ∑ m, ‖x m n‖ := by
  calc ‖∑ m, (Linv d.k n l m : ℂ) * x m n‖ ≤ ∑ m, ‖(Linv d.k n l m : ℂ) * x m n‖ := norm_sum_le _ _
    _ ≤ ∑ m, ck d.k * ‖x m n‖ := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_Linv_le' (d.hgap n) l m) (norm_nonneg _)
    _ = ck d.k * ∑ m, ‖x m n‖ := by rw [Finset.mul_sum]

lemma summable_sum_norm (x : VC) : Summable fun n => ∑ m, ‖x m n‖ :=
  summable_sum fun m _ => L1.summable (x m)

/-- The multiplier `(L⁻¹ x)ₗ(n) = Σₘ Linv(n)ₗₘ xₘ(n)`. -/
def LinvV (x : VC) : VC :=
  WithLp.toLp 1 fun l => L1.mk (fun n => ∑ m, (Linv d.k n l m : ℂ) * x m n)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_LinvV_term_le d x l)
      ((summable_sum_norm x).mul_left _))

lemma LinvV_apply (x : VC) (l : Fin 3) (n : Z3) :
    LinvV d x l n = ∑ m, (Linv d.k n l m : ℂ) * x m n := rfl

/-- **`‖L⁻¹ x‖ ≤ c_k ‖x‖`.** -/
theorem norm_LinvV_le (x : VC) : ‖LinvV d x‖ ≤ ck d.k * ‖x‖ := by
  have hrow : ∀ l, Summable fun n => ‖LinvV d x l n‖ := fun l => L1.summable _
  have hcol : ∀ m, Summable fun n => ‖x m n‖ := fun m => L1.summable _
  have key : ∀ n, ∑ l, ‖LinvV d x l n‖ ≤ ck d.k * ∑ m, ‖x m n‖ := by
    intro n
    calc ∑ l, ‖LinvV d x l n‖ ≤ ∑ l, ∑ m, |Linv d.k n l m| * ‖x m n‖ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [LinvV_apply]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          congr 1 with m
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = ∑ m, (∑ l, |Linv d.k n l m|) * ‖x m n‖ := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ ≤ ∑ m, ck d.k * ‖x m n‖ :=
          Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right (sum_abs_Linv_le (d.hgap n) m) (norm_nonneg _)
      _ = ck d.k * ∑ m, ‖x m n‖ := by rw [Finset.mul_sum]
  rw [norm_VC, norm_VC]
  simp_rw [L1.norm_eq]
  rw [← Summable.tsum_finsetSum (fun l _ => hrow l), ← Summable.tsum_finsetSum (fun m _ => hcol m),
    ← tsum_mul_left]
  exact Summable.tsum_le_tsum key (summable_sum fun l _ => hrow l)
    ((summable_sum fun m _ => hcol m).mul_left _)

lemma LinvV_sub (x y : VC) : LinvV d (x - y) = LinvV d x - LinvV d y := by
  ext1 l; ext n
  simp only [LinvV_apply, PiLp.sub_apply, lp.coeFn_sub, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

lemma LinvV_neg (x : VC) : LinvV d (-x) = -LinvV d x := by
  ext1 l; ext n
  simp only [LinvV_apply, PiLp.neg_apply, lp.coeFn_neg, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]

lemma sg_sg_sgnEx (l m : Fin 3) (t : Fin 3 → Bool) :
    ((sg (t l) : ℤ) : ℂ) * ((sg (t m) : ℤ) : ℂ) * sgnEx m t = sgnEx l t := by
  have hl := sg_mul_sgnEx l t
  have hm := sg_mul_sgnEx m t
  have hll : ((sg (t l) : ℤ) : ℂ) * ((sg (t l) : ℤ) : ℂ) = 1 := by cases t l <;> simp [sg]
  calc ((sg (t l) : ℤ) : ℂ) * ((sg (t m) : ℤ) : ℂ) * sgnEx m t
      = ((sg (t l) : ℤ) : ℂ) * sgnProd t := by rw [mul_assoc, hm]
    _ = ((sg (t l) : ℤ) : ℂ) * (((sg (t l) : ℤ) : ℂ) * sgnEx l t) := by rw [hl]
    _ = sgnEx l t := by rw [← mul_assoc, hll, one_mul]

/-- `L⁻¹` preserves the PEC parities. -/
theorem isPEC_LinvV {x : VC} (hx : IsPEC x) : IsPEC (LinvV d x) := by
  intro l t n
  simp only [LinvV_apply, hx _ t n, Linv_flipE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  rw [← sg_sg_sgnEx l m t]
  ring

/-! ### The forward map `Φ` -/

/-- `χu = χv + χ·a` (componentwise, weighted). -/
def UK (a : VC) : VC := WithLp.toLp 1 fun j => d.V j + cvw2 d.chi (a j)

lemma UK_apply (a : VC) (j : Fin 3) : UK d a j = d.V j + cvw2 d.chi (a j) := rfl

/-- The Kerr term `q (U·Ū) U`. -/
def FK (a : VC) : VC :=
  WithLp.toLp 1 fun l => cvw2 d.qt (cvw2 (dotc (UK d a) (UK d a)) (UK d a l))

lemma FK_apply (a : VC) (l : Fin 3) :
    FK d a l = cvw2 d.qt (cvw2 (dotc (UK d a) (UK d a)) (UK d a l)) := rfl

/-- `Φ(a) = −L⁻¹ RV[q (U·Ū) U]`. -/
def PhiK (a : VC) : VC := -LinvV d (RV (FK d a))

theorem isPEC_PhiK (a : VC) : IsPEC (PhiK d a) := by
  intro l t n
  have h := isPEC_LinvV d (isPEC_RV (FK d a)) l t n
  simp only [PhiK, PiLp.neg_apply, lp.coeFn_neg, Pi.neg_apply, h, mul_neg]

section estimates

variable {d} {cχ m Λ : ℝ}

lemma norm_UK_le (hχ : ‖d.chi‖ ≤ cχ) (hV : ‖d.V‖ ≤ m) (a : VC) :
    ‖UK d a‖ ≤ m + cχ * ‖a‖ := by
  rw [norm_VC]
  calc ∑ j, ‖UK d a j‖ ≤ ∑ j, (‖d.V j‖ + cχ * ‖a j‖) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [UK_apply]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        exact (norm_cvw2_le _ _).trans (mul_le_mul_of_nonneg_right hχ (norm_nonneg _))
    _ = ‖d.V‖ + cχ * ‖a‖ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, norm_VC, norm_VC]
    _ ≤ m + cχ * ‖a‖ := by linarith

lemma norm_UK_sub_le (hχ : ‖d.chi‖ ≤ cχ) (a b : VC) :
    ‖UK d a - UK d b‖ ≤ cχ * ‖a - b‖ := by
  rw [norm_VC, norm_VC, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [PiLp.sub_apply, UK_apply, UK_apply, add_sub_add_left_eq_sub, ← cvw2_sub_right,
    PiLp.sub_apply]
  exact (norm_cvw2_le _ _).trans (mul_le_mul_of_nonneg_right hχ (norm_nonneg _))

lemma norm_FK_le (hq : ‖d.qt‖ ≤ Λ) {s : ℝ} {a : VC} (hU : ‖UK d a‖ ≤ s) :
    ‖FK d a‖ ≤ Λ * s ^ 3 := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hU
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hq
  rw [norm_VC]
  calc ∑ l, ‖FK d a l‖ ≤ ∑ l, Λ * ‖cvw2 (dotc (UK d a) (UK d a)) (UK d a l)‖ := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [FK_apply]
        exact (norm_cvw2_le _ _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    _ = Λ * ∑ l, ‖cvw2 (dotc (UK d a) (UK d a)) (UK d a l)‖ := by rw [Finset.mul_sum]
    _ ≤ Λ * (‖dotc (UK d a) (UK d a)‖ * ‖UK d a‖) :=
        mul_le_mul_of_nonneg_left (norm_cub_le _ _) hΛ
    _ ≤ Λ * ((s * s) * s) := by
        gcongr
        exact (norm_dotc_le _ _).trans (mul_le_mul hU hU (norm_nonneg _) hs)
    _ = Λ * s ^ 3 := by ring

/-- The algebra identity `(x·x̄)x − (y·ȳ)y = ((x−y)·x̄)x + (y·(x̄−ȳ))x + (y·ȳ)(x−y)`. -/
lemma cub_sub (X Y : VC) (l : Fin 3) :
    cvw2 (dotc X X) (X l) - cvw2 (dotc Y Y) (Y l) =
      cvw2 (dotc (X - Y) X) (X l) + cvw2 (dotc Y (X - Y)) (X l) +
        cvw2 (dotc Y Y) ((X - Y) l) := by
  rw [dotc_sub_left, dotc_sub_right, PiLp.sub_apply, cvw2_sub_left, cvw2_sub_left,
    cvw2_sub_right]
  abel

lemma norm_FK_sub_le (hq : ‖d.qt‖ ≤ Λ) {s : ℝ} {a b : VC} (ha : ‖UK d a‖ ≤ s)
    (hb : ‖UK d b‖ ≤ s) : ‖FK d a - FK d b‖ ≤ 3 * Λ * s ^ 2 * ‖UK d a - UK d b‖ := by
  have hs : 0 ≤ s := (norm_nonneg _).trans ha
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hq
  set X := UK d a
  set Y := UK d b
  set D := X - Y
  have hD : ∀ l, FK d a l - FK d b l = cvw2 d.qt (cvw2 (dotc D X) (X l)) +
      cvw2 d.qt (cvw2 (dotc Y D) (X l)) + cvw2 d.qt (cvw2 (dotc Y Y) (D l)) := by
    intro l
    rw [FK_apply, FK_apply, ← cvw2_sub_right, cub_sub, ← cvw2_add_right, ← cvw2_add_right]
  rw [norm_VC]
  simp_rw [PiLp.sub_apply, hD]
  calc ∑ l, ‖cvw2 d.qt (cvw2 (dotc D X) (X l)) + cvw2 d.qt (cvw2 (dotc Y D) (X l)) +
        cvw2 d.qt (cvw2 (dotc Y Y) (D l))‖
      ≤ ∑ l, (Λ * ‖cvw2 (dotc D X) (X l)‖ + Λ * ‖cvw2 (dotc Y D) (X l)‖ +
          Λ * ‖cvw2 (dotc Y Y) (D l)‖) := by
        refine Finset.sum_le_sum fun l _ => ?_
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ?_ ?_)) ?_) <;>
        exact (norm_cvw2_le _ _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    _ = Λ * (∑ l, ‖cvw2 (dotc D X) (X l)‖) + Λ * (∑ l, ‖cvw2 (dotc Y D) (X l)‖) +
          Λ * (∑ l, ‖cvw2 (dotc Y Y) (D l)‖) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ Λ * (‖dotc D X‖ * ‖X‖) + Λ * (‖dotc Y D‖ * ‖X‖) + Λ * (‖dotc Y Y‖ * ‖D‖) := by
        gcongr <;> exact norm_cub_le _ _
    _ ≤ Λ * ((‖D‖ * s) * s) + Λ * ((s * ‖D‖) * s) + Λ * ((s * s) * ‖D‖) := by
        have h1 := norm_dotc_le D X
        have h2 := norm_dotc_le Y D
        have h3 := norm_dotc_le Y Y
        have hD0 := norm_nonneg D
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_left ha hD0)
        · exact h2.trans (mul_le_mul_of_nonneg_right hb hD0)
        · exact h3.trans (mul_le_mul hb hb (norm_nonneg _) hs)
    _ = 3 * Λ * s ^ 2 * ‖D‖ := by ring

lemma norm_PhiK_le (hq : ‖d.qt‖ ≤ Λ) {s : ℝ} {a : VC} (hU : ‖UK d a‖ ≤ s) :
    ‖PhiK d a‖ ≤ 8 * ck d.k * Λ * s ^ 3 := by
  rw [PhiK, norm_neg]
  calc ‖LinvV d (RV (FK d a))‖ ≤ ck d.k * ‖RV (FK d a)‖ := norm_LinvV_le d _
    _ ≤ ck d.k * (8 * (Λ * s ^ 3)) := by
        gcongr
        · exact (ck_pos _).le
        · exact (norm_RV_le _).trans (by gcongr; exact norm_FK_le hq hU)
    _ = 8 * ck d.k * Λ * s ^ 3 := by ring

lemma norm_PhiK_sub_le (hq : ‖d.qt‖ ≤ Λ) (hχ : ‖d.chi‖ ≤ cχ) {s : ℝ} {a b : VC}
    (ha : ‖UK d a‖ ≤ s) (hb : ‖UK d b‖ ≤ s) :
    ‖PhiK d a - PhiK d b‖ ≤ 24 * ck d.k * Λ * cχ * s ^ 2 * ‖a - b‖ := by
  have hs : 0 ≤ s := (norm_nonneg _).trans ha
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hq
  have hc : 0 ≤ cχ := (norm_nonneg _).trans hχ
  have e : PhiK d a - PhiK d b = -LinvV d (RV (FK d a - FK d b)) := by
    rw [PhiK, PhiK, RV_sub, LinvV_sub]; abel
  rw [e, norm_neg]
  calc ‖LinvV d (RV (FK d a - FK d b))‖ ≤ ck d.k * ‖RV (FK d a - FK d b)‖ := norm_LinvV_le d _
    _ ≤ ck d.k * (8 * (3 * Λ * s ^ 2 * (cχ * ‖a - b‖))) := by
        gcongr
        · exact (ck_pos _).le
        · refine (norm_RV_le _).trans ?_
          gcongr
          exact (norm_FK_sub_le hq ha hb).trans (by gcongr; exact norm_UK_sub_le hχ a b)
    _ = 24 * ck d.k * Λ * cχ * s ^ 2 * ‖a - b‖ := by ring

end estimates

/-- **Prop. F_K (i), coefficient form.** If `‖χ‖ ≤ c_χ`, `‖V‖ ≤ m`, `‖q‖ ≤ Λ` and
`c_k Λ c_χ m² ≤ 1/64`, then `Φ` has a fixed point `a` with `‖a‖ ≤ 16 c_k Λ m³`; it is a
`37.5/64`-contraction on that ball. -/
theorem exists_fixedPoint_PhiK {cχ m Λ : ℝ} (hχ : ‖d.chi‖ ≤ cχ) (hV : ‖d.V‖ ≤ m)
    (hq : ‖d.qt‖ ≤ Λ) (hsmall : ck d.k * Λ * cχ * m ^ 2 ≤ 1 / 64) :
    ∃ a : VC, ‖a‖ ≤ 16 * ck d.k * Λ * m ^ 3 ∧ PhiK d a = a := by
  set r := 16 * ck d.k * Λ * m ^ 3 with hr
  have hck := ck_pos d.k
  have hc0 : 0 ≤ cχ := (norm_nonneg _).trans hχ
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hV
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hq
  have hr0 : 0 ≤ r := by positivity
  have hcr : cχ * r ≤ m / 4 := by
    have : cχ * r = 16 * (ck d.k * Λ * cχ * m ^ 2) * m := by rw [hr]; ring
    rw [this]; nlinarith
  have hB : ∀ a : VC, ‖a‖ ≤ r → ‖UK d a‖ ≤ 5 / 4 * m := fun a ha =>
    (norm_UK_le hχ hV a).trans (by nlinarith)
  set s : Set VC := Metric.closedBall 0 r
  have hsf : Set.MapsTo (PhiK d) s s := by
    intro a ha
    simp only [s, Metric.mem_closedBall, dist_zero_right] at ha ⊢
    refine (norm_PhiK_le hq (hB a ha)).trans ?_
    rw [hr]
    have : (5 / 4 * m) ^ 3 = 125 / 64 * m ^ 3 := by ring
    rw [this]
    nlinarith [pow_nonneg hm0 3, mul_nonneg hck.le hΛ]
  have hK : 24 * ck d.k * Λ * cχ * (5 / 4 * m) ^ 2 ≤ 75 / 128 := by
    have : 24 * ck d.k * Λ * cχ * (5 / 4 * m) ^ 2 = 37.5 * (ck d.k * Λ * cχ * m ^ 2) := by ring
    rw [this]; linarith
  have hcon : ContractingWith (75 / 128 : NNReal) (hsf.restrict (PhiK d) s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx : ‖(x : VC)‖ ≤ r := by
      have := x.2; simp only [s, Metric.mem_closedBall, dist_zero_right] at this; exact this
    have hy : ‖(y : VC)‖ ≤ r := by
      have := y.2; simp only [s, Metric.mem_closedBall, dist_zero_right] at this; exact this
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [Set.MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_ofNat]
    calc ‖PhiK d x - PhiK d y‖ ≤ 24 * ck d.k * Λ * cχ * (5 / 4 * m) ^ 2 * ‖(x : VC) - y‖ :=
          norm_PhiK_sub_le hq hχ (hB x hx) (hB y hy)
      _ ≤ 75 / 128 * ‖(x : VC) - y‖ := by gcongr
  have h0s : (0 : VC) ∈ s := Metric.mem_closedBall_self hr0
  obtain ⟨a, has, hfix, -⟩ := hcon.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsf
    h0s (edist_ne_top _ _)
  refine ⟨a, ?_, hfix⟩
  simpa only [s, Metric.mem_closedBall, dist_zero_right] using has

end MathlibExt.Analysis.Scattering.KerrMaxwellForward3D
