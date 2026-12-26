/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuadGradForward3D

/-!
# Forward problem for `−∇·((I + Σₖ uᵏAₖ(x))∇u) = 0` on the cube, coefficient layer (rung R1)

Rung R1 (kill test) of the quasilinear tensor line (`quasilin-tensor-stab-3d/PAPER_STEP.md`, §3,
Prop. F′), in coefficient space. It reuses the `ℓ¹` layer of the quadratic-gradient line
(`QuadGradForward3D`, #1419) and works in **weighted representations**:

* a function `f` with `Σ (1+|k|₁)|f̂_k| < ∞` (the Wiener space `W¹`) is stored as
  `b_k = (1+|k|₁) f̂_k ∈ ℓ¹`; products become `cvw` (`norm_cvw_le`: `‖cvw x y‖ ≤ ‖x‖‖y‖`,
  from `1+|k|₁ ≤ (1+|l|₁)(1+|k−l|₁)`);
* the unknown `w ∈ X₂` is stored as `a_k = (1+|k|₁)|k|₁ ŵ_k`, so `‖a‖₁ = ‖w‖_{X₂}`; then
  `w ↦ a/|k|₁`, `∂ⱼw ↦ i kⱼ a/|k|₁` (both of norm `≤ 1`, `DopT`);
* `G∂ᵢ`: the `X₂` form of `ŵ = i kᵢ ĥ/|k|²` is the multiplier `|k|₁ kᵢ/|k|²` (norm `≤ √3`, `mG`);
* mixed reflections `Rm i` (even in `kᵢ`, odd in the other two), norm `≤ 8`.

Main result `exists_fixedPoint_PhiT`: with `‖χ‖ ≤ c_χ`, data of size `≤ m ≤ 1/3`,
`Σᵢⱼ ‖(Aₖ)ᵢⱼ‖ ≤ Λ` for every `k` and `128√3 Λ c_χ m ≤ 1`, the map `Φ` has a fixed point of norm
`≤ 64√3 Λ m²` (ratio `9/16`). `N` does not enter the constants.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace MathlibExt.Analysis.Scattering.QuasiTensorForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D

/-! ### The weight `1 + |k|₁` and the weighted product -/

/-- The weight `1 + |k|₁`. -/
def wt (k : Z3) : ℝ := 1 + k1 k

lemma one_le_wt (k : Z3) : 1 ≤ wt k := by unfold wt; linarith [k1_nonneg k]

lemma wt_pos (k : Z3) : 0 < wt k := by linarith [one_le_wt k]

lemma k1_add_le (l m : Z3) : k1 (l + m) ≤ k1 l + k1 m := by
  unfold k1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.add_apply, Int.cast_add]
  exact abs_add_le _ _

lemma wt_le_mul (k l : Z3) : wt k ≤ wt l * wt (k - l) := by
  have h := k1_add_le l (k - l)
  rw [add_sub_cancel] at h
  unfold wt
  nlinarith [k1_nonneg l, k1_nonneg (k - l)]

/-- Unweighting `b ↦ b/(1+|k|₁)` (norm non-increasing). -/
def uwL (x : L1 Z3) : L1 Z3 :=
  L1.mk (fun k => x k / (wt k : ℂ))
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wt_pos k)]
        exact div_le_self (norm_nonneg _) (one_le_wt k))
      (L1.summable x))

lemma norm_uwL_apply (x : L1 Z3) (k : Z3) : ‖uwL x k‖ = ‖x k‖ / wt k := by
  simp only [uwL, L1.mk_apply]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wt_pos k)]

lemma uwL_sub (x y : L1 Z3) : uwL (x - y) = uwL x - uwL y := by
  ext k; simp [uwL, sub_div]

lemma norm_cvw_apply_le (x y : L1 Z3) (k : Z3) :
    ‖(wt k : ℂ) * cv (uwL x) (uwL y) k‖ ≤ ∑' l, ‖x l‖ * ‖y (k - l)‖ := by
  have hs : Summable fun l => ‖x l‖ * ‖y (k - l)‖ :=
    (summable_pair_norm (L1.summable x) (L1.summable y)).prod_factor k
  have hs2 : Summable fun l => ‖uwL x l‖ * ‖uwL y (k - l)‖ :=
    (summable_pair_norm (L1.summable (uwL x)) (L1.summable (uwL y))).prod_factor k
  have h1 : ‖cv (uwL x) (uwL y) k‖ ≤ ∑' l, ‖uwL x l‖ * ‖uwL y (k - l)‖ :=
    norm_conv_le (L1.summable (uwL x)) (L1.summable (uwL y)) k
  have key : ∀ l, wt k * (‖uwL x l‖ * ‖uwL y (k - l)‖) ≤ ‖x l‖ * ‖y (k - l)‖ := by
    intro l
    rw [norm_uwL_apply, norm_uwL_apply]
    have hl := wt_pos l
    have hkl := wt_pos (k - l)
    have hw := wt_le_mul k l
    have e : wt k * (‖x l‖ / wt l * (‖y (k - l)‖ / wt (k - l))) =
        ‖x l‖ * ‖y (k - l)‖ * (wt k / (wt l * wt (k - l))) := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hw)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wt_pos k)]
  calc wt k * ‖cv (uwL x) (uwL y) k‖ ≤ wt k * ∑' l, ‖uwL x l‖ * ‖uwL y (k - l)‖ :=
        mul_le_mul_of_nonneg_left h1 (wt_pos k).le
    _ = ∑' l, wt k * (‖uwL x l‖ * ‖uwL y (k - l)‖) := tsum_mul_left.symm
    _ ≤ ∑' l, ‖x l‖ * ‖y (k - l)‖ := Summable.tsum_le_tsum key (hs2.mul_left _) hs

lemma tsum_tsum_pair_eq (x y : L1 Z3) :
    ∑' k, ∑' l, ‖x l‖ * ‖y (k - l)‖ = ‖x‖ * ‖y‖ := by
  have hc := L1.summable x
  have hd := L1.summable y
  have hP := summable_pair_norm hc hd
  rw [L1.norm_eq x, L1.norm_eq y]
  calc ∑' k, ∑' l, ‖x l‖ * ‖y (k - l)‖
      = ∑' p : Z3 × Z3, ‖x p.2‖ * ‖y (p.1 - p.2)‖ := (hP.tsum_prod' fun k => hP.prod_factor k).symm
    _ = ∑' p : Z3 × Z3, ‖x p.1‖ * ‖y p.2‖ := by
        rw [← (convEquiv (ι := Z3)).tsum_eq]
        congr 1 with p
        simp [convEquiv]
    _ = (∑' l, ‖x l‖) * ∑' m, ‖y m‖ :=
        (tsum_mul_tsum_of_summable_norm (R := ℝ) (f := fun l => ‖x l‖) (g := fun m => ‖y m‖)
          (by simpa using hc) (by simpa using hd)).symm

/-- The product in the weighted representation: `cvw x y = wt · ((x/wt) ⋆ (y/wt))`. -/
def cvw (x y : L1 Z3) : L1 Z3 :=
  L1.mk (fun k => (wt k : ℂ) * cv (uwL x) (uwL y) k)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_cvw_apply_le x y)
      (summable_pair_norm (L1.summable x) (L1.summable y)).prod)

/-- **The weighted Wiener space is a Banach algebra:** `‖cvw x y‖ ≤ ‖x‖ ‖y‖`. -/
theorem norm_cvw_le (x y : L1 Z3) : ‖cvw x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [cvw, L1.norm_mk, ← tsum_tsum_pair_eq]
  exact Summable.tsum_le_tsum (norm_cvw_apply_le x y)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_cvw_apply_le x y)
      (summable_pair_norm (L1.summable x) (L1.summable y)).prod)
    (summable_pair_norm (L1.summable x) (L1.summable y)).prod

lemma cvw_sub_left (x x' y : L1 Z3) : cvw (x - x') y = cvw x y - cvw x' y := by
  ext k
  simp only [cvw, L1.mk_apply, uwL_sub, cv_sub_left, lp.coeFn_sub, Pi.sub_apply, mul_sub]

lemma cvw_sub_right (x y y' : L1 Z3) : cvw x (y - y') = cvw x y - cvw x y' := by
  ext k
  simp only [cvw, L1.mk_apply, uwL_sub, cv_sub_right, lp.coeFn_sub, Pi.sub_apply, mul_sub]

lemma norm_cvw_sub_cvw_le (u v u' v' : L1 Z3) :
    ‖cvw u v - cvw u' v'‖ ≤ ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖ := by
  have h : cvw u v - cvw u' v' = cvw (u - u') v + cvw u' (v - v') := by
    rw [cvw_sub_left, cvw_sub_right]; abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_cvw_le _ _) (norm_cvw_le _ _))

/-- Powers `x^(n+1)` in the weighted algebra. -/
def pwS (x : L1 Z3) : ℕ → L1 Z3
  | 0 => x
  | n + 1 => cvw x (pwS x n)

lemma norm_pwS_le (x : L1 Z3) (n : ℕ) : ‖pwS x n‖ ≤ ‖x‖ ^ (n + 1) := by
  induction n with
  | zero => simp [pwS]
  | succ n ih =>
    calc ‖pwS x (n + 1)‖ = ‖cvw x (pwS x n)‖ := rfl
      _ ≤ ‖x‖ * ‖pwS x n‖ := norm_cvw_le _ _
      _ ≤ ‖x‖ * ‖x‖ ^ (n + 1) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖x‖ ^ (n + 1 + 1) := (pow_succ' _ _).symm

lemma norm_pwS_sub_le {x y : L1 Z3} {s : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) (n : ℕ) :
    ‖pwS x n - pwS y n‖ ≤ (n + 1) * s ^ n * ‖x - y‖ := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hx
  induction n with
  | zero => simp [pwS]
  | succ n ih =>
    calc ‖pwS x (n + 1) - pwS y (n + 1)‖ = ‖cvw x (pwS x n) - cvw y (pwS y n)‖ := rfl
      _ ≤ ‖x - y‖ * ‖pwS x n‖ + ‖y‖ * ‖pwS x n - pwS y n‖ := norm_cvw_sub_cvw_le _ _ _ _
      _ ≤ ‖x - y‖ * s ^ (n + 1) + s * ((n + 1) * s ^ n * ‖x - y‖) := by
          gcongr
          · exact (norm_pwS_le x n).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
      _ = ((n + 1 : ℕ) + 1) * s ^ (n + 1) * ‖x - y‖ := by push_cast; ring

/-! ### Multipliers and mixed reflections -/

lemma one_le_k1 {k : Z3} (hk : k ≠ 0) : 1 ≤ k1 k := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h; exact hk (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by
    have := Int.one_le_abs hi; exact_mod_cast this
  exact h1.trans (Finset.single_le_sum (f := fun j => |(k j : ℝ)|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i))

lemma abs_le_k1 (k : Z3) (i : Fin 3) : |(k i : ℝ)| ≤ k1 k :=
  Finset.single_le_sum (f := fun j => |(k j : ℝ)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

lemma k1_le_sqrt3_kn (k : Z3) : k1 k ≤ √3 * kn k := by
  have h2 : k1 k ^ 2 ≤ 3 * kn k ^ 2 := by
    rw [kn, Real.sq_sqrt (by positivity), k1]
    simp only [Fin.sum_univ_three]
    have e0 := sq_abs ((k 0 : ℝ)); have e1 := sq_abs ((k 1 : ℝ)); have e2 := sq_abs ((k 2 : ℝ))
    nlinarith [sq_nonneg (|(k 0 : ℝ)| - |(k 1 : ℝ)|), sq_nonneg (|(k 1 : ℝ)| - |(k 2 : ℝ)|),
      sq_nonneg (|(k 0 : ℝ)| - |(k 2 : ℝ)|)]
  have hk : 0 ≤ kn k := Real.sqrt_nonneg _
  have := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (k1_nonneg k), Real.sqrt_mul (by norm_num), Real.sqrt_sq hk] at this

/-- `1/|k|₁` (`0` at `k = 0`): from the `X₂` form of `w` to the `W¹` form of `w`. -/
def m0 (k : Z3) : ℂ := if k = 0 then 0 else ((1 / k1 k : ℝ) : ℂ)

lemma norm_m0_le (k : Z3) : ‖m0 k‖ ≤ 1 := by
  unfold m0
  split_ifs with hk
  · simp
  · have h1 := one_le_k1 hk
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_le_one (by linarith)).2 h1

/-- `i kⱼ/|k|₁` (`0` at `k = 0`): from the `X₂` form of `w` to the `W¹` form of `∂ⱼw`. -/
def mD (j : Fin 3) (k : Z3) : ℂ := if k = 0 then 0 else Complex.I * ((k j / k1 k : ℝ) : ℂ)

lemma norm_mD_le (j : Fin 3) (k : Z3) : ‖mD j k‖ ≤ 1 := by
  unfold mD
  split_ifs with hk
  · simp
  · have h1 := one_le_k1 hk
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by linarith : (0 : ℝ) < k1 k)]
    exact (div_le_one (by linarith)).2 (abs_le_k1 k j)

/-- `i |k|₁ kᵢ/(√3 |k|²)` (`0` at `k = 0`): `G∂ᵢ` from the `W¹` form of `h` to the `X₂` form
of `w = G∂ᵢh`, divided by `√3`. -/
def mG (i : Fin 3) (k : Z3) : ℂ :=
  if k = 0 then 0 else Complex.I * ((k1 k * k i / kn k ^ 2 / √3 : ℝ) : ℂ)

lemma norm_mG_le (i : Fin 3) (k : Z3) : ‖mG i k‖ ≤ 1 := by
  unfold mG
  split_ifs with hk
  · simp
  · have h1 := one_le_kn hk
    have hkn : 0 < kn k := by linarith
    have h3 : (0 : ℝ) < √3 := by positivity
    have hb : |k1 k * (k i : ℝ)| ≤ kn k ^ 2 * √3 := by
      rw [abs_mul, abs_of_nonneg (k1_nonneg k)]
      calc k1 k * |(k i : ℝ)| ≤ (√3 * kn k) * kn k :=
            mul_le_mul (k1_le_sqrt3_kn k) (abs_le_kn k i) (abs_nonneg _) (by positivity)
        _ = kn k ^ 2 * √3 := by ring
    have hp : 0 < kn k ^ 2 * √3 := mul_pos (pow_pos hkn 2) h3
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, div_div, abs_div,
      abs_of_pos hp, div_le_one hp]
    exact hb

/-- `Π_{l ≠ i} σ_l`. -/
def sgnEx (i : Fin 3) (s : Fin 3 → Bool) : ℂ := ∏ l ∈ Finset.univ.erase i, ((sg (s l) : ℤ) : ℂ)

lemma norm_sgnEx (i : Fin 3) (s : Fin 3 → Bool) : ‖sgnEx i s‖ = 1 := by
  rw [sgnEx, norm_prod]
  refine Finset.prod_eq_one fun l _ => ?_
  cases s l <;> simp [sg]

/-- Mixed reflection (even in `kᵢ`, odd in the others): `(Rm i b)_k = Σ_σ (Π_{l≠i}σ_l) b_{σk}`. -/
def Rm (i : Fin 3) (x : L1 Z3) : L1 Z3 := ∑ s : Fin 3 → Bool, sgnEx i s • reix (flipE s) x

lemma norm_Rm_le (i : Fin 3) (x : L1 Z3) : ‖Rm i x‖ ≤ 8 * ‖x‖ := by
  rw [Rm]
  calc ‖∑ s : Fin 3 → Bool, sgnEx i s • reix (flipE s) x‖
      ≤ ∑ s : Fin 3 → Bool, ‖sgnEx i s • reix (flipE s) x‖ := norm_sum_le _ _
    _ = ∑ _s : Fin 3 → Bool, ‖x‖ := by
        congr 1 with s; rw [norm_smul, norm_sgnEx, one_mul, norm_reix]
    _ = 8 * ‖x‖ := by simp

lemma Rm_sub (i : Fin 3) (x y : L1 Z3) : Rm i (x - y) = Rm i x - Rm i y := by
  simp only [Rm, reix_sub, smul_sub, Finset.sum_sub_distrib]

/-! ### The forward map `Φ` -/

/-- Coefficient data (weighted forms): `χ`, `V 0 = χv`, `V (j+1) = χ∂ⱼv`, and the entries of
`A₁, …, A_N` (periodized). -/
structure FwdDataT (N : ℕ) where
  chi : L1 Z3
  V : Fin 4 → L1 Z3
  A : Fin N → Fin 3 → Fin 3 → L1 Z3

/-- From the `X₂` form `a` of `w` to the `W¹` forms of `w` (`n = 0`) and `∂ⱼw` (`n = j+1`). -/
def DopT (n : Fin 4) (a : L1 Z3) : L1 Z3 :=
  Fin.cases (mulE m0 norm_m0_le a) (fun j => mulE (mD j) (norm_mD_le j) a) n

lemma norm_DopT_le (n : Fin 4) (a : L1 Z3) : ‖DopT n a‖ ≤ ‖a‖ := by
  cases n using Fin.cases <;> simp only [DopT, Fin.cases_zero, Fin.cases_succ] <;>
    exact norm_mulE_le _ _ _

lemma DopT_sub (n : Fin 4) (a b : L1 Z3) : DopT n (a - b) = DopT n a - DopT n b := by
  cases n using Fin.cases <;> simp only [DopT, Fin.cases_zero, Fin.cases_succ] <;>
    exact mulE_sub _ _ _ _

variable {N : ℕ}

/-- `W¹` forms of `χu` (`n = 0`) and `χ∂ⱼu` (`n = j+1`), `u = v + w`. -/
def UopT (d : FwdDataT N) (n : Fin 4) (a : L1 Z3) : L1 Z3 := d.V n + cvw d.chi (DopT n a)

/-- One flux term `(χu)^(k+1) (χ∂ⱼu)`. -/
def termT (d : FwdDataT N) (k : ℕ) (j : Fin 3) (a : L1 Z3) : L1 Z3 :=
  cvw (pwS (UopT d 0 a) k) (UopT d j.succ a)

/-- The flux `F̃ᵢ = Σₖ Σⱼ (Aₖ)ᵢⱼ (χu)^(k+1) (χ∂ⱼu)` (`W¹` form). -/
def fluxT (d : FwdDataT N) (i : Fin 3) (a : L1 Z3) : L1 Z3 :=
  ∑ k : Fin N, ∑ j, cvw (d.A k i j) (termT d k.val j a)

/-- The forward map in the variable `a` (`X₂` form of `w`): `w = Σᵢ G∂ᵢ Rᵢ F̃ᵢ`. -/
def PhiT (d : FwdDataT N) (a : L1 Z3) : L1 Z3 :=
  (√3 : ℂ) • ∑ i, mulE (mG i) (norm_mG_le i) (Rm i (fluxT d i a))

/-! ### Finite geometric sums -/

lemma sum_half_pow (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) + 2 * (1 / 2 : ℝ) ^ n = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

lemma sum_weighted_half_pow (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k) + 2 * ((n : ℝ) + 3) * (1 / 2 : ℝ) ^ n
      = 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]; push_cast; linear_combination ih

lemma sum_pow_le_two {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 1 / 2) :
    ∑ k : Fin N, s ^ k.val ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => s ^ k) N]
  calc ∑ k ∈ Finset.range N, s ^ k ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hs hs2 k
    _ ≤ 2 := by linarith [sum_half_pow N, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

lemma sum_weighted_pow_le_six {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 1 / 2) :
    ∑ k : Fin N, ((k.val : ℝ) + 2) * s ^ k.val ≤ 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) + 2) * s ^ k) N]
  calc ∑ k ∈ Finset.range N, ((k : ℝ) + 2) * s ^ k
      ≤ ∑ k ∈ Finset.range N, ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hs2 k) (by positivity)
    _ ≤ 6 := by
        have := sum_weighted_half_pow N
        have : 0 ≤ 2 * ((N : ℝ) + 3) * (1 / 2 : ℝ) ^ N := by positivity
        linarith

/-! ### Estimates -/

section estimates

variable (d : FwdDataT N) {cχ m Λ : ℝ} {a : L1 Z3}

lemma norm_UopT_le (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m) (n : Fin 4) (a : L1 Z3) :
    ‖UopT d n a‖ ≤ m + cχ * ‖a‖ := by
  unfold UopT
  calc ‖d.V n + cvw d.chi (DopT n a)‖ ≤ ‖d.V n‖ + ‖d.chi‖ * ‖DopT n a‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_cvw_le _ _))
    _ ≤ m + cχ * ‖a‖ := add_le_add (hV n)
        (mul_le_mul hχ (norm_DopT_le n a) (norm_nonneg _) ((norm_nonneg _).trans hχ))

lemma norm_UopT_sub_le (hχ : ‖d.chi‖ ≤ cχ) (n : Fin 4) (a b : L1 Z3) :
    ‖UopT d n a - UopT d n b‖ ≤ cχ * ‖a - b‖ := by
  have h : UopT d n a - UopT d n b = cvw d.chi (DopT n (a - b)) := by
    simp only [UopT, DopT_sub, cvw_sub_right]; abel
  rw [h]
  exact (norm_cvw_le _ _).trans
    (mul_le_mul hχ (norm_DopT_le n _) (norm_nonneg _) ((norm_nonneg _).trans hχ))

lemma norm_termT_le {s : ℝ} (hU : ∀ n, ‖UopT d n a‖ ≤ s) (k : ℕ) (j : Fin 3) :
    ‖termT d k j a‖ ≤ s ^ (k + 2) := by
  have hs : 0 ≤ s := (norm_nonneg _).trans (hU 0)
  calc ‖termT d k j a‖ ≤ ‖pwS (UopT d 0 a) k‖ * ‖UopT d j.succ a‖ := norm_cvw_le _ _
    _ ≤ s ^ (k + 1) * s := mul_le_mul ((norm_pwS_le _ k).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hU 0) _)) (hU _) (norm_nonneg _) (by positivity)
    _ = s ^ (k + 2) := by ring

lemma norm_termT_sub_le {s δ : ℝ} {a b : L1 Z3} (ha : ∀ n, ‖UopT d n a‖ ≤ s)
    (hb : ∀ n, ‖UopT d n b‖ ≤ s) (hd : ∀ n, ‖UopT d n a - UopT d n b‖ ≤ δ) (k : ℕ)
    (j : Fin 3) : ‖termT d k j a - termT d k j b‖ ≤ ((k : ℝ) + 2) * s ^ (k + 1) * δ := by
  have hs : 0 ≤ s := (norm_nonneg _).trans (ha 0)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hd 0)
  calc ‖termT d k j a - termT d k j b‖
      ≤ ‖pwS (UopT d 0 a) k - pwS (UopT d 0 b) k‖ * ‖UopT d j.succ a‖ +
        ‖pwS (UopT d 0 b) k‖ * ‖UopT d j.succ a - UopT d j.succ b‖ := norm_cvw_sub_cvw_le _ _ _ _
    _ ≤ ((k + 1) * s ^ k * δ) * s + s ^ (k + 1) * δ := by
        gcongr
        · exact (norm_pwS_sub_le (ha 0) (hb 0) k).trans (by gcongr; exact hd 0)
        · exact ha _
        · exact (norm_pwS_le _ k).trans (pow_le_pow_left₀ (norm_nonneg _) (hb 0) _)
        · exact hd _
    _ = ((k : ℝ) + 2) * s ^ (k + 1) * δ := by ring

/-- `Σᵢ ‖F̃ᵢ‖ ≤ 2Λs²` for `s ≤ 1/2`. -/
lemma sum_norm_fluxT_le (hΛ : 0 ≤ Λ) (hA : ∀ k, ∑ i, ∑ j, ‖d.A k i j‖ ≤ Λ) {s : ℝ}
    (hU : ∀ n, ‖UopT d n a‖ ≤ s) (hs2 : s ≤ 1 / 2) :
    ∑ i, ‖fluxT d i a‖ ≤ 2 * Λ * s ^ 2 := by
  have hs : 0 ≤ s := (norm_nonneg _).trans (hU 0)
  have h1 : ∀ i, ‖fluxT d i a‖ ≤ ∑ k : Fin N, ∑ j, ‖d.A k i j‖ * s ^ (k.val + 2) := by
    intro i
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (norm_cvw_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_termT_le d hU _ _) (norm_nonneg _))
  calc ∑ i, ‖fluxT d i a‖ ≤ ∑ i, ∑ k : Fin N, ∑ j, ‖d.A k i j‖ * s ^ (k.val + 2) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ k : Fin N, (∑ i, ∑ j, ‖d.A k i j‖) * (s ^ 2 * s ^ k.val) := by
        rw [Finset.sum_comm]
        congr 1 with k
        rw [Finset.sum_mul]
        congr 1 with i
        rw [Finset.sum_mul]
        congr 1 with j
        ring
    _ ≤ ∑ k : Fin N, Λ * (s ^ 2 * s ^ k.val) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hA k) (by positivity)
    _ = Λ * s ^ 2 * ∑ k : Fin N, s ^ k.val := by rw [Finset.mul_sum]; congr 1 with k; ring
    _ ≤ Λ * s ^ 2 * 2 := by
        have hΛ' : 0 ≤ Λ * s ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left (sum_pow_le_two hs hs2) hΛ'
    _ = 2 * Λ * s ^ 2 := by ring

/-- `Σᵢ ‖F̃ᵢ(a) − F̃ᵢ(b)‖ ≤ 6Λsδ` for `s ≤ 1/2` (`δ` bounds the differences of the `U`). -/
lemma sum_norm_fluxT_sub_le (hΛ : 0 ≤ Λ) (hA : ∀ k, ∑ i, ∑ j, ‖d.A k i j‖ ≤ Λ) {s δ : ℝ}
    {b : L1 Z3} (ha : ∀ n, ‖UopT d n a‖ ≤ s) (hb : ∀ n, ‖UopT d n b‖ ≤ s)
    (hd : ∀ n, ‖UopT d n a - UopT d n b‖ ≤ δ) (hs2 : s ≤ 1 / 2) :
    ∑ i, ‖fluxT d i a - fluxT d i b‖ ≤ 6 * Λ * s * δ := by
  have hs : 0 ≤ s := (norm_nonneg _).trans (ha 0)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hd 0)
  have h1 : ∀ i, ‖fluxT d i a - fluxT d i b‖ ≤
      ∑ k : Fin N, ∑ j, ‖d.A k i j‖ * (((k.val : ℝ) + 2) * s ^ (k.val + 1) * δ) := by
    intro i
    have e : fluxT d i a - fluxT d i b =
        ∑ k : Fin N, ∑ j, cvw (d.A k i j) (termT d k.val j a - termT d k.val j b) := by
      simp only [fluxT, cvw_sub_right, Finset.sum_sub_distrib]
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (norm_cvw_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_termT_sub_le d ha hb hd _ _) (norm_nonneg _))
  calc ∑ i, ‖fluxT d i a - fluxT d i b‖
      ≤ ∑ i, ∑ k : Fin N, ∑ j, ‖d.A k i j‖ * (((k.val : ℝ) + 2) * s ^ (k.val + 1) * δ) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ k : Fin N, (∑ i, ∑ j, ‖d.A k i j‖) * (s * δ * (((k.val : ℝ) + 2) * s ^ k.val)) := by
        rw [Finset.sum_comm]
        congr 1 with k
        rw [Finset.sum_mul]
        congr 1 with i
        rw [Finset.sum_mul]
        congr 1 with j
        ring
    _ ≤ ∑ k : Fin N, Λ * (s * δ * (((k.val : ℝ) + 2) * s ^ k.val)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hA k) (by positivity)
    _ = Λ * s * δ * ∑ k : Fin N, ((k.val : ℝ) + 2) * s ^ k.val := by
        rw [Finset.mul_sum]; congr 1 with k; ring
    _ ≤ Λ * s * δ * 6 :=
        mul_le_mul_of_nonneg_left (sum_weighted_pow_le_six hs hs2) (by positivity)
    _ = 6 * Λ * s * δ := by ring

lemma norm_PhiT_le_sum (F : Fin 3 → L1 Z3) :
    ‖(√3 : ℂ) • ∑ i, mulE (mG i) (norm_mG_le i) (Rm i (F i))‖ ≤ 8 * √3 * ∑ i, ‖F i‖ := by
  rw [norm_smul]
  have h3 : ‖(√3 : ℂ)‖ = √3 := by
    rw [show ((√3 : ℝ) : ℂ) = ((√3 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [h3]
  have : ‖∑ i, mulE (mG i) (norm_mG_le i) (Rm i (F i))‖ ≤ ∑ i, 8 * ‖F i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_mulE_le _ _ _).trans (norm_Rm_le _ _))
  rw [← Finset.mul_sum] at this
  nlinarith [Real.sqrt_nonneg 3]

lemma PhiT_sub (a b : L1 Z3) : PhiT d a - PhiT d b =
    (√3 : ℂ) • ∑ i, mulE (mG i) (norm_mG_le i) (Rm i (fluxT d i a - fluxT d i b)) := by
  simp only [PhiT, Rm_sub, mulE_sub, Finset.sum_sub_distrib, smul_sub]

lemma norm_PhiT_le (hΛ : 0 ≤ Λ) (hA : ∀ k, ∑ i, ∑ j, ‖d.A k i j‖ ≤ Λ) (hχ : ‖d.chi‖ ≤ cχ)
    (hV : ∀ n, ‖d.V n‖ ≤ m) (hs2 : m + cχ * ‖a‖ ≤ 1 / 2) :
    ‖PhiT d a‖ ≤ 16 * √3 * Λ * (m + cχ * ‖a‖) ^ 2 := by
  have h := sum_norm_fluxT_le d hΛ hA (norm_UopT_le d hχ hV · a) hs2
  refine (norm_PhiT_le_sum (fun i => fluxT d i a)).trans ?_
  nlinarith [Real.sqrt_nonneg 3]

lemma norm_PhiT_sub_le (hΛ : 0 ≤ Λ) (hA : ∀ k, ∑ i, ∑ j, ‖d.A k i j‖ ≤ Λ)
    (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m) {r : ℝ} {b : L1 Z3} (ha : ‖a‖ ≤ r)
    (hb : ‖b‖ ≤ r) (hs2 : m + cχ * r ≤ 1 / 2) :
    ‖PhiT d a - PhiT d b‖ ≤ 48 * √3 * Λ * cχ * (m + cχ * r) * ‖a - b‖ := by
  have hc0 : 0 ≤ cχ := (norm_nonneg _).trans hχ
  have hU : ∀ (x : L1 Z3), ‖x‖ ≤ r → ∀ n, ‖UopT d n x‖ ≤ m + cχ * r := fun x hx n =>
    (norm_UopT_le d hχ hV n x).trans (by gcongr)
  have h := sum_norm_fluxT_sub_le d hΛ hA (hU a ha) (hU b hb)
    (fun n => norm_UopT_sub_le d hχ n a b) hs2
  rw [PhiT_sub]
  refine (norm_PhiT_le_sum (fun i => fluxT d i a - fluxT d i b)).trans ?_
  have : 8 * √3 * ∑ i, ‖fluxT d i a - fluxT d i b‖ ≤
      8 * √3 * (6 * Λ * (m + cχ * r) * (cχ * ‖a - b‖)) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  linarith

end estimates

/-- **Prop. F′ (i), coefficient form, in an invariant closed set.** If `‖χ‖ ≤ c_χ`,
`‖V n‖ ≤ m ≤ 1/3`, `Σᵢⱼ ‖(Aₖ)ᵢⱼ‖ ≤ Λ` for every `k` and `128√3 Λ c_χ m ≤ 1`, then `Φ` has a fixed
point `a ∈ S` with `‖a‖ ≤ 64√3 Λ m²` (it is a `9/16`-contraction on that ball). -/
theorem exists_fixedPoint_PhiT_mem (d : FwdDataT N) {cχ m Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hA : ∀ k, ∑ i, ∑ j, ‖d.A k i j‖ ≤ Λ) (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m)
    (hm : m ≤ 1 / 3) (hsmall : 128 * √3 * Λ * cχ * m ≤ 1) {S : Set (L1 Z3)}
    (hS : IsClosed S) (h0S : (0 : L1 Z3) ∈ S) (hPS : ∀ a ∈ S, PhiT d a ∈ S) :
    ∃ a ∈ S, ‖a‖ ≤ 64 * √3 * Λ * m ^ 2 ∧ PhiT d a = a := by
  set r := 64 * √3 * Λ * m ^ 2 with hr
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hc0 : 0 ≤ cχ := (norm_nonneg _).trans hχ
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hV 0)
  have hcr : cχ * r ≤ m / 2 := by
    have : cχ * r = (64 * √3 * Λ * cχ * m) * m := by rw [hr]; ring
    rw [this]; nlinarith
  have hB : m + cχ * r ≤ 3 / 2 * m := by linarith
  have hB2 : m + cχ * r ≤ 1 / 2 := by linarith
  have hB0 : 0 ≤ m + cχ * r := by positivity
  set s : Set (L1 Z3) := Metric.closedBall 0 r ∩ S
  have hsf : Set.MapsTo (PhiT d) s s := by
    intro a ⟨ha, haS⟩
    refine ⟨?_, hPS a haS⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at ha ⊢
    have h1 : m + cχ * ‖a‖ ≤ 3 / 2 * m := le_trans (by gcongr) hB
    refine (norm_PhiT_le d hΛ hA hχ hV (by linarith)).trans ?_
    have h2 : (m + cχ * ‖a‖) ^ 2 ≤ (3 / 2 * m) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    calc 16 * √3 * Λ * (m + cχ * ‖a‖) ^ 2 ≤ 16 * √3 * Λ * (3 / 2 * m) ^ 2 := by gcongr
      _ ≤ r := by rw [hr]; nlinarith [sq_nonneg m, mul_nonneg h3 hΛ]
  have hK : 48 * √3 * Λ * cχ * (m + cχ * r) ≤ 9 / 16 := by
    have : 48 * √3 * Λ * cχ * (m + cχ * r) ≤ 48 * √3 * Λ * cχ * (3 / 2 * m) := by gcongr
    nlinarith
  have hcon : ContractingWith (9 / 16 : NNReal) (hsf.restrict (PhiT d) s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx : ‖(x : L1 Z3)‖ ≤ r := by
      have := x.2.1; simp only [Metric.mem_closedBall, dist_zero_right] at this; exact this
    have hy : ‖(y : L1 Z3)‖ ≤ r := by
      have := y.2.1; simp only [Metric.mem_closedBall, dist_zero_right] at this; exact this
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [Set.MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_ofNat]
    calc ‖PhiT d x - PhiT d y‖ ≤ 48 * √3 * Λ * cχ * (m + cχ * r) * ‖(x : L1 Z3) - y‖ :=
          norm_PhiT_sub_le d hΛ hA hχ hV hx hy hB2
      _ ≤ 9 / 16 * ‖(x : L1 Z3) - y‖ := by gcongr
  have h0s : (0 : L1 Z3) ∈ s := ⟨Metric.mem_closedBall_self (by positivity), h0S⟩
  obtain ⟨a, has, hfix, -⟩ := hcon.exists_fixedPoint'
    (Metric.isClosed_closedBall.inter hS).isComplete hsf h0s
    (edist_ne_top _ _)
  refine ⟨a, has.2, ?_, hfix⟩
  have := has.1; simpa only [Metric.mem_closedBall, dist_zero_right] using this

/-- **Prop. F′ (i), coefficient form.** Fixed point of `Φ` in the ball of radius `64√3 Λ m²`. -/
theorem exists_fixedPoint_PhiT (d : FwdDataT N) {cχ m Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hA : ∀ k, ∑ i, ∑ j, ‖d.A k i j‖ ≤ Λ) (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m)
    (hm : m ≤ 1 / 3) (hsmall : 128 * √3 * Λ * cχ * m ≤ 1) :
    ∃ a : L1 Z3, ‖a‖ ≤ 64 * √3 * Λ * m ^ 2 ∧ PhiT d a = a := by
  obtain ⟨a, -, ha, hfix⟩ := exists_fixedPoint_PhiT_mem d hΛ hA hχ hV hm hsmall
    (S := Set.univ) isClosed_univ trivial (fun _ _ => trivial)
  exact ⟨a, ha, hfix⟩

/-! ### Odd and real coefficient families are preserved by `Φ` -/

open scoped ComplexConjugate

lemma k1_flipE (s : Fin 3 → Bool) (k : Z3) : k1 (flipE s k) = k1 k := by
  simp only [k1, flipE_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases s i <;> simp [sg]

lemma k1_neg (k : Z3) : k1 (-k) = k1 k := by simp [k1]

lemma wt_neg (k : Z3) : wt (-k) = wt k := by simp [wt, k1_neg]

lemma isRealC_uwL {x : L1 Z3} (hx : IsRealC x) : IsRealC (uwL x) := by
  intro k
  simp only [uwL, L1.mk_apply, wt_neg, hx k, map_div₀, Complex.conj_ofReal]

lemma isRealC_cvw {x y : L1 Z3} (hx : IsRealC x) (hy : IsRealC y) : IsRealC (cvw x y) := by
  intro k
  simp only [cvw, L1.mk_apply, wt_neg, map_mul, Complex.conj_ofReal]
  rw [isRealC_cv (isRealC_uwL hx) (isRealC_uwL hy) k]

lemma isRealC_pwS {x : L1 Z3} (hx : IsRealC x) (n : ℕ) : IsRealC (pwS x n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact isRealC_cvw hx ih

lemma m0_neg (k : Z3) : m0 (-k) = conj (m0 k) := by
  unfold m0; simp only [neg_eq_zero, k1_neg]
  split_ifs <;> simp

lemma mD_neg (j : Fin 3) (k : Z3) : mD j (-k) = conj (mD j k) := by
  unfold mD; simp only [neg_eq_zero, k1_neg]
  split_ifs
  · simp
  · simp only [Pi.neg_apply, Int.cast_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring

lemma mG_neg (i : Fin 3) (k : Z3) : mG i (-k) = conj (mG i k) := by
  unfold mG; simp only [neg_eq_zero, k1_neg, kn_neg]
  split_ifs
  · simp
  · simp only [Pi.neg_apply, Int.cast_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring

lemma mG_flipE (i : Fin 3) (s : Fin 3 → Bool) (k : Z3) :
    mG i (flipE s k) = ((sg (s i) : ℤ) : ℂ) * mG i k := by
  unfold mG; simp only [flipE_eq_zero, k1_flipE, kn_flipE, flipE_apply]
  split_ifs
  · simp
  · cases s i <;> simp [sg] <;> push_cast <;> ring

lemma sgnEx_xor (i : Fin 3) (s t : Fin 3 → Bool) :
    sgnEx i (fun l => xor (s l) (t l)) = sgnEx i s * sgnEx i t := by
  simp only [sgnEx, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  cases s l <;> cases t l <;> simp [sg]

lemma conj_sgnEx (i : Fin 3) (s : Fin 3 → Bool) : conj (sgnEx i s) = sgnEx i s := by
  simp [sgnEx, map_prod]

lemma sg_mul_sgnEx (i : Fin 3) (s : Fin 3 → Bool) :
    ((sg (s i) : ℤ) : ℂ) * sgnEx i s = sgnProd s := by
  rw [sgnEx, sgnProd, Finset.mul_prod_erase _ (fun l => ((sg (s l) : ℤ) : ℂ)) (Finset.mem_univ i)]

lemma Rm_apply (i : Fin 3) (x : L1 Z3) (k : Z3) :
    Rm i x k = ∑ s : Fin 3 → Bool, sgnEx i s * x (flipE s k) := by
  rw [Rm, lp.coeFn_sum, Finset.sum_apply]
  simp [lp.coeFn_smul, reix]

/-- `Rm i x` is even in `kᵢ` and odd in the other two frequencies. -/
lemma Rm_flipE (i : Fin 3) (x : L1 Z3) (t : Fin 3 → Bool) (k : Z3) :
    Rm i x (flipE t k) = sgnEx i t * Rm i x k := by
  simp only [Rm_apply, flipE_flipE, Finset.mul_sum]
  let e : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun s i => xor (s i) (t i), invFun := fun s i => xor (s i) (t i),
      left_inv := fun s => by funext i; simp, right_inv := fun s => by funext i; simp }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [e, Equiv.coe_fn_mk, sgnEx_xor, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  ring

lemma isRealC_Rm (i : Fin 3) {x : L1 Z3} (hx : IsRealC x) : IsRealC (Rm i x) := by
  intro k
  simp only [Rm_apply, flipE_neg, map_sum, map_mul, conj_sgnEx]
  exact Finset.sum_congr rfl fun s _ => by rw [hx]

/-- All data are coefficient families of real functions. -/
def FwdDataT.IsReal (d : FwdDataT N) : Prop :=
  IsRealC d.chi ∧ (∀ n, IsRealC (d.V n)) ∧ ∀ k i j, IsRealC (d.A k i j)

lemma isRealC_DopT (n : Fin 4) {a : L1 Z3} (ha : IsRealC a) : IsRealC (DopT n a) := by
  cases n using Fin.cases
  · exact isRealC_mulE _ norm_m0_le m0_neg ha
  · exact isRealC_mulE _ (norm_mD_le _) (mD_neg _) ha

lemma isRealC_fluxT {d : FwdDataT N} (hd : d.IsReal) {a : L1 Z3} (ha : IsRealC a) (i : Fin 3) :
    IsRealC (fluxT d i a) := by
  obtain ⟨hχ, hV, hA⟩ := hd
  have hU : ∀ n, IsRealC (UopT d n a) := fun n =>
    isRealC_add (hV n) (isRealC_cvw hχ (isRealC_DopT n ha))
  exact isRealC_sum _ _ fun k => isRealC_sum _ _ fun j =>
    isRealC_cvw (hA k i j) (isRealC_cvw (isRealC_pwS (hU 0) _) (hU _))

lemma PhiT_apply (d : FwdDataT N) (a : L1 Z3) (k : Z3) :
    PhiT d a k = (√3 : ℂ) * ∑ i, mG i k * Rm i (fluxT d i a) k := by
  simp only [PhiT, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply, mulE,
    L1.mk_apply, smul_eq_mul]

lemma isOddC_PhiT (d : FwdDataT N) (a : L1 Z3) : IsOddC (PhiT d a) := by
  intro s k
  simp only [PhiT_apply, mG_flipE, Rm_flipE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sg_mul_sgnEx i s]
  ring

lemma isRealC_PhiT {d : FwdDataT N} (hd : d.IsReal) {a : L1 Z3} (ha : IsRealC a) :
    IsRealC (PhiT d a) := by
  intro k
  simp only [PhiT_apply, map_mul, map_sum, Complex.conj_ofReal, mG_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [isRealC_Rm i (isRealC_fluxT hd ha i) k]

/-- **Prop. F′ (i), coefficient form, odd and real.** For real data, `Φ` has a fixed point `a`,
odd in each variable and real, with `‖a‖ ≤ 64√3 Λ m²`. -/
theorem exists_fixedPoint_PhiT_oddReal (d : FwdDataT N) (hd : d.IsReal) {cχ m Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hA : ∀ k, ∑ i, ∑ j, ‖d.A k i j‖ ≤ Λ) (hχ : ‖d.chi‖ ≤ cχ)
    (hV : ∀ n, ‖d.V n‖ ≤ m) (hm : m ≤ 1 / 3) (hsmall : 128 * √3 * Λ * cχ * m ≤ 1) :
    ∃ a : L1 Z3, IsOddC a ∧ IsRealC a ∧ ‖a‖ ≤ 64 * √3 * Λ * m ^ 2 ∧ PhiT d a = a := by
  obtain ⟨a, ⟨hao, har⟩, ha, hfix⟩ := exists_fixedPoint_PhiT_mem d hΛ hA hχ hV hm hsmall
    isClosed_odd_real ⟨fun s k => by simp, fun k => by simp⟩
    (fun a ha => ⟨isOddC_PhiT d a, isRealC_PhiT hd ha.2⟩)
  exact ⟨a, hao, har, ha, hfix⟩

end MathlibExt.Analysis.Scattering.QuasiTensorForward3D
