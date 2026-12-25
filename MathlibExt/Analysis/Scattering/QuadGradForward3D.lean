/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Forward problem for `−Δu + ⟨A∇u,∇u⟩ + qu² = 0` on the cube, part 1: the `ℓ¹` convolution layer

Rung R1 (kill test) of the quadratic-gradient stability line (`quadgrad-stab-3d/PAPER_STEP.md`,
§3). This part proves the Wiener-algebra facts in coefficient space, for an arbitrary additive
commutative group of frequencies `ι` (later `ι = Fin 3 → ℤ`):

* `summable_norm_conv`, `tsum_norm_conv_le`: `‖c ⋆ d‖₁ ≤ ‖c‖₁ ‖d‖₁`;
* `tsum_mul_tsum_eq_tsum_conv`: for a multiplicative character-like `e` with `‖e k‖ = 1`,
  `(Σ c_l e_l)(Σ d_m e_m) = Σ (c ⋆ d)_k e_k` (the coefficients of a product are the convolution).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

variable {ι : Type*} [AddCommGroup ι]

/-- Convolution of coefficient families: `(c ⋆ d)_k = Σ_l c_l d_{k−l}`. -/
def conv (c d : ι → ℂ) (k : ι) : ℂ := ∑' l, c l * d (k - l)

/-- `(l, m) ↦ (l + m, l)`: reindexes the product family by (output frequency, first index). -/
def convEquiv : ι × ι ≃ ι × ι where
  toFun p := (p.1 + p.2, p.1)
  invFun p := (p.2, p.1 - p.2)
  left_inv p := by simp
  right_inv p := by simp

lemma summable_pair_norm {c d : ι → ℂ} (hc : Summable fun l => ‖c l‖)
    (hd : Summable fun m => ‖d m‖) :
    Summable fun p : ι × ι => ‖c p.2‖ * ‖d (p.1 - p.2)‖ := by
  have h : Summable fun p : ι × ι => ‖c p.1‖ * ‖d p.2‖ :=
    summable_mul_of_summable_norm (R := ℝ) (f := fun l => ‖c l‖) (g := fun m => ‖d m‖)
      (by simpa using hc) (by simpa using hd)
  rw [← (convEquiv (ι := ι)).summable_iff]
  convert h using 2 with p
  simp [convEquiv]

lemma summable_pair {c d : ι → ℂ} (hc : Summable fun l => ‖c l‖)
    (hd : Summable fun m => ‖d m‖) :
    Summable fun p : ι × ι => c p.2 * d (p.1 - p.2) :=
  Summable.of_norm (by simpa using summable_pair_norm hc hd)

lemma norm_conv_le {c d : ι → ℂ} (hc : Summable fun l => ‖c l‖)
    (hd : Summable fun m => ‖d m‖) (k : ι) :
    ‖conv c d k‖ ≤ ∑' l, ‖c l‖ * ‖d (k - l)‖ := by
  have hs : Summable fun l => ‖c l‖ * ‖d (k - l)‖ :=
    (summable_pair_norm hc hd).prod_factor k
  calc ‖conv c d k‖ ≤ ∑' l, ‖c l * d (k - l)‖ :=
        norm_tsum_le_tsum_norm (by simpa using hs)
    _ = ∑' l, ‖c l‖ * ‖d (k - l)‖ := by simp

theorem summable_norm_conv {c d : ι → ℂ} (hc : Summable fun l => ‖c l‖)
    (hd : Summable fun m => ‖d m‖) : Summable fun k => ‖conv c d k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_conv_le hc hd)
    (summable_pair_norm hc hd).prod

theorem tsum_norm_conv_le {c d : ι → ℂ} (hc : Summable fun l => ‖c l‖)
    (hd : Summable fun m => ‖d m‖) :
    ∑' k, ‖conv c d k‖ ≤ (∑' l, ‖c l‖) * ∑' m, ‖d m‖ := by
  have hP := summable_pair_norm hc hd
  calc ∑' k, ‖conv c d k‖ ≤ ∑' k, ∑' l, ‖c l‖ * ‖d (k - l)‖ :=
        Summable.tsum_le_tsum (norm_conv_le hc hd) (summable_norm_conv hc hd) hP.prod
    _ = ∑' p : ι × ι, ‖c p.2‖ * ‖d (p.1 - p.2)‖ := (hP.tsum_prod' fun k => hP.prod_factor k).symm
    _ = ∑' p : ι × ι, ‖c p.1‖ * ‖d p.2‖ := by
        rw [← (convEquiv (ι := ι)).tsum_eq]
        congr 1 with p
        simp [convEquiv]
    _ = (∑' l, ‖c l‖) * ∑' m, ‖d m‖ :=
        (tsum_mul_tsum_of_summable_norm (R := ℝ) (f := fun l => ‖c l‖) (g := fun m => ‖d m‖)
          (by simpa using hc) (by simpa using hd)).symm

/-- Coefficients of a product are the convolution: for `e` multiplicative with `‖e k‖ = 1`,
`(Σ c_l e_l)(Σ d_m e_m) = Σ_k (c ⋆ d)_k e_k`. -/
theorem tsum_mul_tsum_eq_tsum_conv {c d : ι → ℂ} (hc : Summable fun l => ‖c l‖)
    (hd : Summable fun m => ‖d m‖) {e : ι → ℂ} (he : ∀ a b, e (a + b) = e a * e b)
    (he1 : ∀ a, ‖e a‖ = 1) :
    (∑' l, c l * e l) * (∑' m, d m * e m) = ∑' k, conv c d k * e k := by
  have hce : Summable fun l => ‖c l * e l‖ := by simpa [norm_mul, he1] using hc
  have hde : Summable fun m => ‖d m * e m‖ := by simpa [norm_mul, he1] using hd
  have hQ : Summable fun p : ι × ι => c p.2 * d (p.1 - p.2) * e p.1 :=
    Summable.of_norm (by simpa [norm_mul, he1] using summable_pair_norm hc hd)
  rw [tsum_mul_tsum_of_summable_norm hce hde]
  set g : ι × ι → ℂ := fun p => c p.2 * d (p.1 - p.2) * e p.1 with hg
  calc ∑' p : ι × ι, c p.1 * e p.1 * (d p.2 * e p.2)
      = ∑' p : ι × ι, g (convEquiv p) := by
        congr 1 with p
        simp only [hg, convEquiv, Equiv.coe_fn_mk, add_sub_cancel_left, he]
        ring
    _ = ∑' p : ι × ι, g p := Equiv.tsum_eq _ _
    _ = ∑' k, ∑' l, c l * d (k - l) * e k := hQ.tsum_prod' fun k => hQ.prod_factor k
    _ = ∑' k, conv c d k * e k := by
        congr 1 with k
        simp only [conv]
        exact tsum_mul_right

/-! ### The `ℓ¹` space and its bounded operators -/

open scoped ENNReal

/-- `ℓ¹(ι; ℂ)`, complete (Mathlib's `lp`). -/
abbrev L1 (ι : Type*) := lp (fun _ : ι => ℂ) 1

lemma one_toReal_pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num

omit [AddCommGroup ι] in
lemma L1.summable (x : L1 ι) : Summable fun k => ‖x k‖ := by
  have := (memℓp_gen_iff one_toReal_pos).1 (lp.memℓp x)
  simpa using this

omit [AddCommGroup ι] in
lemma L1.norm_eq (x : L1 ι) : ‖x‖ = ∑' k, ‖x k‖ := by
  rw [lp.norm_eq_tsum_rpow one_toReal_pos]
  simp

omit [AddCommGroup ι] in
/-- Build an `ℓ¹` element from a family with summable norms. -/
def L1.mk (f : ι → ℂ) (hf : Summable fun k => ‖f k‖) : L1 ι :=
  ⟨f, (memℓp_gen_iff one_toReal_pos).2 (by simpa using hf)⟩

omit [AddCommGroup ι] in
@[simp] lemma L1.mk_apply (f : ι → ℂ) (hf) (k : ι) : L1.mk f hf k = f k := rfl

omit [AddCommGroup ι] in
lemma L1.norm_mk (f : ι → ℂ) (hf : Summable fun k => ‖f k‖) :
    ‖L1.mk f hf‖ = ∑' k, ‖f k‖ := L1.norm_eq _

/-- Convolution on `ℓ¹`. -/
def cv (x y : L1 ι) : L1 ι := L1.mk (conv x y) (summable_norm_conv (L1.summable x) (L1.summable y))

lemma norm_cv_le (x y : L1 ι) : ‖cv x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [cv, L1.norm_mk, L1.norm_eq x, L1.norm_eq y]
  exact tsum_norm_conv_le (L1.summable x) (L1.summable y)

lemma summable_conv_term (x y : L1 ι) (k : ι) : Summable fun l => x l * y (k - l) :=
  (summable_pair (L1.summable x) (L1.summable y)).prod_factor k

lemma cv_sub_left (x x' y : L1 ι) : cv (x - x') y = cv x y - cv x' y := by
  ext k
  simp only [cv, conv, L1.mk_apply, lp.coeFn_sub, Pi.sub_apply, sub_mul]
  exact (summable_conv_term x y k).tsum_sub (summable_conv_term x' y k)

lemma cv_sub_right (x y y' : L1 ι) : cv x (y - y') = cv x y - cv x y' := by
  ext k
  simp only [cv, conv, L1.mk_apply, lp.coeFn_sub, Pi.sub_apply, mul_sub]
  exact (summable_conv_term x y k).tsum_sub (summable_conv_term x y' k)

lemma norm_cv_sub_cv_le (u u' : L1 ι) :
    ‖cv u u - cv u' u'‖ ≤ ‖u - u'‖ * (‖u‖ + ‖u'‖) := by
  have h : cv u u - cv u' u' = cv (u - u') u + cv u' (u - u') := by
    rw [cv_sub_left, cv_sub_right]; abel
  rw [h]
  calc ‖cv (u - u') u + cv u' (u - u')‖ ≤ ‖cv (u - u') u‖ + ‖cv u' (u - u')‖ := norm_add_le _ _
    _ ≤ ‖u - u'‖ * ‖u‖ + ‖u'‖ * ‖u - u'‖ := add_le_add (norm_cv_le _ _) (norm_cv_le _ _)
    _ = ‖u - u'‖ * (‖u‖ + ‖u'‖) := by ring

omit [AddCommGroup ι] in
/-- Pointwise multiplier by a family bounded by `1`. -/
def mulE (g : ι → ℂ) (hg : ∀ k, ‖g k‖ ≤ 1) (x : L1 ι) : L1 ι :=
  L1.mk (fun k => g k * x k)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hg k))
      (L1.summable x))

omit [AddCommGroup ι] in
lemma norm_mulE_le (g : ι → ℂ) (hg) (x : L1 ι) : ‖mulE g hg x‖ ≤ ‖x‖ := by
  rw [mulE, L1.norm_mk, L1.norm_eq x]
  exact Summable.tsum_le_tsum
    (fun k => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hg k))
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hg k))
      (L1.summable x))
    (L1.summable x)

omit [AddCommGroup ι] in
lemma mulE_sub (g : ι → ℂ) (hg) (x y : L1 ι) : mulE g hg (x - y) = mulE g hg x - mulE g hg y := by
  ext k; simp [mulE, mul_sub]

omit [AddCommGroup ι] in
/-- Reindex by an equivalence of frequencies (isometric). -/
def reix (e : ι ≃ ι) (x : L1 ι) : L1 ι :=
  L1.mk (fun k => x (e k)) ((e.summable_iff (f := fun k => ‖x k‖)).2 (L1.summable x))

omit [AddCommGroup ι] in
lemma norm_reix (e : ι ≃ ι) (x : L1 ι) : ‖reix e x‖ = ‖x‖ := by
  rw [reix, L1.norm_mk, L1.norm_eq x]
  exact e.tsum_eq (fun k => ‖x k‖)

omit [AddCommGroup ι] in
lemma reix_sub (e : ι ≃ ι) (x y : L1 ι) : reix e (x - y) = reix e x - reix e y := by
  ext k; simp [reix]

lemma norm_cv_sub_cv_le' (u v u' v' : L1 ι) :
    ‖cv u v - cv u' v'‖ ≤ ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖ := by
  have h : cv u v - cv u' v' = cv (u - u') v + cv u' (v - v') := by
    rw [cv_sub_left, cv_sub_right]; abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_cv_le _ _) (norm_cv_le _ _))

end MathlibExt.Analysis.Scattering.QuadGradForward3D

/-! ### Frequencies `ℤ³`, the odd reflection and the map `Φ` -/

namespace MathlibExt.Analysis.Scattering.QuadGradForward3D

/-- Frequencies on the `2π`-torus `T³`. -/
abbrev Z3 := Fin 3 → ℤ

/-- `|k|`. -/
def kn (k : Z3) : ℝ := √(∑ i, ((k i : ℝ)) ^ 2)

lemma one_le_kn {k : Z3} (hk : k ≠ 0) : 1 ≤ kn k := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h; exact hk (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
  have h1 : (1 : ℝ) ≤ ((k i : ℝ)) ^ 2 := by
    have : (1 : ℤ) ≤ (k i) ^ 2 := by
      have := Int.one_le_abs hi; nlinarith [abs_mul_abs_self (k i), sq_abs (k i)]
    exact_mod_cast this
  have h2 : ((k i : ℝ)) ^ 2 ≤ ∑ j, ((k j : ℝ)) ^ 2 :=
    Finset.single_le_sum (f := fun j => ((k j : ℝ)) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [kn]; exact Real.one_le_sqrt.2 (h1.trans h2)

lemma abs_le_kn (k : Z3) (i : Fin 3) : |(k i : ℝ)| ≤ kn k := by
  rw [kn]
  exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => ((k j : ℝ)) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- `1/|k|` (`0` at `k = 0`). -/
def invK (k : Z3) : ℂ := if k = 0 then 0 else ((1 / kn k : ℝ) : ℂ)

lemma norm_invK_le (k : Z3) : ‖invK k‖ ≤ 1 := by
  unfold invK
  split_ifs with hk
  · simp
  · have h1 := one_le_kn hk
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_le_one (by linarith)).2 h1

/-- `i k_j / |k|` (`0` at `k = 0`): the multiplier taking `|k| ŵ_k` to the coefficients
of `∂_j w`. -/
def dK (j : Fin 3) (k : Z3) : ℂ := if k = 0 then 0 else Complex.I * ((k j / kn k : ℝ) : ℂ)

lemma norm_dK_le (j : Fin 3) (k : Z3) : ‖dK j k‖ ≤ 1 := by
  unfold dK
  split_ifs with hk
  · simp
  · have h1 := one_le_kn hk
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by linarith : (0 : ℝ) < kn k)]
    exact (div_le_one (by linarith)).2 (abs_le_kn k j)

/-- Sign of a flip pattern. -/
def sg (b : Bool) : ℤ := if b then -1 else 1

lemma sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

/-- The reflection `k ↦ (σ_i k_i)`. -/
def flipE (s : Fin 3 → Bool) : Z3 ≃ Z3 where
  toFun k i := sg (s i) * k i
  invFun k i := sg (s i) * k i
  left_inv k := by funext i; simp only [← mul_assoc, sg_mul_self, one_mul]
  right_inv k := by funext i; simp only [← mul_assoc, sg_mul_self, one_mul]

/-- `Π σ_i`. -/
def sgnProd (s : Fin 3 → Bool) : ℂ := ∏ i, ((sg (s i) : ℤ) : ℂ)

lemma norm_sgnProd (s : Fin 3 → Bool) : ‖sgnProd s‖ = 1 := by
  rw [sgnProd, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  cases s i <;> simp [sg]

/-- Odd reflection in coefficient space: `(Rb)_k = Σ_σ (Πσ) b_{σk}`. -/
def Rf (x : L1 Z3) : L1 Z3 := ∑ s : Fin 3 → Bool, sgnProd s • reix (flipE s) x

lemma norm_Rf_le (x : L1 Z3) : ‖Rf x‖ ≤ 8 * ‖x‖ := by
  rw [Rf]
  calc ‖∑ s : Fin 3 → Bool, sgnProd s • reix (flipE s) x‖
      ≤ ∑ s : Fin 3 → Bool, ‖sgnProd s • reix (flipE s) x‖ := norm_sum_le _ _
    _ = ∑ _s : Fin 3 → Bool, ‖x‖ := by
        congr 1 with s; rw [norm_smul, norm_sgnProd, one_mul, norm_reix]
    _ = 8 * ‖x‖ := by simp

lemma Rf_sub (x y : L1 Z3) : Rf (x - y) = Rf x - Rf y := by
  simp only [Rf, reix_sub, smul_sub, Finset.sum_sub_distrib]

/-- Coefficient data for the forward map: `χ̂`, the coefficients of the (periodized) `A_ij`
and `q`, and
`V 0 = (χv)^`, `V (j+1) = (χ ∂_j v)^`. -/
structure FwdData where
  chi : L1 Z3
  α : Fin 3 → Fin 3 → L1 Z3
  κ : L1 Z3
  V : Fin 4 → L1 Z3

/-- From `a = (|k| ŵ_k)` to the coefficients of `w` (`n = 0`) and of `∂_j w` (`n = j+1`). -/
def Dop (n : Fin 4) (a : L1 Z3) : L1 Z3 :=
  Fin.cases (mulE invK norm_invK_le a) (fun j => mulE (dK j) (norm_dK_le j) a) n

lemma norm_Dop_le (n : Fin 4) (a : L1 Z3) : ‖Dop n a‖ ≤ ‖a‖ := by
  cases n using Fin.cases <;> simp only [Dop, Fin.cases_zero, Fin.cases_succ] <;>
    exact norm_mulE_le _ _ _

lemma Dop_sub (n : Fin 4) (a b : L1 Z3) : Dop n (a - b) = Dop n a - Dop n b := by
  cases n using Fin.cases <;> simp only [Dop, Fin.cases_zero, Fin.cases_succ] <;>
    exact mulE_sub _ _ _ _

/-- Coefficients of `χu` (`n = 0`) and `χ∂_ju` (`n = j+1`), `u = v + w`. -/
def Uop (d : FwdData) (n : Fin 4) (a : L1 Z3) : L1 Z3 := d.V n + cv d.chi (Dop n a)

/-- Coefficients of `b(w) = Σ A_ij (χ∂_iu)(χ∂_ju) + q (χu)²`. -/
def bop (d : FwdData) (a : L1 Z3) : L1 Z3 :=
  (∑ i, ∑ j, cv (d.α i j) (cv (Uop d i.succ a) (Uop d j.succ a))) +
    cv d.κ (cv (Uop d 0 a) (Uop d 0 a))

/-- The forward map in the variable `a = (|k| ŵ_k)`: `ŵ = −(R b)^ / |k|²`. -/
def Phi (d : FwdData) (a : L1 Z3) : L1 Z3 := -mulE invK norm_invK_le (Rf (bop d a))

/-- `Σ_ij ‖α_ij‖ + ‖κ‖`. -/
def LamOf (d : FwdData) : ℝ := (∑ i, ∑ j, ‖d.α i j‖) + ‖d.κ‖

lemma LamOf_nonneg (d : FwdData) : 0 ≤ LamOf d := by
  unfold LamOf; positivity

section estimates

variable (d : FwdData) {cχ m : ℝ}

lemma norm_Uop_le (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m) (n : Fin 4) (a : L1 Z3) :
    ‖Uop d n a‖ ≤ m + cχ * ‖a‖ := by
  unfold Uop
  calc ‖d.V n + cv d.chi (Dop n a)‖ ≤ ‖d.V n‖ + ‖d.chi‖ * ‖Dop n a‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_cv_le _ _))
    _ ≤ m + cχ * ‖a‖ := add_le_add (hV n)
        (mul_le_mul hχ (norm_Dop_le n a) (norm_nonneg _) ((norm_nonneg _).trans hχ))

lemma norm_Uop_sub_le (hχ : ‖d.chi‖ ≤ cχ) (n : Fin 4) (a b : L1 Z3) :
    ‖Uop d n a - Uop d n b‖ ≤ cχ * ‖a - b‖ := by
  have h : Uop d n a - Uop d n b = cv d.chi (Dop n (a - b)) := by
    simp only [Uop, Dop_sub, cv_sub_right]; abel
  rw [h]
  exact (norm_cv_le _ _).trans
    (mul_le_mul hχ (norm_Dop_le n _) (norm_nonneg _) ((norm_nonneg _).trans hχ))

/-- Sum bound used twice: `‖Σ_ij cv α_ij X_ij + cv κ Y‖ ≤ Λ·B` when every `‖X_ij‖, ‖Y‖ ≤ B`. -/
lemma norm_sum_cv_le (X : Fin 3 → Fin 3 → L1 Z3) (Y : L1 Z3) {B : ℝ}
    (hX : ∀ i j, ‖X i j‖ ≤ B) (hY : ‖Y‖ ≤ B) :
    ‖(∑ i, ∑ j, cv (d.α i j) (X i j)) + cv d.κ Y‖ ≤ LamOf d * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hY
  have h1 : ‖∑ i, ∑ j, cv (d.α i j) (X i j)‖ ≤ ∑ i, ∑ j, ‖d.α i j‖ * B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (norm_cv_le _ _).trans (mul_le_mul_of_nonneg_left (hX i j) (norm_nonneg _))
  have h2 : ‖cv d.κ Y‖ ≤ ‖d.κ‖ * B := 
    (norm_cv_le _ _).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
  calc _ ≤ ‖∑ i, ∑ j, cv (d.α i j) (X i j)‖ + ‖cv d.κ Y‖ := norm_add_le _ _
    _ ≤ (∑ i, ∑ j, ‖d.α i j‖ * B) + ‖d.κ‖ * B := add_le_add h1 h2
    _ = LamOf d * B := by simp only [LamOf, Finset.sum_mul, add_mul]

lemma norm_bop_le (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m) (a : L1 Z3) :
    ‖bop d a‖ ≤ LamOf d * (m + cχ * ‖a‖) ^ 2 := by
  have hU := norm_Uop_le d hχ hV
  have h0 : 0 ≤ m + cχ * ‖a‖ := (norm_nonneg _).trans (hU 0 a)
  have hpair : ∀ n n', ‖cv (Uop d n a) (Uop d n' a)‖ ≤ (m + cχ * ‖a‖) ^ 2 := fun n n' =>
    (norm_cv_le _ _).trans (by rw [sq]; exact mul_le_mul (hU n a) (hU n' a) (norm_nonneg _) h0)
  exact norm_sum_cv_le d _ _ (fun i j => hpair _ _) (hpair _ _)

lemma norm_bop_sub_le (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m) {r : ℝ} {a b : L1 Z3}
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖bop d a - bop d b‖ ≤ LamOf d * (2 * (m + cχ * r) * (cχ * ‖a - b‖)) := by
  have hc0 : 0 ≤ cχ := (norm_nonneg _).trans hχ
  have hU : ∀ n (x : L1 Z3), ‖x‖ ≤ r → ‖Uop d n x‖ ≤ m + cχ * r := fun n x hx =>
    (norm_Uop_le d hχ hV n x).trans (by gcongr)
  have hpair : ∀ n n', ‖cv (Uop d n a) (Uop d n' a) - cv (Uop d n b) (Uop d n' b)‖ ≤
      2 * (m + cχ * r) * (cχ * ‖a - b‖) := by
    intro n n'
    refine (norm_cv_sub_cv_le' _ _ _ _).trans ?_
    have e1 := norm_Uop_sub_le d hχ n a b
    have e2 := norm_Uop_sub_le d hχ n' a b
    have h0 : 0 ≤ cχ * ‖a - b‖ := by positivity
    calc ‖Uop d n a - Uop d n b‖ * ‖Uop d n' a‖ + ‖Uop d n b‖ * ‖Uop d n' a - Uop d n' b‖
        ≤ cχ * ‖a - b‖ * (m + cχ * r) + (m + cχ * r) * (cχ * ‖a - b‖) :=
          add_le_add (mul_le_mul e1 (hU n' a ha) (norm_nonneg _) h0)
            (mul_le_mul (hU n b hb) e2 (norm_nonneg _) ((norm_nonneg _).trans (hU n b hb)))
      _ = 2 * (m + cχ * r) * (cχ * ‖a - b‖) := by ring
  have h : bop d a - bop d b = (∑ i, ∑ j, cv (d.α i j)
      (cv (Uop d i.succ a) (Uop d j.succ a) - cv (Uop d i.succ b) (Uop d j.succ b))) +
      cv d.κ (cv (Uop d 0 a) (Uop d 0 a) - cv (Uop d 0 b) (Uop d 0 b)) := by
    simp only [bop, cv_sub_right, Finset.sum_sub_distrib]; abel
  rw [h]
  exact norm_sum_cv_le d _ _ (fun i j => hpair _ _) (hpair _ _)

lemma norm_Phi_le (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m) (a : L1 Z3) :
    ‖Phi d a‖ ≤ 8 * LamOf d * (m + cχ * ‖a‖) ^ 2 := by
  rw [Phi, norm_neg]
  refine (norm_mulE_le _ _ _).trans ((norm_Rf_le _).trans ?_)
  have := norm_bop_le d hχ hV a
  nlinarith

lemma norm_Phi_sub_le (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m) {r : ℝ} {a b : L1 Z3}
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖Phi d a - Phi d b‖ ≤ 16 * LamOf d * cχ * (m + cχ * r) * ‖a - b‖ := by
  have h : Phi d a - Phi d b = -mulE invK norm_invK_le (Rf (bop d a - bop d b)) := by
    simp only [Phi, Rf_sub, mulE_sub]; abel
  rw [h, norm_neg]
  refine (norm_mulE_le _ _ _).trans ((norm_Rf_le _).trans ?_)
  have := norm_bop_sub_le d hχ hV ha hb
  nlinarith

end estimates

/-- **Prop. F (i), coefficient form, in an invariant closed set.** If `‖χ̂‖₁ ≤ c_χ`,
`‖V n‖₁ ≤ m` and `64 Λ c_χ m ≤ 1`
(`Λ = Σ‖α_ij‖₁ + ‖κ‖₁`),
then `Φ` has a fixed point `a` with `‖a‖₁ ≤ 32 Λ m²`. -/
theorem exists_fixedPoint_Phi_mem (d : FwdData) {cχ m : ℝ} (hχ : ‖d.chi‖ ≤ cχ)
    (hV : ∀ n, ‖d.V n‖ ≤ m) (hsmall : 64 * LamOf d * cχ * m ≤ 1) {S : Set (L1 Z3)}
    (hS : IsClosed S) (h0S : (0 : L1 Z3) ∈ S) (hPS : ∀ a ∈ S, Phi d a ∈ S) :
    ∃ a ∈ S, ‖a‖ ≤ 32 * LamOf d * m ^ 2 ∧ Phi d a = a := by
  set Λ := LamOf d with hΛdef
  set r := 32 * Λ * m ^ 2 with hr
  have hΛ : 0 ≤ Λ := LamOf_nonneg d
  have hc0 : 0 ≤ cχ := (norm_nonneg _).trans hχ
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hV 0)
  have hcr : cχ * r ≤ m / 2 := by
    have : cχ * r = (32 * Λ * cχ * m) * m := by rw [hr]; ring
    rw [this]; nlinarith
  have hB : m + cχ * r ≤ 3 / 2 * m := by linarith
  have hB0 : 0 ≤ m + cχ * r := by positivity
  set s : Set (L1 Z3) := Metric.closedBall 0 r ∩ S
  have hsf : Set.MapsTo (Phi d) s s := by
    intro a ⟨ha, haS⟩
    refine ⟨?_, hPS a haS⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at ha ⊢
    refine (norm_Phi_le d hχ hV a).trans ?_
    have h1 : m + cχ * ‖a‖ ≤ 3 / 2 * m := le_trans (by gcongr) hB
    have h2 : (m + cχ * ‖a‖) ^ 2 ≤ (3 / 2 * m) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    calc 8 * Λ * (m + cχ * ‖a‖) ^ 2 ≤ 8 * Λ * (3 / 2 * m) ^ 2 := by gcongr
      _ ≤ r := by rw [hr]; nlinarith [sq_nonneg m]
  have hK : (16 * Λ * cχ * (m + cχ * r)) ≤ 3 / 8 := by
    have : 16 * Λ * cχ * (m + cχ * r) ≤ 16 * Λ * cχ * (3 / 2 * m) := by gcongr
    nlinarith
  have hcon : ContractingWith (3 / 8 : NNReal) (hsf.restrict (Phi d) s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx : ‖(x : L1 Z3)‖ ≤ r := by
      have := x.2.1; simp only [Metric.mem_closedBall, dist_zero_right] at this; exact this
    have hy : ‖(y : L1 Z3)‖ ≤ r := by
      have := y.2.1; simp only [Metric.mem_closedBall, dist_zero_right] at this; exact this
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [Set.MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_ofNat]
    calc ‖Phi d x - Phi d y‖ ≤ 16 * Λ * cχ * (m + cχ * r) * ‖(x : L1 Z3) - y‖ :=
          norm_Phi_sub_le d hχ hV hx hy
      _ ≤ 3 / 8 * ‖(x : L1 Z3) - y‖ := by gcongr
  have h0s : (0 : L1 Z3) ∈ s := ⟨Metric.mem_closedBall_self (by positivity), h0S⟩
  obtain ⟨a, has, hfix, -⟩ := hcon.exists_fixedPoint'
    (Metric.isClosed_closedBall.inter hS).isComplete hsf h0s
    (edist_ne_top _ _)
  refine ⟨a, has.2, ?_, hfix⟩
  have := has.1; simpa only [Metric.mem_closedBall, dist_zero_right] using this

/-- **Prop. F (i), coefficient form.** Fixed point of `Φ` in the ball of radius `32 Λ m²`. -/
theorem exists_fixedPoint_Phi (d : FwdData) {cχ m : ℝ} (hχ : ‖d.chi‖ ≤ cχ)
    (hV : ∀ n, ‖d.V n‖ ≤ m) (hsmall : 64 * LamOf d * cχ * m ≤ 1) :
    ∃ a : L1 Z3, ‖a‖ ≤ 32 * LamOf d * m ^ 2 ∧ Phi d a = a := by
  obtain ⟨a, -, ha, hfix⟩ := exists_fixedPoint_Phi_mem d hχ hV hsmall (S := Set.univ)
    isClosed_univ trivial (fun _ _ => trivial)
  exact ⟨a, ha, hfix⟩

/-! ### Odd and real coefficient families are preserved by `Φ` -/

open scoped ComplexConjugate

lemma continuous_L1_apply (k : Z3) : Continuous fun x : L1 Z3 => x k := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) (f := fun x : L1 Z3 => x k)
    fun x y => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← Pi.sub_apply, ← lp.coeFn_sub]
  exact lp.norm_apply_le_norm one_ne_zero _ k

/-- Odd in each variable: `x_{σk} = (Πσ) x_k`. -/
def IsOddC (x : L1 Z3) : Prop := ∀ s k, x (flipE s k) = sgnProd s * x k

/-- Coefficients of a real function: `x_{−k} = conj x_k`. -/
def IsRealC (x : L1 Z3) : Prop := ∀ k, x (-k) = conj (x k)

lemma isClosed_odd_real : IsClosed {x : L1 Z3 | IsOddC x ∧ IsRealC x} := by
  rw [Set.ofPred_and]
  refine IsClosed.inter ?_ ?_
  · simp only [IsOddC, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun k =>
      isClosed_eq (continuous_L1_apply _) (continuous_const.mul (continuous_L1_apply _))
  · simp only [IsRealC, Set.ofPred_forall]
    exact isClosed_iInter fun k =>
      isClosed_eq (continuous_L1_apply _) (Complex.continuous_conj.comp (continuous_L1_apply _))

lemma flipE_apply (s : Fin 3 → Bool) (k : Z3) (i : Fin 3) : flipE s k i = sg (s i) * k i := rfl

lemma flipE_flipE (s t : Fin 3 → Bool) (k : Z3) :
    flipE s (flipE t k) = flipE (fun i => xor (s i) (t i)) k := by
  funext i; simp only [flipE_apply, ← mul_assoc]
  congr 1; cases s i <;> cases t i <;> simp [sg]

lemma flipE_neg (s : Fin 3 → Bool) (k : Z3) : flipE s (-k) = -flipE s k := by
  funext i; simp [flipE_apply]

lemma sgnProd_xor (s t : Fin 3 → Bool) :
    sgnProd (fun i => xor (s i) (t i)) = sgnProd s * sgnProd t := by
  simp only [sgnProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases s i <;> cases t i <;> simp [sg]

lemma conj_sgnProd (s : Fin 3 → Bool) : conj (sgnProd s) = sgnProd s := by
  simp [sgnProd, map_prod]

lemma kn_flipE (s : Fin 3 → Bool) (k : Z3) : kn (flipE s k) = kn k := by
  simp only [kn, flipE_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  cases s i <;> simp [sg]

lemma flipE_eq_zero {s : Fin 3 → Bool} {k : Z3} : flipE s k = 0 ↔ k = 0 := by
  constructor
  · intro h; funext i
    have := congrFun h i
    rw [flipE_apply] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · cases hs : s i <;> simp [sg, hs] at h1
    · exact h1
  · rintro rfl; funext i; simp [flipE_apply]

lemma kn_neg (k : Z3) : kn (-k) = kn k := by simp [kn]

lemma invK_flipE (s : Fin 3 → Bool) (k : Z3) : invK (flipE s k) = invK k := by
  simp only [invK, flipE_eq_zero, kn_flipE]

lemma invK_neg (k : Z3) : invK (-k) = invK k := by simp only [invK, neg_eq_zero, kn_neg]

lemma conj_invK (k : Z3) : conj (invK k) = invK k := by
  unfold invK; split_ifs <;> simp

lemma dK_neg (j : Fin 3) (k : Z3) : dK j (-k) = conj (dK j k) := by
  unfold dK; simp only [neg_eq_zero, kn_neg]
  split_ifs
  · simp
  · simp only [Pi.neg_apply, Int.cast_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring

lemma Rf_apply (x : L1 Z3) (k : Z3) :
    Rf x k = ∑ s : Fin 3 → Bool, sgnProd s * x (flipE s k) := by
  rw [Rf, lp.coeFn_sum, Finset.sum_apply]
  simp [lp.coeFn_smul, reix]

lemma isOddC_Rf (x : L1 Z3) : IsOddC (Rf x) := by
  intro t k
  simp only [Rf_apply, flipE_flipE, Finset.mul_sum]
  let e : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun s i => xor (s i) (t i), invFun := fun s i => xor (s i) (t i),
      left_inv := fun s => by funext i; simp, right_inv := fun s => by funext i; simp }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [e, Equiv.coe_fn_mk, sgnProd_xor, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  ring

lemma isRealC_Rf {x : L1 Z3} (hx : IsRealC x) : IsRealC (Rf x) := by
  intro k
  simp only [Rf_apply, flipE_neg, map_sum, map_mul, conj_sgnProd]
  exact Finset.sum_congr rfl fun s _ => by rw [hx]

lemma isRealC_mulE (g : Z3 → ℂ) (hg) (hgr : ∀ k, g (-k) = conj (g k)) {x : L1 Z3}
    (hx : IsRealC x) : IsRealC (mulE g hg x) := by
  intro k; simp [mulE, hgr, hx k]

lemma isRealC_cv {x y : L1 Z3} (hx : IsRealC x) (hy : IsRealC y) : IsRealC (cv x y) := by
  intro k
  simp only [cv, conv, L1.mk_apply, Complex.conj_tsum, map_mul]
  rw [← (Equiv.neg Z3).tsum_eq]
  congr 1 with l
  simp only [Equiv.neg_apply]
  rw [hx l, show -k - -l = -(k - l) by abel, hy]

lemma isRealC_add {x y : L1 Z3} (hx : IsRealC x) (hy : IsRealC y) : IsRealC (x + y) := by
  intro k; simp [hx k, hy k]

lemma isRealC_neg {x : L1 Z3} (hx : IsRealC x) : IsRealC (-x) := by
  intro k; simp [hx k]

lemma isRealC_sum {ι' : Type*} (t : Finset ι') (f : ι' → L1 Z3) (hf : ∀ i, IsRealC (f i)) :
    IsRealC (∑ i ∈ t, f i) := by
  intro k
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => hf i k

/-- All data are coefficient families of real functions. -/
def FwdData.IsReal (d : FwdData) : Prop :=
  IsRealC d.chi ∧ (∀ i j, IsRealC (d.α i j)) ∧ IsRealC d.κ ∧ ∀ n, IsRealC (d.V n)

lemma isRealC_Dop (n : Fin 4) {a : L1 Z3} (ha : IsRealC a) : IsRealC (Dop n a) := by
  cases n using Fin.cases
  · exact isRealC_mulE _ norm_invK_le (fun k => by rw [invK_neg, conj_invK]) ha
  · exact isRealC_mulE _ (norm_dK_le _) (dK_neg _) ha

lemma isRealC_bop {d : FwdData} (hd : d.IsReal) {a : L1 Z3} (ha : IsRealC a) :
    IsRealC (bop d a) := by
  obtain ⟨hχ, hα, hκ, hV⟩ := hd
  have hU : ∀ n, IsRealC (Uop d n a) := fun n =>
    isRealC_add (hV n) (isRealC_cv hχ (isRealC_Dop n ha))
  exact isRealC_add (isRealC_sum _ _ fun i => isRealC_sum _ _ fun j =>
    isRealC_cv (hα i j) (isRealC_cv (hU _) (hU _))) (isRealC_cv hκ (isRealC_cv (hU _) (hU _)))

lemma isOddC_Phi (d : FwdData) (a : L1 Z3) : IsOddC (Phi d a) := by
  intro s k
  simp only [Phi, lp.coeFn_neg, Pi.neg_apply, mulE, L1.mk_apply, invK_flipE, isOddC_Rf _ s k]
  ring

lemma isRealC_Phi {d : FwdData} (hd : d.IsReal) {a : L1 Z3} (ha : IsRealC a) :
    IsRealC (Phi d a) :=
  isRealC_neg (isRealC_mulE _ norm_invK_le (fun k => by rw [invK_neg, conj_invK])
    (isRealC_Rf (isRealC_bop hd ha)))

/-- **Prop. F (i), coefficient form, odd and real.** For real data, `Φ` has a fixed point `a`
that is odd in each variable and real, with `‖a‖₁ ≤ 32 Λ m²`. -/
theorem exists_fixedPoint_Phi_oddReal (d : FwdData) (hd : d.IsReal) {cχ m : ℝ}
    (hχ : ‖d.chi‖ ≤ cχ) (hV : ∀ n, ‖d.V n‖ ≤ m) (hsmall : 64 * LamOf d * cχ * m ≤ 1) :
    ∃ a : L1 Z3, IsOddC a ∧ IsRealC a ∧ ‖a‖ ≤ 32 * LamOf d * m ^ 2 ∧ Phi d a = a := by
  obtain ⟨a, ⟨hao, har⟩, ha, hfix⟩ := exists_fixedPoint_Phi_mem d hχ hV hsmall isClosed_odd_real
    ⟨fun s k => by simp, fun k => by simp⟩ (fun a ha => ⟨isOddC_Phi d a, isRealC_Phi hd ha.2⟩)
  exact ⟨a, hao, har, ha, hfix⟩

/-! ### Fourier series on `T³`: products and derivatives -/

/-- `ℓ¹`-weight `Σ_j |k_j|` (bounds the operator norm of `x ↦ k·x` for the sup norm). -/
def k1 (k : Z3) : ℝ := ∑ j, |(k j : ℝ)|

lemma k1_nonneg (k : Z3) : 0 ≤ k1 k := by unfold k1; positivity

/-- `x ↦ i k·x` as a real-linear map `ℝ³ → ℂ`. -/
def Lk (k : Z3) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  ∑ j, (Complex.I * (k j : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))

lemma Lk_apply (k : Z3) (x : Fin 3 → ℝ) :
    Lk k x = Complex.I * ((∑ j, (k j : ℝ) * x j : ℝ) : ℂ) := by
  simp only [Lk, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum]; congr 1 with j; ring

lemma norm_Lk_le (k : Z3) : ‖Lk k‖ ≤ k1 k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (k1_nonneg k) fun x => ?_
  rw [Lk_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, k1,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm x j) (abs_nonneg _)

/-- The character `e_k(x) = e^{i k·x}`. -/
def ex (k : Z3) (x : Fin 3 → ℝ) : ℂ := Complex.exp (Lk k x)

lemma norm_ex (k : Z3) (x : Fin 3 → ℝ) : ‖ex k x‖ = 1 := by
  rw [ex, Lk_apply, Complex.norm_exp_I_mul_ofReal]

lemma ex_add (k l : Z3) (x : Fin 3 → ℝ) : ex (k + l) x = ex k x * ex l x := by
  rw [ex, ex, ex, ← Complex.exp_add, Lk_apply, Lk_apply, Lk_apply]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  push_cast; ring

lemma hasFDerivAt_ex (k : Z3) (x : Fin 3 → ℝ) : HasFDerivAt (ex k) (ex k x • Lk k) x :=
  (Lk k).hasFDerivAt.cexp

lemma continuous_ex (k : Z3) : Continuous (ex k) :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_ex k x).continuousAt

/-- Coefficients of a product are the convolution: `(Σ c_k e_k)(Σ d_k e_k) = Σ (c⋆d)_k e_k`. -/
theorem tsum_ex_mul (c d : L1 Z3) (x : Fin 3 → ℝ) :
    (∑' k, c k * ex k x) * (∑' k, d k * ex k x) = ∑' k, cv c d k * ex k x :=
  tsum_mul_tsum_eq_tsum_conv (L1.summable c) (L1.summable d) (fun a b => ex_add a b x)
    (fun a => norm_ex a x)

section series

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- A vector-valued Fourier series `Σ_k e_k(x) b_k`. -/
def serF (b : Z3 → F) (x : Fin 3 → ℝ) : F := ∑' k, ex k x • b k

/-- Coefficients of the derivative series. -/
def dser (b : Z3 → F) (k : Z3) : (Fin 3 → ℝ) →L[ℝ] F := (Lk k).smulRight (b k)

omit [CompleteSpace F] in
lemma norm_dser_le (b : Z3 → F) (k : Z3) : ‖dser b k‖ ≤ k1 k * ‖b k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (k1_nonneg k) (norm_nonneg _))
    fun v => ?_
  rw [dser, ContinuousLinearMap.smulRight_apply, norm_smul]
  calc ‖Lk k v‖ * ‖b k‖ ≤ (‖Lk k‖ * ‖v‖) * ‖b k‖ :=
        mul_le_mul_of_nonneg_right ((Lk k).le_opNorm v) (norm_nonneg _)
    _ ≤ (k1 k * ‖v‖) * ‖b k‖ := by gcongr; exact norm_Lk_le k
    _ = k1 k * ‖b k‖ * ‖v‖ := by ring

lemma continuous_serF (b : Z3 → F) (hb : Summable fun k => ‖b k‖) : Continuous (serF b) :=
  continuous_tsum (fun k => (continuous_ex k).smul continuous_const) hb
    (fun k x => by rw [norm_smul, norm_ex, one_mul])

theorem hasFDerivAt_serF (b : Z3 → F) (hb : Summable fun k => ‖b k‖)
    (hb1 : Summable fun k => k1 k * ‖b k‖) (x : Fin 3 → ℝ) :
    HasFDerivAt (serF b) (serF (dser b) x) x := by
  have h := hasFDerivAt_tsum (𝕜 := ℝ) (f := fun k y => ex k y • b k)
    (f' := fun k y => ex k y • dser b k) hb1
    (fun k y => by
      have := (hasFDerivAt_ex k y).smul_const (b k)
      convert this using 1
      ext v; simp [dser, smul_smul])
    (fun k y => by rw [norm_smul, norm_ex, one_mul]; exact norm_dser_le b k)
    (x₀ := 0) (hb.of_norm_bounded fun k => by rw [norm_smul, norm_ex, one_mul]) x
  exact h

theorem contDiff_serF : ∀ (n : ℕ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] (b : Z3 → G), Summable (fun k => (1 + k1 k) ^ n * ‖b k‖) →
    ContDiff ℝ n (serF b)
  | 0, G, _, _, _, b, hb => by
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_serF b (by simpa using hb)
  | n + 1, G, _, _, _, b, hb => by
      have hb0 : Summable fun k => ‖b k‖ := hb.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => le_mul_of_one_le_left (norm_nonneg _)
          (one_le_pow₀ (by linarith [k1_nonneg k])))
      have hb1 : Summable fun k => k1 k * ‖b k‖ := hb.of_nonneg_of_le
        (fun k => mul_nonneg (k1_nonneg k) (norm_nonneg _))
        (fun k => mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_left zero_le_one).trans
            (le_self_pow₀ (by linarith [k1_nonneg k]) (by omega))) (norm_nonneg _))
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
      refine ⟨serF (dser b), contDiff_serF n (dser b) ?_, hasFDerivAt_serF b hb0 hb1⟩
      refine hb.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (by linarith [k1_nonneg k]) _)
        (norm_nonneg _)) fun k => ?_
      have h1 : 0 ≤ 1 + k1 k := by linarith [k1_nonneg k]
      calc (1 + k1 k) ^ n * ‖dser b k‖ ≤ (1 + k1 k) ^ n * (k1 k * ‖b k‖) :=
            mul_le_mul_of_nonneg_left (norm_dser_le b k) (pow_nonneg h1 n)
        _ ≤ (1 + k1 k) ^ n * ((1 + k1 k) * ‖b k‖) := by
            gcongr; linarith
        _ = (1 + k1 k) ^ (n + 1) * ‖b k‖ := by ring

/-- Directional derivative of a Fourier series: `∂_j Σ e_k b_k = Σ e_k (i k_j) b_k`. -/
theorem fderiv_serF_apply (b : Z3 → F) (hb : Summable fun k => ‖b k‖)
    (hb1 : Summable fun k => k1 k * ‖b k‖) (x v : Fin 3 → ℝ) :
    fderiv ℝ (serF b) x v = serF (fun k => Lk k v • b k) x := by
  rw [(hasFDerivAt_serF b hb hb1 x).fderiv, serF, serF]
  have hs : Summable fun k => ex k x • dser b k :=
    Summable.of_norm_bounded (hb1) fun k => by
      rw [norm_smul, norm_ex, one_mul]; exact norm_dser_le b k
  have := (ContinuousLinearMap.apply ℝ F v).map_tsum hs
  simp only [ContinuousLinearMap.apply_apply] at this
  rw [this]
  exact tsum_congr fun k => by simp [dser]

end series

/-! ### The fixed point as a function -/

lemma k1_le_three_kn (k : Z3) : k1 k ≤ 3 * kn k := by
  unfold k1
  calc ∑ j, |(k j : ℝ)| ≤ ∑ _j : Fin 3, kn k := Finset.sum_le_sum fun j _ => abs_le_kn k j
    _ = 3 * kn k := by simp

lemma ex_neg (k : Z3) (x : Fin 3 → ℝ) : ex (-k) x = conj (ex k x) := by
  rw [ex, ex, ← Complex.exp_conj, Lk_apply, Lk_apply]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- A real coefficient family gives a real series. -/
theorem conj_serF_of_isRealC {c : L1 Z3} (hc : IsRealC c) (x : Fin 3 → ℝ) :
    conj (serF (fun k => c k) x) = serF (fun k => c k) x := by
  simp only [serF, smul_eq_mul, Complex.conj_tsum, map_mul]
  rw [← (Equiv.neg Z3).tsum_eq]
  congr 1 with k
  simp only [Equiv.neg_apply, ex_neg, hc k, Complex.conj_conj]

lemma Rf_zero_apply (x : L1 Z3) : Rf x 0 = 0 := by
  have h := isOddC_Rf x (fun _ => true) 0
  have h0 : flipE (fun _ => true) 0 = 0 := by funext i; simp [flipE_apply]
  have hs : sgnProd (fun _ => true) = -1 := by simp [sgnProd, sg]; norm_num
  rw [h0, hs] at h
  linear_combination h / 2

/-- Coefficients `ŵ_k = a_k / |k|` of the fixed point. -/
def Wof (a : L1 Z3) : L1 Z3 := mulE invK norm_invK_le a

/-- `−|k|² ŵ_k = (R b)_k` at a fixed point: `Δw = R b(w)`. -/
theorem neg_kn_sq_Wof {d : FwdData} {a : L1 Z3} (hfix : Phi d a = a) (k : Z3) :
    -((kn k : ℂ) ^ 2) * Wof a k = Rf (bop d a) k := by
  by_cases hk : k = 0
  · subst hk; simp [Wof, mulE, invK, Rf_zero_apply]
  · have h1 := one_le_kn hk
    have hne : (kn k : ℂ) ≠ 0 := by exact_mod_cast (by linarith : kn k ≠ 0)
    have ha : a k = -invK k * Rf (bop d a) k := by
      conv_lhs => rw [← hfix]
      simp [Phi, mulE]
    simp only [Wof, mulE, L1.mk_apply, ha, invK, hk, ite_false]
    push_cast
    field_simp

theorem norm_Wof_weight_le {d : FwdData} {a : L1 Z3} (hfix : Phi d a = a) (k : Z3) :
    (1 + k1 k) ^ 2 * ‖Wof a k‖ ≤ 16 * ‖Rf (bop d a) k‖ := by
  by_cases hk : k = 0
  · subst hk; simp [Wof, mulE, invK]
  · have h1 := one_le_kn hk
    have hW := neg_kn_sq_Wof hfix k
    have hn : ‖Rf (bop d a) k‖ = kn k ^ 2 * ‖Wof a k‖ := by
      rw [← hW, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    rw [hn]
    have h3 : (1 + k1 k) ^ 2 ≤ 16 * kn k ^ 2 := by
      have := k1_le_three_kn k
      nlinarith [k1_nonneg k]
    nlinarith [norm_nonneg (Wof a k)]

theorem summable_Wof_weight {d : FwdData} {a : L1 Z3} (hfix : Phi d a = a) :
    Summable fun k => (1 + k1 k) ^ 2 * ‖Wof a k‖ :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (by linarith [k1_nonneg k]) _)
    (norm_nonneg _)) (norm_Wof_weight_le hfix) ((L1.summable _).mul_left 16)

/-- `∂_{v'} ∂_v Σ e_k b_k = Σ e_k (Lk v')(Lk v) b_k` for coefficients with
`Σ (1 + Σ|k_j|)² ‖b_k‖ < ∞`. -/
theorem fderiv_fderiv_serF {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (b : Z3 → F) (hb : Summable fun k => (1 + k1 k) ^ 2 * ‖b k‖) (x v v' : Fin 3 → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ (serF b) y v) x v' =
      serF (fun k => Lk k v' • Lk k v • b k) x := by
  have hk : ∀ k, 0 ≤ k1 k := k1_nonneg
  have hb0 : Summable fun k => ‖b k‖ := hb.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [hk k])))
  have hb1 : Summable fun k => k1 k * ‖b k‖ := hb.of_nonneg_of_le
    (fun k => mul_nonneg (hk k) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (by nlinarith [hk k]) (norm_nonneg _))
  have hb2 : Summable fun k => k1 k * (k1 k * ‖b k‖) := hb.of_nonneg_of_le
    (fun k => mul_nonneg (hk k) (mul_nonneg (hk k) (norm_nonneg _)))
    (fun k => by nlinarith [hk k, norm_nonneg (b k), mul_nonneg (hk k) (norm_nonneg (b k))])
  have hfun : (fun y => fderiv ℝ (serF b) y v) = serF (fun k => Lk k v • b k) := by
    funext y; exact fderiv_serF_apply b hb0 hb1 y v
  have hc0 : Summable fun k => ‖Lk k v • b k‖ := hb1.mul_right ‖v‖ |>.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => by
      rw [norm_smul]
      calc ‖Lk k v‖ * ‖b k‖ ≤ (‖Lk k‖ * ‖v‖) * ‖b k‖ :=
            mul_le_mul_of_nonneg_right ((Lk k).le_opNorm v) (norm_nonneg _)
        _ ≤ (k1 k * ‖v‖) * ‖b k‖ := by gcongr; exact norm_Lk_le k
        _ = k1 k * ‖b k‖ * ‖v‖ := by ring)
  have hc1 : Summable fun k => k1 k * ‖Lk k v • b k‖ := (hb2.mul_right ‖v‖).of_nonneg_of_le
    (fun k => mul_nonneg (hk k) (norm_nonneg _)) (fun k => by
      rw [norm_smul]
      have : ‖Lk k v‖ ≤ k1 k * ‖v‖ := ((Lk k).le_opNorm v).trans (by gcongr; exact norm_Lk_le k)
      calc k1 k * (‖Lk k v‖ * ‖b k‖) ≤ k1 k * ((k1 k * ‖v‖) * ‖b k‖) := by
            have := hk k; gcongr
        _ = k1 k * (k1 k * ‖b k‖) * ‖v‖ := by ring)
  rw [hfun, fderiv_serF_apply _ hc0 hc1 x v']

/-! ### Series of `ℓ¹` operations -/

lemma summable_ex_smul (c : L1 Z3) (x : Fin 3 → ℝ) : Summable fun k => ex k x • c k :=
  Summable.of_norm_bounded (L1.summable c) fun k => by rw [norm_smul, norm_ex, one_mul]

lemma serF_add (c c' : L1 Z3) (x : Fin 3 → ℝ) :
    serF ⇑(c + c') x = serF ⇑c x + serF ⇑c' x := by
  simp only [serF, lp.coeFn_add, Pi.add_apply, smul_add]
  exact (summable_ex_smul c x).tsum_add (summable_ex_smul c' x)

lemma serF_neg (c : L1 Z3) (x : Fin 3 → ℝ) : serF ⇑(-c) x = -serF ⇑c x := by
  simp only [serF, lp.coeFn_neg, Pi.neg_apply, smul_neg, tsum_neg]

lemma serF_smul (r : ℂ) (c : L1 Z3) (x : Fin 3 → ℝ) : serF ⇑(r • c) x = r * serF ⇑c x := by
  simp only [serF, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]; congr 1 with k; ring

lemma serF_sum {ι' : Type*} (t : Finset ι') (f : ι' → L1 Z3) (x : Fin 3 → ℝ) :
    serF ⇑(∑ i ∈ t, f i) x = ∑ i ∈ t, serF ⇑(f i) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [serF]
  | insert i t hi ih => rw [Finset.sum_insert hi, serF_add, ih, Finset.sum_insert hi]

lemma serF_cv (c c' : L1 Z3) (x : Fin 3 → ℝ) : serF ⇑(cv c c') x = serF ⇑c x * serF ⇑c' x := by
  simp only [serF, smul_eq_mul]
  rw [show (fun k => ex k x * c k) = fun k => c k * ex k x from funext fun _ => mul_comm _ _,
    show (fun k => ex k x * c' k) = fun k => c' k * ex k x from funext fun _ => mul_comm _ _,
    tsum_ex_mul]
  congr 1 with k; ring

/-- The point reflection `x ↦ (σ_i x_i)`. -/
def flipPt (s : Fin 3 → Bool) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (sg (s i) : ℝ) * x i

lemma ex_flipE (s : Fin 3 → Bool) (k : Z3) (x : Fin 3 → ℝ) :
    ex (flipE s k) x = ex k (flipPt s x) := by
  rw [ex, ex, Lk_apply, Lk_apply]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [flipE_apply, flipPt, Int.cast_mul]; ring

lemma serF_reix_flipE (s : Fin 3 → Bool) (c : L1 Z3) (x : Fin 3 → ℝ) :
    serF ⇑(reix (flipE s) c) x = serF ⇑c (flipPt s x) := by
  have hinv : ∀ k, flipE s (flipE s k) = k := fun k => (flipE s).left_inv k
  simp only [serF, reix, L1.mk_apply]
  calc ∑' k, ex k x • c (flipE s k) = ∑' k, ex (flipE s (flipE s k)) x • c (flipE s k) := by
        simp only [hinv]
    _ = ∑' k, ex (flipE s k) x • c k := (flipE s).tsum_eq (fun k => ex (flipE s k) x • c k)
    _ = ∑' k, ex k (flipPt s x) • c k := by simp only [ex_flipE]

lemma serF_Rf (c : L1 Z3) (x : Fin 3 → ℝ) :
    serF ⇑(Rf c) x = ∑ s : Fin 3 → Bool, sgnProd s * serF ⇑c (flipPt s x) := by
  rw [Rf, serF_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [serF_smul, serF_reix_flipE]

/-- `∂_j w` at a fixed point is the series of `Dop (j+1) a`. -/
theorem fderiv_serF_Wof {d : FwdData} {a : L1 Z3} (hfix : Phi d a = a) (j : Fin 3)
    (x : Fin 3 → ℝ) :
    fderiv ℝ (serF ⇑(Wof a)) x (Pi.single j 1) = serF ⇑(Dop j.succ a) x := by
  have hw := summable_Wof_weight hfix
  have hk : ∀ k, 0 ≤ k1 k := k1_nonneg
  rw [fderiv_serF_apply _ (L1.summable _) ((hw).of_nonneg_of_le
    (fun k => mul_nonneg (hk k) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_right (by nlinarith [hk k]) (norm_nonneg _))) x]
  simp only [serF, Dop, Fin.cases_succ, mulE, L1.mk_apply, Wof]
  congr 1 with k
  rw [Lk_apply]
  simp only [smul_eq_mul, dK, invK]
  split_ifs
  · simp
  · simp [Pi.single_apply, mul_left_comm, mul_assoc]
    ring

end MathlibExt.Analysis.Scattering.QuadGradForward3D
