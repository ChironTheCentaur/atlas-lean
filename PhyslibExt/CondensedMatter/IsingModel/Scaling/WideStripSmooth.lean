/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.WideStrip
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TwoMirrorsSmooth

/-!
# Outer Groups on a Wide Strip from a Smooth Gram Realization (Qiu, `lem:wide`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, Lemma `lem:wide`. Input: a smooth `v : ℝ → E` whose Gram matrix has the form
`⟪v x, v y⟫ = g (x + y)` for `|x|, |y| < r` (in the application `v = V_F`, by reflection
positivity). Output, on every narrower strip `|Re z| < a` (`a < r`): a holomorphic `V` extending
`v` with `‖V (x + iy)‖ = ‖v x‖`.

Steps (credit: Z. Qiu):
* `taylorBound_of_gram_explicit`: the Taylor bound of `TwoMirrorsSmooth.taylorBound_of_gram` with
  its constant written out, `C = √((‖v(r/2)‖² + ‖v(-r/2)‖²)/2)`; translated to any centre and made
  uniform on `|x| < a` by compactness.
* `iteratedDeriv_eq_tshift`: real analyticity, `v^{(j)}(x') = ∑ₖ (x'-x)^k/k! v^{(j+k)}(x)`, from
  Taylor's theorem with the uniform bound.
* `stripData_of_gram_lt`, `lem_wide`: the hypotheses of `WideStrip.StripData`, and Qiu's statement.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.WideStrip

open Complex Finset ComplexConjugate Set Filter Topology
open scoped Nat ContDiff
open StatMech.Ising.Scaling.TwoMirrors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- `TwoMirrorsSmooth.taylorBound_of_gram` with the constant written out (same proof). -/
theorem taylorBound_of_gram_explicit {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℂ} (hG : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = g (x + y)) :
    TaylorBound (Real.sqrt ((‖v (r / 2)‖ ^ 2 + ‖v ((-r) / 2)‖ ^ 2) / 2)) (r / 2)
      (fun k => iteratedDeriv k v 0) := by
  set gc : ℝ → ℂ := fun t => ⟪v (t / 2), v (t / 2)⟫ with hgc
  have hgc_smooth : ContDiff ℝ ∞ gc := by
    have : ContDiff ℝ ∞ fun t : ℝ => v (t / 2) := hv.comp (contDiff_id.div_const 2)
    exact this.inner ℂ this
  have hG' : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = gc (x + y) := by
    intro x y hx hy
    have hm : |(x + y) / 2| < r := by
      rw [abs_div, abs_two]; linarith [abs_add_le x y]
    rw [hG x y hx hy, hgc]
    simp only
    rw [hG _ _ hm hm, add_halves]
  set Gr : ℝ → ℝ := fun t => (gc t).re with hGr
  have hGr_smooth : ContDiff ℝ ∞ Gr := reCLM.contDiff.comp hgc_smooth
  have hGr_deriv : ∀ k t, iteratedDeriv k Gr t = (iteratedDeriv k gc t).re := fun k t => by
    have := iteratedDeriv_clm_apply reCLM hgc_smooth k t
    simpa using this
  have heven : ∀ i : ℕ, ∀ t, |t| ≤ r →
      iteratedDeriv (2 * i) Gr t = ‖iteratedDeriv i v (t / 2)‖ ^ 2 := by
    intro i t ht
    have ht2 : |t / 2| < r := by rw [abs_div, abs_two]; linarith
    have h := inner_iteratedDeriv_of_gram hv hG' i i ht2 ht2
    rw [add_halves, show i + i = 2 * i by ring] at h
    rw [hGr_deriv, ← h, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hpos : ∀ i : ℕ, ∀ t, |t| ≤ r → 0 ≤ iteratedDeriv (2 * i) Gr t := fun i t ht => by
    rw [heven i t ht]; positivity
  set K : ℝ := (Gr r + Gr (-r)) / 2 with hK
  have hK0 : 0 ≤ K := by
    have h1 := heven 0 r (by rw [abs_of_pos hr])
    have h2 := heven 0 (-r) (by rw [abs_neg, abs_of_pos hr])
    simp only [mul_zero, iteratedDeriv_zero] at h1 h2
    rw [hK, h1, h2]; positivity
  have hKv : K = (‖v (r / 2)‖ ^ 2 + ‖v ((-r) / 2)‖ ^ 2) / 2 := by
    have h1 := heven 0 r (by rw [abs_of_pos hr])
    have h2 := heven 0 (-r) (by rw [abs_neg, abs_of_pos hr])
    simp only [mul_zero, iteratedDeriv_zero] at h1 h2
    rw [hK, h1, h2]
  rw [← hKv]
  intro j
  have hT := even_taylor_bound hGr_smooth hr hpos j
  rw [heven j 0 (by simp [hr.le]), zero_div] at hT
  have hr2 : (0 : ℝ) < r ^ (2 * j) := by positivity
  have hf2 : (0 : ℝ) < ((2 * j)! : ℝ) := by exact_mod_cast (2 * j).factorial_pos
  have hsq : ‖iteratedDeriv j v 0‖ ^ 2 ≤ K * ((2 * j)! : ℝ) / r ^ (2 * j) := by
    rw [le_div_iff₀ hr2, hK]
    have := hT
    rw [div_eq_mul_inv] at this
    have h' : ‖iteratedDeriv j v 0‖ ^ 2 * r ^ (2 * j) ≤ (Gr r + Gr (-r)) / 2 * ((2 * j)! : ℝ) := by
      have e : 2 * (‖iteratedDeriv j v 0‖ ^ 2 * r ^ (2 * j) * ((2 * j)! : ℝ)⁻¹) =
          2 * (‖iteratedDeriv j v 0‖ ^ 2 * r ^ (2 * j)) / ((2 * j)! : ℝ) := by ring
      rw [e, div_le_iff₀ hf2] at this
      linarith
    linarith
  have hRHS : 0 ≤ Real.sqrt K * (j ! : ℝ) / (r / 2) ^ j := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hRHS two_ne_zero).1 ?_
  calc ‖iteratedDeriv j v 0‖ ^ 2 ≤ K * ((2 * j)! : ℝ) / r ^ (2 * j) := hsq
    _ ≤ K * (4 ^ j * (j ! : ℝ) ^ 2) / r ^ (2 * j) := by
        gcongr; exact factorial_two_mul_le j
    _ = (Real.sqrt K * (j ! : ℝ) / (r / 2) ^ j) ^ 2 := by
        rw [show (4 : ℝ) ^ j = (2 ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
          show r ^ (2 * j) = (r ^ j) ^ 2 by rw [← pow_mul, mul_comm], div_pow, mul_pow,
          Real.sq_sqrt hK0, div_pow]
        field_simp

omit [InnerProductSpace ℂ E] in
/-- A larger constant keeps a Taylor bound. -/
theorem taylorBound_mono {C C' ρ : ℝ} {a : ℕ → E} (ha : TaylorBound C ρ a) (hρ : 0 < ρ)
    (hC : C ≤ C') : TaylorBound C' ρ a := fun k =>
  (ha k).trans (by gcongr)

/-- The explicit Taylor bound at any centre `x₀` with `|x₀| + d ≤ r`. -/
theorem taylorBound_of_gram_add_le {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {r d x₀ : ℝ} (hd : 0 < d)
    (hx₀ : |x₀| + d ≤ r) {g : ℝ → ℂ}
    (hG : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = g (x + y)) :
    TaylorBound (Real.sqrt ((‖v (x₀ + d / 2)‖ ^ 2 + ‖v (x₀ + (-d) / 2)‖ ^ 2) / 2)) (d / 2)
      (fun k => iteratedDeriv k v x₀) := by
  have hv' : ContDiff ℝ ∞ (fun t => v (x₀ + t)) := hv.comp (contDiff_const.add contDiff_id)
  have hG' : ∀ t s : ℝ, |t| < d → |s| < d →
      ⟪v (x₀ + t), v (x₀ + s)⟫ = (fun u => g (2 * x₀ + u)) (t + s) := by
    intro t s ht hs
    rw [hG _ _ (by linarith [abs_add_le x₀ t]) (by linarith [abs_add_le x₀ s])]
    congr 1; ring
  have h := taylorBound_of_gram_explicit (v := fun t => v (x₀ + t))
    (g := fun u => g (2 * x₀ + u)) hv' hd hG'
  intro k
  have e := congrFun (iteratedDeriv_comp_const_add k v x₀) 0
  simp only [add_zero] at e
  have := h k
  simp only [e] at this
  exact this

/-- Hankel structure of the derivative data. -/
theorem isHankel_iteratedDeriv {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {r : ℝ} {g : ℝ → ℂ}
    (hG : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = g (x + y)) {x : ℝ} (hx : |x| < r) :
    IsHankel (fun k => iteratedDeriv k v x) := by
  intro p q p' q' h
  simp only
  rw [inner_iteratedDeriv_of_gram hv hG p q hx hx, inner_iteratedDeriv_of_gram hv hG p' q' hx hx, h]

theorem iteratedDeriv_iteratedDeriv' (f : ℝ → E) (j k : ℕ) :
    iteratedDeriv k (iteratedDeriv j f) = iteratedDeriv (j + k) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    add_comm, Function.iterate_add_apply]

theorem factorial_le_four_pow (n j : ℕ) :
    ((n + 1 + j)! : ℝ) ≤ 4 ^ (n + 1) * 2 ^ j * (j ! : ℝ) * (n ! : ℝ) := by
  have h1 : (n + 1 + j).choose j * (n + 1)! * j ! = (n + 1 + j)! :=
    Nat.add_choose_mul_factorial_mul_factorial (n + 1) j
  have h2 : (n + 1 + j).choose j ≤ 2 ^ (n + 1 + j) := Nat.choose_le_two_pow _ _
  have h3 : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self).le
  have h4 : ((n + 1 + j)! : ℝ) = ((n + 1 + j).choose j : ℝ) * ((n + 1 : ℕ) : ℝ) * n ! * j ! := by
    rw [← h1, Nat.factorial_succ]; push_cast; ring
  rw [h4]
  have h2' : ((n + 1 + j).choose j : ℝ) ≤ 2 ^ (n + 1) * 2 ^ j := by
    rw [← pow_add]; exact_mod_cast h2
  have h3' : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast h3
  have hj : (0 : ℝ) ≤ j ! := by positivity
  have hn : (0 : ℝ) ≤ n ! := by positivity
  calc ((n + 1 + j).choose j : ℝ) * ((n + 1 : ℕ) : ℝ) * n ! * j !
      ≤ (2 ^ (n + 1) * 2 ^ j) * 2 ^ (n + 1) * n ! * j ! := by gcongr
    _ = 4 ^ (n + 1) * 2 ^ j * (j ! : ℝ) * (n ! : ℝ) := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

variable [CompleteSpace E]

/-- **Real analyticity from a uniform Taylor bound** (forward direction): on `[x, x']`, with
`x' - x < ρ / 8`, the derivatives at `x'` are the Taylor shift of those at `x`. -/
theorem iteratedDeriv_eq_tshift_of_le {f : ℝ → E} (hf : ContDiff ℝ ∞ f) {C ρ : ℝ} (hρ : 0 < ρ)
    {x x' : ℝ} (hxx : x ≤ x') (hh : x' - x < ρ / 8)
    (hB : ∀ y ∈ Icc x x', TaylorBound C ρ (fun k => iteratedDeriv k f y)) (j : ℕ) :
    iteratedDeriv j f x' = tshift ((x' - x : ℝ) : ℂ) (fun k => iteratedDeriv k f x) j := by
  rcases eq_or_lt_of_le hxx with heq | hlt
  · subst heq; simp [tshift_zero]
  set h : ℝ := x' - x with hh_def
  have hpos : 0 < h := by linarith
  have ha := hB x (left_mem_Icc.2 hxx)
  have hsn : ‖((h : ℝ) : ℂ)‖ < ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]; linarith
  set F := iteratedDeriv j f
  have hF : ContDiff ℝ ∞ F := by
    rw [show F = deriv^[j] f from iteratedDeriv_eq_iterate]; exact hf.iterate_deriv j
  have hu := uniqueDiffOn_Icc hlt
  have hwithin : ∀ k, ∀ y ∈ Icc x x', iteratedDerivWithin k F (Icc x x') y =
      iteratedDeriv (j + k) f y := fun k y hy => by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hF.contDiffAt.of_le (natCast_le_infty k)) hy,
      iteratedDeriv_iteratedDeriv']
  -- partial sums of the Taylor shift are Taylor polynomials
  set S : ℕ → E := fun n => ∑ k ∈ range n, (((h : ℂ)) ^ k / (k ! : ℂ)) •
    (fun k => iteratedDeriv k f x) (j + k)
  have hS : ∀ n, taylorWithinEval F n (Icc x x') x x' = S (n + 1) := by
    intro n
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hwithin k x (left_mem_Icc.2 hxx), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    congr 1; simp [hh_def, div_eq_inv_mul]
  -- remainder bound
  set K0 : ℝ := C * 2 ^ j * j ! / ρ ^ j
  set q : ℝ := 4 * h / ρ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [div_lt_one hρ]; linarith
  have hrem : ∀ n, ‖F x' - S (n + 1)‖ ≤ K0 * q ^ (n + 1) := by
    intro n
    rw [← hS n]
    have hbound : ∀ y ∈ Icc x x', ‖iteratedDerivWithin (n + 1) F (Icc x x') y‖ ≤
        C * (n + 1 + j)! / ρ ^ (n + 1 + j) := fun y hy => by
      rw [hwithin _ y hy, add_comm j]; exact hB y hy _
    have hT := taylor_mean_remainder_bound (hF.contDiffOn.of_le (by exact_mod_cast le_top))
      (right_mem_Icc.2 hxx) hbound
    refine hT.trans ?_
    rw [← hh_def]
    have hC : 0 ≤ C := le_trans (norm_nonneg _) (by simpa using ha 0)
    have hn : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
    have hfac := factorial_le_four_pow n j
    calc C * ((n + 1 + j)! : ℝ) / ρ ^ (n + 1 + j) * h ^ (n + 1) / n !
        ≤ C * (4 ^ (n + 1) * 2 ^ j * (j ! : ℝ) * (n ! : ℝ)) / ρ ^ (n + 1 + j) * h ^ (n + 1) /
            n ! := by gcongr
      _ = K0 * q ^ (n + 1) := by
          simp only [K0, q]; rw [div_pow, mul_pow, pow_add]; field_simp; ring
  -- convergence
  have hlim : Tendsto (fun n => S (n + 1)) atTop (𝓝 (F x')) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto (fun n : ℕ => K0 * q ^ (n + 1)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
      simpa using this.const_mul K0
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hg
    rw [norm_sub_rev]; exact hrem n
  have hsum := ((summable_tshift hρ ha hsn j).of_norm).hasSum.tendsto_sum_nat
  have hsum' := hsum.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlim hsum'

/-- **Real coherence** in both directions. -/
theorem iteratedDeriv_eq_tshift {f : ℝ → E} (hf : ContDiff ℝ ∞ f) {C ρ a : ℝ} (hρ : 0 < ρ)
    (hB : ∀ y, |y| < a → TaylorBound C ρ (fun k => iteratedDeriv k f y)) {x x' : ℝ}
    (hx : |x| < a) (hx' : |x'| < a) (hh : |x' - x| < ρ / 8) :
    (fun k => iteratedDeriv k f x') = tshift ((x' - x : ℝ) : ℂ) (fun k => iteratedDeriv k f x) := by
  have hIcc : ∀ {u w : ℝ}, |u| < a → |w| < a → ∀ y ∈ Icc u w, |y| < a := by
    intro u w hu hw y hy
    rw [abs_lt] at hu hw ⊢; constructor <;> linarith [hy.1, hy.2]
  rcases le_total x x' with hle | hle
  · funext j
    exact iteratedDeriv_eq_tshift_of_le hf hρ hle (by rw [abs_lt] at hh; linarith)
      (fun y hy => hB y (hIcc hx hx' y hy)) j
  · have hback : (fun k => iteratedDeriv k f x) =
        tshift ((x - x' : ℝ) : ℂ) (fun k => iteratedDeriv k f x') := by
      funext j
      exact iteratedDeriv_eq_tshift_of_le hf hρ hle (by rw [abs_lt] at hh; linarith)
        (fun y hy => hB y (hIcc hx' hx y hy)) j
    have h1 : ‖((x' - x : ℝ) : ℂ)‖ < ρ / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have h2 : ‖((x - x' : ℝ) : ℂ)‖ < ρ / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]; linarith
    rw [hback, tshift_add hρ (hB x' hx') h1 h2]
    push_cast; rw [show (x' : ℂ) - x + (x - x') = 0 by ring, tshift_zero]

/-- **The hypotheses of `StripData` from a smooth Gram realization**, on `|x| < a` for any
`a < r`, with radius `(r - a) / 2`. -/
theorem stripData_of_gram_lt {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {r a : ℝ} (har : a < r)
    {g : ℝ → ℂ} (hG : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = g (x + y)) :
    ∃ C, StripData C ((r - a) / 2) a (fun x k => iteratedDeriv k v x) := by
  have hd : 0 < r - a := by linarith
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    hv.continuous.continuousOn
  set B' := max B 0
  have hTB : ∀ y, |y| < a → TaylorBound B' ((r - a) / 2) (fun k => iteratedDeriv k v y) := by
    intro y hy
    have h := taylorBound_of_gram_add_le hv hd (x₀ := y) (by linarith) hG
    refine taylorBound_mono h (by positivity) ?_
    have hmem : ∀ t, |t| ≤ r → ‖v t‖ ≤ B' := fun t ht =>
      (hB t (abs_le.1 ht)).trans (le_max_left _ _)
    have e1 := hmem (y + (r - a) / 2) (by
      have := abs_add_le y ((r - a) / 2)
      rw [abs_of_pos (show 0 < (r - a) / 2 by linarith)] at this; linarith)
    have e2 := hmem (y + (-(r - a)) / 2) (by
      have := abs_add_le y ((-(r - a)) / 2)
      rw [abs_div, abs_neg, abs_two, abs_of_pos hd] at this; linarith)
    have hB'0 : 0 ≤ B' := le_max_right _ _
    rw [← Real.sqrt_sq hB'0]
    apply Real.sqrt_le_sqrt
    have := pow_le_pow_left₀ (norm_nonneg _) e1 2
    have := pow_le_pow_left₀ (norm_nonneg _) e2 2
    linarith
  refine ⟨B', ⟨by linarith,
    fun x hx => ⟨hTB x hx, isHankel_iteratedDeriv hv hG (by linarith)⟩,
    fun x x' hx hx' hh => iteratedDeriv_eq_tshift hv (by linarith) hTB hx hx' hh⟩⟩

/-- **Qiu, `lem:wide`** (vector form): a smooth `v` with Gram matrix `⟪v x, v y⟫ = g (x + y)` on
`|x|, |y| < r` has, on each strip `|Re z| < a` with `a < r`, a holomorphic extension `V` with
`‖V (x + iy)‖ = ‖v x‖`. -/
theorem lem_wide {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {r a : ℝ} (har : a < r) {g : ℝ → ℂ}
    (hG : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = g (x + y)) :
    ∃ V : ℂ → E, DifferentiableOn ℂ V {z | |z.re| < a} ∧ (∀ x : ℝ, V x = v x) ∧
      ∀ z : ℂ, |z.re| < a → ‖V z‖ = ‖v z.re‖ := by
  obtain ⟨C, hD⟩ := stripData_of_gram_lt hv har hG
  refine ⟨stripExt ((r - a) / 2) (fun x k => iteratedDeriv k v x), hD.differentiableOn_stripExt,
    fun x => by rw [stripExt_ofReal, iteratedDeriv_zero], fun z hz => ?_⟩
  rw [hD.norm_stripExt hz, iteratedDeriv_zero]

/-- **`lem:wide` in the shape consumed by `ReflectionSemigroup.cutDecay_strip`** (piece 2d-2):
holomorphic on the open strip `Ioo (-a) a ×ℂ univ`, continuous and bounded on the closed strip,
extending `v`, with `‖V z‖ = ‖v (Re z)‖`. -/
theorem lem_wide_closed {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {r a : ℝ} (har : a < r) {g : ℝ → ℂ}
    (hG : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = g (x + y)) :
    ∃ (V : ℂ → E) (C : ℝ), DifferentiableOn ℂ V (Ioo (-a) a ×ℂ univ) ∧
      ContinuousOn V (Icc (-a) a ×ℂ univ) ∧ (∀ z ∈ Icc (-a) a ×ℂ univ, ‖V z‖ ≤ C) ∧
      (∀ x : ℝ, V x = v x) ∧ ∀ z ∈ Icc (-a) a ×ℂ univ, ‖V z‖ = ‖v z.re‖ := by
  obtain ⟨V, hd, hre, hn⟩ := lem_wide hv (a := (a + r) / 2) (by linarith) hG
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn
    hv.continuous.continuousOn
  have hsub : Icc (-a) a ×ℂ univ ⊆ {z : ℂ | |z.re| < (a + r) / 2} := by
    intro z hz
    rw [mem_reProdIm] at hz
    simp only [mem_ofPred_eq, abs_lt]
    constructor <;> linarith [hz.1.1, hz.1.2]
  have hsub' : Ioo (-a) a ×ℂ univ ⊆ Icc (-a) a ×ℂ univ :=
    reProdIm_subset_iff.2 (prod_mono Ioo_subset_Icc_self subset_rfl)
  refine ⟨V, B, hd.mono (hsub'.trans hsub), (hd.mono hsub).continuousOn, fun z hz => ?_, hre,
    fun z hz => hn z (hsub hz)⟩
  rw [hn z (hsub hz)]
  exact hB _ (mem_reProdIm.1 hz).1

end StatMech.Ising.Scaling.WideStrip
