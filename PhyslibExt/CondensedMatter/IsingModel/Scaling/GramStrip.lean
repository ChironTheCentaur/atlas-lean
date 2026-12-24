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
# Strip Data from a Smooth Gram Realization (rung M4c, part b1)

Rung M4c(b1) of the operator model for `ShiftOrbitTests.eq_one_of_tests` (Z. Qiu, *Universal
rotational invariance of three-dimensional spin models*, arXiv:2612.26587, `angle.tex`, proof of
`lem:wide`: "Thus `g^{(2j)}(2x) = ‖V_F^{(j)}(x)‖² ≥ 0`. Adding the Taylor expansions at `2x ± d`
through order `2j+1` with nonnegative remainders gives `‖V_F^{(j)}(x)‖ ≤ C √((2j)!) d^{-j}`").

Generic: no Ising input. Let `v : ℝ → E` be smooth with Gram kernel `⟪v x, v y⟫ = g(x + y)` on
`(-r, r)²` and `‖v t‖ ≤ B` there. Then the real derivative data `D x k = v^{(k)}(x)` is
`StripData B (r/4) (r/2) D`, the input of the `lem:wide` continuation `stripExt`:

* `taylorBound_of_gram_le`: the explicit-constant form of `TwoMirrors.taylorBound_of_gram`:
  `‖v^{(j)}(0)‖ ≤ B j!/(r/2)^j` as soon as `‖v(±r/2)‖ ≤ B`;
* `taylorBound_of_gram_at`: the same bound at every `|x| < r/2`, radius `r/4`;
* `isHankel_of_gram`: `⟪v^{(p)} x, v^{(q)} x⟫ = g^{(p+q)}(2x)` is Hankel;
* `hasSum_taylor_of_bound`: a smooth function whose derivatives obey `C m!/ρ^m` on `[x, x + h]`
  is the sum of its Taylor series there for `|h| < ρ/4` (Lagrange remainder);
* `stripData_of_gram`: the assembly (coherence is the Taylor series of `v^{(j)}` at `x`).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.WideStrip

open Complex Finset Set Filter Topology
open scoped Nat ContDiff
open StatMech.Ising.Scaling.TwoMirrors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

omit [InnerProductSpace ℂ E] in
/-- `TaylorBound` is monotone in the constant. -/
theorem TaylorBound.mono {C C' ρ : ℝ} {a : ℕ → E} (ha : TaylorBound C ρ a) (hC : C ≤ C')
    (hρ : 0 < ρ) : TaylorBound C' ρ a := fun k => (ha k).trans (by gcongr)

/-- **Taylor bound from the Gram form, explicit constant** (Qiu, `lem:wide`): the constant of
`TwoMirrors.taylorBound_of_gram` is `√((‖v(r/2)‖² + ‖v(-r/2)‖²)/2) ≤ B`. -/
theorem taylorBound_of_gram_le {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℂ} (hG : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = g (x + y)) {B : ℝ}
    (hB₁ : ‖v (r / 2)‖ ≤ B) (hB₂ : ‖v (-(r / 2))‖ ≤ B) :
    TaylorBound B (r / 2) (fun k => iteratedDeriv k v 0) := by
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
  have h1 := heven 0 r (by rw [abs_of_pos hr])
  have h2 := heven 0 (-r) (by rw [abs_neg, abs_of_pos hr])
  simp only [mul_zero, iteratedDeriv_zero] at h1 h2
  rw [show -r / 2 = -(r / 2) by ring] at h2
  have hK0 : 0 ≤ K := by rw [hK, h1, h2]; positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB₁
  have hKB : Real.sqrt K ≤ B := by
    rw [Real.sqrt_le_left hB0, hK, h1, h2]
    have e1 : ‖v (r / 2)‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB₁ 2
    have e2 : ‖v (-(r / 2))‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB₂ 2
    linarith
  refine TaylorBound.mono (C := Real.sqrt K) (fun j => ?_) hKB (half_pos hr)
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

/-- **The Taylor bound at every point of the half interval**, radius `r/4`. -/
theorem taylorBound_of_gram_at {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℂ} (hG : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = g (x + y)) {B : ℝ}
    (hB : ∀ t, |t| < r → ‖v t‖ ≤ B) {x : ℝ} (hx : |x| < r / 2) :
    TaylorBound B (r / 4) (fun k => iteratedDeriv k v x) := by
  set w : ℝ → E := fun t => v (x + t) with hw
  have hw_smooth : ContDiff ℝ ∞ w := hv.comp (contDiff_const.add contDiff_id)
  have hGw : ∀ s t : ℝ, |s| < r / 2 → |t| < r / 2 →
      ⟪w s, w t⟫ = g (2 * x + (s + t)) := by
    intro s t hs ht
    simp only [hw]
    rw [hG _ _ (by linarith [abs_add_le x s]) (by linarith [abs_add_le x t])]
    ring_nf
  have hpt : ∀ u : ℝ, |u| ≤ r / 4 → |x + u| < r := fun u hu => by
    linarith [abs_add_le x u]
  have h := taylorBound_of_gram_le hw_smooth (half_pos hr) (g := fun u => g (2 * x + u)) hGw
    (B := B) (hB _ (hpt _ (by rw [show r / 2 / 2 = r / 4 by ring, abs_of_pos (by linarith)])))
    (hB _ (hpt _ (by rw [show -(r / 2 / 2) = -(r / 4) by ring, abs_neg,
      abs_of_pos (by linarith)])))
  rw [show r / 2 / 2 = r / 4 by ring] at h
  intro k
  have e : iteratedDeriv k w 0 = iteratedDeriv k v x := by
    rw [hw, iteratedDeriv_comp_const_add]; simp
  simpa [e] using h k

/-- **Hankel structure** of the derivative data at a point. -/
theorem isHankel_of_gram {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {r : ℝ} {g : ℝ → ℂ}
    (hG : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = g (x + y)) {x : ℝ} (hx : |x| < r) :
    IsHankel (fun k => iteratedDeriv k v x) := fun p q p' q' h => by
  simp only
  rw [inner_iteratedDeriv_of_gram hv hG p q hx hx, inner_iteratedDeriv_of_gram hv hG p' q' hx hx,
    h]

/-! ## Convergence of the Taylor series under a uniform Taylor bound -/

theorem factorial_add_le (j n : ℕ) : ((j + n)! : ℝ) ≤ 2 ^ j * j ! * (2 ^ n * n !) := by
  have h1 : (j + n).choose j * j ! * n ! = (j + n)! := by
    have := Nat.add_choose_mul_factorial_mul_factorial n j
    rw [add_comm n j, mul_right_comm] at this; exact this
  have c1 : (j + n).choose j ≤ 2 ^ (j + n) := Nat.choose_le_two_pow _ _
  have key : (j + n)! ≤ 2 ^ j * j ! * (2 ^ n * n !) := by
    rw [← h1]
    calc (j + n).choose j * j ! * n ! ≤ 2 ^ (j + n) * j ! * n ! := by gcongr
      _ = 2 ^ j * j ! * (2 ^ n * n !) := by rw [pow_add]; ring
  exact_mod_cast key

/-- **Taylor series of a smooth function under a uniform Taylor bound** (Lagrange remainder):
if `‖f^{(m)}‖ ≤ C m!/ρ^m` on the segment `[x, x + h]` and `|h| < ρ/4`, the `j`-th derivative at
`x + h` is the sum of the Taylor series of `f^{(j)}` at `x`. -/
theorem hasSum_taylor_of_bound [CompleteSpace E] {f : ℝ → E} (hf : ContDiff ℝ ∞ f) {C ρ x h : ℝ}
    (hρ : 0 < ρ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ m, ‖iteratedDeriv m f (x + t * h)‖ ≤ C * m ! / ρ ^ m)
    (hh : |h| < ρ / 4) (j : ℕ) :
    HasSum (fun k => (h ^ k / k ! : ℝ) • iteratedDeriv (j + k) f x)
      (iteratedDeriv j f (x + h)) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0 (by simp) 0)
    simpa using this
  set q : ℝ := 2 * |h| / ρ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 / 2 := by
    rw [hq, div_lt_iff₀ hρ]; linarith
  set F : ℝ → E := iteratedDeriv j f with hF
  have hFs : ContDiff ℝ ∞ F := by rw [hF, iteratedDeriv_eq_iterate]; exact hf.iterate_deriv j
  -- iterated derivatives of `F` are those of `f`
  have hFd : ∀ k y, iteratedDeriv k F y = iteratedDeriv (j + k) f y := fun k y => by
    rw [hF, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply, add_comm k j]
  set u : ℝ → E := fun t => F (x + h * t) with hu
  have hus : ContDiff ℝ ∞ u := hFs.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hud : ∀ k t, iteratedDeriv k u t = h ^ k • iteratedDeriv (j + k) f (x + h * t) := by
    intro k t
    have e1 : u = fun t => (fun s => F (x + s)) (h * t) := rfl
    have hG : ContDiff ℝ k (fun s => F (x + s)) :=
      (hFs.comp (contDiff_const.add contDiff_id)).of_le (natCast_le_infty k)
    rw [e1, iteratedDeriv_comp_const_smul hG h]
    simp only [iteratedDeriv_comp_const_add, hFd]
  -- summability of the series
  have hterm : ∀ k, ‖(h ^ k / k ! : ℝ) • iteratedDeriv (j + k) f x‖ ≤
      C * 2 ^ j * j ! / ρ ^ j * q ^ k := by
    intro k
    have hx0 := hb 0 (by simp) (j + k)
    rw [zero_mul, add_zero] at hx0
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hk : (0 : ℝ) < k ! := by exact_mod_cast k.factorial_pos
    calc |h| ^ k / k ! * ‖iteratedDeriv (j + k) f x‖
        ≤ |h| ^ k / k ! * (C * (j + k)! / ρ ^ (j + k)) := by gcongr
      _ ≤ |h| ^ k / k ! * (C * (2 ^ j * j ! * (2 ^ k * k !)) / ρ ^ (j + k)) := by
          gcongr; exact factorial_add_le j k
      _ = C * 2 ^ j * j ! / ρ ^ j * q ^ k := by
          rw [hq, div_pow, mul_pow, pow_add]; field_simp
  have hsum : Summable fun k => (h ^ k / k ! : ℝ) • iteratedDeriv (j + k) f x :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 (by linarith)).mul_left _) hterm
  rw [hsum.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
  -- the Lagrange remainder
  have hrem : ∀ n : ℕ, ‖iteratedDeriv j f (x + h) -
      ∑ k ∈ range (n + 1), (h ^ k / k ! : ℝ) • iteratedDeriv (j + k) f x‖ ≤
      C * 2 ^ j * j ! / ρ ^ j * (2 * ((n + 1 : ℕ) * q ^ (n + 1))) := by
    intro n
    have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hwithin : ∀ k, ∀ y ∈ Icc (0 : ℝ) 1,
        iteratedDerivWithin k u (Icc 0 1) y = iteratedDeriv k u y := fun k y hy =>
      iteratedDerivWithin_eq_iteratedDeriv hU (hus.contDiffAt.of_le (natCast_le_infty k)) hy
    have hbd : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (n + 1) u (Icc 0 1) y‖ ≤
        |h| ^ (n + 1) * (C * (j + (n + 1))! / ρ ^ (j + (n + 1))) := by
      intro y hy
      rw [hwithin _ y hy, hud, norm_smul, Real.norm_eq_abs, abs_pow]
      gcongr
      have := hb y hy (j + (n + 1))
      rwa [mul_comm y h] at this
    have hT := taylor_mean_remainder_bound (hus.contDiffOn.of_le (by exact_mod_cast le_top))
      (right_mem_Icc.2 zero_le_one) hbd
    have hu1 : u 1 = iteratedDeriv j f (x + h) := by simp [hu, hF]
    have htw : taylorWithinEval u n (Icc 0 1) 0 1 =
        ∑ k ∈ range (n + 1), (h ^ k / k ! : ℝ) • iteratedDeriv (j + k) f x := by
      rw [taylor_within_apply]
      refine sum_congr rfl fun k _ => ?_
      rw [hwithin k 0 (left_mem_Icc.2 zero_le_one), hud, smul_smul, mul_zero, add_zero]
      congr 1
      simp only [sub_zero, one_pow, mul_one]
      field_simp
    rw [hu1, htw, sub_zero, one_pow, mul_one] at hT
    refine hT.trans ?_
    have hn : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
    have hfac := factorial_add_le j (n + 1)
    rw [Nat.factorial_succ] at hfac
    push_cast at hfac
    calc |h| ^ (n + 1) * (C * (j + (n + 1))! / ρ ^ (j + (n + 1))) / n !
        ≤ |h| ^ (n + 1) * (C * (2 ^ j * j ! * (2 ^ (n + 1) * ((n + 1) * n !))) /
            ρ ^ (j + (n + 1))) / n ! := by
          gcongr
      _ = C * 2 ^ j * j ! / ρ ^ j * ((n + 1 : ℕ) * q ^ (n + 1)) := by
          rw [hq, div_pow, mul_pow, pow_add]; push_cast; field_simp; ring
      _ ≤ C * 2 ^ j * j ! / ρ ^ j * (2 * ((n + 1 : ℕ) * q ^ (n + 1))) := by
          have : 0 ≤ C * 2 ^ j * j ! / ρ ^ j * ((n + 1 : ℕ) * q ^ (n + 1)) := by positivity
          nlinarith
  have hlim : Tendsto (fun n : ℕ => C * 2 ^ j * j ! / ρ ^ j * (2 * ((n + 1 : ℕ) * q ^ (n + 1))))
      atTop (𝓝 0) := by
    have h0 := (tendsto_self_mul_const_pow_of_lt_one hq0 (by linarith)).comp
      (tendsto_add_atTop_nat 1)
    simpa using (h0.const_mul 2).const_mul (C * 2 ^ j * j ! / ρ ^ j)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  rw [norm_sub_rev]
  exact hrem n

/-- **Strip data from a smooth Gram realization** (Qiu, proof of `lem:wide`): a smooth curve
`v` with Gram kernel `g(x + y)` and norm `≤ B` on `(-r, r)` yields `StripData B (r/4) (r/2)` for
its real derivative data `D x k = v^{(k)}(x)`. -/
theorem stripData_of_gram [CompleteSpace E] {v : ℝ → E} (hv : ContDiff ℝ ∞ v) {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℂ}
    (hG : ∀ x y : ℝ, |x| < r → |y| < r → ⟪v x, v y⟫ = g (x + y)) {B : ℝ}
    (hB : ∀ t, |t| < r → ‖v t‖ ≤ B) :
    StripData B (r / 4) (r / 2) (fun x k => iteratedDeriv k v x) where
  pos := by positivity
  good x hx := ⟨taylorBound_of_gram_at hv hr hG hB hx, isHankel_of_gram hv hG (by linarith)⟩
  coh x x' hx hx' hxx' := by
    funext j
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, |x + t * (x' - x)| < r / 2 := by
      intro t ht
      have e : x + t * (x' - x) = (1 - t) * x + t * x' := by ring
      rw [e]
      calc |(1 - t) * x + t * x'| ≤ |(1 - t) * x| + |t * x'| := abs_add_le _ _
        _ = (1 - t) * |x| + t * |x'| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
        _ < r / 2 := by
            rcases eq_or_lt_of_le ht.1 with h0 | h0
            · rw [← h0]; linarith
            · nlinarith [ht.2]
    have hS := hasSum_taylor_of_bound hv (C := B) (ρ := r / 4) (by positivity)
      (fun t ht m => taylorBound_of_gram_at hv hr hG hB (hseg t ht) m)
      (by linarith) j
    rw [add_sub_cancel] at hS
    unfold tshift
    refine (HasSum.tsum_eq ?_).symm
    convert hS using 2 with k
    rw [← Complex.coe_smul]
    push_cast
    rfl

end StatMech.Ising.Scaling.WideStrip
