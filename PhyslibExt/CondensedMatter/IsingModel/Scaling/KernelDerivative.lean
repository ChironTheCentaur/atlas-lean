/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.KernelGaussian
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.HolomorphicSemigroup
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Derivative Bounds for the Two-Center Kernel (rung 3 of `(kbound)`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:two`. After the change of variables eq. `(correction)`,
`u = v + h(B_y - A_y)`, `t = u cot z - h(B_t - A_t)`, the operator-valued factor between the two
slabs is eq. `(kernel)`, `K(A,B) = η(u/R) b_z(u) P(t-4h) U(v)`, multiplied by cutoffs in `A, B`.
Qiu: "Every derivative in `A,B` falling on the semigroup costs at most a fixed constant per fixed
order by `‖H^j P(s)‖ ≤ C_j (Re s)^{-j}` and `h ≤ c_* R e^{-2Y_0}`. The tangential translation is
independent of the offsets. ... `h/u` is bounded. The Gaussian absorbs the polynomials from
differentiation."

This file proves that step, abstractly, on any real normed space `X` of offsets
(`X = Fin 4 → ℝ` for `(A,B)`), for

  `F x = ζ x • b(u x) • Φ(s x)`   (`kernelFn`)

with `ζ` a smooth cutoff (Qiu's `χ(A)χ(B)η(u/R)`), `u = u₀ + L_u` real affine, `s = s₀ + L_s`
complex-valued real affine (`s = t - 4h`), `Φ` holomorphic and bounded on `Re s > 0` (Qiu's
`P(s)U(v)`, `qcU` below), and `b(ζ) = exp(-a (log ζ - λ)²)/ζ` (`gaussLog`; Qiu's `b_z`, with
`a = 1/(2σ²)`, `λ = log sin z + m`, normalization dropped):

* `norm_iteratedFDeriv_comp_affine_le`: `‖D^j (f ∘ (s₀ + L))‖ ≤ ‖f^{(j)}(s₀ + L x)‖ ‖L‖^j` for
  `f` holomorphic (real derivatives of a holomorphic function through scalar restriction);
* `norm_iteratedDeriv_gaussLog_le`: **adaptive-radius Cauchy estimate** for `b` at a real `u > 0`
  on the circle of radius `u/(2(1+‖w‖))`, `w = log u - λ`:
  `‖b^{(c)}(u)‖ ≤ c! (2(1+‖w‖)/u)^c (2/u) e^{3a} ‖e^{-a w²}‖`. The radius shrinks with `‖w‖` so the
  Gaussian moves by a bounded factor on the circle; this is how the polynomials appear;
* `norm_iteratedDeriv_le_of_rightHalf`: `‖Φ^{(j)}(s)‖ ≤ j! C (2/Re s)^j` (Cauchy on radius `Re s/2`,
  as `norm_iteratedDeriv_Qc_le`);
* `norm_iteratedFDeriv_kernelFn_le` (**headline**): on `tsupport ζ`, if `‖L_u‖ ≤ β u(x)` and
  `‖L_s‖ ≤ β Re s(x)` then for `i ≤ l`
  `‖D^i F x‖ ≤ derivConst l Mζ β a C · (1+‖w‖²)^l ‖e^{-a w²}‖ / u(x)`;
* `iteratedFDeriv_kernelFn_eq_zero`, `contDiff_kernelFn`: `F` vanishes with all derivatives off
  `tsupport ζ` and is `Cˡ`;
* `kernelDerivBound_of`: the rung-3 hypothesis `KernelGaussian.KernelDerivBound` of `kbound`
  (rung 4, same PR stack) on `Fin 4 → ℝ`, so eq. `(kbound)` follows from `kbound`;
* `qcU`: Qiu's `P(s)U(v)` (`RPSemigroup.Qc s ∘ U`, `‖U‖ ≤ 1`) satisfies the hypotheses on `Φ`;
* `corrU`, `corrS`, `norm_corrU_le`, `norm_corrS_le`: the linear parts of eq. `(correction)` have
  norms `≤ 2h` and `≤ 2h(1+‖cot z‖)` (coordinates `x = (A_t, A_y, B_t, B_y)`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.KernelDerivative

open Complex Set Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Cauchy on `ball w (Re w / 2)`. -/
theorem norm_iteratedDeriv_le_of_rightHalf {Φ : ℂ → E} (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re})
    {C : ℝ} (hC : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ C) {w : ℂ} (hw : 0 < w.re) (j : ℕ) :
    ‖iteratedDeriv j Φ w‖ ≤ j.factorial * C * (2 / w.re) ^ j := by
  have hR : 0 < w.re / 2 := by positivity
  have hsub : closedBall w (w.re / 2) ⊆ {v : ℂ | 0 < v.re} := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm] at hv
    have h2 := (abs_le.1 ((abs_re_le_norm (v - w)).trans hv)).1
    simp only [sub_re] at h2
    simp only [mem_ofPred_eq]; linarith
  have hf : DiffContOnCl ℂ Φ (ball w (w.re / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball w hR.ne']
    exact hΦ.mono hsub
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hf
    (fun v hv => hC v (hsub (sphere_subset_closedBall hv)))
  refine h.trans (le_of_eq ?_)
  rw [div_pow, div_pow]; field_simp

/-- Leibniz bookkeeping: `∑ C(j,c) A_c B_{j-c} ≤ 2^j A B`. -/
theorem sum_choose_mul_le {j : ℕ} {f g : ℕ → ℝ} {A B : ℝ} (hf0 : ∀ c, 0 ≤ f c) (hg0 : ∀ c, 0 ≤ g c)
    (hf : ∀ c ≤ j, f c ≤ A) (hg : ∀ c ≤ j, g c ≤ B) :
    ∑ c ∈ Finset.range (j + 1), (j.choose c : ℝ) * f c * g (j - c) ≤ 2 ^ j * (A * B) := by
  have hA : 0 ≤ A := (hf0 0).trans (hf 0 (Nat.zero_le _))
  calc ∑ c ∈ Finset.range (j + 1), (j.choose c : ℝ) * f c * g (j - c)
      ≤ ∑ c ∈ Finset.range (j + 1), (j.choose c : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hc' : c ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hf c hc') (hg _ (Nat.sub_le _ _)) (hg0 _) hA) (Nat.cast_nonneg _)
    _ = 2 ^ j * (A * B) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j

omit [CompleteSpace E] in
theorem norm_iteratedFDeriv_real_le_complex {f : ℂ → E} {y : ℂ} {j : ℕ}
    (hf : ContDiffAt ℂ j f y) :
    ‖iteratedFDeriv ℝ j f y‖ ≤ ‖iteratedDeriv j f y‖ := by
  rw [← hf.restrictScalars_iteratedFDeriv, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simp

theorem contDiffOn_comp_affine {f : ℂ → E} {V : Set ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) (s0 : ℂ) (L : X →L[ℝ] ℂ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun x => f (s0 + L x)) ((fun x => s0 + L x) ⁻¹' V) := by
  have h1 : ContDiffOn ℝ n f V := ((hf.contDiffOn hV).restrict_scalars ℝ)
  exact h1.comp (by fun_prop) (fun x hx => hx)

theorem norm_iteratedFDeriv_comp_affine_le {f : ℂ → E} {V : Set ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) (s0 : ℂ) (L : X →L[ℝ] ℂ) {x : X} (hx : s0 + L x ∈ V) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun x => f (s0 + L x)) x‖ ≤ ‖iteratedDeriv j f (s0 + L x)‖ * ‖L‖ ^ j := by
  set g : ℂ → E := fun w => f (s0 + w)
  set W : Set ℂ := (fun w => s0 + w) ⁻¹' V
  have hW : IsOpen W := hV.preimage (by fun_prop)
  have hg : ContDiffOn ℝ j g W :=
    ((hf.contDiffOn hV).restrict_scalars ℝ).comp (by fun_prop) (fun w hw => hw)
  have hLW : IsOpen (L ⁻¹' W) := hW.preimage L.continuous
  have hxW : L x ∈ W := hx
  have key := L.iteratedFDerivWithin_comp_right hg hW.uniqueDiffOn hLW.uniqueDiffOn hxW
    (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hLW hxW, iteratedFDerivWithin_of_isOpen j hW hxW] at key
  have hfun : (fun x => f (s0 + L x)) = g ∘ L := rfl
  rw [hfun, key]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  have htr : iteratedFDeriv ℝ j g (L x) = iteratedFDeriv ℝ j f (s0 + L x) := by
    have := iteratedFDeriv_comp_add_left' (𝕜 := ℝ) (f := f) j s0
    exact congrFun this (L x)
  rw [htr]
  apply norm_iteratedFDeriv_real_le_complex
  exact ((hf.contDiffOn hV).contDiffAt (hV.mem_nhds hx))
/-- `b(ζ) = exp(-a (log ζ - λ)²) / ζ`. -/
noncomputable def gaussLog (a : ℝ) (lam : ℂ) (ζ : ℂ) : ℂ := cexp (-(a : ℂ) * (log ζ - lam) ^ 2) / ζ

theorem differentiableOn_gaussLog (a : ℝ) (lam : ℂ) :
    DifferentiableOn ℂ (gaussLog a lam) {ζ | 0 < ζ.re} := by
  intro ζ hζ
  have hs : ζ ∈ slitPlane := Or.inl hζ
  have h0 : ζ ≠ 0 := slitPlane_ne_zero hs
  unfold gaussLog
  exact (((differentiableAt_log hs).sub_const lam).pow 2 |>.const_mul _ |>.cexp.div
    differentiableAt_id h0).differentiableWithinAt

/-- Bound on the sphere of radius `u/(2(1+‖w‖))` about a positive real `u`, `w = log u - λ`. -/
theorem norm_gaussLog_le_of_mem {a : ℝ} (ha : 0 ≤ a) (lam : ℂ) {u : ℝ} (hu : 0 < u) {ζ : ℂ}
    (hζ : ‖ζ - u‖ ≤ u / (2 * (1 + ‖(Real.log u : ℂ) - lam‖))) :
    ‖gaussLog a lam ζ‖ ≤ (2 / u) * Real.exp (3 * a) *
      ‖cexp (-(a : ℂ) * ((Real.log u : ℂ) - lam) ^ 2)‖ := by
  set w : ℂ := (Real.log u : ℂ) - lam
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
  set t : ℂ := ζ / u - 1
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hζt : ζ = (u : ℂ) * (1 + t) := by simp only [t]; field_simp; ring
  have ht : ‖t‖ ≤ 1 / (2 * (1 + ‖w‖)) := by
    have : t = (ζ - u) / u := by simp only [t]; field_simp
    rw [this, norm_div, norm_real, Real.norm_of_nonneg hu.le, div_le_iff₀ hu]
    calc ‖ζ - u‖ ≤ u / (2 * (1 + ‖w‖)) := hζ
      _ = 1 / (2 * (1 + ‖w‖)) * u := by ring
  have ht2 : ‖t‖ ≤ 1 / 2 := ht.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have h1t : 1 / 2 ≤ ‖1 + t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-t)
    simp only [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have h1t0 : (1 + t) ≠ 0 := by
    intro h; rw [h, norm_zero] at h1t; norm_num at h1t
  -- the logarithm
  set ε : ℂ := log (1 + t)
  have hlog : log ζ - lam = w + ε := by
    rw [hζt, log_ofReal_mul hu h1t0]; simp only [w, ε]; ring
  have hε : ‖ε‖ ≤ 3 / 4 * (1 / (1 + ‖w‖)) := by
    calc ‖ε‖ ≤ 3 / 2 * ‖t‖ := norm_log_one_add_half_le_self ht2
      _ ≤ 3 / 2 * (1 / (2 * (1 + ‖w‖))) := by gcongr
      _ = 3 / 4 * (1 / (1 + ‖w‖)) := by field_simp; ring
  have hε1 : ‖ε‖ ≤ 3 / 4 := hε.trans (by
    have : 1 / (1 + ‖w‖) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith)
  have hwε : ‖w‖ * ‖ε‖ ≤ 3 / 4 := by
    have : ‖w‖ * (1 / (1 + ‖w‖)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    nlinarith
  have hre : (w ^ 2).re - 3 ≤ ((w + ε) ^ 2).re := by
    have he : (w + ε) ^ 2 = w ^ 2 + (2 * w * ε + ε ^ 2) := by ring
    rw [he, add_re]
    have : |(2 * w * ε + ε ^ 2).re| ≤ 3 := by
      refine (abs_re_le_norm _).trans ?_
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
      nlinarith [norm_nonneg ε]
    linarith [(abs_le.1 this).1]
  -- assemble
  unfold gaussLog
  rw [hlog, norm_div, div_eq_mul_inv]
  have hinv : ‖ζ‖⁻¹ ≤ 2 / u := by
    rw [hζt, norm_mul, norm_real, Real.norm_of_nonneg hu.le, mul_inv,
      show 2 / u = u⁻¹ * 2 by ring]
    gcongr
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hexp : ‖cexp (-(a : ℂ) * (w + ε) ^ 2)‖ ≤ Real.exp (3 * a) * ‖cexp (-(a : ℂ) * w ^ 2)‖ := by
    rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : (-(a : ℂ) * (w + ε) ^ 2).re = -a * ((w + ε) ^ 2).re := by
      rw [neg_mul, neg_re, re_ofReal_mul]; ring
    have h2 : (-(a : ℂ) * w ^ 2).re = -a * (w ^ 2).re := by
      rw [neg_mul, neg_re, re_ofReal_mul]; ring
    rw [h1, h2]; nlinarith
  calc ‖cexp (-(a : ℂ) * (w + ε) ^ 2)‖ * ‖ζ‖⁻¹
      ≤ (Real.exp (3 * a) * ‖cexp (-(a : ℂ) * w ^ 2)‖) * (2 / u) := by
        gcongr
    _ = _ := by ring

/-- **Adaptive-radius Cauchy estimate** for `b`. -/
theorem norm_iteratedDeriv_gaussLog_le {a : ℝ} (ha : 0 ≤ a) (lam : ℂ) {u : ℝ} (hu : 0 < u)
    (c : ℕ) :
    ‖iteratedDeriv c (gaussLog a lam) u‖ ≤
      c.factorial * (2 * (1 + ‖(Real.log u : ℂ) - lam‖) / u) ^ c *
      ((2 / u) * Real.exp (3 * a) * ‖cexp (-(a : ℂ) * ((Real.log u : ℂ) - lam) ^ 2)‖) := by
  set w : ℂ := (Real.log u : ℂ) - lam
  set r : ℝ := u / (2 * (1 + ‖w‖))
  have hr : 0 < r := by positivity
  have hsub : closedBall (u : ℂ) r ⊆ {ζ : ℂ | 0 < ζ.re} := by
    intro ζ hζ
    rw [mem_closedBall, dist_eq_norm] at hζ
    have h1 := (abs_le.1 ((abs_re_le_norm (ζ - u)).trans hζ)).1
    simp only [sub_re, ofReal_re] at h1
    have : r ≤ u / 2 := by
      simp only [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [norm_nonneg w]
    simp only [mem_ofPred_eq]; linarith
  have hf : DiffContOnCl ℂ (gaussLog a lam) (ball (u : ℂ) r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hr.ne']
    exact (differentiableOn_gaussLog a lam).mono hsub
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le c hr hf
    (fun ζ hζ => norm_gaussLog_le_of_mem ha lam hu (by
      rw [mem_sphere, dist_eq_norm] at hζ; exact hζ.le))
  refine h.trans (le_of_eq ?_)
  simp only [r, div_pow, w]
  field_simp

/-- The cut-off kernel `F x = ζ x • b(u x) • Φ(s x)` with `u x = u₀ + L_u x`, `s x = s₀ + L_s x`. -/
noncomputable def kernelFn (ζ : X → ℂ) (a : ℝ) (lam : ℂ) (u0 : ℝ) (Lu : X →L[ℝ] ℝ)
    (Φ : ℂ → E) (s0 : ℂ) (Ls : X →L[ℝ] ℂ) (x : X) : E :=
  ζ x • (gaussLog a lam ((u0 + Lu x : ℝ) : ℂ) • Φ (s0 + Ls x))

/-- The constant of `norm_iteratedFDeriv_kernelFn_le`. -/
noncomputable def derivConst (l : ℕ) (Mζ β a CΦ : ℝ) : ℝ :=
  4 ^ l * Mζ * (l.factorial : ℝ) ^ 2 * CΦ * (2 * β + 1) ^ l * (2 * (2 * β + 1)) ^ l *
    (2 * Real.exp (3 * a))

section Kernel

variable {ζ : X → ℂ} {a : ℝ} {lam : ℂ} {u0 : ℝ} {Lu : X →L[ℝ] ℝ} {Φ : ℂ → E} {s0 : ℂ}
  {Ls : X →L[ℝ] ℂ}

/-- The open set where both factors are smooth. -/
def goodSet (u0 : ℝ) (Lu : X →L[ℝ] ℝ) (s0 : ℂ) (Ls : X →L[ℝ] ℂ) : Set X :=
  {x | 0 < u0 + Lu x ∧ 0 < (s0 + Ls x).re}

theorem isOpen_goodSet : IsOpen (goodSet u0 Lu s0 Ls) := by
  have hu : Continuous fun x => u0 + Lu x := continuous_const.add Lu.continuous
  have hs : Continuous fun x => (s0 + Ls x).re :=
    continuous_re.comp (continuous_const.add Ls.continuous)
  rw [goodSet, ofPred_and]
  exact (isOpen_lt continuous_const hu).inter (isOpen_lt continuous_const hs)

omit [CompleteSpace E] in
theorem kernelFn_eq (x : X) :
    kernelFn ζ a lam u0 Lu Φ s0 Ls x =
      ζ x • (gaussLog a lam ((u0 : ℂ) + (ofRealCLM.comp Lu) x) • Φ (s0 + Ls x)) := by
  simp [kernelFn]

theorem contDiffOn_inner (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun x => gaussLog a lam ((u0 : ℂ) + (ofRealCLM.comp Lu) x) • Φ (s0 + Ls x))
      (goodSet u0 Lu s0 Ls) := by
  have hV : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  refine ContDiffOn.smul ?_ ?_
  · refine (contDiffOn_comp_affine hV (differentiableOn_gaussLog a lam) _ _ n).mono ?_
    intro x hx; simpa using hx.1
  · exact (contDiffOn_comp_affine hV hΦ _ _ n).mono (fun x hx => hx.2)

/-- Bound on the `ℂ`-valued factor `b(u x)`:
`‖D^c (b ∘ u)‖ ≤ c! (2β(1+‖w‖))^c (2/u) e^{3a} ‖e^{-a w²}‖`. -/
theorem norm_iteratedFDeriv_gaussLog_comp_le (ha : 0 ≤ a) {β : ℝ} {x : X}
    (hu : 0 < u0 + Lu x) (hβ : ‖Lu‖ ≤ β * (u0 + Lu x)) (c : ℕ) :
    ‖iteratedFDeriv ℝ c (fun x => gaussLog a lam ((u0 : ℂ) + (ofRealCLM.comp Lu) x)) x‖ ≤
      c.factorial * (2 * β * (1 + ‖(Real.log (u0 + Lu x) : ℂ) - lam‖)) ^ c *
        ((2 / (u0 + Lu x)) * Real.exp (3 * a) *
          ‖cexp (-(a : ℂ) * ((Real.log (u0 + Lu x) : ℂ) - lam) ^ 2)‖) := by
  have hV : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hpt : (u0 : ℂ) + (ofRealCLM.comp Lu) x = ((u0 + Lu x : ℝ) : ℂ) := by simp
  have h1 := norm_iteratedFDeriv_comp_affine_le hV (differentiableOn_gaussLog a lam) (u0 : ℂ)
    (ofRealCLM.comp Lu) (x := x) (by rw [hpt]; simpa using hu) c
  rw [hpt] at h1
  have h2 := norm_iteratedDeriv_gaussLog_le ha lam hu c
  have hL : ‖ofRealCLM.comp Lu‖ ≤ β * (u0 + Lu x) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [ofRealCLM_norm, one_mul]; exact hβ)
  set w := ‖(Real.log (u0 + Lu x) : ℂ) - lam‖
  set M := (2 / (u0 + Lu x)) * Real.exp (3 * a) *
    ‖cexp (-(a : ℂ) * ((Real.log (u0 + Lu x) : ℂ) - lam) ^ 2)‖
  have hM : 0 ≤ M := by positivity
  calc _ ≤ ‖iteratedDeriv c (gaussLog a lam) ((u0 + Lu x : ℝ) : ℂ)‖ * ‖ofRealCLM.comp Lu‖ ^ c := h1
    _ ≤ (c.factorial * (2 * (1 + w) / (u0 + Lu x)) ^ c * M) * (β * (u0 + Lu x)) ^ c := by
        gcongr
    _ = c.factorial * (2 * β * (1 + w)) ^ c * M := by
        rw [div_pow, mul_pow, mul_pow (2 * β), mul_pow 2]
        field_simp
        rw [mul_pow]; ring

/-- Bound on the semigroup factor: `‖D^d (Φ ∘ s)‖ ≤ d! C (2β)^d`. -/
theorem norm_iteratedFDeriv_Phi_comp_le (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) {C : ℝ}
    (hC : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ C) {β : ℝ} {x : X} (hs : 0 < (s0 + Ls x).re)
    (hβ : ‖Ls‖ ≤ β * (s0 + Ls x).re) (d : ℕ) :
    ‖iteratedFDeriv ℝ d (fun x => Φ (s0 + Ls x)) x‖ ≤ d.factorial * C * (2 * β) ^ d := by
  have hV : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have h1 := norm_iteratedFDeriv_comp_affine_le hV hΦ s0 Ls (x := x) hs d
  have h2 := norm_iteratedDeriv_le_of_rightHalf hΦ hC hs d
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ hs)
  calc _ ≤ ‖iteratedDeriv d Φ (s0 + Ls x)‖ * ‖Ls‖ ^ d := h1
    _ ≤ (d.factorial * C * (2 / (s0 + Ls x).re) ^ d) * (β * (s0 + Ls x).re) ^ d := by
        gcongr
    _ = d.factorial * C * (2 * β) ^ d := by
        rw [div_pow, mul_pow, mul_pow 2]
        field_simp


/-- `2β(1+w) ≤ 2(2β+1)(1+w²)`. -/
theorem base_le {β w : ℝ} (hβ : 0 ≤ β) :
    2 * β * (1 + w) ≤ 2 * (2 * β + 1) * (1 + w ^ 2) := by
  nlinarith [sq_nonneg (w - 1), mul_nonneg hβ (sq_nonneg (w - 1))]

/-- **Kernel derivative bound** at a point `x` of the open set where `u > 0`, `Re s > 0`, with
`‖L_u‖ ≤ β u(x)` and `‖L_s‖ ≤ β Re s(x)`: for `i ≤ l`,
`‖D^i F x‖ ≤ derivConst · (1+‖w‖²)^l ‖e^{-a w²}‖ / u(x)`, `w = log u(x) - λ`. -/
theorem norm_iteratedFDeriv_kernelFn_le {l : ℕ} (hζ : ContDiff ℝ l ζ) {Mζ : ℝ} {x : X}
    (hMζ : ∀ i ≤ l, ‖iteratedFDeriv ℝ i ζ x‖ ≤ Mζ) (ha : 0 ≤ a) {β : ℝ} (hβ : 0 ≤ β)
    (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) {C : ℝ} (hC : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ C)
    (hu : 0 < u0 + Lu x) (hs : 0 < (s0 + Ls x).re) (hLu : ‖Lu‖ ≤ β * (u0 + Lu x))
    (hLs : ‖Ls‖ ≤ β * (s0 + Ls x).re) {i : ℕ} (hi : i ≤ l) :
    ‖iteratedFDeriv ℝ i (kernelFn ζ a lam u0 Lu Φ s0 Ls) x‖ ≤
      derivConst l Mζ β a C * (1 + ‖(Real.log (u0 + Lu x) : ℂ) - lam‖ ^ 2) ^ l *
        ‖cexp (-(a : ℂ) * ((Real.log (u0 + Lu x) : ℂ) - lam) ^ 2)‖ / (u0 + Lu x) := by
  set O := goodSet u0 Lu s0 Ls
  have hO : IsOpen O := isOpen_goodSet
  have hx : x ∈ O := ⟨hu, hs⟩
  set B : X → ℂ := fun y => gaussLog a lam ((u0 : ℂ) + (ofRealCLM.comp Lu) y)
  set P : X → E := fun y => Φ (s0 + Ls y)
  have hfun : kernelFn ζ a lam u0 Lu Φ s0 Ls = fun y => ζ y • (B y • P y) :=
    funext kernelFn_eq
  set w := ‖(Real.log (u0 + Lu x) : ℂ) - lam‖
  set G := ‖cexp (-(a : ℂ) * ((Real.log (u0 + Lu x) : ℂ) - lam) ^ 2)‖
  set M0 := (2 / (u0 + Lu x)) * Real.exp (3 * a) * G
  have hM0 : 0 ≤ M0 := by positivity
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ hs)
  have hMζ0 : 0 ≤ Mζ := (norm_nonneg _).trans (hMζ 0 (Nat.zero_le _))
  set Y := 2 * (2 * β + 1) * (1 + w ^ 2)
  have hY1 : 1 ≤ Y := by
    have : 1 ≤ 2 * β + 1 := by linarith
    have : 1 ≤ 1 + w ^ 2 := by nlinarith [sq_nonneg w]
    nlinarith
  set B1 := (l.factorial : ℝ) * Y ^ l * M0
  set B2 := (l.factorial : ℝ) * C * (2 * β + 1) ^ l
  have hT1 : ∀ c ≤ l, ‖iteratedFDeriv ℝ c B x‖ ≤ B1 := by
    intro c hc
    refine (norm_iteratedFDeriv_gaussLog_comp_le ha hu hLu c).trans ?_
    have hb : 2 * β * (1 + w) ≤ Y := base_le hβ
    have hb0 : 0 ≤ 2 * β * (1 + w) := by positivity
    have h1 : (2 * β * (1 + w)) ^ c ≤ Y ^ l :=
      (pow_le_pow_left₀ hb0 hb c).trans (pow_le_pow_right₀ hY1 hc)
    have h2 : (c.factorial : ℝ) ≤ l.factorial := by exact_mod_cast Nat.factorial_le hc
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h2 h1 (by positivity) (by positivity)) hM0
  have hT2 : ∀ d ≤ l, ‖iteratedFDeriv ℝ d P x‖ ≤ B2 := by
    intro d hd
    refine (norm_iteratedFDeriv_Phi_comp_le hΦ hC hs hLs d).trans ?_
    have h1 : (2 * β) ^ d ≤ (2 * β + 1) ^ l :=
      (pow_le_pow_left₀ (by positivity) (by linarith) d).trans
        (pow_le_pow_right₀ (by linarith) hd)
    have h2 : (d.factorial : ℝ) ≤ l.factorial := by exact_mod_cast Nat.factorial_le hd
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hC0) h1 (by positivity) (by positivity)
  have hBc : ContDiffOn ℝ l B O := by
    have hV : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
    refine (contDiffOn_comp_affine hV (differentiableOn_gaussLog a lam) _ _ l).mono ?_
    intro y hy; simpa using hy.1
  have hPc : ContDiffOn ℝ l P O := by
    have hV : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
    exact (contDiffOn_comp_affine hV hΦ _ _ l).mono (fun y hy => hy.2)
  have hW (n : ℕ) (f : X → ℂ) : iteratedFDerivWithin ℝ n f O x = iteratedFDeriv ℝ n f x :=
    iteratedFDerivWithin_of_isOpen n hO hx
  have hWE (n : ℕ) (f : X → E) : iteratedFDerivWithin ℝ n f O x = iteratedFDeriv ℝ n f x :=
    iteratedFDerivWithin_of_isOpen n hO hx
  -- inner Leibniz
  have hG : ∀ j ≤ l, ‖iteratedFDerivWithin ℝ j (fun y => B y • P y) O x‖ ≤ 2 ^ l * (B1 * B2) := by
    intro j hj
    refine (norm_iteratedFDerivWithin_smul_le hBc hPc hO.uniqueDiffOn hx
      (by exact_mod_cast hj)).trans ?_
    refine (sum_choose_mul_le (f := fun c => ‖iteratedFDerivWithin ℝ c B O x‖)
      (g := fun d => ‖iteratedFDerivWithin ℝ d P O x‖) (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) (A := B1) (B := B2) ?_ ?_).trans ?_
    · intro c hc; rw [hW]; exact hT1 c (hc.trans hj)
    · intro d hd; rw [hWE]; exact hT2 d (hd.trans hj)
    · have hBB : 0 ≤ B1 * B2 := by positivity
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hBB
  rw [hfun]
  rw [← hWE]
  refine (norm_iteratedFDerivWithin_smul_le hζ.contDiffOn (hBc.smul hPc) hO.uniqueDiffOn hx
    (by exact_mod_cast hi)).trans ?_
  refine (sum_choose_mul_le (f := fun c => ‖iteratedFDerivWithin ℝ c ζ O x‖)
      (g := fun d => ‖iteratedFDerivWithin ℝ d (fun y => B y • P y) O x‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (A := Mζ) (B := 2 ^ l * (B1 * B2))
      ?_ ?_).trans ?_
  · intro c hc; rw [hW]; exact hMζ c (hc.trans hi)
  · intro d hd; exact hG d (hd.trans hi)
  · have h2 : (2 : ℝ) ^ i ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hi
    have : 0 ≤ Mζ * (2 ^ l * (B1 * B2)) := by positivity
    calc (2 : ℝ) ^ i * (Mζ * (2 ^ l * (B1 * B2))) ≤ 2 ^ l * (Mζ * (2 ^ l * (B1 * B2))) := by
          gcongr
      _ = _ := by
          simp only [B1, B2, M0, Y, derivConst]
          rw [mul_pow, show (4 : ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
          field_simp

omit [CompleteSpace E] in
theorem kernelFn_eventuallyEq_zero {x : X} (hx : x ∉ tsupport ζ) :
    kernelFn ζ a lam u0 Lu Φ s0 Ls =ᶠ[nhds x] fun _ => 0 := by
  have h := notMem_tsupport_iff_eventuallyEq.1 hx
  filter_upwards [h] with y hy
  simp [kernelFn, hy]

omit [CompleteSpace E] in
/-- Off `tsupport ζ` every derivative vanishes. -/
theorem iteratedFDeriv_kernelFn_eq_zero {x : X} (hx : x ∉ tsupport ζ) (i : ℕ) :
    iteratedFDeriv ℝ i (kernelFn ζ a lam u0 Lu Φ s0 Ls) x = 0 := by
  rw [((kernelFn_eventuallyEq_zero hx).iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  simp

/-- **Smoothness** of the cut-off kernel, when `tsupport ζ` lies where `u > 0` and `Re s > 0`. -/
theorem contDiff_kernelFn {l : ℕ} (hζ : ContDiff ℝ l ζ)
    (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) (hsupp : tsupport ζ ⊆ goodSet u0 Lu s0 Ls) :
    ContDiff ℝ l (kernelFn ζ a lam u0 Lu Φ s0 Ls) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport ζ
  · have hO := (isOpen_goodSet (u0 := u0) (Lu := Lu) (s0 := s0) (Ls := Ls)).mem_nhds (hsupp hx)
    have h := hζ.contDiffAt.smul ((contDiffOn_inner (a := a) (lam := lam) hΦ l).contDiffAt hO)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall kernelFn_eq)
  · exact contDiffAt_const.congr_of_eventuallyEq (kernelFn_eventuallyEq_zero hx)

end Kernel

section Wiring

open KernelGaussian TorusFourierDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- `b` with `a = 1/(2σ²)`, `λ = log sin z + m` is `kernelWeight` (with the `l`-th power). -/
theorem weight_eq (σ m : ℝ) (l : ℕ) (u : ℝ) (z : ℂ) :
    (1 + ‖(Real.log u : ℂ) - (Complex.log (Complex.sin z) + m)‖ ^ 2) ^ l *
        ‖cexp (-(((2 * σ ^ 2)⁻¹ : ℝ) : ℂ) *
          ((Real.log u : ℂ) - (Complex.log (Complex.sin z) + m)) ^ 2)‖ / u =
      kernelWeight σ m l u z := by
  have h : (Real.log u : ℂ) - (Complex.log (Complex.sin z) + m) = logArg u z - m := by
    simp only [logArg]; ring
  rw [kernelWeight, gaussC, h]
  congr 4
  push_cast
  ring

theorem derivConst_nonneg {l : ℕ} {Mζ β a C : ℝ} (hM : 0 ≤ Mζ) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    0 ≤ derivConst l Mζ β a C := by
  unfold derivConst; positivity

/-- **Rung 3 of `(kbound)`**: the cut-off kernel satisfies `KernelGaussian.KernelDerivBound`. -/
theorem kernelDerivBound_of {ζ : (Fin 4 → ℝ) → ℂ} {l : ℕ} (hζ : ContDiff ℝ l ζ) {Mζ : ℝ}
    (hMζ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i ζ x‖ ≤ Mζ) (hbox : tsupport ζ ⊆ torusBox 4)
    {σ m κ R β C : ℝ} {z : ℂ} {u0 : ℝ} {Lu : (Fin 4 → ℝ) →L[ℝ] ℝ} {Φ : ℂ → E} {s0 : ℂ}
    {Ls : (Fin 4 → ℝ) →L[ℝ] ℂ} (hκ : 1 ≤ κ) (hR : 0 < R) (hβ : 0 ≤ β)
    (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) (hC : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ C)
    (hsupp : ∀ x ∈ tsupport ζ, u0 + Lu x ∈ Icc (R / κ) (κ * R) ∧ 0 < (s0 + Ls x).re ∧
      ‖Lu‖ ≤ β * (u0 + Lu x) ∧ ‖Ls‖ ≤ β * (s0 + Ls x).re) :
    KernelDerivBound
      (kernelFn ζ ((2 * σ ^ 2)⁻¹) (Complex.log (Complex.sin z) + m) u0 Lu Φ s0 Ls)
      l σ m κ R (derivConst l Mζ β ((2 * σ ^ 2)⁻¹) C) z := by
  have hκ0 : 0 < κ := by linarith
  have hupos : ∀ x ∈ tsupport ζ, 0 < u0 + Lu x := fun x hx =>
    lt_of_lt_of_le (div_pos hR hκ0) (hsupp x hx).1.1
  have hgood : tsupport ζ ⊆ goodSet u0 Lu s0 Ls := fun x hx => ⟨hupos x hx, (hsupp x hx).2.1⟩
  have ha : 0 ≤ (2 * σ ^ 2)⁻¹ := by positivity
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (by simp))
  have hM0 : 0 ≤ Mζ := (norm_nonneg _).trans (hMζ 0 (Nat.zero_le _) 0)
  refine ⟨contDiff_kernelFn hζ hΦ hgood, ?_, ?_⟩
  · intro x hx
    apply hbox
    apply subset_tsupport
    intro h0
    apply hx
    simp [kernelFn, h0]
  · intro x
    by_cases hx : x ∈ tsupport ζ
    · obtain ⟨hu, hs, hLu, hLs⟩ := hsupp x hx
      refine ⟨u0 + Lu x, hu, ?_, ?_⟩
      · have h := norm_iteratedFDeriv_kernelFn_le (a := (2 * σ ^ 2)⁻¹)
          (lam := Complex.log (Complex.sin z) + m) hζ (fun i hi => hMζ i hi x) ha hβ hΦ hC
          (hupos x hx) hs hLu hLs (Nat.zero_le l)
        rw [norm_iteratedFDeriv_zero] at h
        rw [← weight_eq, ← mul_div_assoc, ← mul_assoc]; exact h
      · have h := norm_iteratedFDeriv_kernelFn_le (a := (2 * σ ^ 2)⁻¹)
          (lam := Complex.log (Complex.sin z) + m) hζ (fun i hi => hMζ i hi x) ha hβ hΦ hC
          (hupos x hx) hs hLu hLs le_rfl
        rw [← weight_eq, ← mul_div_assoc, ← mul_assoc]; exact h
    · refine ⟨R, ⟨div_le_self hR.le hκ, le_mul_of_one_le_left hR.le hκ⟩, ?_, ?_⟩
      · have h0 : kernelFn ζ ((2 * σ ^ 2)⁻¹) (Complex.log (Complex.sin z) + m) u0 Lu Φ s0 Ls x
            = 0 := by
          simp [kernelFn, image_eq_zero_of_notMem_tsupport hx]
        rw [h0, norm_zero]
        exact mul_nonneg (derivConst_nonneg hM0 hβ hC0) (by unfold kernelWeight; positivity)
      · rw [iteratedFDeriv_kernelFn_eq_zero hx, norm_zero]
        exact mul_nonneg (derivConst_nonneg hM0 hβ hC0) (by unfold kernelWeight; positivity)

end Wiring

section Qiu

open ReflectionSemigroup UniformSpace

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] (G : RPSemigroup H)

/-- Qiu's `P(s) U(v)`: holomorphic and bounded by `‖U‖` on `Re s > 0`. -/
theorem qcU (U : Completion H →L[ℂ] Completion H) :
    DifferentiableOn ℂ (fun w => (G.Qc w).comp U) {w | 0 < w.re} ∧
      ∀ w : ℂ, 0 < w.re → ‖(G.Qc w).comp U‖ ≤ ‖U‖ := by
  refine ⟨G.differentiableOn_Qc.clm_comp (differentiableOn_const U), fun w hw => ?_⟩
  calc ‖(G.Qc w).comp U‖ ≤ ‖G.Qc w‖ * ‖U‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖U‖ := by gcongr; exact G.norm_Qc_le hw
    _ = ‖U‖ := one_mul _

end Qiu

section Correction

/-- Coordinate `i` of `Fin 4 → ℝ`. -/
noncomputable def pr (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i

/-- Linear part of `u = v + h(B_y - A_y)` in `x = (A_t, A_y, B_t, B_y)`. -/
noncomputable def corrU (h : ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  h • (pr 3 - pr 1)

/-- Linear part of `s = t - 4h = u cot z - h(B_t - A_t) - 4h`. -/
noncomputable def corrS (h : ℝ) (cotz : ℂ) : (Fin 4 → ℝ) →L[ℝ] ℂ :=
  cotz • (ofRealCLM.comp (corrU h)) -
    ofRealCLM.comp (h • (pr 2 - pr 0))

theorem corrU_apply (h : ℝ) (x : Fin 4 → ℝ) : corrU h x = h * (x 3 - x 1) := by
  simp [corrU, pr]

theorem corrS_apply (h : ℝ) (cotz : ℂ) (x : Fin 4 → ℝ) :
    corrS h cotz x = cotz * (h * (x 3 - x 1) : ℝ) - (h * (x 2 - x 0) : ℝ) := by
  simp [corrS, corrU, pr]

theorem norm_proj_sub_le (i j : Fin 4) :
    ‖(pr i - pr j)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  simp only [sub_apply, pr, ContinuousLinearMap.proj_apply, Real.norm_eq_abs]
  have hi := norm_le_pi_norm x i
  have hj := norm_le_pi_norm x j
  rw [Real.norm_eq_abs] at hi hj
  calc |x i - x j| ≤ |x i| + |x j| := abs_sub _ _
    _ ≤ ‖x‖ + ‖x‖ := add_le_add hi hj
    _ = 2 * ‖x‖ := by ring

theorem norm_corrU_le {h : ℝ} (hh : 0 ≤ h) : ‖corrU h‖ ≤ 2 * h := by
  rw [corrU, norm_smul, Real.norm_of_nonneg hh, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_proj_sub_le 3 1) hh

theorem norm_corrS_le {h : ℝ} (hh : 0 ≤ h) (cotz : ℂ) : ‖corrS h cotz‖ ≤ 2 * h * (1 + ‖cotz‖) := by
  have h1 : ‖ofRealCLM.comp (corrU h)‖ ≤ 2 * h :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by rw [ofRealCLM_norm, one_mul]; exact norm_corrU_le hh)
  have h2 : ‖ofRealCLM.comp (h • (pr 2 - pr 0))‖ ≤ 2 * h := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ofRealCLM_norm, one_mul, norm_smul, Real.norm_of_nonneg hh, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_proj_sub_le 2 0) hh
  calc ‖corrS h cotz‖ ≤ ‖cotz‖ * (2 * h) + 2 * h := by
        rw [corrS]
        refine (norm_sub_le _ _).trans (add_le_add ?_ h2)
        exact (norm_smul_le cotz (ofRealCLM.comp (corrU h))).trans
          (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    _ = 2 * h * (1 + ‖cotz‖) := by ring

end Correction

end StatMech.Ising.Scaling.KernelDerivative
