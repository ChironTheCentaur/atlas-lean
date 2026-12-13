/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceBootstrapClosure

/-!
# Lace expansion, part E2: the box limit and the Fourier form

Packet P37-E2. PR #62 (`LaceBootstrapClosure`) reduced the nearest-neighbour triangle condition
in high `d` to three named `Prop`s; this file attacks the first, `lbc_BoxLimit d`, which bundles

1. the existence of the `Λ_n → ℤ^d` limits `Π^{(N)}_p(x) = lim_n Π^{(N)}_{p,Λ_n}(0, x)`, and
2. the lace-expansion identity in Fourier form,
   `τ̂_p(k) (1 - 2dp D̂(k) (1 + Π̂_p(k))) = 1 + Π̂_p(k)`, once `∑_N ∑_x |Π^{(N)}_p(x)| < ∞`.

## Main result

* `lbx_boxLimit`: `lbc_BoxLimit d` follows from two narrower named `Prop`s, both statements in
  `x`-space about the concrete coefficients:
  * `lbx_BoxConvergence d`: each box coefficient `Π^{(N)}_{p,Λ_n}(0, x)` converges as `n → ∞`;
  * `lbx_XSpaceIdentity d`: the `ℤ^d` form of P37-B's `M`-step identity
    (`lei_laceExpansionIdentity_graph` with `o = 0`) together with P37-B's remainder bound
    (`lei_R_le`): for every `M` and `x` there is `R` with `0 ≤ R ≤ Π^{(M+1)}(x) +
    p ∑_u ∑_{e} |Π^{(M+1)}(u)| τ(x - u - e)` and
    `τ(x) = δ_{0,x} + Π_M(x) + p ∑_u ∑_e (δ_{0,u} + Π_M(u)) τ(x - u - e) + (-1)^{M+1} R`,
    where `e` runs over the `2d` unit steps.

  Everything analytic is proved here: the Fourier transform of the convolution term (Fubini on
  `ℤ^d × ℤ^d`), the transform of the step sum (`2d D̂(k)`), the reality of `τ̂`, the vanishing of
  the transformed remainder as `M → ∞` (it is at most `(1 + 2dpχ(p)) ∑_x |Π^{(M+1)}_p(x)|`), the
  limit `Π̂_M → Π̂`, and the final rearrangement. Only the real part is used, so no reflection
  symmetry of `Π` is needed.

## What remains (named, not proved)

Both `Prop`s are `Λ_n → ℤ^d` statements about P37-B's finite-volume objects; they need a coupling
of `lei_E` on the box with the product measure on `ℤ^d`, stabilization of the box events once the
(a.s. finite, `p < p_c`) clusters fit in the box, and dominated convergence of the box identity
by `ℤ^d` diagrams (`τ_{Λ_n} ≤ τ`). They are stated with exactly the summability hypotheses that
`lbc_BoxLimit` supplies.

## References

* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006), §3.3 and §5.1.
* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real Finset

namespace StatMech.Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Notation and the two named `Prop`s -/

/-- The `2d` nearest-neighbour steps: `(i, true) ↦ e_i`, `(i, false) ↦ -e_i`. -/
def lbx_step (e : Fin d × Bool) : Site d := Pi.single e.1 (if e.2 then 1 else -1)

/-- The two-point function `τ_p(x) = ℙ_p(0 ↔ x)` on `ℤ^d`. -/
def lbx_tau (d : ℕ) (p : ℝ) : Site d → ℝ := tri_conn d p (origin d)

/-- The Kronecker delta at the origin. -/
def lbx_delta (x : Site d) : ℝ := if x = 0 then 1 else 0

/-- `Π_M(x) = ∑_{N ≤ M} (-1)^N Π^{(N)}_p(x)`. -/
def lbx_PiM (d : ℕ) (p : ℝ) (M : ℕ) (x : Site d) : ℝ :=
  ∑ N ∈ range (M + 1), (-1) ^ N * lbc_Pi d p N x

/-- **Named `Prop`: convergence of the box coefficients.** For `0 ≤ p < p_c`, every
`Π^{(N)}_{p,Λ_n}(0, x)` converges as `n → ∞`. -/
def lbx_BoxConvergence (d : ℕ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → ∀ (N : ℕ) (x : Site d),
    ∃ L : ℝ, Tendsto (fun n => lbc_PiBox d p n N x) atTop (𝓝 L)

/-- **Named `Prop`: the `ℤ^d` `M`-step lace identity with its remainder bound**, the
`Λ_n → ℤ^d` limit of `lei_laceExpansionIdentity_graph` (with `o = 0`) and of `lei_R_le`,
under the summability hypotheses of `lbc_BoxLimit`. -/
def lbx_XSpaceIdentity (d : ℕ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → (∀ N, Summable fun x => |lbc_Pi d p N x|) →
    Summable (fun N => ∑' x, |lbc_Pi d p N x|) →
    ∀ (M : ℕ) (x : Site d), ∃ R : ℝ, 0 ≤ R ∧
      R ≤ lbc_Pi d p (M + 1) x +
        p * ∑' u, ∑ e : Fin d × Bool, |lbc_Pi d p (M + 1) u| * lbx_tau d p (x - (u + lbx_step e)) ∧
      lbx_tau d p x = lbx_delta x + lbx_PiM d p M x +
        p * (∑' u, ∑ e : Fin d × Bool,
          (lbx_delta u + lbx_PiM d p M u) * lbx_tau d p (x - (u + lbx_step e))) +
        (-1) ^ (M + 1) * R

/-! ## B. Fourier transforms of absolutely summable functions -/

section FT

variable {f g : Site d → ℝ}

theorem lbx_summable_ft_term (hf : Summable fun x => |f x|) (k : Fin d → ℝ) :
    Summable fun x => (f x : ℂ) * htc_e k x :=
  (htc_summable_norm_term_abs f hf k).of_norm

theorem lbx_ft_add (hf : Summable fun x => |f x|) (hg : Summable fun x => |g x|)
    (k : Fin d → ℝ) : htc_ft (fun x => f x + g x) k = htc_ft f k + htc_ft g k := by
  unfold htc_ft
  rw [← (lbx_summable_ft_term hf k).tsum_add (lbx_summable_ft_term hg k)]
  refine tsum_congr fun x => ?_
  push_cast; ring

theorem lbx_ft_smul (f : Site d → ℝ) (c : ℝ) (k : Fin d → ℝ) :
    htc_ft (fun x => c * f x) k = c * htc_ft f k := by
  unfold htc_ft
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  push_cast; ring

theorem lbx_ft_sum {ι : Type*} (s : Finset ι) (F : ι → Site d → ℝ)
    (hF : ∀ i ∈ s, Summable fun x => |F i x|) (k : Fin d → ℝ) :
    htc_ft (fun x => ∑ i ∈ s, F i x) k = ∑ i ∈ s, htc_ft (F i) k := by
  unfold htc_ft
  rw [← Summable.tsum_finsetSum fun i hi => lbx_summable_ft_term (hF i hi) k]
  refine tsum_congr fun x => ?_
  push_cast; rw [Finset.sum_mul]

theorem lbx_summable_abs_add (hf : Summable fun x => |f x|) (hg : Summable fun x => |g x|) :
    Summable fun x => |f x + g x| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => abs_add_le _ _) (hf.add hg)

theorem lbx_summable_abs_smul (c : ℝ) (hf : Summable fun x => |f x|) :
    Summable fun x => |c * f x| := by
  simpa [abs_mul] using hf.mul_left |c|

theorem lbx_summable_abs_sum {ι : Type*} (s : Finset ι) (F : ι → Site d → ℝ)
    (hF : ∀ i ∈ s, Summable fun x => |F i x|) : Summable fun x => |∑ i ∈ s, F i x| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => Finset.abs_sum_le_sum_abs _ _)
    (summable_sum hF)

/-- The real part of `f̂(k)` is the cosine transform. -/
theorem lbx_ft_re (hf : Summable fun x => |f x|) (k : Fin d → ℝ) :
    (htc_ft f k).re = ∑' x, f x * Real.cos (htc_dot k x) := by
  rw [htc_ft, Complex.re_tsum (lbx_summable_ft_term hf k)]
  refine tsum_congr fun x => ?_
  rw [htc_e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem lbx_summable_delta : Summable fun x : Site d => |lbx_delta x| := by
  refine summable_of_ne_finset_zero (s := {0}) fun x hx => ?_
  simp only [Finset.mem_singleton] at hx
  simp [lbx_delta, hx]

theorem lbx_ft_delta (k : Fin d → ℝ) : htc_ft lbx_delta k = 1 := by
  unfold htc_ft lbx_delta
  rw [tsum_eq_single 0 fun x hx => by simp [hx]]
  simp [htc_e, htc_dot]

theorem lbx_summable_shift (hg : Summable fun x => |g x|) (s : Site d) :
    Summable fun x => |g (x - s)| :=
  hg.comp_injective (sub_left_injective (b := s))

/-- Translation: `∑_x g(x - s) e^{ik·x} = e^{ik·s} ĝ(k)`. -/
theorem lbx_ft_shift (g : Site d → ℝ) (s : Site d) (k : Fin d → ℝ) :
    htc_ft (fun x => g (x - s)) k = htc_e k s * htc_ft g k := by
  unfold htc_ft
  conv_lhs => rw [← (Equiv.addRight s).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun y => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [add_comm y s, htc_e_add]
  ring

end FT

/-! ## C. The nearest-neighbour step sum -/

/-- `(D' * g)(w) = ∑_e g(w - e)`, the sum over the `2d` neighbours. -/
def lbx_stepSum (g : Site d → ℝ) (w : Site d) : ℝ := ∑ e : Fin d × Bool, g (w - lbx_step e)

theorem lbx_htc_dot_single (k : Fin d → ℝ) (i : Fin d) (c : ℤ) :
    htc_dot k (Pi.single i c) = k i * c := by
  simp [htc_dot, Pi.single_apply]

/-- `∑_e e^{ik·e} = 2d D̂(k)`. -/
theorem lbx_sum_e_step (k : Fin d → ℝ) :
    ∑ e : Fin d × Bool, htc_e k (lbx_step e) = ((2 * d * htc_Dhat k : ℝ) : ℂ) := by
  have h : ∀ i, ∑ b : Bool, htc_e k (lbx_step (i, b)) = 2 * Complex.cos (k i) := by
    intro i
    simp only [Fintype.sum_bool, lbx_step, ↓reduceIte, Bool.false_eq_true, htc_e,
      lbx_htc_dot_single]
    push_cast
    rw [Complex.cos]
    ring_nf
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => h i]
  unfold htc_Dhat
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    rw [← Finset.mul_sum]
    field_simp

theorem lbx_summable_stepSum {g : Site d → ℝ} (hg : Summable fun x => |g x|) :
    Summable fun x => |lbx_stepSum g x| :=
  lbx_summable_abs_sum _ _ fun _ _ => lbx_summable_shift hg _

theorem lbx_ft_stepSum {g : Site d → ℝ} (hg : Summable fun x => |g x|) (k : Fin d → ℝ) :
    htc_ft (lbx_stepSum g) k = ((2 * d * htc_Dhat k : ℝ) : ℂ) * htc_ft g k := by
  have : htc_ft (lbx_stepSum g) k = ∑ e : Fin d × Bool, htc_ft (fun x => g (x - lbx_step e)) k :=
    lbx_ft_sum _ (fun e x => g (x - lbx_step e)) (fun _ _ => lbx_summable_shift hg _) k
  rw [this, ← lbx_sum_e_step, Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => lbx_ft_shift g _ k

/-! ## D. Convolution on `ℤ^d` -/

/-- `(f * g)(x) = ∑_u f(u) g(x - u)`. -/
def lbx_conv (f g : Site d → ℝ) (x : Site d) : ℝ := ∑' u, f u * g (x - u)

/-- The shear `(u, y) ↦ (u + y, u)` of `ℤ^d × ℤ^d`. -/
def lbx_shear (d : ℕ) : Site d × Site d ≃ Site d × Site d where
  toFun z := (z.1 + z.2, z.1)
  invFun z := (z.2, z.1 - z.2)
  left_inv z := by simp
  right_inv z := by simp

section Conv

variable {f g : Site d → ℝ}

theorem lbx_summable_absConv_pair (hf : Summable fun x => |f x|) (hg : Summable fun x => |g x|) :
    Summable fun z : Site d × Site d => |f z.2| * |g (z.1 - z.2)| := by
  have hP : Summable fun z : Site d × Site d => |f z.1| * |g z.2| :=
    hf.mul_of_nonneg hg (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  rw [← (lbx_shear d).summable_iff]
  refine hP.congr fun z => ?_
  simp [lbx_shear]

theorem lbx_summable_conv (hf : Summable fun x => |f x|) (hg : Summable fun x => |g x|) :
    Summable fun x => |lbx_conv f g x| := by
  have hQ := lbx_summable_absConv_pair hf hg
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun x => ?_) hQ.prod
  have hx : Summable fun u => |f u| * |g (x - u)| := hQ.prod_factor x
  have hx' : Summable fun u => f u * g (x - u) :=
    Summable.of_norm_bounded hx fun u => by rw [Real.norm_eq_abs, abs_mul]
  unfold lbx_conv
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hx'.norm).trans (hx'.norm.tsum_le_tsum (fun u => ?_) hx)
  rw [Real.norm_eq_abs, abs_mul]

/-- **The convolution theorem** on `ℤ^d`: `(f * g)^ = f̂ ĝ` for absolutely summable `f, g`. -/
theorem lbx_ft_conv (hf : Summable fun x => |f x|) (hg : Summable fun x => |g x|)
    (k : Fin d → ℝ) : htc_ft (lbx_conv f g) k = htc_ft f k * htc_ft g k := by
  set F : Site d × Site d → ℂ := fun z => (f z.2 : ℂ) * (g (z.1 - z.2) : ℂ) * htc_e k z.1
  have hFn : ∀ z, ‖F z‖ = |f z.2| * |g (z.1 - z.2)| := fun z => by
    simp only [F, norm_mul, htc_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hF : Summable F :=
    Summable.of_norm_bounded (lbx_summable_absConv_pair hf hg) fun z => (hFn z).le
  have hfn := htc_summable_norm_term_abs f hf k
  have hgn := htc_summable_norm_term_abs g hg k
  have hL : ∀ x, ((∑' u, f u * g (x - u) : ℝ) : ℂ) * htc_e k x = ∑' u, F (x, u) := fun x => by
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun u => ?_
    simp only [F]; push_cast; ring
  unfold htc_ft lbx_conv
  simp_rw [hL]
  rw [← hF.tsum_prod, ← (lbx_shear d).tsum_eq, tsum_mul_tsum_of_summable_norm hfn hgn]
  refine tsum_congr fun w => ?_
  simp only [F, lbx_shear, Equiv.coe_fn_mk, add_sub_cancel_left, htc_e_add]
  ring

end Conv

/-- `f̂(0) = ∑_x f(x)`. -/
theorem lbx_ft_zero (f : Site d → ℝ) : htc_ft f 0 = ((∑' x, f x : ℝ) : ℂ) := by
  unfold htc_ft
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun x => ?_
  simp [htc_e, htc_dot]

/-- `∑_x (f * g)(x) = (∑ f)(∑ g)`. -/
theorem lbx_tsum_conv {f g : Site d → ℝ} (hf : Summable fun x => |f x|)
    (hg : Summable fun x => |g x|) : ∑' x, lbx_conv f g x = (∑' x, f x) * ∑' x, g x := by
  have h := lbx_ft_conv hf hg 0
  rw [lbx_ft_zero, lbx_ft_zero, lbx_ft_zero] at h
  exact_mod_cast h

/-! ## E. From the `x`-space identity to the Fourier form -/

section Fourier

variable {p : ℝ}

theorem lbx_summable_tau (hd : 0 < d) (hp0 : 0 ≤ p) (hp : p < pc d) :
    Summable fun x => |lbx_tau d p x| :=
  htc_summable_abs_conn hd hp0 hp

theorem lbx_tau_nonneg (x : Site d) : 0 ≤ lbx_tau d p x := tri_conn_nonneg d p _ x

/-- `τ̂_p(k)` is real: `τ_p` is even. -/
theorem lbx_tauHat_im (hd : 0 < d) (hp0 : 0 ≤ p) (hp : p < pc d) (k : Fin d → ℝ) :
    (htc_tauHat d p k).im = 0 :=
  htc_ft_im_eq_zero _ (fun x => tri_conn_nonneg d p _ x) (tri_summable_conn hd hp0 hp)
    (htc_conn_neg p) k

theorem lbx_summable_PiM (hs : ∀ N, Summable fun x => |lbc_Pi d p N x|) (M : ℕ) :
    Summable fun x => |lbx_PiM d p M x| := by
  unfold lbx_PiM
  exact lbx_summable_abs_sum _ (fun N x => (-1 : ℝ) ^ N * lbc_Pi d p N x)
    fun N _ => lbx_summable_abs_smul _ (hs N)

/-- `Re Π̂_M(k) = ∑_{N ≤ M} (-1)^N Π̂^{(N)}_p(k)`. -/
theorem lbx_ft_PiM_re (hs : ∀ N, Summable fun x => |lbc_Pi d p N x|) (M : ℕ)
    (k : Fin d → ℝ) :
    (htc_ft (lbx_PiM d p M) k).re = ∑ N ∈ range (M + 1), (-1) ^ N * lbc_PiHatN d p N k := by
  have h : htc_ft (lbx_PiM d p M) k =
      ∑ N ∈ range (M + 1), htc_ft (fun x => (-1 : ℝ) ^ N * lbc_Pi d p N x) k :=
    lbx_ft_sum _ (fun N x => (-1 : ℝ) ^ N * lbc_Pi d p N x)
      (fun N _ => lbx_summable_abs_smul _ (hs N)) k
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [lbx_ft_smul (lbc_Pi d p N), Complex.re_ofReal_mul, lbx_ft_re (hs N)]
  rfl

/-- The step-sum form of the convolution term of `lbx_XSpaceIdentity`. -/
theorem lbx_conv_eq (a τ : Site d → ℝ) (x : Site d) :
    ∑' u, ∑ e : Fin d × Bool, a u * τ (x - (u + lbx_step e)) = lbx_conv a (lbx_stepSum τ) x := by
  unfold lbx_conv lbx_stepSum
  refine tsum_congr fun u => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sub_add_eq_sub_sub]

/-- `Π̂_M(k) → Π̂_p(k)` as `M → ∞`. -/
theorem lbx_tendsto_PiHat (hs : ∀ N, Summable fun x => |lbc_Pi d p N x|)
    (hS : Summable fun N => ∑' x, |lbc_Pi d p N x|) (k : Fin d → ℝ) :
    Tendsto (fun M => ∑ N ∈ range (M + 1), (-1) ^ N * lbc_PiHatN d p N k) atTop
      (𝓝 (lbc_PiHat d p k)) := by
  have hb : ∀ N, ‖(-1 : ℝ) ^ N * lbc_PiHatN d p N k‖ ≤ ∑' x, |lbc_Pi d p N x| := fun N => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact lbc_abs_tsum_cos_le (hs N) k
  have hsum : Summable fun N => (-1 : ℝ) ^ N * lbc_PiHatN d p N k :=
    Summable.of_norm_bounded hS hb
  exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- **The Fourier form from the `x`-space identity.** -/
theorem lbx_fourier_of_xSpace (hd : 0 < d) (hX : lbx_XSpaceIdentity d) (hp0 : 0 ≤ p)
    (hp : p < pc d) (hs : ∀ N, Summable fun x => |lbc_Pi d p N x|)
    (hS : Summable fun N => ∑' x, |lbc_Pi d p N x|) (k : Fin d → ℝ) :
    (htc_tauHat d p k).re * (1 - 2 * d * p * htc_Dhat k * (1 + lbc_PiHat d p k)) =
      1 + lbc_PiHat d p k := by
  choose R hR0 hRle hid using hX p hp0 hp hs hS
  set τ := lbx_tau d p
  set h := lbx_stepSum τ
  have hτ := lbx_summable_tau hd hp0 hp
  have hh : Summable fun x => |h x| := lbx_summable_stepSum hτ
  have hh0 : ∀ x, 0 ≤ h x := fun x => Finset.sum_nonneg fun e _ => lbx_tau_nonneg _
  set T := (htc_tauHat d p k).re
  have hτT : htc_ft τ k = (T : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]; exact lbx_tauHat_im hd hp0 hp k
  -- remainder: summable and small
  set c := 1 + p * ∑' x, h x
  have hRs : ∀ M, Summable (fun x => |R M x|) ∧ ∑' x, |R M x| ≤
      c * ∑' x, |lbc_Pi d p (M + 1) x| := by
    intro M
    set P := fun x => |lbc_Pi d p (M + 1) x|
    have hP : Summable fun x => |P x| := by simpa [P] using hs (M + 1)
    have hcv := lbx_summable_conv hP hh
    have hle : ∀ x, |R M x| ≤ P x + p * lbx_conv P h x := fun x => by
      rw [abs_of_nonneg (hR0 M x)]
      refine (hRle M x).trans ?_
      rw [lbx_conv_eq P τ x]
      exact add_le_add (le_abs_self _) le_rfl
    have hB : Summable fun x => P x + p * lbx_conv P h x := by
      refine (hs (M + 1)).add ((hcv.of_abs).mul_left p)
    refine ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hB, ?_⟩
    refine (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hB)
      hB).trans_eq ?_
    rw [(hs (M + 1)).tsum_add ((hcv.of_abs).mul_left p), tsum_mul_left, lbx_tsum_conv hP hh]
    simp only [c, P]; ring
  have hRt : Tendsto (fun M => ‖htc_ft (R M) k‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun M => c * ∑' x, |lbc_Pi d p (M + 1) x|) atTop (𝓝 0) := by
      simpa using (hS.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).const_mul c
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun M => (htc_norm_ft_le _ (hRs M).1 k).trans (hRs M).2) h0
  -- the transformed identity at each `M`
  have hE : ∀ M, T = 1 + (∑ N ∈ range (M + 1), (-1) ^ N * lbc_PiHatN d p N k) +
      p * ((1 + ∑ N ∈ range (M + 1), (-1) ^ N * lbc_PiHatN d p N k) *
        (2 * d * htc_Dhat k * T)) + (-1) ^ (M + 1) * (htc_ft (R M) k).re := by
    intro M
    set a : Site d → ℝ := fun u => lbx_delta u + lbx_PiM d p M u
    have hPiM := lbx_summable_PiM hs M
    have ha : Summable fun x => |a x| := lbx_summable_abs_add lbx_summable_delta hPiM
    have hfun : τ = fun x => a x + (p * lbx_conv a h x + (-1 : ℝ) ^ (M + 1) * R M x) := by
      funext x
      have hx := hid M x
      rw [lbx_conv_eq] at hx
      refine hx.trans ?_
      simp only [a, h]
      ring
    have e1 := congrArg (fun F => htc_ft F k) hfun
    rw [lbx_ft_add ha (lbx_summable_abs_add (lbx_summable_abs_smul p (lbx_summable_conv ha hh))
        (lbx_summable_abs_smul _ (hRs M).1)),
      lbx_ft_add (lbx_summable_abs_smul p (lbx_summable_conv ha hh))
        (lbx_summable_abs_smul _ (hRs M).1),
      lbx_ft_smul (lbx_conv a h), lbx_ft_smul (R M), lbx_ft_conv ha hh, lbx_ft_stepSum hτ,
      hτT] at e1
    have hfa : htc_ft a k = 1 + htc_ft (lbx_PiM d p M) k := by
      rw [lbx_ft_add lbx_summable_delta hPiM, lbx_ft_delta]
    rw [hfa] at e1
    have e2 := congrArg Complex.re e1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, zero_mul, sub_zero, mul_zero, Complex.add_im, zero_add, Complex.mul_im,
      add_zero] at e2
    rw [lbx_ft_PiM_re hs M k] at e2
    linear_combination e2
  set Q := fun M => ∑ N ∈ range (M + 1), (-1) ^ N * lbc_PiHatN d p N k
  have hQ : Tendsto Q atTop (𝓝 (lbc_PiHat d p k)) := lbx_tendsto_PiHat hs hS k
  have herr : Tendsto (fun M => (-1 : ℝ) ^ (M + 1) * (htc_ft (R M) k).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M => ?_) hRt
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hlim : Tendsto (fun M => 1 + Q M + p * ((1 + Q M) * (2 * d * htc_Dhat k * T)) +
      (-1 : ℝ) ^ (M + 1) * (htc_ft (R M) k).re) atTop
      (𝓝 (1 + lbc_PiHat d p k + p * ((1 + lbc_PiHat d p k) * (2 * d * htc_Dhat k * T)) + 0)) :=
    ((tendsto_const_nhds.add hQ).add
      (((tendsto_const_nhds.add hQ).mul_const _).const_mul p)).add herr
  have hT := tendsto_nhds_unique tendsto_const_nhds (hlim.congr fun M => (hE M).symm)
  linear_combination hT

end Fourier

/-! ## F. Assembly -/

/-- **`lbc_BoxLimit` from the two narrower named `Prop`s.** -/
theorem lbx_boxLimit (hd : 0 < d) (hC : lbx_BoxConvergence d) (hX : lbx_XSpaceIdentity d) :
    lbc_BoxLimit d := by
  intro p hp0 hp
  refine ⟨fun N x => ?_, fun hs hS k => lbx_fourier_of_xSpace hd hX hp0 hp hs hS k⟩
  obtain ⟨L, hL⟩ := hC p hp0 hp N x
  rw [lbc_Pi, hL.limUnder_eq]
  exact hL

/-- **The P37 target with `lbc_BoxLimit` replaced by the two narrower `Prop`s.** -/
theorem lbx_triangleCondition {K A : ℝ} (hK : 0 < K) (hA : 0 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lbx_BoxConvergence d ∧ lbx_XSpaceIdentity d ∧ lbc_DiagramBounds d K A ∧
      lbc_F3Improvement d K) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, tri_TriangleCondition d := by
  obtain ⟨d₁, hd₁⟩ := lbc_triangleCondition hK hA (d₀ := max d₀ 1) fun d hd => by
    obtain ⟨hC, hX, hD, hF⟩ := h d (le_trans (le_max_left _ _) hd)
    exact ⟨lbx_boxLimit (by have := le_trans (le_max_right d₀ 1) hd; omega) hC hX, hD, hF⟩
  exact ⟨d₁, hd₁⟩

end StatMech.Percolation
