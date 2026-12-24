/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.Basic

/-!
# The Binomial Cutoff Identity and Cutoff-Difference Bounds

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw` (piece 3b of the lattice comparison). For `F : ℤ^D → ℂ`, a finitely supported
lattice cutoff `ψ`, `ξ ∈ ℝ^D` and `n`, put
`H_ψ(Y) = n^{-D} Σ_Z F(Y + Z) ψ(Z) e^{-i ξ·Z/n}`.
With `(E_w G)(Y) = G(Y + w)`, `(R_w ψ)(Z) = ψ(Z - w)` and `z = e^{i ξ·w/n}` one has
`E_w H_ψ = z H_{R_w ψ}`, hence the **binomial cutoff identity**
`(z - 1)^q H_ψ = Σ_j C(q,j) (-z)^j (E_w - 1)^{q-j} H_{(R_w - 1)^j ψ}`.

* `binomial_of_intertwine`: the identity for any linear `Φ : V → W` with `z Φ(T v) = E(Φ v)`
  (commutative ring scalars);
* `Hcut`, `shiftY`, `shiftPsi`, `zw`: the concrete objects; `zw_smul_Hcut_shiftPsi`;
* `binomial_cutoff`: the identity for `H_ψ`;
* `norm_iterate_fdiff_le`: `‖Δ_h^j g(x)‖ ≤ M ‖h‖^j` if `‖D^j g‖ ≤ M` (`Δ_h g = g(· + h) - g`);
* `norm_shiftPsi_sub_one_pow_le`: for a sampled cutoff `ψ(Z) = g(Z/n)`,
  `‖((R_w - 1)^j ψ)(Z)‖ ≤ M (‖w‖/n)^j` (sup norm on `ℝ^D`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.CutoffBinomial

open Complex

/-! ## The abstract binomial identity -/

section Abstract

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- `G ↦ (E - 1) ∘ G`. -/
noncomputable def leftOp (E : W →ₗ[R] W) : Module.End R (V →ₗ[R] W) :=
  LinearMap.llcomp R V W W (E - 1)

/-- `G ↦ (-z) • G ∘ (T - 1)`. -/
noncomputable def rightOp (z : R) (T : V →ₗ[R] V) : Module.End R (V →ₗ[R] W) :=
  (-z) • LinearMap.lcomp R W (T - 1)

theorem leftOp_apply (E : W →ₗ[R] W) (G : V →ₗ[R] W) : leftOp E G = (E - 1).comp G := rfl

theorem rightOp_apply (z : R) (T : V →ₗ[R] V) (G : V →ₗ[R] W) :
    rightOp z T G = (-z) • G.comp (T - 1) := rfl

theorem leftOp_pow_apply (E : W →ₗ[R] W) (k : ℕ) (G : V →ₗ[R] W) (v : V) :
    ((leftOp (V := V) E) ^ k) G v = ((E - 1) ^ k) (G v) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, leftOp_apply, LinearMap.comp_apply, ih, pow_succ',
      mul_apply_eq_comp]

theorem rightOp_pow_apply (z : R) (T : V →ₗ[R] V) (k : ℕ) (G : V →ₗ[R] W) (v : V) :
    ((rightOp (W := W) z T) ^ k) G v = (-z) ^ k • G (((T - 1) ^ k) v) := by
  induction k generalizing G v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, rightOp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      ih, smul_smul, ← pow_succ', pow_succ (T - 1) k, mul_apply_eq_comp]

theorem commute_rightOp_leftOp (z : R) (T : V →ₗ[R] V) (E : W →ₗ[R] W) :
    Commute (rightOp (W := W) z T) (leftOp (V := V) E) := by
  ext G v
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, rightOp_apply, leftOp_apply,
    LinearMap.smul_apply, map_smul]

/-- **Abstract binomial identity.** If `z Φ(T v) = E(Φ v)` for all `v`, then
`(z - 1)^q Φ v = Σ_{j ≤ q} C(q,j) (-z)^j (E - 1)^{q-j} Φ((T - 1)^j v)`. -/
theorem binomial_of_intertwine (Φ : V →ₗ[R] W) (T : V →ₗ[R] V) (E : W →ₗ[R] W) (z : R)
    (h : ∀ v, z • Φ (T v) = E (Φ v)) (q : ℕ) (v : V) :
    (z - 1) ^ q • Φ v = ∑ j ∈ Finset.range (q + 1),
      (q.choose j : R) • (-z) ^ j • ((E - 1) ^ (q - j)) (Φ (((T - 1) ^ j) v)) := by
  set β := rightOp (W := W) z T
  set α := leftOp (V := V) E
  have hstep : (z - 1) • Φ = (β + α) Φ := by
    ext v
    simp only [β, α, rightOp, leftOp, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.lcomp_apply, LinearMap.llcomp_apply, LinearMap.sub_apply,
      one_apply_eq_self, map_sub, ← h v]
    simp only [sub_smul, one_smul, smul_sub, neg_smul]
    abel
  have hpow : ∀ q : ℕ, (z - 1) ^ q • Φ = ((β + α) ^ q) Φ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ, mul_smul, hstep, ← map_smul, ih, ← mul_apply_eq_comp, ← pow_succ']
  have h1 := congrArg (fun G : V →ₗ[R] W => G v) (hpow q)
  simp only [LinearMap.smul_apply] at h1
  rw [h1, (commute_rightOp_leftOp z T E).add_pow, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, natCast_apply_eq_smul, rightOp_pow_apply,
    leftOp_pow_apply, LinearMap.smul_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul R]
  exact smul_comm _ _ _

end Abstract

/-! ## The lattice objects -/

section Lattice

variable {D : ℕ}

/-- The Fourier phase `e^{-i ξ·Z/n}`. -/
noncomputable def phase (n : ℕ) (ξ : Fin D → ℝ) (Z : Fin D → ℤ) : ℂ :=
  Complex.exp (-(I * (((∑ i, ξ i * (Z i : ℝ)) / n : ℝ) : ℂ)))

/-- The scalar `z = e^{i ξ·w/n}`. -/
noncomputable def zw (n : ℕ) (ξ : Fin D → ℝ) (w : Fin D → ℤ) : ℂ :=
  Complex.exp (I * (((∑ i, ξ i * (w i : ℝ)) / n : ℝ) : ℂ))

theorem phase_add (n : ℕ) (ξ : Fin D → ℝ) (Z w : Fin D → ℤ) :
    zw n ξ w * phase n ξ (Z + w) = phase n ξ Z := by
  rw [zw, phase, phase, ← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, add_div,
    Complex.ofReal_add]
  ring

/-- `H_ψ(Y) = n^{-D} Σ_Z F(Y + Z) ψ(Z) e^{-i ξ·Z/n}`, linear in the finitely supported `ψ`. -/
noncomputable def Hcut (n : ℕ) (ξ : Fin D → ℝ) (F : (Fin D → ℤ) → ℂ) :
    ((Fin D → ℤ) →₀ ℂ) →ₗ[ℂ] ((Fin D → ℤ) → ℂ) :=
  LinearMap.pi fun Y => (((n : ℂ) ^ D)⁻¹) •
    Finsupp.linearCombination ℂ (fun Z => F (Y + Z) * phase n ξ Z)

theorem Hcut_apply (n : ℕ) (ξ : Fin D → ℝ) (F : (Fin D → ℤ) → ℂ) (ψ : (Fin D → ℤ) →₀ ℂ)
    (Y : Fin D → ℤ) :
    Hcut n ξ F ψ Y = ((n : ℂ) ^ D)⁻¹ * ∑ Z ∈ ψ.support, F (Y + Z) * ψ Z * phase n ξ Z := by
  simp only [Hcut, LinearMap.pi_apply, LinearMap.smul_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun Z _ => by ring)

/-- `(E_w G)(Y) = G(Y + w)`. -/
noncomputable def shiftY (w : Fin D → ℤ) : Module.End ℂ ((Fin D → ℤ) → ℂ) :=
  LinearMap.funLeft ℂ ℂ (· + w)

@[simp] theorem shiftY_apply (w : Fin D → ℤ) (G : (Fin D → ℤ) → ℂ) (Y : Fin D → ℤ) :
    shiftY w G Y = G (Y + w) := rfl

/-- `(R_w ψ)(Z) = ψ(Z - w)`. -/
noncomputable def shiftPsi (w : Fin D → ℤ) : Module.End ℂ ((Fin D → ℤ) →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (· + w)

theorem shiftPsi_apply (w : Fin D → ℤ) (ψ : (Fin D → ℤ) →₀ ℂ) (Z : Fin D → ℤ) :
    shiftPsi w ψ Z = ψ (Z - w) := by
  have := Finsupp.mapDomain_apply_of_injective (add_left_injective w) ψ (Z - w)
  simpa [shiftPsi, sub_add_cancel] using this

/-- **Intertwining** `z H_{R_w ψ} = E_w H_ψ`. -/
theorem zw_smul_Hcut_shiftPsi (n : ℕ) (ξ : Fin D → ℝ) (F : (Fin D → ℤ) → ℂ) (w : Fin D → ℤ)
    (ψ : (Fin D → ℤ) →₀ ℂ) :
    zw n ξ w • Hcut n ξ F (shiftPsi w ψ) = shiftY w (Hcut n ξ F ψ) := by
  ext Y
  simp only [Pi.smul_apply, smul_eq_mul, shiftY_apply, Hcut, LinearMap.pi_apply,
    LinearMap.smul_apply, shiftPsi, Finsupp.lmapDomain_apply]
  rw [Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, Function.comp_apply]
  refine Finset.sum_congr rfl (fun Z _ => ?_)
  rw [← phase_add n ξ Z w, add_assoc]
  ring_nf

/-- **Qiu `sec:raw`, binomial cutoff identity** (piece 3b):
`(z - 1)^q H_ψ = Σ_{j ≤ q} C(q,j) (-z)^j (E_w - 1)^{q-j} H_{(R_w - 1)^j ψ}`, `z = e^{i ξ·w/n}`. -/
theorem binomial_cutoff (n : ℕ) (ξ : Fin D → ℝ) (F : (Fin D → ℤ) → ℂ) (w : Fin D → ℤ)
    (q : ℕ) (ψ : (Fin D → ℤ) →₀ ℂ) :
    (zw n ξ w - 1) ^ q • Hcut n ξ F ψ = ∑ j ∈ Finset.range (q + 1),
      (q.choose j : ℂ) • (-zw n ξ w) ^ j •
        ((shiftY w - 1) ^ (q - j)) (Hcut n ξ F (((shiftPsi w - 1) ^ j) ψ)) :=
  binomial_of_intertwine (Hcut n ξ F) (shiftPsi w) (shiftY w) (zw n ξ w)
    (zw_smul_Hcut_shiftPsi n ξ F w) q ψ

theorem norm_zw (n : ℕ) (ξ : Fin D → ℝ) (w : Fin D → ℤ) : ‖zw n ξ w‖ = 1 := by
  rw [zw, mul_comm, Complex.norm_exp_ofReal_mul_I]

end Lattice

/-! ## Cutoff differences -/

section Differences

variable {D : ℕ}

/-- The forward difference `Δ_h g = g(· + h) - g`. -/
def fdiff (h : Fin D → ℝ) (g : (Fin D → ℝ) → ℂ) : (Fin D → ℝ) → ℂ := fun x => g (x + h) - g x

/-- **Finite differences are controlled by derivatives**: if `g` is `C^j` with `‖D^j g‖ ≤ M`
everywhere then `‖Δ_h^j g(x)‖ ≤ M ‖h‖^j`. -/
theorem norm_iterate_fdiff_le (h : Fin D → ℝ) (j : ℕ) {g : (Fin D → ℝ) → ℂ} {M : ℝ}
    (hg : ContDiff ℝ j g) (hM : ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M) (x : Fin D → ℝ) :
    ‖(fdiff h)^[j] g x‖ ≤ M * ‖h‖ ^ j := by
  induction j generalizing g M with
  | zero => simpa using hM x
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have hgj : ContDiff ℝ j g := hg.of_le (by exact_mod_cast Nat.le_succ j)
    have hsh : ContDiff ℝ j (fun y => g (y + h)) := hgj.comp (contDiff_id.add contDiff_const)
    have hd : ContDiff ℝ j (fdiff h g) := hsh.sub hgj
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ j g) :=
      hg.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
    have hbound : ∀ y, ‖iteratedFDeriv ℝ j (fdiff h g) y‖ ≤ M * ‖h‖ := by
      intro y
      have heq : iteratedFDeriv ℝ j (fdiff h g) y =
          iteratedFDeriv ℝ j g (y + h) - iteratedFDeriv ℝ j g y := by
        have h1 : iteratedFDeriv ℝ j (fdiff h g) y =
            iteratedFDeriv ℝ j (fun y => g (y + h)) y - iteratedFDeriv ℝ j g y :=
          iteratedFDeriv_sub_apply (hsh.contDiffAt) (hgj.contDiffAt)
        rw [h1, iteratedFDeriv_comp_add_right]
      rw [heq]
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := iteratedFDeriv ℝ j g) (s := Set.univ) (fun z _ => hdiff z)
        (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hM z) convex_univ
        (Set.mem_univ y) (Set.mem_univ (y + h))
      simpa using hmv
    calc ‖(fdiff h)^[j] (fdiff h g) x‖ ≤ (M * ‖h‖) * ‖h‖ ^ j := ih hd hbound
      _ = M * ‖h‖ ^ (j + 1) := by ring

/-- The lattice point `Z / n ∈ ℝ^D`. -/
noncomputable def latticePt (n : ℕ) (Z : Fin D → ℤ) : Fin D → ℝ := fun i => (Z i : ℝ) / n

/-- The real vector of `w`. -/
def realVec (w : Fin D → ℤ) : Fin D → ℝ := fun i => (w i : ℝ)

theorem latticePt_sub (n : ℕ) (Z w : Fin D → ℤ) :
    latticePt n (Z - w) = latticePt n Z + (-(n : ℝ)⁻¹) • realVec w := by
  ext i; simp [latticePt, realVec, div_eq_mul_inv]; ring

/-- **Sampled cutoffs**: if `ψ(Z) = g(Z/n)` then `((R_w - 1)^j ψ)(Z) = Δ_h^j g(Z/n)` with
`h = -w/n`. -/
theorem shiftPsi_sub_one_pow_apply (n : ℕ) (w : Fin D → ℤ) (j : ℕ) :
    ∀ (g : (Fin D → ℝ) → ℂ) (ψ : (Fin D → ℤ) →₀ ℂ), (∀ Z, ψ Z = g (latticePt n Z)) →
      ∀ Z, (((shiftPsi w - 1) ^ j) ψ) Z =
        (fdiff ((-(n : ℝ)⁻¹) • realVec w))^[j] g (latticePt n Z) := by
  induction j with
  | zero => intro g ψ hψ Z; simpa using hψ Z
  | succ j ih =>
    intro g ψ hψ Z
    rw [pow_succ, mul_apply_eq_comp, Function.iterate_succ_apply]
    refine ih _ _ (fun Z => ?_) Z
    rw [LinearMap.sub_apply, one_apply_eq_self, Finsupp.sub_apply, shiftPsi_apply, hψ, hψ,
      latticePt_sub, fdiff]

/-- **Qiu `sec:raw`, cutoff-difference bound** (piece 3b): for a sampled `C^j` cutoff
`ψ(Z) = g(Z/n)` with `‖D^j g‖ ≤ M`, `‖((R_w - 1)^j ψ)(Z)‖ ≤ M (‖w‖ / n)^j`
(sup norm on `ℝ^D`). -/
theorem norm_shiftPsi_sub_one_pow_le (n : ℕ) (w : Fin D → ℤ) (j : ℕ)
    {g : (Fin D → ℝ) → ℂ} {M : ℝ} (hg : ContDiff ℝ j g)
    (hM : ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M) (ψ : (Fin D → ℤ) →₀ ℂ)
    (hψ : ∀ Z, ψ Z = g (latticePt n Z)) (Z : Fin D → ℤ) :
    ‖(((shiftPsi w - 1) ^ j) ψ) Z‖ ≤ M * (‖realVec w‖ / n) ^ j := by
  rw [shiftPsi_sub_one_pow_apply n w j g ψ hψ Z]
  refine (norm_iterate_fdiff_le _ j hg hM _).trans_eq ?_
  rw [norm_smul, norm_neg, norm_inv, Real.norm_natCast, div_eq_inv_mul]

end Differences

end StatMech.Ising.Scaling.CutoffBinomial
