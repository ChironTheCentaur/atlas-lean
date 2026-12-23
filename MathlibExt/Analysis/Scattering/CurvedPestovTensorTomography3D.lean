/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Curved 3D Pestov calculus on the unit sphere bundle of `e^{2μ} δ` (AH84, rung 1, PARTIAL)

Operator layer for the Pestov identity of Paternain–Salo–Uhlmann (Math. Ann. 2015,
arXiv:1404.7009, Prop. 2.2 and Lemma 2.1) for the conformally Euclidean metric
`g = e^{2μ(x)} δ` on `ℝ³`, in cone coordinates `(x, ξ) ∈ ℝ³ × ℝ³` (`Phase 3`).
The unit sphere bundle is `|ξ| = 1` with `v = e^{-μ} ξ`, and every operator below is tangent
to the spheres `|ξ| = r`, so it restricts to `SM`.

* `geoX μ u = e^{-μ} (ξ·∂ₓu + (|ξ|²∇μ − ⟨ξ,∇μ⟩ξ)·∂_ξ u)`: the geodesic vector field `X`.
  `geoX_eq_conformalSpray_pushforward`: `X` is the pushforward of the shared geodesic spray
  `conformalSpray` (AH66G, #1005, copied verbatim) under `sphereLift (x, θ) = (x, e^{-μ}θ)`,
  at every point (on the shell `|θ| = 1` this is the unit-speed geodesic flow).
* `vgrad u = |ξ|²∂_ξu − ⟨ξ,∂_ξu⟩ξ` (vertical gradient `∇ᵥ`, scaled by `|ξ|`),
  `hgrad μ u = e^{-μ}(M(ξ)∂ₓu − ⟨ξ,∇μ⟩ vgrad u)` (horizontal gradient `∇ₕ`),
  `covX μ Y = X Y + e^{-μ}⟨Y,∇μ⟩ξ` (Levi-Civita derivative along the flow on `{v}^⊥`),
  `curvForm μ x ξ Y` (the term `⟨R(Y,v)v, Y⟩` for `g = e^{2μ}δ`, from the
  Kulkarni–Nomizu formula `K(a,b) = −e^{-2μ}(T(a,a)+T(b,b))`, `T = D²μ − dμ⊗dμ + ½|dμ|²δ`),
  `divV`, `divH` (the formal adjoints, with the Liouville weight `e^{3μ}`).

## Proved (standard axioms only)
* `comm_vgrad_geoX`: `∇ᵥ X u − 𝐗 ∇ᵥ u = ∇ₕ u` (PSU Lemma 2.1, first formula).
* `comm_divV_divH`: `divᵥ ∇ₕ u − divₕ ∇ᵥ u = −2 |ξ|² X u` (PSU Lemma 2.1, third formula,
  `n − 1 = 2`, sign from the adjoint convention used here).
* `sum_xi_vgrad`, `sum_xi_hgrad`: `∇ᵥ u, ∇ₕ u ⊥ ξ`.
* `geoX_eq_conformalSpray_pushforward`.
* `comm_covX_hgrad`: `⟨𝐗 ∇ₕ u − ∇ₕ X u, ∇ᵥ u⟩ = curvForm (∇ᵥ u)` (PSU Lemma 2.1, second).

## NOT YET DONE (PARTIAL; plan in the AH84 handoff)
* pointwise Pestov identity (assembly of the three commutators and Leibniz rules for
  `divV`, `divH`), checked symbolically with sympy, not yet in Lean;
* integrated Pestov identity, `SM` form via polar coordinates, boundary form (PSU Remark 2.3);
* `curvForm` is defined by formula; a bridge to a coordinate Riemann tensor is not attacked;
* solenoidal injectivity for symmetric 2-tensors under `K ≤ 0` on simple domains: not attacked.
  (For general simple metrics in dimension `≥ 3` this is open; PSU 2015, open questions.)
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

noncomputable section

abbrev Ed (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)
abbrev Phase (d : ℕ) : Type := Ed d × Ed d

def ex (i : Fin 3) : Phase 3 := (EuclideanSpace.single i 1, 0)
def eξ (i : Fin 3) : Phase 3 := (0, EuclideanSpace.single i 1)
def dd (e : Phase 3) (f : Phase 3 → ℝ) (q : Phase 3) : ℝ := fderiv ℝ f q e
def dμ (μ : Ed 3 → ℝ) (i : Fin 3) (x : Ed 3) : ℝ := fderiv ℝ μ x (EuclideanSpace.single i 1)

@[fun_prop] lemma differentiableAt_snd_apply (i : Fin 3) (q : Phase 3) :
    DifferentiableAt ℝ (fun p : Phase 3 => p.2 i) q :=
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Ed 3) (Ed 3))).differentiableAt
@[fun_prop] lemma differentiableAt_fst_apply (i : Fin 3) (q : Phase 3) :
    DifferentiableAt ℝ (fun p : Phase 3 => p.1 i) q :=
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3))).differentiableAt

@[simp] lemma fderiv_snd_apply (i : Fin 3) (q e : Phase 3) :
    fderiv ℝ (fun p : Phase 3 => p.2 i) q e = e.2 i := by
  have h : (fun p : Phase 3 => p.2 i) = ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Ed 3) (Ed 3)) : Phase 3 →L[ℝ] ℝ) := rfl
  rw [h, ContinuousLinearMap.fderiv]; rfl

@[simp] lemma fderiv_fst_apply (i : Fin 3) (q e : Phase 3) :
    fderiv ℝ (fun p : Phase 3 => p.1 i) q e = e.1 i := by
  have h : (fun p : Phase 3 => p.1 i) = ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)) : Phase 3 →L[ℝ] ℝ) := rfl
  rw [h, ContinuousLinearMap.fderiv]; rfl


example (q : Phase 3) :
    dd (eξ 1) (fun p => p.2 1 * p.2 1 + p.1 0) q = 2 * q.2 1 := by
  unfold dd
  rw [fderiv_fun_add (by fun_prop) (by fun_prop), fderiv_fun_mul (by fun_prop) (by fun_prop)]
  simp [eξ]; ring

def nsq (ξ : Ed 3) : ℝ := ∑ i, ξ i ^ 2
def dotμ (μ : Ed 3 → ℝ) (x ξ : Ed 3) : ℝ := ∑ i, ξ i * dμ μ i x

def sprayZ (μ : Ed 3 → ℝ) (u : Phase 3 → ℝ) (q : Phase 3) : ℝ :=
  ∑ i, q.2 i * dd (ex i) u q +
    ∑ j, (nsq q.2 * dμ μ j q.1 - dotμ μ q.1 q.2 * q.2 j) * dd (eξ j) u q

def geoX (μ : Ed 3 → ℝ) (u : Phase 3 → ℝ) (q : Phase 3) : ℝ :=
  Real.exp (-μ q.1) * sprayZ μ u q

def vgrad (u : Phase 3 → ℝ) (q : Phase 3) (i : Fin 3) : ℝ :=
  nsq q.2 * dd (eξ i) u q - (∑ j, q.2 j * dd (eξ j) u q) * q.2 i

def hgrad (μ : Ed 3 → ℝ) (u : Phase 3 → ℝ) (q : Phase 3) (i : Fin 3) : ℝ :=
  Real.exp (-μ q.1) * ((nsq q.2 * dd (ex i) u q - (∑ j, q.2 j * dd (ex j) u q) * q.2 i) -
    dotμ μ q.1 q.2 * vgrad u q i)

def covX (μ : Ed 3 → ℝ) (Y : Phase 3 → Fin 3 → ℝ) (q : Phase 3) (i : Fin 3) : ℝ :=
  geoX μ (fun p => Y p i) q + Real.exp (-μ q.1) * (∑ j, Y q j * dμ μ j q.1) * q.2 i

lemma fderiv_dd (e e' : Phase 3) (u : Phase 3 → ℝ) (q : Phase 3) :
    fderiv ℝ (dd e u) q e' = dd e' (dd e u) q := rfl

lemma fderiv_comp_fst_eξ {g : Ed 3 → ℝ} {q : Phase 3} (hg : DifferentiableAt ℝ g q.1) (k : Fin 3) :
    fderiv ℝ (fun p : Phase 3 => g p.1) q (eξ k) = 0 := by
  have : HasFDerivAt (fun p : Phase 3 => g p.1)
      ((fderiv ℝ g q.1).comp (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3))) q :=
    hg.hasFDerivAt.comp q (hasFDerivAt_fst)
  rw [this.fderiv]; simp [eξ]

lemma dd_comm {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (e e' q : Phase 3) :
    dd e (dd e' u) q = dd e' (dd e u) q := by
  have hsym := (hu.contDiffAt (x := q)).isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) q :=
    (hu.fderiv_right (by norm_num)).differentiable one_ne_zero q
  have hcomp : ∀ k : Phase 3, fderiv ℝ (fun y => fderiv ℝ u y k) q =
      (ContinuousLinearMap.apply ℝ ℝ k).comp (fderiv ℝ (fderiv ℝ u) q) := fun k =>
    ((ContinuousLinearMap.apply ℝ ℝ k).hasFDerivAt.comp q hdiff.hasFDerivAt).fderiv
  unfold dd
  rw [hcomp e', hcomp e]
  exact hsym.eq e e'


lemma fderiv_comp_fst {g : Ed 3 → ℝ} {q : Phase 3} (hg : DifferentiableAt ℝ g q.1) (e : Phase 3) :
    fderiv ℝ (fun p : Phase 3 => g p.1) q e = fderiv ℝ g q.1 e.1 := by
  have : HasFDerivAt (fun p : Phase 3 => g p.1)
      ((fderiv ℝ g q.1).comp (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3))) q :=
    hg.hasFDerivAt.comp q (hasFDerivAt_fst)
  rw [this.fderiv]; simp

lemma dd_sprayZ {μ : Ed 3 → ℝ} (hdμ : ∀ j, Differentiable ℝ (dμ μ j))
    {u : Phase 3 → ℝ} (hu : ∀ e, Differentiable ℝ (dd e u)) (e q : Phase 3) :
    dd e (sprayZ μ u) q =
      ∑ i, (e.2 i * dd (ex i) u q + q.2 i * dd e (dd (ex i) u) q) +
      ∑ j, (((∑ i, 2 * q.2 i * e.2 i) * dμ μ j q.1 + nsq q.2 * fderiv ℝ (dμ μ j) q.1 e.1 -
            (∑ i, (e.2 i * dμ μ i q.1 + q.2 i * fderiv ℝ (dμ μ i) q.1 e.1)) * q.2 j -
            dotμ μ q.1 q.2 * e.2 j) * dd (eξ j) u q +
          (nsq q.2 * dμ μ j q.1 - dotμ μ q.1 q.2 * q.2 j) * dd e (dd (eξ j) u) q) := by
  have hd : ∀ j, ∀ p : Phase 3, DifferentiableAt ℝ (fun p : Phase 3 => dμ μ j p.1) p :=
    fun j p => ((hdμ j) p.1).comp p differentiableAt_fst
  have hu' : ∀ e, ∀ p, DifferentiableAt ℝ (fun p => dd e u p) p := fun e p => (hu e) p
  change fderiv ℝ (sprayZ μ u) q e = _
  unfold sprayZ nsq dotμ
  simp only [Fin.sum_univ_three]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_pow, add_apply, sub_apply,
    smul_apply, smul_eq_mul, fderiv_snd_apply,
    fderiv_comp_fst ((hdμ _) _)]
  simp only [fderiv_dd]
  ring

lemma differentiable_sprayZ {μ : Ed 3 → ℝ} (hdμ : ∀ j, Differentiable ℝ (dμ μ j))
    {u : Phase 3 → ℝ} (hu : ∀ e, Differentiable ℝ (dd e u)) :
    Differentiable ℝ (sprayZ μ u) := by
  have hd : ∀ j, Differentiable ℝ (fun p : Phase 3 => dμ μ j p.1) :=
    fun j => (hdμ j).comp differentiable_fst
  have hu' : ∀ e, Differentiable ℝ (fun p => dd e u p) := hu
  intro p
  unfold sprayZ nsq dotμ
  simp only [Fin.sum_univ_three]
  fun_prop

lemma dd_geoX {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ) (hdμ : ∀ j, Differentiable ℝ (dμ μ j))
    {u : Phase 3 → ℝ} (hu : ∀ e, Differentiable ℝ (dd e u)) (e q : Phase 3) :
    dd e (geoX μ u) q = -(fderiv ℝ μ q.1 e.1) * geoX μ u q +
      Real.exp (-μ q.1) * dd e (sprayZ μ u) q := by
  have hs := differentiable_sprayZ hdμ hu
  have hm : Differentiable ℝ (fun p : Phase 3 => μ p.1) := hμ.comp differentiable_fst
  change fderiv ℝ (fun p => Real.exp (-μ p.1) * sprayZ μ u p) q e = _
  rw [fderiv_fun_mul (by fun_prop) (hs q)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [show fderiv ℝ (fun p : Phase 3 => Real.exp (-μ p.1)) q e =
      Real.exp (-μ q.1) * (-(fderiv ℝ μ q.1 e.1)) by
    rw [fderiv_exp (by fun_prop)]
    simp only [smul_apply, smul_eq_mul]
    simp only [fderiv_fun_neg, neg_apply, fderiv_comp_fst (hμ _)]]
  unfold geoX dd; ring

lemma dd_vgrad {u : Phase 3 → ℝ} (hu : ∀ e, Differentiable ℝ (dd e u)) (i : Fin 3)
    (e q : Phase 3) :
    dd e (fun p => vgrad u p i) q =
      (∑ j, 2 * q.2 j * e.2 j) * dd (eξ i) u q + nsq q.2 * dd e (dd (eξ i) u) q -
        ((∑ j, (e.2 j * dd (eξ j) u q + q.2 j * dd e (dd (eξ j) u) q)) * q.2 i +
          (∑ j, q.2 j * dd (eξ j) u q) * e.2 i) := by
  have hu' : ∀ e, ∀ p, DifferentiableAt ℝ (fun p => dd e u p) p := fun e p => (hu e) p
  change fderiv ℝ (fun p => vgrad u p i) q e = _
  unfold vgrad nsq
  simp only [Fin.sum_univ_three]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_pow, add_apply, sub_apply,
    smul_apply, smul_eq_mul, fderiv_snd_apply]
  simp only [fderiv_dd]
  ring

@[simp] lemma ex_fst (i : Fin 3) : (ex i).1 = EuclideanSpace.single i 1 := rfl
@[simp] lemma ex_snd (i : Fin 3) : (ex i).2 = 0 := rfl
@[simp] lemma eξ_fst (i : Fin 3) : (eξ i).1 = 0 := rfl
@[simp] lemma eξ_snd (i : Fin 3) : (eξ i).2 = EuclideanSpace.single i 1 := rfl

theorem comm_vgrad_geoX {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ)
    (hdμ : ∀ j, Differentiable ℝ (dμ μ j))
    {u : Phase 3 → ℝ} (hu : ContDiff ℝ 2 u) (q : Phase 3) (i : Fin 3) :
    vgrad (geoX μ u) q i - covX μ (vgrad u) q i = hgrad μ u q i := by
  have hdu : ∀ e, Differentiable ℝ (dd e u) := fun e =>
    ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hX : ∀ k, dd (eξ k) (geoX μ u) q = _ := fun k => dd_geoX hμ hdμ hdu (eξ k) q
  have hV : ∀ k j, dd (ex k) (fun p => vgrad u p j) q = _ := fun k j => dd_vgrad hdu j (ex k) q
  have hV' : ∀ k j, dd (eξ k) (fun p => vgrad u p j) q = _ := fun k j => dd_vgrad hdu j (eξ k) q
  have hS : ∀ k, dd (eξ k) (sprayZ μ u) q = _ := fun k => dd_sprayZ hdμ hdu (eξ k) q
  have c1 : ∀ a b, dd (ex a) (dd (eξ b) u) q = dd (eξ b) (dd (ex a) u) q :=
    fun a b => dd_comm hu _ _ q
  have c2 : ∀ a b, dd (eξ a) (dd (eξ b) u) q = dd (eξ b) (dd (eξ a) u) q :=
    fun a b => dd_comm hu _ _ q
  rw [vgrad]
  simp only [hX]
  simp only [hS]
  simp only [covX, geoX, sprayZ]
  simp only [hV, hV']
  fin_cases i <;>
  · simp only [hgrad, vgrad, nsq, dotμ, Fin.sum_univ_three, ex_snd, eξ_fst, eξ_snd,
      map_zero, PiLp.zero_apply, EuclideanSpace.single,
      Fin.isValue, Fin.reduceFinMk]
    simp only [c1, c2 1 0, c2 2 0, c2 2 1]
    simp
    ring

/-- verbatim copy of `ConformalGeodesicFlow3D.conformalSpray` (#1005). -/
def conformalSpray {d : ℕ} (μ : Ed d → ℝ) (q : Phase d) : Phase d :=
  (q.2, (-2 * fderiv ℝ μ q.1 q.2) • q.2 + (‖q.2‖ ^ 2) • gradient μ q.1)

def sphereLift (μ : Ed 3 → ℝ) (q : Phase 3) : Phase 3 := (q.1, Real.exp (-μ q.1) • q.2)

lemma fderiv_apply_eq_sum_dμ (μ : Ed 3 → ℝ) (x v : Ed 3) :
    fderiv ℝ μ x v = ∑ i, v i * dμ μ i x := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp [map_sum, dμ]

lemma gradient_apply_eq_dμ (μ : Ed 3 → ℝ) (x : Ed 3) (i : Fin 3) :
    gradient μ x i = dμ μ i x := by
  have h : inner ℝ (gradient μ x) (EuclideanSpace.single i (1 : ℝ)) = fderiv ℝ μ x
      (EuclideanSpace.single i 1) := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  rw [EuclideanSpace.inner_single_right] at h
  simpa [dμ] using h

lemma sprayZ_eq_fderiv (μ : Ed 3 → ℝ) (u : Phase 3 → ℝ) (q : Phase 3) :
    sprayZ μ u q = fderiv ℝ u q
      (∑ i, q.2 i • ex i + ∑ j, (nsq q.2 * dμ μ j q.1 - dotμ μ q.1 q.2 * q.2 j) • eξ j) := by
  simp [sprayZ, dd, map_add, map_sum, map_smul]

lemma fderiv_comp_sphereLift {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ) {U : Phase 3 → ℝ}
    (hU : Differentiable ℝ U) (q e : Phase 3) :
    fderiv ℝ (fun p => U (sphereLift μ p)) q e = fderiv ℝ U (sphereLift μ q)
      (e.1, Real.exp (-μ q.1) • e.2 - (Real.exp (-μ q.1) * fderiv ℝ μ q.1 e.1) • q.2) := by
  have hf : HasFDerivAt (fun p : Phase 3 => Real.exp (-μ p.1))
      (Real.exp (-μ q.1) • (-(fderiv ℝ μ q.1).comp (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)))) q :=
    (((hμ q.1).hasFDerivAt.comp q hasFDerivAt_fst).neg).exp
  have hL : HasFDerivAt (sphereLift μ) ((ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)).prod
      ((Real.exp (-μ q.1)) • (ContinuousLinearMap.snd ℝ (Ed 3) (Ed 3)) +
        ((Real.exp (-μ q.1) • (-(fderiv ℝ μ q.1).comp
          (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)))).smulRight q.2))) q :=
    hasFDerivAt_fst.prodMk (hf.smul hasFDerivAt_snd)
  rw [show (fun p => U (sphereLift μ p)) = U ∘ sphereLift μ from rfl,
    ((hU _).hasFDerivAt.comp q hL).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', add_apply, smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
    neg_apply, smul_eq_mul]
  congr 2
  rw [sub_eq_add_neg, ← neg_smul]; ring_nf

theorem geoX_eq_conformalSpray_pushforward {μ : Ed 3 → ℝ} (hμ : Differentiable ℝ μ)
    {U : Phase 3 → ℝ} (hU : Differentiable ℝ U) (q : Phase 3) :
    geoX μ (fun p => U (sphereLift μ p)) q =
      fderiv ℝ U (sphereLift μ q) (conformalSpray μ (sphereLift μ q)) := by
  rw [geoX, sprayZ_eq_fderiv, fderiv_comp_sphereLift hμ hU, ← smul_eq_mul, ← map_smul]
  congr 1
  have hn : ‖Real.exp (-μ q.1) • q.2‖ ^ 2 = Real.exp (-μ q.1) ^ 2 * nsq q.2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [nsq, Fin.sum_univ_three, mul_pow]; ring
  simp only [conformalSpray, sphereLift, hn, fderiv_apply_eq_sum_dμ]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [Fin.sum_univ_three, ex, eξ, gradient_apply_eq_dμ, nsq, dotμ]
  all_goals ring


def d2μ (μ : Ed 3 → ℝ) (i j : Fin 3) (x : Ed 3) : ℝ :=
  fderiv ℝ (dμ μ j) x (EuclideanSpace.single i 1)

/-- `curvForm μ x ξ Y = K(ξ,Y)·(|ξ|²|Y|² - ⟨ξ,Y⟩²)` for Euclidean-orthogonal `ξ, Y`. -/
def curvForm (μ : Ed 3 → ℝ) (x ξ : Ed 3) (Y : Fin 3 → ℝ) : ℝ :=
  -(Real.exp (-μ x)) ^ 2 *
    ((∑ i, Y i ^ 2) * ((∑ i, ∑ j, ξ i * ξ j * d2μ μ i j x) - dotμ μ x ξ ^ 2) +
      nsq ξ * ((∑ i, ∑ j, Y i * Y j * d2μ μ i j x) - (∑ i, Y i * dμ μ i x) ^ 2) +
      nsq ξ * (∑ i, Y i ^ 2) * (∑ i, dμ μ i x ^ 2))

/-- `M(ξ) Y = |ξ|² Y - ⟨ξ, Y⟩ ξ`. -/
def projM (ξ : Ed 3) (Y : Fin 3 → ℝ) (k : Fin 3) : ℝ := nsq ξ * Y k - (∑ j, ξ j * Y j) * ξ k


/-- Vertical divergence `div_v Y = ∑ₖ ∂_{ξₖ} (M(ξ) Y)ₖ` on the cone. -/
def divV (Y : Phase 3 → Fin 3 → ℝ) (q : Phase 3) : ℝ :=
  ∑ k, dd (eξ k) (fun p => projM p.2 (Y p) k) q

/-- Horizontal divergence, Liouville-weighted (the `3 ∂ₖμ` term is `e^{-3μ} ∂ₖ e^{3μ}`). -/
def divH (μ : Ed 3 → ℝ) (Y : Phase 3 → Fin 3 → ℝ) (q : Phase 3) : ℝ :=
  ∑ k, (dd (ex k) (fun p => Real.exp (-μ p.1) * projM p.2 (Y p) k) q +
      3 * dμ μ k q.1 * (Real.exp (-μ q.1) * projM q.2 (Y q) k)) -
    ∑ k, dd (eξ k) (fun p => Real.exp (-μ p.1) * dotμ μ p.1 p.2 * projM p.2 (Y p) k) q

section Pestov
variable {μ : Ed 3 → ℝ} {u : Phase 3 → ℝ}

lemma sum_xi_vgrad (u : Phase 3 → ℝ) (q : Phase 3) : ∑ i, q.2 i * vgrad u q i = 0 := by
  simp only [vgrad, nsq, Fin.sum_univ_three]; ring

lemma sum_xi_hgrad (μ : Ed 3 → ℝ) (u : Phase 3 → ℝ) (q : Phase 3) :
    ∑ i, q.2 i * hgrad μ u q i = 0 := by
  simp only [hgrad, vgrad, nsq, dotμ, Fin.sum_univ_three]; ring

set_option maxHeartbeats 8000000 in
-- the polynomial identity after unfolding has several hundred monomials for `ring`
theorem comm_divV_divH (hμ : ContDiff ℝ 2 μ) (hu : ContDiff ℝ 2 u) (q : Phase 3) :
    divV (hgrad μ u) q - divH μ (vgrad u) q = -2 * nsq q.2 * geoX μ u q := by
  have hdu : ∀ e, Differentiable ℝ (dd e u) := fun e =>
    ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hdu' : ∀ e, Differentiable ℝ (fun p => dd e u p) := hdu
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have hdμ : ∀ j, Differentiable ℝ (dμ μ j) := fun j =>
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
      (hμ.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hm : Differentiable ℝ (fun p : Phase 3 => μ p.1) := hμ1.comp differentiable_fst
  have hd : ∀ j, Differentiable ℝ (fun p : Phase 3 => dμ μ j p.1) :=
    fun j => (hdμ j).comp differentiable_fst
  have c1 : ∀ a b, dd (ex a) (dd (eξ b) u) q = dd (eξ b) (dd (ex a) u) q :=
    fun a b => dd_comm hu _ _ q
  have c2 : ∀ a b, dd (eξ a) (dd (eξ b) u) q = dd (eξ b) (dd (eξ a) u) q :=
    fun a b => dd_comm hu _ _ q
  have hfd2 : ∀ (a b : Phase 3), fderiv ℝ (fun p => dd a u p) q b = dd b (dd a u) q :=
    fun _ _ => rfl
  have hμ2 : ∀ (i j : Fin 3), fderiv ℝ (dμ μ j) q.1 (EuclideanSpace.single i 1) = d2μ μ i j q.1 :=
    fun _ _ => rfl
  have hμd : fderiv ℝ (fun p : Phase 3 => μ p.1) q = (fderiv ℝ μ q.1).comp
      (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)) :=
    ((hμ1 q.1).hasFDerivAt.comp q hasFDerivAt_fst).fderiv
  have hμe : ∀ i, fderiv ℝ μ q.1 (EuclideanSpace.single i 1) = dμ μ i q.1 := fun _ => rfl
  have hfold : ∀ (e : Phase 3) (p : Phase 3), fderiv ℝ u p e = dd e u p := fun _ _ => rfl
  unfold divV divH hgrad vgrad projM geoX sprayZ nsq dotμ
  simp only [dd, Fin.sum_univ_three]
  simp only [hfold]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_pow, fderiv_fun_neg, add_apply, sub_apply,
    smul_apply, neg_apply, smul_eq_mul,
    fderiv_snd_apply, fderiv_comp_fst ((hdμ _) _), fderiv_exp,
    smul_apply]
  simp only [hfd2, ex_fst, ex_snd, eξ_fst, eξ_snd, map_zero, hμd,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst', hμe,
    PiLp.zero_apply, EuclideanSpace.single, Fin.isValue]
  simp only [c1, c2 1 0, c2 2 0, c2 2 1]
  simp only [PiLp.single_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    mul_one, mul_zero, add_zero, zero_add]
  ring

lemma d2μ_comm (hμ : ContDiff ℝ 2 μ) (i j : Fin 3) (x : Ed 3) : d2μ μ i j x = d2μ μ j i x := by
  have hsym := (hμ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ μ) x :=
    (hμ.fderiv_right (by norm_num)).differentiable one_ne_zero x
  have hcomp : ∀ k : Ed 3, fderiv ℝ (fun y => fderiv ℝ μ y k) x =
      (ContinuousLinearMap.apply ℝ ℝ k).comp (fderiv ℝ (fderiv ℝ μ) x) := fun k =>
    ((ContinuousLinearMap.apply ℝ ℝ k).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  unfold d2μ dμ
  rw [hcomp, hcomp]
  exact hsym.eq _ _

set_option maxHeartbeats 8000000 in
-- the polynomial identity after unfolding has several hundred monomials for `ring`
theorem comm_covX_hgrad (hμ : ContDiff ℝ 2 μ) (hu : ContDiff ℝ 2 u) (q : Phase 3) :
    ∑ i, (covX μ (hgrad μ u) q i - hgrad μ (geoX μ u) q i) * vgrad u q i =
      curvForm μ q.1 q.2 (vgrad u q) := by
  have hdu : ∀ e, Differentiable ℝ (dd e u) := fun e =>
    ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hdu' : ∀ e, Differentiable ℝ (fun p => dd e u p) := hdu
  have hμ1 : Differentiable ℝ μ := hμ.differentiable (by norm_num)
  have hdμ : ∀ j, Differentiable ℝ (dμ μ j) := fun j =>
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
      (hμ.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hm : Differentiable ℝ (fun p : Phase 3 => μ p.1) := hμ1.comp differentiable_fst
  have hd : ∀ j, Differentiable ℝ (fun p : Phase 3 => dμ μ j p.1) :=
    fun j => (hdμ j).comp differentiable_fst
  have c1 : ∀ a b, dd (ex a) (dd (eξ b) u) q = dd (eξ b) (dd (ex a) u) q :=
    fun a b => dd_comm hu _ _ q
  have c2 : ∀ a b, dd (eξ a) (dd (eξ b) u) q = dd (eξ b) (dd (eξ a) u) q :=
    fun a b => dd_comm hu _ _ q
  have hfd2 : ∀ (a b : Phase 3), fderiv ℝ (fun p => dd a u p) q b = dd b (dd a u) q :=
    fun _ _ => rfl
  have hμ2 : ∀ (i j : Fin 3), fderiv ℝ (dμ μ j) q.1 (EuclideanSpace.single i 1) = d2μ μ i j q.1 :=
    fun _ _ => rfl
  have hμd : fderiv ℝ (fun p : Phase 3 => μ p.1) q = (fderiv ℝ μ q.1).comp
      (ContinuousLinearMap.fst ℝ (Ed 3) (Ed 3)) :=
    ((hμ1 q.1).hasFDerivAt.comp q hasFDerivAt_fst).fderiv
  have hμe : ∀ i, fderiv ℝ μ q.1 (EuclideanSpace.single i 1) = dμ μ i q.1 := fun _ => rfl
  have hfold : ∀ (e : Phase 3) (p : Phase 3), fderiv ℝ u p e = dd e u p := fun _ _ => rfl
  have c3 : ∀ a b, dd (ex a) (dd (ex b) u) q = dd (ex b) (dd (ex a) u) q :=
    fun a b => dd_comm hu _ _ q
  have c4 : ∀ a b, d2μ μ a b q.1 = d2μ μ b a q.1 := fun a b => d2μ_comm hμ a b q.1
  unfold covX hgrad geoX sprayZ vgrad curvForm nsq dotμ
  simp only [dd, Fin.sum_univ_three]
  simp only [hfold]
  simp (disch := fun_prop) only [fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_pow, fderiv_fun_neg, add_apply, sub_apply,
    smul_apply, neg_apply, smul_eq_mul,
    fderiv_snd_apply, fderiv_comp_fst ((hdμ _) _), fderiv_exp,
    smul_apply]
  simp only [hfd2, ex_fst, ex_snd, eξ_fst, eξ_snd, map_zero, hμd,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst', hμe, hμ2,
    PiLp.zero_apply, EuclideanSpace.single, Fin.isValue]
  simp only [c1, c2 1 0, c2 2 0, c2 2 1, c3 1 0, c3 2 0, c3 2 1, c4 1 0, c4 2 0, c4 2 1]
  simp only [PiLp.single_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    mul_one, mul_zero, add_zero, zero_add]
  ring

end Pestov

end

end MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D
