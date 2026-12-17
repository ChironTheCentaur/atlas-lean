/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Subspace MUSIC for point scatterers on a finite array

MUSIC (MUltiple SIgnal Classification) images `M` point scatterers `z₁, …, z_M` from the
Born multistatic response matrix `K = G diag(τ) Gᵀ` of an `N`-element array, where the columns of
`G` are the steering vectors `g(z_m) ∈ ℂᴺ`. The test is: `z` is a scatterer iff the projection of
`g(z)` onto the noise subspace `(Range K)ᗮ = ker K*` vanishes.

The full-aperture (`S²`) range test for point scatterers is the point-scatterer instance of the
factorization method (draft PR #643, `pointScatterer_range_test`), and the Born MSR factorization
`K = G diag(τ) Gᵀ` for aligned arrays is draft PR #577; neither is on `main`, so nothing here
imports them, and neither is re-proved. Prony root-finding on the same Hankel data is #609. This
module adds the *finite-array* MUSIC statement, its sharpness, a concrete 3D array where the
independence hypothesis is proved, and a direct noise-subspace perturbation bound.

## Main definitions

* `tpair u v = ∑ i, u i * v i`: the unconjugated (reciprocity) pairing on `ℂᴺ`.
* `msrOp g zs τ`: the Born MSR operator `v ↦ ∑ m, τ_m (g(z_m)ᵀ v) g(z_m)`, i.e. `G diag(τ) Gᵀ`.
* `noiseProj g zs τ`: orthogonal projection onto the noise subspace `(Range K)ᗮ`.
* `SteeringIndep g n`: any `n` steering vectors at distinct points are independent.
* `vdm N ζ = (ζⁿ)_{n<N}`: Vandermonde steering vector.
* `phaseSteer N κ d z = vdm N (exp(-i κ ⟪d, z⟫))`: steering vector of stepped-frequency
  backscatter along a fixed view `d`; its MSR operator is the Hankel matrix of the data
  `u(n) = ∑ τ_m e^{-i n κ ⟪d, z_m⟫}` (`msrOp_phaseSteer_entry`).

## Main theorems

* `msrOp_entry`: `K_{ij} = ∑_m τ_m g_i(z_m) g_j(z_m)`, so `K = G diag(τ) Gᵀ`.
* `range_msrOp`: `Range K = span{g(z_m)}` when the `g(z_m)` are independent and all `τ_m ≠ 0`.
* `noiseSubspace_eq_ker_adjoint`: `(Range K)ᗮ = ker K*`.
* `music_iff`: if any `M + 1` steering vectors at distinct points are independent, then
  `noiseProj (g z) = 0 ↔ z ∈ {z_m}`; `music_card_le` shows this forces `N ≥ M + 1`, and
  `noiseProj_eq_zero_of_card_eq` shows `N = M` makes every point pass (sharpness).
* `vdm_linearIndepOn`: any `≤ N` distinct nodes give independent Vandermonde vectors.
* `phaseSteer_music_iff`: the concrete 3D array: on the unambiguous slab
  `0 ≤ κ⟪d,z⟫ < 2π`, with `N ≥ M + 1`, the noise projection vanishes iff `⟪d,z⟫ = ⟪d,z_m⟫`
  for some `m`; `phaseSteer_add_orthogonal` and `phaseSteer_add_alias` prove that cross-range
  shifts and `2π/κ` range shifts are invisible, so this is the exact identifiable set.
* `exists_music_gap`: there is `σ > 0` with `σ ‖P_S v‖ ≤ ‖K* v‖` (no hypothesis).
* `norm_proj_le_of_mem_range`, `norm_noiseProj_sub_le_proj`, `music_threshold_separates`:
  direct perturbation bound for noisy data `K' = K + E`, `‖E v‖ ≤ ε ‖v‖`, with any computed
  noise space `W` on which `‖K'* w‖ ≤ η ‖w‖` and signal space `Wᗮ ⊆ K'(ρ-bounded)`: at a
  scatterer `‖P_W g‖ ≤ (η + ε)/σ ‖g‖`; at any point `‖P_W g‖ ≥ ‖P_N g‖ - (ε/ρ) ‖g‖`.
* `exists_noise_ratio_pos`: on a finite grid of non-scatterers the exact ratio `γ` is positive.
* `music_witness_3D`: two scatterers at `0` and `e₀`, `N = 3`, `κ = 1`, `d = e₀`: `e₁` (a
  cross-range shadow of `0`) passes, `2 e₀` fails.

## NOT ATTACKED

* Davis–Kahan `sin θ` bounds deriving `η`, `ρ` from the singular-value gap of `K'` (the
  perturbation theorems take the computed subspaces' defining inequalities as hypotheses).
* Foldy–Lax multiple scattering (`K` here is the Born MSR matrix).
* Independence of genuine 3D Green's-function steering vectors for a finite array (it can fail:
  `phaseSteer_add_orthogonal`); the abstract theorem takes it as a hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D

open Complex
open scoped InnerProductSpace

/-- Array data space `ℂᴺ` with its Hilbert structure. -/
abbrev ArrayVec (N : ℕ) := EuclideanSpace ℂ (Fin N)

/-! ### Section 1: the Born MSR operator `G diag(τ) Gᵀ` -/

section MSR

variable {N M : ℕ} {P : Type*}

/-- Unconjugated (reciprocity) pairing `uᵀ v = ∑ i, u i * v i`. -/
noncomputable def tpair (u v : ArrayVec N) : ℂ := ∑ i, u i * v i

/-- The pairing `uᵀ ·` as a linear functional. -/
noncomputable def tpairL (u : ArrayVec N) : ArrayVec N →ₗ[ℂ] ℂ where
  toFun v := tpair u v
  map_add' v w := by simp [tpair, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [tpair, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, PiLp.smul_apply]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Born multistatic response operator `K = G diag(τ) Gᵀ`, `K v = ∑ m, τ_m (g(z_m)ᵀ v) g(z_m)`. -/
noncomputable def msrOp (g : P → ArrayVec N) (zs : Fin M → P) (τ : Fin M → ℂ) :
    ArrayVec N →ₗ[ℂ] ArrayVec N :=
  ∑ m, τ m • (tpairL (g (zs m))).smulRight (g (zs m))

theorem msrOp_apply (g : P → ArrayVec N) (zs : Fin M → P) (τ : Fin M → ℂ) (v : ArrayVec N) :
    msrOp g zs τ v = ∑ m, (τ m * tpair (g (zs m)) v) • g (zs m) := by
  simp [msrOp, tpairL, smul_smul]

/-- Matrix entries: `K_{ij} = ∑_m τ_m g_i(z_m) g_j(z_m)`, i.e. `K = G diag(τ) Gᵀ`. -/
theorem msrOp_entry (g : P → ArrayVec N) (zs : Fin M → P) (τ : Fin M → ℂ) (i j : Fin N) :
    msrOp g zs τ (EuclideanSpace.single j 1) i = ∑ m, τ m * g (zs m) i * g (zs m) j := by
  rw [msrOp_apply]
  simp only [tpair, EuclideanSpace.single, PiLp.single_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- `K` is complex symmetric (reciprocity): `uᵀ K v = vᵀ K u`. -/
theorem tpair_msrOp_symm (g : P → ArrayVec N) (zs : Fin M → P) (τ : Fin M → ℂ)
    (u v : ArrayVec N) : tpair u (msrOp g zs τ v) = tpair v (msrOp g zs τ u) := by
  have tcomm : ∀ a b : ArrayVec N, tpair a b = tpair b a := fun a b => by
    simp only [tpair, mul_comm]
  have key : ∀ w x : ArrayVec N, tpair w (msrOp g zs τ x) =
      ∑ m, τ m * tpair (g (zs m)) x * tpair (g (zs m)) w := by
    intro w x
    rw [msrOp_apply]
    change tpairL w _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_eq_mul]
    change _ * tpair w _ = _
    rw [tcomm w]
  rw [key, key]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- `Gᵀ : ℂᴺ → ℂᴹ` is onto when the columns `g(z_m)` are independent. -/
theorem exists_tpair_eq (g : P → ArrayVec N) (zs : Fin M → P)
    (hli : LinearIndependent ℂ (g ∘ zs)) (c : Fin M → ℂ) :
    ∃ v : ArrayVec N, ∀ m, tpair (g (zs m)) v = c m := by
  classical
  set G : Matrix (Fin N) (Fin M) ℂ := Matrix.of fun i m => g (zs m) i with hG
  have hcol : LinearIndependent ℂ G.col := by
    have := hli.map' (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap
      (LinearEquiv.ker _)
    convert this using 1
    funext m i
    rfl
  have hrank : G.rank = M := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcol, Fintype.card_fin]
  have hrankT : G.transpose.rank = M := by rw [Matrix.rank_transpose, hrank]
  have htop : LinearMap.range G.transpose.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrankT
  obtain ⟨x, hx⟩ : c ∈ LinearMap.range G.transpose.mulVecLin := htop ▸ Submodule.mem_top
  refine ⟨WithLp.toLp 2 x, fun m => ?_⟩
  have := congrFun hx m
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    hG, Matrix.of_apply] at this
  simpa [tpair] using this

/-- `Range K = span{g(z_m)}` for independent steering vectors and nonzero strengths. -/
theorem range_msrOp (g : P → ArrayVec N) (zs : Fin M → P) (τ : Fin M → ℂ)
    (hli : LinearIndependent ℂ (g ∘ zs)) (hτ : ∀ m, τ m ≠ 0) :
    LinearMap.range (msrOp g zs τ) = Submodule.span ℂ (Set.range (g ∘ zs)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [msrOp_apply]
    exact Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨m₀, rfl⟩
    obtain ⟨v, hv⟩ := exists_tpair_eq g zs hli (Pi.single m₀ (τ m₀)⁻¹)
    refine ⟨v, ?_⟩
    rw [msrOp_apply, Finset.sum_eq_single m₀]
    · simp [hv, hτ m₀]
    · intro m _ hm
      simp [hv, hm]
    · simp

end MSR

/-! ### Section 2: the noise subspace and the exact MUSIC criterion -/

section MUSIC

variable {N M : ℕ} {P : Type*}

/-- Orthogonal projection onto the MUSIC noise subspace `(Range K)ᗮ`. -/
noncomputable def noiseProj (g : P → ArrayVec N) (zs : Fin M → P) (τ : Fin M → ℂ) :
    ArrayVec N →L[ℂ] ArrayVec N :=
  (LinearMap.range (msrOp g zs τ))ᗮ.starProjection

/-- The noise subspace is the kernel of `K*` (zero left-singular space). -/
theorem noiseSubspace_eq_ker_adjoint (K : ArrayVec N →ₗ[ℂ] ArrayVec N) :
    (LinearMap.range K)ᗮ = LinearMap.ker (LinearMap.adjoint K) :=
  LinearMap.orthogonal_range K

/-- Noise projection vanishes iff the vector lies in `Range K`. -/
theorem noiseProj_eq_zero_iff (g : P → ArrayVec N) (zs : Fin M → P) (τ : Fin M → ℂ)
    (u : ArrayVec N) : noiseProj g zs τ u = 0 ↔ u ∈ LinearMap.range (msrOp g zs τ) := by
  rw [noiseProj, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]

/-- `(M+1)`-wise independence of steering vectors at distinct points. -/
def SteeringIndep (g : P → ArrayVec N) (n : ℕ) : Prop :=
  ∀ s : Finset P, s.card ≤ n → LinearIndepOn ℂ g (s : Set P)

theorem SteeringIndep.linIndep_comp {g : P → ArrayVec N} (hind : SteeringIndep g (M + 1))
    {zs : Fin M → P} (hzs : Function.Injective zs) : LinearIndependent ℂ (g ∘ zs) := by
  classical
  have h := hind (Finset.univ.image zs)
    ((Finset.card_image_le).trans (by simp))
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at h
  exact (linearIndepOn_range_iff hzs g).1 h

/-- **Finite-array MUSIC.** With `(M+1)`-wise independent steering vectors, injective scatterer
positions and nonzero Born strengths, the noise projection of `g(z)` vanishes iff `z` is a
scatterer. -/
theorem music_iff {g : P → ArrayVec N} (hind : SteeringIndep g (M + 1)) {zs : Fin M → P}
    (hzs : Function.Injective zs) {τ : Fin M → ℂ} (hτ : ∀ m, τ m ≠ 0) (z : P) :
    noiseProj g zs τ (g z) = 0 ↔ z ∈ Set.range zs := by
  classical
  have hli := hind.linIndep_comp hzs
  rw [noiseProj_eq_zero_iff, range_msrOp g zs τ hli hτ]
  constructor
  · intro hz
    by_contra hnot
    have hcard : (insert z (Finset.univ.image zs)).card ≤ M + 1 :=
      (Finset.card_insert_le _ _).trans (by
        have := Finset.card_image_le (s := Finset.univ) (f := zs); simp at this ⊢; omega)
    have h := hind _ hcard
    have hz' : z ∉ (Finset.univ.image zs : Set P) := by simpa using hnot
    rw [Finset.coe_insert, linearIndepOn_insert hz'] at h
    apply h.2
    simpa [Finset.coe_image, Set.image_univ, ← Set.range_comp] using hz
  · rintro ⟨m, rfl⟩
    exact Submodule.subset_span ⟨m, rfl⟩

/-- MUSIC needs `N ≥ M + 1`: if some point is not a scatterer, `M + 1` steering vectors are
independent in `ℂᴺ`. -/
theorem music_card_le {g : P → ArrayVec N} (hind : SteeringIndep g (M + 1)) {zs : Fin M → P}
    (hzs : Function.Injective zs) {z : P} (hz : z ∉ Set.range zs) : M + 1 ≤ N := by
  classical
  set s := insert z (Finset.univ.image zs)
  have hs : s.card = M + 1 := by
    rw [Finset.card_insert_of_notMem (by simpa using hz), Finset.card_image_of_injective _ hzs]
    simp
  have h := hind s hs.le
  have := h.linearIndependent.fintype_card_le_finrank
  simpa [hs, finrank_euclideanSpace] using this

/-- **Sharpness of `N ≥ M + 1`.** With `N = M` independent steering vectors the noise subspace is
trivial and every point passes the MUSIC test. -/
theorem noiseProj_eq_zero_of_card_eq {g : P → ArrayVec N} {zs : Fin M → P} (τ : Fin M → ℂ)
    (hli : LinearIndependent ℂ (g ∘ zs)) (hτ : ∀ m, τ m ≠ 0) (hNM : M = N) (u : ArrayVec N) :
    noiseProj g zs τ u = 0 := by
  rw [noiseProj_eq_zero_iff, range_msrOp g zs τ hli hτ]
  have htop : Submodule.span ℂ (Set.range (g ∘ zs)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hNM, finrank_euclideanSpace])
  rw [htop]
  exact Submodule.mem_top

end MUSIC

/-! ### Section 3: concrete array — Vandermonde / stepped-frequency backscatter -/

section Vandermonde

/-- Vandermonde steering vector `(ζⁿ)_{n<N}`. -/
noncomputable def vdm (N : ℕ) (ζ : ℂ) : ArrayVec N := WithLp.toLp 2 fun n : Fin N => ζ ^ (n : ℕ)

/-- Any at most `N` distinct nodes give linearly independent Vandermonde vectors. -/
theorem vdm_linearIndepOn {N : ℕ} (s : Finset ℂ) (hs : s.card ≤ N) :
    LinearIndepOn ℂ (vdm N) (s : Set ℂ) := by
  classical
  rw [linearIndepOn_finset_iff]
  intro f hf j hj
  have hcomp : ∀ n < N, ∑ i ∈ s, f i * i ^ n = 0 := by
    intro n hn
    have := congrArg (fun v : ArrayVec N => v ⟨n, hn⟩) hf
    simpa [vdm] using this
  set L := Lagrange.basis s id j
  have hdeg : L.natDegree < N := by
    have hpos : 0 < s.card := Finset.card_pos.2 ⟨j, hj⟩
    calc L.natDegree = s.card - 1 := Lagrange.natDegree_basis (v := id) (s := s) (Set.injOn_id _) hj
      _ < N := by omega
  have hev : ∀ i ∈ s, L.eval i = if i = j then 1 else 0 := by
    intro i hi
    split_ifs with h
    · subst h; simpa using Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hi
    · simpa using Lagrange.eval_basis_of_ne (v := id) (s := s) (i := j) (j := i) (Ne.symm h) hi
  calc f j = ∑ i ∈ s, f i * L.eval i := by
        rw [Finset.sum_eq_single j]
        · simp [hev j hj]
        · intro i hi hij; simp [hev i hi, hij]
        · intro h; exact absurd hj h
    _ = ∑ i ∈ s, f i * ∑ n ∈ Finset.range N, L.coeff n * i ^ n := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.eval_eq_sum_range' hdeg]
    _ = ∑ n ∈ Finset.range N, L.coeff n * ∑ i ∈ s, f i * i ^ n := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := Finset.sum_eq_zero fun n hn => by
        rw [hcomp n (Finset.mem_range.1 hn), mul_zero]

theorem vdm_steeringIndep {N n : ℕ} (hn : n ≤ N) : SteeringIndep (vdm N) n :=
  fun s hs => vdm_linearIndepOn s (hs.trans hn)

/-- Range phase node `exp(-i κ ⟪d, z⟫)` of a point `z ∈ ℝ³` along the view `d`. -/
noncomputable def node (κ : ℝ) (d z : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (-((κ * ⟪d, z⟫_ℝ : ℝ) : ℂ) * I)

/-- Stepped-frequency steering vector: Born backscatter at wavenumbers `k_n = n κ / 2` along `d`
carries the phase `e^{-2 i k_n ⟪d, z⟫} = node(z)ⁿ`. -/
noncomputable def phaseSteer (N : ℕ) (κ : ℝ) (d z : EuclideanSpace ℝ (Fin 3)) : ArrayVec N :=
  vdm N (node κ d z)

/-- Stepped-frequency Born backscatter data `u(n) = ∑ τ_m e^{-i n κ ⟪d, z_m⟫}` (the point-scatterer
Born backscatter at `k_n = n κ / 2` with the `k_n² / 4π` prefactor divided out). -/
noncomputable def stepData {M : ℕ} (κ : ℝ) (d : EuclideanSpace ℝ (Fin 3))
    (zs : Fin M → EuclideanSpace ℝ (Fin 3)) (τ : Fin M → ℂ) (n : ℕ) : ℂ :=
  ∑ m, τ m * Complex.exp (-((n * (κ * ⟪d, zs m⟫_ℝ) : ℝ) : ℂ) * I)

theorem node_pow (κ : ℝ) (d z : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    node κ d z ^ n = Complex.exp (-((n * (κ * ⟪d, z⟫_ℝ) : ℝ) : ℂ) * I) := by
  rw [node, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The MSR operator of the stepped-frequency array is the Hankel matrix of the data:
`K_{ij} = u(i + j)`. -/
theorem msrOp_phaseSteer_entry {N M : ℕ} (κ : ℝ) (d : EuclideanSpace ℝ (Fin 3))
    (zs : Fin M → EuclideanSpace ℝ (Fin 3)) (τ : Fin M → ℂ) (i j : Fin N) :
    msrOp (phaseSteer N κ d) zs τ (EuclideanSpace.single j 1) i =
      stepData κ d zs τ ((i : ℕ) + j) := by
  rw [msrOp_entry, stepData]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [phaseSteer, vdm, PiLp.toLp_apply]
  rw [mul_assoc, ← pow_add, node_pow]

/-- Nodes are injective on the unambiguous slab `0 ≤ κ⟪d,z⟫ < 2π`. -/
theorem node_injOn {κ : ℝ} {d z z' : EuclideanSpace ℝ (Fin 3)}
    (hz : 0 ≤ κ * ⟪d, z⟫_ℝ ∧ κ * ⟪d, z⟫_ℝ < 2 * Real.pi)
    (hz' : 0 ≤ κ * ⟪d, z'⟫_ℝ ∧ κ * ⟪d, z'⟫_ℝ < 2 * Real.pi)
    (h : node κ d z = node κ d z') : κ * ⟪d, z⟫_ℝ = κ * ⟪d, z'⟫_ℝ := by
  rw [node, node, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hre := congrArg Complex.im hn
  simp at hre
  have hpi := Real.pi_pos
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hlt
      nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      nlinarith
  rw [hn0] at hn
  have h0 := congrArg Complex.im hn
  simp only [Int.cast_zero, zero_mul, add_zero, neg_mul, Complex.neg_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    neg_inj] at h0
  exact h0

/-- Cross-range blindness: shifting `z` orthogonally to the view does not change the steering
vector. -/
theorem phaseSteer_add_orthogonal (N : ℕ) (κ : ℝ) (d z w : EuclideanSpace ℝ (Fin 3))
    (hw : ⟪d, w⟫_ℝ = 0) : phaseSteer N κ d (z + w) = phaseSteer N κ d z := by
  simp [phaseSteer, node, inner_add_right, hw]

/-- Range aliasing: a shift by `2π / κ` along a unit view is invisible. -/
theorem phaseSteer_add_alias (N : ℕ) {κ : ℝ} (hκ : κ ≠ 0) {d : EuclideanSpace ℝ (Fin 3)}
    (hd : ‖d‖ = 1) (z : EuclideanSpace ℝ (Fin 3)) :
    phaseSteer N κ d (z + (2 * Real.pi / κ) • d) = phaseSteer N κ d z := by
  simp only [phaseSteer, node]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-1, ?_⟩
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hd]
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  push_cast
  field_simp
  ring

/-- **MUSIC on the stepped-frequency 3D array.** On the unambiguous slab, with `N ≥ M + 1`
frequencies, distinct scatterer range phases and nonzero strengths, the noise projection of the
steering vector of `z` vanishes iff `z` has the range coordinate of a scatterer. -/
theorem phaseSteer_music_iff {N M : ℕ} (hNM : M + 1 ≤ N) {κ : ℝ}
    {d : EuclideanSpace ℝ (Fin 3)} {zs : Fin M → EuclideanSpace ℝ (Fin 3)} {τ : Fin M → ℂ}
    (hτ : ∀ m, τ m ≠ 0)
    (hslab : ∀ m, 0 ≤ κ * ⟪d, zs m⟫_ℝ ∧ κ * ⟪d, zs m⟫_ℝ < 2 * Real.pi)
    (hdist : Function.Injective fun m => κ * ⟪d, zs m⟫_ℝ)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : 0 ≤ κ * ⟪d, z⟫_ℝ ∧ κ * ⟪d, z⟫_ℝ < 2 * Real.pi) :
    noiseProj (phaseSteer N κ d) zs τ (phaseSteer N κ d z) = 0 ↔
      ∃ m, κ * ⟪d, z⟫_ℝ = κ * ⟪d, zs m⟫_ℝ := by
  have hinj : Function.Injective (node κ d ∘ zs) := fun a b h =>
    hdist (node_injOn (hslab a) (hslab b) h)
  have key := music_iff (vdm_steeringIndep (N := N) hNM) hinj hτ (node κ d z)
  have heq : noiseProj (phaseSteer N κ d) zs τ = noiseProj (vdm N) (node κ d ∘ zs) τ := rfl
  rw [heq, show phaseSteer N κ d z = vdm N (node κ d z) from rfl, key]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, (node_injOn (hslab m) hz hm).symm⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    simp only [Function.comp_apply, node, hm]

/-- **Witness.** Scatterers at `0` and `e₀`, unit strengths, `N = 3` frequencies, `κ = 1`, view
`d = e₀`: the cross-range shadow `e₁` of `0` passes the MUSIC test, `2 e₀` fails it. -/
theorem music_witness_3D :
    noiseProj (phaseSteer 3 1 (EuclideanSpace.single 0 1))
        ![0, EuclideanSpace.single 0 1] ![1, 1]
        (phaseSteer 3 1 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) = 0 ∧
    noiseProj (phaseSteer 3 1 (EuclideanSpace.single 0 1))
        ![0, EuclideanSpace.single 0 1] ![1, 1]
        (phaseSteer 3 1 (EuclideanSpace.single 0 1) ((2 : ℝ) • EuclideanSpace.single 0 1)) ≠
      0 := by
  have hpi := Real.two_le_pi
  have hτ : ∀ m : Fin 2, (![1, 1] : Fin 2 → ℂ) m ≠ 0 := by
    intro m; fin_cases m <;> simp
  have hslab : ∀ m : Fin 2,
      0 ≤ 1 * ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)),
        (![0, EuclideanSpace.single 0 1] : Fin 2 → EuclideanSpace ℝ (Fin 3)) m⟫_ℝ ∧
      1 * ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)),
        (![0, EuclideanSpace.single 0 1] : Fin 2 → EuclideanSpace ℝ (Fin 3)) m⟫_ℝ <
        2 * Real.pi := by
    intro m; fin_cases m <;> simp <;> linarith
  have hdist : Function.Injective fun m : Fin 2 =>
      1 * ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)),
        (![0, EuclideanSpace.single 0 1] : Fin 2 → EuclideanSpace ℝ (Fin 3)) m⟫_ℝ := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  constructor
  · rw [phaseSteer_music_iff (by norm_num) hτ hslab hdist
      (by simp [EuclideanSpace.inner_single_left]; linarith)]
    exact ⟨0, by simp [EuclideanSpace.inner_single_left]⟩
  · rw [Ne, phaseSteer_music_iff (by norm_num) hτ hslab hdist
      (by simp [inner_smul_right]; linarith)]
    rintro ⟨m, hm⟩
    fin_cases m <;> simp [inner_smul_right] at hm

end Vandermonde

/-! ### Section 4: noise-subspace perturbation bounds -/

section Stability

variable {N : ℕ}

/-- `‖A v‖ ≤ ε ‖v‖` for all `v` gives the same bound for `A*`. -/
theorem norm_adjoint_apply_le {A : ArrayVec N →ₗ[ℂ] ArrayVec N} {ε : ℝ}
    (hA : ∀ v, ‖A v‖ ≤ ε * ‖v‖) (v : ArrayVec N) : ‖LinearMap.adjoint A v‖ ≤ ε * ‖v‖ := by
  set w := LinearMap.adjoint A v
  have h1 : ‖w‖ ^ 2 ≤ ε * ‖w‖ * ‖v‖ := by
    have h2 : ⟪w, w⟫_ℂ = ⟪A w, v⟫_ℂ := LinearMap.adjoint_inner_right A w v
    calc ‖w‖ ^ 2 = re ⟪w, w⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm
      _ ≤ ‖⟪w, w⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖⟪A w, v⟫_ℂ‖ := by rw [h2]
      _ ≤ ‖A w‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ ε * ‖w‖ * ‖v‖ := by gcongr; exact hA w
  rcases (norm_nonneg w).eq_or_lt with h0 | hpos
  · rw [← h0]
    have : 0 ≤ ε * ‖v‖ := by
      by_cases hv : v = 0
      · simp [hv]
      · have hA0 := hA v
        exact (norm_nonneg _).trans hA0
    exact this
  · nlinarith [norm_nonneg v]

/-- **Gap (no hypothesis).** There is `σ > 0` with `σ ‖P_S v‖ ≤ ‖K* v‖`, `S = Range K`. -/
theorem exists_music_gap (K : ArrayVec N →ₗ[ℂ] ArrayVec N) :
    ∃ σ > 0, ∀ v, σ * ‖(LinearMap.range K).starProjection v‖ ≤ ‖LinearMap.adjoint K v‖ := by
  set S := LinearMap.range K
  set f : S →ₗ[ℂ] ArrayVec N := LinearMap.adjoint K ∘ₗ S.subtype
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hxN : (x : ArrayVec N) ∈ Sᗮ := by
      rw [noiseSubspace_eq_ker_adjoint]; exact hx
    exact Subtype.ext (Submodule.inf_orthogonal_eq_bot S ▸ (Submodule.mem_inf.2 ⟨x.2, hxN⟩) :
      (x : ArrayVec N) ∈ (⊥ : Submodule ℂ (ArrayVec N)))
  obtain ⟨C, hC, hanti⟩ := f.exists_antilipschitzWith hker
  refine ⟨1 / C, by positivity, fun v => ?_⟩
  set p : S := S.orthogonalProjectionOnto v
  have hfp : f p = LinearMap.adjoint K v := by
    have hsub : v - S.starProjection v ∈ LinearMap.ker (LinearMap.adjoint K) := by
      rw [← noiseSubspace_eq_ker_adjoint]; exact Submodule.sub_starProjection_mem_orthogonal v
    have := LinearMap.mem_ker.1 hsub
    rw [map_sub, sub_eq_zero] at this
    change LinearMap.adjoint K (p : ArrayVec N) = _
    rw [← Submodule.starProjection_apply]
    exact this.symm
  have h := hanti.le_mul_dist p 0
  simp only [dist_zero_right, map_zero] at h
  rw [hfp] at h
  have hp : ‖p‖ = ‖S.starProjection v‖ := by rw [Submodule.starProjection_apply]; rfl
  rw [← hp, one_div, inv_mul_le_iff₀ (by exact_mod_cast hC)]
  simpa [mul_comm] using h

/-- **Noisy MUSIC at a scatterer.** For noisy data `K' = K + E` (`‖E v‖ ≤ ε‖v‖`), any computed
noise space `W` on which `‖K'* w‖ ≤ η‖w‖`, and the gap `σ`, every `u ∈ Range K` (in particular
every `g(z_m)`) has `‖P_W u‖ ≤ (η + ε)/σ ‖u‖`. -/
theorem norm_proj_le_of_mem_range {K K' : ArrayVec N →ₗ[ℂ] ArrayVec N} {σ η ε : ℝ}
    (hσ : 0 < σ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hgap : ∀ v, σ * ‖(LinearMap.range K).starProjection v‖ ≤ ‖LinearMap.adjoint K v‖)
    (hE : ∀ v, ‖(K' - K) v‖ ≤ ε * ‖v‖)
    (W : Submodule ℂ (ArrayVec N)) (hW : ∀ w ∈ W, ‖LinearMap.adjoint K' w‖ ≤ η * ‖w‖)
    {u : ArrayVec N} (hu : u ∈ LinearMap.range K) :
    ‖W.starProjection u‖ ≤ (η + ε) / σ * ‖u‖ := by
  set S := LinearMap.range K
  set q := W.starProjection u
  have hqW : q ∈ W := W.starProjection_apply_mem u
  have h1 : ‖LinearMap.adjoint K q‖ ≤ (η + ε) * ‖q‖ := by
    have hsplit : LinearMap.adjoint K q =
        LinearMap.adjoint K' q - LinearMap.adjoint (K' - K) q := by
      rw [map_sub, LinearMap.sub_apply, sub_sub_cancel]
    rw [hsplit]
    calc _ ≤ ‖LinearMap.adjoint K' q‖ + ‖LinearMap.adjoint (K' - K) q‖ := norm_sub_le _ _
      _ ≤ η * ‖q‖ + ε * ‖q‖ := add_le_add (hW q hqW) (norm_adjoint_apply_le hE q)
      _ = (η + ε) * ‖q‖ := by ring
  have h2 : σ * ‖S.starProjection q‖ ≤ (η + ε) * ‖q‖ := (hgap q).trans h1
  have h3 : ‖q‖ ^ 2 ≤ ‖S.starProjection q‖ * ‖u‖ := by
    have hqq : ⟪q, q⟫_ℂ = ⟪q, u⟫_ℂ := by
      have := W.inner_starProjection_left_eq_right q u
      rw [Submodule.starProjection_eq_self_iff.2 hqW] at this
      exact this.symm
    have hqu : ⟪S.starProjection q, u⟫_ℂ = ⟪q, u⟫_ℂ := by
      rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hu]
    calc ‖q‖ ^ 2 = re ⟪q, q⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) q).symm
      _ ≤ ‖⟪q, q⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖⟪S.starProjection q, u⟫_ℂ‖ := by rw [hqq, hqu]
      _ ≤ ‖S.starProjection q‖ * ‖u‖ := norm_inner_le_norm _ _
  rcases (norm_nonneg q).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
    have : σ * ‖q‖ ^ 2 ≤ (η + ε) * ‖q‖ * ‖u‖ := by
      calc σ * ‖q‖ ^ 2 ≤ σ * (‖S.starProjection q‖ * ‖u‖) := by gcongr
        _ = (σ * ‖S.starProjection q‖) * ‖u‖ := by ring
        _ ≤ ((η + ε) * ‖q‖) * ‖u‖ := by gcongr
    nlinarith

/-- **Noisy MUSIC away from scatterers.** If every vector of the computed signal space `V` is
`K' x` with `ρ ‖x‖ ≤ ‖K' x‖`, then the computed noise projection `P_{Vᗮ}` dominates the exact one
up to `ε / ρ`: `‖P_N u‖ - (ε/ρ)‖u‖ ≤ ‖P_{Vᗮ} u‖`. -/
theorem norm_noiseProj_sub_le_proj {K K' : ArrayVec N →ₗ[ℂ] ArrayVec N} {ε ρ : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) (hE : ∀ v, ‖(K' - K) v‖ ≤ ε * ‖v‖)
    (V : Submodule ℂ (ArrayVec N)) (hV : ∀ w ∈ V, ∃ x, K' x = w ∧ ρ * ‖x‖ ≤ ‖w‖)
    (u : ArrayVec N) :
    ‖(LinearMap.range K)ᗮ.starProjection u‖ - ε / ρ * ‖u‖ ≤ ‖Vᗮ.starProjection u‖ := by
  set S := LinearMap.range K
  set w := V.starProjection u
  obtain ⟨x, hx, hxρ⟩ := hV w (V.starProjection_apply_mem u)
  have hwu : ‖w‖ ≤ ‖u‖ := V.norm_starProjection_apply_le u
  have hKx : Sᗮ.starProjection (K x) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact S.le_orthogonal_orthogonal (LinearMap.mem_range_self K x)
  have hPw : ‖Sᗮ.starProjection w‖ ≤ ε / ρ * ‖u‖ := by
    have hw : w = K x + (K' - K) x := by rw [LinearMap.sub_apply, ← hx]; abel
    rw [hw, map_add, hKx, zero_add]
    calc _ ≤ ‖(K' - K) x‖ := Sᗮ.norm_starProjection_apply_le _
      _ ≤ ε * ‖x‖ := hE x
      _ ≤ ε * (‖w‖ / ρ) := by gcongr; rw [le_div_iff₀ hρ]; linarith
      _ ≤ ε * (‖u‖ / ρ) := by gcongr
      _ = ε / ρ * ‖u‖ := by ring
  have hsplit : Vᗮ.starProjection u = u - w := Submodule.starProjection_orthogonal_val u
  calc ‖Sᗮ.starProjection u‖ - ε / ρ * ‖u‖
      ≤ ‖Sᗮ.starProjection u‖ - ‖Sᗮ.starProjection w‖ := by linarith
    _ ≤ ‖Sᗮ.starProjection u - Sᗮ.starProjection w‖ := norm_sub_norm_le _ _
    _ = ‖Sᗮ.starProjection (u - w)‖ := by rw [map_sub]
    _ ≤ ‖u - w‖ := Sᗮ.norm_starProjection_apply_le _
    _ = ‖Vᗮ.starProjection u‖ := by rw [hsplit]

/-- On any finite test grid of non-scatterers the exact noise ratio is bounded below: there is
`γ > 0` with `γ ‖g z‖ ≤ ‖P_N g(z)‖` (the input `γ` of `music_threshold_separates`). -/
theorem exists_noise_ratio_pos {M : ℕ} {P : Type*} {g : P → ArrayVec N} {zs : Fin M → P}
    {τ : Fin M → ℂ} (T : Finset P) (hT : ∀ z ∈ T, noiseProj g zs τ (g z) ≠ 0) :
    ∃ γ > 0, ∀ z ∈ T, γ * ‖g z‖ ≤ ‖noiseProj g zs τ (g z)‖ := by
  set Sm := ∑ z ∈ T, ‖g z‖ / ‖noiseProj g zs τ (g z)‖
  have hSm : 0 ≤ Sm := Finset.sum_nonneg fun z _ => by positivity
  refine ⟨1 / (1 + Sm), by positivity, fun z hz => ?_⟩
  have hP : 0 < ‖noiseProj g zs τ (g z)‖ := norm_pos_iff.2 (hT z hz)
  have hr : ‖g z‖ / ‖noiseProj g zs τ (g z)‖ ≤ 1 + Sm := by
    have := Finset.single_le_sum (f := fun z => ‖g z‖ / ‖noiseProj g zs τ (g z)‖)
      (fun z _ => by positivity) hz
    linarith
  rw [div_le_iff₀ hP] at hr
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **Threshold separation.** Under the hypotheses of both bounds and the margin
`(η + ε)/σ < γ - ε/ρ`, the noisy indicator `‖P_{Vᗮ} g(z)‖ ≤ t ‖g(z)‖` with
`t = (η + ε)/σ` accepts every scatterer and rejects every point with exact noise ratio `≥ γ`. -/
theorem music_threshold_separates {M : ℕ} {P : Type*} {g : P → ArrayVec N} {zs : Fin M → P}
    {τ : Fin M → ℂ} {K' : ArrayVec N →ₗ[ℂ] ArrayVec N} {σ η ε ρ γ : ℝ}
    (hli : LinearIndependent ℂ (g ∘ zs)) (hτ : ∀ m, τ m ≠ 0)
    (hσ : 0 < σ) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hρ : 0 < ρ)
    (hgap : ∀ v, σ * ‖(LinearMap.range (msrOp g zs τ)).starProjection v‖ ≤
      ‖LinearMap.adjoint (msrOp g zs τ) v‖)
    (hE : ∀ v, ‖(K' - msrOp g zs τ) v‖ ≤ ε * ‖v‖)
    (V : Submodule ℂ (ArrayVec N)) (hV : ∀ w ∈ V, ∃ x, K' x = w ∧ ρ * ‖x‖ ≤ ‖w‖)
    (hW : ∀ w ∈ Vᗮ, ‖LinearMap.adjoint K' w‖ ≤ η * ‖w‖)
    (hmargin : (η + ε) / σ < γ - ε / ρ) :
    (∀ m, ‖Vᗮ.starProjection (g (zs m))‖ ≤ (η + ε) / σ * ‖g (zs m)‖) ∧
    (∀ z, γ * ‖g z‖ ≤ ‖noiseProj g zs τ (g z)‖ → g z ≠ 0 →
      (η + ε) / σ * ‖g z‖ < ‖Vᗮ.starProjection (g z)‖) := by
  refine ⟨fun m => ?_, fun z hz hg => ?_⟩
  · refine norm_proj_le_of_mem_range hσ hη hε hgap hE Vᗮ hW ?_
    rw [range_msrOp g zs τ hli hτ]
    exact Submodule.subset_span ⟨m, rfl⟩
  · have h := norm_noiseProj_sub_le_proj hρ hε hE V hV (g z)
    have hpos : 0 < ‖g z‖ := norm_pos_iff.2 hg
    have : (η + ε) / σ * ‖g z‖ < (γ - ε / ρ) * ‖g z‖ := by gcongr
    unfold noiseProj at hz
    nlinarith

end Stability

end MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D
