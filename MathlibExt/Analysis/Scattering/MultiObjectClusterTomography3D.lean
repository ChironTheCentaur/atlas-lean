/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-!
# Multi-Object Cluster Tomography in 3D: Block Lippmann–Schwinger, Foldy–Lax, Cluster Inversion

Track G, rung G4. A scatterer `X = ⋃ⱼ Xⱼ ⊆ ℝ³` made of finitely many objects `Xⱼ` that are
pairwise separated by a distance `D > 0`:
`∀ i ≠ j, ∀ x ∈ Xᵢ, ∀ y ∈ Xⱼ, D ≤ dist x y`.

## Main results

1. **Inter-object kernel bound (`norm_helmholtzGreen3D_sub_le_of_separated`)**: for `x ∈ Xᵢ`,
   `y ∈ Xⱼ`, `i ≠ j`, the outgoing Green kernel satisfies `‖G_k(x - y)‖ ≤ (4 π D)⁻¹`.
2. **Concrete inter-object coupling operator with an explicit `O(D⁻¹)` norm
   (`crossCouplingOp`, `norm_crossCouplingOp_le`)**: for `η ∈ L²` supported on `Xⱼ`
   (`vol Xⱼ < ∞`) the map `u ↦ (x ↦ k² ∫_{Xⱼ} G_k(x - y) η(y) u(y) dy)` is a bounded operator
   `L^∞(Xⱼ) → L^∞(Xᵢ)` of norm `≤ k² ‖η‖_{L¹(Xⱼ)} / (4 π D)`. The norm used is the
   `L^∞(Xⱼ) → L^∞(Xᵢ)` operator norm, weighted by the `L¹(Xⱼ)` mass of the contrast; the
   `L²`-weighted form `‖η‖_{L¹(Xⱼ)} ≤ √(vol Xⱼ) ‖η‖₂` is `l1Mass_le_sqrt_volume_mul_norm`.
3. **Abstract block Lippmann–Schwinger / Foldy–Lax theory (`blockDiag`, `blockOffDiag`,
   `existsUnique_fixedPoint`, `norm_le_of_fixedPoint`, `norm_sub_decoupled_le`,
   `norm_sub_of_perturbed_le`)**: on a finite product `Π i, E i` with the sup norm, a diagonal
   block with `‖Aᵢ‖ ≤ a` and off-diagonal couplings with `‖Cᵢⱼ‖ ≤ c` give a block operator of
   norm `≤ a + (J - 1) c`; if this is `< 1` the block system `u = f + (A + C) u` has a unique
   solution, it is stable under data and operator perturbations, and it differs from the
   *decoupled* (each object alone) solution `v = f + A v` by at most
   `(J - 1) c ‖f‖ / ((1 - a)(1 - a - (J - 1) c))`.
4. **Concrete cluster Lippmann–Schwinger system (`clusterOp`, `cluster_blockLS`)**: the block
   operator whose diagonal blocks are main's self-interaction operators `helmholtzVolumeOp` on each
   `Xᵢ` and whose off-diagonal blocks are `crossCouplingOp`. Under
   `k² √(R / 2π) m + (J - 1) k² m₁ / (4 π D) < 1` it has a unique solution, an explicit a priori
   bound, and the cluster field equals the isolated-object fields up to an `O(D⁻¹)` error
   (`tendsto_cluster_decoupling_bound`). `setIntegral_iUnion_eq_sum` gives the pointwise block
   splitting of the volume integral over `⋃ⱼ Xⱼ`.
5. **Point-scatterer Foldy–Lax cluster and its exact inversion (`foldyLaxOp`, `foldyLax_*`)**:
   `uᵢ = u_inc(pᵢ) + Σ_{j ≠ i} G_k(pᵢ - pⱼ) τⱼ uⱼ`. Unique solution for
   `q = (J - 1) t / (4 π D) < 1`; Born far-field error `≤ J t q / (1 - q)` (`O(D⁻¹)`);
   **closed-form block inversion** `τᵢ = sᵢ / (u_inc(pᵢ) + Σ_{j ≠ i} G_k(pᵢ - pⱼ) sⱼ)` of the
   strengths from the effective amplitudes `sᵢ = τᵢ uᵢ` (exact when `q < 1/2`), and its
   Lipschitz stability under noise in `s`; amplitudes from far-field data through any left
   inverse of the far-field map.
6. **Witness (`foldyLax_pair_witness`)**: two unit-strength point scatterers at distance `1`
   satisfy all hypotheses, and the inversion formula recovers both strengths exactly.

## Honest scope

* The volumetric block system is stated on `Π i, L^∞(Xᵢ)`. Its identification with main's
  single-domain operator on `L^∞(⋃ Xᵢ)` is given pointwise (`setIntegral_iUnion_eq_sum`), not as
  an isometry of `L^∞` spaces.
* The exact closed-form *inversion* is proved for the point (Foldy–Lax) cluster with known
  positions. For volumetric clusters, recovery is reduced to per-object recovery up to the
  explicit `O(D⁻¹)` decoupling error; no new volumetric inversion formula is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D

open MeasureTheory Metric Set Filter Topology Function
open scoped ENNReal

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-! ### Section 1: Separated clusters and the inter-object kernel bound -/

section Separation

variable {ι : Type*}

/-- A family of objects `X : ι → Set R3` is `D`-separated if distinct objects are at
distance at least `D`. -/
def IsSeparated (D : ℝ) (X : ι → Set R3) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ X i, ∀ y ∈ X j, D ≤ dist x y

theorem IsSeparated.pairwise_disjoint {D : ℝ} {X : ι → Set R3} (hsep : IsSeparated D X)
    (hD : 0 < D) : Pairwise (Disjoint on X) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  have h := hsep i j hij x hxi x hxj
  rw [dist_self] at h
  linarith

/-- **Inter-object kernel bound**: `‖G_k(x - y)‖ ≤ (4 π D)⁻¹` whenever `D ≤ dist x y`. -/
theorem norm_helmholtzGreen3D_sub_le (k : ℝ) {D : ℝ} (hD : 0 < D) {x y : R3}
    (hxy : D ≤ dist x y) : ‖helmholtzGreen3D k (x - y)‖ ≤ (4 * Real.pi * D)⁻¹ := by
  rw [norm_helmholtzGreen3D, ← dist_eq_norm]
  exact inv_anti₀ (by positivity) (by gcongr)

theorem norm_helmholtzGreen3D_sub_le_of_separated (k : ℝ) {D : ℝ} (hD : 0 < D)
    {X : ι → Set R3} (hsep : IsSeparated D X) {i j : ι} (hij : i ≠ j) {x y : R3}
    (hx : x ∈ X i) (hy : y ∈ X j) : ‖helmholtzGreen3D k (x - y)‖ ≤ (4 * Real.pi * D)⁻¹ :=
  norm_helmholtzGreen3D_sub_le k hD (hsep i j hij x hx y hy)

/-- **Block splitting of the cluster volume integral**: for pairwise disjoint measurable
objects, the integral over `⋃ⱼ Xⱼ` is the sum of the per-object integrals. -/
theorem setIntegral_iUnion_eq_sum [Fintype ι] {X : ι → Set R3} (hX : ∀ i, MeasurableSet (X i))
    (hdisj : Pairwise (Disjoint on X)) {g : R3 → ℂ} (hg : ∀ i, IntegrableOn g (X i)) :
    ∫ y in ⋃ i, X i, g y = ∑ i, ∫ y in X i, g y :=
  integral_iUnion_fintype hX hdisj hg

end Separation

/-! ### Section 2: Abstract block Lippmann–Schwinger and Foldy–Lax theory -/

section FixedPoint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Unique solvability of `u = f + T u` for `‖T‖ < 1` (Neumann series). -/
theorem existsUnique_fixedPoint [CompleteSpace F] (T : F →L[ℂ] F) (hT : ‖T‖ < 1) (f : F) :
    ∃! u : F, u = f + T u := by
  set v := ((Units.oneSub T hT)⁻¹ : (F →L[ℂ] F)ˣ).val f with hvdef
  have hv : v = f + T v := by
    have h := congrArg (fun S : F →L[ℂ] F => S f) (Units.oneSub T hT).mul_inv
    simp only [Units.val_oneSub, mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h
    rw [← hvdef] at h
    rw [← h]
    abel
  refine ⟨v, hv, fun w hw => ?_⟩
  · have hle : ‖w - v‖ ≤ ‖T‖ * ‖w - v‖ := by
      calc ‖w - v‖ = ‖T (w - v)‖ := by
            have e1 : w - v = (f + T w) - (f + T v) := by rw [← hw, ← hv]
            conv_lhs => rw [e1]
            rw [map_sub]; abel_nf
        _ ≤ ‖T‖ * ‖w - v‖ := T.le_opNorm _
    have h0 : ‖w - v‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖w - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **A priori bound** `‖u‖ ≤ ‖f‖ / (1 - q)` for `u = f + T u`, `‖T‖ ≤ q < 1`. -/
theorem norm_le_of_fixedPoint (T : F →L[ℂ] F) {q : ℝ} (hT : ‖T‖ ≤ q) (hq : q < 1)
    {f u : F} (hu : u = f + T u) : ‖u‖ ≤ ‖f‖ / (1 - q) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : ‖u‖ ≤ ‖f‖ + q * ‖u‖ := by
    calc ‖u‖ = ‖f + T u‖ := by rw [← hu]
      _ ≤ ‖f‖ + ‖T u‖ := norm_add_le _ _
      _ ≤ ‖f‖ + ‖T‖ * ‖u‖ := by gcongr; exact T.le_opNorm u
      _ ≤ ‖f‖ + q * ‖u‖ := by gcongr
  nlinarith [norm_nonneg u]

/-- **Data stability**: `‖u - u'‖ ≤ ‖f - f'‖ / (1 - q)`. -/
theorem norm_sub_le_of_fixedPoint (T : F →L[ℂ] F) {q : ℝ} (hT : ‖T‖ ≤ q) (hq : q < 1)
    {f f' u u' : F} (hu : u = f + T u) (hu' : u' = f' + T u') :
    ‖u - u'‖ ≤ ‖f - f'‖ / (1 - q) := by
  refine norm_le_of_fixedPoint T hT hq ?_
  have e1 : u - u' = (f + T u) - (f' + T u') := by rw [← hu, ← hu']
  conv_lhs => rw [e1]
  rw [map_sub]
  abel

/-- **Operator stability**: if `u = f + T u` and `u' = f + T' u'` with `‖T‖ ≤ q < 1`, then
`‖u - u'‖ ≤ ‖T - T'‖ ‖u'‖ / (1 - q)`. -/
theorem norm_sub_of_perturbed_le (T T' : F →L[ℂ] F) {q : ℝ} (hT : ‖T‖ ≤ q) (hq : q < 1)
    {f u u' : F} (hu : u = f + T u) (hu' : u' = f + T' u') :
    ‖u - u'‖ ≤ ‖T - T'‖ * ‖u'‖ / (1 - q) := by
  have hrep : u - u' = (T - T') u' + T (u - u') := by
    have e1 : u - u' = (f + T u) - (f + T' u') := by rw [← hu, ← hu']
    conv_lhs => rw [e1]
    rw [map_sub, sub_apply]
    abel
  exact norm_le_of_fixedPoint T hT hq (f := (T - T') u') hrep |>.trans
    (div_le_div_of_nonneg_right ((T - T').le_opNorm u') (by linarith))

/-- **Decoupling (Foldy–Lax) error**: the solution of `u = f + (A + C) u` differs from the
decoupled solution `v = f + A v` by at most `c ‖f‖ / ((1 - a)(1 - a - c))`. -/
theorem norm_sub_decoupled_le (A C : F →L[ℂ] F) {a c : ℝ} (ha : ‖A‖ ≤ a) (hc : ‖C‖ ≤ c)
    (hac : a + c < 1) {f u v : F} (hu : u = f + (A + C) u) (hv : v = f + A v) :
    ‖u - v‖ ≤ c * ‖f‖ / ((1 - a) * (1 - a - c)) := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have ha1 : a < 1 := by linarith
  have hAC : ‖A + C‖ ≤ a + c := (norm_add_le _ _).trans (add_le_add ha hc)
  have hub : ‖u‖ ≤ ‖f‖ / (1 - (a + c)) := norm_le_of_fixedPoint (A + C) hAC hac hu
  have hrep : u - v = C u + A (u - v) := by
    have e1 : u - v = (f + (A + C) u) - (f + A v) := by rw [← hu, ← hv]
    conv_lhs => rw [e1]
    rw [map_sub, add_apply]
    abel
  have h1 : ‖u - v‖ ≤ ‖C u‖ / (1 - a) := norm_le_of_fixedPoint A ha ha1 hrep
  have h2 : ‖C u‖ ≤ c * (‖f‖ / (1 - (a + c))) :=
    (C.le_opNorm u).trans (mul_le_mul hc hub (norm_nonneg _) hc0)
  calc ‖u - v‖ ≤ ‖C u‖ / (1 - a) := h1
    _ ≤ c * (‖f‖ / (1 - (a + c))) / (1 - a) := by gcongr
    _ = c * ‖f‖ / ((1 - a) * (1 - a - c)) := by
        have h3 : 1 - a - c ≠ 0 := by linarith
        have h4 : 1 - a ≠ 0 := by linarith
        rw [show 1 - (a + c) = 1 - a - c by ring]
        field_simp

end FixedPoint

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]

/-- Diagonal block operator `(u i)ᵢ ↦ (A i (u i))ᵢ` (each object scattering alone). -/
def blockDiag (A : ∀ i, E i →L[ℂ] E i) : (∀ i, E i) →L[ℂ] (∀ i, E i) :=
  ContinuousLinearMap.pi fun i => (A i).comp (ContinuousLinearMap.proj i)

/-- Off-diagonal block operator `(u i)ᵢ ↦ (Σ_{j ≠ i} C i j (u j))ᵢ` (inter-object coupling). -/
def blockOffDiag (C : ∀ i j, E j →L[ℂ] E i) : (∀ i, E i) →L[ℂ] (∀ i, E i) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j ∈ Finset.univ.erase i, (C i j).comp (ContinuousLinearMap.proj j)

omit [Fintype ι] [DecidableEq ι] in
theorem blockDiag_apply (A : ∀ i, E i →L[ℂ] E i) (u : ∀ i, E i) (i : ι) :
    blockDiag A u i = A i (u i) := rfl

theorem blockOffDiag_apply (C : ∀ i j, E j →L[ℂ] E i) (u : ∀ i, E i) (i : ι) :
    blockOffDiag C u i = ∑ j ∈ Finset.univ.erase i, C i j (u j) := by
  simp [blockOffDiag]

omit [DecidableEq ι] in
theorem norm_blockDiag_le (A : ∀ i, E i →L[ℂ] E i) {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i, ‖A i‖ ≤ a) : ‖blockDiag A‖ ≤ a := by
  refine ContinuousLinearMap.opNorm_le_bound _ ha fun u => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [blockDiag_apply]
  exact ((A i).le_opNorm _).trans (mul_le_mul (hA i) (norm_le_pi_norm u i) (norm_nonneg _) ha)

/-- **Block coupling norm**: off-diagonal blocks of norm `≤ c` give `≤ (J - 1) c`. -/
theorem norm_blockOffDiag_le (C : ∀ i j, E j →L[ℂ] E i) {c : ℝ} (hc : 0 ≤ c)
    (hC : ∀ i j, i ≠ j → ‖C i j‖ ≤ c) :
    ‖blockOffDiag C‖ ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [blockOffDiag_apply]
  calc ‖∑ j ∈ Finset.univ.erase i, C i j (u j)‖
      ≤ ∑ j ∈ Finset.univ.erase i, ‖C i j (u j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, c * ‖u‖ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        exact ((C i j).le_opNorm _).trans
          (mul_le_mul (hC i j hji.symm) (norm_le_pi_norm u j) (norm_nonneg _) hc)
    _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * c * ‖u‖ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          nsmul_eq_mul]
        ring

/-- **Block Lippmann–Schwinger / Foldy–Lax theorem**: with self-interaction blocks `‖Aᵢ‖ ≤ a`
and couplings `‖Cᵢⱼ‖ ≤ c`, `a + (J - 1) c < 1`, the block system has a unique solution, with
a priori bound and decoupling error `(J - 1) c ‖f‖ / ((1 - a)(1 - a - (J - 1) c))`. -/
theorem blockLS [∀ i, CompleteSpace (E i)] (A : ∀ i, E i →L[ℂ] E i)
    (C : ∀ i j, E j →L[ℂ] E i) {a c : ℝ} (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (hA : ∀ i, ‖A i‖ ≤ a)
    (hC : ∀ i j, i ≠ j → ‖C i j‖ ≤ c)
    (hsmall : a + ((Fintype.card ι - 1 : ℕ) : ℝ) * c < 1) (f : ∀ i, E i) :
    ∃ u : ∀ i, E i, (u = f + (blockDiag A + blockOffDiag C) u ∧
      ∀ w, w = f + (blockDiag A + blockOffDiag C) w → w = u) ∧
      ‖u‖ ≤ ‖f‖ / (1 - (a + ((Fintype.card ι - 1 : ℕ) : ℝ) * c)) ∧
      ∀ v : ∀ i, E i, (∀ i, v i = f i + A i (v i)) →
        ‖u - v‖ ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * c * ‖f‖ /
          ((1 - a) * (1 - a - ((Fintype.card ι - 1 : ℕ) : ℝ) * c)) := by
  have hD := norm_blockDiag_le A ha0 hA
  have hO := norm_blockOffDiag_le C hc0 hC
  have hT : ‖blockDiag A + blockOffDiag C‖ ≤ a + ((Fintype.card ι - 1 : ℕ) : ℝ) * c :=
    (norm_add_le _ _).trans (add_le_add hD hO)
  obtain ⟨u, hu, huniq⟩ := existsUnique_fixedPoint _ (hT.trans_lt hsmall) f
  refine ⟨u, ⟨hu, huniq⟩, norm_le_of_fixedPoint _ hT hsmall hu, fun v hv => ?_⟩
  have hv' : v = f + blockDiag A v := funext fun i => hv i
  exact norm_sub_decoupled_le _ _ hD hO hsmall hu hv'

end Blocks

/-! ### Section 3: Concrete inter-object coupling operator `L^∞(Xⱼ) → L^∞(Xᵢ)` -/

section CrossCoupling

/-- `L¹(X)` mass of a contrast `η`: `∫_X ‖η‖`. -/
def l1Mass (X : Set R3) (η : L2R 3) : ℝ := ∫ y in X, ‖η y‖

theorem l1Mass_nonneg (X : Set R3) (η : L2R 3) : 0 ≤ l1Mass X η :=
  setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => norm_nonneg _)

theorem integrableOn_of_volume_ne_top {X : Set R3} (hfin : volume X ≠ ∞) (η : L2R 3) :
    IntegrableOn (η : R3 → ℂ) X := by
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
    isFiniteMeasure_restrict.2 hfin
  exact ((Lp.memLp η).restrict X).integrable one_le_two

/-- `‖η‖_{L¹(X)} ≤ √(vol X) ‖η‖₂` (Cauchy–Schwarz on a finite-volume object). -/
theorem l1Mass_le_sqrt_volume_mul_norm {X : Set R3} (hfin : volume X ≠ ∞) (η : L2R 3) :
    l1Mass X η ≤ Real.sqrt (volume X).toReal * ‖η‖ := by
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
    isFiniteMeasure_restrict.2 hfin
  have hmem : MemLp (η : R3 → ℂ) 2 ((volume : Measure R3).restrict X) := (Lp.memLp η).restrict X
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (μ := (volume : Measure R3).restrict X) (by norm_num) hmem.aestronglyMeasurable
  have hres : eLpNorm (η : R3 → ℂ) 2 ((volume : Measure R3).restrict X) ≤ ENNReal.ofReal ‖η‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp η).eLpNorm_ne_top]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hl1 : l1Mass X η = (eLpNorm (η : R3 → ℂ) 1 ((volume : Measure R3).restrict X)).toReal := by
    unfold l1Mass
    rw [integral_norm_eq_lintegral_eNorm hmem.aestronglyMeasurable, eLpNorm_one_eq_lintegral_eNorm]
    exact hmem.aestronglyMeasurable
  rw [hl1]
  rw [Measure.restrict_apply_univ] at h1
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hexp] at h1
  have hvol : (volume X) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt (volume X).toReal) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hfin]
  rw [hvol] at h1
  calc (eLpNorm (η : R3 → ℂ) 1 ((volume : Measure R3).restrict X)).toReal
      ≤ (ENNReal.ofReal ‖η‖ * ENNReal.ofReal (Real.sqrt (volume X).toReal)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          (h1.trans ?_)
        gcongr
    _ = Real.sqrt (volume X).toReal * ‖η‖ := by
        rw [← ENNReal.ofReal_mul (norm_nonneg _), ENNReal.toReal_ofReal (by positivity), mul_comm]

theorem ae_norm_le_norm_LInf {X : Set R3} (u : LInfR3 X) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖u y‖ ≤ ‖u‖ := by
  have hfin : eLpNormEssSup (u : R3 → ℂ) ((volume : Measure R3).restrict X) ≠ ∞ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]; exact (Lp.memLp u).eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := (u : R3 → ℂ))] with y hy
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
  have := ENNReal.toReal_mono hfin hy
  rwa [toReal_eNorm] at this

variable (k : ℝ) {D : ℝ} {Xi Xj : Set R3} {hXj : MeasurableSet Xj}

/-- Pointwise integrability and the `O(D⁻¹)` bound for the inter-object integral. -/
theorem integrable_cross_and_norm_le (hD : 0 < D) (hfin : volume Xj ≠ ∞)
    (η : SupportedL2 Xj hXj) (u : LInfR3 Xj) {x : R3} (hx : ∀ y ∈ Xj, D ≤ dist x y) :
    Integrable (fun y : R3 => helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y))
      ((volume : Measure R3).restrict Xj) ∧
    ‖∫ y in Xj, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ ≤
      (4 * Real.pi * D)⁻¹ * ‖u‖ * l1Mass Xj (η : L2R 3) := by
  set μ : Measure R3 := (volume : Measure R3).restrict Xj
  have hηint : Integrable (fun y => ‖(η : L2R 3) y‖) μ :=
    (integrableOn_of_volume_ne_top hfin (η : L2R 3)).norm
  have hgint : Integrable (fun y => (4 * Real.pi * D)⁻¹ * ‖u‖ * ‖(η : L2R 3) y‖) μ :=
    hηint.const_mul _
  have hmeas : AEStronglyMeasurable
      (fun y : R3 => helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)) μ :=
    ((measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      |>.mul ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u))
  have hbd : ∀ᵐ y ∂μ, ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ ≤
      (4 * Real.pi * D)⁻¹ * ‖u‖ * ‖(η : L2R 3) y‖ := by
    filter_upwards [ae_restrict_mem hXj, ae_norm_le_norm_LInf u] with y hy hu
    rw [norm_mul, norm_mul]
    have hG := norm_helmholtzGreen3D_sub_le k hD (hx y hy)
    calc ‖helmholtzGreen3D k (x - y)‖ * (‖(η : L2R 3) y‖ * ‖u y‖)
        ≤ (4 * Real.pi * D)⁻¹ * (‖(η : L2R 3) y‖ * ‖u‖) := by gcongr
      _ = (4 * Real.pi * D)⁻¹ * ‖u‖ * ‖(η : L2R 3) y‖ := by ring
  refine ⟨hgint.mono' hmeas hbd, ?_⟩
  calc ‖∫ y in Xj, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖
      ≤ ∫ y in Xj, (4 * Real.pi * D)⁻¹ * ‖u‖ * ‖(η : L2R 3) y‖ :=
        norm_integral_le_of_norm_le hgint hbd
    _ = (4 * Real.pi * D)⁻¹ * ‖u‖ * l1Mass Xj (η : L2R 3) := by
        rw [integral_const_mul]; rfl

theorem norm_helmholtzVolumeRaw_cross_le (hD : 0 < D) (hfin : volume Xj ≠ ∞)
    (η : SupportedL2 Xj hXj) (u : LInfR3 Xj) {x : R3} (hx : ∀ y ∈ Xj, D ≤ dist x y) :
    ‖helmholtzVolumeRaw k η u x‖ ≤
      k ^ 2 * l1Mass Xj (η : L2R 3) / (4 * Real.pi * D) * ‖u‖ := by
  unfold helmholtzVolumeRaw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  have h := (integrable_cross_and_norm_le k hD hfin η u hx).2
  calc k ^ 2 * ‖∫ y in Xj, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖
      ≤ k ^ 2 * ((4 * Real.pi * D)⁻¹ * ‖u‖ * l1Mass Xj (η : L2R 3)) := by gcongr
    _ = k ^ 2 * l1Mass Xj (η : L2R 3) / (4 * Real.pi * D) * ‖u‖ := by
        rw [div_eq_mul_inv]; ring

theorem aestronglyMeasurable_cross (η : SupportedL2 Xj hXj) (u : LInfR3 Xj) :
    AEStronglyMeasurable (helmholtzVolumeRaw k η u) ((volume : Measure R3).restrict Xi) := by
  have hG_prod : Measurable (fun p : R3 × R3 => helmholtzGreen3D k (p.1 - p.2)) :=
    (measurable_helmholtzGreen3D k).comp (measurable_fst.sub measurable_snd)
  have hηu_prod : AEStronglyMeasurable (fun p : R3 × R3 => (η : L2R 3) p.2 * u p.2)
      (((volume : Measure R3).restrict Xi).prod ((volume : Measure R3).restrict Xj)) :=
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)).comp_snd
  exact aestronglyMeasurable_const.mul
    (hG_prod.aestronglyMeasurable.mul hηu_prod).integral_prod_right'

theorem memLp_cross (hXi : MeasurableSet Xi) (hD : 0 < D) (hfin : volume Xj ≠ ∞)
    (hsep : ∀ x ∈ Xi, ∀ y ∈ Xj, D ≤ dist x y) (η : SupportedL2 Xj hXj) (u : LInfR3 Xj) :
    MemLp (helmholtzVolumeRaw k η u) ∞ ((volume : Measure R3).restrict Xi) := by
  have hmeas := aestronglyMeasurable_cross (Xi := Xi) k η u
  have hae : ∀ᵐ x ∂((volume : Measure R3).restrict Xi), ‖helmholtzVolumeRaw k η u x‖ ≤
      k ^ 2 * l1Mass Xj (η : L2R 3) / (4 * Real.pi * D) * ‖u‖ := by
    filter_upwards [ae_restrict_mem hXi] with x hx
    exact norm_helmholtzVolumeRaw_cross_le k hD hfin η u (hsep x hx)
  have hle : eLpNorm (helmholtzVolumeRaw k η u) ∞ ((volume : Measure R3).restrict Xi) ≤
      ENNReal.ofReal (k ^ 2 * l1Mass Xj (η : L2R 3) / (4 * Real.pi * D) * ‖u‖) := by
    rw [eLpNorm_exponent_top hmeas]
    exact eLpNormEssSup_le_of_ae_bound hae
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- **Concrete inter-object coupling operator** `T_{ij}(η) : L^∞(Xⱼ) →L[ℂ] L^∞(Xᵢ)`,
`(T_{ij} u)(x) = k² ∫_{Xⱼ} G_k(x - y) η(y) u(y) dy` for `x ∈ Xᵢ`. -/
def crossCouplingOp (hXi : MeasurableSet Xi) (hD : 0 < D) (hfin : volume Xj ≠ ∞)
    (hsep : ∀ x ∈ Xi, ∀ y ∈ Xj, D ≤ dist x y) (η : SupportedL2 Xj hXj) :
    LInfR3 Xj →L[ℂ] LInfR3 Xi :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_cross k hXi hD hfin hsep η u).toLp (helmholtzVolumeRaw k η u)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(memLp_cross k hXi hD hfin hsep η (u + v)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_cross k hXi hD hfin hsep η u).toLp (helmholtzVolumeRaw k η u))
            ((memLp_cross k hXi hD hfin hsep η v).toLp (helmholtzVolumeRaw k η v)),
          (memLp_cross k hXi hD hfin hsep η u).coeFn_toLp,
          (memLp_cross k hXi hD hfin hsep η v).coeFn_toLp,
          ae_restrict_mem hXi] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold helmholtzVolumeRaw
        have hcongr : (fun y : R3 => helmholtzGreen3D k (x - y) * ((η : L2R 3) y * (u + v) y))
            =ᵐ[(volume : Measure R3).restrict Xj]
            fun y : R3 =>
              helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y) +
              helmholtzGreen3D k (x - y) * ((η : L2R 3) y * v y) := by
          filter_upwards [Lp.coeFn_add u v] with y hy
          rw [hy, Pi.add_apply]; ring
        rw [integral_congr_ae hcongr,
          integral_add (integrable_cross_and_norm_le k hD hfin η u (hsep x hx)).1
            (integrable_cross_and_norm_le k hD hfin η v (hsep x hx)).1, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_cross k hXi hD hfin hsep η (c • u)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_cross k hXi hD hfin hsep η u).toLp (helmholtzVolumeRaw k η u)),
          (memLp_cross k hXi hD hfin hsep η u).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        unfold helmholtzVolumeRaw
        have hcongr : (fun y : R3 => helmholtzGreen3D k (x - y) * ((η : L2R 3) y * (c • u) y))
            =ᵐ[(volume : Measure R3).restrict Xj]
            fun y : R3 => c * (helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)) := by
          filter_upwards [Lp.coeFn_smul c u] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul, smul_eq_mul]; ring }
    (k ^ 2 * l1Mass Xj (η : L2R 3) / (4 * Real.pi * D))
    fun u => by
      change ‖(memLp_cross k hXi hD hfin hsep η u).toLp (helmholtzVolumeRaw k η u)‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_exponent_top (aestronglyMeasurable_cross k η u)]
      have hae : ∀ᵐ x ∂((volume : Measure R3).restrict Xi), ‖helmholtzVolumeRaw k η u x‖ ≤
          k ^ 2 * l1Mass Xj (η : L2R 3) / (4 * Real.pi * D) * ‖u‖ := by
        filter_upwards [ae_restrict_mem hXi] with x hx
        exact norm_helmholtzVolumeRaw_cross_le k hD hfin η u (hsep x hx)
      have hle := eLpNormEssSup_le_of_ae_bound hae
      have hnn : 0 ≤ k ^ 2 * l1Mass Xj (η : L2R 3) / (4 * Real.pi * D) * ‖u‖ := by
        have := l1Mass_nonneg Xj (η : L2R 3); positivity
      calc (eLpNormEssSup (helmholtzVolumeRaw k η u) ((volume : Measure R3).restrict Xi)).toReal
          ≤ (ENNReal.ofReal (k ^ 2 * l1Mass Xj (η : L2R 3) / (4 * Real.pi * D) * ‖u‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = k ^ 2 * l1Mass Xj (η : L2R 3) / (4 * Real.pi * D) * ‖u‖ :=
            ENNReal.toReal_ofReal hnn

theorem crossCouplingOp_coeFn (hXi : MeasurableSet Xi) (hD : 0 < D) (hfin : volume Xj ≠ ∞)
    (hsep : ∀ x ∈ Xi, ∀ y ∈ Xj, D ≤ dist x y) (η : SupportedL2 Xj hXj) (u : LInfR3 Xj) :
    (crossCouplingOp k hXi hD hfin hsep η u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict Xi]
      helmholtzVolumeRaw k η u := by
  simp only [crossCouplingOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_cross k hXi hD hfin hsep η u).coeFn_toLp

/-- **`O(D⁻¹)` inter-object coupling**:
`‖T_{ij}(η)‖_{L^∞(Xⱼ) → L^∞(Xᵢ)} ≤ k² ‖η‖_{L¹(Xⱼ)} / (4πD)`. -/
theorem norm_crossCouplingOp_le (hXi : MeasurableSet Xi) (hD : 0 < D) (hfin : volume Xj ≠ ∞)
    (hsep : ∀ x ∈ Xi, ∀ y ∈ Xj, D ≤ dist x y) (η : SupportedL2 Xj hXj) :
    ‖crossCouplingOp k hXi hD hfin hsep η‖ ≤ k ^ 2 * l1Mass Xj (η : L2R 3) / (4 * Real.pi * D) := by
  have := l1Mass_nonneg Xj (η : L2R 3)
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end CrossCoupling

/-! ### Section 4: The concrete cluster Lippmann–Schwinger system -/

section Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℝ) {D R : ℝ} {X : ι → Set R3}

/-- **Cluster block operator** on `Π i, L^∞(Xᵢ)`: self-interaction `helmholtzVolumeOp` on each
object plus the inter-object couplings `crossCouplingOp`. -/
def clusterOp (hX : ∀ i, MeasurableSet (X i)) (hR : 0 < R)
    (hsub : ∀ i, X i ⊆ closedBall (0 : R3) R) (hD : 0 < D) (hfin : ∀ i, volume (X i) ≠ ∞)
    (hsep : IsSeparated D X) (η : ∀ i, SupportedL2 (X i) (hX i)) :
    (∀ i, LInfR3 (X i)) →L[ℂ] (∀ i, LInfR3 (X i)) :=
  blockDiag (fun i => helmholtzVolumeOp k (hX i) hR (hsub i) (η i)) +
    blockOffDiag (E := fun i => LInfR3 (X i)) fun i j =>
      if h : i = j then 0 else
        crossCouplingOp k (hX i) hD (hfin j) (fun x hx y hy => hsep i j h x hx y hy) (η j)

/-- **Concrete cluster Lippmann–Schwinger theorem.** If `‖ηᵢ‖₂ ≤ m`, `‖ηⱼ‖_{L¹(Xⱼ)} ≤ m₁` and
`a + (J - 1) c < 1` with `a = k² √(R / 2π) m`, `c = k² m₁ / (4 π D)`, then the cluster system
`u = f + clusterOp u` has a unique solution, `‖u‖ ≤ ‖f‖ / (1 - a - (J - 1) c)`, and it differs
from the isolated-object fields `vᵢ = fᵢ + Vᵢ(ηᵢ) vᵢ` by at most
`(J - 1) c ‖f‖ / ((1 - a)(1 - a - (J - 1) c))`. -/
theorem cluster_blockLS (hX : ∀ i, MeasurableSet (X i)) (hR : 0 < R)
    (hsub : ∀ i, X i ⊆ closedBall (0 : R3) R) (hD : 0 < D) (hfin : ∀ i, volume (X i) ≠ ∞)
    (hsep : IsSeparated D X) (η : ∀ i, SupportedL2 (X i) (hX i)) {m m₁ : ℝ} (hm : 0 ≤ m)
    (hm₁ : 0 ≤ m₁) (hη : ∀ i, ‖η i‖ ≤ m) (hη₁ : ∀ i, l1Mass (X i) (η i : L2R 3) ≤ m₁)
    (hsmall : k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * m +
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (k ^ 2 * m₁ / (4 * Real.pi * D)) < 1)
    (f : ∀ i, LInfR3 (X i)) :
    ∃ u : ∀ i, LInfR3 (X i),
      (u = f + clusterOp k hX hR hsub hD hfin hsep η u ∧
        ∀ w, w = f + clusterOp k hX hR hsub hD hfin hsep η w → w = u) ∧
      ‖u‖ ≤ ‖f‖ / (1 - (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * m +
        ((Fintype.card ι - 1 : ℕ) : ℝ) * (k ^ 2 * m₁ / (4 * Real.pi * D)))) ∧
      ∀ v : ∀ i, LInfR3 (X i),
        (∀ i, v i = f i + helmholtzVolumeOp k (hX i) hR (hsub i) (η i) (v i)) →
        ‖u - v‖ ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * (k ^ 2 * m₁ / (4 * Real.pi * D)) * ‖f‖ /
          ((1 - k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * m) *
            (1 - k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * m -
              ((Fintype.card ι - 1 : ℕ) : ℝ) * (k ^ 2 * m₁ / (4 * Real.pi * D)))) := by
  have hA : ∀ i, ‖helmholtzVolumeOp k (hX i) hR (hsub i) (η i)‖ ≤
      k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * m := fun i =>
    (norm_helmholtzVolumeOp_le k (hX i) hR (hsub i) (η i)).trans (by gcongr; exact hη i)
  have hC : ∀ i j, i ≠ j →
      ‖(if h : i = j then (0 : LInfR3 (X j) →L[ℂ] LInfR3 (X i)) else
        crossCouplingOp k (hX i) hD (hfin j) (fun x hx y hy => hsep i j h x hx y hy) (η j))‖ ≤
        k ^ 2 * m₁ / (4 * Real.pi * D) := by
    intro i j hij
    simp only [hij, ↓reduceDIte]
    exact (norm_crossCouplingOp_le k (hX i) hD (hfin j) _ (η j)).trans (by gcongr; exact hη₁ j)
  exact blockLS (E := fun i => LInfR3 (X i)) _ _ (by positivity) (by positivity) hA hC hsmall f

/-- The cluster decoupling error bound is `O(D⁻¹)`: it tends to `0` as the separation grows. -/
theorem tendsto_cluster_decoupling_bound (J : ℕ) {a m₁ F : ℝ} (ha : a < 1) :
    Tendsto (fun D : ℝ => (J : ℝ) * (k ^ 2 * m₁ / (4 * Real.pi * D)) * F /
      ((1 - a) * (1 - a - (J : ℝ) * (k ^ 2 * m₁ / (4 * Real.pi * D))))) atTop (𝓝 0) := by
  have hc : Tendsto (fun D : ℝ => k ^ 2 * m₁ / (4 * Real.pi * D)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun D : ℝ => (4 * Real.pi * D)) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    simpa using (tendsto_inv_atTop_zero.comp h1).const_mul (k ^ 2 * m₁) |>.congr
      (fun D => by simp [div_eq_mul_inv])
  have hnum : Tendsto (fun D : ℝ => (J : ℝ) * (k ^ 2 * m₁ / (4 * Real.pi * D)) * F) atTop
      (𝓝 ((J : ℝ) * 0 * F)) := (hc.const_mul _).mul_const _
  have hden : Tendsto (fun D : ℝ => (1 - a) * (1 - a - (J : ℝ) * (k ^ 2 * m₁ / (4 * Real.pi * D))))
      atTop (𝓝 ((1 - a) * (1 - a - (J : ℝ) * 0))) :=
    ((tendsto_const_nhds.sub (hc.const_mul _))).const_mul _
  have hne : (1 - a) * (1 - a - (J : ℝ) * 0) ≠ 0 := by
    have : 1 - a ≠ 0 := by linarith
    simpa using mul_ne_zero this this
  have h := hnum.div hden hne
  rw [mul_zero, zero_mul, zero_div] at h
  exact h

end Cluster

/-! ### Section 5: Point-scatterer Foldy–Lax clusters and exact closed-form inversion -/

section FoldyLax

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℝ)

/-- Foldy–Lax coupling operator for point scatterers at `p` with strengths `τ`:
`(L u)ᵢ = Σ_{j ≠ i} G_k(pᵢ - pⱼ) τⱼ uⱼ`. -/
def foldyLaxOp (p : ι → R3) (τ : ι → ℂ) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  blockOffDiag (E := fun _ => ℂ) fun i j =>
    (helmholtzGreen3D k (p i - p j) * τ j) • ContinuousLinearMap.id ℂ ℂ

theorem foldyLaxOp_apply (p : ι → R3) (τ : ι → ℂ) (u : ι → ℂ) (i : ι) :
    foldyLaxOp k p τ u i =
      ∑ j ∈ Finset.univ.erase i, helmholtzGreen3D k (p i - p j) * τ j * u j := by
  simp [foldyLaxOp, blockOffDiag_apply, mul_assoc]

/-- Foldy–Lax coupling ratio `q = (J - 1) t / (4 π D)`. -/
def foldyLaxRatio (J : ℕ) (t D : ℝ) : ℝ := ((J - 1 : ℕ) : ℝ) * (t / (4 * Real.pi * D))

theorem norm_foldyLaxOp_le {p : ι → R3} {τ : ι → ℂ} {t D : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (hτ : ∀ j, ‖τ j‖ ≤ t) (hsep : ∀ i j, i ≠ j → D ≤ dist (p i) (p j)) :
    ‖foldyLaxOp k p τ‖ ≤ foldyLaxRatio (Fintype.card ι) t D := by
  unfold foldyLaxOp foldyLaxRatio
  refine norm_blockOffDiag_le (E := fun _ => ℂ) _ (by positivity) fun i j hij => ?_
  calc ‖(helmholtzGreen3D k (p i - p j) * τ j) • ContinuousLinearMap.id ℂ ℂ‖
      ≤ ‖helmholtzGreen3D k (p i - p j) * τ j‖ * ‖ContinuousLinearMap.id ℂ ℂ‖ :=
        ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ (4 * Real.pi * D)⁻¹ * t * 1 := by
        rw [norm_mul]
        gcongr
        · exact norm_helmholtzGreen3D_sub_le k hD (hsep i j hij)
        · exact hτ j
        · exact ContinuousLinearMap.norm_id_le
    _ = t / (4 * Real.pi * D) := by rw [div_eq_mul_inv]; ring

/-- **Foldy–Lax solvability**: unique self-consistent exciting fields, with
`‖u - f‖ ≤ q ‖f‖ / (1 - q)` (Born error of the fields). -/
theorem foldyLax_existsUnique {p : ι → R3} {τ : ι → ℂ} {t D : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (hτ : ∀ j, ‖τ j‖ ≤ t) (hsep : ∀ i j, i ≠ j → D ≤ dist (p i) (p j))
    (hq : foldyLaxRatio (Fintype.card ι) t D < 1) (f : ι → ℂ) :
    ∃ u : ι → ℂ, (u = f + foldyLaxOp k p τ u ∧ ∀ w, w = f + foldyLaxOp k p τ w → w = u) ∧
      ‖u - f‖ ≤ foldyLaxRatio (Fintype.card ι) t D * ‖f‖ /
        (1 - foldyLaxRatio (Fintype.card ι) t D) := by
  have hT := norm_foldyLaxOp_le k hD ht hτ hsep
  obtain ⟨u, hu, huniq⟩ := existsUnique_fixedPoint _ (hT.trans_lt hq) f
  refine ⟨u, ⟨hu, huniq⟩, ?_⟩
  have hv : f = f + (0 : (ι → ℂ) →L[ℂ] (ι → ℂ)) f := by simp
  have hu' : u = f + ((0 : (ι → ℂ) →L[ℂ] (ι → ℂ)) + foldyLaxOp k p τ) u := by simpa using hu
  have h := norm_sub_decoupled_le 0 (foldyLaxOp k p τ) (a := 0) (by simp) hT (by linarith) hu' hv
  simpa using h

/-- Far-field amplitude of a point cluster: `A(ω) = Σᵢ e^{-i k ⟨ω, pᵢ⟩} τᵢ uᵢ`. -/
def pointFarField (p : ι → R3) (τ u : ι → ℂ) (ω : R3) : ℂ :=
  ∑ i, planeWaveFun k (-ω) (p i) * (τ i * u i)

/-- **Born far-field error of a point cluster is `O(D⁻¹)`**:
`|A(ω) - A_Born(ω)| ≤ J t q / (1 - q)` when `‖f‖ ≤ 1`. -/
theorem norm_pointFarField_sub_born_le {p : ι → R3} {τ : ι → ℂ} {t D : ℝ} (hD : 0 < D)
    (ht : 0 ≤ t) (hτ : ∀ j, ‖τ j‖ ≤ t) (hsep : ∀ i j, i ≠ j → D ≤ dist (p i) (p j))
    (hq : foldyLaxRatio (Fintype.card ι) t D < 1) {f u : ι → ℂ} (hf : ‖f‖ ≤ 1)
    (hu : u = f + foldyLaxOp k p τ u) (ω : R3) :
    ‖pointFarField k p τ u ω - pointFarField k p τ f ω‖ ≤
      Fintype.card ι * t * (foldyLaxRatio (Fintype.card ι) t D /
        (1 - foldyLaxRatio (Fintype.card ι) t D)) := by
  set q := foldyLaxRatio (Fintype.card ι) t D
  have hq0 : 0 ≤ q := by unfold q foldyLaxRatio; positivity
  obtain ⟨u', ⟨hu', huniq⟩, hbd⟩ := foldyLax_existsUnique k hD ht hτ hsep hq f
  have huu : u = u' := huniq u hu
  have hdiff : ‖u - f‖ ≤ q / (1 - q) := by
    rw [huu]
    refine hbd.trans ?_
    rw [mul_div_assoc]
    calc q * (‖f‖ / (1 - q)) ≤ q * (1 / (1 - q)) := by gcongr
      _ = q / (1 - q) := by ring
  unfold pointFarField
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ i, (planeWaveFun k (-ω) (p i) * (τ i * u i) - planeWaveFun k (-ω) (p i) * (τ i * f i))‖
      ≤ ∑ i, ‖planeWaveFun k (-ω) (p i) * (τ i * u i) -
          planeWaveFun k (-ω) (p i) * (τ i * f i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, t * (q / (1 - q)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_sub, ← mul_sub, norm_mul, norm_planeWaveFun, one_mul, norm_mul]
        have hui : ‖u i - f i‖ ≤ ‖u - f‖ := norm_le_pi_norm (u - f) i
        exact mul_le_mul (hτ i) (hui.trans hdiff) (norm_nonneg _) ht
    _ = Fintype.card ι * t * (q / (1 - q)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Denominator of the Foldy–Lax inversion: `u_inc(pᵢ) + Σ_{j ≠ i} G_k(pᵢ - pⱼ) sⱼ`. -/
def foldyLaxDenom (p : ι → R3) (f s : ι → ℂ) (i : ι) : ℂ :=
  f i + ∑ j ∈ Finset.univ.erase i, helmholtzGreen3D k (p i - p j) * s j

/-- Closed-form Foldy–Lax inversion of strengths from effective amplitudes `s`. -/
def foldyLaxInvert (p : ι → R3) (f s : ι → ℂ) (i : ι) : ℂ := s i / foldyLaxDenom k p f s i

theorem foldyLaxDenom_eq {p : ι → R3} {τ f u : ι → ℂ} (hu : u = f + foldyLaxOp k p τ u)
    (i : ι) : foldyLaxDenom k p f (fun j => τ j * u j) i = u i := by
  have h := congrFun hu i
  rw [Pi.add_apply, foldyLaxOp_apply] at h
  rw [foldyLaxDenom]
  conv_rhs => rw [h]
  simp only [mul_assoc]

/-- **Exact closed-form block inversion (Foldy–Lax)**: if `u` solves the Foldy–Lax system and
`uᵢ ≠ 0`, the strength is `τᵢ = sᵢ / (u_inc(pᵢ) + Σ_{j ≠ i} G_k(pᵢ - pⱼ) sⱼ)`, `s = τ u`. -/
theorem foldyLaxInvert_eq {p : ι → R3} {τ f u : ι → ℂ} (hu : u = f + foldyLaxOp k p τ u)
    {i : ι} (hui : u i ≠ 0) : foldyLaxInvert k p f (fun j => τ j * u j) i = τ i := by
  rw [foldyLaxInvert, foldyLaxDenom_eq k hu i]
  field_simp

/-- The exciting fields stay away from zero when `q < 1/2` and `|fᵢ| = 1`:
`|uᵢ| ≥ 1 - q / (1 - q) > 0`. -/
theorem norm_foldyLax_field_ge {p : ι → R3} {τ : ι → ℂ} {t D : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (hτ : ∀ j, ‖τ j‖ ≤ t) (hsep : ∀ i j, i ≠ j → D ≤ dist (p i) (p j))
    (hq : foldyLaxRatio (Fintype.card ι) t D < 1) {f u : ι → ℂ} (hf : ∀ i, ‖f i‖ = 1)
    (hu : u = f + foldyLaxOp k p τ u) (i : ι) :
    1 - foldyLaxRatio (Fintype.card ι) t D / (1 - foldyLaxRatio (Fintype.card ι) t D) ≤
      ‖u i‖ := by
  set q := foldyLaxRatio (Fintype.card ι) t D
  obtain ⟨u', ⟨_, huniq⟩, hbd⟩ := foldyLax_existsUnique k hD ht hτ hsep hq f
  have huu : u = u' := huniq u hu
  have hf1 : ‖f‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hf i).le
  have hq0 : 0 ≤ q := by unfold q foldyLaxRatio; positivity
  have hdiff : ‖u i - f i‖ ≤ q / (1 - q) := by
    refine (norm_le_pi_norm (u - f) i).trans ?_
    rw [huu]
    refine hbd.trans ?_
    rw [mul_div_assoc]
    calc q * (‖f‖ / (1 - q)) ≤ q * (1 / (1 - q)) := by gcongr
      _ = q / (1 - q) := by ring
  have h := norm_sub_norm_le (f i) (f i - u i)
  rw [sub_sub_cancel, hf i, norm_sub_rev] at h
  linarith

/-- **Stability of the closed-form inversion**: if `‖s' - s‖_∞ ≤ δ` with `s = τ u`, then
`|τ'ᵢ - τᵢ| ≤ (δ + |τᵢ| (J - 1) δ / (4πD)) / |den'ᵢ|`. -/
theorem norm_foldyLaxInvert_sub_le {p : ι → R3} {τ f u s' : ι → ℂ} {D δ : ℝ} (hD : 0 < D)
    (hsep : ∀ i j, i ≠ j → D ≤ dist (p i) (p j)) (hu : u = f + foldyLaxOp k p τ u)
    (hs' : ∀ j, ‖s' j - τ j * u j‖ ≤ δ) {i : ι}
    (hden : foldyLaxDenom k p f s' i ≠ 0) :
    ‖foldyLaxInvert k p f s' i - τ i‖ ≤
      (δ + ‖τ i‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) * δ / (4 * Real.pi * D))) /
        ‖foldyLaxDenom k p f s' i‖ := by
  set d' := foldyLaxDenom k p f s' i
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hs' i)
  have hdd : ‖u i - d'‖ ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * δ / (4 * Real.pi * D) := by
    rw [← foldyLaxDenom_eq k hu i]
    unfold d' foldyLaxDenom
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.univ.erase i, (helmholtzGreen3D k (p i - p j) * (τ j * u j) -
          helmholtzGreen3D k (p i - p j) * s' j)‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖helmholtzGreen3D k (p i - p j) * (τ j * u j) -
          helmholtzGreen3D k (p i - p j) * s' j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, (4 * Real.pi * D)⁻¹ * δ := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← mul_sub, norm_mul, norm_sub_rev]
          exact mul_le_mul (norm_helmholtzGreen3D_sub_le k hD
            (hsep i j (Finset.ne_of_mem_erase hj).symm)) (hs' j) (norm_nonneg _) (by positivity)
      _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * δ / (4 * Real.pi * D) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            nsmul_eq_mul, div_eq_mul_inv]
          ring
  have hrep : foldyLaxInvert k p f s' i - τ i = ((s' i - τ i * u i) + τ i * (u i - d')) / d' := by
    have e : foldyLaxInvert k p f s' i = s' i / d' := rfl
    rw [e, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
    ring
  rw [hrep, norm_div]
  gcongr
  calc ‖s' i - τ i * u i + τ i * (u i - d')‖ ≤ ‖s' i - τ i * u i‖ + ‖τ i * (u i - d')‖ :=
        norm_add_le _ _
    _ ≤ δ + ‖τ i‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) * δ / (4 * Real.pi * D)) := by
        rw [norm_mul]; gcongr; exact hs' i

omit [DecidableEq ι] in
/-- **Effective amplitudes from far-field data**: if the far-field map `Φ` (amplitudes ↦ data at
finitely many directions) has a left inverse `Ψ`, noisy data give amplitudes within
`‖Ψ‖ ‖a' - Φ s‖`. -/
theorem norm_leftInverse_apply_sub_le {M : Type*} [Fintype M]
    (Φ : (ι → ℂ) →L[ℂ] (M → ℂ)) (Ψ : (M → ℂ) →L[ℂ] (ι → ℂ))
    (hΨ : Ψ.comp Φ = ContinuousLinearMap.id ℂ (ι → ℂ)) (s : ι → ℂ) (a' : M → ℂ) :
    ‖Ψ a' - s‖ ≤ ‖Ψ‖ * ‖a' - Φ s‖ := by
  have hs : Ψ (Φ s) = s := by
    simpa using congrArg (fun T : (ι → ℂ) →L[ℂ] (ι → ℂ) => T s) hΨ
  calc ‖Ψ a' - s‖ = ‖Ψ (a' - Φ s)‖ := by rw [map_sub, hs]
    _ ≤ ‖Ψ‖ * ‖a' - Φ s‖ := Ψ.le_opNorm _

end FoldyLax

/-! ### Section 6: Witness -/

section Witness

/-- Two unit-strength point scatterers at distance `D = 1` with `k = 1`: the coupling ratio is
`1 / (4π) < 1/2`, the Foldy–Lax system is uniquely solvable, every exciting field is nonzero,
and the closed-form inversion recovers both strengths exactly. -/
theorem foldyLax_pair_witness (p : Fin 2 → R3) (hp : dist (p 0) (p 1) = 1) (f : Fin 2 → ℂ)
    (hf : ∀ i, ‖f i‖ = 1) :
    foldyLaxRatio 2 1 1 < 1 / 2 ∧
    ∃ u : Fin 2 → ℂ, u = f + foldyLaxOp 1 p (fun _ => 1) u ∧
      ∀ i, u i ≠ 0 ∧ foldyLaxInvert 1 p f (fun j => (fun _ => (1 : ℂ)) j * u j) i = 1 := by
  have hq : foldyLaxRatio 2 1 1 = 1 / (4 * Real.pi) := by
    unfold foldyLaxRatio; norm_num
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hq2 : foldyLaxRatio 2 1 1 < 1 / 2 := by
    rw [hq, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsep : ∀ i j : Fin 2, i ≠ j → (1 : ℝ) ≤ dist (p i) (p j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [dist_comm]
  have hτ : ∀ j : Fin 2, ‖(fun _ => (1 : ℂ)) j‖ ≤ 1 := fun _ => by simp
  have hq1 : foldyLaxRatio (Fintype.card (Fin 2)) 1 1 < 1 := by
    rw [Fintype.card_fin]; linarith
  obtain ⟨u, ⟨hu, _⟩, _⟩ :=
    foldyLax_existsUnique 1 one_pos zero_le_one hτ hsep hq1 f
  refine ⟨hq2, u, hu, fun i => ?_⟩
  have hge := norm_foldyLax_field_ge 1 one_pos zero_le_one hτ hsep hq1 hf hu i
  rw [Fintype.card_fin] at hge
  have hpos : 0 < 1 - foldyLaxRatio 2 1 1 / (1 - foldyLaxRatio 2 1 1) := by
    have h0 : 0 ≤ foldyLaxRatio 2 1 1 := by unfold foldyLaxRatio; positivity
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hui : u i ≠ 0 := norm_pos_iff.mp (hpos.trans_le hge)
  exact ⟨hui, foldyLaxInvert_eq 1 hu hui⟩

end Witness

end MathlibExt.Analysis.Scattering.MultiObjectClusterTomography3D
