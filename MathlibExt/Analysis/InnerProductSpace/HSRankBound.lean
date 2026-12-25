/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import MathlibExt.Analysis.InnerProductSpace.CompactSelfAdjointFiniteEigenvalues
import MathlibExt.Analysis.InnerProductSpace.CompactSelfAdjointNormEigenvalue

/-!
# Hilbert–Schmidt = small + finite rank, with a bound on the rank

Let `A : H →L[𝕜] G` be a bounded operator between Hilbert spaces with a *Bessel bound* `M`:
for every finite orthonormal family `v` in `H`, `∑ⱼ ‖A vⱼ‖² ≤ M` (`BesselBound A M`). This is
the Hilbert–Schmidt bound `‖A‖²_{𝔖₂} ≤ M` in the form that does not choose a basis; it follows
from `∑ᵢ ‖A† bᵢ‖² ≤ M` over any Hilbert basis `b` of `G` (`besselBound_of_hilbertBasis_adjoint`),
and for an integral operator it follows from Bessel's inequality pointwise in the output variable.

Results (RC1 rung 2, positive tail, piece PT1; arXiv 2612.17170v3 §3, step (d)):

* `finrank_le_of_besselBound`: if `ε² ‖x‖² ≤ ‖A x‖²` on a finite-dimensional subspace `V`, then
  `ε² · dim V ≤ M`.
* `exists_spectral_split`: if moreover `A` is compact and `δ > 0`, there is a finite-dimensional
  subspace `E`, invariant under `T = A† A`, with `δ · dim E ≤ M`, `δ ‖x‖² ≤ ‖A x‖²` on `E`, and
  `‖T - P_E T P_E‖ ≤ δ`, where `P_E` is the orthogonal projection on `E`; `P_E` commutes with `T`.
  So `T = F + N` with `F = P_E T P_E` self-adjoint of rank `≤ M/δ` and `‖N‖ ≤ δ`. `E` plays the
  role of the spectral subspace `1_{[δ,∞)}(T)`, which continuous functional calculus does not
  provide.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.InnerProductSpace.HSRankBound

open ContinuousLinearMap _root_.InnerProductSpace Module RCLike
open scoped _root_.InnerProductSpace ComplexConjugate

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- `A` has Hilbert–Schmidt norm squared at most `M`, tested on finite orthonormal families. -/
def BesselBound (A : H →L[𝕜] G) (M : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → H), Orthonormal 𝕜 v → ∑ j, ‖A (v j)‖ ^ 2 ≤ M

omit [CompleteSpace G] in
/-- Parseval for a Hilbert basis, squared-norm form. -/
theorem hasSum_norm_inner_sq {ι : Type*} (b : HilbertBasis ι 𝕜 G) (x : G) :
    HasSum (fun i => ‖⟪b i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL (reCLM : 𝕜 →L[ℝ] ℝ)
  simp only [reCLM_apply] at h
  convert h using 1
  · ext i
    rw [inner_mul_symm_re_eq_norm, norm_mul, ← inner_conj_symm x (b i), RCLike.norm_conj, sq]
  · rw [inner_self_eq_norm_sq]

/-- The Hilbert–Schmidt sum over a Hilbert basis of the target bounds the adjoint side:
if `∑_{i ∈ s} ‖A† bᵢ‖² ≤ M` for every finite `s`, then `BesselBound A M`. -/
theorem besselBound_of_hilbertBasis_adjoint {ι : Type*} (b : HilbertBasis ι 𝕜 G)
    (A : H →L[𝕜] G) {M : ℝ} (hM : ∀ s : Finset ι, ∑ i ∈ s, ‖adjoint A (b i)‖ ^ 2 ≤ M) :
    BesselBound A M := by
  intro n v hv
  -- `‖A vⱼ‖² = ∑ᵢ |⟨bᵢ, A vⱼ⟩|² = ∑ᵢ |⟨A† bᵢ, vⱼ⟩|²`
  have hj : ∀ j, HasSum (fun i => ‖⟪adjoint A (b i), v j⟫_𝕜‖ ^ 2) (‖A (v j)‖ ^ 2) := by
    intro j
    convert hasSum_norm_inner_sq b (A (v j)) using 2 with i
    rw [adjoint_inner_left]
  have hsum := hasSum_sum (s := Finset.univ) (fun j _ => hj j)
  rw [← hsum.tsum_eq]
  -- Bessel in `H` for each `i`
  have hB : ∀ i, ∑ j, ‖⟪adjoint A (b i), v j⟫_𝕜‖ ^ 2 ≤ ‖adjoint A (b i)‖ ^ 2 := by
    intro i
    have := hv.sum_inner_products_le (adjoint A (b i)) (s := Finset.univ)
    simpa only [norm_inner_symm] using this
  refine tsum_le_of_sum_le' (by simpa using hM ∅) fun s => ?_
  exact (Finset.sum_le_sum fun i _ => hB i).trans (hM s)

/-- The same bound, read on the domain side. -/
theorem besselBound_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι 𝕜 H)
    (A : H →L[𝕜] G) {M : ℝ} (hM : ∀ s : Finset ι, ∑ i ∈ s, ‖A (b i)‖ ^ 2 ≤ M) :
    BesselBound (adjoint A) M :=
  besselBound_of_hilbertBasis_adjoint b (adjoint A) (by simpa only [adjoint_adjoint] using hM)

omit [CompleteSpace H] [CompleteSpace G] in
/-- **Rank bound.** If `A` has Bessel bound `M` and `ε² ‖x‖² ≤ ‖A x‖²` on a finite-dimensional
subspace `V`, then `ε² · dim V ≤ M`. -/
theorem finrank_le_of_besselBound {A : H →L[𝕜] G} {M : ℝ} (hA : BesselBound A M)
    (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] {c : ℝ}
    (hlow : ∀ x ∈ V, c * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2) :
    c * finrank 𝕜 V ≤ M := by
  set b := stdOrthonormalBasis 𝕜 V
  have hb : Orthonormal 𝕜 (fun j => (b j : H)) := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  have h := hA _ _ hb
  have hlow' : ∀ j, c ≤ ‖A (b j : H)‖ ^ 2 := by
    intro j
    have := hlow _ (b j).2
    rwa [show ‖((b j : V) : H)‖ = 1 from hb.1 j, one_pow, mul_one] at this
  calc c * finrank 𝕜 V = ∑ _j : Fin (finrank 𝕜 V), c := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun j _ => hlow' j
    _ ≤ M := h

/-- `re ⟪x, A† A x⟫ = ‖A x‖²`. -/
theorem re_inner_adjoint_comp_self (A : H →L[𝕜] G) (x : H) :
    re ⟪x, (adjoint A ∘L A) x⟫_𝕜 = ‖A x‖ ^ 2 := by
  rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq]

/-! ### Compression lemmas

The three private lemmas below are copied verbatim from
`MathlibExt.Analysis.InnerProductSpace.CompactSelfAdjointFiniteRankApprox` (where they are private),
as is the eigenspace construction in `exists_spectral_split`. -/

omit [CompleteSpace H] in
/-- The span of a finite family of eigenspaces is invariant under `T`:
every eigenspace is invariant, and the span of invariant subspaces is
invariant. -/
private theorem map_eigenspace_iSup_le {T : H →L[𝕜] H} {s : Finset 𝕜} :
    Submodule.map (T : H →ₗ[𝕜] H)
        (⨆ μ ∈ s, Module.End.eigenspace (T : H →ₗ[𝕜] H) μ) ≤
      ⨆ μ ∈ s, Module.End.eigenspace (T : H →ₗ[𝕜] H) μ := by
  rw [Submodule.map_iSup]
  apply iSup_le
  intro μ
  rw [Submodule.map_iSup]
  apply iSup_le
  intro hμ
  apply le_trans _ (le_iSup _ μ)
  apply le_trans _ (le_iSup _ hμ)
  rintro y ⟨x, hx, rfl⟩
  have hxT : (T : H →ₗ[𝕜] H) x = μ • x := Module.End.mem_eigenspace_iff.mp hx
  rw [hxT]
  exact Submodule.smul_mem _ _ hx

/-- If a subspace `E` is invariant under a self-adjoint operator `T`, then
its orthogonal complement is invariant too. -/
private theorem orthogonalComplement_invariant {T : H →L[𝕜] H} (hT : IsSelfAdjoint T)
    {E : Submodule 𝕜 H} (hE : ∀ x ∈ E, T x ∈ E) :
    ∀ v ∈ Eᗮ, T v ∈ Eᗮ := by
  have hsym : (T : H →ₗ[𝕜] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  intro v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  have hTu : T u ∈ E := hE u hu
  have h0 : @inner 𝕜 H _ (T u) v = 0 := hv (T u) hTu
  have h0' : @inner 𝕜 H _ ((T : H →ₗ[𝕜] H) u) v = 0 := h0
  rw [hsym u v] at h0'
  exact h0'

/-- The norm of the compression of `T` to the orthogonal complement of a
subspace `E` is at most `ε`, provided every eigenvalue of `T` of modulus at
least `ε` has its eigenspace contained in `E`. Otherwise the
norm-attained eigenvalue of the compression would be such an eigenvalue,
with an eigenvector in `Eᗮ ∩ E = ⊥`. -/
private theorem norm_compression_le {T : H →L[𝕜] H} (hT : IsSelfAdjoint T)
    (hc : IsCompactOperator (T : H → H)) {ε : ℝ} (hε : 0 < ε)
    {E : Submodule 𝕜 H} [E.HasOrthogonalProjection]
    (hEgen : ∀ μ : 𝕜, Module.End.HasEigenvalue (T : H →ₗ[𝕜] H) μ → ε ≤ ‖μ‖ →
      Module.End.eigenspace (T : H →ₗ[𝕜] H) μ ≤ E)
    (hEinv : ∀ x ∈ E, T x ∈ E) :
    ‖Eᗮ.starProjection ∘L T ∘L Eᗮ.starProjection‖ ≤ ε := by
  classical
  set Q : H →L[𝕜] H := Eᗮ.starProjection with hQdef
  set C : H →L[𝕜] H := Q ∘L T ∘L Q with hCdef
  have hCsa : IsSelfAdjoint C := hT.conj_starProjection Eᗮ
  have hCcomp : IsCompactOperator (C : H → H) := by
    have h1 : IsCompactOperator ((T : H → H) ∘ (Q : H → H)) := hc.comp_clm Q
    have h2 : IsCompactOperator ((Q : H → H) ∘ ((T : H → H) ∘ (Q : H → H))) :=
      h1.continuous_comp Q.continuous
    simpa [C, ContinuousLinearMap.coe_comp, Function.comp_assoc] using h2
  by_contra hgt
  push Not at hgt
  have hC0 : C ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hgt
    exact absurd hgt (not_lt_of_ge (le_of_lt hε))
  obtain ⟨μ, hμ0, hμnorm, heig⟩ :=
    CompactSelfAdjointNormEigenvalue.exists_hasEigenvalue_norm_eq C hCsa hCcomp hC0
  obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
  have hvC : C v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
  have hv_orth : v ∈ Eᗮ := by
    have hCv : C v ∈ Eᗮ := by
      have hmem : C v ∈ LinearMap.range (Q : H →ₗ[𝕜] H) :=
        ⟨T (Q v), by simp [C]⟩
      rwa [Submodule.range_starProjection] at hmem
    have hv_eq : v = (μ⁻¹ : 𝕜) • C v := by
      rw [hvC, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
    rw [hv_eq]
    exact Submodule.smul_mem _ _ hCv
  have hQv : Q v = v := Submodule.starProjection_eq_self_iff.mpr hv_orth
  have hTv_orth : T v ∈ Eᗮ :=
    orthogonalComplement_invariant hT hEinv v hv_orth
  have hQTv : Q (T v) = T v := Submodule.starProjection_eq_self_iff.mpr hTv_orth
  have hTv : T v = μ • v := by
    have h1 : C v = Q (T v) := by simp [C, hQv]
    rw [h1, hQTv] at hvC
    exact hvC
  have hμT : Module.End.HasEigenvalue (T : H →ₗ[𝕜] H) μ :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hTv, hv_ne⟩
  have hμε : ε ≤ ‖μ‖ := by rw [hμnorm]; exact le_of_lt hgt
  have hvE : v ∈ E := hEgen μ hμT hμε (Module.End.mem_eigenspace_iff.mpr hTv)
  have hvbot : v ∈ E ⊓ Eᗮ := ⟨hvE, hv_orth⟩
  rw [Submodule.inf_orthogonal_eq_bot] at hvbot
  exact hv_ne ((Submodule.mem_bot 𝕜).mp hvbot)

/-- **Spectral split with a rank bound.** For compact `A` with Bessel bound `M` and `δ > 0`,
there is a finite-dimensional `T`-invariant subspace `E` (`T = A† A`) with `δ · dim E ≤ M`,
`δ ‖x‖² ≤ ‖A x‖²` on `E`, `P_E T = T P_E`, and `‖T - P_E T P_E‖ ≤ δ`. -/
theorem exists_spectral_split {A : H →L[𝕜] G} {M : ℝ} (hA : BesselBound A M)
    (hc : IsCompactOperator A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Submodule 𝕜 H, ∃ _ : FiniteDimensional 𝕜 E,
      δ * finrank 𝕜 E ≤ M ∧
      (∀ x ∈ E, δ * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2) ∧
      (∀ x ∈ E, (adjoint A ∘L A) x ∈ E) ∧
      E.starProjection ∘L (adjoint A ∘L A) = (adjoint A ∘L A) ∘L E.starProjection ∧
      ‖adjoint A ∘L A - E.starProjection ∘L (adjoint A ∘L A) ∘L E.starProjection‖ ≤ δ := by
  classical
  set T : H →L[𝕜] H := adjoint A ∘L A with hTdef
  have hT : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', hTdef, adjoint_comp, adjoint_adjoint]
  have hTc : IsCompactOperator (T : H → H) := by
    have := hc.continuous_comp (adjoint A).continuous
    simpa [hTdef, ContinuousLinearMap.coe_comp] using this
  have hfin := CompactSelfAdjointFiniteEigenvalues.finite_eigenvalues_of_ge hT hTc hδ
  set s : Finset 𝕜 := hfin.toFinset with hsdef
  set E : Submodule 𝕜 H :=
    ⨆ μ ∈ s, Module.End.eigenspace (T : H →ₗ[𝕜] H) μ with hEdef
  have hmem_s : ∀ μ : 𝕜, μ ∈ s ↔
      Module.End.HasEigenvalue (T : H →ₗ[𝕜] H) μ ∧ δ ≤ ‖μ‖ := by
    intro μ
    rw [hsdef, Set.Finite.mem_toFinset]
    exact Iff.rfl
  have hEfin : FiniteDimensional 𝕜 ↥E := by
    rw [← Submodule.fg_iff_finiteDimensional]
    apply Submodule.fg_biSup s _ _
    intro μ hμ
    rw [Submodule.fg_iff_finiteDimensional]
    apply ContinuousLinearMap.finite_dimensional_eigenspace hTc μ
    have hμS := (hmem_s μ).mp hμ
    intro hμ0
    rw [hμ0, norm_zero] at hμS
    exact absurd hμS.2 (not_le_of_gt hδ)
  have : CompleteSpace ↥E := (Submodule.isClosed_of_finiteDimensional E).completeSpace_coe
  have hEinv : ∀ x ∈ E, T x ∈ E := by
    intro x hx
    have hmap := map_eigenspace_iSup_le (T := T) (s := s)
    have hxmap : (T : H →ₗ[𝕜] H) x ∈ Submodule.map (T : H →ₗ[𝕜] H) E :=
      Submodule.mem_map_of_mem hx
    exact hmap hxmap
  have hEgen : ∀ μ : 𝕜, Module.End.HasEigenvalue (T : H →ₗ[𝕜] H) μ → δ ≤ ‖μ‖ →
      Module.End.eigenspace (T : H →ₗ[𝕜] H) μ ≤ E := by
    intro μ _hμ hμ
    have hμs : μ ∈ s := (hmem_s μ).mpr ⟨_hμ, hμ⟩
    refine le_trans
      (le_iSup (fun _ : μ ∈ s => Module.End.eigenspace (T : H →ₗ[𝕜] H) μ) hμs) ?_
    exact le_iSup (fun ν => ⨆ _ : ν ∈ s, Module.End.eigenspace (T : H →ₗ[𝕜] H) ν) μ
  set P : H →L[𝕜] H := E.starProjection with hPdef
  set Q : H →L[𝕜] H := Eᗮ.starProjection with hQdef
  -- `P` commutes with `T`
  have hP_kill : ∀ y ∈ Eᗮ, P y = 0 := by
    intro y hy
    have hQy : Q y = y := Submodule.starProjection_eq_self_iff.mpr hy
    have hval := Submodule.starProjection_orthogonal_val (K := E) y
    rw [hQy] at hval
    exact sub_eq_self.mp hval.symm
  have hQ_kill : ∀ z ∈ E, Q z = 0 := by
    intro z hz
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr hz, sub_self]
  have h3 : ∀ x, P (T (P x)) = T (P x) := fun x =>
    Submodule.starProjection_eq_self_iff.mpr (hEinv _ (E.starProjection_apply_mem x))
  have h5 : ∀ x, P (T x) = T (P x) := by
    intro x
    have h4 : P (T (x - P x)) = 0 :=
      hP_kill _ (orthogonalComplement_invariant hT hEinv _
        (Submodule.sub_starProjection_mem_orthogonal x))
    have hdecomp : T x = T (P x) + T (x - P x) := by
      rw [← map_add]
      congr 1
      exact (add_sub_cancel _ _).symm
    rw [hdecomp, map_add, h3, h4, add_zero]
  have hcomm : P ∘L T = T ∘L P := by
    ext x
    exact h5 x
  have hnorm : ‖T - P ∘L T ∘L P‖ ≤ δ := by
    have hCbound : ‖Q ∘L T ∘L Q‖ ≤ δ :=
      norm_compression_le hT hTc hδ hEgen hEinv
    have h_op_eq : T - P ∘L T ∘L P = Q ∘L T ∘L Q := by
      ext x
      simp only [sub_apply, ContinuousLinearMap.comp_apply]
      have hQx : Q x = x - P x := Submodule.starProjection_orthogonal_val x
      have hQPx : Q (T (P x)) = 0 := hQ_kill _ (hEinv _ (E.starProjection_apply_mem x))
      have hQTx : Q (T x) = T x - P (T x) := Submodule.starProjection_orthogonal_val (T x)
      rw [hQx, map_sub, map_sub, hQPx, sub_zero, hQTx, h3, h5]
    rw [h_op_eq]
    exact hCbound
  -- lower bound on `E` through an eigenbasis of the restriction
  have hsym : (T : H →ₗ[𝕜] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  have hrsym := hsym.restrict_invariant hEinv
  set n := finrank 𝕜 E
  set b := hrsym.eigenvectorBasis (rfl : finrank 𝕜 E = n)
  set lam := hrsym.eigenvalues (rfl : finrank 𝕜 E = n)
  have hTb : ∀ i, T (b i : H) = (lam i : 𝕜) • (b i : H) := by
    intro i
    have := hrsym.apply_eigenvectorBasis (rfl : finrank 𝕜 E = n) i
    exact congrArg (fun y : E => (y : H)) this
  have hb1 : ∀ i, ‖(b i : H)‖ = 1 := fun i => b.orthonormal.1 i
  have hlam_nonneg : ∀ i, 0 ≤ lam i := by
    intro i
    have h := re_inner_adjoint_comp_self A (b i : H)
    rw [← hTdef, hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, hb1 i] at h
    simp only [RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re] at h
    rw [h]; positivity
  have hlam_ge : ∀ i, δ ≤ lam i := by
    intro i
    have hne : (b i : H) ≠ 0 := by
      intro h0; have := hb1 i; rw [h0, norm_zero] at this; exact zero_ne_one this
    have hev : Module.End.HasEigenvalue (T : H →ₗ[𝕜] H) (lam i : 𝕜) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (hTb i), hne⟩
    by_contra hlt
    push Not at hlt
    have hns : (lam i : 𝕜) ∉ (s : Set 𝕜) := by
      intro hm
      have := ((hmem_s _).mp (Finset.mem_coe.mp hm)).2
      rw [RCLike.norm_ofReal, abs_of_nonneg (hlam_nonneg i)] at this
      exact absurd this (not_le.mpr hlt)
    have hdisj := (Module.End.eigenspaces_iSupIndep (T : H →ₗ[𝕜] H)).disjoint_biSup hns
    have hmemE : (b i : H) ∈ ⨆ μ ∈ (s : Set 𝕜), Module.End.eigenspace (T : H →ₗ[𝕜] H) μ := by
      simpa only [Finset.mem_coe] using (b i).2
    have := hdisj.le_bot ⟨Module.End.mem_eigenspace_iff.mpr (hTb i), hmemE⟩
    exact hne ((Submodule.mem_bot 𝕜).mp this)
  have hlow : ∀ x ∈ E, δ * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 := by
    intro x hx
    set x' : E := ⟨x, hx⟩
    have hre : ‖A x‖ ^ 2 = ∑ i, lam i * ‖⟪b i, x'⟫_𝕜‖ ^ 2 := by
      rw [← re_inner_adjoint_comp_self A x, ← hTdef]
      have hTx : T x = (((T : H →ₗ[𝕜] H).restrict hEinv x' : E) : H) := rfl
      rw [hTx]
      change re ⟪((x' : E) : H), (((T : H →ₗ[𝕜] H).restrict hEinv x' : E) : H)⟫_𝕜 = _
      rw [← Submodule.coe_inner, ← b.sum_inner_mul_inner, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hrsym (b i) x', hrsym.apply_eigenvectorBasis, inner_smul_left, RCLike.conj_ofReal,
        ← inner_conj_symm x' (b i)]
      rw [mul_left_comm, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
        RCLike.ofReal_re]
    rw [hre, show ‖x‖ = ‖x'‖ from rfl, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlam_ge i) (by positivity)
  exact ⟨E, hEfin, finrank_le_of_besselBound hA E hlow, hlow, hEinv, hcomm, hnorm⟩

end MathlibExt.Analysis.InnerProductSpace.HSRankBound
