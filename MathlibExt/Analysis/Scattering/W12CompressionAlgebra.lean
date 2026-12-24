/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The compression algebra of the partial-inverse method (RC1 rung 1b)

Abstract Hilbert-space form of Proposition 2.7 and the deletion step (3.2) of
arXiv:2612.17170v3 (uniqueness for `W^{1,2}` conductivities). The weights live in a Hilbert
space `G`, the conjugated equations act on a Hilbert space `H`.

Given bounded operators `T₁, T₂, F₁, F₂ : H →L H`, sources `C₁⁺, C₁⁻, C₂⁺, C₂⁻ : G →L H` and
partial inverses `W₁, W₂` with `(T₁ - F₁) W₁ = 1` and `W₂ (T₂ - F₂) = 1`, the **compatible
weights** are the common kernel
`K = ker (F₁ W₁ C₁⁺) ⊓ ker (F₂† W₂† C₂⁻)` (paper (2.6)). With `P` the orthogonal projection on
`K` and `N_j = (C_j⁻)† W_j C_j⁺`:

* `inner_eq_of_compat` / `compression_eq` : if the free response `Q` satisfies the exact
  pairing identity of Proposition 2.3 with the solutions `z₁ = W₁ C₁⁺ g`, `z₂ = W₂† C₂⁻ k`
  (the four-cross-term form, paper's proof of Proposition 2.7), then
  `P Q P = P (N₁ - N₂) P`;
* `finrank_compat_orthogonal_le` : if `F₁, F₂` have finite rank, `Kᗮ` is finite dimensional
  and `rank (I - P) ≤ rank F₁ + rank F₂`;
* `sub_compress_eq` and `finrank_range_*_le` : `Q - P Q P = (I - P) Q + P Q (I - P)` with both
  pieces of rank at most `rank (I - P)`; this is the algebraic half of (3.2).

The analytic inputs (that the realised solutions satisfy the pairing identity, and the
Schatten-norm bounds) are later rungs.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.W12CompressionAlgebra

open ContinuousLinearMap Submodule
open scoped InnerProductSpace

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- The compatible weights `ker (F₁ W₁ C₁⁺) ⊓ ker (F₂† W₂† C₂⁻)` (paper (2.6)). -/
noncomputable def compat (F₁ F₂ W₁ W₂ : H →L[ℂ] H) (C₁p C₂m : G →L[ℂ] H) : Submodule ℂ G :=
  LinearMap.ker ((F₁ ∘L W₁ ∘L C₁p : G →L[ℂ] H) : G →ₗ[ℂ] H) ⊓
    LinearMap.ker ((adjoint F₂ ∘L adjoint W₂ ∘L C₂m : G →L[ℂ] H) : G →ₗ[ℂ] H)

omit [CompleteSpace G] in
theorem isClosed_compat (F₁ F₂ W₁ W₂ : H →L[ℂ] H) (C₁p C₂m : G →L[ℂ] H) :
    IsClosed (compat F₁ F₂ W₁ W₂ C₁p C₂m : Set G) :=
  (ContinuousLinearMap.isClosed_ker (F₁ ∘L W₁ ∘L C₁p)).inter
    (ContinuousLinearMap.isClosed_ker (adjoint F₂ ∘L adjoint W₂ ∘L C₂m))

instance (F₁ F₂ W₁ W₂ : H →L[ℂ] H) (C₁p C₂m : G →L[ℂ] H) :
    (compat F₁ F₂ W₁ W₂ C₁p C₂m).HasOrthogonalProjection :=
  haveI : CompleteSpace (compat F₁ F₂ W₁ W₂ C₁p C₂m) :=
    (isClosed_compat F₁ F₂ W₁ W₂ C₁p C₂m).completeSpace_coe
  inferInstance

/-- The response operators `N_j = (C_j⁻)† W_j C_j⁺`. -/
noncomputable def respOp (W : H →L[ℂ] H) (Cp Cm : G →L[ℂ] H) : G →L[ℂ] G :=
  adjoint Cm ∘L W ∘L Cp

omit [CompleteSpace G] [CompleteSpace H] in
/-- On compatible weights the partial inverses solve the exact equations:
`T₁ (W₁ C₁⁺ g) = C₁⁺ g`. -/
theorem solve₁ {T₁ F₁ W₁ : H →L[ℂ] H} {C₁p : G →L[ℂ] H} (hW₁ : (T₁ - F₁) ∘L W₁ = 1) {g : G}
    (hg : F₁ (W₁ (C₁p g)) = 0) : T₁ (W₁ (C₁p g)) = C₁p g := by
  have h := congrArg (fun A : H →L[ℂ] H => A (C₁p g)) hW₁
  simp only [comp_apply, sub_apply, one_apply_eq_self] at h
  rw [hg, sub_zero] at h
  exact h

omit [CompleteSpace G] in
/-- On compatible weights: `T₂† (W₂† C₂⁻ k) = C₂⁻ k`. -/
theorem solve₂ {T₂ F₂ W₂ : H →L[ℂ] H} {C₂m : G →L[ℂ] H} (hW₂ : W₂ ∘L (T₂ - F₂) = 1) {k : G}
    (hk : adjoint F₂ (adjoint W₂ (C₂m k)) = 0) :
    adjoint T₂ (adjoint W₂ (C₂m k)) = C₂m k := by
  have hW₂' : adjoint (T₂ - F₂) ∘L adjoint W₂ = 1 := by
    rw [← adjoint_comp, hW₂]; exact adjoint_id
  have h := congrArg (fun A : H →L[ℂ] H => A (C₂m k)) hW₂'
  simp only [comp_apply, map_sub, sub_apply, one_apply_eq_self] at h
  rw [hk, sub_zero] at h
  exact h

/-- **Proposition 2.7 of arXiv:2612.17170, weak form.** If, for compatible `g, k`, the free
response `Q` satisfies the exact pairing identity with `z₁ = W₁ C₁⁺ g` and `z₂ = W₂† C₂⁻ k`
(four cross terms and the quadratic term), then `⟪k, Q g⟫ = ⟪k, (N₁ - N₂) g⟫`. -/
theorem inner_eq_of_compat {T₁ T₂ F₁ F₂ W₁ W₂ : H →L[ℂ] H} {C₁p C₁m C₂p C₂m : G →L[ℂ] H}
    {Q : G →L[ℂ] G} (hW₁ : (T₁ - F₁) ∘L W₁ = 1) (hW₂ : W₂ ∘L (T₂ - F₂) = 1)
    {g k : G} (hg : g ∈ compat F₁ F₂ W₁ W₂ C₁p C₂m) (hk : k ∈ compat F₁ F₂ W₁ W₂ C₁p C₂m)
    (hpair : ⟪k, Q g⟫ = ⟪C₁m k, W₁ (C₁p g)⟫ - ⟪adjoint W₂ (C₂m k), C₂p g⟫
      - ⟪adjoint W₂ (C₂m k), (T₁ - T₂) (W₁ (C₁p g))⟫
      + ⟪adjoint W₂ (C₂m k), C₁p g⟫ - ⟪C₂m k, W₁ (C₁p g)⟫) :
    ⟪k, Q g⟫ = ⟪k, (respOp W₁ C₁p C₁m - respOp W₂ C₂p C₂m) g⟫ := by
  have hg₁ : F₁ (W₁ (C₁p g)) = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hg).1
  have hk₂ : adjoint F₂ (adjoint W₂ (C₂m k)) = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hk).2
  have e₁ := solve₁ hW₁ hg₁
  have e₂ := solve₂ hW₂ hk₂
  have hquad : ⟪adjoint W₂ (C₂m k), (T₁ - T₂) (W₁ (C₁p g))⟫ =
      ⟪adjoint W₂ (C₂m k), C₁p g⟫ - ⟪C₂m k, W₁ (C₁p g)⟫ := by
    rw [sub_apply, inner_sub_right, e₁, ← adjoint_inner_left T₂, e₂]
  rw [hpair, hquad, respOp, respOp, sub_apply, inner_sub_right, comp_apply, comp_apply,
    adjoint_inner_right, comp_apply, comp_apply, adjoint_inner_right, ← adjoint_inner_left W₂]
  ring

/-- **Proposition 2.7 of arXiv:2612.17170, (2.7).** `P Q P = P (N₁ - N₂) P` for the orthogonal
projection `P` on the compatible weights, under the exact pairing identity. -/
theorem compression_eq {T₁ T₂ F₁ F₂ W₁ W₂ : H →L[ℂ] H} {C₁p C₁m C₂p C₂m : G →L[ℂ] H}
    {Q : G →L[ℂ] G} (hW₁ : (T₁ - F₁) ∘L W₁ = 1) (hW₂ : W₂ ∘L (T₂ - F₂) = 1)
    (hpair : ∀ g ∈ compat F₁ F₂ W₁ W₂ C₁p C₂m, ∀ k ∈ compat F₁ F₂ W₁ W₂ C₁p C₂m,
      ⟪k, Q g⟫ = ⟪C₁m k, W₁ (C₁p g)⟫ - ⟪adjoint W₂ (C₂m k), C₂p g⟫
        - ⟪adjoint W₂ (C₂m k), (T₁ - T₂) (W₁ (C₁p g))⟫
        + ⟪adjoint W₂ (C₂m k), C₁p g⟫ - ⟪C₂m k, W₁ (C₁p g)⟫) :
    (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L Q ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection =
      (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection ∘L
        (respOp W₁ C₁p C₁m - respOp W₂ C₂p C₂m) ∘L
        (compat F₁ F₂ W₁ W₂ C₁p C₂m).starProjection := by
  set K := compat F₁ F₂ W₁ W₂ C₁p C₂m
  ext x
  refine ext_inner_left ℂ fun y => ?_
  simp only [comp_apply]
  rw [← inner_starProjection_left_eq_right, ← inner_starProjection_left_eq_right K y]
  exact inner_eq_of_compat hW₁ hW₂ (K.starProjection_apply_mem x) (K.starProjection_apply_mem y)
    (hpair _ (K.starProjection_apply_mem x) _ (K.starProjection_apply_mem y))

/-- `F F† v = 0` forces `F† v = 0`. -/
theorem adjoint_eq_zero_of_comp {F : H →L[ℂ] H} {v : H} (h : F (adjoint F v) = 0) :
    adjoint F v = 0 := by
  have : ⟪adjoint F v, adjoint F v⟫ = 0 := by rw [adjoint_inner_left, h, inner_zero_right]
  exact inner_self_eq_zero.1 this

omit [CompleteSpace G] in
/-- **Rank bound of Proposition 2.7.** If `F₁, F₂` have finite rank, the excluded space `Kᗮ` is
finite dimensional and `rank (I - P) ≤ rank F₁ + rank F₂`. -/
theorem finrank_compat_orthogonal_le (F₁ F₂ W₁ W₂ : H →L[ℂ] H) (C₁p C₂m : G →L[ℂ] H)
    [FiniteDimensional ℂ (LinearMap.range (F₁ : H →ₗ[ℂ] H))] [FiniteDimensional ℂ (LinearMap.range (F₂ : H →ₗ[ℂ] H))] :
    FiniteDimensional ℂ (compat F₁ F₂ W₁ W₂ C₁p C₂m)ᗮ ∧
      Module.finrank ℂ (compat F₁ F₂ W₁ W₂ C₁p C₂m)ᗮ ≤
        Module.finrank ℂ (LinearMap.range (F₁ : H →ₗ[ℂ] H)) + Module.finrank ℂ (LinearMap.range (F₂ : H →ₗ[ℂ] H)) := by
  set K := compat F₁ F₂ W₁ W₂ C₁p C₂m
  -- the map `g ↦ (F₁ W₁ C₁⁺ g, F₂ F₂† W₂† C₂⁻ g)` into `range F₁ × range F₂`
  let φ₁ : Kᗮ →ₗ[ℂ] LinearMap.range (F₁ : H →ₗ[ℂ] H) :=
    ((F₁ : H →ₗ[ℂ] H).rangeRestrict).comp
      (((W₁ ∘L C₁p : G →L[ℂ] H) : G →ₗ[ℂ] H).comp Kᗮ.subtype)
  let φ₂ : Kᗮ →ₗ[ℂ] LinearMap.range (F₂ : H →ₗ[ℂ] H) :=
    ((F₂ : H →ₗ[ℂ] H).rangeRestrict).comp
      (((adjoint F₂ ∘L adjoint W₂ ∘L C₂m : G →L[ℂ] H) : G →ₗ[ℂ] H).comp Kᗮ.subtype)
  let φ := φ₁.prod φ₂
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h₁ : F₁ (W₁ (C₁p x)) = 0 := by
      have := congrArg (fun p => ((p.1 : LinearMap.range (F₁ : H →ₗ[ℂ] H)) : H)) hx
      simpa [φ, φ₁] using this
    have h₂ : F₂ (adjoint F₂ (adjoint W₂ (C₂m x))) = 0 := by
      have := congrArg (fun p => ((p.2 : LinearMap.range (F₂ : H →ₗ[ℂ] H)) : H)) hx
      simpa [φ, φ₂] using this
    have hxK : (x : G) ∈ K := Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 h₁,
      LinearMap.mem_ker.2 (adjoint_eq_zero_of_comp h₂)⟩
    have := Submodule.inf_orthogonal_eq_bot K
    have hx0 : (x : G) ∈ K ⊓ Kᗮ := ⟨hxK, x.2⟩
    rw [this] at hx0
    exact Subtype.ext ((Submodule.mem_bot ℂ).1 hx0)
  refine ⟨Module.Finite.of_injective φ hinj, ?_⟩
  calc Module.finrank ℂ Kᗮ
      ≤ Module.finrank ℂ (LinearMap.range (F₁ : H →ₗ[ℂ] H) × LinearMap.range (F₂ : H →ₗ[ℂ] H)) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = _ := Module.finrank_prod

omit [CompleteSpace G] in
/-- **Deletion identity behind (3.2).** `Q - P Q P = (I - P) Q + P Q (I - P)`. -/
theorem sub_compress_eq (K : Submodule ℂ G) [K.HasOrthogonalProjection] (Q : G →L[ℂ] G) :
    Q - K.starProjection ∘L Q ∘L K.starProjection =
      Kᗮ.starProjection ∘L Q + K.starProjection ∘L Q ∘L Kᗮ.starProjection := by
  rw [starProjection_orthogonal]
  ext x
  simp only [sub_apply, add_apply, comp_apply, id_apply, map_sub]
  abel

omit [CompleteSpace G] in
/-- `rank ((I - P) Q) ≤ rank (I - P)`. -/
theorem finrank_range_left_le (K : Submodule ℂ G) [K.HasOrthogonalProjection]
    [FiniteDimensional ℂ Kᗮ] (Q : G →L[ℂ] G) :
    Module.finrank ℂ (LinearMap.range ((Kᗮ.starProjection ∘L Q : G →L[ℂ] G) : G →ₗ[ℂ] G)) ≤ Module.finrank ℂ Kᗮ := by
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact Kᗮ.starProjection_apply_mem (Q x)

omit [CompleteSpace G] in
/-- `rank (P Q (I - P)) ≤ rank (I - P)`. -/
theorem finrank_range_right_le (K : Submodule ℂ G) [K.HasOrthogonalProjection]
    [FiniteDimensional ℂ Kᗮ] (Q : G →L[ℂ] G) :
    Module.finrank ℂ (LinearMap.range ((K.starProjection ∘L Q ∘L Kᗮ.starProjection : G →L[ℂ] G) :
      G →ₗ[ℂ] G)) ≤
      Module.finrank ℂ Kᗮ := by
  have : LinearMap.range ((K.starProjection ∘L Q ∘L Kᗮ.starProjection : G →L[ℂ] G) :
      G →ₗ[ℂ] G) = Submodule.map ((K.starProjection ∘L Q : G →L[ℂ] G) : G →ₗ[ℂ] G) Kᗮ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, Kᗮ.starProjection_apply_mem x, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, ?_⟩
      simp [starProjection_eq_self_iff.mpr hx]
  rw [this]
  exact Submodule.finrank_map_le _ _

end MathlibExt.Analysis.Scattering.W12CompressionAlgebra
