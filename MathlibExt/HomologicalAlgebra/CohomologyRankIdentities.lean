/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import MathlibExt.HomologicalAlgebra.CohomologyRank
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cohomology rank identities

Proves Lemma 6.4 and Corollary 6.5 of R. van Dobben de Bruyn, *The equivalence of several
conjectures on independence of ℓ* (2020), https://arxiv.org/abs/1808.00119:

* `connecting_rank`: for a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of degreewise
  finite-dimensional cochain complexes,
  `rank(δ^i) + rank(d₁^i) + rank(d₃^i) = rank(d₂^i)`.
* `homologyMap_rank_block`: for a morphism `f : A ⟶ B` of degreewise finite-dimensional cochain
  complexes, `rank(H^i(f)) + rank(d_A^i) + rank(d_B^{i-1}) = rank(cohomologyBlockDifferential f i)`.
* `homologyMap_rank_mappingCone`: the same identity with `(CochainComplex.mappingCone f).d (i-1) i`.
-/

@[expose] public section

namespace MathlibExt.HomologicalAlgebra.CohomologyRankWanted

open _root_.CategoryTheory _root_.HomologicalComplex
open _root_.MathlibExt.HomologicalAlgebra.CohomologyRank

universe u v

variable {K : Type u} [Field K]

section Helpers

private lemma homRank_eq_finrank {V W : ModuleCat.{v} K} [FiniteDimensional K V] (f : V ⟶ W) :
    homRank f = (Module.finrank K (LinearMap.range f.hom) : Cardinal.{v}) := by
  unfold homRank
  exact (Module.finrank_eq_rank K (LinearMap.range f.hom)).symm

private lemma cycles_range_eq_ker (C : CochainComplex (ModuleCat.{v} K) ℤ) (i : ℤ) :
    LinearMap.range (C.iCycles i).hom = LinearMap.ker (C.d i (i + 1)).hom := by
  have hex : (ShortComplex.mk (C.iCycles i) (C.d i (i + 1)) (by simp)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (C.cyclesIsKernel i (i + 1) (by simp))
  exact hex.moduleCat_range_eq_ker

private lemma toCycles_range_eq_ker_homologyπ (C : CochainComplex (ModuleCat.{v} K) ℤ) (i : ℤ) :
    LinearMap.range (C.toCycles (i - 1) i).hom = LinearMap.ker (C.homologyπ i).hom := by
  have hex : (ShortComplex.mk (C.toCycles (i - 1) i) (C.homologyπ i) (by simp)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (i - 1) i (by simp))
  exact hex.moduleCat_range_eq_ker

private lemma cycles_finiteDimensional (C : CochainComplex (ModuleCat.{v} K) ℤ) (i : ℤ)
    [FiniteDimensional K (C.X i)] : FiniteDimensional K (C.cycles i) :=
  Module.Finite.of_injective (C.iCycles i).hom
    ((ModuleCat.mono_iff_injective (C.iCycles i)).mp inferInstance)

private lemma finrank_cycles_add_rank_d (C : CochainComplex (ModuleCat.{v} K) ℤ) (i : ℤ)
    [FiniteDimensional K (C.X i)] :
    Module.finrank K (C.cycles i) + Module.finrank K (LinearMap.range (C.d i (i + 1)).hom) =
      Module.finrank K (C.X i) := by
  have hinj : Function.Injective (C.iCycles i).hom :=
    (ModuleCat.mono_iff_injective (C.iCycles i)).mp inferInstance
  have hcyc : Module.finrank K (C.cycles i) =
      Module.finrank K (LinearMap.ker (C.d i (i + 1)).hom) := by
    rw [← cycles_range_eq_ker C i]
    exact (LinearEquiv.ofInjective (C.iCycles i).hom hinj).finrank_eq
  rw [hcyc, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker (C.d i (i + 1)).hom

private lemma finrank_exact_short {V₁ V₂ V₃ : ModuleCat.{v} K}
    [FiniteDimensional K V₁] [FiniteDimensional K V₂] [FiniteDimensional K V₃]
    {f : V₁ ⟶ V₂} {g : V₂ ⟶ V₃}
    (hf : Function.Injective f.hom) (hg : Function.Surjective g.hom)
    (hex : LinearMap.range f.hom = LinearMap.ker g.hom) :
    Module.finrank K V₁ + Module.finrank K V₃ = Module.finrank K V₂ := by
  have h1 : Module.finrank K V₁ = Module.finrank K (LinearMap.ker g.hom) := by
    rw [← hex]
    exact (LinearEquiv.ofInjective f.hom hf).finrank_eq
  have h2 : Module.finrank K (LinearMap.range g.hom) = Module.finrank K V₃ := by
    rw [LinearMap.range_eq_top.mpr hg]
    exact finrank_top K V₃
  have hrn := LinearMap.finrank_range_add_finrank_ker g.hom
  omega

private lemma range_comp_of_surjective {V W U : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    (f : V →ₗ[K] W) (g : W →ₗ[K] U) (hf : Function.Surjective f) :
    LinearMap.range (g.comp f) = LinearMap.range g := by
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hf, Submodule.map_top]

end Helpers

/-- Lemma 6.4: the connecting map has rank equal to the excess rank of the
middle differential over the two outer ranks. -/
public theorem connecting_rank
    (S : ShortComplex (CochainComplex (ModuleCat.{v} K) ℤ)) (hS : S.ShortExact)
    [∀ j : ℤ, FiniteDimensional K (S.X₁.X j)]
    [∀ j : ℤ, FiniteDimensional K (S.X₂.X j)]
    [∀ j : ℤ, FiniteDimensional K (S.X₃.X j)] (i : ℤ) :
    homRank (hS.δ i (i + 1) rfl) +
        homRank (S.X₁.d i (i + 1)) + homRank (S.X₃.d i (i + 1)) =
      homRank (S.X₂.d i (i + 1)) := by
  have : FiniteDimensional K (S.X₁.cycles i) := cycles_finiteDimensional S.X₁ i
  have : FiniteDimensional K (S.X₂.cycles i) := cycles_finiteDimensional S.X₂ i
  have : FiniteDimensional K (S.X₃.cycles i) := cycles_finiteDimensional S.X₃ i
  have hπ₃_surj : Function.Surjective (S.X₃.homologyπ i).hom :=
    (ModuleCat.epi_iff_surjective (S.X₃.homologyπ i)).mp inferInstance
  have hπ₂_surj : Function.Surjective (S.X₂.homologyπ i).hom :=
    (ModuleCat.epi_iff_surjective (S.X₂.homologyπ i)).mp inferInstance
  have : FiniteDimensional K (S.X₃.homology i) :=
    Module.Finite.of_surjective (S.X₃.homologyπ i).hom hπ₃_surj
  have hSev_i : (S.map (eval _ _ i)).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS i
  have hSev_prev : (S.map (eval _ _ (i - 1))).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS (i - 1)
  have hf_inj : Function.Injective (S.f.f i).hom := hSev_i.moduleCat_injective_f
  have hg_surj : Function.Surjective (S.g.f i).hom := hSev_i.moduleCat_surjective_g
  have hg_prev_surj : Function.Surjective (S.g.f (i - 1)).hom :=
    hSev_prev.moduleCat_surjective_g
  have hX_exact : LinearMap.range (S.f.f i).hom = LinearMap.ker (S.g.f i).hom :=
    hSev_i.exact.moduleCat_range_eq_ker
  -- Exactness of `0 → Z^i(X₁) → Z^i(X₂) → Z^i(X₃) →[π₃ ≫ δ] H^{i+1}(X₁)`.
  let φ : S.X₁.cycles i ⟶ S.X₂.cycles i := HomologicalComplex.cyclesMap S.f i
  let ψ : S.X₂.cycles i ⟶ S.X₃.cycles i := HomologicalComplex.cyclesMap S.g i
  let δ' : S.X₃.cycles i ⟶ S.X₁.homology (i + 1) := S.X₃.homologyπ i ≫ hS.δ i (i + 1) rfl
  have hφ_inj : Function.Injective φ.hom := by
    intro a b hab
    have hcomm : φ ≫ S.X₂.iCycles i = S.X₁.iCycles i ≫ S.f.f i :=
      HomologicalComplex.cyclesMap_i S.f i
    have h2a := congrArg (fun m : S.X₁.cycles i ⟶ S.X₂.X i => m.hom a) hcomm
    have h2b := congrArg (fun m : S.X₁.cycles i ⟶ S.X₂.X i => m.hom b) hcomm
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2a h2b
    have h2 : (S.f.f i).hom ((S.X₁.iCycles i).hom a) = (S.f.f i).hom ((S.X₁.iCycles i).hom b) := by
      rw [← h2a, ← h2b, hab]
    exact ((ModuleCat.mono_iff_injective (S.X₁.iCycles i)).mp inferInstance) (hf_inj h2)
  have hrange_φ : LinearMap.range φ.hom = LinearMap.ker ψ.hom := by
    ext z₂
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨z₁, rfl⟩
      have hcomp : φ ≫ ψ = 0 := by
        dsimp only [φ, ψ]
        rw [← HomologicalComplex.cyclesMap_comp, S.zero, HomologicalComplex.cyclesMap_zero]
      have := congrArg (fun m : S.X₁.cycles i ⟶ S.X₃.cycles i => m.hom z₁) hcomp
      simpa using this
    · intro hz₂
      have hcomm_g : ψ ≫ S.X₃.iCycles i = S.X₂.iCycles i ≫ S.g.f i :=
        HomologicalComplex.cyclesMap_i S.g i
      have hgx : (S.g.f i).hom ((S.X₂.iCycles i).hom z₂) = 0 := by
        have := congrArg (fun m : S.X₂.cycles i ⟶ S.X₃.X i => m.hom z₂) hcomm_g
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hz₂, map_zero] at this
        exact this.symm
      have hmem : (S.X₂.iCycles i).hom z₂ ∈ LinearMap.range (S.f.f i).hom := by
        rw [hX_exact]; exact hgx
      obtain ⟨x₁, hx₁⟩ := hmem
      have hd₁ : (S.X₁.d i (i + 1)).hom x₁ = 0 := by
        have hSev_next : (S.map (eval _ _ (i + 1))).ShortExact :=
          (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS (i + 1)
        have hf_next_inj : Function.Injective (S.f.f (i + 1)).hom :=
          hSev_next.moduleCat_injective_f
        apply hf_next_inj
        have hcomm_d := congrArg (fun m : S.X₁.X i ⟶ S.X₂.X (i + 1) => m.hom x₁)
          (S.f.comm i (i + 1))
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hx₁] at hcomm_d
        have hd₂ : (S.X₂.d i (i + 1)).hom ((S.X₂.iCycles i).hom z₂) = 0 := by
          rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, S.X₂.iCycles_d]; rfl
        rw [← hcomm_d, hd₂, map_zero]
      have hx₁_cyc : x₁ ∈ LinearMap.range (S.X₁.iCycles i).hom := by
        rw [cycles_range_eq_ker S.X₁ i]; exact hd₁
      obtain ⟨z₁, hz₁⟩ := hx₁_cyc
      refine ⟨z₁, ?_⟩
      apply (ModuleCat.mono_iff_injective (S.X₂.iCycles i)).mp inferInstance
      have hcomm_f : φ ≫ S.X₂.iCycles i = S.X₁.iCycles i ≫ S.f.f i :=
        HomologicalComplex.cyclesMap_i S.f i
      have := congrArg (fun m : S.X₁.cycles i ⟶ S.X₂.X i => m.hom z₁) hcomm_f
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hz₁, hx₁] using this
  have hrange_ψ : LinearMap.range ψ.hom = LinearMap.ker δ'.hom := by
    ext z₃
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨z₂, rfl⟩
      have hcomp : ψ ≫ δ' = 0 := by
        dsimp only [ψ, δ']
        rw [← Category.assoc, ← HomologicalComplex.homologyπ_naturality, Category.assoc,
          hS.comp_δ i (i + 1) rfl, Limits.comp_zero]
      have := congrArg (fun m : S.X₂.cycles i ⟶ S.X₁.homology (i + 1) => m.hom z₂) hcomp
      simpa using this
    · intro hz₃
      have hδ0 : (hS.δ i (i + 1) rfl).hom ((S.X₃.homologyπ i).hom z₃) = 0 := by
        simpa [δ'] using hz₃
      have hex3 := (hS.homology_exact₃ i (i + 1) rfl).moduleCat_range_eq_ker
      have hmem : (S.X₃.homologyπ i).hom z₃ ∈
          LinearMap.range (HomologicalComplex.homologyMap S.g i).hom := by
        rw [hex3]; exact hδ0
      obtain ⟨h₂, hh₂⟩ := hmem
      obtain ⟨z₂, rfl⟩ := hπ₂_surj h₂
      have hcomm_π : ψ ≫ S.X₃.homologyπ i =
          S.X₂.homologyπ i ≫ HomologicalComplex.homologyMap S.g i :=
        (HomologicalComplex.homologyπ_naturality S.g i).symm
      have hdiff_ker : z₃ - ψ.hom z₂ ∈ LinearMap.ker (S.X₃.homologyπ i).hom := by
        rw [LinearMap.mem_ker, map_sub]
        have h1 := congrArg (fun m : S.X₂.cycles i ⟶ S.X₃.homology i => m.hom z₂) hcomm_π
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hh₂] at h1
        rw [h1, sub_self]
      rw [← toCycles_range_eq_ker_homologyπ S.X₃ i] at hdiff_ker
      obtain ⟨x₃, hx₃⟩ := hdiff_ker
      obtain ⟨x₂, rfl⟩ := hg_prev_surj x₃
      refine ⟨z₂ + (S.X₂.toCycles (i - 1) i).hom x₂, ?_⟩
      have hto : S.X₂.toCycles (i - 1) i ≫ ψ = S.g.f (i - 1) ≫ S.X₃.toCycles (i - 1) i := by
        dsimp only [ψ]
        rw [← cancel_mono (S.X₃.iCycles i), Category.assoc, HomologicalComplex.cyclesMap_i,
          HomologicalComplex.toCycles_i_assoc, Category.assoc, HomologicalComplex.toCycles_i,
          S.g.comm (i - 1) i]
      have h2 := congrArg (fun m : S.X₂.X (i - 1) ⟶ S.X₃.cycles i => m.hom x₂) hto
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
      rw [map_add, h2, hx₃, add_sub_cancel]
  have hrange_δ' : LinearMap.range δ'.hom = LinearMap.range (hS.δ i (i + 1) rfl).hom := by
    dsimp only [δ']
    rw [ModuleCat.hom_comp]
    exact range_comp_of_surjective (S.X₃.homologyπ i).hom (hS.δ i (i + 1) rfl).hom hπ₃_surj
  -- Assemble the `ℕ`-valued rank-nullity identities and cast to `Cardinal`.
  have hX := finrank_exact_short hf_inj hg_surj hX_exact
  have hC1 := finrank_cycles_add_rank_d S.X₁ i
  have hC2 := finrank_cycles_add_rank_d S.X₂ i
  have hC3 := finrank_cycles_add_rank_d S.X₃ i
  have hZ2 : Module.finrank K (LinearMap.range ψ.hom) + Module.finrank K (S.X₁.cycles i) =
      Module.finrank K (S.X₂.cycles i) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ.hom
    have h1 : Module.finrank K (S.X₁.cycles i) = Module.finrank K (LinearMap.ker ψ.hom) := by
      rw [← hrange_φ]
      exact (LinearEquiv.ofInjective φ.hom hφ_inj).finrank_eq
    omega
  have hZ3 : Module.finrank K (LinearMap.range (hS.δ i (i + 1) rfl).hom) +
      Module.finrank K (LinearMap.range ψ.hom) = Module.finrank K (S.X₃.cycles i) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker δ'.hom
    rw [hrange_δ', ← hrange_ψ] at hrn
    exact hrn
  rw [homRank_eq_finrank (hS.δ i (i + 1) rfl), homRank_eq_finrank (S.X₁.d i (i + 1)),
    homRank_eq_finrank (S.X₃.d i (i + 1)), homRank_eq_finrank (S.X₂.d i (i + 1))]
  exact_mod_cast (by omega :
    Module.finrank K (LinearMap.range (hS.δ i (i + 1) rfl).hom) +
      Module.finrank K (LinearMap.range (S.X₁.d i (i + 1)).hom) +
      Module.finrank K (LinearMap.range (S.X₃.d i (i + 1)).hom) =
    Module.finrank K (LinearMap.range (S.X₂.d i (i + 1)).hom))

variable {A B : CochainComplex (ModuleCat.{v} K) ℤ}

/-- Corollary 6.5: the rank of the induced cohomology map is the excess
rank of the block differential over the two component differentials. -/
public theorem homologyMap_rank_block
    (f : A ⟶ B) [∀ j : ℤ, FiniteDimensional K (A.X j)]
    [∀ j : ℤ, FiniteDimensional K (B.X j)] (i : ℤ) :
    homRank (HomologicalComplex.homologyMap f i) +
        homRank (A.d i (i + 1)) + homRank (B.d (i - 1) i) =
      Module.rank K (LinearMap.range (cohomologyBlockDifferential f i)) := by
  let D := cohomologyBlockDifferential f i
  have hD_apply : ∀ (a : A.X i) (b : B.X (i - 1)),
      D (a, b) = ((A.d i (i + 1)).hom a, (f.f i).hom a - (B.d (i - 1) i).hom b) :=
    fun _ _ => rfl
  have : FiniteDimensional K (A.cycles i) := cycles_finiteDimensional A i
  have hπA_surj : Function.Surjective (A.homologyπ i).hom :=
    (ModuleCat.epi_iff_surjective (A.homologyπ i)).mp inferInstance
  have : FiniteDimensional K (A.homology i) :=
    Module.Finite.of_surjective (A.homologyπ i).hom hπA_surj
  -- Project `ker D` onto the first coordinate inside `A.X i`.
  let proj₁ : LinearMap.ker D →ₗ[K] A.X i :=
    (LinearMap.fst K (A.X i) (B.X (i - 1))).comp (LinearMap.ker D).subtype
  -- `ker proj₁ ≃ ker (B.d (i - 1) i)`.
  have hker_proj₁ : Module.finrank K (LinearMap.ker proj₁) =
      Module.finrank K (LinearMap.ker (B.d (i - 1) i).hom) := by
    let e : LinearMap.ker (B.d (i - 1) i).hom ≃ₗ[K] LinearMap.ker proj₁ :=
      { toFun := fun b =>
          ⟨⟨(0, b.1), by
            rw [LinearMap.mem_ker, hD_apply, map_zero, map_zero, LinearMap.mem_ker.mp b.2,
              sub_zero]
            rfl⟩, rfl⟩
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp
        invFun := fun x =>
          ⟨x.1.1.2, by
            have hx1 : x.1.1.1 = 0 := x.2
            have hker : D (x.1.1.1, x.1.1.2) = 0 := x.1.2
            rw [hD_apply, hx1, map_zero, map_zero, zero_sub] at hker
            have hx2 := congrArg Prod.snd hker
            exact LinearMap.mem_ker.mpr (by simpa only [Prod.snd_zero, neg_eq_zero] using hx2)⟩
        left_inv := fun _ => rfl
        right_inv := fun x => by
          ext
          · exact x.2.symm
          · rfl }
    exact e.finrank_eq.symm
  -- `range proj₁` equals the image under `A.iCycles i` of `ker (A.homologyπ i ≫ homologyMap f i)`.
  let hf_cyc : A.cycles i ⟶ B.homology i :=
    A.homologyπ i ≫ HomologicalComplex.homologyMap f i
  have hrange_proj₁ : LinearMap.range proj₁ =
      (LinearMap.ker hf_cyc.hom).map (A.iCycles i).hom := by
    ext a
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨⟨a', b⟩, hD⟩, ha⟩
      dsimp only [proj₁] at ha
      subst ha
      have hD' : ((A.d i (i + 1)).hom a', (f.f i).hom a' - (B.d (i - 1) i).hom b) = (0, 0) :=
        hD_apply a' b ▸ LinearMap.mem_ker.mp hD
      have hdA : (A.d i (i + 1)).hom a' = 0 := congrArg Prod.fst hD'
      have hfb : (f.f i).hom a' = (B.d (i - 1) i).hom b := sub_eq_zero.mp (congrArg Prod.snd hD')
      have ha_cyc : a' ∈ LinearMap.range (A.iCycles i).hom := by
        rw [cycles_range_eq_ker A i]; exact hdA
      obtain ⟨z, hz⟩ := ha_cyc
      refine ⟨z, ?_, hz⟩
      have hcomm_π : HomologicalComplex.cyclesMap f i ≫ B.homologyπ i = hf_cyc :=
        (HomologicalComplex.homologyπ_naturality f i).symm
      have h1 := congrArg (fun m : A.cycles i ⟶ B.homology i => m.hom z) hcomm_π
      rw [← h1]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      have hmem : (HomologicalComplex.cyclesMap f i).hom z ∈
          LinearMap.range (B.toCycles (i - 1) i).hom := by
        refine ⟨b, ?_⟩
        apply (ModuleCat.mono_iff_injective (B.iCycles i)).mp inferInstance
        have hci := congrArg (fun m : A.cycles i ⟶ B.X i => m.hom z)
          (HomologicalComplex.cyclesMap_i f i)
        have hti := congrArg (fun m : B.X (i - 1) ⟶ B.X i => m.hom b)
          (B.toCycles_i (i - 1) i)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hz] at hci hti
        rw [hti, hci, hfb]
      rw [toCycles_range_eq_ker_homologyπ B i] at hmem
      exact hmem
    · rintro ⟨z, hz, rfl⟩
      have hcomm_π : HomologicalComplex.cyclesMap f i ≫ B.homologyπ i = hf_cyc :=
        (HomologicalComplex.homologyπ_naturality f i).symm
      have hmem : (HomologicalComplex.cyclesMap f i).hom z ∈
          LinearMap.ker (B.homologyπ i).hom := by
        rw [LinearMap.mem_ker]
        have h1 := congrArg (fun m : A.cycles i ⟶ B.homology i => m.hom z) hcomm_π
        simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hz] using h1
      rw [← toCycles_range_eq_ker_homologyπ B i] at hmem
      obtain ⟨b, hb⟩ := hmem
      have hdA : (A.d i (i + 1)).hom ((A.iCycles i).hom z) = 0 := by
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, A.iCycles_d]; rfl
      have hfb : (f.f i).hom ((A.iCycles i).hom z) = (B.d (i - 1) i).hom b := by
        have hci := congrArg (fun m : A.cycles i ⟶ B.X i => m.hom z)
          (HomologicalComplex.cyclesMap_i f i)
        have hti := congrArg (fun m : B.X (i - 1) ⟶ B.X i => m.hom b)
          (B.toCycles_i (i - 1) i)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hci hti
        rw [← hci, ← hb, hti]
      refine ⟨⟨((A.iCycles i).hom z, b), ?_⟩, rfl⟩
      rw [LinearMap.mem_ker, hD_apply, hdA, hfb, sub_self]
      rfl
  have hfin_range_proj₁ : Module.finrank K (LinearMap.range proj₁) =
      Module.finrank K (LinearMap.ker hf_cyc.hom) := by
    rw [hrange_proj₁]
    exact (Submodule.equivMapOfInjective (A.iCycles i).hom
      ((ModuleCat.mono_iff_injective (A.iCycles i)).mp inferInstance) _).finrank_eq.symm
  have hrange_hf : LinearMap.range hf_cyc.hom =
      LinearMap.range (HomologicalComplex.homologyMap f i).hom := by
    dsimp only [hf_cyc]
    rw [ModuleCat.hom_comp]
    exact range_comp_of_surjective (A.homologyπ i).hom
      (HomologicalComplex.homologyMap f i).hom hπA_surj
  -- Combine rank-nullity identities in `ℕ`.
  have hrn_D := LinearMap.finrank_range_add_finrank_ker D
  have hrn_proj₁ := LinearMap.finrank_range_add_finrank_ker proj₁
  have hrn_hf := LinearMap.finrank_range_add_finrank_ker hf_cyc.hom
  rw [hrange_hf] at hrn_hf
  have hrn_dB := LinearMap.finrank_range_add_finrank_ker (B.d (i - 1) i).hom
  have hC_A := finrank_cycles_add_rank_d A i
  have hprod : Module.finrank K (A.X i × B.X (i - 1)) =
      Module.finrank K (A.X i) + Module.finrank K (B.X (i - 1)) :=
    Module.finrank_prod
  rw [homRank_eq_finrank (HomologicalComplex.homologyMap f i),
    homRank_eq_finrank (A.d i (i + 1)), homRank_eq_finrank (B.d (i - 1) i),
    ← Module.finrank_eq_rank K (LinearMap.range D)]
  exact_mod_cast (by omega :
    Module.finrank K (LinearMap.range (HomologicalComplex.homologyMap f i).hom) +
      Module.finrank K (LinearMap.range (A.d i (i + 1)).hom) +
      Module.finrank K (LinearMap.range (B.d (i - 1) i).hom) =
    Module.finrank K (LinearMap.range D))

/-- Corollary 6.5 with the differential of Mathlib's mapping cone.
Its sign convention changes no ranks. -/
public theorem homologyMap_rank_mappingCone
    (f : A ⟶ B) [∀ j : ℤ, FiniteDimensional K (A.X j)]
    [∀ j : ℤ, FiniteDimensional K (B.X j)] (i : ℤ) :
    homRank (HomologicalComplex.homologyMap f i) +
        homRank (A.d i (i + 1)) + homRank (B.d (i - 1) i) =
      homRank ((CochainComplex.mappingCone f).d (i - 1) i) := by
  rw [homologyMap_rank_block f i]
  have h1 : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
  have h2 : (ComplexShape.up ℤ).Rel i (i + 1) := by simp
  let inl₁ := homotopyCofiber.inlX f i (i - 1) h1
  let inr₁ := homotopyCofiber.inrX f (i - 1)
  let fst₁ := homotopyCofiber.fstX f (i - 1) i h1
  let snd₁ := homotopyCofiber.sndX f (i - 1)
  let inl₂ := homotopyCofiber.inlX f (i + 1) i h2
  let inr₂ := homotopyCofiber.inrX f i
  let fst₂ := homotopyCofiber.fstX f i (i + 1) h2
  let snd₂ := homotopyCofiber.sndX f i
  -- Linear equivalence `A.X i × B.X (i - 1) ≃ₗ[K] (mappingCone f).X (i - 1)`, `(a, b) ↦ (a, -b)`.
  let to₁ : (A.X i × B.X (i - 1)) →ₗ[K] (CochainComplex.mappingCone f).X (i - 1) :=
    inl₁.hom.comp (LinearMap.fst K (A.X i) (B.X (i - 1))) -
      inr₁.hom.comp (LinearMap.snd K (A.X i) (B.X (i - 1)))
  let inv₁ : (CochainComplex.mappingCone f).X (i - 1) →ₗ[K] (A.X i × B.X (i - 1)) :=
    fst₁.hom.prod (-snd₁.hom)
  have h_e1_left : Function.LeftInverse inv₁ to₁ := by
    intro ⟨a, b⟩
    apply Prod.ext
    · have hif := congrArg (fun m : A.X i ⟶ A.X i => m.hom a)
        (homotopyCofiber.inlX_fstX f i (i - 1) h1)
      have hrf := congrArg (fun m : B.X (i - 1) ⟶ A.X i => m.hom b)
        (homotopyCofiber.inrX_fstX f (i - 1) i h1)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] at hif hrf
      change fst₁.hom (inl₁.hom a - inr₁.hom b) = a
      rw [map_sub]
      exact by dsimp only [fst₁, inl₁, inr₁]; rw [hif, hrf, sub_zero]
    · have his := congrArg (fun m : A.X i ⟶ B.X (i - 1) => m.hom a)
        (homotopyCofiber.inlX_sndX f i (i - 1) h1)
      have hrs := congrArg (fun m : B.X (i - 1) ⟶ B.X (i - 1) => m.hom b)
        (homotopyCofiber.inrX_sndX f (i - 1))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] at his hrs
      change -(snd₁.hom (inl₁.hom a - inr₁.hom b)) = b
      rw [map_sub]
      exact by dsimp only [snd₁, inl₁, inr₁]; rw [his, hrs, zero_sub, neg_neg]
  have h_e1_right : Function.RightInverse inv₁ to₁ := by
    have hmor : ModuleCat.ofHom (to₁.comp inv₁) =
        𝟙 ((CochainComplex.mappingCone f).X (i - 1)) := by
      apply homotopyCofiber.ext_to_X f (i - 1) i h1
      · apply ModuleCat.hom_ext
        ext x
        have hif := congrArg (fun m : A.X i ⟶ A.X i => m.hom (fst₁.hom x))
          (homotopyCofiber.inlX_fstX f i (i - 1) h1)
        have hrf := congrArg (fun m : B.X (i - 1) ⟶ A.X i => m.hom (snd₁.hom x))
          (homotopyCofiber.inrX_fstX f (i - 1) i h1)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
          ModuleCat.hom_zero, LinearMap.zero_apply] at hif hrf
        change fst₁.hom (inl₁.hom (fst₁.hom x) - inr₁.hom (-(snd₁.hom x))) = fst₁.hom x
        rw [map_sub, map_neg, map_neg]
        dsimp only [fst₁, inl₁, inr₁] at hif hrf ⊢
        rw [hif, hrf, neg_zero, sub_zero]
      · apply ModuleCat.hom_ext
        ext x
        have his := congrArg (fun m : A.X i ⟶ B.X (i - 1) => m.hom (fst₁.hom x))
          (homotopyCofiber.inlX_sndX f i (i - 1) h1)
        have hrs := congrArg (fun m : B.X (i - 1) ⟶ B.X (i - 1) => m.hom (snd₁.hom x))
          (homotopyCofiber.inrX_sndX f (i - 1))
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
          ModuleCat.hom_zero, LinearMap.zero_apply] at his hrs
        change snd₁.hom (inl₁.hom (fst₁.hom x) - inr₁.hom (-(snd₁.hom x))) = snd₁.hom x
        rw [map_sub, map_neg, map_neg]
        dsimp only [snd₁, inl₁, inr₁] at his hrs ⊢
        rw [his, hrs, sub_neg_eq_add, zero_add]
    intro x
    simpa using congrArg (fun m => m.hom x) hmor
  let e₁ : (A.X i × B.X (i - 1)) ≃ₗ[K] (CochainComplex.mappingCone f).X (i - 1) :=
    LinearEquiv.ofLinearMap to₁ inv₁ (LinearMap.ext h_e1_right) (LinearMap.ext h_e1_left)
  -- Linear equivalence `(mappingCone f).X i ≃ₗ[K] A.X (i + 1) × B.X i`, `y ↦ (-fst₂ y, snd₂ y)`.
  let to₂ : (CochainComplex.mappingCone f).X i →ₗ[K] (A.X (i + 1) × B.X i) :=
    (-fst₂.hom).prod snd₂.hom
  let inv₂ : (A.X (i + 1) × B.X i) →ₗ[K] (CochainComplex.mappingCone f).X i :=
    (-inl₂.hom).comp (LinearMap.fst K (A.X (i + 1)) (B.X i)) +
      inr₂.hom.comp (LinearMap.snd K (A.X (i + 1)) (B.X i))
  have h_e2_right : Function.RightInverse inv₂ to₂ := by
    intro ⟨a, b⟩
    apply Prod.ext
    · have hif := congrArg (fun m : A.X (i + 1) ⟶ A.X (i + 1) => m.hom a)
        (homotopyCofiber.inlX_fstX f (i + 1) i h2)
      have hrf := congrArg (fun m : B.X i ⟶ A.X (i + 1) => m.hom b)
        (homotopyCofiber.inrX_fstX f i (i + 1) h2)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] at hif hrf
      change -(fst₂.hom (-(inl₂.hom a) + inr₂.hom b)) = a
      rw [map_add, map_neg]
      dsimp only [fst₂, inl₂, inr₂]
      rw [hif, hrf, add_zero, neg_neg]
    · have his := congrArg (fun m : A.X (i + 1) ⟶ B.X i => m.hom a)
        (homotopyCofiber.inlX_sndX f (i + 1) i h2)
      have hrs := congrArg (fun m : B.X i ⟶ B.X i => m.hom b)
        (homotopyCofiber.inrX_sndX f i)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] at his hrs
      change snd₂.hom (-(inl₂.hom a) + inr₂.hom b) = b
      rw [map_add, map_neg]
      dsimp only [snd₂, inl₂, inr₂]
      rw [his, hrs, neg_zero, zero_add]
  have h_e2_left : Function.LeftInverse inv₂ to₂ := by
    have hmor : ModuleCat.ofHom (inv₂.comp to₂) =
        𝟙 ((CochainComplex.mappingCone f).X i) := by
      apply homotopyCofiber.ext_to_X f i (i + 1) h2
      · apply ModuleCat.hom_ext
        ext x
        have hif := congrArg (fun m : A.X (i + 1) ⟶ A.X (i + 1) => m.hom (fst₂.hom x))
          (homotopyCofiber.inlX_fstX f (i + 1) i h2)
        have hrf := congrArg (fun m : B.X i ⟶ A.X (i + 1) => m.hom (snd₂.hom x))
          (homotopyCofiber.inrX_fstX f i (i + 1) h2)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
          ModuleCat.hom_zero, LinearMap.zero_apply] at hif hrf
        change fst₂.hom (-(inl₂.hom (-(fst₂.hom x))) + inr₂.hom (snd₂.hom x)) = fst₂.hom x
        rw [map_add, map_neg, map_neg, map_neg, neg_neg]
        dsimp only [fst₂, inl₂, inr₂] at hif hrf ⊢
        rw [hif, hrf, add_zero]
      · apply ModuleCat.hom_ext
        ext x
        have his := congrArg (fun m : A.X (i + 1) ⟶ B.X i => m.hom (fst₂.hom x))
          (homotopyCofiber.inlX_sndX f (i + 1) i h2)
        have hrs := congrArg (fun m : B.X i ⟶ B.X i => m.hom (snd₂.hom x))
          (homotopyCofiber.inrX_sndX f i)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
          ModuleCat.hom_zero, LinearMap.zero_apply] at his hrs
        change snd₂.hom (-(inl₂.hom (-(fst₂.hom x))) + inr₂.hom (snd₂.hom x)) = snd₂.hom x
        rw [map_add, map_neg, map_neg, map_neg, neg_neg]
        dsimp only [snd₂, inl₂, inr₂] at his hrs ⊢
        rw [his, hrs, zero_add]
    intro x
    simpa using congrArg (fun m => m.hom x) hmor
  let e₂ : (CochainComplex.mappingCone f).X i ≃ₗ[K] (A.X (i + 1) × B.X i) :=
    LinearEquiv.ofLinearMap to₂ inv₂ (LinearMap.ext h_e2_right) (LinearMap.ext h_e2_left)
  -- Verify `e₂ ∘ d ∘ e₁ = cohomologyBlockDifferential f i`.
  have hconj : e₂.toLinearMap.comp
      ((((CochainComplex.mappingCone f).d (i - 1) i).hom).comp e₁.toLinearMap) =
      cohomologyBlockDifferential f i := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    let x : ↑(homotopyCofiber.X (C := ModuleCat.{v} K) f (i - 1)) := to₁ (a, b)
    apply Prod.ext
    · have hdf : fst₂.hom ((homotopyCofiber.d f (i - 1) i).hom x) =
          -((A.d i (i + 1)).hom (fst₁.hom x)) := by
        have h := congrArg (fun m : homotopyCofiber.X f (i - 1) ⟶ A.X (i + 1) => m.hom x)
          (homotopyCofiber.d_fstX f (i - 1) i (i + 1) h1 h2)
        simpa [fst₁, fst₂] using h
      have hif := congrArg (fun m : A.X i ⟶ A.X i => m.hom a)
        (homotopyCofiber.inlX_fstX f i (i - 1) h1)
      have hrf := congrArg (fun m : B.X (i - 1) ⟶ A.X i => m.hom b)
        (homotopyCofiber.inrX_fstX f (i - 1) i h1)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] at hif hrf
      change -fst₂.hom ((homotopyCofiber.d f (i - 1) i).hom x) = (A.d i (i + 1)).hom a
      rw [hdf, neg_neg]
      change (A.d i (i + 1)).hom (fst₁.hom (inl₁.hom a - inr₁.hom b)) = (A.d i (i + 1)).hom a
      rw [map_sub]
      dsimp only [fst₁, inl₁, inr₁]
      rw [hif, hrf, sub_zero]
    · have hds : snd₂.hom ((homotopyCofiber.d f (i - 1) i).hom x) =
          (f.f i).hom (fst₁.hom x) + (B.d (i - 1) i).hom (snd₁.hom x) := by
        have h := congrArg (fun m : homotopyCofiber.X f (i - 1) ⟶ B.X i => m.hom x)
          (homotopyCofiber.d_sndX f (i - 1) i h1)
        simpa [fst₁, snd₁, snd₂] using h
      have hif := congrArg (fun m : A.X i ⟶ A.X i => m.hom a)
        (homotopyCofiber.inlX_fstX f i (i - 1) h1)
      have hrf := congrArg (fun m : B.X (i - 1) ⟶ A.X i => m.hom b)
        (homotopyCofiber.inrX_fstX f (i - 1) i h1)
      have his := congrArg (fun m : A.X i ⟶ B.X (i - 1) => m.hom a)
        (homotopyCofiber.inlX_sndX f i (i - 1) h1)
      have hrs := congrArg (fun m : B.X (i - 1) ⟶ B.X (i - 1) => m.hom b)
        (homotopyCofiber.inrX_sndX f (i - 1))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply] at hif hrf his hrs
      change snd₂.hom ((homotopyCofiber.d f (i - 1) i).hom x) =
        (f.f i).hom a - (B.d (i - 1) i).hom b
      rw [hds]
      change (f.f i).hom (fst₁.hom (inl₁.hom a - inr₁.hom b)) +
          (B.d (i - 1) i).hom (snd₁.hom (inl₁.hom a - inr₁.hom b)) =
        (f.f i).hom a - (B.d (i - 1) i).hom b
      simp only [fst₁, snd₁, inl₁, inr₁, map_sub, hif, hrf, his, hrs, sub_zero, zero_sub, map_neg]
      exact (sub_eq_add_neg _ _).symm
  unfold homRank
  rw [← hconj, LinearMap.range_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr e₁.surjective, Submodule.map_top]
  exact (Submodule.equivMapOfInjective e₂.toLinearMap e₂.injective _).rank_eq.symm

end MathlibExt.HomologicalAlgebra.CohomologyRankWanted
