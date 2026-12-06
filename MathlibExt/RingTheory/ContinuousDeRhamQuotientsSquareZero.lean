/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ContinuousDeRhamQuotients

/-!
# Square zero of the continuous quotient extended connection

Proves `WantedExt.RingTheory.ContinuousDeRhamQuotients.extendedConnectionSquareZero`: if a native
connection `nabla` on a `B`-module `M` relative to a continuous quotient `Q` of `Ω[B⁄A]` is
integrable (its curvature composite vanishes in degree `1`), then its canonical extension
`Q.extended M nabla` squares to zero in every degree `n`.

The proof establishes the graded Leibniz rule for the descended de Rham differential against
left exterior multiplication by a `1`-form on spanning generators `b₀ • d b₁` and
`c₀ • (d c₁ ∧ ⋯ ∧ d c_p)`, lifts it to `M ⊗[B] ⋀^p Ω`, and cancels the mixed terms against the
`d² = 0` and integrability terms.

Source: Stacks Tags 07HY and 07I0; completed Atlas PR2245
`76de3f2665f9c44b06932f9861ee9aae65e04395`, AxiomMath/Stacks
`c496df0d9beea9deaeabcea8492605f9a0a2313b`, Apache 2.0.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace WantedExt.RingTheory.ContinuousDeRhamQuotients

open _root_.KaehlerDifferential
open MathlibExt.DeRhamSource
open MathlibExt.DeRhamSource.Crystalline
open MathlibExt.DeRhamSource.Stacks.DeRham.DifferentialDescent
open MathlibExt.RingTheory.ContinuousDeRhamQuotients
open scoped TensorProduct

universe u

section Helpers

variable {A B Omega : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup Omega] [Module B Omega]

private def wedge2 (p : ℕ) :
    (⋀[B]^2 Omega) →ₗ[B] (⋀[B]^p Omega) →ₗ[B] (⋀[B]^(p + 2) Omega) :=
  LinearMap.mk₂ B
    (fun η ω => ⟨(η : ExteriorAlgebra B Omega) * (ω : ExteriorAlgebra B Omega), by
      rw [add_comm]
      exact SetLike.mul_mem_graded η.2 ω.2⟩)
    (fun η₁ η₂ ω => Subtype.ext (by push_cast; rw [add_mul]))
    (fun c η ω => Subtype.ext (by push_cast; rw [smul_mul_assoc]))
    (fun η ω₁ ω₂ => Subtype.ext (by push_cast; rw [mul_add]))
    (fun c η ω => Subtype.ext (by push_cast; rw [mul_smul_comm]))

private theorem wedge2_coe (p : ℕ) (η : ⋀[B]^2 Omega) (ω : ⋀[B]^p Omega) :
    (wedge2 p η ω : ExteriorAlgebra B Omega) =
      (η : ExteriorAlgebra B Omega) * (ω : ExteriorAlgebra B Omega) := rfl

private theorem oneEquiv_symm_eq_ιMulti (α : Omega) :
    (exteriorPower.oneEquiv B Omega).symm α = exteriorPower.ιMulti B 1 (fun _ => α) := by
  apply (exteriorPower.oneEquiv B Omega).injective
  simp [exteriorPower.oneEquiv_ιMulti]

private theorem oneEquiv_symm_coe (α : Omega) :
    ((exteriorPower.oneEquiv B Omega).symm α : ExteriorAlgebra B Omega) =
      ExteriorAlgebra.ι B α := by
  rw [oneEquiv_symm_eq_ιMulti, coe_ιMulti_one]

private theorem wedge2_leftWedge (p : ℕ) (β α : Omega) (ω : ⋀[B]^p Omega) :
    wedge2 p (leftWedge 1 β ((exteriorPower.oneEquiv B Omega).symm α)) ω =
      leftWedge (p + 1) β (leftWedge p α ω) := by
  apply Subtype.ext
  rw [wedge2_coe, leftWedge_coe, oneEquiv_symm_coe, leftWedge_coe, leftWedge_coe, mul_assoc]

private theorem descendedDifferential_algebraMap_smul
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1)) (p : ℕ)
    (a : A) (ω : ⋀[B]^p Omega) :
    descendedDifferential dΩ p (algebraMap A B a • ω) =
      algebraMap A B a • descendedDifferential dΩ p ω := by
  change RestrictScalars.addEquiv A B _
      (dΩ p ((RestrictScalars.addEquiv A B (⋀[B]^p Omega)).symm (algebraMap A B a • ω))) =
    algebraMap A B a • RestrictScalars.addEquiv A B _
      (dΩ p ((RestrictScalars.addEquiv A B (⋀[B]^p Omega)).symm ω))
  rw [RestrictScalars.addEquiv_symm_map_algebraMap_smul, map_smul,
    RestrictScalars.addEquiv_map_smul]

private theorem descendedDifferential_leftWedge
    (π : Ω[B⁄A] →ₗ[B] Omega) (hπ : Function.Surjective π)
    (dΩ : ∀ p, TgtA A B Omega p →ₗ[A] TgtA A B Omega (p + 1))
    (hrule : SourceDeRham.SatisfiesRule π dΩ)
    (p : ℕ) (α : Omega) (ω : ⋀[B]^p Omega) :
    descendedDifferential dΩ (p + 1) (leftWedge p α ω) =
      wedge2 p (descendedDifferential dΩ 1 ((exteriorPower.oneEquiv B Omega).symm α)) ω -
        leftWedge (p + 1) α (descendedDifferential dΩ p ω) := by
  classical
  let _ : Module A Omega := Module.compHom Omega (algebraMap A B)
  let _ : IsScalarTower A B Omega := ⟨fun a c x => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let _ : Module A (⋀[B]^p Omega) := Module.compHom (⋀[B]^p Omega) (algebraMap A B)
  let _ : IsScalarTower A B (⋀[B]^p Omega) := ⟨fun a c x => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have hspan_one : Submodule.span A
      (Set.range fun b : Fin 2 → B => b 0 • SourceDeRham.targetD π (b 1)) = ⊤ := by
    have h1 := span_range_smul_ιMulti_eq_top (R := A) (SourceDeRham.targetD π)
      (targetD_span π hπ) 1
    let e := exteriorPower.oneEquiv B Omega
    have hmap : Submodule.map (e.toLinearMap.restrictScalars A)
        (Submodule.span A (Set.range fun c : Fin 2 → B =>
          c 0 • exteriorPower.ιMulti B 1 fun i => SourceDeRham.targetD π (c i.succ))) = ⊤ := by
      rw [h1, Submodule.map_top, LinearMap.range_eq_top]
      exact e.surjective
    rw [Submodule.map_span] at hmap
    convert hmap using 2
    ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, map_smul, exteriorPower.oneEquiv_ιMulti, e]
    rfl
  have hspan_p : Submodule.span A
      (Set.range fun c : Fin (p + 1) → B =>
        c 0 • exteriorPower.ιMulti B p fun i => SourceDeRham.targetD π (c i.succ)) = ⊤ :=
    span_range_smul_ιMulti_eq_top (R := A) (SourceDeRham.targetD π) (targetD_span π hπ) p
  have hα_mem : α ∈ Submodule.span A
      (Set.range fun b : Fin 2 → B => b 0 • SourceDeRham.targetD π (b 1)) := by
    rw [hspan_one]
    exact Submodule.mem_top
  induction hα_mem using Submodule.span_induction with
  | zero => simp
  | add α₁ α₂ _ _ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    abel
  | smul a α₁ _ ih =>
    have hsm : a • α₁ = algebraMap A B a • α₁ := (IsScalarTower.algebraMap_smul B a α₁).symm
    rw [hsm, map_smul, LinearMap.smul_apply, descendedDifferential_algebraMap_smul,
      map_smul, descendedDifferential_algebraMap_smul, map_smul, LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply, ← smul_sub, ← ih]
  | mem α₁ hα₁ =>
    obtain ⟨b, rfl⟩ := hα₁
    have hω_mem : ω ∈ Submodule.span A
        (Set.range fun c : Fin (p + 1) → B =>
          c 0 • exteriorPower.ιMulti B p fun i => SourceDeRham.targetD π (c i.succ)) := by
      rw [hspan_p]
      exact Submodule.mem_top
    induction hω_mem using Submodule.span_induction with
    | zero => simp
    | add ω₁ ω₂ _ _ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
      abel
    | smul a ω₁ _ ih =>
      have hsm : a • ω₁ = algebraMap A B a • ω₁ := (IsScalarTower.algebraMap_smul B a ω₁).symm
      rw [hsm, map_smul (leftWedge p _), descendedDifferential_algebraMap_smul,
        map_smul (wedge2 p _), descendedDifferential_algebraMap_smul,
        map_smul (leftWedge (p + 1) _), ← smul_sub, ← ih]
    | mem ω₁ hω₁ =>
      obtain ⟨c, rfl⟩ := hω₁
      let c' : Fin (p + 2) → B := Fin.cons (b 0 * c 0) (Fin.cons (b 1) (fun i => c i.succ))
      have hlw : leftWedge p (b 0 • SourceDeRham.targetD π (b 1))
          (SourceDeRham.tgtGen π p c) = SourceDeRham.tgtGen π (p + 1) c' := by
        apply Subtype.ext
        simp only [SourceDeRham.tgtGen, map_smul, LinearMap.smul_apply, leftWedge_coe,
          Submodule.coe_smul, coe_ιMulti_succ, c', Fin.cons_zero, Fin.cons_succ]
        rw [smul_smul, mul_comm]
      have hone : (exteriorPower.oneEquiv B Omega).symm (b 0 • SourceDeRham.targetD π (b 1)) =
          SourceDeRham.tgtGen π 1 b := by
        rw [map_smul, oneEquiv_symm_eq_ιMulti]
        rfl
      change descendedDifferential dΩ (p + 1)
          (leftWedge p (b 0 • SourceDeRham.targetD π (b 1)) (SourceDeRham.tgtGen π p c)) =
        wedge2 p (descendedDifferential dΩ 1
            ((exteriorPower.oneEquiv B Omega).symm (b 0 • SourceDeRham.targetD π (b 1))))
            (SourceDeRham.tgtGen π p c) -
          leftWedge (p + 1) (b 0 • SourceDeRham.targetD π (b 1))
            (descendedDifferential dΩ p (SourceDeRham.tgtGen π p c))
      rw [hlw, hone]
      have hr1 : descendedDifferential dΩ (p + 1) (SourceDeRham.tgtGen π (p + 1) c') =
          SourceDeRham.tgtGenRes π (p + 1) c' := hrule (p + 1) c'
      have hr2 : descendedDifferential dΩ 1 (SourceDeRham.tgtGen π 1 b) =
          SourceDeRham.tgtGenRes π 1 b := hrule 1 b
      have hr3 : descendedDifferential dΩ p (SourceDeRham.tgtGen π p c) =
          SourceDeRham.tgtGenRes π p c := hrule p c
      rw [hr1, hr2, hr3]
      apply Subtype.ext
      rw [Submodule.coe_sub, wedge2_coe, leftWedge_coe]
      simp only [SourceDeRham.tgtGenRes, SourceDeRham.tgtGen]
      have hb1 : (fun i : Fin 1 => SourceDeRham.targetD π (b i.succ)) =
          fun _ => SourceDeRham.targetD π (b 1) := by
        funext i
        fin_cases i
        rfl
      rw [coe_ιMulti_succ, coe_ιMulti_succ, coe_ιMulti_succ, hb1, coe_ιMulti_one, coe_ιMulti_succ]
      simp only [c', Fin.cons_zero, Fin.cons_succ]
      have hd : SourceDeRham.targetD π (b 0 * c 0) =
          b 0 • SourceDeRham.targetD π (c 0) + c 0 • SourceDeRham.targetD π (b 0) := by
        simp only [SourceDeRham.targetD]
        rw [Derivation.leibniz]
        simp only [map_add, map_smul]
      rw [hd, map_add, map_smul, map_smul, map_smul, Submodule.coe_smul,
        add_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
      have hswap : ExteriorAlgebra.ι B (SourceDeRham.targetD π (c 0)) *
          ExteriorAlgebra.ι B (SourceDeRham.targetD π (b 1)) =
          -(ExteriorAlgebra.ι B (SourceDeRham.targetD π (b 1)) *
            ExteriorAlgebra.ι B (SourceDeRham.targetD π (c 0))) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      rw [← mul_assoc, hswap, neg_mul, smul_neg, ← mul_assoc, add_comm, sub_eq_add_neg]
      simp only [mul_assoc]

end Helpers

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A] [IsTopologicalRing B]
  (Q : ContinuousQuotient A B) (M : Type u) [AddCommGroup M] [Module B M]
  (nabla : Q.NativeConnection M)

set_option linter.unusedSectionVars false in
/-- An integrable native connection on a continuous quotient has square-zero extended connection
in every degree. -/
public theorem extendedConnectionSquareZero (h : Q.IsIntegrable M nabla) :
    Q.ExtensionSquareZero M nabla := by
  let S := sourceDeRham A B
  let E := Q.extended M nabla
  have hrule : SourceDeRham.SatisfiesRule Q.quotient E.deRhamDifferential :=
    (Classical.choose_spec
      (exists_unique_quotient_deRhamDifferential S Q.quotient Q.surjective Q.generation)).2.1
  let F : ∀ p : ℕ, M ⊗[B] (⋀[B]^p Q.omega) →+ M ⊗[B] (⋀[B]^(p + 1) Q.omega) := fun p =>
    { toFun := fun x => RestrictScalars.addEquiv A B _
        (E.toLinearMap p ((RestrictScalars.addEquiv A B _).symm x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  let d : ∀ p : ℕ, (⋀[B]^p Q.omega) →+ (⋀[B]^(p + 1) Q.omega) :=
    fun p => descendedDifferential E.deRhamDifferential p
  have hF_tmul : ∀ (p : ℕ) (m : M) (ω : ⋀[B]^p Q.omega),
      F p (m ⊗ₜ[B] ω) =
        TensorProduct.map LinearMap.id ((leftWedge p).flip ω) (nabla m) + m ⊗ₜ[B] d p ω := by
    intro p m ω
    exact E.map_tmul p m ω
  have hd_sq : ∀ (p : ℕ) (ω : ⋀[B]^p Q.omega), d (p + 1) (d p ω) = 0 := by
    intro p ω
    have hsq := LinearMap.congr_fun (E.deRhamDifferential_comp_self p)
      ((RestrictScalars.addEquiv A B _).symm ω)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hsq
    change RestrictScalars.addEquiv A B _ (E.deRhamDifferential (p + 1)
      ((RestrictScalars.addEquiv A B _).symm (RestrictScalars.addEquiv A B _
        (E.deRhamDifferential p ((RestrictScalars.addEquiv A B _).symm ω))))) = 0
    simp only [AddEquiv.symm_apply_apply, hsq, map_zero]
  have hF_step : ∀ (p : ℕ) (ω : ⋀[B]^p Q.omega) (t : M ⊗[B] Q.omega),
      F (p + 1) (TensorProduct.map LinearMap.id ((leftWedge p).flip ω) t) =
        TensorProduct.map LinearMap.id ((wedge2 p).flip ω)
          (F 1 (TensorProduct.map LinearMap.id
            (exteriorPower.oneEquiv B Q.omega).symm.toLinearMap t)) -
        TensorProduct.map LinearMap.id ((leftWedge (p + 1)).flip (d p ω)) t := by
    intro p ω t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
      abel
    | tmul m' α =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.flip_apply,
        LinearEquiv.coe_coe]
      rw [hF_tmul (p + 1), hF_tmul 1, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.flip_apply]
      have hcomp : TensorProduct.map LinearMap.id ((wedge2 p).flip ω)
          (TensorProduct.map LinearMap.id
            ((leftWedge 1).flip ((exteriorPower.oneEquiv B Q.omega).symm α)) (nabla m')) =
          TensorProduct.map LinearMap.id ((leftWedge (p + 1)).flip (leftWedge p α ω))
            (nabla m') := by
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
        congr 2
        apply LinearMap.ext
        intro β
        exact wedge2_leftWedge p β α ω
      rw [hcomp, descendedDifferential_leftWedge Q.quotient Q.surjective E.deRhamDifferential
        hrule p α ω, TensorProduct.tmul_sub]
      abel
  intro p
  ext x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  apply (RestrictScalars.addEquiv A B _).injective
  rw [map_zero]
  change F (p + 1) (F p (RestrictScalars.addEquiv A B _ x)) = 0
  generalize RestrictScalars.addEquiv A B _ x = y
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | tmul m ω =>
    rw [hF_tmul p m ω, map_add, hF_step p ω (nabla m), hF_tmul (p + 1) m (d p ω), hd_sq p ω,
      TensorProduct.tmul_zero, add_zero]
    have hcurv : F 1 (TensorProduct.map LinearMap.id
        (exteriorPower.oneEquiv B Q.omega).symm.toLinearMap (nabla m)) = 0 := by
      have hm := h.comp_eq_zero m
      change RestrictScalars.addEquiv A B _ (E.toLinearMap 1
        ((RestrictScalars.addEquiv A B _).symm (TensorProduct.map LinearMap.id
          (exteriorPower.oneEquiv B Q.omega).symm.toLinearMap (nabla m)))) = 0
      rw [show E.toLinearMap 1 ((RestrictScalars.addEquiv A B _).symm
          (TensorProduct.map LinearMap.id
            (exteriorPower.oneEquiv B Q.omega).symm.toLinearMap (nabla m))) = 0 from hm]
      simp
    rw [hcurv, map_zero]
    abel

end WantedExt.RingTheory.ContinuousDeRhamQuotients
