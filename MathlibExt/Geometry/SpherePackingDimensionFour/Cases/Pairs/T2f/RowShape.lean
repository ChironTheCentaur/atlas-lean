/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Bridge for the slices of the pair (26,24), targeting M. Jaswal, "The sphere packing problem in
dimension 4" (2026), certificate deposit doi:10.5281/zenodo.25255648 (CC BY 4.0) and Lean package
doi:10.5281/zenodo.25255650 (Apache-2.0).
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.QuadCharts
public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.MeanData

/-!
# BB7-T2f G3d: the triple rows of a mean-mode certificate in the shape of the vertex charts

`markedData_ofM` (G3b) gives triple rows `mainT S (fd.G3 S) t + M.movT S t`
(`tripleRowsG`). `triplePiece_of_vertexCharts` (G3c) wants a row of the shape
`A + B₀ a + B₁ b + B₂ d + qf Q ![a, b, d]` with `Q` constant. This file shows that the rows have
that shape when the flows of the move data are the deposit's (`build_rows`: a flow polynomial
`f₀(x) + f₁(x) a + f₂(x) b` plus the moved angle `κ a b`, `κ` a constant per triple and side type,
`FlowBilin`):

* `RootAff g3`: `g3` is affine in the root's mark and ignores the other two marks;
  `rootAff_G3` proves it for `FormData.G3` (the weights `ω_α` are affine).
* `tripleRow_shape`: then `mainT S g3 t + M.movT S t` is
  `R(0) + Σ (R(e_i) − R(0)) u_i + qf (Qt κ t) u`, with `Qt κ t` the strictly upper triangular
  matrix of `−κ_{t,p}/m_{t,p}` on the three sides (`p` the side's type, `m` the number of sides
  of `t` of that type).
* `triplePiece_of_row`: G3c's chart theorem for these rows.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace D4Packing.CasePairs.T2f.Quad

open Finset D4Packing.MarkedBridge D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- `g3` is affine in the mark of the root (`α + β a`) and does not depend on the other marks. -/
def RootAff (g3 : Fn3 C) : Prop :=
  ∃ α β : C → C → C → ℝ → ℝ → ℝ → ℝ, ∀ r s t X Y Z a b d,
    g3 r s t X Y Z a b d = α r s t X Y Z + β r s t X Y Z * a

/-- The flows are the deposit's: `f₀(x) + f₁(x) a + f₂(x) b + κ a b`, `κ` constant. -/
def FlowBilin (M : MoveData C) (κ : C × C × C → C × C → ℝ) : Prop :=
  ∃ f0 f1 f2 : C × C × C → C × C → ℝ → ℝ, ∀ t p y a b,
    M.flow t p y a b = f0 t p y + f1 t p y * a + f2 t p y * b + κ t p * a * b

/-- The weight `ω_α` is affine in the mark. -/
theorem om_eq (S : System C ι) (α : Fin 2) (r : C) (a : ℝ) :
    om S α r a = (if α = 0 then 1 else 0) + (if α = 0 then -(1 / S.h r) else 1) * a := by
  unfold om; split_ifs <;> ring

/-- An affine function of `a`, as a sum. -/
theorem sum_affine {κ : Type} (s : Finset κ) (p q : κ → ℝ) (a : ℝ) :
    ∑ i ∈ s, (p i + q i * a) = ∑ i ∈ s, p i + (∑ i ∈ s, q i) * a := by
  rw [sum_add_distrib, sum_mul]

/-- **`FormData.G3` is affine in the root's mark.** -/
theorem rootAff_G3 (S : System C ι) (fd : FormData C) : RootAff (fd.G3 S) := by
  refine ⟨fun r s t X Y Z => fd.G3 S r s t X Y Z 0 0 0,
    fun r s t X Y Z => fd.G3 S r s t X Y Z 1 0 0 - fd.G3 S r s t X Y Z 0 0 0,
    fun r s t X Y Z a b d => ?_⟩
  simp only [FormData.G3]
  set P : Fin 2 → ℕ → ℝ := fun α k =>
    (∑ t1 : Fin (D4Packing.Engine.blen (fd.deg α r s) k),
        ∑ t2 : Fin (D4Packing.Engine.blen (fd.deg α r t) k),
          X ^ (t1 : ℕ) * (Y ^ (t2 : ℕ) * fd.F α r k (some (s, t1)) (some (t, t2))))
      * D4Packing.Engine.Hk k X Y Z with hP
  have e : ∀ x : ℝ, (∑ α : Fin 2, ∑ k ∈ range (fd.nr α r), om S α r x * P α k) =
      ∑ α : Fin 2, ∑ k ∈ range (fd.nr α r),
        ((if α = 0 then 1 else 0) * P α k + ((if α = 0 then -(1 / S.h r) else 1) * P α k) * x) :=
    fun x => sum_congr rfl fun α _ => sum_congr rfl fun k _ => by rw [om_eq]; ring
  rw [e a, e 0, e 1]
  simp only [sum_affine]
  ring

/-- The constant matrix of the products of marks of a triple row: `−κ_{t,p}/m_{t,p}` on the
sides `01`, `02`, `12`. -/
noncomputable def Qt (κ : C × C × C → C × C → ℝ) (t : C × C × C) : Fin 3 → Fin 3 → ℝ :=
  ![![0, -(κ t (sideT t 0) / cntS t (sideT t 0)), -(κ t (sideT t 1) / cntS t (sideT t 1))],
    ![0, 0, -(κ t (sideT t 2) / cntS t (sideT t 2))],
    ![0, 0, 0]]

theorem qf_Qt (κ : C × C × C → C × C → ℝ) (t : C × C × C) (a b d : ℝ) :
    qf (Qt κ t) ![a, b, d] = -(κ t (sideT t 0) / cntS t (sideT t 0)) * a * b
      - κ t (sideT t 1) / cntS t (sideT t 1) * a * d
      - κ t (sideT t 2) / cntS t (sideT t 2) * b * d := by
  rw [qf_eq]; simp [Qt]; ring

/-- The triple row of type `t`. -/
noncomputable def trow (S : System C ι) (g3 : Fn3 C) (M : MoveData C) (t : C × C × C) :
    ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun X Y Z A B D =>
  mainT S g3 t.1 t.2.1 t.2.2 X Y Z A B D + M.movT S t X Y Z A B D

/-- **The triple rows have the shape of the vertex charts**: affine in the marks plus the
constant form `Qt κ t`. -/
theorem tripleRow_shape (S : System C ι) {g3 : Fn3 C} (hg3 : RootAff g3) {M : MoveData C}
    {κ : C × C × C → C × C → ℝ} (hM : FlowBilin M κ) (t : C × C × C) (X Y Z A B D : ℝ) :
    trow S g3 M t X Y Z A B D = trow S g3 M t X Y Z 0 0 0
      + (trow S g3 M t X Y Z 1 0 0 - trow S g3 M t X Y Z 0 0 0) * A
      + (trow S g3 M t X Y Z 0 1 0 - trow S g3 M t X Y Z 0 0 0) * B
      + (trow S g3 M t X Y Z 0 0 1 - trow S g3 M t X Y Z 0 0 0) * D
      + qf (Qt κ t) ![A, B, D] := by
  obtain ⟨α, β, hg⟩ := hg3
  obtain ⟨f0, f1, f2, hf⟩ := hM
  rw [qf_Qt]
  simp only [trow, mainT, perms3, termσ, MoveData.movT, MoveData.sideTerm, hg, hf,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, sd3]
  ring

/-- **G3c's chart theorem for the triple rows of a certificate**: a `TriplePiece` of the row of
type `t` from the box normals, `QuadOK` for `Qt κ t` and the vertex charts. -/
theorem triplePiece_of_row (S : System C ι) {g3 : Fn3 C} (hg3 : RootAff g3) {M : MoveData C}
    {κ : C × C × C → C × C → ℝ} (hM : FlowBilin M κ) (t : C × C × C)
    {rows : List (Row 3)} {c01 c02 c12 : Cap 3} {L : ℝ}
    (hbox : HasBoxNormals rows) (hQ : QuadOK rows c01 c02 c12 (Qt κ t))
    (hch : VertexCharts rows c01 c02 c12 L (trow S g3 M t)) :
    TriplePiece rows c01 c02 c12 L (trow S g3 M t) :=
  triplePiece_of_vertexCharts (fun X Y Z => trow S g3 M t X Y Z 0 0 0)
    (fun X Y Z => trow S g3 M t X Y Z 1 0 0 - trow S g3 M t X Y Z 0 0 0)
    (fun X Y Z => trow S g3 M t X Y Z 0 1 0 - trow S g3 M t X Y Z 0 0 0)
    (fun X Y Z => trow S g3 M t X Y Z 0 0 1 - trow S g3 M t X Y Z 0 0 0) (Qt κ t)
    (fun X Y Z a b d => tripleRow_shape S hg3 hM t X Y Z a b d) hbox hQ hch

/-- The rows of `tripleRowsG` are `trow`. -/
theorem tripleRowsG_R (S : System C ι) (g3 : Fn3 C) (M : MoveData C)
    (Dt : C × C × C → Set ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ)) (Lt : C × C × C → ℝ) :
    ∀ ρ ∈ tripleRowsG S g3 M Dt Lt, ∃ t ∈ M.ts, ρ.R = trow S g3 M t ∧ ρ.D = Dt t ∧ ρ.L = Lt t ∧
      ρ.r = t.1 ∧ ρ.s = t.2.1 ∧ ρ.t = t.2.2 := by
  intro ρ hρ
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hρ
  exact ⟨t, ht, rfl, rfl, rfl, rfl, rfl, rfl⟩

end D4Packing.CasePairs.T2f.Quad
