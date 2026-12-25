/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12DeletionTrace3D
import Mathlib

/-!
# Per-frame trace bound of the free response through the compression (RC1, PT4e glue)

The proof of `lem:step7c-w12` (paper lines 1128-1140) splits the free response
`Q = Q_A + Q_B` with `Q_A` the response to `div G̃_T + φ` (Hilbert–Schmidt, deletion estimate)
and `Q_B` the response to `W_T − φ` (trace class directly, before and after compression):

`‖Q‖₁ ≤ ‖P Q P‖₁ + 2 √k ‖Q_A‖₂ + ‖Q_B‖₁ + ‖P Q_B P‖₁`.

* `trSummable_add`, `_neg`, `_sub`, `trNormB_add_le`: the summable calculus of the stand-in.
* `trSummable_sub_compress`: `Q − P Q P` has summable traces when `Q` is Hilbert–Schmidt and `P`
  has finite corank.
* `trNormB_le_of_split`: the displayed bound.

Status: DONE (PT4e glue; the inputs `Q_A`, `Q_B` come from PT4e parts b, c).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12TraceSplit3D

open MeasureTheory Filter Topology ContinuousLinearMap Module
open scoped _root_.InnerProductSpace ENNReal NNReal

open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12CompressedTrace3D
open MathlibExt.Analysis.Scattering.W12DeletionTrace3D
open MathlibExt.Analysis.Scattering.W12CompressionAlgebra
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.HSCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*}

omit [CompleteSpace H] in
theorem trSummable_add {b : HilbertBasis ι ℂ H} {X Y : H →L[ℂ] H} (hX : TrSummable b X)
    (hY : TrSummable b Y) : TrSummable b (X + Y) := by
  intro Z hZ
  refine ((hX Z hZ).add (hY Z hZ)).congr fun i => ?_
  rw [comp_add, add_apply, inner_add_right]

omit [CompleteSpace H] in
theorem trSummable_neg {b : HilbertBasis ι ℂ H} {X : H →L[ℂ] H} (hX : TrSummable b X) :
    TrSummable b (-X) := by
  intro Z hZ
  refine (hX Z hZ).neg.congr fun i => ?_
  rw [comp_neg, neg_apply, inner_neg_right]

omit [CompleteSpace H] in
theorem trSummable_sub {b : HilbertBasis ι ℂ H} {X Y : H →L[ℂ] H} (hX : TrSummable b X)
    (hY : TrSummable b Y) : TrSummable b (X - Y) := by
  rw [sub_eq_add_neg]
  exact trSummable_add hX (trSummable_neg hY)

omit [CompleteSpace H] in
theorem trNormB_neg (b : HilbertBasis ι ℂ H) (X : H →L[ℂ] H) : trNormB b (-X) = trNormB b X := by
  unfold trNormB trB
  congr 1
  funext Z
  rw [comp_neg]
  simp only [neg_apply, inner_neg_right, tsum_neg, eNorm_neg]

omit [CompleteSpace H] in
/-- **Subadditivity** of `trNormB` for summable pieces. -/
theorem trNormB_add_le (b : HilbertBasis ι ℂ H) {X Y : H →L[ℂ] H} (hX : TrSummable b X)
    (hY : TrSummable b Y) : trNormB b (X + Y) ≤ trNormB b X + trNormB b Y := by
  have h := trNormB_sub_le b hX (trSummable_neg hY)
  rwa [sub_neg_eq_add, trNormB_neg] at h

variable (K : Submodule ℂ H) [K.HasOrthogonalProjection] [FiniteDimensional ℂ Kᗮ]

/-- `Q − P Q P` has summable traces (it is finite rank). -/
theorem trSummable_sub_compress (b : HilbertBasis ι ℂ H) (Q : H →L[ℂ] H) :
    TrSummable b (Q - K.starProjection ∘L Q ∘L K.starProjection) := by
  have e : Q - K.starProjection ∘L Q ∘L K.starProjection =
      Kᗮ.starProjection ∘L Q - -(K.starProjection ∘L Q ∘L Kᗮ.starProjection) := by
    rw [sub_compress_eq, sub_neg_eq_add]
  rw [e]
  exact trSummable_sub (trSummable_finRank b (perpVec K) (fun i => adjoint Q (perpVec K i)) _
    (inner_left_piece K Q)) (trSummable_finRank b
      (fun i => -(K.starProjection (Q (perpVec K i)))) (perpVec K) _ (inner_neg_right_piece K Q))

/-- **The split bound**: for `Q = Q_A + Q_B` with `Q_A` Hilbert–Schmidt (`BesselBound Q_A M`),
`finrank Kᗮ ≤ k`, and `P Q P`, `Q_B`, `P Q_B P` with summable traces,
`trNorm Q ≤ trNorm (P Q P) + 2 √k √M + trNorm Q_B + trNorm (P Q_B P)`. -/
theorem trNormB_le_of_split (b : HilbertBasis ι ℂ H) {Q QA QB : H →L[ℂ] H} (hsplit : Q = QA + QB)
    {M : ℝ} (hA : BesselBound QA M) {k : ℕ} (hk : finrank ℂ Kᗮ ≤ k)
    (hPQP : TrSummable b (K.starProjection ∘L Q ∘L K.starProjection)) (hB : TrSummable b QB)
    (hPB : TrSummable b (K.starProjection ∘L QB ∘L K.starProjection)) :
    trNormB b Q ≤ trNormB b (K.starProjection ∘L Q ∘L K.starProjection) +
      ENNReal.ofReal (2 * (√k * √M)) + trNormB b QB +
      trNormB b (K.starProjection ∘L QB ∘L K.starProjection) := by
  set P := K.starProjection
  have e : Q = P ∘L Q ∘L P + (QA - P ∘L QA ∘L P) + (QB - P ∘L QB ∘L P) := by
    rw [hsplit, add_comp, comp_add]
    abel
  have hA' := trSummable_sub_compress K b QA
  have h1 := trNormB_add_le b (trSummable_add hPQP hA') (trSummable_sub hB hPB)
  have h2 := trNormB_add_le b hPQP hA'
  have h3 := trNormB_sub_le b hB hPB
  have h4 := trNormB_sub_compress_le K b hA hk
  calc trNormB b Q = trNormB b (P ∘L Q ∘L P + (QA - P ∘L QA ∘L P) + (QB - P ∘L QB ∘L P)) := by
        rw [← e]
    _ ≤ trNormB b (P ∘L Q ∘L P) + trNormB b (QA - P ∘L QA ∘L P) +
        (trNormB b QB + trNormB b (P ∘L QB ∘L P)) :=
        h1.trans (add_le_add h2 h3)
    _ ≤ trNormB b (P ∘L Q ∘L P) + ENNReal.ofReal (2 * (√k * √M)) +
        (trNormB b QB + trNormB b (P ∘L QB ∘L P)) := by gcongr
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.W12TraceSplit3D
