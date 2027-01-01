/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.MarkedBound.Bridge.Assembly

@[expose] public section

set_option autoImplicit false
set_option linter.style.openClassical false

/-!
# The marked-certificate bridge: the certificate conditions

`Υ` of a certificate given by data is a certificate of `IsCertificateF` once its matrices `Q_k`
(on all the labels `C × Bool`) and `F_{α,r,k}` are positive semidefinite and every `ū_r > 0`.
Positive semidefiniteness follows from a decomposition `M = Σ_i d_i v_i v_iᵀ` with `d_i ≥ 0`
(an `LDLᵀ` decomposition).
-/

namespace D4Packing.MarkedBridge

open Finset Matrix D4Packing.PackingBounds D4Packing.Marked
open scoped Classical

variable {C ι : Type} [Fintype C] [Fintype ι]

/-- A matrix `Σ_i d_i v_i v_iᵀ` with `d_i ≥ 0` is positive semidefinite. -/
theorem posSemidef_of_ldl {n κ : Type} (M : Matrix n n ℝ) (s : Finset κ)
    (d : κ → ℝ) (v : κ → n → ℝ) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hM : ∀ a b, M a b = ∑ i ∈ s, d i * (v i a * v i b)) : M.PosSemidef := by
  have e : M = ∑ i ∈ s, d i • vecMulVec (v i) (star (v i)) := by
    ext a b
    rw [hM, Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp [vecMulVec_apply]
  rw [e]
  exact posSemidef_sum s fun i hi => (posSemidef_vecMulVec_self_star (v i)).smul (hd i hi)

namespace FormData

variable (fd : FormData C)

/-- `Q_k` on all the labels `C × Bool`. -/
def Qfull (k : ℕ) : Matrix (C × Bool) (C × Bool) ℝ := fun l l' => (fd.Q k l l' : ℝ)

/-- **`Υ` is a certificate** when its matrices are positive semidefinite. -/
theorem isCertificateF (S : System C ι) (hpos : ∀ r, 0 < S.h r)
    (hQ : ∀ k < fd.K, (fd.Qfull (k + 1)).PosSemidef)
    (hF : ∀ α r k, k < fd.nr α r → (fd.Fm α r k).PosSemidef) :
    D4Packing.MarkedExplicit.IsCertificateF S (fd.ups S) := by
  refine ⟨fd.terms S, fun t ht => ?_, fun x u => rfl⟩
  unfold terms at ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    have hk' := List.mem_range.mp hk
    exact D4Packing.MarkedExplicit.IsTermF.globalRand (k + 1) (by omega) _
      ((hQ k hk').submatrix fun l : S.Lab => l.1)
  · obtain ⟨α, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    exact D4Packing.MarkedExplicit.IsTermF.rootA r α (fun _ => hpos r) k _ _
      (hF α r k (List.mem_range.mp hk)) _

end FormData

end D4Packing.MarkedBridge
