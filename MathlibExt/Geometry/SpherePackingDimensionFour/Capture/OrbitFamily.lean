/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitGroup

@[expose] public section

set_option autoImplicit false

/-!
# Every element of the 1152 permutes the family

`famPerm_gen1` and `famPerm_gen2` say that left composition by either generator permutes the family
`famW`. Along the stored tree every element is a product of generators (`tree_ok`), so left
composition by any element `famW k` permutes the family too (`famPerm_famW`). This is what lets an
orbit sum `Σ_j f(famW j (famW k y))` be reindexed to `Σ_j f(famW j y)` for a routing witness `k`.
-/

namespace D4Packing.Capture.Files

open OrbitSum

lemma famPerm_gsig (b : Bool) : FamPerm famW (gsig b).act := by
  cases b
  · exact famPerm_gen1
  · exact famPerm_gen2

/-- Left composition by any of the 1152 stored elements permutes the family. -/
theorem famPerm_famS (k : ℕ) (hk : k < 1152) : FamPerm famW (famS k).act := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [act_eq_of_agree (τ := SPerm.id') (fun c => by
        rw [(root_ok c).1, (root_ok c).2]; exact ⟨rfl, rfl⟩)]
      have : (SPerm.id' : SPerm 96).act = id := funext SPerm.act_id'
      rw [this]
      exact famPerm_id famW
    · have ht := tree_ok k hk h0
      rw [← act_eq_of_agree ht.2]
      have hc : ((gsig (gbT.testBit k)).comp (famS (tget parT k))).act =
          (gsig (gbT.testBit k)).act ∘ (famS (tget parT k)).act :=
        funext fun y => (SPerm.act_comp _ _ y).symm
      rw [hc]
      exact (famPerm_gsig _).comp (ih _ ht.1 (by omega))

theorem famPerm_famW (k : Fin 1152) : FamPerm famW (famW k) := famPerm_famS k k.2

end D4Packing.Capture.Files
