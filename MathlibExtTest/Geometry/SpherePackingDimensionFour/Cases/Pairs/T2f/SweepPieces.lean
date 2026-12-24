module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.SweepPieces

public section

set_option autoImplicit false

open D4Packing.CasePairs.T2f

/-- `Sweep` is a real condition: a row equal to `1` is not at most `0` on a nonempty piece. -/
example : ¬ Sweep 0 0 0 0 0 0 0 0 0 0 (fun _ _ _ _ _ _ => 1) := by
  intro H
  have h := H 0 (by simp [markBranches, List.finRange]) 0 (by simp [capParts]) 0 (by simp [capParts])
    0 (by simp [capParts]) 0 0 0 0 (by
      simp [markBranches, boxRows, capParts, Row.ok, eV, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop])
    (by norm_num) (by simp [capParts, Cap.val]) (by norm_num) (by simp [capParts, Cap.val])
    (by norm_num) (by simp [capParts, Cap.val]) (by norm_num)
  norm_num at h

/-- The first listed bound belongs to the first type. -/
example : rowL [(0, 0, 0), (0, 0, 1)] [5, 7] (0, 0, 1) = 7 := by decide +kernel
