/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Floor
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Line tables and gaps by exclusion: the certificate definitions (Jaswal 2026)

Source: M. Jaswal, *The sphere packing problem in dimension 4* (2026), doi:10.5281/zenodo.25255648,
Appendix D, Section D.6 ("Line tables", "Gaps by exclusion"); Lean package
doi:10.5281/zenodo.25255650, files `D4Packing/Bridge/{Defs,EigCert,RowCert,Cuts,Classes,Classes18,
Checks}.lean`.

This module restates, token for token, the definitions behind two of the package's 34 certificate
hypotheses (`Hypotheses.PoleChecks.lines` and `.exclusions`, `HYPOTHESES.md` rows `lines` and
`exclusions`): the eigenvalue certificate `PhiCert`, the line-table certificates `DeadCert`,
`AliveCert`, `HalfFrameCert` and `LineRowCheck`, the cuts `FarCut`, `DefCut` and the exclusion
certificate `ExclCert` / `ExclCheck`, and the two checks `LineRowsCheck` and `ExclChecks` of
`D4Packing/Bridge/Checks.lean`. Only definitions are taken; the soundness theorems of the package
(`dead_sound`, `excl_gap`, …) are not needed to discharge the checks and are not ported here.

Changes from the package: the files are not `noncomputable` and do not `open Classical` (every
condition is decidable with its standard instance, so the certificates can be checked by the
kernel); `congrM` and `gramCol` bind `n` themselves instead of through a `variable`; the tables
`class2` and `class18` are regenerated from the deposit's `c26_classes.bin` and `c18_classes.bin`
with one row per line (the generator asserts the values equal the package's literals).

NOTICE: Copyright (c) 2026 Manvir Jaswal, Apache License 2.0. Docstrings are the package's.
-/

@[expose] public section

namespace D4Packing.Bridge

open Finset

/-- The 28 patterns of Lemma D.6 (deposit `c26_classes.bin`): `class2 c i j` is twice the entry
`(i, j)` of pattern `c` (off-diagonal `−1, 0, 1` for `−½, 0, ½`, diagonal `2`). -/
def class2 : Fin 28 → Fin 12 → Fin 12 → ℤ := ![
  ![
    ![2, -1, -1, 0, 0, -1, 1, -1, -1, 0, 1, -1],
    ![-1, 2, -1, -1, 1, 0, -1, 0, 1, -1, 0, 1],
    ![-1, -1, 2, 1, -1, 1, 0, 1, 0, 1, -1, 0],
    ![0, -1, 1, 2, 0, 1, -1, -1, -1, 0, -1, -1],
    ![0, 1, -1, 0, 2, 1, -1, -1, -1, 0, 1, 1],
    ![-1, 0, 1, 1, 1, 2, -1, 0, -1, 1, 0, 1],
    ![1, -1, 0, -1, -1, -1, 2, 1, 0, 1, 1, 0],
    ![-1, 0, 1, -1, -1, 0, 1, 2, 1, 1, 1, 1],
    ![-1, 1, 0, -1, -1, -1, 0, 1, 2, -1, -1, -1],
    ![0, -1, 1, 0, 0, 1, 1, 1, -1, 2, 1, 1],
    ![1, 0, -1, -1, 1, 0, 1, 1, -1, 1, 2, 1],
    ![-1, 1, 0, -1, 1, 1, 0, 1, -1, 1, 1, 2]
  ],
  ![
    ![2, -1, -1, 0, 0, 1, 1, 1, 0, 0, 1, 1],
    ![-1, 2, 0, 1, 1, -1, 1, 0, 1, 1, 0, -1],
    ![-1, 0, 2, 1, 1, 1, -1, 0, -1, -1, 0, -1],
    ![0, 1, 1, 2, 1, 1, 1, 1, 0, 0, 1, -1],
    ![0, 1, 1, 1, 2, 0, 0, -1, 1, -1, 1, 1],
    ![1, -1, 1, 1, 0, 2, 0, 1, -1, -1, 1, 0],
    ![1, 1, -1, 1, 0, 0, 2, 1, 1, 1, 1, 0],
    ![1, 0, 0, 1, -1, 1, 1, 2, -1, 1, 0, -1],
    ![0, 1, -1, 0, 1, -1, 1, -1, 2, 0, 1, 1],
    ![0, 1, -1, 0, -1, -1, 1, 1, 0, 2, -1, -1],
    ![1, 0, 0, 1, 1, 1, 1, 0, 1, -1, 2, 1],
    ![1, -1, -1, -1, 1, 0, 0, -1, 1, -1, 1, 2]
  ],
  ![
    ![2, -1, -1, 1, 1, 0, 0, 0, 0, 1, 1, 1],
    ![-1, 2, 0, 0, 1, 1, -1, -1, 1, 0, -1, -1],
    ![-1, 0, 2, 0, -1, 1, 1, 1, 1, 0, -1, 1],
    ![1, 0, 0, 2, 1, 1, 1, -1, -1, 0, -1, 1],
    ![1, 1, -1, 1, 2, 1, -1, -1, 0, 1, 0, 0],
    ![0, 1, 1, 1, 1, 2, 0, 0, 1, 1, -1, 1],
    ![0, -1, 1, 1, -1, 0, 2, 0, -1, -1, -1, 1],
    ![0, -1, 1, -1, -1, 0, 0, 2, 1, 1, 1, 1],
    ![0, 1, 1, -1, 0, 1, -1, 1, 2, 1, 1, 1],
    ![1, 0, 0, 0, 1, 1, -1, 1, 1, 2, 1, 1],
    ![1, -1, -1, -1, 0, -1, -1, 1, 1, 1, 2, 0],
    ![1, -1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 2]
  ],
  ![
    ![2, -1, 0, 0, -1, 1, 0, 1, 1, 0, 1, -1],
    ![-1, 2, 0, 1, 0, 1, -1, 0, -1, 1, 0, 1],
    ![0, 0, 2, -1, -1, 0, 1, 1, 0, 1, -1, 1],
    ![0, 1, -1, 2, 1, 1, 0, 1, 1, 0, 1, 1],
    ![-1, 0, -1, 1, 2, -1, 1, 0, 1, -1, 0, 1],
    ![1, 1, 0, 1, -1, 2, -1, 1, 0, 1, 1, 0],
    ![0, -1, 1, 0, 1, -1, 2, 1, 1, 0, -1, 1],
    ![1, 0, 1, 1, 0, 1, 1, 2, 1, 1, 0, 1],
    ![1, -1, 0, 1, 1, 0, 1, 1, 2, -1, 1, 0],
    ![0, 1, 1, 0, -1, 1, 0, 1, -1, 2, -1, 1],
    ![1, 0, -1, 1, 0, 1, -1, 0, 1, -1, 2, -1],
    ![-1, 1, 1, 1, 1, 0, 1, 1, 0, 1, -1, 2]
  ],
  ![
    ![2, -1, 0, 0, -1, 1, 1, 0, 0, 1, -1, 1],
    ![-1, 2, 1, -1, 0, 0, 1, 0, 1, 0, 1, -1],
    ![0, 1, 2, 0, 1, 1, 1, -1, 0, 1, 1, 1],
    ![0, -1, 0, 2, 1, 1, -1, 1, 0, -1, 1, 1],
    ![-1, 0, 1, 1, 2, 0, -1, -1, -1, 0, 1, 1],
    ![1, 0, 1, 1, 0, 2, 1, 1, 1, 0, 1, 1],
    ![1, 1, 1, -1, -1, 1, 2, 0, 1, 1, 0, 0],
    ![0, 0, -1, 1, -1, 1, 0, 2, 1, -1, 1, -1],
    ![0, 1, 0, 0, -1, 1, 1, 1, 2, -1, 1, -1],
    ![1, 0, 1, -1, 0, 0, 1, -1, -1, 2, -1, 1],
    ![-1, 1, 1, 1, 1, 1, 0, 1, 1, -1, 2, 0],
    ![1, -1, 1, 1, 1, 1, 0, -1, -1, 1, 0, 2]
  ],
  ![
    ![2, -1, 0, 1, 0, 0, -1, 1, 0, 1, -1, 1],
    ![-1, 2, 1, 0, -1, 1, 0, 0, 0, 1, 1, -1],
    ![0, 1, 2, 0, 0, 0, -1, 1, 1, 1, 1, -1],
    ![1, 0, 0, 2, -1, 1, 0, 0, -1, 1, -1, 1],
    ![0, -1, 0, -1, 2, 0, 1, 1, 1, -1, 1, 1],
    ![0, 1, 0, 1, 0, 2, 1, 1, -1, 1, 1, 1],
    ![-1, 0, -1, 0, 1, 1, 2, 0, -1, -1, 1, 1],
    ![1, 0, 1, 0, 1, 1, 0, 2, 1, 1, 1, 1],
    ![0, 0, 1, -1, 1, -1, -1, 1, 2, 0, 1, -1],
    ![1, 1, 1, 1, -1, 1, -1, 1, 0, 2, 0, 0],
    ![-1, 1, 1, -1, 1, 1, 1, 1, 1, 0, 2, 0],
    ![1, -1, -1, 1, 1, 1, 1, 1, -1, 0, 0, 2]
  ],
  ![
    ![2, -1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1],
    ![-1, 2, 1, 1, -1, 0, 0, -1, 0, -1, -1, -1],
    ![1, 1, 2, 1, -1, 1, 1, -1, 1, 0, 0, 0],
    ![0, 1, 1, 2, 0, -1, 1, 0, 1, -1, 1, -1],
    ![0, -1, -1, 0, 2, -1, 1, 0, -1, -1, 1, 1],
    ![1, 0, 1, -1, -1, 2, 0, -1, 0, 1, -1, 1],
    ![1, 0, 1, 1, 1, 0, 2, -1, 0, -1, 1, 1],
    ![0, -1, -1, 0, 0, -1, -1, 2, 1, 1, 1, -1],
    ![1, 0, 1, 1, -1, 0, 0, 1, 2, 1, 1, -1],
    ![1, -1, 0, -1, -1, 1, -1, 1, 1, 2, 0, -1],
    ![1, -1, 0, 1, 1, -1, 1, 1, 1, 0, 2, -1],
    ![1, -1, 0, -1, 1, 1, 1, -1, -1, -1, -1, 2]
  ],
  ![
    ![2, 0, -1, 0, 0, -1, 1, -1, 0, -1, 1, 1],
    ![0, 2, -1, -1, 1, 0, 0, 1, 1, 0, 1, 1],
    ![-1, -1, 2, 1, -1, 1, -1, 0, 1, -1, 0, 0],
    ![0, -1, 1, 2, 0, 1, 1, -1, 0, -1, -1, 1],
    ![0, 1, -1, 0, 2, 1, 1, 1, 0, 1, -1, 1],
    ![-1, 0, 1, 1, 1, 2, 0, 1, 1, 0, -1, 1],
    ![1, 0, -1, 1, 1, 0, 2, -1, -1, 0, -1, 1],
    ![-1, 1, 0, -1, 1, 1, -1, 2, 1, 1, 0, 0],
    ![0, 1, 1, 0, 0, 1, -1, 1, 2, -1, 1, 1],
    ![-1, 0, -1, -1, 1, 0, 0, 1, -1, 2, -1, -1],
    ![1, 1, 0, -1, -1, -1, -1, 0, 1, -1, 2, 1],
    ![1, 1, 0, 1, 1, 1, 1, 0, 1, -1, 1, 2]
  ],
  ![
    ![2, 0, -1, 1, -1, 0, 0, 0, 1, 1, 1, 1],
    ![0, 2, 1, -1, 1, 1, 1, -1, 0, 0, 0, 1],
    ![-1, 1, 2, 0, 0, 1, 1, 1, -1, -1, 1, 0],
    ![1, -1, 0, 2, 0, -1, 1, 1, 1, -1, 1, 0],
    ![-1, 1, 0, 0, 2, -1, 1, -1, 1, -1, -1, 0],
    ![0, 1, 1, -1, -1, 2, 0, 0, -1, 1, 1, 1],
    ![0, 1, 1, 1, 1, 0, 2, 0, 1, -1, 1, 1],
    ![0, -1, 1, 1, -1, 0, 0, 2, -1, -1, 1, -1],
    ![1, 0, -1, 1, 1, -1, 1, -1, 2, 0, 0, 1],
    ![1, 0, -1, -1, -1, 1, -1, -1, 0, 2, 0, 1],
    ![1, 0, 1, 1, -1, 1, 1, 1, 0, 0, 2, 1],
    ![1, 1, 0, 0, 0, 1, 1, -1, 1, 1, 1, 2]
  ],
  ![
    ![2, 0, -1, 1, 0, 1, 0, 1, 1, 0, 1, 1],
    ![0, 2, 1, -1, 0, 1, 0, 1, 1, 0, -1, -1],
    ![-1, 1, 2, 0, 0, 1, -1, 0, 0, -1, -1, -1],
    ![1, -1, 0, 2, 0, 1, -1, 0, 0, -1, 1, 1],
    ![0, 0, 0, 0, 2, 0, 1, -1, 1, -1, -1, 1],
    ![1, 1, 1, 1, 0, 2, -1, 1, 1, -1, 0, 0],
    ![0, 0, -1, -1, 1, -1, 2, -1, 1, 0, -1, 1],
    ![1, 1, 0, 0, -1, 1, -1, 2, 0, 1, 1, -1],
    ![1, 1, 0, 0, 1, 1, 1, 0, 2, -1, -1, 1],
    ![0, 0, -1, -1, -1, -1, 0, 1, -1, 2, 1, -1],
    ![1, -1, -1, 1, -1, 0, -1, 1, -1, 1, 2, 0],
    ![1, -1, -1, 1, 1, 0, 1, -1, 1, -1, 0, 2]
  ],
  ![
    ![2, 0, -1, 1, 0, 1, 1, 0, 0, 0, 1, 1],
    ![0, 2, 0, 1, 1, -1, 0, 0, 1, -1, 1, -1],
    ![-1, 0, 2, -1, -1, 0, 1, 0, 1, -1, 0, -1],
    ![1, 1, -1, 2, 0, -1, 0, -1, 0, -1, 0, 1],
    ![0, 1, -1, 0, 2, 0, -1, 1, 0, 1, 1, -1],
    ![1, -1, 0, -1, 0, 2, 1, 1, 0, 1, 1, 0],
    ![1, 0, 1, 0, -1, 1, 2, 0, 1, -1, 1, 0],
    ![0, 0, 0, -1, 1, 1, 0, 2, 0, 1, 1, -1],
    ![0, 1, 1, 0, 0, 0, 1, 0, 2, -1, 1, -1],
    ![0, -1, -1, -1, 1, 1, -1, 1, -1, 2, 0, 0],
    ![1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 2, -1],
    ![1, -1, -1, 1, -1, 0, 0, -1, -1, 0, -1, 2]
  ],
  ![
    ![2, 0, -1, 1, 0, 1, 1, 0, 0, 1, -1, -1],
    ![0, 2, -1, 1, 1, 0, 0, 1, -1, 0, -1, 1],
    ![-1, -1, 2, 0, -1, 1, -1, 1, 1, -1, 0, 0],
    ![1, 1, 0, 2, 1, 1, -1, 1, 1, 1, 0, 0],
    ![0, 1, -1, 1, 2, -1, -1, 0, 0, 1, 1, 1],
    ![1, 0, 1, 1, -1, 2, 0, 1, 1, 0, -1, -1],
    ![1, 0, -1, -1, -1, 0, 2, -1, -1, 0, -1, -1],
    ![0, 1, 1, 1, 0, 1, -1, 2, 0, -1, -1, 1],
    ![0, -1, 1, 1, 0, 1, -1, 0, 2, 1, 1, -1],
    ![1, 0, -1, 1, 1, 0, 0, -1, 1, 2, 1, -1],
    ![-1, -1, 0, 0, 1, -1, -1, -1, 1, 1, 2, -1],
    ![-1, 1, 0, 0, 1, -1, -1, 1, -1, -1, -1, 2]
  ],
  ![
    ![2, 0, -1, 1, 1, 1, 0, 0, 1, 1, 1, 1],
    ![0, 2, 1, -1, 1, 1, 0, 0, 1, -1, -1, 1],
    ![-1, 1, 2, 0, 0, 0, -1, -1, 1, -1, -1, -1],
    ![1, -1, 0, 2, 0, 0, -1, -1, 1, 1, 1, -1],
    ![1, 1, 0, 0, 2, 0, -1, 1, 1, 1, -1, 1],
    ![1, 1, 0, 0, 0, 2, 1, -1, 1, -1, 1, 1],
    ![0, 0, -1, -1, -1, 1, 2, 0, -1, -1, 1, 1],
    ![0, 0, -1, -1, 1, -1, 0, 2, -1, 1, -1, 1],
    ![1, 1, 1, 1, 1, 1, -1, -1, 2, 0, 0, -1],
    ![1, -1, -1, 1, 1, -1, -1, 1, 0, 2, -1, 0],
    ![1, -1, -1, 1, -1, 1, 1, -1, 0, -1, 2, 0],
    ![1, 1, -1, -1, 1, 1, 1, 1, -1, 0, 0, 2]
  ],
  ![
    ![2, 0, 0, -1, 0, 1, 1, -1, 1, 1, 0, 0],
    ![0, 2, 1, 0, 1, 0, 1, 1, 1, -1, 0, 0],
    ![0, 1, 2, -1, -1, -1, 1, 0, 0, -1, 0, 1],
    ![-1, 0, -1, 2, 1, 1, 0, 0, -1, -1, 1, 0],
    ![0, 1, -1, 1, 2, 1, 0, 1, 1, 0, 0, -1],
    ![1, 0, -1, 1, 1, 2, 1, -1, 0, 0, 1, 0],
    ![1, 1, 1, 0, 0, 1, 2, -1, 0, -1, 1, 1],
    ![-1, 1, 0, 0, 1, -1, -1, 2, 1, 0, -1, -1],
    ![1, 1, 0, -1, 1, 0, 0, 1, 2, 1, -1, -1],
    ![1, -1, -1, -1, 0, 0, -1, 0, 1, 2, -1, -1],
    ![0, 0, 0, 1, 0, 1, 1, -1, -1, -1, 2, 1],
    ![0, 0, 1, 0, -1, 0, 1, -1, -1, -1, 1, 2]
  ],
  ![
    ![2, 0, 0, 0, -1, -1, -1, 1, -1, -1, 1, 1],
    ![0, 2, 0, 0, 1, 1, -1, 1, -1, 1, -1, 1],
    ![0, 0, 2, 0, 1, -1, 1, 1, 1, -1, -1, 1],
    ![0, 0, 0, 2, 1, -1, -1, 1, 1, 1, 1, -1],
    ![-1, 1, 1, 1, 2, 0, 0, 1, 1, 1, -1, 0],
    ![-1, 1, -1, -1, 0, 2, 0, -1, -1, 1, -1, 0],
    ![-1, -1, 1, -1, 0, 0, 2, -1, 1, -1, -1, 0],
    ![1, 1, 1, 1, 1, -1, -1, 2, 0, 0, 0, 1],
    ![-1, -1, 1, 1, 1, -1, 1, 0, 2, 0, 0, -1],
    ![-1, 1, -1, 1, 1, 1, -1, 0, 0, 2, 0, -1],
    ![1, -1, -1, 1, -1, -1, -1, 0, 0, 0, 2, -1],
    ![1, 1, 1, -1, 0, 0, 0, 1, -1, -1, -1, 2]
  ],
  ![
    ![2, 0, 0, 0, -1, 0, 0, 1, 1, 1, 1, 1],
    ![0, 2, 0, -1, -1, 1, -1, 0, -1, 1, 0, -1],
    ![0, 0, 2, 1, 1, 1, -1, 0, -1, 1, 0, 1],
    ![0, -1, 1, 2, 0, 1, 1, -1, 0, 0, 1, 1],
    ![-1, -1, 1, 0, 2, -1, -1, 1, 0, 0, -1, 1],
    ![0, 1, 1, 1, -1, 2, 0, -1, -1, 1, 1, 0],
    ![0, -1, -1, 1, -1, 0, 2, -1, 1, -1, 1, 0],
    ![1, 0, 0, -1, 1, -1, -1, 2, 1, 1, 0, 1],
    ![1, -1, -1, 0, 0, -1, 1, 1, 2, 0, 1, 1],
    ![1, 1, 1, 0, 0, 1, -1, 1, 0, 2, 1, 1],
    ![1, 0, 0, 1, -1, 1, 1, 0, 1, 1, 2, 1],
    ![1, -1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 2]
  ],
  ![
    ![2, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, -1],
    ![0, 2, 0, -1, 1, 1, 1, 0, 0, 1, 1, 1],
    ![0, 0, 2, 1, -1, 1, 1, 0, 0, 1, 1, -1],
    ![0, -1, 1, 2, 0, 1, -1, -1, -1, 0, 0, -1],
    ![0, 1, -1, 0, 2, 1, -1, -1, -1, 0, 0, 1],
    ![0, 1, 1, 1, 1, 2, 0, -1, -1, 1, 1, 0],
    ![0, 1, 1, -1, -1, 0, 2, 1, 1, 1, 1, 0],
    ![1, 0, 0, -1, -1, -1, 1, 2, 0, -1, 1, -1],
    ![-1, 0, 0, -1, -1, -1, 1, 0, 2, 1, -1, 1],
    ![-1, 1, 1, 0, 0, 1, 1, -1, 1, 2, 0, 1],
    ![1, 1, 1, 0, 0, 1, 1, 1, -1, 0, 2, -1],
    ![-1, 1, -1, -1, 1, 0, 0, -1, 1, 1, -1, 2]
  ],
  ![
    ![2, 0, 0, 0, 0, 1, 1, 0, 0, -1, 1, -1],
    ![0, 2, 0, 1, -1, -1, 1, -1, -1, 0, 0, -1],
    ![0, 0, 2, 1, -1, 1, -1, 1, 1, 0, 0, -1],
    ![0, 1, 1, 2, 0, 0, 0, 1, -1, 1, 1, -1],
    ![0, -1, -1, 0, 2, 0, 0, 1, -1, 1, 1, 1],
    ![1, -1, 1, 0, 0, 2, 0, 1, 1, -1, 1, -1],
    ![1, 1, -1, 0, 0, 0, 2, -1, -1, -1, 1, -1],
    ![0, -1, 1, 1, 1, 1, -1, 2, 0, 1, 1, 0],
    ![0, -1, 1, -1, -1, 1, -1, 0, 2, -1, -1, 0],
    ![-1, 0, 0, 1, 1, -1, -1, 1, -1, 2, 1, 1],
    ![1, 0, 0, 1, 1, 1, 1, 1, -1, 1, 2, -1],
    ![-1, -1, -1, -1, 1, -1, -1, 0, 0, 1, -1, 2]
  ],
  ![
    ![2, 0, 0, 1, -1, -1, 0, 0, 1, 1, 1, 1],
    ![0, 2, 1, 0, 1, -1, 0, 0, -1, 1, -1, 1],
    ![0, 1, 2, 0, 1, 1, 1, -1, 0, 0, -1, 1],
    ![1, 0, 0, 2, 1, -1, 1, 1, 0, 0, 1, 1],
    ![-1, 1, 1, 1, 2, 0, 1, 1, -1, -1, 0, 0],
    ![-1, -1, 1, -1, 0, 2, 1, -1, 1, -1, 0, 0],
    ![0, 0, 1, 1, 1, 1, 2, 0, 1, -1, 1, 1],
    ![0, 0, -1, 1, 1, -1, 0, 2, -1, -1, 1, -1],
    ![1, -1, 0, 0, -1, 1, 1, -1, 2, 0, 1, 1],
    ![1, 1, 0, 0, -1, -1, -1, -1, 0, 2, -1, 1],
    ![1, -1, -1, 1, 0, 0, 1, 1, 1, -1, 2, 0],
    ![1, 1, 1, 1, 0, 0, 1, -1, 1, 1, 0, 2]
  ],
  ![
    ![2, 0, 0, 1, -1, 0, 0, -1, -1, -1, 1, 0],
    ![0, 2, -1, 0, 0, 1, 0, 0, -1, 1, 0, 1],
    ![0, -1, 2, 0, 0, 0, -1, 1, 0, 0, 1, -1],
    ![1, 0, 0, 2, 1, 1, 1, 0, 0, -1, 1, -1],
    ![-1, 0, 0, 1, 2, 1, 1, 1, 1, 0, 0, -1],
    ![0, 1, 0, 1, 1, 2, 0, 1, -1, 1, 1, 0],
    ![0, 0, -1, 1, 1, 0, 2, -1, 1, -1, -1, 0],
    ![-1, 0, 1, 0, 1, 1, -1, 2, 0, 1, 1, -1],
    ![-1, -1, 0, 0, 1, -1, 1, 0, 2, -1, -1, -1],
    ![-1, 1, 0, -1, 0, 1, -1, 1, -1, 2, 0, 1],
    ![1, 0, 1, 1, 0, 1, -1, 1, -1, 0, 2, -1],
    ![0, 1, -1, -1, -1, 0, 0, -1, -1, 1, -1, 2]
  ],
  ![
    ![2, 0, 0, 1, 1, -1, -1, 0, 0, 0, -1, 1],
    ![0, 2, -1, 0, 1, -1, 0, 1, 1, 1, 1, 0],
    ![0, -1, 2, -1, 0, 0, 1, 1, -1, -1, 0, 1],
    ![1, 0, -1, 2, 1, 1, 0, -1, -1, 1, -1, 0],
    ![1, 1, 0, 1, 2, 0, 1, 1, -1, 1, 0, 1],
    ![-1, -1, 0, 1, 0, 2, 1, -1, -1, 1, 0, -1],
    ![-1, 0, 1, 0, 1, 1, 2, 1, -1, 1, 1, 0],
    ![0, 1, 1, -1, 1, -1, 1, 2, 0, 0, 1, 1],
    ![0, 1, -1, -1, -1, -1, -1, 0, 2, 0, 1, -1],
    ![0, 1, -1, 1, 1, 1, 1, 0, 0, 2, 1, -1],
    ![-1, 1, 0, -1, 0, 0, 1, 1, 1, 1, 2, -1],
    ![1, 0, 1, 0, 1, -1, 0, 1, -1, -1, -1, 2]
  ],
  ![
    ![2, 0, 1, 0, -1, 1, -1, -1, 0, 0, 1, -1],
    ![0, 2, -1, 1, 0, 1, 1, 1, 1, -1, 0, 0],
    ![1, -1, 2, 1, 1, 0, 0, 0, -1, 1, 1, -1],
    ![0, 1, 1, 2, 1, 1, 1, 1, 0, 0, 1, -1],
    ![-1, 0, 1, 1, 2, -1, 1, 1, -1, 1, 0, 0],
    ![1, 1, 0, 1, -1, 2, 0, 0, 1, -1, 1, -1],
    ![-1, 1, 0, 1, 1, 0, 2, 0, -1, -1, 1, 1],
    ![-1, 1, 0, 1, 1, 0, 0, 2, 1, 1, -1, -1],
    ![0, 1, -1, 0, -1, 1, -1, 1, 2, 0, -1, -1],
    ![0, -1, 1, 0, 1, -1, -1, 1, 0, 2, -1, -1],
    ![1, 0, 1, 1, 0, 1, 1, -1, -1, -1, 2, 1],
    ![-1, 0, -1, -1, 0, -1, 1, -1, -1, -1, 1, 2]
  ],
  ![
    ![2, 0, 1, 1, -1, 1, 0, 0, 1, 1, -1, -1],
    ![0, 2, -1, -1, -1, 1, 0, 0, 1, 1, 1, 1],
    ![1, -1, 2, 0, 1, 1, 1, 1, 0, 0, -1, -1],
    ![1, -1, 0, 2, -1, -1, -1, -1, 0, 0, -1, -1],
    ![-1, -1, 1, -1, 2, 0, 1, 1, -1, -1, 0, 0],
    ![1, 1, 1, -1, 0, 2, 1, 1, 1, 1, 0, 0],
    ![0, 0, 1, -1, 1, 1, 2, 0, -1, 1, -1, 1],
    ![0, 0, 1, -1, 1, 1, 0, 2, 1, -1, 1, -1],
    ![1, 1, 0, 0, -1, 1, -1, 1, 2, 0, 1, -1],
    ![1, 1, 0, 0, -1, 1, 1, -1, 0, 2, -1, 1],
    ![-1, 1, -1, -1, 0, 0, -1, 1, 1, -1, 2, -1],
    ![-1, 1, -1, -1, 0, 0, 1, -1, -1, 1, -1, 2]
  ],
  ![
    ![2, 0, 1, 1, 1, -1, 1, 1, -1, -1, 0, 0],
    ![0, 2, -1, -1, 1, -1, -1, -1, -1, -1, 0, 0],
    ![1, -1, 2, 0, 0, 0, 1, 1, -1, 1, -1, 1],
    ![1, -1, 0, 2, 0, 0, 1, 1, 1, -1, 1, -1],
    ![1, 1, 0, 0, 2, 0, -1, 1, -1, -1, 1, 1],
    ![-1, -1, 0, 0, 0, 2, -1, 1, 1, 1, 1, 1],
    ![1, -1, 1, 1, -1, -1, 2, 0, 0, 0, -1, -1],
    ![1, -1, 1, 1, 1, 1, 0, 2, 0, 0, 1, 1],
    ![-1, -1, -1, 1, -1, 1, 0, 0, 2, -1, 1, -1],
    ![-1, -1, 1, -1, -1, 1, 0, 0, -1, 2, -1, 1],
    ![0, 0, -1, 1, 1, 1, -1, 1, 1, -1, 2, 1],
    ![0, 0, 1, -1, 1, 1, -1, 1, -1, 1, 1, 2]
  ],
  ![
    ![2, 1, -1, 1, 0, 0, 0, 0, -1, 1, 1, -1],
    ![1, 2, 0, 1, 1, 1, -1, 0, -1, -1, 1, 0],
    ![-1, 0, 2, -1, -1, 1, -1, 0, -1, -1, -1, 0],
    ![1, 1, -1, 2, 1, 1, 1, 1, 0, 0, 0, 1],
    ![0, 1, -1, 1, 2, 0, 0, -1, 1, -1, 1, 1],
    ![0, 1, 1, 1, 0, 2, 0, 1, -1, -1, -1, 1],
    ![0, -1, -1, 1, 0, 0, 2, 1, 1, 1, -1, 1],
    ![0, 0, 0, 1, -1, 1, 1, 2, -1, 1, -1, 1],
    ![-1, -1, -1, 0, 1, -1, 1, -1, 2, -1, 0, 1],
    ![1, -1, -1, 0, -1, -1, 1, 1, -1, 2, 0, -1],
    ![1, 1, -1, 0, 1, -1, -1, -1, 0, 0, 2, -1],
    ![-1, 0, 0, 1, 1, 1, 1, 1, 1, -1, -1, 2]
  ],
  ![
    ![2, 1, 0, -1, 0, 0, 1, 1, 1, -1, -1, 0],
    ![1, 2, 0, 0, -1, 1, 1, 1, -1, 0, 0, 1],
    ![0, 0, 2, 1, 1, -1, 1, 1, 1, 0, 0, 1],
    ![-1, 0, 1, 2, 1, -1, 0, 0, 0, 1, 1, 1],
    ![0, -1, 1, 1, 2, 0, -1, 1, 1, 1, -1, 0],
    ![0, 1, -1, -1, 0, 2, -1, 1, -1, 1, -1, 0],
    ![1, 1, 1, 0, -1, -1, 2, 0, 0, -1, 1, 1],
    ![1, 1, 1, 0, 1, 1, 0, 2, 0, 1, -1, 1],
    ![1, -1, 1, 0, 1, -1, 0, 0, 2, -1, -1, -1],
    ![-1, 0, 0, 1, 1, 1, -1, 1, -1, 2, 0, 1],
    ![-1, 0, 0, 1, -1, -1, 1, -1, -1, 0, 2, 1],
    ![0, 1, 1, 1, 0, 0, 1, 1, -1, 1, 1, 2]
  ],
  ![
    ![2, 1, 0, -1, 1, 1, 0, -1, 0, 1, 0, 1],
    ![1, 2, 1, 0, 1, -1, 1, 0, -1, 0, -1, 0],
    ![0, 1, 2, -1, -1, -1, 0, 1, -1, 1, 0, -1],
    ![-1, 0, -1, 2, 1, -1, 1, 0, 1, -1, -1, 0],
    ![1, 1, -1, 1, 2, 0, 1, -1, 0, 0, -1, 1],
    ![1, -1, -1, -1, 0, 2, -1, -1, 0, 0, 1, 1],
    ![0, 1, 0, 1, 1, -1, 2, 1, 1, 1, 0, 1],
    ![-1, 0, 1, 0, -1, -1, 1, 2, 1, 1, 1, 0],
    ![0, -1, -1, 1, 0, 0, 1, 1, 2, 1, 1, 1],
    ![1, 0, 1, -1, 0, 0, 1, 1, 1, 2, 1, 1],
    ![0, -1, 0, -1, -1, 1, 0, 1, 1, 1, 2, 1],
    ![1, 0, -1, 0, 1, 1, 1, 0, 1, 1, 1, 2]
  ],
  ![
    ![2, 1, 1, 0, 0, 1, -1, 1, 1, 0, 1, 1],
    ![1, 2, -1, -1, 1, 0, -1, 0, 1, -1, 0, 1],
    ![1, -1, 2, 1, -1, 1, 0, 1, 0, 1, 1, 0],
    ![0, -1, 1, 2, 0, -1, 1, 1, 1, 0, 1, -1],
    ![0, 1, -1, 0, 2, -1, 1, 1, 1, 0, -1, 1],
    ![1, 0, 1, -1, -1, 2, 0, 0, -1, 1, -1, 1],
    ![-1, -1, 0, 1, 1, 0, 2, 1, 0, 1, -1, 1],
    ![1, 0, 1, 1, 1, 0, 1, 2, 1, 1, 0, 1],
    ![1, 1, 0, 1, 1, -1, 0, 1, 2, -1, 1, 0],
    ![0, -1, 1, 0, 0, 1, 1, 1, -1, 2, -1, 1],
    ![1, 0, 1, 1, -1, -1, -1, 0, 1, -1, 2, -1],
    ![1, 1, 0, -1, 1, 1, 1, 1, 0, 1, -1, 2]
  ]]

/-- The 4 patterns of Lemma D.6 at `18/100` (deposit `c18_classes.bin`), as `class2`. -/
def class18 : Fin 4 → Fin 12 → Fin 12 → ℤ := ![
  ![
    ![2, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1],
    ![0, 2, 0, 1, -1, -1, -1, 0, -1, 0, -1, -1],
    ![0, 0, 2, 1, -1, 1, 1, 0, 1, 0, 1, -1],
    ![0, 1, 1, 2, 0, 1, -1, 1, 0, -1, 0, -1],
    ![0, -1, -1, 0, 2, 1, -1, 1, 0, -1, 0, 1],
    ![0, -1, 1, 1, 1, 2, 0, 1, 1, -1, 1, 0],
    ![0, -1, 1, -1, -1, 0, 2, -1, 1, 1, 1, 0],
    ![1, 0, 0, 1, 1, 1, -1, 2, -1, 0, 1, 1],
    ![-1, -1, 1, 0, 0, 1, 1, -1, 2, -1, 0, -1],
    ![1, 0, 0, -1, -1, -1, 1, 0, -1, 2, 1, 1],
    ![1, -1, 1, 0, 0, 1, 1, 1, 0, 1, 2, 1],
    ![1, -1, -1, -1, 1, 0, 0, 1, -1, 1, 1, 2]
  ],
  ![
    ![2, 0, 0, 0, 1, -1, -1, 1, -1, -1, -1, 1],
    ![0, 2, 0, 0, 1, -1, 1, -1, -1, 1, 1, 1],
    ![0, 0, 2, 0, 1, 1, -1, -1, 1, -1, 1, 1],
    ![0, 0, 0, 2, -1, -1, -1, -1, 1, 1, -1, 1],
    ![1, 1, 1, -1, 2, 0, 0, 0, -1, -1, 1, 1],
    ![-1, -1, 1, -1, 0, 2, 0, 0, 1, -1, 1, -1],
    ![-1, 1, -1, -1, 0, 0, 2, 0, -1, 1, 1, -1],
    ![1, -1, -1, -1, 0, 0, 0, 2, -1, -1, -1, -1],
    ![-1, -1, 1, 1, -1, 1, -1, -1, 2, 0, 0, 0],
    ![-1, 1, -1, 1, -1, -1, 1, -1, 0, 2, 0, 0],
    ![-1, 1, 1, -1, 1, 1, 1, -1, 0, 0, 2, 0],
    ![1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0, 2]
  ],
  ![
    ![2, 0, 1, -1, -1, 1, 0, 0, 1, 1, -1, -1],
    ![0, 2, -1, 1, -1, 1, 0, 0, 1, 1, 1, 1],
    ![1, -1, 2, 0, 1, 1, 1, 1, 0, 0, -1, -1],
    ![-1, 1, 0, 2, 1, 1, 1, 1, 0, 0, 1, 1],
    ![-1, -1, 1, 1, 2, 0, 1, 1, -1, -1, 0, 0],
    ![1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 0],
    ![0, 0, 1, 1, 1, 1, 2, 0, -1, 1, -1, 1],
    ![0, 0, 1, 1, 1, 1, 0, 2, 1, -1, 1, -1],
    ![1, 1, 0, 0, -1, 1, -1, 1, 2, 0, 1, -1],
    ![1, 1, 0, 0, -1, 1, 1, -1, 0, 2, -1, 1],
    ![-1, 1, -1, 1, 0, 0, -1, 1, 1, -1, 2, -1],
    ![-1, 1, -1, 1, 0, 0, 1, -1, -1, 1, -1, 2]
  ],
  ![
    ![2, 0, 1, 1, 1, 0, 0, 1, 1, 0, -1, 1],
    ![0, 2, 1, 1, 1, 1, 1, 0, 0, 1, 0, -1],
    ![1, 1, 2, 0, 0, 1, -1, -1, 1, 1, -1, 0],
    ![1, 1, 0, 2, 0, 1, 1, 1, -1, -1, -1, 0],
    ![1, 1, 0, 0, 2, -1, 1, 1, 1, 1, 1, 0],
    ![0, 1, 1, 1, -1, 2, 0, -1, -1, 0, -1, -1],
    ![0, 1, -1, 1, 1, 0, 2, 1, -1, 0, 1, -1],
    ![1, 0, -1, 1, 1, -1, 1, 2, 0, -1, 0, 1],
    ![1, 0, 1, -1, 1, -1, -1, 0, 2, 1, 0, 1],
    ![0, 1, 1, -1, 1, 0, 0, -1, 1, 2, 1, -1],
    ![-1, 0, -1, -1, 1, -1, 1, 0, 0, 1, 2, -1],
    ![1, -1, 0, 0, 0, -1, -1, 1, 1, -1, -1, 2]
  ]]

/-- Twice the coordinates of the 24 roots of D₄ scaled to norm 1: indices `0..7` are `±e_c` (index
`2c` is `+e_c`, `2c+1` is `−e_c`); indices `8..23` are `(±½, ±½, ±½, ±½)`, coordinate `c` negative
when bit `c` of `index − 8` is set. -/
def root2 (r : Fin 24) (c : Fin 4) : ℤ :=
  if r.val < 8 then (if r.val / 2 = c.val then (if r.val % 2 = 0 then 2 else -2) else 0)
  else (if (r.val - 8) / 2 ^ c.val % 2 = 0 then 1 else -1)

/-- The index of `−u_r`. -/
def negIdx (r : Fin 24) : Fin 24 :=
  if h : r.val < 8 then ⟨if r.val % 2 = 0 then r.val + 1 else r.val - 1, by split_ifs <;> omega⟩
  else ⟨31 - r.val, by omega⟩

/-- `(Ẑᵗ A Ẑ)_ab = Σ_i Σ_l Ẑ_ia A_il Ẑ_lb`. -/
def congrM {K : Type*} [CommRing K] {n : ℕ} (Z A : Matrix (Fin n) (Fin n) K) (a b : Fin n) : K :=
  ∑ i, ∑ l, Z i a * A i l * Z l b

/-- `(Ẑᵗ Ẑ)_ab`. -/
def gramCol {K : Type*} [CommRing K] {n : ℕ} (Z : Matrix (Fin n) (Fin n) K) (a b : Fin n) : K :=
  ∑ i, Z i a * Z i b

/-- The eigenvalue certificate for an integer symmetric matrix `T` and a rational `tot`, as the
deposit's functions `phi_low` (`check_lines.py`) and `rawphi_low` (`checker.py`) test it: there are
an integer matrix `Z` (the eigenvectors scaled by `2^60`), rationals `e, f, R` and an order `σ` of
the columns with `(e·2^120)² ≥ Σ_{a≠b} (ZᵗTZ)_ab²`, `(f·2^120)² ≥ Σ_{a,b} ((ZᵗZ)_ab − 2^120 δ_ab)²`,
`f < 1`, `R` at least every absolute row sum of `T`, the diagonal `c_k = (ZᵗTZ)_σ(k)σ(k) / 2^120` in
decreasing order, and `tot ≤ Σ_{k<4} max(−c_k − δ, 0)² + Σ_{k≥4} max(|c_k| − δ, 0)²` with
`δ = e + R f`. -/
def PhiCert (T : Matrix (Fin 12) (Fin 12) ℤ) (tot : ℚ) : Prop :=
  ∃ (Z : Matrix (Fin 12) (Fin 12) ℤ) (σ : Equiv.Perm (Fin 12)) (e f R : ℚ),
    0 ≤ e ∧ 0 ≤ f ∧ f < 1
    ∧ ((∑ a, ∑ b, (if a = b then 0 else congrM Z T a b) ^ 2 : ℤ) : ℚ) ≤ (e * 2 ^ 120) ^ 2
    ∧ ((∑ a, ∑ b, (gramCol Z a b - if a = b then 2 ^ 120 else 0) ^ 2 : ℤ) : ℚ) ≤ (f * 2 ^ 120) ^ 2
    ∧ (∀ i, ((∑ j, |T i j| : ℤ) : ℚ) ≤ R)
    ∧ (∀ a b : Fin 12, a ≤ b → congrM Z T (σ b) (σ b) ≤ congrM Z T (σ a) (σ a))
    ∧ tot ≤ ∑ k : Fin 12, (max ((if (k : ℕ) < 4 then -((congrM Z T (σ k) (σ k) : ℤ) : ℚ) / 2 ^ 120
        else |((congrM Z T (σ k) (σ k) : ℤ) : ℚ) / 2 ^ 120|) - (e + R * f)) 0) ^ 2

/-- `⟨X, Y⟩ = Σ_{i,j} X_ij Y_ij` for rational matrices. -/
def frobQ (X Y : Matrix (Fin 12) (Fin 12) ℚ) : ℚ := ∑ i, ∑ j, X i j * Y i j

/-- The lower end of the cell of the entry `l` at cap `c` (rational form of `cellLo`). -/
def cellLoQ (l c : ℚ) : ℚ := if l = -(1 / 2) then -c else if l = 0 then -(1 / 4) else 1 / 4

/-- The upper end of the cell of the entry `l` at cap `c` (rational form of `cellHi`). -/
def cellHiQ (l c : ℚ) : ℚ := if l = -(1 / 2) then -(1 / 4) else if l = 0 then 1 / 4 else c

/-- The matrix `B` of (D.5) for rational `L`, `Y`, `c` (rational form of `cellB`). -/
def cellBQ (L Y : Matrix (Fin 12) (Fin 12) ℚ) (c : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => if i = j then 1 else
    if 0 ≤ Y i j then cellHiQ (L i j) c else cellLoQ (L i j) c

/-- `⟨u_r, u_s⟩` as a rational number. -/
def rootG (r s : Fin 24) : ℚ := ((∑ c, root2 r c * root2 s c : ℤ) : ℚ) / 4

/-- The Gram matrix `G⁰ = U Uᵗ` of the rows `u_ρ(0), …, u_ρ(11)`, as a rational matrix. -/
def gramQ (ρ : Fin 12 → Fin 24) : Matrix (Fin 12) (Fin 12) ℚ :=
    Matrix.of fun i j => rootG (ρ i) (ρ j)

/-- The integer matrix `y` at the scale `s`, as a rational matrix `y/s`. -/
def yQ (y : Matrix (Fin 12) (Fin 12) ℤ) (s : ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => (y i j : ℚ) / s

/-- The certificate of a row of the line tables that excludes the pattern `L`, as the deposit's
function `dead_bound` tests it: a symmetric integer matrix `y` (`Y = y/2^30`), an integer matrix
`T = D·(L − Y/2)` with `D > 0`, an eigenvalue certificate for `T` with value `tot`, and
`b < tot/(2D²) + ½⟨Y, L⟩ − ⅛‖Y‖_F² − ½⟨Y, B⟩`, `B` the ends of the cells of `L` at cap `c` chosen by
the sign of `Y`. -/
def DeadCert (L : Matrix (Fin 12) (Fin 12) ℚ) (c b : ℚ) : Prop :=
  ∃ (y T : Matrix (Fin 12) (Fin 12) ℤ) (Dn : ℕ) (tot : ℚ),
    (∀ i j, y i j = y j i) ∧ 0 < Dn
    ∧ (∀ i j, (T i j : ℚ) = Dn * (L i j - (y i j : ℚ) / 2 ^ 30 / 2))
    ∧ PhiCert T tot
    ∧ b < tot / (2 * (Dn : ℚ) ^ 2) + 1 / 2 * frobQ (yQ y (2 ^ 30)) L
        - 1 / 8 * frobQ (yQ y (2 ^ 30)) (yQ y (2 ^ 30))
        - 1 / 2 * frobQ (yQ y (2 ^ 30)) (cellBQ L (yQ y (2 ^ 30)) c)

/-- `μ = 1 + 2^30/λ̂` for the integer `λ̂` of the certificate. -/
def muQ (lam : ℕ) : ℚ := 1 + 2 ^ 30 / (lam : ℚ)

/-- `W = μL − G⁰ − Y′/2`, `Y′ = y/λ̂`. -/
def wQ (L : Matrix (Fin 12) (Fin 12) ℚ) (ρ : Fin 12 → Fin 24) (lam : ℕ)
    (y : Matrix (Fin 12) (Fin 12) ℤ) :
    Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => muQ lam * L i j - rootG (ρ i) (ρ j) - (y i j : ℚ) / (lam : ℚ) / 2

/-- The certificate of a row of the line tables with a half-frame for the pattern `L`, as the
deposit's functions `halfframe` and `alive_bound` test it: twelve roots `u_ρ(i)`, no two equal or
opposite (`G⁰` their Gram matrix), an integer `λ̂ > 0` (`μ = 1 + 2^30/λ̂`), a symmetric integer
matrix `y` (`Y′ = y/λ̂`), an integer matrix `T = D·W/(μ − 1)` with `W = μL − G⁰ − Y′/2`, an
eigenvalue certificate for `T` with value `tot`, and
`−(μ − 1) tot/(2D²) + ‖W‖_F²/(2(μ − 1)) + ½‖G⁰‖_F² − (μ/2)‖L‖_F² + μb + ½⟨Y′, B⟩ ≤ lim`. -/
def AliveCert (L : Matrix (Fin 12) (Fin 12) ℚ) (c b lim : ℚ) : Prop :=
  ∃ (ρ : Fin 12 → Fin 24) (lam : ℕ) (y T : Matrix (Fin 12) (Fin 12) ℤ) (Dn : ℕ) (tot : ℚ),
    (∀ i j, i ≠ j → ρ i ≠ ρ j ∧ ρ i ≠ negIdx (ρ j)) ∧ 0 < lam ∧ (∀ i j, y i j = y j i) ∧ 0 < Dn
    ∧ (∀ i j, (T i j : ℚ) = Dn * (wQ L ρ lam y i j / (muQ lam - 1)))
    ∧ PhiCert T tot
    ∧ -(muQ lam - 1) * (tot / (2 * (Dn : ℚ) ^ 2)) + frobQ (wQ L ρ lam y)
        (wQ L ρ lam y) / (2 * (muQ lam - 1))
        + 1 / 2 * frobQ (gramQ ρ) (gramQ ρ) - muQ lam / 2 * frobQ L L + muQ lam * b
        + 1 / 2 * frobQ (yQ y lam) (cellBQ L (yQ y lam) c) ≤ lim

/-- The certificate of the row of a pattern equal to the Gram matrix of a half-frame: twelve roots,
no two equal or opposite, with Gram matrix `L`, and `b ≤ lim`. -/
def HalfFrameCert (L : Matrix (Fin 12) (Fin 12) ℚ) (b lim : ℚ) : Prop :=
  ∃ ρ : Fin 12 → Fin 24, (∀ i j, i ≠ j → ρ i ≠ ρ j ∧ ρ i ≠ negIdx (ρ j))
    ∧ (∀ i j, L i j = rootG (ρ i) (ρ j)) ∧ b ≤ lim

/-- The certificate of the row `(c, b)` of the line tables for the patterns `Ls`, with value `X`
(Section D.6, "Line tables"), as `check_lines.py` tests it: every pattern has a certificate that
excludes it, or one with a half-frame or as the Gram matrix of a half-frame, with bound at most
`X + 10⁻⁶`. -/
def LineRowCheck {ι : Type} (Ls : ι → Matrix (Fin 12) (Fin 12) ℚ) (c b X : ℚ) : Prop :=
  ∀ k : ι, DeadCert (Ls k) c b ∨ AliveCert (Ls k) c b (X + 1 / 10 ^ 6) ∨
      HalfFrameCert (Ls k) b (X + 1 / 10 ^ 6)

/-- The integer matrix `h` of a cut as the rational matrix `Ξ = h/2^25`. -/
def hQ (h : Matrix (Fin 12) (Fin 12) ℤ) : Matrix (Fin 12) (Fin 12) ℚ :=
    Matrix.of fun i j => (h i j : ℚ) / 2 ^ 25

/-- `1` if `l > 0`, else `−1`. -/
def sgnQ (l : ℚ) : ℚ := if 0 < l then 1 else -1

/-- The coefficient `(θ_i b_i − a) sgn(L_{i j(i)})/2` of a defect cut at the index `i`, `0` if `i`
is not used. -/
def defC (L : Matrix (Fin 12) (Fin 12) ℚ) (act : Fin 12 → Bool) (jj : Fin 12 → Fin 12)
    (bb KK : Fin 12 → ℚ)
    (i : Fin 12) : ℚ :=
  if act i then (KK i * bb i - 318 / 625) * sgnQ (L i (jj i)) / 2 else 0

/-- The exact matrix `H` of a defect cut: `H_{i j(i)}` and `H_{j(i) i}` each get
`(θ_i b_i − a) sgn(L_{i j(i)})/2`. -/
def defH (L : Matrix (Fin 12) (Fin 12) ℚ) (act : Fin 12 → Bool) (jj : Fin 12 → Fin 12)
    (bb KK : Fin 12 → ℚ) :
    Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun p q => ∑ i, defC L act jj bb KK i
    * ((if p = i ∧ q = jj i then 1 else 0) + (if p = jj i ∧ q = i then 1 else 0))

/-- A far cut (Section D.4, method (ii), "Far cuts"), as the deposit's function `check_cut` tests
it: twelve roots, no two equal or opposite, with Gram matrix `G⁰`, `C = L − G⁰`, and the cut
`⟨Ξ, G⟩ ≤ r` with `r ≥ −(ℓ − e + ⟨C, L⟩ − ½‖C‖_F²) + Σ|Ξ_ij + C_ij|`, `ℓ` a rational lower bound for
`L_lim`. -/
def FarCut (L : Matrix (Fin 12) (Fin 12) ℚ) (E ll : ℚ) (h : Matrix (Fin 12) (Fin 12) ℤ)
    (r : ℚ) : Prop :=
  ∃ ρ : Fin 12 → Fin 24, (∀ i j, i ≠ j → ρ i ≠ ρ j ∧ ρ i ≠ negIdx (ρ j))
    ∧ -(ll - E + frobQ (L - gramQ ρ) L - frobQ (L - gramQ ρ) (L - gramQ ρ) / 2)
      + ∑ p, ∑ q, |hQ h p q - (-(L - gramQ ρ)) p q| ≤ r

/-- A defect cut (Section D.4, method (ii), "Defect cuts"), as the deposit's function `check_cut`
tests it: the indices `i` with `act i`, each with one `j(i) ≠ i`, `L_{i j(i)} ≠ 0`, `a < b_i < 1`,
`θ_i ≥ 0` and `θ_i²(1 − b_i²) ≥ 1 − a²`, and the cut `⟨Ξ, G⟩ ≤ r` with
`r ≥ Σ̄ + Σ_i (θ_i − 1) + Σ|Ξ − H|`. -/
def DefCut (L : Matrix (Fin 12) (Fin 12) ℚ) (s : ℚ) (h : Matrix (Fin 12) (Fin 12) ℤ)
    (r : ℚ) : Prop :=
  ∃ (act : Fin 12 → Bool) (jj : Fin 12 → Fin 12) (bb KK : Fin 12 → ℚ),
    (∀ i, act i = true → i ≠ jj i ∧ L i (jj i) ≠ 0 ∧ 318 / 625 < bb i ∧ bb i < 1 ∧ 0 ≤ KK i
      ∧ 1 - (318 / 625 : ℚ) ^ 2 ≤ KK i ^ 2 * (1 - bb i ^ 2))
    ∧ s + ∑ i, (if act i then KK i - 1 else 0) + ∑ p, ∑ q, |hQ h p q - defH L act jj bb KK p q| ≤ r

/-- `M = Y + 2 Σ_t w_t Ξ_t` with `Y = y/2^30`, `w_t = k_t/2^30`, `Ξ_t = h_t/2^25`. -/
def mQ {N : ℕ} (y : Matrix (Fin 12) (Fin 12) ℤ) (h : Fin N → Matrix (Fin 12) (Fin 12) ℤ)
    (km : Fin N → ℕ) :
    Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => (y i j : ℚ) / 2 ^ 30 + 2 * ∑ t, (km t : ℚ) / 2 ^ 30 * hQ (h t) i j

/-- The ends of a box `[lo, hi]` chosen by the sign of `Y`. -/
def boxB (lo hi Y : Matrix (Fin 12) (Fin 12) ℚ) : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.of fun i j => if 0 ≤ Y i j then hi i j else lo i j

/-- The exclusion of the pattern `L` at `e` by (D.5) with cuts (Section D.4, method (ii)), as the
deposit's functions `check_cut`, `contains` and `leaf_bound` test it: cuts `(h_t, r_t)`, each a far
cut or a defect cut, with symmetric `h_t`; a box `[lo, hi]` containing the cells of `L` at cap `c`,
with unit diagonal; a symmetric integer matrix `y`; multipliers `k_t`; an integer matrix
`T = D (L − M/2)`; an eigenvalue certificate for `T` with value `tot`; and
`e < tot/(2D²) + ½⟨M, L⟩ − ⅛‖M‖_F² − ½⟨Y, B⟩ − Σ_t w_t r_t`. -/
def ExclCert (L : Matrix (Fin 12) (Fin 12) ℚ) (c s E ll : ℚ) : Prop :=
  ∃ (N : ℕ) (h : Fin N → Matrix (Fin 12) (Fin 12) ℤ) (r : Fin N → ℚ) (km : Fin N → ℕ)
    (lo hi : Matrix (Fin 12) (Fin 12) ℚ) (y T : Matrix (Fin 12) (Fin 12) ℤ) (Dn : ℕ) (tot : ℚ),
    (∀ t i j, h t i j = h t j i)
    ∧ (∀ t, FarCut L E ll (h t) (r t) ∨ DefCut L s (h t) (r t))
    ∧ (∀ i j, i ≠ j → lo i j ≤ cellLoQ (L i j) c ∧ cellHiQ (L i j) c ≤ hi i j)
    ∧ (∀ i, lo i i = 1 ∧ hi i i = 1)
    ∧ (∀ i j, y i j = y j i) ∧ 0 < Dn
    ∧ (∀ i j, (T i j : ℚ) = Dn * (L i j - mQ y h km i j / 2))
    ∧ PhiCert T tot
    ∧ E < tot / (2 * (Dn : ℚ) ^ 2) +
        1 / 2 * frobQ (mQ y h km) L - 1 / 8 * frobQ (mQ y h km) (mQ y h km)
        - 1 / 2 * frobQ (yQ y (2 ^ 30)) (boxB lo hi (yQ y (2 ^ 30)))
        - ∑ t, (km t : ℚ) / 2 ^ 30 * r t

/-- The pattern `c` of the 28 as a rational matrix. -/
def classQ (c : Fin 28) : Matrix (Fin 12) (Fin 12) ℚ := Matrix.of fun i j => (class2 c i j : ℚ) / 2

/-- The pattern `c` of the 4 at `18/100` as a rational matrix. -/
def classQ18 (c : Fin 4) : Matrix (Fin 12) (Fin 12) ℚ :=
    Matrix.of fun i j => (class18 c i j : ℚ) / 2

/-- The certificate of a gap `e` at `(Σ̄, 3/4)` by exclusion (Section D.6, "Gaps by exclusion"), as
the deposit's function `check_file` tests it: a cap `c` allowed by Lemma D.2 (`c ≥ c_*`, or
`Σ̄/2 ≤ 1 − a` and `κ_a(Σ̄/2) ≤ c`), a rational `t ≥ 0` with `t² ≤ 3` and `t ≤ t_0`
(`ℓ = 3t² − t⁴/2`), both in a form without square roots, and for each of the 28 patterns either
twelve roots, no two equal or opposite, with Gram matrix the pattern and `e ≤ ℓ`, or an exclusion
`ExclCert`. -/
def ExclCheck (s E : ℚ) : Prop :=
  ∃ c t : ℚ,
    (87 / 100 ≤ c ∨ (s / 2 ≤ 1 - 318 / 625 ∧ 0 ≤ c - 318 / 625 * (1 - s / 2)
      ∧ (1 - (318 / 625 : ℚ) ^ 2) * (s / 2) * (2 - s / 2) ≤ (c - 318 / 625 * (1 - s / 2)) ^ 2))
    ∧ 0 ≤ t ∧ t ^ 2 ≤ 3 ∧ 0 ≤ 2 * (3 / 4 : ℚ) - 2 * s - 4 * t ^ 2 - 2 * s
    ∧ 32 * t ^ 2 * s ≤ (2 * (3 / 4 : ℚ) - 2 * s - 4 * t ^ 2 - 2 * s) ^ 2
    ∧ ∀ k : Fin 28, HalfFrameCert (classQ k) E (3 * t ^ 2 - t ^ 4 / 2)
        ∨ ExclCert (classQ k) c s E (3 * t ^ 2 - t ^ 4 / 2)

/-- The values `X`, upper bounds on `E_all`, of the rows `(c, b) = (3564/4096, n/100)` of the line
tables that the boxes use (Section D.6, "Line tables"; in the deposit, `line_table.out`). -/
def lineX : ℕ → ℚ
  | 7 => 70000 / 10 ^ 6
  | 10 => 100000 / 10 ^ 6
  | 11 => 110000 / 10 ^ 6
  | 12 => 158843 / 10 ^ 6
  | 13 => 215498 / 10 ^ 6
  | 14 => 252671 / 10 ^ 6
  | 15 => 283691 / 10 ^ 6
  | 16 => 311123 / 10 ^ 6
  | 17 => 337017 / 10 ^ 6
  | _ => 0

/-- The check of the ten rows of the line tables that the boxes use (Section D.6, "Line tables"):
for the row `c = 2458/4096`, `b = 26/100`, with the 28 patterns (`classQ`) and the value
`X = 0.573281`, and for the rows `c = 3564/4096`, `b = n/100`, `n ∈ {7, 10, 11, …, 17}`, with the
4 patterns at `18/100` (`classQ18`) and the values `lineX n`, every pattern has a certificate
`DEAD` (a Lagrangian bound (D.5) above `b`, with the eigenvalue certificate `PhiCert`), `ALIVE`
(a half-frame and the line-table inequality with value at most `X + 10⁻⁶`), or `D4` (the pattern
is the Gram matrix of a half-frame and `b ≤ X + 10⁻⁶`). (Asserted by the deposit program
`check_lines.py` on the files `lines_<c>_<n>.cert`: `dead_bound`, `alive_bound`, `halfframe`,
`phi_low`, and the test that every bound is at most `X + 10⁻⁶`.) -/
def LineRowsCheck : Prop :=
  LineRowCheck classQ (2458 / 4096) (26 / 100) (573281 / 10 ^ 6)
  ∧ ∀ n : ℕ, n ∈ ({7, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ) →
      LineRowCheck classQ18 (3564 / 4096) ((n : ℚ) / 100) (lineX n)

/-- The check of the six gaps that the boxes use (Section D.6, "Gaps by exclusion"): the gaps
`13/50` at `Σ̄ = 1/25`, `23/100` at `1/20`, `21/100` at `3/50`, `19/100` at `17/200`, `9/50` at
`19/200` and `2/25` at `23/100`, all at `R² = 3/4`, each have an exclusion certificate `ExclCheck`:
a cap allowed by Lemma D.2, a rational `t ≤ t_0`, and for each of the 28 patterns either a
half-frame with that Gram matrix or a Lagrangian bound (D.5) above the gap with defect cuts and far
cuts. (Asserted by the deposit programs `checker.py`, through `check_file`, `check_cut`,
`contains`, `leaf_bound`, `rawphi_low`, `half_frame` and the tests of `TOP` and `LIMIT`, and
`budgets_used.py`, on the six files `A_*.cert.gz` listed in `exclusion_gaps.txt`; in these files
every pattern has one node, with no sign split, and every cut is `FAR1` or `DEFECT`.) -/
def ExclChecks : Prop :=
  ExclCheck (1 / 25) (13 / 50) ∧ ExclCheck (1 / 20) (23 / 100) ∧ ExclCheck (3 / 50) (21 / 100)
  ∧ ExclCheck (17 / 200) (19 / 100) ∧ ExclCheck (19 / 200) (9 / 50) ∧ ExclCheck (23 / 100) (2 / 25)

end D4Packing.Bridge
