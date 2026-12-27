/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/

module

public import Mathlib

/-!
# The residuals of (D.3): definitions

Ported from M. Jaswal, *The sphere packing problem in dimension 4* (2026), Lean package
(doi:10.5281/zenodo.25255650, Apache-2.0): `D4Packing/Marked/TwoClass/Kernels.lean` (`Uk`),
`D4Packing/Bridge/Defs.lean` (`hfun`, `Zk`) and `D4Packing/Bridge/FirstFamily.lean`
(`mixR`). The definitions are unchanged; only the ones the grid test of (D.3) uses are here.
-/

@[expose] public section

namespace D4Packing.TwoClass

/-- The Chebyshev polynomials of the second kind: `U_0 = 1`, `U_1 = 2x`,
`U_{k+2} = 2x U_{k+1} − U_k`. -/
def Uk : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | k + 2, x => 2 * x * Uk (k + 1) x - Uk k x

end D4Packing.TwoClass

namespace D4Packing.Bridge
noncomputable section

/-- `𝓗(t) = (4096/81) [(t+1)(t+½)t(t−½)]²` (Section 5.1), which vanishes exactly at the inner
products `−1, −½, 0, ½` of the roots. -/
def hfun (t : ℝ) : ℝ := 4096 / 81 * ((t + 1) * (t + 1 / 2) * t * (t - 1 / 2)) ^ 2

/-- `Z_k = U_k/(k+1)`, `U_k` the Chebyshev polynomial of the second kind (Section 4.1); here
`D4Packing.TwoClass.Uk` is `U_0 = 1`, `U_1 = 2t`, `U_{k+2} = 2t U_{k+1} − U_k`. -/
def Zk (k : ℕ) (t : ℝ) : ℝ := D4Packing.TwoClass.Uk k t / ((k : ℝ) + 1)

/-- The residual `𝓗 − 2 Σ_s w_s c_s Z_{k_s}` that the terms `w_s ‖F_𝖬 + v_s F_𝖴‖²` of degrees
`k_s` leave on a set of pairs: `c_s = 1` on 𝖠 and 𝖡, `c_s = v_s` on 𝖢, `c_s = v_s²` on 𝖣. -/
def mixR (T : ℕ) (kk : Fin T → ℕ) (ww cc : Fin T → ℝ) (t : ℝ) : ℝ :=
  hfun t - 2 * ∑ s, ww s * cc s * Zk (kk s) t

end

end D4Packing.Bridge
