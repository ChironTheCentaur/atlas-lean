/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatStarSolBound3D
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Two joins of the 4f-D wrapper (tensor rigidity)

* **NormalFreeze as a sum** (END_THEOREM_PLAN 21:15Z). #1713 consumes `NormalFreezeAll Cn R x N n`
  (true `N` against the box-CENTRE model). It is the sum of two pieces, by the triangle
  inequality: `NormalFreezeOwn` (true against the model at each point's OWN bend, rate `O(x_j)`)
  and `E_frame` (own bend against the centre, rate `C/R + C x_j R`). `normalFreezeAll_of_split`
  turns the two into the one #1713 takes, with `Cn = C_own + C_fr`, for `R ≥ 1`.
* **`N` is bounded on `L2F`** (JOIN_AUDIT row A8). `NormalUpperBoundOn` bounds `N : L2F → H¹_box`.
  If the boxes cover with `Σ_j φ_j² ≥ c > 0`, then `c ‖v‖² ≤ Σ_j ‖φ_j v‖²` (each `‖φ_j v‖` the
  Lebesgue norm of the transported field, `GaugeCoeffToBox3D`, the one measure), and `‖φ_j v‖`
  is at most the per-box `H¹_F` norm: so `‖v‖ ≤ c^{-1/2} ‖v‖_{H¹_box}` (`norm_le_h1Box`) and
  `‖N u‖ ≤ C_U c^{-1/2} ‖u‖` (`norm_le_of_normalUpperBound`). A linear `N` with that bound is a
  continuous linear map (`normalCLM`), the type 5d's `NormalOps K` asks for.

No mathematical novelty is claimed. The route follows Stefanov–Uhlmann–Vasy, *Inverting the local
geodesic X-ray transform on tensors*, J. Anal. Math. 136 (2018).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatStarSolJoins3D

open MathlibExt.Analysis.Scattering.ScatStarSolBoxNorms3D
open MathlibExt.Analysis.Scattering.ScatStarSolBound3D
open scoped ENNReal

/-! ## NormalFreeze = NormalFreezeOwn + E_frame -/

/-- **NormalFreezeOwn**, per box: the true normal operator against the frozen model at each
point's own bend, `n_own j ≤ C x_j √(N_j)` (`N_j` the squared `L²` norm of the `j`-th cut piece). -/
def NormalFreezeOwn {ι : Type*} (C : ℝ) (x N nown : ι → ℝ) : Prop :=
  ∀ j, nown j ≤ C * x j * Real.sqrt (N j)

/-- **E_frame**, per box: own bend against the box centre, `n_fr j ≤ (C/R + C x_j R) √(N_j)`. -/
def EFrame {ι : Type*} (C R : ℝ) (x N nfr : ι → ℝ) : Prop :=
  ∀ j, nfr j ≤ (C / R + C * x j * R) * Real.sqrt (N j)

/-- The triangle inequality turns the two pieces into the `NormalFreezeAll` #1713 takes. -/
theorem normalFreezeAll_of_split {ι : Type*} {Cown Cfr R : ℝ} {x N n nown nfr : ι → ℝ}
    (hCown : 0 ≤ Cown) (hR : 1 ≤ R) (hx : ∀ j, 0 ≤ x j)
    (hsplit : ∀ j, n j ≤ nown j + nfr j) (hown : NormalFreezeOwn Cown x N nown)
    (hfr : EFrame Cfr R x N nfr) : NormalFreezeAll (Cown + Cfr) R x N n := by
  intro j
  have hR0 : 0 < R := by linarith
  have hs := Real.sqrt_nonneg (N j)
  have h1 : Cown * x j ≤ Cown / R + Cown * x j * R := by
    have : Cown * x j ≤ Cown * x j * R :=
      le_mul_of_one_le_right (mul_nonneg hCown (hx j)) hR
    have : 0 ≤ Cown / R := div_nonneg hCown hR0.le
    linarith
  calc n j ≤ nown j + nfr j := hsplit j
    _ ≤ Cown * x j * Real.sqrt (N j) + (Cfr / R + Cfr * x j * R) * Real.sqrt (N j) :=
        add_le_add (hown j) (hfr j)
    _ ≤ (Cown / R + Cown * x j * R) * Real.sqrt (N j) +
          (Cfr / R + Cfr * x j * R) * Real.sqrt (N j) := by gcongr
    _ = ((Cown + Cfr) / R + (Cown + Cfr) * x j * R) * Real.sqrt (N j) := by ring

/-! ## `N` is bounded on `L2F` -/

/-- **`H¹_box ↪ L2F`.** If the cut-off pieces cover with `c ‖v‖² ≤ Σ_j ‖φ_j v‖²` (`Σ φ_j² ≥ c`)
and each `‖φ_j v‖` is at most the per-box `H¹_F` norm, then `‖v‖ ≤ c^{-1/2} ‖v‖_{H¹_box}`.

`hcov` is asked for EVERY `v : V`, and `norm_le_of_normalUpperBound` uses it at `v = N u`, with `N`
non-local. So `V` must be the fields on the set the boxes cover (`Σ φ_j² ≥ c` there): if the
cover covers only the collar, take `V` = fields on the collar and `N` followed by the restriction
to it. A cover that misses part of the support of `N u` makes `hcov` false, not the bound vacuous
in a hidden way (the test twin's control). The constant `c > 0` of the actual cover is owed by
the cover's owner (4f-A). -/
theorem norm_le_h1Box {ι V W : Type*} (B : BoxNorms ι V W) (nrm : V → ℝ) (l2 : ι → V → ℝ)
    {c : ℝ} (hc : 0 < c)
    (hcov : ∀ v, ENNReal.ofReal c * ENNReal.ofReal (nrm v) ^ 2 ≤
      ∑' j, ENNReal.ofReal (l2 j v) ^ 2)
    (hl2 : ∀ j v, l2 j v ≤ B.h1 j (B.cut j v)) (v : V) :
    ENNReal.ofReal (nrm v) ≤ ENNReal.ofReal (1 / Real.sqrt c) * B.h1Box v := by
  have hsq : ENNReal.ofReal c * ENNReal.ofReal (nrm v) ^ 2 ≤ B.h1BoxSq v :=
    (hcov v).trans (tsum_le_tsum fun j =>
      pow_le_pow_left₀ (zero_le) (ENNReal.ofReal_le_ofReal (hl2 j v)) 2)
  have hroot : ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (nrm v) ≤ B.h1Box v := by
    have e : ENNReal.ofReal c * ENNReal.ofReal (nrm v) ^ 2 =
        (ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (nrm v)) ^ 2 := by
      rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc.le]
    rw [e, ← B.h1Box_sq, ← ENNReal.rpow_natCast] at hsq
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ))).1 hsq
  have hone : ENNReal.ofReal (1 / Real.sqrt c) * ENNReal.ofReal (Real.sqrt c) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div,
      inv_mul_cancel₀ (Real.sqrt_pos.2 hc).ne', ENNReal.ofReal_one]
  calc ENNReal.ofReal (nrm v)
      = ENNReal.ofReal (1 / Real.sqrt c) * (ENNReal.ofReal (Real.sqrt c) *
          ENNReal.ofReal (nrm v)) := by rw [← mul_assoc, hone, one_mul]
    _ ≤ ENNReal.ofReal (1 / Real.sqrt c) * B.h1Box v := by gcongr

/-- **`N : L2F → L2F` is bounded** (JOIN_AUDIT A8): `NormalUpperBoundOn` and the cover give
`‖N u‖ ≤ (C_U / √c) ‖u‖`. -/
theorem norm_le_of_normalUpperBound {ι V W : Type*} (B : BoxNorms ι V W) (nrm : V → ℝ)
    (l2 : ι → V → ℝ) (N : V → V) {c CU : ℝ} (hc : 0 < c) (hCU : 0 ≤ CU)
    (hnrm : ∀ v, 0 ≤ nrm v)
    (hcov : ∀ v, ENNReal.ofReal c * ENNReal.ofReal (nrm v) ^ 2 ≤
      ∑' j, ENNReal.ofReal (l2 j v) ^ 2)
    (hl2 : ∀ j v, l2 j v ≤ B.h1 j (B.cut j v)) (hN : NormalUpperBoundOn B nrm N CU) (u : V) :
    nrm (N u) ≤ CU / Real.sqrt c * nrm u := by
  have h := (norm_le_h1Box B nrm l2 hc hcov hl2 (N u)).trans
    (mul_le_mul_right (hN u) (ENNReal.ofReal (1 / Real.sqrt c)))
  rw [← ENNReal.ofReal_mul hCU, ← ENNReal.ofReal_mul (by positivity)] at h
  have e : 1 / Real.sqrt c * (CU * nrm u) = CU / Real.sqrt c * nrm u := by ring
  rw [e] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg hCU (Real.sqrt_nonneg c))
    (hnrm u))).1 h

/-- A linear `N` with the bound of `norm_le_of_normalUpperBound` is a continuous linear map on
the normed space (`L2F` in the application), with the same values. -/
def normalCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : E →ₗ[ℂ] E) (C : ℝ)
    (h : ∀ u, ‖N u‖ ≤ C * ‖u‖) : E →L[ℂ] E :=
  N.mkContinuous C h

theorem normalCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : E →ₗ[ℂ] E)
    (C : ℝ) (h : ∀ u, ‖N u‖ ≤ C * ‖u‖) (u : E) : normalCLM N C h u = N u := rfl

end MathlibExt.Analysis.Scattering.ScatStarSolJoins3D
