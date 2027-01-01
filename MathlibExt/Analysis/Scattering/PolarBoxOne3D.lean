/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BendPositivity3D
public import MathlibExt.Analysis.Scattering.BoxChainPolar3D

/-!
# One polar box's data from its centre (tensor rigidity box family, step 5a)

`polarBoxData_of_place`: a placed polar box (`Φ_c(boxSet L) ⊆ region`, REVIEW_1752 P2) with the
pointwise Christoffel bounds on the reference set carries a full `PolarBoxData` whose transport
factor is the box's own `sT` (`σ = √jac`, `q = wr − 2`, via `s_eq_of_place`), and whose cut-offs are
the nested box bumps `φ₀ = bumpBox (L/2) (3L/4)`, `ψ₀ = bumpBox (3L/4) L` (`φ₀ ψ₀ = φ₀`). The bump
gradient bounds `Gφ, Gψ` are existential but depend only on `L` (the bumps do not see the centre).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PolarBoxOne3D

open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc ρc chr pullMetric polarCapChart Form3D
  s₀)
open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D (ynorm)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D (polarBox boxSet BoxScalar PolarBoxData)
open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.PolarBoxData (ofPointwise)
open MathlibExt.Analysis.Scattering.BoxDataTransport3D (sT)
open MathlibExt.Analysis.Scattering.BoxChainPolar3D (polarAff s_eq_of_place)
open MathlibExt.Analysis.Scattering.BendPositivity3D (bumpBox contDiff_bumpBox abs_bumpBox_le
  exists_fderiv_bumpBox_le mem_boxSet_of_bumpBox_ne bumpBox_mul_of_le)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {r d η η₂ : ℝ} {G : Form3D} {hs : 0 < s₀ r d η}
  {hG : MathlibExt.Analysis.Scattering.ThinCapDefs3D.SmoothMetric G}

/-- The inner bump `φ₀` of a box of size `L`. -/
def phi0 {L : ℝ} (hL : 0 < L) : E3 → ℝ :=
  bumpBox (a := L / 2) (b := 3 * L / 4) (by positivity) (by linarith)

/-- The outer bump `ψ₀` of a box of size `L`. -/
def psi0 {L : ℝ} (hL : 0 < L) : E3 → ℝ :=
  bumpBox (a := 3 * L / 4) (b := L) (by positivity) (by linarith)

lemma phi0_mul_psi0 {L : ℝ} (hL : 0 < L) (Z : E3) : phi0 hL Z * psi0 hL Z = phi0 hL Z :=
  bumpBox_mul_of_le _ _ _ _ le_rfl Z

/-- **One box's `PolarBoxData` from its placement** (family step 5a). -/
theorem polarBoxData_of_place {wr : ℝ} {c : E3} {L X0 X1 X Ymax : ℝ} (hL : 0 < L)
    (hb : BoxScalar (ρc r d η c) (xc r d η c) L)
    (hpl : ∀ Z ∈ boxSet L, polarBox r d η c Z ∈ (polarCapChart O r d η η₂ G hs hG).region)
    (hXp : 3 / 2 * xc r d η c ≤ X) (hYp : ynorm c + √2 * xc r d η c * L ≤ Ymax)
    (hpt : ∀ w : E3, 0 ≤ xc r d η w → xc r d η w ≤ X → ynorm w ≤ Ymax → ∀ m i j,
      |chr (pullMetric O r d η G) w m i j| ≤ X0 ∧
        ‖fderiv ℝ (fun z => chr (pullMetric O r d η G) z m i j) w‖ ≤ X1) :
    ∃ Gφ Gψ, PolarBoxData O r d η G c L (wr - 2) ((polarAff hb).jac ^ (1 / 2 : ℝ)) X0 X1 Gφ Gψ
      (sT (polarCapChart O r d η η₂ G hs hG) wr (polarAff hb)) (phi0 hL) (psi0 hL) := by
  obtain ⟨Gφ, hGφ⟩ := exists_fderiv_bumpBox_le (a := L / 2) (b := 3 * L / 4) (by positivity)
    (by linarith)
  obtain ⟨Gψ, hGψ⟩ := exists_fderiv_bumpBox_le (a := 3 * L / 4) (b := L) (by positivity)
    (by linarith)
  refine ⟨Gφ, Gψ, ofPointwise hb ?_ (s_eq_of_place hb hpl) hXp hYp hpt
    ((contDiff_bumpBox _ _).of_le (by simp)) (abs_bumpBox_le _ _) hGφ
    ((contDiff_bumpBox _ _).of_le (by simp)) (abs_bumpBox_le _ _) hGψ
    (fun Z h => mem_boxSet_of_bumpBox_ne _ _ h) (phi0_mul_psi0 hL)⟩
  exact (Real.rpow_pos_of_pos (polarAff hb).jac_pos _).ne'

/-! ## The box unit (REVIEW_1794_SECOND H2)

The family's box size is the class constant `famUnit λ_w l₂ = min (1/8) (λ_w / (3 (1 + l₂)))`:
F- and η-free, and at most `λ_w / (3 (1 + l₂))`, so a box centred at height `x ≤ (1 + l₂) η` has
extent `x · L ≤ λ_w η / 3` and cannot reach past the lateral margin of `U_lat`. -/

/-- The family's box unit. -/
def famUnit (lw l₂ : ℝ) : ℝ := min (1 / 8) (lw / (3 * (1 + l₂)))

lemma famUnit_pos {lw l₂ : ℝ} (hlw : 0 < lw) (hl₂ : 0 ≤ l₂) : 0 < famUnit lw l₂ :=
  lt_min (by norm_num) (by positivity)

lemma famUnit_le_eighth (lw l₂ : ℝ) : famUnit lw l₂ ≤ 1 / 8 := min_le_left _ _

/-- **H2**: the box unit is at most `λ_w / (3 (1 + l₂))`. -/
lemma famUnit_le_lat (lw l₂ : ℝ) : famUnit lw l₂ ≤ lw / (3 * (1 + l₂)) := min_le_right _ _

/-- **H2, extent form**: a box of unit `famUnit` at height `x ≤ (1 + l₂) η` has
`x · L ≤ λ_w η / 3`. -/
lemma famUnit_extent {lw l₂ x η : ℝ} (hlw : 0 < lw) (hl₂ : 0 ≤ l₂) (hη : 0 ≤ η)
    (hx : x ≤ (1 + l₂) * η) : x * famUnit lw l₂ ≤ lw * η / 3 := by
  have hL0 : 0 ≤ famUnit lw l₂ := (famUnit_pos hlw hl₂).le
  calc x * famUnit lw l₂ ≤ (1 + l₂) * η * famUnit lw l₂ := mul_le_mul_of_nonneg_right hx hL0
    _ ≤ (1 + l₂) * η * (lw / (3 * (1 + l₂))) :=
        mul_le_mul_of_nonneg_left (famUnit_le_lat lw l₂) (by positivity)
    _ = lw * η / 3 := by field_simp

end MathlibExt.Analysis.Scattering.PolarBoxOne3D
