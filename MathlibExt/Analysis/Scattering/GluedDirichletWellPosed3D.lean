/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D
public import MathlibExt.Analysis.Scattering.DomainRellich3D

/-!
# Well-posedness of the Dirichlet problem on the glued domain (`AH94-WP`, rung R5)

`GluedSchrodWP r` (`AH91-F` rung 2) asks that `r` be a regular glued potential and that the
weak Dirichlet problem for `-Δ + r` on the Kelvin-glued domain `G` be well posed. This file
discharges it.

* `gluedDomain_subset_openCube3`: `G` lies in the open cube of side `gluedCubeSide L ρ c`, so
  the `AH94` Poincaré, coercivity and Rellich results apply on `G`.
* `gluedSchrodWP_of_ge`, `gluedSchrodWP_of_nonneg`: **unconditional** well-posedness for
  potentials bounded below, `r ≥ -κ` with `κ · S² / 12 < 1` (`S` the cube side), in particular
  for every `r ≥ 0`.
* `GluedNoZeroDirichletEigen h`: `0` is not a Dirichlet eigenvalue of `-Δ + r` on `G`.
  `gluedNoZeroDirichletEigen_of_wp`: well-posedness implies it (uniqueness for `ℓ = 0`).
  `gluedSchrodWP_of_noZeroDirichletEigen`: the converse from the Fredholm reduction, taken as
  the named hypothesis `DomFredholmReduction` (the exact type of
  `DomainFredholm3D.schrodWellPosedDom_of_injective`) until the `R4` file lands.
* `gluedCalderon_of_nonneg`, `gluedCalderon_of_ge`: the `AH91-F` full-data step on `G` with the
  well-posedness premise discharged; `gluedCalderon_of_noZeroDirichletEigen` under the eigenvalue
  condition (via R4).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped _root_.RealInnerProductSpace ENNReal

namespace MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D

open MeasureTheory Filter Topology Real Function
open MathlibExt.Analysis.Scattering.TinyPatchWedgeSphereCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.GluedDomainFullDataCalderon3D
open MathlibExt.Analysis.Scattering.GluedDomainAlessandrini3D

/-! ## Section 1: the glued domain lies in an open cube -/

theorem closedBall_subset_openCube3 {R L : ℝ} (hRL : 2 * R < L) :
    Metric.closedBall (0 : R3) R ⊆ openCube3 L := by
  intro x hx j
  have hL' : 2 * R < (2 * R + L) / 2 := by linarith
  have h := closedBall_subset_boxSetND hL' b3 hx j
  have hc : ⟪b3 j, x⟫ = x j := by simp [b3, EuclideanSpace.inner_single_left]
  rw [hc] at h
  exact ⟨h.1.trans_le' (by linarith), h.2.trans_lt (by linarith)⟩

/-- Side of an open cube containing the glued domain. -/
def gluedCubeSide (L ρ : ℝ) (c : R3) : ℝ := 2 * gluedRadius L ρ c + 1

theorem gluedCubeSide_pos (L ρ : ℝ) (c : R3) : 0 < gluedCubeSide L ρ c := by
  unfold gluedCubeSide; have := gluedRadius_pos L ρ c; linarith

theorem gluedDomain_subset_openCube3 {L ρ : ℝ} {c : R3} (hρ : 0 < ρ) :
    gluedDomain L ρ c ⊆ openCube3 (gluedCubeSide L ρ c) :=
  (gluedDomain_subset_closedBall hρ).trans
    (closedBall_subset_openCube3 (show 2 * gluedRadius L ρ c < gluedCubeSide L ρ c by
      unfold gluedCubeSide; linarith))

/-! ## Section 2: potentials bounded below — unconditional -/

variable {L ρ : ℝ} {c : R3}

theorem toLInfReal_ae_eq {r : R3 → ℝ} (h : GluedRegular L ρ c r) :
    (toLInfReal h : R3 → ℝ) =ᵐ[μDom (gluedDomain L ρ c)] r :=
  (memLp_real_of_gluedRegular h).coeFn_toLp

/-- **Unconditional well-posedness on `G` for potentials bounded below:** if `r ≥ -κ` on `G`
with `κ · S² / 12 < 1`, `S = gluedCubeSide L ρ c`, then `GluedSchrodWP r`. -/
theorem gluedSchrodWP_of_ge (hρ : 0 < ρ) {r : R3 → ℝ} (h : GluedRegular L ρ c r) {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ : κ * (gluedCubeSide L ρ c ^ 2 / 12) < 1)
    (hr : ∀ x ∈ gluedDomain L ρ c, -κ ≤ r x) :
    GluedSchrodWP (L := L) (ρ := ρ) (c := c) r := by
  refine ⟨h, SchrodCoerciveDom.wellPosed ?_⟩
  refine isDomCoerciveForm_schrod (measurableSet_gluedDomain L ρ c) (gluedCubeSide_pos L ρ c)
    (gluedDomain_subset_openCube3 hρ) (toLInfReal h) hκ0 hκ ?_
  filter_upwards [toLInfReal_ae_eq h,
    ae_restrict_mem (measurableSet_gluedDomain L ρ c)] with x h1 h2
  rw [h1]; exact hr x h2

/-- **Unconditional well-posedness on `G` for nonnegative potentials.** -/
theorem gluedSchrodWP_of_nonneg (hρ : 0 < ρ) {r : R3 → ℝ} (h : GluedRegular L ρ c r)
    (hr : ∀ x ∈ gluedDomain L ρ c, 0 ≤ r x) :
    GluedSchrodWP (L := L) (ρ := ρ) (c := c) r :=
  gluedSchrodWP_of_ge hρ h le_rfl (by simp) fun x hx => by simpa using hr x hx

/-! ## Section 3: the eigenvalue form -/

/-- `0` is not a Dirichlet eigenvalue of `-Δ + q` on `Ω`: the only `u ∈ H¹₀(Ω)` with
`S_q(u, v) = 0` for every `v ∈ H¹₀(Ω)` is `u = 0`. -/
def NoZeroDirichletEigenDom {Ω : Set R3} (hΩ : MeasurableSet Ω) (q : Lp ℝ ∞ (μDom Ω)) : Prop :=
  ∀ u ∈ H10Dom hΩ, (∀ v ∈ H10Dom hΩ, schrodFormDom Ω q u v = 0) → u = 0

/-- `0` is not a Dirichlet eigenvalue of `-Δ + r` on the glued domain `G`. -/
def GluedNoZeroDirichletEigen {r : R3 → ℝ} (h : GluedRegular L ρ c r) : Prop :=
  NoZeroDirichletEigenDom (measurableSet_gluedDomain L ρ c) (toLInfReal h)

/-- Well-posedness implies that `0` is not a Dirichlet eigenvalue (uniqueness for `ℓ = 0`). -/
theorem noZeroDirichletEigenDom_of_wellPosed {Ω : Set R3} {hΩ : MeasurableSet Ω}
    {q : Lp ℝ ∞ (μDom Ω)} (hW : SchrodWellPosedDom hΩ q) : NoZeroDirichletEigenDom hΩ q := by
  intro u hu hzero
  obtain ⟨w, -, huniq⟩ := hW.2 0
  have h1 : (⟨u, hu⟩ : H10Dom hΩ) = w := huniq _ fun v => by simpa using hzero v.1 v.2
  have h0 : (0 : H10Dom hΩ) = w := huniq _ fun v => by simp
  have := h1.trans h0.symm
  simpa using congrArg Subtype.val this

theorem gluedNoZeroDirichletEigen_of_wp {r : R3 → ℝ}
    (hW : GluedSchrodWP (L := L) (ρ := ρ) (c := c) r) :
    GluedNoZeroDirichletEigen hW.1 :=
  noZeroDirichletEigenDom_of_wellPosed hW.2

/-- The Fredholm reduction (`AH94-WP` rung R4), stated exactly as
`DomainFredholm3D.schrodWellPosedDom_of_injective` (agreed with the R4 thread): on a measurable
`Ω` in an open cube, for every bounded potential, "`0` is not a Dirichlet eigenvalue" implies
well-posedness. Carried as a hypothesis here until that file lands; its compactness input is
`DomainRellich3D.isCompactOperator_h10DomVal`. -/
def DomFredholmReduction : Prop :=
  ∀ {Ω : Set R3} (hΩ : MeasurableSet Ω) {L : ℝ} (_ : 0 < L) (_ : Ω ⊆ openCube3 L)
    (q : Lp ℝ ∞ (μDom Ω)), NoZeroDirichletEigenDom hΩ q → SchrodWellPosedDom hΩ q

/-- **`GluedSchrodWP` from the eigenvalue condition**, given the Fredholm reduction. -/
theorem gluedSchrodWP_of_noZeroDirichletEigen (hF : DomFredholmReduction) (hρ : 0 < ρ)
    {r : R3 → ℝ} (h : GluedRegular L ρ c r) (hN : GluedNoZeroDirichletEigen h) :
    GluedSchrodWP (L := L) (ρ := ρ) (c := c) r :=
  ⟨h, hF (measurableSet_gluedDomain L ρ c) (gluedCubeSide_pos L ρ c)
    (gluedDomain_subset_openCube3 hρ) _ hN⟩

/-- With the Fredholm reduction, `GluedSchrodWP r` is exactly "regular and `0` is not a
Dirichlet eigenvalue". -/
theorem gluedSchrodWP_iff (hF : DomFredholmReduction) (hρ : 0 < ρ) (r : R3 → ℝ) :
    GluedSchrodWP (L := L) (ρ := ρ) (c := c) r ↔
      ∃ h : GluedRegular L ρ c r, GluedNoZeroDirichletEigen h :=
  ⟨fun hW => ⟨hW.1, gluedNoZeroDirichletEigen_of_wp hW⟩,
    fun ⟨h, hN⟩ => gluedSchrodWP_of_noZeroDirichletEigen hF hρ h hN⟩

/-- The `hWP` hypothesis of `fullDataStepReg_of_weakDtN` (`AH91-F`), discharged from the
Fredholm reduction and the eigenvalue condition on the admissible potentials. -/
theorem gluedSchrodWP_forall (hF : DomFredholmReduction) (hρ : 0 < ρ) {P : (R3 → ℝ) → Prop}
    (hN : ∀ r, ∀ h : GluedRegular L ρ c r, P r → GluedNoZeroDirichletEigen h) :
    ∀ r, GluedRegular L ρ c r → P r → GluedSchrodWP (L := L) (ρ := ρ) (c := c) r :=
  fun r h hP => gluedSchrodWP_of_noZeroDirichletEigen hF hρ h (hN r h hP)

/-! ## Section 4: the full-data Calderón step on `G` with the well-posedness discharged -/

/-- **Full-data Calderón on `G`, unconditional for potentials bounded below.** Two regular
potentials with `r ≥ -κ` on `G` (`κ · S² / 12 < 1`) and equal weak full data agree on `G` off the
cavity sphere. -/
theorem gluedCalderon_of_ge (hρ : 0 < ρ) {r₁ r₂ : R3 → ℝ} (h₁ : GluedRegular L ρ c r₁)
    (h₂ : GluedRegular L ρ c r₂) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ * (gluedCubeSide L ρ c ^ 2 / 12) < 1)
    (hr₁ : ∀ x ∈ gluedDomain L ρ c, -κ ≤ r₁ x) (hr₂ : ∀ x ∈ gluedDomain L ρ c, -κ ≤ r₂ x)
    (hD : gluedSchrodData (L := L) (ρ := ρ) (c := c) r₁ = gluedSchrodData r₂) :
    ∀ x ∈ gluedDomain L ρ c, ‖x - c‖ ≠ ρ → r₁ x = r₂ x :=
  fullDataStepReg_gluedWeakInterface hρ r₁ r₂ h₁ h₂ (gluedSchrodWP_of_ge hρ h₁ hκ0 hκ hr₁)
    (gluedSchrodWP_of_ge hρ h₂ hκ0 hκ hr₂) hD

/-- **Full-data Calderón on `G`, unconditional for nonnegative potentials.** -/
theorem gluedCalderon_of_nonneg (hρ : 0 < ρ) {r₁ r₂ : R3 → ℝ} (h₁ : GluedRegular L ρ c r₁)
    (h₂ : GluedRegular L ρ c r₂) (hr₁ : ∀ x ∈ gluedDomain L ρ c, 0 ≤ r₁ x)
    (hr₂ : ∀ x ∈ gluedDomain L ρ c, 0 ≤ r₂ x)
    (hD : gluedSchrodData (L := L) (ρ := ρ) (c := c) r₁ = gluedSchrodData r₂) :
    ∀ x ∈ gluedDomain L ρ c, ‖x - c‖ ≠ ρ → r₁ x = r₂ x :=
  fullDataStepReg_gluedWeakInterface hρ r₁ r₂ h₁ h₂ (gluedSchrodWP_of_nonneg hρ h₁ hr₁)
    (gluedSchrodWP_of_nonneg hρ h₂ hr₂) hD

/-- **Full-data Calderón on `G` under "`0` is not a Dirichlet eigenvalue"**, given the Fredholm
reduction (R4). -/
theorem gluedCalderon_of_noZeroDirichletEigen (hF : DomFredholmReduction) (hρ : 0 < ρ)
    {r₁ r₂ : R3 → ℝ} (h₁ : GluedRegular L ρ c r₁) (h₂ : GluedRegular L ρ c r₂)
    (hN₁ : GluedNoZeroDirichletEigen h₁) (hN₂ : GluedNoZeroDirichletEigen h₂)
    (hD : gluedSchrodData (L := L) (ρ := ρ) (c := c) r₁ = gluedSchrodData r₂) :
    ∀ x ∈ gluedDomain L ρ c, ‖x - c‖ ≠ ρ → r₁ x = r₂ x :=
  fullDataStepReg_gluedWeakInterface hρ r₁ r₂ h₁ h₂
    (gluedSchrodWP_of_noZeroDirichletEigen hF hρ h₁ hN₁)
    (gluedSchrodWP_of_noZeroDirichletEigen hF hρ h₂ hN₂) hD

end MathlibExt.Analysis.Scattering.GluedDirichletWellPosed3D
