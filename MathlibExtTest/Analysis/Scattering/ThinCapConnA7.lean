/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapConnA7
public import MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapConnA7`

* A witness for both theorems, on the non-flat conformal metric `G = (1 + x₀² / 50) |dx|²` of the
  `A7` tests and the shell `1/2 ≤ |z| ≤ 2`, with the connection
  `bigA(x, v) = 10 (v₀ J₁ + v₁ J₂)`, `J₁ = diag(1, -1)`, `J₂ = [[0, 1], [1, 0]]`. It is
  non-abelian (`bigA_not_comm`: `bigA(e₀)` and `bigA(e₁)` do not commute) and not small
  (`bigA_large`: an entry `10`). Injectivity for it is `connection_injective_G` on the whole
  shell and `local_connection_injective_G` at the point `2 e₀` of the outer sphere.
* `transport_zero`: at `A = 0` the transport is `1`, so the data are the unweighted X-ray data.
* Axiom guards for every theorem of the module and of this file.
-/

@[expose] public section

noncomputable section

namespace MathlibExtTest.Analysis.Scattering.ThinCapConnA7

open Set Metric Real
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapConnW3D
open MathlibExt.Analysis.Scattering.ThinCapConnA7
open MathlibExtTest.Analysis.Scattering.ThinCapShellInjectivity3D

/-- The matrix unit `u ↦ u_j eᵢ` of `ℝ²`. -/
def unit2 (i j : Fin 2) : Mat 2 :=
  (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i 1)

/-- `J₁ = diag(1, -1)`. -/
def J₁ : Mat 2 := unit2 0 0 - unit2 1 1

/-- `J₂ = [[0, 1], [1, 0]]`. -/
def J₂ : Mat 2 := unit2 0 1 + unit2 1 0

/-- The basis vectors `e₀`, `e₁` of `E3`. -/
def e₀ : E3 := EuclideanSpace.single 0 1
def e₁ : E3 := EuclideanSpace.single 1 1

/-- The direction part `v ↦ 10 (v₀ J₁ + v₁ J₂)`. -/
def bigL : E3 →L[ℝ] Mat 2 :=
  (innerSL ℝ e₀).smulRight ((10 : ℝ) • J₁) + (innerSL ℝ e₁).smulRight ((10 : ℝ) • J₂)

/-- The witness connection `bigA(x, v) = 10 (v₀ J₁ + v₁ J₂)`. -/
def bigA : E3 → E3 →L[ℝ] Mat 2 := fun _ => bigL

lemma bigL_e₀ : bigL e₀ = (10 : ℝ) • J₁ := by
  simp [bigL, e₀, e₁, EuclideanSpace.inner_single_left]

lemma bigL_e₁ : bigL e₁ = (10 : ℝ) • J₂ := by
  simp [bigL, e₀, e₁, EuclideanSpace.inner_single_left]

/-- **The witness connection is non-abelian.** -/
theorem bigA_not_comm (x : E3) : bigA x e₀ * bigA x e₁ ≠ bigA x e₁ * bigA x e₀ := by
  intro h
  have h1 := congrArg (fun L : Mat 2 => L (EuclideanSpace.single 0 1) 1) h
  simp [bigA, bigL_e₀, bigL_e₁, J₁, J₂, unit2] at h1
  norm_num at h1

/-- **The witness connection is not small**: `bigA(x, e₀)` has the entry `10`. -/
theorem bigA_large (x : E3) : bigA x e₀ (EuclideanSpace.single 0 1) 0 = 10 := by
  simp [bigA, bigL_e₀, J₁, unit2]

/-- **Witness, whole shell.** -/
theorem connection_injective_G {f : E3 → Vec 2} (hf : ContinuousOn f (outerShell3D (1 / 2) 2))
    (h0 : ConnShellXRayVanishes G (1 / 2) 2 bigA f) : ∀ z ∈ outerShell3D (1 / 2) 2, f z = 0 :=
  connA7 2 G (1 / 2) 2 1 2 (2 / 25) bigA smoothMetric_G (by norm_num) (by norm_num) one_pos
    two_pos (by norm_num) (bounds_G _) (by norm_num) contDiff_const f hf h0

/-- **Witness, one boundary point** `2 e₀` of the outer sphere `|x| = 2`. -/
theorem local_connection_injective_G {ε : ℝ} (hε : 0 < ε) {f : E3 → Vec 2}
    (hf : ContinuousOn f (outerShell3D (1 / 2) 2))
    (h0 : LocalConnShellXRayVanishes G (1 / 2) 2 ((2 : ℝ) • e₀) ε bigA f) :
    ∃ δ > 0, ∀ z ∈ ball ((2 : ℝ) • e₀) δ ∩ outerShell3D (1 / 2) 2, f z = 0 :=
  localConn 2 G (1 / 2) 2 1 2 (2 / 25) bigA ((2 : ℝ) • e₀) ε smoothMetric_G (by norm_num)
    (by norm_num) one_pos two_pos (by norm_num) (bounds_G _) (by norm_num) contDiff_const
    (by simp [e₀, norm_smul]) hε f hf h0

/-- At `A = 0` the transport of every chord is `1`: the data are the unweighted ones. -/
theorem transport_zero {N : ℕ} (γ γ' : ℝ → E3) (a b : ℝ) :
    IsTransport (fun _ => (0 : E3 →L[ℝ] Mat N)) γ γ' a b (fun _ => 1) :=
  ⟨rfl, fun t _ => by simpa using hasDerivWithinAt_const t (Icc a b) (1 : Mat N)⟩

end MathlibExtTest.Analysis.Scattering.ThinCapConnA7

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnA7.eq_zero_of_right_linear' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ThinCapConnA7.eq_zero_of_right_linear

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnA7.exists_bound_chord' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ThinCapConnA7.exists_bound_chord

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnA7.transport_unique' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ThinCapConnA7.transport_unique

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnA7.integral_weight_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ThinCapConnA7.integral_weight_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnA7.connA7_of' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ThinCapConnA7.connA7_of

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnA7.localConn_of' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ThinCapConnA7.localConn_of

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnA7.connA7' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ThinCapConnA7.connA7

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnA7.localConn' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ThinCapConnA7.localConn

/-- info: 'MathlibExtTest.Analysis.Scattering.ThinCapConnA7.bigL_e₀' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.Analysis.Scattering.ThinCapConnA7.bigL_e₀

/-- info: 'MathlibExtTest.Analysis.Scattering.ThinCapConnA7.bigL_e₁' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.Analysis.Scattering.ThinCapConnA7.bigL_e₁

/-- info: 'MathlibExtTest.Analysis.Scattering.ThinCapConnA7.bigA_not_comm' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.Analysis.Scattering.ThinCapConnA7.bigA_not_comm

/-- info: 'MathlibExtTest.Analysis.Scattering.ThinCapConnA7.bigA_large' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.Analysis.Scattering.ThinCapConnA7.bigA_large

/-- info: 'MathlibExtTest.Analysis.Scattering.ThinCapConnA7.connection_injective_G' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.Analysis.Scattering.ThinCapConnA7.connection_injective_G

/-- info: 'MathlibExtTest.Analysis.Scattering.ThinCapConnA7.local_connection_injective_G' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.Analysis.Scattering.ThinCapConnA7.local_connection_injective_G

/-- info: 'MathlibExtTest.Analysis.Scattering.ThinCapConnA7.transport_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExtTest.Analysis.Scattering.ThinCapConnA7.transport_zero

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnA7.isTransport_of_weight' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ThinCapConnA7.isTransport_of_weight

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnA7.exists_transport' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ThinCapConnA7.exists_transport

/-- info: 'MathlibExt.Analysis.Scattering.ThinCapConnA7.connShellXRayVanishes_iff_forall' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ThinCapConnA7.connShellXRayVanishes_iff_forall
