/-
Copyright (c) 2026 Antigravity / ChironTheCentaur.
Licensed under the Apache License, Version 2.0.
-/
module

public import MathlibExt.Probability.CorrelationInequalities.FKG
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.Simon
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Magnetization Upper Bound for Ising Dobrushin Interface Free Energy

For a ferromagnetic Ising model on a finite graph with edge set `E` (non-diagonal), coupling
`β ≥ 0`, nonnegative boundary field `h : V → ℝ` (`0 ≤ h x`), and a vertex bipartition `P : V → Prop`
separating `V` into two halves across an interface cut `S = {e ∈ E | e crosses P}`, define the
Dobrushin boundary field `h_±(x) = if P x then h x else -h x`.

This module proves unconditionally that the finite-volume interface free energy satisfies the
universal linear magnetization bound

```
  log Z(E, β, h) - log Z(E, β, h_±)
    ≤ 2 * β * ∑ e ∈ S, (⟨σ_{u(e)}⟩_{E,β,h} + ⟨σ_{v(e)}⟩_{E,β,h}).
```

## Proof idea (bypassing quadratic variance-ordering barriers)

Interpolate the seam coupling on `S` from `t = 0` to `t = β` while keeping bulk couplings at `β`,
defining `F(t) = log Z(E, J_t, h) - log Z(E, J_t, h_±)`.
1. At `t = 0`, flipping all spins on `{x | ¬ P x}` preserves every non-cut bond and maps `h_±`
   to `h`, so `F(0) = 0`.
2. For `t ∈ [0, β]`, `F'(t) = ∑_{e ∈ S} (⟨σ_e⟩_{J_t, h} - ⟨σ_e⟩_{J_t, h_±})`.
3. By Holley's inequality (`holley`) applied to the increasing function
   `f(σ) = σ_u + σ_v - σ_u σ_v = 1 - (1 - σ_u)(1 - σ_v)` under `h_± ≤ h`, together with
   `-h ≤ h_±` and global spin-flip symmetry, each seam edge satisfies
   `⟨σ_u σ_v⟩_{J_t, h} - ⟨σ_u σ_v⟩_{J_t, h_±} ≤ 2 (⟨σ_u⟩_{J_t, h} + ⟨σ_v⟩_{J_t, h})`.
4. By inhomogeneous GKS-II (`gks_second_J`), raising seam couplings from `t` to `β` increases
   every single-site magnetization `⟨σ_x⟩_{J_t, h} ≤ ⟨σ_x⟩_{E, β, h}`.
5. The Mean Value Theorem on `[0, β]` yields the finite-volume bound immediately.

## Application to 3D Ising critical surface tension

Because `Atlas/StatisticalMechanics/Code/FrontierB/CurrentContinuityCriticalAxisClosure.lean`
already proves `m(β_c(3)) = 0` (ADCS 2015) and `IsingCriticalBoundaryInfluence.lean` already bounds
interior seam-site `+` magnetizations by the vanishing centered-box extremal gap, this bound
directly forces the central interface free-energy density at `β_c(3)` to tend to `0`, bypassing
the unproved `OddPrismUnequalBridgeVarianceOrder` / quadratic `2 β m²` barrier and yielding
`τ(β_c(3)) = 0` (and hence `0 < τ(β) ↔ β_c(3) < β` for all `β > 0`).
-/

@[expose] public section

open scoped BigOperators symmDiff
open Finset Filter Topology

namespace StatMech
namespace Sharpness
namespace InterfaceFreeEnergyUpper

open Ising

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## A. Holley monotonicity in external field -/

omit [Fintype V] [DecidableEq V] in
lemma bond_le_inf_add_sup (a b : ConfigSpace V) (e : Sym2 V) :
    bond a e + bond b e ≤ bond (a ⊓ b) e + bond (a ⊔ b) e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    cases hax : a x <;> cases hbx : b x <;> cases hay : a y <;> cases hby : b y <;>
      simp [bond_mk, spin, Pi.inf_apply, Pi.sup_apply, hax, hbx, hay, hby] <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma field_spin_le_inf_add_sup (a b : ConfigSpace V) (x : V) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    h₁ * spin a x + h₂ * spin b x ≤ h₁ * spin (a ⊓ b) x + h₂ * spin (a ⊔ b) x := by
  cases hax : a x <;> cases hbx : b x <;>
    simp [spin, Pi.inf_apply, Pi.sup_apply, hax, hbx]
  linarith

omit [DecidableEq V] in
lemma wJ_holley_cond (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ x, h₁ x ≤ h₂ x) (a b : ConfigSpace V) :
    wJ E J h₁ a * wJ E J h₂ b ≤ wJ E J h₁ (a ⊓ b) * wJ E J h₂ (a ⊔ b) := by
  unfold wJ
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hedge :
      (∑ e ∈ E, J e * bond a e) + (∑ e ∈ E, J e * bond b e) ≤
        (∑ e ∈ E, J e * bond (a ⊓ b) e) + (∑ e ∈ E, J e * bond (a ⊔ b) e) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e he
    have hb := bond_le_inf_add_sup a b e
    have hmul := mul_le_mul_of_nonneg_left hb (hJ e he)
    linarith
  have hfield :
      (∑ x : V, h₁ x * spin a x) + (∑ x : V, h₂ x * spin b x) ≤
        (∑ x : V, h₁ x * spin (a ⊓ b) x) + (∑ x : V, h₂ x * spin (a ⊔ b) x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    exact field_spin_le_inf_add_sup a b x (hh x)
  linarith

/-- **Holley monotonicity in external field** for inhomogeneous ferromagnetic Ising weights:
if `J ≥ 0` on `E` and `h₁ ≤ h₂` pointwise, then `⟨f⟩_{E,J,h₁} ≤ ⟨f⟩_{E,J,h₂}` for every monotone
observable `f : ConfigSpace V → ℝ`. -/
theorem expJ_mono_field (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h₁ h₂ : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hh : ∀ x, h₁ x ≤ h₂ x)
    {f : ConfigSpace V → ℝ} (hf : Monotone f) :
    expJ E J h₁ f ≤ expJ E J h₂ f := by
  set μ₁ : ConfigSpace V → ℝ := fun ω => wJ E J h₁ ω / ZJ E J h₁
  set μ₂ : ConfigSpace V → ℝ := fun ω => wJ E J h₂ ω / ZJ E J h₂
  have hZ₁ : 0 < ZJ E J h₁ := ZJ_pos E J h₁
  have hZ₂ : 0 < ZJ E J h₂ := ZJ_pos E J h₂
  have hμ₁ : (0 : ConfigSpace V → ℝ) ≤ μ₁ := fun ω => div_nonneg (wJ_nonneg E J h₁ ω) hZ₁.le
  have hμ₂ : (0 : ConfigSpace V → ℝ) ≤ μ₂ := fun ω => div_nonneg (wJ_nonneg E J h₂ ω) hZ₂.le
  have hsum₁ : ∑ ω : ConfigSpace V, μ₁ ω = 1 := by
    simp only [μ₁, ← Finset.sum_div]
    exact div_self hZ₁.ne'
  have hsum₂ : ∑ ω : ConfigSpace V, μ₂ ω = 1 := by
    simp only [μ₂, ← Finset.sum_div]
    exact div_self hZ₂.ne'
  have hcond : ∀ a b, μ₁ a * μ₂ b ≤ μ₁ (a ⊓ b) * μ₂ (a ⊔ b) := by
    intro a b
    simp only [μ₁, μ₂, div_mul_div_comm]
    exact div_le_div_of_nonneg_right (wJ_holley_cond E J h₁ h₂ hJ hh a b) (mul_pos hZ₁ hZ₂).le
  set c : ℝ := f ⊥
  let g : ConfigSpace V → ℝ := fun ω => f ω - c
  have hg_mono : Monotone g := fun a b hab => sub_le_sub_right (hf hab) c
  have hg_nonneg : (0 : ConfigSpace V → ℝ) ≤ g := fun ω => sub_nonneg.mpr (hf bot_le)
  have hholley : ∑ ω, g ω * μ₁ ω ≤ ∑ ω, g ω * μ₂ ω :=
    holley μ₁ μ₂ g hg_nonneg hμ₁ hμ₂ hg_mono (hsum₁.trans hsum₂.symm) hcond
  have heq₁ : ∑ ω, g ω * μ₁ ω = expJ E J h₁ f - c := by
    have hpt : ∀ ω, g ω * μ₁ ω = (f ω * wJ E J h₁ ω) / ZJ E J h₁ - c * μ₁ ω := fun ω => by
      simp only [g, μ₁]; ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum₁, mul_one]
    rfl
  have heq₂ : ∑ ω, g ω * μ₂ ω = expJ E J h₂ f - c := by
    have hpt : ∀ ω, g ω * μ₂ ω = (f ω * wJ E J h₂ ω) / ZJ E J h₂ - c * μ₂ ω := fun ω => by
      simp only [g, μ₂]; ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum₂, mul_one]
    rfl
  rw [heq₁, heq₂] at hholley
  linarith

/-! ## B. Global spin-flip symmetry and the linear bond-gap bound -/

/-- Global spin flip `σ ↦ -σ` on `ConfigSpace V`. -/
def flipAll (s : ConfigSpace V) : ConfigSpace V := fun x => !s x

omit [Fintype V] [DecidableEq V] in
lemma flipAll_involutive : Function.Involutive (flipAll (V := V)) := by
  intro s; funext x; simp [flipAll]

omit [Fintype V] [DecidableEq V] in
@[simp] lemma spin_flipAll (s : ConfigSpace V) (x : V) :
    spin (flipAll s) x = -spin s x := by
  cases hx : s x <;> simp [flipAll, spin, hx]

omit [Fintype V] [DecidableEq V] in
@[simp] lemma bond_flipAll (s : ConfigSpace V) (e : Sym2 V) :
    bond (flipAll s) e = bond s e := by
  induction e using Sym2.inductionOn with
  | _ x y => simp only [bond_mk, spin_flipAll]; ring

omit [DecidableEq V] in
lemma wJ_neg_field_flipAll (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (s : ConfigSpace V) :
    wJ E J (fun x => -h x) (flipAll s) = wJ E J h s := by
  unfold wJ
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    rw [bond_flipAll]
  · apply Finset.sum_congr rfl
    intro x _
    rw [spin_flipAll]
    ring

lemma ZJ_neg_field (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) :
    ZJ E J (fun x => -h x) = ZJ E J h := by
  unfold ZJ
  rw [← Equiv.sum_comp (flipAll_involutive (V := V)).toPerm]
  apply Finset.sum_congr rfl
  intro s _
  exact wJ_neg_field_flipAll E J h s

lemma expJ_spin_neg_field (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ) (x : V) :
    expJ E J (fun y => -h y) (fun s => spin s x) = -expJ E J h (fun s => spin s x) := by
  unfold expJ
  rw [ZJ_neg_field]
  rw [← Equiv.sum_comp (flipAll_involutive (V := V)).toPerm]
  have hnum :
      (∑ s : ConfigSpace V, spin (flipAll s) x * wJ E J (fun y => -h y) (flipAll s)) =
        -(∑ s : ConfigSpace V, spin s x * wJ E J h s) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [spin_flipAll, wJ_neg_field_flipAll]
    ring
  simp only [Function.Involutive.coe_toPerm]
  rw [hnum, neg_div]

omit [Fintype V] [DecidableEq V] in
/-- The observable `σ ↦ σ_u + σ_v - σ_u σ_v = 1 - (1 - σ_u)(1 - σ_v)` is monotone increasing on
`ConfigSpace V`. -/
lemma monotone_spin_add_sub_bond (u v : V) :
    Monotone (fun s : ConfigSpace V => spin s u + spin s v - bond s s(u, v)) := by
  intro a b hab
  have hu : a u = true → b u = true := Bool.le_iff_imp.mp (hab u)
  have hv : a v = true → b v = true := Bool.le_iff_imp.mp (hab v)
  cases ha_u : a u <;> cases hb_u : b u <;> cases ha_v : a v <;> cases hb_v : b v <;>
    simp_all [bond_mk, spin] <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma monotone_spin (x : V) : Monotone (fun s : ConfigSpace V => spin s x) := by
  intro a b hab
  have hx : a x = true → b x = true := Bool.le_iff_imp.mp (hab x)
  cases ha : a x <;> cases hb : b x <;> simp_all [spin]

lemma expJ_add (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (f g : ConfigSpace V → ℝ) :
    expJ E J h (fun s => f s + g s) = expJ E J h f + expJ E J h g := by
  unfold expJ
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

lemma expJ_sub (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (f g : ConfigSpace V → ℝ) :
    expJ E J h (fun s => f s - g s) = expJ E J h f - expJ E J h g := by
  unfold expJ
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- **Linear bond-gap bound via Holley FKG.** If `J ≥ 0` on `E` and `-h₂ ≤ h₁ ≤ h₂` pointwise,
then for every pair of vertices `u, v`:
`⟨σ_u σ_v⟩_{h₂} - ⟨σ_u σ_v⟩_{h₁} ≤ 2 ⟨σ_u⟩_{h₂} + 2 ⟨σ_v⟩_{h₂}`. -/
theorem expJ_bond_sub_le_two_mul_spin_add (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (h₁ h₂ : V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (hlo : ∀ x, -h₂ x ≤ h₁ x) (hhi : ∀ x, h₁ x ≤ h₂ x) (u v : V) :
    expJ E J h₂ (fun s => bond s s(u, v)) - expJ E J h₁ (fun s => bond s s(u, v)) ≤
      2 * expJ E J h₂ (fun s => spin s u) + 2 * expJ E J h₂ (fun s => spin s v) := by
  have h1 := expJ_mono_field E J h₁ h₂ hJ hhi (monotone_spin_add_sub_bond u v)
  rw [expJ_sub, expJ_add, expJ_sub, expJ_add] at h1
  have hu := expJ_mono_field E J (fun x => -h₂ x) h₁ hJ hlo (monotone_spin u)
  have hv := expJ_mono_field E J (fun x => -h₂ x) h₁ hJ hlo (monotone_spin v)
  rw [expJ_spin_neg_field] at hu hv
  linarith

/-- Endpoint spin sum `⟨σ_u⟩ + ⟨σ_v⟩` of an unordered edge `e = s(u, v)`. -/
noncomputable def edgeEndpointSpinSum (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => expJ E J h (fun s => spin s u) + expJ E J h (fun s => spin s v),
    fun _ _ => add_comm _ _⟩ e

@[simp] lemma edgeEndpointSpinSum_mk (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (h : V → ℝ)
    (u v : V) :
    edgeEndpointSpinSum E J h s(u, v) =
      expJ E J h (fun s => spin s u) + expJ E J h (fun s => spin s v) := rfl

lemma expJ_bond_sub_le_two_mul_edgeEndpointSpinSum (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (h₁ h₂ : V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (hlo : ∀ x, -h₂ x ≤ h₁ x) (hhi : ∀ x, h₁ x ≤ h₂ x) (e : Sym2 V) :
    expJ E J h₂ (fun s => bond s e) - expJ E J h₁ (fun s => bond s e) ≤
      2 * edgeEndpointSpinSum E J h₂ e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [edgeEndpointSpinSum_mk]
    linarith [expJ_bond_sub_le_two_mul_spin_add E J h₁ h₂ hJ hlo hhi u v]

/-! ## C. Continuous coupling monotonicity via GKS-II -/

/-- Raising the coupling on a single non-diagonal edge `e₀ ∈ E` by `δ ≥ 0` increases every spin
product correlation `⟨σ_A⟩` when `J ≥ 0` on `E` and `hf ≥ 0`. -/
lemma expJ_mono_coupling_single (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hf : V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (hhf : ∀ x, 0 ≤ hf x)
    {e₀ : Sym2 V} (he₀ : e₀ ∈ E) (hdiag : ¬ e₀.IsDiag) {δ : ℝ} (hδ : 0 ≤ δ)
    (A : Finset V) :
    expJ E J hf (spinProd A) ≤ expJ E (Function.update J e₀ (J e₀ + δ)) hf (spinProd A) := by
  obtain ⟨x, y, hxy, rfl⟩ := exists_pair_of_not_isDiag hdiag
  set J' : Sym2 V → ℝ := Function.update J s(x, y) (J s(x, y) + δ)
  have hw_rel : ∀ s : ConfigSpace V,
      wJ E J' hf s = Real.exp (δ * bond s s(x, y)) * wJ E J hf s := by
    intro s
    unfold wJ
    rw [← Real.exp_add]
    congr 1
    have hsum :
        (∑ e ∈ E, J' e * bond s e) = (∑ e ∈ E, J e * bond s e) + δ * bond s s(x, y) := by
      have h1 := Finset.add_sum_erase E (fun e => J' e * bond s e) he₀
      have h2 := Finset.add_sum_erase E (fun e => J e * bond s e) he₀
      have herase :
          ∑ e ∈ E.erase s(x, y), J' e * bond s e = ∑ e ∈ E.erase s(x, y), J e * bond s e := by
        apply Finset.sum_congr rfl
        intro e he
        have hne : e ≠ s(x, y) := Finset.ne_of_mem_erase he
        simp [J', Function.update_of_ne hne]
      rw [← h1, ← h2, herase]
      simp [J']
      ring
    linarith
  set c : ℝ := Real.cosh δ
  set sh : ℝ := Real.sinh δ
  set Z₀ : ℝ := ∑ s, wJ E J hf s
  set Z₁ : ℝ := ∑ s, spinProd {x, y} s * wJ E J hf s
  set N₀ : ℝ := ∑ s, spinProd A s * wJ E J hf s
  set N₁ : ℝ := ∑ s, spinProd (A ∆ {x, y}) s * wJ E J hf s
  have hZ₀pos : 0 < Z₀ := ZJ_pos E J hf
  have hZb : ZJ E J' hf = c * Z₀ + sh * Z₁ := by
    unfold ZJ
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [hw_rel s, exp_mul_pm δ (bond s s(x, y)) (bond_eq_pm s s(x, y)),
      bond_eq_spinProd_pair s hxy]
    ring
  have hNb : (∑ s, spinProd A s * wJ E J' hf s) = c * N₀ + sh * N₁ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [hw_rel s, exp_mul_pm δ (bond s s(x, y)) (bond_eq_pm s s(x, y)),
      bond_eq_spinProd_pair s hxy, ← spinProd_mul_self A {x, y}]
    ring
  have hZbpos : 0 < ZJ E J' hf := ZJ_pos E J' hf
  have hgks : N₀ * Z₁ ≤ N₁ * Z₀ := unnorm_gks2_J E J hf hJ hhf A {x, y}
  have hshnn : 0 ≤ sh := Real.sinh_nonneg_iff.mpr hδ
  rw [expJ, expJ, hNb]
  change N₀ / Z₀ ≤ (c * N₀ + sh * N₁) / ZJ E J' hf
  rw [div_le_div_iff₀ hZ₀pos hZbpos, hZb]
  nlinarith [mul_nonneg hshnn (sub_nonneg.mpr hgks)]

/-- **Continuous coupling monotonicity (GKS-II).** On any finite non-diagonal edge set `E`, if
`0 ≤ J₁ e ≤ J₂ e` for all `e ∈ E` and `0 ≤ hf x` for all `x`, then
`⟨σ_A⟩_{E, J₁, hf} ≤ ⟨σ_A⟩_{E, J₂, hf}`. -/
theorem expJ_mono_coupling (E : Finset (Sym2 V)) (J₁ J₂ : Sym2 V → ℝ) (hf : V → ℝ)
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hJ₁ : ∀ e ∈ E, 0 ≤ J₁ e) (hJle : ∀ e ∈ E, J₁ e ≤ J₂ e) (hhf : ∀ x, 0 ≤ hf x)
    (A : Finset V) :
    expJ E J₁ hf (spinProd A) ≤ expJ E J₂ hf (spinProd A) := by
  have haux : ∀ (D : Finset (Sym2 V)), D ⊆ E →
      ∀ (K : Sym2 V → ℝ), (∀ e ∈ E, 0 ≤ K e) → (∀ e ∈ E, K e ≤ J₂ e) →
      (∀ e ∈ E, e ∉ D → K e = J₂ e) →
      expJ E K hf (spinProd A) ≤ expJ E J₂ hf (spinProd A) := by
    intro D
    induction D using Finset.induction with
    | empty =>
      intro _ K _ _ hEq
      have hw : ∀ s, wJ E K hf s = wJ E J₂ hf s := by
        intro s; unfold wJ; congr 1; congr 1
        apply Finset.sum_congr rfl
        intro e he; rw [hEq e he (Finset.notMem_empty e)]
      have hZ : ZJ E K hf = ZJ E J₂ hf := by
        unfold ZJ; apply Finset.sum_congr rfl; intro s _; exact hw s
      unfold expJ; rw [hZ]
      apply le_of_eq; congr 1; apply Finset.sum_congr rfl; intro s _; rw [hw s]
    | @insert e₀ D he₀ IH =>
      intro hDE K hK0 hKle hEq
      have he₀E : e₀ ∈ E := hDE (Finset.mem_insert_self e₀ D)
      have hDE' : D ⊆ E := Finset.Subset.trans (Finset.subset_insert e₀ D) hDE
      set δ : ℝ := J₂ e₀ - K e₀
      have hδ : 0 ≤ δ := sub_nonneg.mpr (hKle e₀ he₀E)
      set K' : Sym2 V → ℝ := Function.update K e₀ (K e₀ + δ)
      have hstep : expJ E K hf (spinProd A) ≤ expJ E K' hf (spinProd A) :=
        expJ_mono_coupling_single E K hf hK0 hhf he₀E (hdiag e₀ he₀E) hδ A
      have hK'0 : ∀ e ∈ E, 0 ≤ K' e := by
        intro e he
        by_cases h : e = e₀
        · subst h
          simp only [K', Function.update_self, δ, add_sub_cancel]
          linarith [hK0 e he, hKle e he]
        · simp only [K', Function.update_of_ne h]; exact hK0 e he
      have hK'le : ∀ e ∈ E, K' e ≤ J₂ e := by
        intro e he
        by_cases h : e = e₀
        · subst h; simp [K', δ]
        · simp only [K', Function.update_of_ne h]; exact hKle e he
      have hK'Eq : ∀ e ∈ E, e ∉ D → K' e = J₂ e := by
        intro e he heD
        by_cases h : e = e₀
        · subst h; simp [K', δ]
        · simp only [K', Function.update_of_ne h]
          exact hEq e he (by simp [h, heD])
      exact hstep.trans (IH hDE' K' hK'0 hK'le hK'Eq)
  exact haux E Subset.rfl J₁ hJ₁ hJle (fun _ he hnot => (hnot he).elim)

theorem expJ_spin_mono_coupling (E : Finset (Sym2 V)) (J₁ J₂ : Sym2 V → ℝ) (hf : V → ℝ)
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hJ₁ : ∀ e ∈ E, 0 ≤ J₁ e) (hJle : ∀ e ∈ E, J₁ e ≤ J₂ e) (hhf : ∀ x, 0 ≤ hf x)
    (x : V) :
    expJ E J₁ hf (fun s => spin s x) ≤ expJ E J₂ hf (fun s => spin s x) := by
  have h := expJ_mono_coupling E J₁ J₂ hf hdiag hJ₁ hJle hhf {x}
  have heq : spinProd ({x} : Finset V) = fun s : ConfigSpace V => spin s x := by
    funext s
    simp [spinProd]
  rwa [heq] at h

theorem edgeEndpointSpinSum_mono_coupling (E : Finset (Sym2 V)) (J₁ J₂ : Sym2 V → ℝ) (hf : V → ℝ)
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hJ₁ : ∀ e ∈ E, 0 ≤ J₁ e) (hJle : ∀ e ∈ E, J₁ e ≤ J₂ e) (hhf : ∀ x, 0 ≤ hf x)
    (e : Sym2 V) :
    edgeEndpointSpinSum E J₁ hf e ≤ edgeEndpointSpinSum E J₂ hf e := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [edgeEndpointSpinSum_mk, edgeEndpointSpinSum_mk]
    exact add_le_add
      (expJ_spin_mono_coupling E J₁ J₂ hf hdiag hJ₁ hJle hhf u)
      (expJ_spin_mono_coupling E J₁ J₂ hf hdiag hJ₁ hJle hhf v)

/-! ## D. Universal finite-volume Dobrushin interface free-energy upper bound -/

/-- Whether an unordered edge `e = s(x, y)` crosses the bipartition `P : V → Prop`. -/
def isCutEdge (P : V → Prop) [DecidablePred P] (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun x y => decide (P x ≠ P y), fun x y => by simp [iff_comm]⟩ e

/-- The interface cut of `E` across the bipartition `P`. -/
def cutEdges (E : Finset (Sym2 V)) (P : V → Prop) [DecidablePred P] : Finset (Sym2 V) :=
  E.filter (fun e => isCutEdge P e)

/-- The Dobrushin `±` boundary field: `+h x` on `P`, `-h x` on `¬ P`. -/
def dobrushinField (P : V → Prop) [DecidablePred P] (h : V → ℝ) (x : V) : ℝ :=
  if P x then h x else -h x

/-- Interpolated coupling equal to `t` on the cut `S` and `β` off `S`. -/
def cutCoupling (S : Finset (Sym2 V)) (β t : ℝ) (e : Sym2 V) : ℝ :=
  if e ∈ S then t else β

/-- Half-flip involution flipping spins on `{x | ¬ P x}` while fixing `{x | P x}`. -/
def flipOffP (P : V → Prop) [DecidablePred P] (s : ConfigSpace V) : ConfigSpace V :=
  fun x => if P x then s x else !s x

omit [Fintype V] [DecidableEq V] in
lemma flipOffP_involutive (P : V → Prop) [DecidablePred P] :
    Function.Involutive (flipOffP P) := by
  intro s; funext x; by_cases hx : P x <;> simp [flipOffP, hx]

omit [Fintype V] [DecidableEq V] in
lemma spin_flipOffP (P : V → Prop) [DecidablePred P] (s : ConfigSpace V) (x : V) :
    spin (flipOffP P s) x = if P x then spin s x else -spin s x := by
  by_cases hx : P x
  · simp [flipOffP, spin, hx]
  · simp only [flipOffP, hx, ↓reduceIte, spin]
    cases s x <;> simp

omit [Fintype V] [DecidableEq V] in
lemma bond_flipOffP_of_not_cut (P : V → Prop) [DecidablePred P] (s : ConfigSpace V)
    {e : Sym2 V} (hnot : isCutEdge P e = false) :
    bond (flipOffP P s) e = bond s e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [isCutEdge, Sym2.lift_mk, decide_eq_false_iff_not, not_not] at hnot
    simp only [bond_mk, spin_flipOffP]
    by_cases hx : P x
    · have hy : P y := hnot ▸ hx
      simp [hx, hy]
    · have hy : ¬ P y := fun h => hx (hnot.symm ▸ h)
      simp [hx, hy]

/-- At zero seam coupling (`t = 0`), the plus and Dobrushin partition functions coincide. -/
lemma ZJ_cutCoupling_zero_dobrushin (E : Finset (Sym2 V)) (P : V → Prop) [DecidablePred P]
    (β : ℝ) (h : V → ℝ) :
    ZJ E (cutCoupling (cutEdges E P) β 0) (dobrushinField P h) =
      ZJ E (cutCoupling (cutEdges E P) β 0) h := by
  unfold ZJ
  rw [← Equiv.sum_comp (flipOffP_involutive P).toPerm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Function.Involutive.coe_toPerm]
  unfold wJ
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro e he
    by_cases hcut : e ∈ cutEdges E P
    · simp [cutCoupling, hcut]
    · have hnot : isCutEdge P e = false := by
        simp only [cutEdges, Finset.mem_filter, he, true_and, Bool.not_eq_true] at hcut
        exact hcut
      simp [cutCoupling, hcut, bond_flipOffP_of_not_cut P s hnot]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : P x <;> simp [dobrushinField, spin_flipOffP, hx]

lemma hasDerivAt_wJ_cutCoupling (E S : Finset (Sym2 V)) (hSE : S ⊆ E) (β : ℝ) (h : V → ℝ)
    (s : ConfigSpace V) (t : ℝ) :
    HasDerivAt (fun r => wJ E (cutCoupling S β r) h s)
      ((∑ e ∈ S, bond s e) * wJ E (cutCoupling S β t) h s) t := by
  have hexp :
      HasDerivAt (fun r => (∑ e ∈ E, cutCoupling S β r e * bond s e) + ∑ x, h x * spin s x)
        (∑ e ∈ S, bond s e) t := by
    have hsum :
        HasDerivAt (fun r => ∑ e ∈ E, cutCoupling S β r e * bond s e)
          (∑ e ∈ E, if e ∈ S then bond s e else 0) t := by
      apply HasDerivAt.fun_sum
      intro e _
      by_cases he : e ∈ S
      · simp only [cutCoupling, he, ↓reduceIte]
        simpa using (hasDerivAt_id t).mul_const (bond s e)
      · simp only [cutCoupling, he, ↓reduceIte]
        exact hasDerivAt_const t (β * bond s e)
    have hfilt : (∑ e ∈ E, if e ∈ S then bond s e else 0) = ∑ e ∈ S, bond s e := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSE]
    rw [hfilt] at hsum
    simpa using hsum.add_const (∑ x, h x * spin s x)
  simpa [wJ, mul_comm] using hexp.exp

lemma hasDerivAt_log_ZJ_cutCoupling (E S : Finset (Sym2 V)) (hSE : S ⊆ E) (β : ℝ) (h : V → ℝ)
    (t : ℝ) :
    HasDerivAt (fun r => Real.log (ZJ E (cutCoupling S β r) h))
      (∑ e ∈ S, expJ E (cutCoupling S β t) h (fun s => bond s e)) t := by
  have hZderiv :
      HasDerivAt (fun r => ZJ E (cutCoupling S β r) h)
        (∑ s : ConfigSpace V, (∑ e ∈ S, bond s e) * wJ E (cutCoupling S β t) h s) t := by
    unfold ZJ
    apply HasDerivAt.fun_sum
    intro s _
    exact hasDerivAt_wJ_cutCoupling E S hSE β h s t
  have hlog := hZderiv.log (ZJ_pos E (cutCoupling S β t) h).ne'
  convert hlog using 1
  unfold expJ
  rw [← Finset.sum_div]
  congr 1
  calc
    (∑ e ∈ S, ∑ s : ConfigSpace V, bond s e * wJ E (cutCoupling S β t) h s)
        = ∑ s : ConfigSpace V, ∑ e ∈ S, bond s e * wJ E (cutCoupling S β t) h s :=
          Finset.sum_comm
    _ = ∑ s : ConfigSpace V, (∑ e ∈ S, bond s e) * wJ E (cutCoupling S β t) h s := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.sum_mul]

/-- **Universal Finite-Volume Linear Magnetization Bound for Ising Dobrushin Interface Free
Energy.** On any finite graph with non-diagonal edge set `E`, bipartition `P`, interface cut
`S = cutEdges E P`, coupling `β ≥ 0`, and nonnegative boundary field `h ≥ 0`:
```
  log Z(E, β, h) - log Z(E, β, h_±)
    ≤ 2 * β * ∑ e ∈ S, (⟨σ_{u(e)}⟩_{E,β,h} + ⟨σ_{v(e)}⟩_{E,β,h}).
```
-/
theorem ising_dobrushin_interface_free_energy_le_linear_magnetization
    (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (P : V → Prop) [DecidablePred P]
    {β : ℝ} (hβ : 0 ≤ β) (h : V → ℝ) (hh : ∀ x, 0 ≤ h x) :
    Real.log (ZJ E (fun _ => β) h) - Real.log (ZJ E (fun _ => β) (dobrushinField P h)) ≤
      2 * β * ∑ e ∈ cutEdges E P, edgeEndpointSpinSum E (fun _ => β) h e := by
  set S := cutEdges E P
  have hSE : S ⊆ E := Finset.filter_subset _ E
  let F : ℝ → ℝ := fun t =>
    Real.log (ZJ E (cutCoupling S β t) h) -
      Real.log (ZJ E (cutCoupling S β t) (dobrushinField P h))
  have hF0 : F 0 = 0 := by
    simp only [F, S, ZJ_cutCoupling_zero_dobrushin, sub_self]
  have hFβ : F β =
      Real.log (ZJ E (fun _ => β) h) - Real.log (ZJ E (fun _ => β) (dobrushinField P h)) := by
    have hconst : cutCoupling S β β = fun _ => β := by
      funext e; simp [cutCoupling]
    simp [F, hconst]
  rw [← hFβ]
  rcases hβ.eq_or_lt with rfl | hβpos
  · simp [hF0]
  have hFderiv : ∀ t, HasDerivAt F
      (∑ e ∈ S, (expJ E (cutCoupling S β t) h (fun s => bond s e) -
        expJ E (cutCoupling S β t) (dobrushinField P h) (fun s => bond s e))) t := by
    intro t
    have h1 := hasDerivAt_log_ZJ_cutCoupling E S hSE β h t
    have h2 := hasDerivAt_log_ZJ_cutCoupling E S hSE β (dobrushinField P h) t
    simpa only [Finset.sum_sub_distrib] using h1.fun_sub h2
  have hdiff : Differentiable ℝ F := fun t => (hFderiv t).differentiableAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_deriv_eq_slope F hβpos hdiff.continuous.continuousOn hdiff.differentiableOn
  have hc0 : 0 ≤ c := hc.1.le
  have hcβ : c ≤ β := hc.2.le
  have hJ0 : ∀ e ∈ E, 0 ≤ cutCoupling S β c e := by
    intro e _
    by_cases he : e ∈ S <;> simp [cutCoupling, he, hc0, hβ]
  have hJle : ∀ e ∈ E, cutCoupling S β c e ≤ β := by
    intro e _
    by_cases he : e ∈ S <;> simp [cutCoupling, he, hcβ]
  have hlo : ∀ x, -h x ≤ dobrushinField P h x := by
    intro x
    by_cases hx : P x
    · simp only [dobrushinField, hx, ↓reduceIte]; linarith [hh x]
    · simp [dobrushinField, hx]
  have hhi : ∀ x, dobrushinField P h x ≤ h x := by
    intro x
    by_cases hx : P x
    · simp [dobrushinField, hx]
    · simp only [dobrushinField, hx, ↓reduceIte]; linarith [hh x]
  have hderiv_le :
      deriv F c ≤ 2 * ∑ e ∈ S, edgeEndpointSpinSum E (fun _ => β) h e := by
    rw [(hFderiv c).deriv, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    have hfkg := expJ_bond_sub_le_two_mul_edgeEndpointSpinSum E (cutCoupling S β c)
      (dobrushinField P h) h hJ0 hlo hhi e
    have hgks := edgeEndpointSpinSum_mono_coupling E (cutCoupling S β c) (fun _ => β) h
      hdiag hJ0 hJle hh e
    linarith
  have hmul := mul_le_mul_of_nonneg_right hderiv_le hβpos.le
  rw [hslope, hF0, sub_zero, sub_zero, div_mul_cancel₀ _ hβpos.ne'] at hmul
  linarith

/-! ## E. Thermodynamic critical surface-tension vanishing corollary -/

/-- **Thermodynamic Critical Surface-Tension Vanishing Corollary.** If a sequence of finite
Ising boxes with interface cuts `S n` (nonempty, `area n = (S n).card`) has interface free-energy
density converging to `τ ≥ 0` and average `+` boundary magnetization along the seam vanishing
as `n → ∞` (which holds at `β_c(3)` by ADCS 2015 `m(β_c(3)) = 0`), then `τ = 0`. -/
theorem surface_tension_eq_zero_of_seam_magnetization_tendsto_zero
    {Vfam : ℕ → Type*} [∀ n, Fintype (Vfam n)] [∀ n, DecidableEq (Vfam n)]
    (E : ∀ n, Finset (Sym2 (Vfam n))) (hdiag : ∀ n, ∀ e ∈ E n, ¬ e.IsDiag)
    (P : ∀ n, Vfam n → Prop) [∀ n, DecidablePred (P n)]
    (β : ℝ) (hβ : 0 ≤ β)
    (h : ∀ n, Vfam n → ℝ) (hh : ∀ n x, 0 ≤ h n x)
    (hnonempty : ∀ᶠ n in atTop, 0 < (cutEdges (E n) (P n)).card)
    (τ : ℝ) (hτ_nonneg : 0 ≤ τ)
    (hlim : Tendsto (fun n =>
        (Real.log (ZJ (E n) (fun _ => β) (h n)) -
          Real.log (ZJ (E n) (fun _ => β) (dobrushinField (P n) (h n)))) /
          ((cutEdges (E n) (P n)).card : ℝ)) atTop (nhds τ))
    (hmag : Tendsto (fun n =>
        (∑ e ∈ cutEdges (E n) (P n), edgeEndpointSpinSum (E n) (fun _ => β) (h n) e) /
          ((cutEdges (E n) (P n)).card : ℝ)) atTop (nhds 0)) :
    τ = 0 := by
  have hrhs : Tendsto (fun n =>
      2 * β * ((∑ e ∈ cutEdges (E n) (P n), edgeEndpointSpinSum (E n) (fun _ => β) (h n) e) /
        ((cutEdges (E n) (P n)).card : ℝ))) atTop (nhds 0) := by
    simpa [mul_zero] using hmag.const_mul (2 * β)
  have hle : τ ≤ 0 := by
    apply le_of_tendsto_of_tendsto hlim hrhs
    filter_upwards [hnonempty] with n hn
    have hcard : (0 : ℝ) < ((cutEdges (E n) (P n)).card : ℝ) := by exact_mod_cast hn
    have hbound := ising_dobrushin_interface_free_energy_le_linear_magnetization
      (E n) (hdiag n) (P n) hβ (h n) (hh n)
    have hdiv := div_le_div_of_nonneg_right hbound hcard.le
    simpa only [mul_div_assoc] using hdiv
  exact le_antisymm hle hτ_nonneg

end InterfaceFreeEnergyUpper
end Sharpness
end StatMech
