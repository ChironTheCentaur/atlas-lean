/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D

/-!
# Layered 3D Calderón uniqueness with unknown layer positions (`AH68U`)

`AH68` (`LInfLayeredCalderonAndRunge3D`) recovers the values of a piecewise constant isotropic
conductivity on nested concentric cubes whose sizes are known in advance and shared by the two
conductivities being compared. Here the number of layers and the sizes of the cubes are unknown and
may differ between the two conductivities.

## Main results

* `unknown_interface_nested_cube_calderon_3D_H1`: let `γ₁ = nestedCubeCond n a ℓ` and
  `γ₂ = nestedCubeCond m b ℓ'` be piecewise constant on nested concentric cubes
  `Q_L = Q_{ℓ 0} ⊃ ⋯ ⊃ Q_{ℓ n}` and `Q_L = Q_{ℓ' 0} ⊃ ⋯ ⊃ Q_{ℓ' m}`, with arbitrary values in
  `[c_min, C_max]` and arbitrary, unrelated numbers and sizes of layers. If their weak `H¹(Q_L)`
  Dirichlet-to-Neumann forms agree, then `γ₁ = γ₂` almost everywhere on `Q_L`. If moreover both
  are in reduced form (adjacent values differ, `IsReducedLayering`), then `n = m`, every value
  `a k = b k` and every cube size `ℓ k = ℓ' k` agree.
* `invisible_interface_witness`: the reduced-form hypothesis cannot be dropped from the second
  statement. Two layers with equal values give the same conductivity whatever the interface size.
* `interface_size_detected_witness`: two-layer conductivities with values `1, 2` and interfaces
  at different sizes have different Dirichlet-to-Neumann forms.

## Method

Strong induction on the total number of interfaces. Boundary determination
(`linf_local_bdry_value_determination_3D_H1`) gives `a 0 = b 0`. The outermost interface of either
conductivity, say at `ℓ' 1`, bounds a shell on which both are this same constant, so the peeling
step `peel_unknown_shell_3D_H1` transfers equality of the forms to `Q_{ℓ' 1}`. There `γ₂` has one
interface fewer, and `γ₁` has one fewer when `ℓ 1 = ℓ' 1` and is otherwise unchanged. In reduced
form the second case is impossible: induction gives `a 0 = b 1`, contradicting `b 0 ≠ b 1`.

## Attribution and scope

Layer stripping for piecewise constant conductivities goes back to Druskin (1982) and Kohn–Vogelius
(1984, 1985); uniqueness of unknown interfaces for piecewise constant conductivities on known
partitions and for nested inclusions is in Alessandrini–Vessella (2005) and its references. This
file adds no new analysis to `AH68`: it is the induction that removes the known-sizes hypothesis.

Scope: the cubes are concentric and axis-parallel, centred at the origin, and the outer cube `Q_L`
is the measurement domain; the layers are isotropic constants. Unknown centres, non-cubical
interfaces, anisotropic layers and general bounded measurable conductivities are not covered.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.UnknownInterfaceLayeredCalderon3D

open MeasureTheory Filter Topology Real Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.LInfLayeredCalderonAndRunge3D

/-! ## Nested cube data -/

section Data

/-- Admissible data for `nestedCubeCond n a ℓ` on the measurement cube `Q_L`: the outer cube is
`Q_L`, the sides decrease strictly and stay positive, and the values lie in `[c_min, C_max]`. -/
structure IsNestedCubeData (L c_min C_max : ℝ) (n : ℕ) (a ℓ : ℕ → ℝ) : Prop where
  side_zero : ℓ 0 = L
  pos : ∀ k ≤ n, 0 < ℓ k
  dec : ∀ k < n, ℓ (k + 1) < ℓ k
  bounds : ∀ k ≤ n, c_min ≤ a k ∧ a k ≤ C_max

/-- The layering is **reduced** if adjacent layers carry different values, so that every interface
is a genuine jump of the conductivity. -/
def IsReducedLayering (n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ k < n, a k ≠ a (k + 1)

theorem IsReducedLayering.shift {n : ℕ} {a : ℕ → ℝ} (h : IsReducedLayering (n + 1) a) :
    IsReducedLayering n fun k => a (k + 1) :=
  fun k hk => h (k + 1) (by omega)

/-- Removing the outermost layer. -/
theorem IsNestedCubeData.shift {L c_min C_max : ℝ} {n : ℕ} {a ℓ : ℕ → ℝ}
    (hd : IsNestedCubeData L c_min C_max (n + 1) a ℓ) :
    IsNestedCubeData (ℓ 1) c_min C_max n (fun k => a (k + 1)) fun k => ℓ (k + 1) where
  side_zero := rfl
  pos k hk := hd.pos (k + 1) (by omega)
  dec k hk := hd.dec (k + 1) (by omega)
  bounds k hk := hd.bounds (k + 1) (by omega)

theorem IsNestedCubeData.elliptic {L c_min C_max : ℝ} {n : ℕ} {a ℓ : ℕ → ℝ}
    (hd : IsNestedCubeData L c_min C_max n a ℓ) (L' : ℝ) :
    IsMeasurableAnisoElliptic L' c_min C_max (isoMat3 (nestedCubeCond n a ℓ)) :=
  isMeasurableAnisoElliptic_nestedCubeCond hd.bounds

theorem measurable_nestedCubeCond (n : ℕ) (a ℓ : ℕ → ℝ) : Measurable (nestedCubeCond n a ℓ) :=
  measurable_layeredCond measurable_const

theorem nestedCubeCond_bounds {n : ℕ} {a ℓ : ℕ → ℝ} {c_min C_max : ℝ}
    (ha : ∀ k ≤ n, c_min ≤ a k ∧ a k ≤ C_max) (x : R3) :
    c_min ≤ nestedCubeCond n a ℓ x ∧ nestedCubeCond n a ℓ x ≤ C_max :=
  layeredCond_bounds (fun k hk => ha k hk.le) (fun _ => ha n le_rfl) x

/-- `nestedCubeCond` does not depend on the outer side `ℓ 0`. -/
theorem nestedCubeCond_congr_side {n : ℕ} {a ℓ ℓ' : ℕ → ℝ} (h : ∀ k, 1 ≤ k → ℓ k = ℓ' k) :
    nestedCubeCond n a ℓ = nestedCubeCond n a ℓ' := by
  unfold nestedCubeCond
  cases n with
  | zero => rfl
  | succ n =>
    have h' : (fun k => ℓ (k + 1)) = fun k => ℓ' (k + 1) := funext fun k => h _ (by omega)
    simp only [layeredCond, h']
    rw [h 1 le_rfl]

theorem nestedCubeCond_zero (a ℓ : ℕ → ℝ) (x : R3) : nestedCubeCond 0 a ℓ x = a 0 := rfl

theorem nestedCubeCond_succ_of_mem {n : ℕ} {a ℓ : ℕ → ℝ} {x : R3} (hx : x ∈ boxSetND b3 (ℓ 1)) :
    nestedCubeCond (n + 1) a ℓ x =
      nestedCubeCond n (fun k => a (k + 1)) (fun k => ℓ (k + 1)) x :=
  layeredCond_succ_of_mem hx

/-- Outside the first interface the conductivity is its outer value. -/
theorem nestedCubeCond_eq_of_notMem {n : ℕ} {a ℓ : ℕ → ℝ} {L₂ : ℝ} (h : n = 0 ∨ ℓ 1 ≤ L₂)
    {x : R3} (hx : x ∉ boxSetND b3 L₂) : nestedCubeCond n a ℓ x = a 0 := by
  rcases n with _ | n
  · rfl
  · rcases h with h | h
    · omega
    · exact layeredCond_succ_of_notMem fun hx' => hx (boxSetND_mono h hx')

/-- Points close to the centre of the bottom face of `Q_L` lie outside every smaller cube. -/
theorem notMem_box_of_near {L L₂ : ℝ} {x : R3}
    (hx : ‖x - pt3 (0 : R2) (-L / 2)‖ < (L - L₂) / 2) : x ∉ boxSetND b3 L₂ := by
  intro hxb
  have h1 := (mem_boxSetND_b3.1 hxb 2).1
  have h2 := (PiLp.norm_apply_le (x - pt3 (0 : R2) (-L / 2)) 2).trans_lt hx
  rw [PiLp.sub_apply, pt3_apply_2, Real.norm_eq_abs] at h2
  linarith [(abs_lt.mp h2).2]

theorem nestedCubeCond_near_bdry {L c_min C_max : ℝ} {n : ℕ} {a ℓ : ℕ → ℝ}
    (hd : IsNestedCubeData L c_min C_max n a ℓ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : R3, ‖x - pt3 (0 : R2) (-L / 2)‖ < δ → nestedCubeCond n a ℓ x = a 0 := by
  rcases n with _ | n
  · exact ⟨1, one_pos, fun x _ => rfl⟩
  · have h := hd.dec 0 (by omega)
    rw [hd.side_zero] at h
    exact ⟨(L - ℓ 1) / 2, by linarith,
      fun x hx => nestedCubeCond_eq_of_notMem (Or.inr le_rfl) (notMem_box_of_near hx)⟩

theorem hasEqualWeakH1MeasurableAnisoDtN_symm {L c_min C_max : ℝ} {hL : 0 < L}
    {hc_min : 0 < c_min} {A₁ A₂ : AnisoMatR 3} {hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂}
    (h : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₂ hE₁ :=
  fun g k hg hk => (h g k hg hk).symm

/-- Pointwise agreement on a cube gives agreement of the isotropic matrix fields in `L∞(Q)`. -/
theorem isoMat3_ae_eq_of_eqOn {L : ℝ} {f g : R3 → ℝ} (h : ∀ x ∈ boxSetND b3 L, f x = g x) :
    isoMat3 f =ᵐ[μBox3 L] isoMat3 g := by
  filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
  unfold isoMat3
  rw [h x hx]

/-- Gluing a.e. agreement on an inner cube with pointwise agreement on the shell outside it. -/
theorem ae_eq_of_shell_inner {L L₂ : ℝ} {f₁ f₂ g₁ g₂ : R3 → ℝ}
    (hoff : ∀ x, x ∉ boxSetND b3 L₂ → f₁ x = f₂ x)
    (hin₁ : ∀ x ∈ boxSetND b3 L₂, f₁ x = g₁ x) (hin₂ : ∀ x ∈ boxSetND b3 L₂, f₂ x = g₂ x)
    (hg : g₁ =ᵐ[μBox3 L₂] g₂) : f₁ =ᵐ[μBox3 L] f₂ := by
  have hg' := (ae_restrict_iff' (measurableSet_boxSetND b3 L₂)).1 hg
  refine ae_restrict_of_ae ?_
  filter_upwards [hg'] with x hx
  by_cases hxb : x ∈ boxSetND b3 L₂
  · rw [hin₁ x hxb, hin₂ x hxb, hx hxb]
  · exact hoff x hxb

end Data

/-! ## Boundary value and peeling for nested cube conductivities -/

section Peeling

variable {c_min C_max : ℝ} (hc_min : 0 < c_min)
include hc_min

/-- Equal forms force equal outer values. -/
theorem nested_bdry_value_eq {L : ℝ} (hL : 0 < L) {n m : ℕ} {a b ℓ ℓ' : ℕ → ℝ}
    (hd₁ : IsNestedCubeData L c_min C_max n a ℓ) (hd₂ : IsNestedCubeData L c_min C_max m b ℓ')
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L)) :
    a 0 = b 0 := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := nestedCubeCond_near_bdry hd₁
  obtain ⟨δ₂, hδ₂, h₂⟩ := nestedCubeCond_near_bdry hd₂
  refine linf_local_bdry_value_determination_3D_H1 hL hc_min _ _ (hd₁.bounds 0 (Nat.zero_le _))
    (hd₂.bounds 0 (Nat.zero_le _)) (x₀ := 0) (by simpa using hL) (by simpa using hL)
    (hasEssBdryLimit_of_ae_eq hδ₁ (Eventually.of_forall fun x hx => ?_))
    (hasEssBdryLimit_of_ae_eq hδ₂ (Eventually.of_forall fun x hx => ?_)) hdtn
  · unfold isoMat3; rw [h₁ x hx]
  · unfold isoMat3; rw [h₂ x hx]

/-- Peeling a shell on which two isotropic bounded measurable conductivities are constant. -/
theorem peel_iso {L L₂ a₁ a₂ : ℝ} (hL : 0 < L) (hL₂ : 0 < L₂) (h : L₂ < L)
    {γ₁ γ₂ : R3 → ℝ} (hm₁ : Measurable γ₁) (hm₂ : Measurable γ₂)
    (hb₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hb₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (ha₁ : c_min ≤ a₁ ∧ a₁ ≤ C_max) (ha₂ : c_min ≤ a₂ ∧ a₂ ≤ C_max)
    (h₁ : ∀ x, x ∉ boxSetND b3 L₂ → γ₁ x = a₁) (h₂ : ∀ x, x ∉ boxSetND b3 L₂ → γ₂ x = a₂)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min
      (isMeasurableAnisoElliptic_isoMat3 (L := L) hm₁.aestronglyMeasurable
        (Eventually.of_forall hb₁))
      (isMeasurableAnisoElliptic_isoMat3 (L := L) hm₂.aestronglyMeasurable
        (Eventually.of_forall hb₂))) :
    a₁ = a₂ ∧ HasEqualWeakH1MeasurableAnisoDtN hL₂ hc_min
      (isMeasurableAnisoElliptic_isoMat3 (L := L₂) hm₁.aestronglyMeasurable
        (Eventually.of_forall hb₁))
      (isMeasurableAnisoElliptic_isoMat3 (L := L₂) hm₂.aestronglyMeasurable
        (Eventually.of_forall hb₂)) :=
  peel_unknown_shell_3D_H1 hL hL₂ h hc_min ha₁ ha₂ _ _
    (Eventually.of_forall fun x hx => by unfold isoMat3; rw [h₁ x hx])
    (Eventually.of_forall fun x hx => by unfold isoMat3; rw [h₂ x hx]) hdtn

end Peeling

/-! ## Induction on the number of interfaces -/

section Induction

/-- The conclusion: equality a.e. on `Q_L`, and identification of all parameters in reduced
form. -/
def LayerIdent (L : ℝ) (n m : ℕ) (a b ℓ ℓ' : ℕ → ℝ) : Prop :=
  nestedCubeCond n a ℓ =ᵐ[μBox3 L] nestedCubeCond m b ℓ' ∧
    (IsReducedLayering n a → IsReducedLayering m b →
      n = m ∧ (∀ k ≤ n, a k = b k) ∧ ∀ k ≤ n, ℓ k = ℓ' k)

theorem layerIdent_symm {L : ℝ} {n m : ℕ} {a b ℓ ℓ' : ℕ → ℝ} (h : LayerIdent L m n b a ℓ' ℓ) :
    LayerIdent L n m a b ℓ ℓ' := by
  refine ⟨h.1.symm, fun ra rb => ?_⟩
  obtain ⟨hnm, hv, hs⟩ := h.2 rb ra
  subst hnm
  exact ⟨rfl, fun k hk => (hv k hk).symm, fun k hk => (hs k hk).symm⟩

variable (c_min C_max : ℝ) {hc_min : 0 < c_min}

/-- The induction hypothesis: the theorem for at most `N` interfaces in total. -/
def LayerIdentUpTo (hc_min : 0 < c_min) (N : ℕ) : Prop :=
  ∀ {L : ℝ} (hL : 0 < L) {n m : ℕ} {a b ℓ ℓ' : ℕ → ℝ}
    (hd₁ : IsNestedCubeData L c_min C_max n a ℓ) (hd₂ : IsNestedCubeData L c_min C_max m b ℓ'),
    n + m ≤ N →
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L) →
    LayerIdent L n m a b ℓ ℓ'

variable {c_min C_max}

theorem layerIdent_zero_zero {L : ℝ} (hL : 0 < L) {a b ℓ ℓ' : ℕ → ℝ}
    (hd₁ : IsNestedCubeData L c_min C_max 0 a ℓ) (hd₂ : IsNestedCubeData L c_min C_max 0 b ℓ')
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L)) :
    LayerIdent L 0 0 a b ℓ ℓ' := by
  have hab := nested_bdry_value_eq hc_min hL hd₁ hd₂ hdtn
  refine ⟨Eventually.of_forall fun x => hab, fun _ _ => ⟨rfl, fun k hk => ?_, fun k hk => ?_⟩⟩
  · obtain rfl : k = 0 := by omega
    exact hab
  · obtain rfl : k = 0 := by omega
    rw [hd₁.side_zero, hd₂.side_zero]

/-- **Induction step.** The outermost interface of the two conductivities belongs to the second
one, at `ℓ' 1`. Peel the shell outside `Q_{ℓ' 1}`. -/
theorem layerIdent_step {N : ℕ} (ih : LayerIdentUpTo c_min C_max hc_min N) {L : ℝ} (hL : 0 < L)
    {n m : ℕ} {a b ℓ ℓ' : ℕ → ℝ} (hd₁ : IsNestedCubeData L c_min C_max n a ℓ)
    (hd₂ : IsNestedCubeData L c_min C_max (m + 1) b ℓ') (hN : n + (m + 1) ≤ N + 1)
    (hfirst : n = 0 ∨ ℓ 1 ≤ ℓ' 1)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L)) :
    LayerIdent L n (m + 1) a b ℓ ℓ' := by
  have hL₂ : 0 < ℓ' 1 := hd₂.pos 1 (by omega)
  have hL₂L : ℓ' 1 < L := by
    have h := hd₂.dec 0 (by omega)
    rw [hd₂.side_zero] at h
    exact h
  have hoff₁ : ∀ x, x ∉ boxSetND b3 (ℓ' 1) → nestedCubeCond n a ℓ x = a 0 :=
    fun x hx => nestedCubeCond_eq_of_notMem hfirst hx
  have hoff₂ : ∀ x, x ∉ boxSetND b3 (ℓ' 1) → nestedCubeCond (m + 1) b ℓ' x = b 0 :=
    fun x hx => nestedCubeCond_eq_of_notMem (Or.inr le_rfl) hx
  obtain ⟨hab, hdtn₂⟩ := peel_iso hc_min hL hL₂ hL₂L (measurable_nestedCubeCond _ _ _)
    (measurable_nestedCubeCond _ _ _) (nestedCubeCond_bounds hd₁.bounds)
    (nestedCubeCond_bounds hd₂.bounds) (hd₁.bounds 0 (Nat.zero_le _))
    (hd₂.bounds 0 (Nat.zero_le _)) hoff₁ hoff₂ hdtn
  have hoff : ∀ x, x ∉ boxSetND b3 (ℓ' 1) →
      nestedCubeCond n a ℓ x = nestedCubeCond (m + 1) b ℓ' x :=
    fun x hx => by rw [hoff₁ x hx, hoff₂ x hx, hab]
  have hd₂' := hd₂.shift
  have hin₂ : ∀ x ∈ boxSetND b3 (ℓ' 1), nestedCubeCond (m + 1) b ℓ' x =
      nestedCubeCond m (fun k => b (k + 1)) (fun k => ℓ' (k + 1)) x :=
    fun x hx => nestedCubeCond_succ_of_mem hx
  by_cases hβ : ∃ n', n = n' + 1 ∧ ℓ 1 = ℓ' 1
  · -- The two outermost interfaces coincide: peel one layer from each.
    obtain ⟨n', rfl, heq⟩ := hβ
    have hd₁' := hd₁.shift
    rw [heq] at hd₁'
    have hin₁ : ∀ x ∈ boxSetND b3 (ℓ' 1), nestedCubeCond (n' + 1) a ℓ x =
        nestedCubeCond n' (fun k => a (k + 1)) (fun k => ℓ (k + 1)) x :=
      fun x hx => nestedCubeCond_succ_of_mem (heq ▸ hx)
    have r := ih hL₂ hd₁' hd₂' (by omega)
      (hasEqualWeakH1MeasurableAnisoDtN_congr_ae hL₂ hc_min _ _ _ _ (isoMat3_ae_eq_of_eqOn hin₁)
        (isoMat3_ae_eq_of_eqOn hin₂) hdtn₂)
    refine ⟨ae_eq_of_shell_inner hoff hin₁ hin₂ r.1, fun ra rb => ?_⟩
    obtain ⟨h1, h2, h3⟩ := r.2 ra.shift rb.shift
    refine ⟨by omega, fun k hk => ?_, fun k hk => ?_⟩
    · rcases k with _ | k
      · exact hab
      · exact h2 k (by omega)
    · rcases k with _ | k
      · rw [hd₁.side_zero, hd₂.side_zero]
      · exact h3 k (by omega)
  · -- The first conductivity has no interface at `ℓ' 1`: it is unchanged on `Q_{ℓ' 1}`.
    have hα : n = 0 ∨ ℓ 1 < ℓ' 1 := by
      rcases n with _ | n'
      · exact Or.inl rfl
      · rcases hfirst with h | h
        · omega
        · exact Or.inr (lt_of_le_of_ne h fun h' => hβ ⟨n', rfl, h'⟩)
    obtain ⟨ℓ₂, hℓ₂⟩ : ∃ f : ℕ → ℝ, f = fun k => if k = 0 then ℓ' 1 else ℓ k := ⟨_, rfl⟩
    have hd₁' : IsNestedCubeData (ℓ' 1) c_min C_max n a ℓ₂ := by
      refine ⟨by simp [hℓ₂], fun k hk => ?_, fun k hk => ?_, hd₁.bounds⟩
      · rcases k with _ | k
        · simpa [hℓ₂] using hL₂
        · simpa [hℓ₂] using hd₁.pos (k + 1) hk
      · rcases k with _ | k
        · rcases hα with h | h
          · omega
          · simpa [hℓ₂] using h
        · simpa [hℓ₂] using hd₁.dec (k + 1) hk
    have hsame : nestedCubeCond n a ℓ = nestedCubeCond n a ℓ₂ :=
      nestedCubeCond_congr_side fun k hk => by simp [hℓ₂, Nat.one_le_iff_ne_zero.mp hk]
    have hin₁ : ∀ x ∈ boxSetND b3 (ℓ' 1), nestedCubeCond n a ℓ x = nestedCubeCond n a ℓ₂ x :=
      fun x _ => by rw [hsame]
    have r := ih hL₂ hd₁' hd₂' (by omega)
      (hasEqualWeakH1MeasurableAnisoDtN_congr_ae hL₂ hc_min _ _ _ _ (isoMat3_ae_eq_of_eqOn hin₁)
        (isoMat3_ae_eq_of_eqOn hin₂) hdtn₂)
    refine ⟨ae_eq_of_shell_inner hoff hin₁ hin₂ r.1, fun ra rb => ?_⟩
    -- In reduced form the inner identification gives `a 0 = b 1`, while `a 0 = b 0 ≠ b 1`.
    obtain ⟨_, h2, _⟩ := r.2 ra rb.shift
    exact absurd (hab.symm.trans (h2 0 (Nat.zero_le _))) (rb 0 (by omega))

theorem layerIdentUpTo_all (N : ℕ) : LayerIdentUpTo c_min C_max hc_min N := by
  induction N with
  | zero =>
    intro L hL n m a b ℓ ℓ' hd₁ hd₂ hN hdtn
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ m = 0 := by omega
    exact layerIdent_zero_zero hL hd₁ hd₂ hdtn
  | succ N ih =>
    intro L hL n m a b ℓ ℓ' hd₁ hd₂ hN hdtn
    rcases n with _ | n <;> rcases m with _ | m
    · exact layerIdent_zero_zero hL hd₁ hd₂ hdtn
    · exact layerIdent_step ih hL hd₁ hd₂ hN (Or.inl rfl) hdtn
    · exact layerIdent_symm (layerIdent_step ih hL hd₂ hd₁ (by omega) (Or.inl rfl)
        (hasEqualWeakH1MeasurableAnisoDtN_symm hdtn))
    · rcases le_total (ℓ 1) (ℓ' 1) with h | h
      · exact layerIdent_step ih hL hd₁ hd₂ hN (Or.inr h) hdtn
      · exact layerIdent_symm (layerIdent_step ih hL hd₂ hd₁ (by omega) (Or.inr h)
          (hasEqualWeakH1MeasurableAnisoDtN_symm hdtn))

end Induction

/-! ## Main theorem -/

/-- **Layered 3D Calderón uniqueness with unknown layer positions.** Let `γ₁ = nestedCubeCond n a ℓ`
and `γ₂ = nestedCubeCond m b ℓ'` be piecewise constant on nested concentric cubes inside `Q_L`, with
values in `[c_min, C_max]`, and with unknown and possibly different numbers `n, m` and sizes
`ℓ, ℓ'` of layers. If their weak `H¹(Q_L)` Dirichlet-to-Neumann forms agree, then `γ₁ = γ₂` a.e. on
`Q_L`. If both are in reduced form, the numbers of layers, the cube sizes and the values agree. -/
theorem unknown_interface_nested_cube_calderon_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {n m : ℕ} {a b ℓ ℓ' : ℕ → ℝ}
    (hd₁ : IsNestedCubeData L c_min C_max n a ℓ) (hd₂ : IsNestedCubeData L c_min C_max m b ℓ')
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min (hd₁.elliptic L) (hd₂.elliptic L)) :
    nestedCubeCond n a ℓ =ᵐ[μBox3 L] nestedCubeCond m b ℓ' ∧
    (IsReducedLayering n a → IsReducedLayering m b →
      n = m ∧ (∀ k ≤ n, a k = b k) ∧ ∀ k ≤ n, ℓ k = ℓ' k) :=
  layerIdentUpTo_all (hc_min := hc_min) (n + m) hL hd₁ hd₂ le_rfl hdtn

/-! ## Witnesses -/

section Witness

/-- Sides `L` and `s` of a two-layer configuration. -/
noncomputable def twoLayerSide (L s : ℝ) (k : ℕ) : ℝ := if k = 0 then L else s

/-- Values `1` outside and `2` inside. -/
noncomputable def oneTwo (k : ℕ) : ℝ := if k = 0 then 1 else 2

theorem isNestedCubeData_twoLayer {L s : ℝ} {v : ℕ → ℝ} (hs : 0 < s) (hsL : s < L)
    (hv : ∀ k ≤ 1, 1 ≤ v k ∧ v k ≤ 2) : IsNestedCubeData L 1 2 1 v (twoLayerSide L s) where
  side_zero := by simp [twoLayerSide]
  pos k hk := by
    rcases k with _ | k
    · simpa [twoLayerSide] using hs.trans hsL
    · simpa [twoLayerSide] using hs
  dec k hk := by
    obtain rfl : k = 0 := by omega
    simpa [twoLayerSide] using hsL
  bounds := hv

theorem oneTwo_bounds : ∀ k ≤ 1, 1 ≤ oneTwo k ∧ oneTwo k ≤ 2 := fun k _ => by
  unfold oneTwo; split_ifs <;> norm_num

theorem one_bounds : ∀ k ≤ 1, (1 : ℝ) ≤ (fun _ : ℕ => (1 : ℝ)) k ∧ (fun _ : ℕ => (1 : ℝ)) k ≤ 2 :=
  fun _ _ => by norm_num

/-- **Interface sizes are detected.** Values `1, 2` with the interface at side `L / 2` or `L / 4`:
the two conductivities have different Dirichlet-to-Neumann forms. -/
theorem interface_size_detected_witness {L : ℝ} (hL : 0 < L) :
    ¬ HasEqualWeakH1MeasurableAnisoDtN hL one_pos
      ((isNestedCubeData_twoLayer (L := L) (s := L / 2) (by positivity) (by linarith)
        oneTwo_bounds).elliptic L)
      ((isNestedCubeData_twoLayer (L := L) (s := L / 4) (by positivity) (by linarith)
        oneTwo_bounds).elliptic L) := by
  intro hdtn
  have hred : IsReducedLayering 1 oneTwo := fun k hk => by
    obtain rfl : k = 0 := by omega
    norm_num [oneTwo]
  have h := ((unknown_interface_nested_cube_calderon_3D_H1 hL one_pos
    (isNestedCubeData_twoLayer (L := L) (s := L / 2) (by positivity) (by linarith) oneTwo_bounds)
    (isNestedCubeData_twoLayer (L := L) (s := L / 4) (by positivity) (by linarith) oneTwo_bounds)
    hdtn).2 hred hred).2.2 1 le_rfl
  simp only [twoLayerSide, one_ne_zero, ↓reduceIte] at h
  linarith

/-- **An interface between equal values is invisible.** With the value `1` on both layers, the
interface at side `L / 2` and the one at side `L / 4` give equal Dirichlet-to-Neumann forms,
although the layer sizes differ. So the reduced-form hypothesis is needed to identify the sizes. -/
theorem invisible_interface_witness {L : ℝ} (hL : 0 < L) :
    HasEqualWeakH1MeasurableAnisoDtN hL one_pos
      ((isNestedCubeData_twoLayer (L := L) (s := L / 2) (by positivity) (by linarith)
        one_bounds).elliptic L)
      ((isNestedCubeData_twoLayer (L := L) (s := L / 4) (by positivity) (by linarith)
        one_bounds).elliptic L) ∧
    twoLayerSide L (L / 2) 1 ≠ twoLayerSide L (L / 4) 1 := by
  refine ⟨?_, by simp only [twoLayerSide, one_ne_zero, ↓reduceIte]; intro h; linarith⟩
  have h : nestedCubeCond 1 (fun _ => 1) (twoLayerSide L (L / 2)) =
      nestedCubeCond 1 (fun _ => 1) (twoLayerSide L (L / 4)) := by
    rw [nestedCubeCond_one, nestedCubeCond_one]
  have hE := (isNestedCubeData_twoLayer (L := L) (s := L / 2) (by positivity) (by linarith)
    one_bounds).elliptic L
  exact hasEqualWeakH1MeasurableAnisoDtN_congr_ae hL one_pos hE hE _ _
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun x => by rw [h])
    (fun _ _ _ _ => rfl)

/-- **AH68U capstone.** Uniqueness with unknown layer positions, detection of interface sizes, and
the invisible-interface witness. -/
theorem unknown_interface_layered_calderon_3D_capstone :
    type_of% @unknown_interface_nested_cube_calderon_3D_H1 ∧
    type_of% @interface_size_detected_witness ∧
    type_of% @invisible_interface_witness :=
  ⟨@unknown_interface_nested_cube_calderon_3D_H1, @interface_size_detected_witness,
    @invisible_interface_witness⟩

end Witness

end MathlibExt.Analysis.Scattering.UnknownInterfaceLayeredCalderon3D
