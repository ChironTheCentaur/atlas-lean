/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

/-!
# Boundary determination from lens data on a strictly convex sphere (`BR-NL` piece `A1`)

Statements of the pieces that fill the field `boundary_gauge` of
`NonlinearBoundaryRigiditySkeleton3D.NonlinearRigidityInputs`. The mathematics is
Stefanov–Uhlmann (lens data, 2009) and Lassas–Sharafutdinov–Uhlmann (distances, 2003), as used by
Stefanov–Uhlmann–Vasy, Ann. of Math. 194 (2021). Nothing here is new mathematics.
PROVED here: rung A1a-1 (`tangentialFromLens`). The other rungs are statements only.

## The data must compare tangential COVECTORS

`SameLensRelation` of the skeleton compares the EUCLIDEAN tangential parts `tang` of the end
velocities. That is not invariant under maps fixing `S_R` pointwise: for `g₂ = (φ⁻¹)^* g₁` with
`Dφ p̂ = p̂ - W` (`W` tangential) the only matching `g₂`-chord is `φ ∘ γ`, whose Euclidean
tangential part is `t - s W ≠ t`. So the skeleton's hypothesis fails for gauge-equivalent pairs
(br-nl/a1/PLAN_A1.md §1a). `SameLensCovector` compares `g(η, η', ·)` on `T S_R` instead, which is
Stefanov–Uhlmann–Vasy's lens relation (on `B^* ∂M`) and the convention of
`general_metric_equal_bdryDist_implies_equal_tangential_covector_3D`. With it the inward root is
unique (`general_metric_boundary_normal_equal_initial_velocity_3D`), so the data need not name it.

## Pieces (rungs; br-nl/a1/PLAN_A1.md §3)

* `ShortChords` (A1a-2): short `g₁`-chords leave every point of `S_R` near every unit tangent.
* `TangentialFromLensStatement` (A1a-1): lens data + short chords ⇒ `g₂ = g₁` on `T S_R`.
* `NormalGaugeMapStatement` (A1a-3): `ψ₀ = E₂ ∘ E₁⁻¹` is a `SphereGauge` putting `ψ₀^* g₂` in the
  `g₁`-normal gauge near `S_R`, equal to `g₁` on `S_R`.
* `JetsFromLensStatement` (A1b): in that gauge all one-sided derivatives at `S_R` agree.
* `JetGlueStatement` (A1c-1): matching jets glue to a smooth map.
* `BoundaryGaugeCovectorStatement` (target): the field `boundary_gauge`, with `SameLensCovector`
  and a coercivity hypothesis on `g₂` (without one there is no normal exponential map of `g₂`).
-/

set_option autoImplicit false

open Set
open scoped ContDiff

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **Lens relation, covector form.** For every unit `g₁`-geodesic of the shell `r₀ ≤ ‖z‖ ≤ R`
between two points of `S_R` there is a unit `g₂`-geodesic of the closed ball with the same end
points, the same time `2T`, and the same tangential covectors `g(·, ·, w)`, `w ∈ T S_R`, at both
ends. Invariant under maps fixing `S_R` pointwise (they fix `T S_R` vectors). -/
def SameLensCovector (g₁ g₂ : Form3D) (Dg₁ Dg₂ : DForm3D) (r₀ R : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T →
    ‖γ (-T)‖ = R → ‖γ T‖ = R →
    ∃ η η' η'' : ℝ → 𝔼, IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' 0 R T ∧
      γ (-T) = η (-T) ∧ γ T = η T ∧
      (∀ w : 𝔼, inner ℝ w (γ (-T)) = 0 → g₁ (γ (-T)) (γ' (-T)) w = g₂ (η (-T)) (η' (-T)) w) ∧
      (∀ w : 𝔼, inner ℝ w (γ T) = 0 → g₁ (γ T) (γ' T) w = g₂ (η T) (η' T) w)

/-- **Lens relation on short chords.** `SameLensCovector` for the chords of time `2T` with
`T < T₀` only. The jets need no more (`LensJetSign3D.lens_chord_pair` uses chords of arbitrarily
small time), and a metric matched with `g₂` only on a collar of `S_R` can have just this. -/
def SameLensCovectorShort (g₁ g₂ : Form3D) (Dg₁ Dg₂ : DForm3D) (r₀ R T₀ : ℝ) : Prop :=
  ∀ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), T < T₀ → IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T →
    ‖γ (-T)‖ = R → ‖γ T‖ = R →
    ∃ η η' η'' : ℝ → 𝔼, IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' 0 R T ∧
      γ (-T) = η (-T) ∧ γ T = η T ∧
      (∀ w : 𝔼, inner ℝ w (γ (-T)) = 0 → g₁ (γ (-T)) (γ' (-T)) w = g₂ (η (-T)) (η' (-T)) w) ∧
      (∀ w : 𝔼, inner ℝ w (γ T) = 0 → g₁ (γ T) (γ' T) w = g₂ (η T) (η' T) w)

/-- The full lens relation gives it for every `T₀`. -/
theorem SameLensCovector.short {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}
    (h : SameLensCovector g₁ g₂ Dg₁ Dg₂ r₀ R) (T₀ : ℝ) :
    SameLensCovectorShort g₁ g₂ Dg₁ Dg₂ r₀ R T₀ := fun γ γ' γ'' T _ => h γ γ' γ'' T

/-- The lens hypothesis of `JetsFromLensStatement`, from the full lens relation (RULING 34). -/
theorem SameLensCovector.exists_short {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}
    (h : SameLensCovector g₁ g₂ Dg₁ Dg₂ r₀ R) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ SameLensCovectorShort g₁ g₂ Dg₁ Dg₂ r₀ R T₀ := ⟨1, one_pos, h.short 1⟩

/-- `g` is symmetric and coercive with constant `c₀ > 0` on the closed ball `‖z‖ ≤ R`. -/
def CoerciveOnBall (g : Form3D) (c₀ R : ℝ) : Prop :=
  0 < c₀ ∧ ∀ z : 𝔼, ‖z‖ ≤ R → ∀ v : 𝔼, c₀ * ‖v‖ ^ 2 ≤ g z v v

/-- `|Dg| ≤ M` on the closed ball (`Dg x a b d` = derivative of `g · a b` at `x` along `d`). -/
def DerivBoundOnBall (Dg : DForm3D) (M R : ℝ) : Prop :=
  ∀ z : 𝔼, ‖z‖ ≤ R → ∀ a b d : 𝔼, |Dg z a b d| ≤ M * ‖a‖ * ‖b‖ * ‖d‖

/-- **(A1a-2) Short chords.** From every point `z` of `S_R` and every `g₁`-unit tangent `u` there
are unit `g₁`-chords of the shell, with both ends on `S_R`, starting arbitrarily close to `z`, with
initial velocity arbitrarily close to `u`, and arbitrarily short. A property of the fixed `g₁`;
to be proved from `BoundaryStrictlyConvex g₁` (rung A1a-2). -/
def ShortChords (g₁ : Form3D) (Dg₁ : DForm3D) (r₀ R : ℝ) : Prop :=
  ∀ z u : 𝔼, ‖z‖ = R → inner ℝ u z = 0 → g₁ z u u = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T ∧
      ‖γ (-T)‖ = R ∧ ‖γ T‖ = R ∧ ‖γ (-T) - z‖ < ε ∧ ‖γ' (-T) - u‖ < ε ∧ T < ε

/-- **(A1a-1) Tangential boundary metric from lens data.** Continuous coercive `g₁, g₂` on the
closed ball with `|Dg₁|, |Dg₂|` bounded (so accelerations of unit geodesics are bounded), the same
covector lens relation, and short `g₁`-chords: then `g₂ = g₁` on `T S_R × T S_R`. Route:
`η(±T) = γ(±T)` and bounded accelerations give `‖η'(-T) - γ'(-T)‖ ≤ 4 A T`; pass to the limit in
the covector identity. PROVED below (`tangentialFromLens`). -/
def TangentialFromLensStatement (g₁ : Form3D) (Dg₁ : DForm3D) (r₀ R : ℝ) : Prop :=
  0 < R → ∀ (g₂ : Form3D) (Dg₂ : DForm3D) (c₀ M : ℝ),
    ContinuousOn g₁ (Metric.closedBall 0 R) → ContinuousOn g₂ (Metric.closedBall 0 R) →
    CoerciveOnBall g₁ c₀ R → CoerciveOnBall g₂ c₀ R →
    DerivBoundOnBall Dg₁ M R → DerivBoundOnBall Dg₂ M R →
    ShortChords g₁ Dg₁ r₀ R → SameLensCovector g₁ g₂ Dg₁ Dg₂ r₀ R →
    ∀ z : 𝔼, ‖z‖ = R → ∀ u w : 𝔼, inner ℝ u z = 0 → inner ℝ w z = 0 → g₂ z u w = g₁ z u w

/-- **(A1a-3) The first gauge.** For smooth coercive `g₂` with `g₂ = g₁` on `T S_R`, the map
`ψ₀ = E₂ ∘ E₁⁻¹` of normal exponential maps from `S_R` is a `SphereGauge`, `ψ₀^* g₂ = g₁` on `S_R`
(full tensors), and `ψ₀^* g₂` is in the `g₁`-normal gauge on a collar `R - c ≤ ‖z‖ ≤ R` for the
inward `g₁`-normal field `N₁` (`NormalGauged` with width `2c` in its convention). The width `c`
is chosen AFTER `g₂` (REVIEW_1735: an arbitrary `g₂` can focus before any fixed depth). -/
def NormalGaugeMapStatement (g₁ : Form3D) (N₁ : 𝔼 → 𝔼) (R : ℝ) : Prop :=
  ∀ (g₂ : Form3D) (c₀ : ℝ), ContDiff ℝ ∞ g₂ → IsSymmForm g₂ → CoerciveOnBall g₂ c₀ R →
    (∀ z : 𝔼, ‖z‖ = R → ∀ u w : 𝔼, inner ℝ u z = 0 → inner ℝ w z = 0 → g₂ z u w = g₁ z u w) →
    ∃ c : ℝ, 0 < c ∧ ∃ ψ₀ : SphereGauge 𝔼 ∞ R, (∀ z : 𝔼, ‖z‖ = R → pull ψ₀.toFun g₂ z = g₁ z) ∧
      NormalGauged g₁ (pull ψ₀.toFun g₂) N₁ R (2 * c)

/-- **(A1b) All normal jets from lens data.** For `g₁` smooth, symmetric, coercive, with `S_R`
strictly convex for `g₁`, and `r₀ < R` (REVIEW_1735): `G` smooth on an open set `U` containing the
closed ball, in the `g₁`-normal gauge on some collar, equal to `g₁` on `S_R`, with the same
covector lens relation as `g₁` (for its derivative field), `S_R` strictly convex for `G` (A1b-0:
short `G`-geodesics must leave `S_R`): then every derivative of `G` at `S_R` equals that of `g₁`.
The gauge field `N₁` is smooth near `S_R` and transversal to it (a1bT/AMEND_JETS_N1.md; the
gauge alone does NOT give the jets: it kills only the `N₁` row of the normal jet, the tangential
block comes from the lens data). Route: br-nl/a1/A1B_PAPER.md (exact energy comparison + sign
induction on the order). Proved from `ShortChords` in `LensJetFlat3D.jetsFromLens`. -/
def JetsFromLensStatement (g₁ : Form3D) (Dg₁ : DForm3D) (N₁ : 𝔼 → 𝔼) (r₀ R : ℝ) : Prop :=
  ∀ c₁ : ℝ, ContDiff ℝ ∞ g₁ → IsSymmForm g₁ → CoerciveOnBall g₁ c₁ R →
    BoundaryStrictlyConvex g₁ Dg₁ R → IsDerivField g₁ Dg₁ → r₀ < R →
    ∀ U₁ : Set 𝔼, IsOpen U₁ → Metric.sphere 0 R ⊆ U₁ → ContDiffOn ℝ ∞ N₁ U₁ →
    (∀ p : 𝔼, ‖p‖ = R → inner ℝ (N₁ p) p ≠ 0) →
  ∀ (G : Form3D) (DG : DForm3D) (c₀ c : ℝ) (U : Set 𝔼), 0 < c → IsOpen U →
    Metric.closedBall 0 R ⊆ U → ContDiffOn ℝ ∞ G U → IsSymmForm G → CoerciveOnBall G c₀ R →
    (∀ x ∈ U, ∀ a b : 𝔼, HasFDerivAt (fun y => G y a b) (DG x a b) x) →
    NormalGauged g₁ G N₁ R (2 * c) → (∀ z : 𝔼, ‖z‖ = R → G z = g₁ z) →
    BoundaryStrictlyConvex G DG R → (∃ T₀ : ℝ, 0 < T₀ ∧ SameLensCovectorShort g₁ G Dg₁ DG r₀ R T₀) →
    ∀ k : ℕ, ∀ z : 𝔼, ‖z‖ = R → iteratedFDeriv ℝ k G z = iteratedFDeriv ℝ k g₁ z

/-- **(A1c-1) Jet glue** (ball case of the helper thread's `FlatGlue`). A map smooth on an open set
containing the closed ball and a smooth map on the whole space with the same derivatives of every
order on `S_R` glue to a smooth map. Generic. -/
def JetGlueStatement (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (R : ℝ) : Prop :=
  ∀ (f h : 𝔼 → F) (U : Set 𝔼), IsOpen U → Metric.closedBall 0 R ⊆ U → ContDiffOn ℝ ∞ f U →
    ContDiff ℝ ∞ h →
    (∀ k : ℕ, ∀ z : 𝔼, ‖z‖ = R → iteratedFDeriv ℝ k f z = iteratedFDeriv ℝ k h z) →
    ContDiff ℝ ∞ (fun z => if ‖z‖ ≤ R then f z else h z)

/-- **Target: the field `boundary_gauge`, covector form.** Same shape as the skeleton's field, with
`SameLensCovector` for `SameLensRelation` and the added `CoerciveOnBall g₂`. -/
def BoundaryGaugeCovectorStatement (g₁ : Form3D) (Dg₁ : DForm3D) (r₀ R : ℝ)
    (Bounds : Form3D → Prop) : Prop :=
  ∀ (g₂ : Form3D) (Dg₂ : DForm3D) (c₀ : ℝ), ContDiff ℝ ∞ g₂ → CoerciveOnBall g₂ c₀ R →
    BoundaryStrictlyConvex g₂ Dg₂ R → IsDerivField g₂ Dg₂ → SameLensCovector g₁ g₂ Dg₁ Dg₂ r₀ R →
    ∃ ψ₀ : SphereGauge 𝔼 ∞ R, ∃ G₀ : Form3D,
      (∀ z : 𝔼, ‖z‖ ≤ R → G₀ z = pull ψ₀.toFun g₂ z) ∧ G₀ ∈ Admissible g₁ Dg₁ r₀ R Bounds

/-- Non-vacuity of the data: every metric has its own lens relation (`η = γ`). -/
theorem sameLensCovector_refl {g : Form3D} {Dg : DForm3D} {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) :
    SameLensCovector g g Dg Dg r₀ R := by
  intro γ γ' γ'' T hγ _ _
  refine ⟨γ, γ', γ'', ?_, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  exact { hτ := hγ.hτ
          in_shell := fun t ht => ⟨hr₀.trans (hγ.in_shell t ht).1, (hγ.in_shell t ht).2⟩
          hasDeriv_γ := hγ.hasDeriv_γ
          hasDeriv_γ' := hγ.hasDeriv_γ'
          ode := hγ.ode
          unit := hγ.unit }

/-! ## A1a-1: the tangential boundary metric from lens data -/

lemma unit_geod_bounds {g : Form3D} {Dg : DForm3D} {γ γ' γ'' : ℝ → 𝔼} {r₀ R T c₀ M : ℝ}
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T) (hc : CoerciveOnBall g c₀ R)
    (hM : DerivBoundOnBall Dg M R) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    ‖γ' t‖ ^ 2 ≤ 1 / c₀ ∧ ‖γ'' t‖ ≤ 3 * |M| / (2 * c₀ ^ 2) := by
  obtain ⟨hc0, hco⟩ := hc
  have hx : ‖γ t‖ ≤ R := (hγ.in_shell t ht).2
  set v := γ' t
  set a := γ'' t
  have hv : c₀ * ‖v‖ ^ 2 ≤ 1 := by
    have := hco _ hx v; rwa [hγ.unit t ht] at this
  have hv' : ‖v‖ ^ 2 ≤ 1 / c₀ := by rw [le_div_iff₀ hc0]; linarith
  refine ⟨hv', ?_⟩
  have hode := hγ.ode t ht a
  have ha : c₀ * ‖a‖ ^ 2 ≤ g (γ t) a a := hco _ hx a
  have e1 : |Dg (γ t) v a v| ≤ |M| * ‖v‖ * ‖a‖ * ‖v‖ :=
    (hM _ hx v a v).trans (by gcongr; exact le_abs_self M)
  have e2 : |Dg (γ t) v v a| ≤ |M| * ‖v‖ * ‖v‖ * ‖a‖ :=
    (hM _ hx v v a).trans (by gcongr; exact le_abs_self M)
  simp only [koszulForm] at hode
  have key : c₀ * ‖a‖ ^ 2 ≤ 3 / 2 * |M| * ‖v‖ ^ 2 * ‖a‖ := by
    have := (abs_le.1 e1).1; have := (abs_le.1 e2).2; nlinarith
  have hM0 := abs_nonneg M
  have hna := norm_nonneg a
  have key2 : c₀ * ‖a‖ ^ 2 ≤ 3 / 2 * |M| * (1 / c₀) * ‖a‖ :=
    key.trans (by gcongr)
  rw [le_div_iff₀ (by positivity)]
  rcases hna.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; positivity
  · have : c₀ * ‖a‖ ≤ 3 / 2 * |M| * (1 / c₀) := by
      have := key2; rw [sq] at this; nlinarith
    have e : 3 / 2 * |M| * (1 / c₀) * c₀ = 3 / 2 * |M| := by field_simp
    nlinarith

/-- First-order Taylor bound from the start of a geodesic. -/
lemma unit_geod_taylor {g : Form3D} {Dg : DForm3D} {γ γ' γ'' : ℝ → 𝔼} {r₀ R T c₀ M : ℝ}
    (hγ : IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R T) (hc : CoerciveOnBall g c₀ R)
    (hM : DerivBoundOnBall Dg M R) :
    ‖γ T - γ (-T) - (2 * T) • γ' (-T)‖ ≤ 4 * (3 * |M| / (2 * c₀ ^ 2)) * T ^ 2 := by
  set A := 3 * |M| / (2 * c₀ ^ 2)
  have hT := hγ.hτ
  have hmem : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith⟩
  have hA : 0 ≤ A := by have := hc.1; positivity
  -- velocity stays within `A (t + T)` of the start
  have hvel : ∀ t ∈ Icc (-T) T, ‖γ' t - γ' (-T)‖ ≤ A * (t - -T) :=
    norm_image_sub_le_of_norm_deriv_le_segment' hγ.hasDeriv_γ'
      (fun t ht => (unit_geod_bounds hγ hc hM (Ico_subset_Icc_self ht)).2)
  have hvel' : ∀ t ∈ Icc (-T) T, ‖γ' t - γ' (-T)‖ ≤ 2 * A * T := fun t ht => by
    have := hvel t ht; nlinarith [ht.2]
  let f : ℝ → 𝔼 := fun t => γ t - t • γ' (-T)
  have hf : ∀ t ∈ Icc (-T) T, HasDerivWithinAt f (γ' t - γ' (-T)) (Icc (-T) T) t := by
    intro t ht
    have h2 : HasDerivWithinAt (fun s : ℝ => s • γ' (-T)) ((1 : ℝ) • γ' (-T)) (Icc (-T) T) t :=
      (hasDerivWithinAt_id t _).smul_const _
    rw [one_smul] at h2
    exact (hγ.hasDeriv_γ t ht).sub h2
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun t ht => hvel' t (Ico_subset_Icc_self ht)) T ⟨by linarith, le_rfl⟩
  have he : f T - f (-T) = γ T - γ (-T) - (2 * T) • γ' (-T) := by
    simp only [f]; rw [two_mul, add_smul, neg_smul]; abel
  rw [he] at hb
  calc _ ≤ 2 * A * T * (T - -T) := hb
    _ = 4 * A * T ^ 2 := by ring

/-- Two unit geodesics with the same end points and the same time have entry velocities within
`4 A T` of each other (`A` the common acceleration bound). -/
lemma entry_velocity_close {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {γ γ' γ'' η η' η'' : ℝ → 𝔼}
    {r₀ r₀' R T c₀ M : ℝ}
    (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T)
    (hη : IsUnitShellGeodesic3D g₂ Dg₂ η η' η'' r₀' R T)
    (hc₁ : CoerciveOnBall g₁ c₀ R) (hc₂ : CoerciveOnBall g₂ c₀ R)
    (hM₁ : DerivBoundOnBall Dg₁ M R) (hM₂ : DerivBoundOnBall Dg₂ M R)
    (hl : γ (-T) = η (-T)) (hr : γ T = η T) :
    ‖η' (-T) - γ' (-T)‖ ≤ 4 * (3 * |M| / (2 * c₀ ^ 2)) * T := by
  have hT := hγ.hτ
  have h1 := unit_geod_taylor hγ hc₁ hM₁
  have h2 := unit_geod_taylor hη hc₂ hM₂
  have he : (2 * T) • (η' (-T) - γ' (-T)) =
      (γ T - γ (-T) - (2 * T) • γ' (-T)) - (η T - η (-T) - (2 * T) • η' (-T)) := by
    rw [hl, hr, smul_sub]; abel
  have hn : ‖(2 * T) • (η' (-T) - γ' (-T))‖ ≤ 2 * (4 * (3 * |M| / (2 * c₀ ^ 2)) * T ^ 2) := by
    rw [he]; exact (norm_sub_le _ _).trans (by linarith)
  rw [norm_smul, Real.norm_of_nonneg (by linarith)] at hn
  nlinarith

lemma tendsto_of_norm_le {x : ℕ → 𝔼} {x₀ : 𝔼} {K : ℝ}
    (h : ∀ n : ℕ, ‖x n - x₀‖ ≤ K * (1 / ((n : ℝ) + 1))) :
    Filter.Tendsto x Filter.atTop (nhds x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) h ?_
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul K

lemma tendsto_apply₂ {B : ℕ → 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} {B₀ : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ} {a b : ℕ → 𝔼}
    {a₀ b₀ : 𝔼} (hB : Filter.Tendsto B Filter.atTop (nhds B₀))
    (ha : Filter.Tendsto a Filter.atTop (nhds a₀)) (hb : Filter.Tendsto b Filter.atTop (nhds b₀)) :
    Filter.Tendsto (fun n => B n (a n) (b n)) Filter.atTop (nhds (B₀ a₀ b₀)) := by
  have h1 : Filter.Tendsto (fun n => B n (a n)) Filter.atTop (nhds (B₀ a₀)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (B₀, a₀)).comp (hB.prodMk_nhds ha)
  exact (isBoundedBilinearMap_apply.continuous.tendsto (B₀ a₀, b₀)).comp (h1.prodMk_nhds hb)

lemma tangential_unit {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R c₀ M : ℝ} (hR : 0 < R)
    (hg₁ : ContinuousOn g₁ (Metric.closedBall 0 R)) (hg₂ : ContinuousOn g₂ (Metric.closedBall 0 R))
    (hc₁ : CoerciveOnBall g₁ c₀ R) (hc₂ : CoerciveOnBall g₂ c₀ R)
    (hM₁ : DerivBoundOnBall Dg₁ M R) (hM₂ : DerivBoundOnBall Dg₂ M R)
    (hsc : ShortChords g₁ Dg₁ r₀ R) (hl : SameLensCovector g₁ g₂ Dg₁ Dg₂ r₀ R)
    {z u w : 𝔼} (hz : ‖z‖ = R) (hu : inner ℝ u z = 0) (hu1 : g₁ z u u = 1)
    (hw : inner ℝ w z = 0) : g₂ z u w = g₁ z u w := by
  set A := 3 * |M| / (2 * c₀ ^ 2)
  have hA : 0 ≤ A := by have := hc₁.1; positivity
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose γ γ' γ'' T hγ hγl hγr hpz hvu hT using fun n : ℕ => hsc z u hz hu hu1 _ (hε n)
  choose η η' η'' hη hel her hcl _ using fun n : ℕ => hl _ _ _ _ (hγ n) (hγl n) (hγr n)
  set p : ℕ → 𝔼 := fun n => γ n (-T n)
  set wn : ℕ → 𝔼 := fun n => w - (inner ℝ w (p n) / R ^ 2) • p n
  have hwn : ∀ n, inner ℝ (wn n) (p n) = 0 := fun n => by
    simp only [wn, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, p, hγl n]
    field_simp; ring
  have hp : Filter.Tendsto p Filter.atTop (nhds z) :=
    tendsto_of_norm_le (K := 1) fun n => by simpa using (hpz n).le
  have hv₁ : Filter.Tendsto (fun n => γ' n (-T n)) Filter.atTop (nhds u) :=
    tendsto_of_norm_le (K := 1) fun n => by simpa using (hvu n).le
  have hv₂ : Filter.Tendsto (fun n => η' n (-T n)) Filter.atTop (nhds u) := by
    refine tendsto_of_norm_le (K := 4 * A + 1) fun n => ?_
    have h1 := entry_velocity_close (hγ n) (hη n) hc₁ hc₂ hM₁ hM₂ (hel n) (her n)
    calc ‖η' n (-T n) - u‖ ≤ ‖η' n (-T n) - γ' n (-T n)‖ + ‖γ' n (-T n) - u‖ := by
          rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle _ _ _
      _ ≤ 4 * A * T n + 1 / ((n : ℝ) + 1) := add_le_add h1 (hvu n).le
      _ ≤ _ := by nlinarith [hT n]
  have hw' : Filter.Tendsto wn Filter.atTop (nhds w) := by
    have : Filter.Tendsto wn Filter.atTop (nhds (w - (inner ℝ w z / R ^ 2) • z)) :=
      tendsto_const_nhds.sub
        (((tendsto_const_nhds.inner hp).div_const _).smul hp)
    rwa [hw, zero_div, zero_smul, sub_zero] at this
  have hpB : ∀ n, p n ∈ Metric.closedBall (0 : 𝔼) R := fun n => by
    simp [p, Metric.mem_closedBall, hγl n]
  have hzB : z ∈ Metric.closedBall (0 : 𝔼) R := by simp [Metric.mem_closedBall, hz]
  have hG : ∀ g : Form3D, ContinuousOn g (Metric.closedBall 0 R) →
      Filter.Tendsto (fun n => g (p n)) Filter.atTop (nhds (g z)) := by
    intro g hg
    exact (hg z hzB).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hp, Filter.Eventually.of_forall hpB⟩)
  have t₁ : Filter.Tendsto (fun n => g₁ (p n) (γ' n (-T n)) (wn n)) Filter.atTop
      (nhds (g₁ z u w)) := tendsto_apply₂ (hG g₁ hg₁) hv₁ hw'
  have t₂ : Filter.Tendsto (fun n => g₂ (η n (-T n)) (η' n (-T n)) (wn n)) Filter.atTop
      (nhds (g₂ z u w)) := by
    have : (fun n => g₂ (η n (-T n))) = fun n => g₂ (p n) := funext fun n => by rw [← hel n]
    exact tendsto_apply₂ (this ▸ hG g₂ hg₂) hv₂ hw'
  have heq : (fun n => g₁ (p n) (γ' n (-T n)) (wn n)) =
      fun n => g₂ (η n (-T n)) (η' n (-T n)) (wn n) := funext fun n => hcl n _ (hwn n)
  rw [heq] at t₁
  exact (tendsto_nhds_unique t₁ t₂).symm

theorem tangential_general {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R c₀ M : ℝ} (hR : 0 < R)
    (hg₁ : ContinuousOn g₁ (Metric.closedBall 0 R)) (hg₂ : ContinuousOn g₂ (Metric.closedBall 0 R))
    (hc₁ : CoerciveOnBall g₁ c₀ R) (hc₂ : CoerciveOnBall g₂ c₀ R)
    (hM₁ : DerivBoundOnBall Dg₁ M R) (hM₂ : DerivBoundOnBall Dg₂ M R)
    (hsc : ShortChords g₁ Dg₁ r₀ R) (hl : SameLensCovector g₁ g₂ Dg₁ Dg₂ r₀ R)
    {z : 𝔼} (hz : ‖z‖ = R) {u w : 𝔼} (hu : inner ℝ u z = 0) (hw : inner ℝ w z = 0) :
    g₂ z u w = g₁ z u w := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  have hzB : ‖z‖ ≤ R := hz.le
  have hpos : 0 < g₁ z u u :=
    lt_of_lt_of_le (by have := hc₁.1; positivity) (hc₁.2 z hzB u)
  set s := Real.sqrt (g₁ z u u)
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  have hu1 : g₁ z (s⁻¹ • u) (s⁻¹ • u) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hu' : inner ℝ (s⁻¹ • u) z = 0 := by rw [real_inner_smul_left, hu, mul_zero]
  have h := tangential_unit hR hg₁ hg₂ hc₁ hc₂ hM₁ hM₂ hsc hl hz hu' hu1 hw
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  exact mul_left_cancel₀ (inv_ne_zero hs.ne') h

/-- **A1a-1, proved.** -/
theorem tangentialFromLens (g₁ : Form3D) (Dg₁ : DForm3D) (r₀ R : ℝ) :
    TangentialFromLensStatement g₁ Dg₁ r₀ R :=
  fun hR _ _ _ _ hg₁ hg₂ hc₁ hc₂ hM₁ hM₂ hsc hl _ hz _ _ hu hw =>
    tangential_general hR hg₁ hg₂ hc₁ hc₂ hM₁ hM₂ hsc hl hz hu hw

end MathlibExt.Analysis.Scattering.LensBoundaryDetermination3D
