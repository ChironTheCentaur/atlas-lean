/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapDefs3D
public import MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D

/-!
# Shared definitions for the curved vector thin-cap line (`BR-13c-1`)

The scalar thin-cap line (`ThinCapDefs3D`, pieces `A1` to `A7`) proves the cap estimate for the
geodesic X-ray transform of a curved metric. This file fixes the objects of its vector version,
for the transform of #1579 (`chordTransform g₁ DΦ₂`, with the flow-derivative weight `DΦ₂` and
`P_v u = g(v, v) u - 2 g(u, v) v`), and states the pieces that do not depend on the chart as
propositions. The plan is section "Vector version on a curved background" of
`THIN_CAP_HANDOFF.md`.

* `normAmp`: the weight between two points of one chord, normalized at the first one by the full
  `6 × 6` map `DΦ₂(q_z, τ)⁻¹`. The `3 × 3` velocity block can be singular (focal points); the flow
  derivative cannot.
* `ampEntry`, `vecAmp`: the scalar amplitudes `⟪eᵢ, P_v (normAmp (0, P_u eⱼ)).2⟫`, one for each
  sheet: the forward and the backward launch have different exits, so different normalizers.
* `ChordMaps`, `ChordMaps.IsChordOn`, `admPairs`: the chord between two points of a small ball,
  given by functions, and what it must satisfy on the pairs of small slope.
* `CollarGradInjectivityExit`: #1579's `CollarGradInjectivity`, with the exits on a larger
  sphere `S_{R'}`. At `R' = R` it is `CollarGradInjectivity` itself
  (`collarGradInjectivityExit_self`).
* `PerCapVanishing`: the conclusion on one cap, which `V6a` (global estimate) and `V5` (through a
  chart) both give.
* `V1Statement`, `V6aStatement`, `V6Statement`, `V7Statement`: the amplitude bounds, one cap from
  the estimate on the shell `r_c - 2η`, the glue (generic in the per-cap conclusion and the weight),
  and the rigidity theorem at `S_{R'}`.

The proved instances below check that each hypothesis a later piece discharges can hold at the
parameters that piece uses: the flat amplitude is exactly `δᵢⱼ` (`vecAmp_euclid`,
`ampBounds_vecAmp_euclid`); for the non-flat weight `e^τ · id` it is `e^{∓t} δᵢⱼ`, so the
normalization and the time of each sheet are tested too (`vecAmp_expWeight`); the lens cap
leaves a gap of depth `η` above `r_c - 2η` (`lensCap_gap`); and the hypotheses of
`V1Statement` and `V7Statement` other than the ones the pieces prove hold for the Euclidean
metric (`v1_hyps_euclid`, `v7_hyps_euclid`).

## Not stated here yet

`V2` (the vector cap form as a sum of two-sheet kernel forms), `V4` (the assembly) and `V5` (the
transfer from the chart) depend on the chart objects of `A5` and on #1606's chord integrand; they
are frozen in a second step. The Euclidean instance of the hypothesis of `V6aStatement`,
`VecLensCapCoercivity` at the shell `r_c - 2η`, is a separate piece.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120.
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1-95.
* G. P. Paternain, M. Salo, G. Uhlmann, H. Zhou, *The geodesic X-ray transform with matrix
  weights*, Amer. J. Math. 141 (2019).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecThinCapDefs3D

/-! ## Amplitudes -/

/-- The weight at the phase point `q'` and time `s`, normalized by the weight at `q` and time `τ`:
`DΦ₂(q, τ)⁻¹ ∘ DΦ₂(q', s)`. -/
def normAmp (DΦ₂ : Weight) (q : E3 × E3) (τ : ℝ) (q' : E3 × E3) (s : ℝ) :
    (E3 × E3) →L[ℝ] (E3 × E3) :=
  (DΦ₂ q τ).inverse ∘L DΦ₂ q' s

/-- The `(i, j)` entry of `u ↦ P_v (A (0, P_{v'} u)).2`, with `P` at the base points `z` and `y`. -/
def ampEntry (g : Form3D) (z v y v' : E3) (A : (E3 × E3) →L[ℝ] (E3 × E3)) (i j : Fin 3) : ℝ :=
  inner ℝ (EuclideanSpace.single i (1 : ℝ))
    (projP g z v (A (0, projP g y v' (EuclideanSpace.single j (1 : ℝ)))).2)

/-- The chord from `z` to `y`, given by functions of the pair `p = (z, y)`: the unit velocity at
`z`, the velocity at `y`, the time from `z` to `y`, and the time from a launch `(z, v)` to the
exit. Only `IsChordOn` ties them to geodesics; outside the pairs it names, `exitT` may be any
smooth extension of the exit time. -/
structure ChordMaps where
  vel : E3 × E3 → E3
  velAt : E3 × E3 → E3
  time : E3 × E3 → ℝ
  exitT : E3 → E3 → ℝ

open Classical in
/-- The scalar amplitude of entry `(i, j)` on the forward (`b = true`) or backward sheet. On the
backward sheet the launch is `-v`, the point `y` is reached at time `-t`, and the weight there is
taken at time `τ⁻ + t`. On the diagonal it is `δᵢⱼ` by convention. -/
def vecAmp (g : Form3D) (DΦ₂ : Weight) (c : ChordMaps) (b : Bool) (i j : Fin 3)
    (p : E3 × E3) : ℝ :=
  if p.1 = p.2 then (if i = j then 1 else 0) else
    ampEntry g p.1 ((if b then 1 else -1 : ℝ) • c.vel p) p.2 ((if b then 1 else -1 : ℝ) • c.velAt p)
      (normAmp DΦ₂ (p.1, (if b then 1 else -1 : ℝ) • c.vel p)
        (c.exitT p.1 ((if b then 1 else -1 : ℝ) • c.vel p))
        (p.2, (if b then 1 else -1 : ℝ) • c.velAt p)
        (c.exitT p.1 ((if b then 1 else -1 : ℝ) • c.vel p) - (if b then 1 else -1 : ℝ) * c.time p))
      i j

/-- The pairs of a ball whose displacement has slope at most `σ` against the normal
`z + d x₁` of the cap. These are the pairs the cap kernel sees for small `h`. -/
def admPairs (x₁ : E3) (d σ ρ : ℝ) : Set (E3 × E3) :=
  {p | p.1 ∈ ball x₁ ρ ∧ p.2 ∈ ball x₁ ρ ∧ p.1 ≠ p.2 ∧
    inner ℝ (p.1 + d • x₁) (p.2 - p.1) ^ 2 ≤ σ ^ 2 * ‖p.1 + d • x₁‖ ^ 2 * ‖p.2 - p.1‖ ^ 2}

/-- On the pairs `P`, the chord maps are those of a unit chord of the shell with both exits on
`S_{R'}`: it passes `z` at `t₀` with velocity `vel`, then `y` at `t₀ + time` with velocity
`velAt`, and the exit times of `(z, ±vel)` are `T ∓ t₀`. -/
def ChordMaps.IsChordOn (c : ChordMaps) (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R' : ℝ) (P : Set (E3 × E3)) : Prop :=
  ∀ p ∈ P, ∃ (γ γ' γ'' : ℝ → E3) (T t₀ : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R' T ∧
    ‖γ (-T)‖ = R' ∧ ‖γ T‖ = R' ∧ 0 < c.time p ∧ t₀ ∈ Icc (-T) T ∧
    t₀ + c.time p ∈ Icc (-T) T ∧ γ t₀ = p.1 ∧ γ' t₀ = c.vel p ∧ γ (t₀ + c.time p) = p.2 ∧
    γ' (t₀ + c.time p) = c.velAt p ∧ c.exitT p.1 (c.vel p) = T - t₀ ∧
    c.exitT p.1 (-c.vel p) = T + t₀

/-! ## Injectivity with exits on a larger sphere -/

/-- #1579's `CollarGradInjectivity` for the levels `r_c ∈ (r₀, R]`, with chords of the shell
`r₀ ≤ ‖x‖ ≤ R'` whose exits lie on `S_{R'}`. -/
def CollarGradInjectivityExit (g₁ : Form3D) (Dg₁ : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight)
    (r₀ R R' : ℝ) : Prop :=
  ∀ r_c ∈ Ioc r₀ R, ∃ δ > 0, ∃ δ' ∈ Ioc 0 δ, ∀ (h : E3 → ℝ) (w : E3 → E3),
    ContDiff ℝ 1 h →
    (∀ z, r_c ≤ ‖z‖ → h z = 0) →
    (∀ x ∈ outerShell3D r₀ R', ∀ u, g₁ x (w x) u = fderiv ℝ h x u) →
    (∀ (γ γ' γ'' : ℝ → E3) (T : ℝ), IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R' T →
      ‖γ (-T)‖ = R' → ‖γ T‖ = R' → (∀ t ∈ Icc (-T) T, r_c - δ ≤ ‖γ t‖) →
      chordTransform g₁ DΦ₂ w γ γ' T = 0) →
    ∀ x ∈ outerShell3D r₀ R', r_c - δ' ≤ ‖x‖ → ‖x‖ ≤ r_c → w x = 0

/-- At `R' = R` the exit version is #1579's hypothesis itself. -/
theorem collarGradInjectivityExit_self (g₁ : Form3D) (Dg₁ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (DΦ₂ : Weight) (r₀ R : ℝ) :
    CollarGradInjectivityExit g₁ Dg₁ DΦ₂ r₀ R R ↔ CollarGradInjectivity g₁ Dg₁ DΦ₂ r₀ R :=
  Iff.rfl

/-! ## The pieces, as propositions -/

/-- `V1` (`V1b` + `V1c`, with `V1a` as the input): for a `C⁴` pair `g₂ = e^{2f} g₁`, `f = 0`
off the ball of radius `r_c`, whose flow derivative is `C²` jointly for times `τ ≥ 0` (the form in
which #1623's `chord_DΦ₂_contDiff_two` gives it), at each point `p` of `S_{r_c}` there are chord
maps on a ball about `p`, true chords on the pairs of slope at most `σ`, whose amplitudes on both
sheets have the bounds of `A4` with diagonal value `δᵢⱼ`. The weight must be invertible for
`τ ≥ 0` (#1631's `isUnit_chord_DΦ₂`): `inverse` is `0` at a singular map, and #1579's package
fixes the acceleration only on the shell. Off those pairs the builder chooses the
extension of `exitT`; keeping the times `exitT ∓ time` nonnegative keeps it inside the input. -/
def V1Statement : Prop :=
  ∀ (f : E3 → ℝ) (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ r_c R' c₀ C M : ℝ), 0 < r₀ → r₀ < r_c → r_c < R' → 0 < c₀ → 0 < C → 0 ≤ M →
    ContDiff ℝ 4 g₁ → CollarMetricBounds g₁ Dg₁ r₀ R' c₀ C M → 3 / (2 * c₀) * M * R' < 1 →
    g₂ = conformalChange f g₁ → ContDiff ℝ 4 f → (∀ z, r_c ≤ ‖z‖ → f z = 0) →
    ∀ Fl : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R',
      ContDiffOn ℝ 2 (fun q : (E3 × E3) × ℝ => Fl.DΦ₂ q.1 q.2) (univ ×ˢ Ici 0) →
      (∀ q τ, 0 ≤ τ → IsUnit (Fl.DΦ₂ q τ)) →
      ∀ p : E3, ‖p‖ = r_c → ∀ d : ℝ, 0 < d → d ≤ 1 →
        ∃ (σ ρJ CJ : ℝ) (c : ChordMaps), 0 < σ ∧ 0 < ρJ ∧ 0 ≤ CJ ∧
          c.IsChordOn g₁ Dg₁ r₀ R' (admPairs p d σ ρJ) ∧
          ∀ (b : Bool) (i j : Fin 3),
            AmpBounds p ρJ CJ (if i = j then 1 else 0) (vecAmp g₁ Fl.DΦ₂ c b i j)

/-- The per-cap conclusion, on an open set `U` about a point of `S_{r_c}`: the `g`-gradient `w` of
a `C¹` function vanishing outside `‖z‖ < r_c`, whose transform vanishes on the chords (exits on
`S_{R'}`) that stay in `‖x‖ ≥ r_c - δ`, vanishes on `U ∩ {‖z‖ ≤ r_c}`. A per-cap estimate gives it
with `U` the positive-depth part of a cap: in global coordinates (`V6a`, a lens cap and `δ = 2η`)
or through a chart (`V5`, the preimage of a chart cap). -/
def PerCapVanishing (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight)
    (r₀ R' r_c δ : ℝ) (U : Set E3) : Prop :=
  ∀ (f : E3 → ℝ) (w : E3 → E3), ContDiff ℝ 1 f → (∀ z, r_c ≤ ‖z‖ → f z = 0) →
    (∀ x ∈ outerShell3D r₀ R', ∀ u, g x (w x) u = fderiv ℝ f x u) →
    (∀ (γ γ' γ'' : ℝ → E3) (T : ℝ), IsUnitShellGeodesic3D g Dg γ γ' γ'' r₀ R' T →
      ‖γ (-T)‖ = R' → ‖γ T‖ = R' → (∀ t ∈ Icc (-T) T, r_c - δ ≤ ‖γ t‖) →
      chordTransform g DΦ₂ w γ γ' T = 0) →
    ∀ z ∈ U, ‖z‖ ≤ r_c → w z = 0

/-- `V6a`: one cap in global coordinates. #1600's `grad_eq_zero_of_vecLensCapCoercivity` with the
estimate on the shell `r_c - 2η ≤ ‖x‖ ≤ R'` (a gap of depth `η` below the cap) instead of
`r_c - η`. With the Euclidean instance of the estimate it gives the flat per-cap conclusion. -/
def V6aStatement : Prop :=
  ∀ (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight) (r₀ R' c₀ C M K r_c d η : ℝ)
    (p : E3), 0 ≤ r₀ → 0 < c₀ → 0 < C → 0 ≤ M → CollarMetricBounds g Dg r₀ R' c₀ C M →
    WeightBoundedOnChords g Dg DΦ₂ r₀ R'
      ((1 + d) * R' / √(convexConst c₀ C M ((1 + d) * R'))) K → 0 ≤ K →
    r_c ≤ R' → 0 ≤ d → 0 < η → 2 * η ≤ r_c - r₀ → 3 / (2 * c₀) * M * ((1 + d) * R') < 1 →
    ‖p‖ = r_c → VecLensCapCoercivity g Dg DΦ₂ (r_c - 2 * η) R' p d r_c η →
    PerCapVanishing g Dg DΦ₂ r₀ R' r_c (2 * η) {z | 0 < capDepth p d r_c η z}

/-- `V6`: the glue, generic in the per-cap conclusion and in the weight. `PerCapVanishing` on an
open set about every point of every level `r_c ∈ (r₀, R]` gives injectivity with exits on
`S_{R'}`, through #1590's cover of a level by caps. The flat theorem is `V6a` plus the Euclidean
estimate plus this; the curved one is `V5` plus this. -/
def V6Statement : Prop :=
  ∀ (g : Form3D) (Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ) (DΦ₂ : Weight) (r₀ R R' : ℝ),
    0 < r₀ → r₀ < R → R ≤ R' →
    (∀ r_c ∈ Ioc r₀ R, ∀ p : E3, ‖p‖ = r_c → ∃ (δ : ℝ) (U : Set E3), 0 < δ ∧ δ ≤ r_c - r₀ ∧
      IsOpen U ∧ p ∈ U ∧ PerCapVanishing g Dg DΦ₂ r₀ R' r_c δ U) →
    CollarGradInjectivityExit g Dg DΦ₂ r₀ R R'

/-- `V7`: #1579's linear conformal rigidity, rewired at the exit sphere `S_{R'}`. The data are
still the lens data on `S_R`; the metrics, the flow and the convexity are taken on the larger shell
`r₀ ≤ ‖x‖ ≤ R'`, where `g₂ = g₁` beyond `S_R`. -/
def V7Statement : Prop :=
  ∀ (f : E3 → ℝ) (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ)
    (r₀ R R' c₀ C M c₀' C' M' : ℝ), 0 < r₀ → r₀ < R → R < R' → 0 < c₀ →
    CollarMetricBounds g₁ Dg₁ r₀ R' c₀ C M → CollarMetricBounds g₂ Dg₂ r₀ R' c₀' C' M' →
    3 / (2 * c₀) * M * R' < 1 → g₂ = conformalChange f g₁ → ContDiff ℝ 1 f →
    (∀ z, R ≤ ‖z‖ → f z = 0) → ∀ Fl : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R',
      SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R → CollarGradInjectivityExit g₁ Dg₁ Fl.DΦ₂ r₀ R R' →
      ∀ z ∈ outerShell3D r₀ R, f z = 0

/-! ## Instances: the hypotheses can hold at the parameters used -/

/-- The flat weight, as a linear equivalence of phase space. -/
def flatEquiv (τ : ℝ) : (E3 × E3) ≃L[ℝ] (E3 × E3) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ E3 E3).prod (ContinuousLinearMap.snd ℝ E3 E3) +
      τ • (ContinuousLinearMap.snd ℝ E3 E3).prod 0)
    ((ContinuousLinearMap.fst ℝ E3 E3).prod (ContinuousLinearMap.snd ℝ E3 E3) +
      (-τ) • (ContinuousLinearMap.snd ℝ E3 E3).prod 0)
    (fun q => by ext <;> simp) (fun q => by ext <;> simp)

lemma euclidChordFlow_DΦ₂ (r₀ R : ℝ) (q : E3 × E3) (τ : ℝ) :
    (euclidChordFlow r₀ R).DΦ₂ q τ = (flatEquiv τ : (E3 × E3) →L[ℝ] (E3 × E3)) := rfl

/-- For the flat weight, the normalized amplitude moves no velocity: `(normAmp (0, u)).2 = u`. -/
lemma normAmp_euclid_snd (r₀ R : ℝ) (q q' : E3 × E3) (τ s : ℝ) (u : E3) :
    (normAmp (euclidChordFlow r₀ R).DΦ₂ q τ q' s (0, u)).2 = u := by
  rw [normAmp, euclidChordFlow_DΦ₂, euclidChordFlow_DΦ₂, ContinuousLinearMap.inverse_equiv]
  simp [flatEquiv]

/-- `P_v` is linear. -/
lemma projP_smul (g : Form3D) (x v u : E3) (a : ℝ) : projP g x v (a • u) = a • projP g x v u := by
  simp only [projP, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  module

/-- `P_v` is an involution for a Euclidean unit vector. -/
lemma projP_euclid_projP {v : E3} (hv : ‖v‖ = 1) (x y u : E3) :
    projP euclid3D x v (projP euclid3D y v u) = u := by
  have hvv : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  change inner ℝ v v • (inner ℝ v v • u - (2 * inner ℝ u v) • v) -
    (2 * inner ℝ (inner ℝ v v • u - (2 * inner ℝ u v) • v) v) • v = u
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hvv]
  module

/-- **The flat amplitude is `δᵢⱼ`**, on both sheets, for chord maps whose velocities agree and are
unit. -/
theorem vecAmp_euclid (r₀ R : ℝ) (c : ChordMaps)
    (hc : ∀ p : E3 × E3, p.1 ≠ p.2 → c.velAt p = c.vel p ∧ ‖c.vel p‖ = 1) (b : Bool)
    (i j : Fin 3) (p : E3 × E3) :
    vecAmp euclid3D (euclidChordFlow r₀ R).DΦ₂ c b i j p = if i = j then 1 else 0 := by
  by_cases hp : p.1 = p.2
  · simp [vecAmp, hp]
  obtain ⟨h1, h2⟩ := hc p hp
  simp only [vecAmp, hp, ↓reduceIte]
  set σ : ℝ := if b then 1 else -1 with hσd
  have hσ : ‖σ • c.vel p‖ = 1 := by
    rw [norm_smul, h2, mul_one, hσd]; split_ifs <;> simp
  rw [ampEntry, normAmp_euclid_snd, h1, projP_euclid_projP hσ, EuclideanSpace.inner_single_left]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The flat amplitudes satisfy `V1`'s conclusion with `C_J = 0`, on every ball. -/
theorem ampBounds_vecAmp_euclid (r₀ R : ℝ) (c : ChordMaps)
    (hc : ∀ p : E3 × E3, p.1 ≠ p.2 → c.velAt p = c.vel p ∧ ‖c.vel p‖ = 1) (x₁ : E3) (ρ : ℝ)
    (b : Bool) (i j : Fin 3) :
    AmpBounds x₁ ρ 0 (if i = j then 1 else 0)
      (vecAmp euclid3D (euclidChordFlow r₀ R).DΦ₂ c b i j) := by
  have he : vecAmp euclid3D (euclidChordFlow r₀ R).DΦ₂ c b i j =
      fun _ => if i = j then 1 else 0 := funext (vecAmp_euclid r₀ R c hc b i j)
  rw [he]
  refine ⟨fun p _ _ _ => contDiffAt_const, fun p _ _ => by simp, fun p _ _ _ => by simp⟩

/-- A weight that is not flat: `DΦ₂(q, τ) = e^τ · id`. It tests the normalization and the time of
each sheet, which the flat weight cannot see (its velocity block is the identity). -/
def expWeight : Weight := fun _ τ => Real.exp τ • ContinuousLinearMap.id ℝ (E3 × E3)

/-- `expWeight` as a linear equivalence. -/
def expEquiv (τ : ℝ) : (E3 × E3) ≃L[ℝ] (E3 × E3) :=
  ContinuousLinearEquiv.equivOfInverse (Real.exp τ • ContinuousLinearMap.id ℝ (E3 × E3))
    (Real.exp (-τ) • ContinuousLinearMap.id ℝ (E3 × E3))
    (fun q => by simp [smul_smul, ← Real.exp_add])
    (fun q => by simp [smul_smul, ← Real.exp_add])

/-- For `expWeight` the amplitude is `e^{∓t} δᵢⱼ` on the forward and backward sheet, so it is `δᵢⱼ`
exactly at `t = 0` and its error is `O(t)`. -/
theorem vecAmp_expWeight (c : ChordMaps)
    (hc : ∀ p : E3 × E3, p.1 ≠ p.2 → c.velAt p = c.vel p ∧ ‖c.vel p‖ = 1) (b : Bool)
    (i j : Fin 3) (p : E3 × E3) (hp : p.1 ≠ p.2) :
    vecAmp euclid3D expWeight c b i j p =
      Real.exp (-((if b then 1 else -1 : ℝ) * c.time p)) * if i = j then 1 else 0 := by
  obtain ⟨h1, h2⟩ := hc p hp
  simp only [vecAmp, hp, ↓reduceIte]
  set σ : ℝ := if b then 1 else -1 with hσd
  have hσ : ‖σ • c.vel p‖ = 1 := by
    rw [norm_smul, h2, mul_one, hσd]; split_ifs <;> simp
  have hA : ∀ (q q' : E3 × E3) (τ s : ℝ) (u : E3),
      (normAmp expWeight q τ q' s (0, u)).2 = Real.exp (s - τ) • u := by
    intro q q' τ s u
    have : expWeight q τ = (expEquiv τ : (E3 × E3) →L[ℝ] (E3 × E3)) := rfl
    rw [normAmp, this, ContinuousLinearMap.inverse_equiv]
    simp [expEquiv, expWeight, smul_smul, ← Real.exp_add, sub_eq_add_neg]
  rw [ampEntry, hA, h1]
  have hP : projP euclid3D p.1 (σ • c.vel p)
      (Real.exp (c.exitT p.1 (σ • c.vel p) - σ * c.time p - c.exitT p.1 (σ • c.vel p)) •
        projP euclid3D p.2 (σ • c.vel p) (EuclideanSpace.single j 1)) =
      Real.exp (-(σ * c.time p)) • EuclideanSpace.single j (1 : ℝ) := by
    rw [show c.exitT p.1 (σ • c.vel p) - σ * c.time p - c.exitT p.1 (σ • c.vel p) =
      -(σ * c.time p) by ring]
    rw [projP_smul, projP_euclid_projP hσ]
  rw [hP, real_inner_smul_right, EuclideanSpace.inner_single_left]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The straight chord maps: direction and distance from `z` to `y`. -/
def flatChordMaps (exitT : E3 → E3 → ℝ) : ChordMaps where
  vel p := ‖p.2 - p.1‖⁻¹ • (p.2 - p.1)
  velAt p := ‖p.2 - p.1‖⁻¹ • (p.2 - p.1)
  time p := ‖p.2 - p.1‖
  exitT := exitT

lemma flatChordMaps_hyp (exitT : E3 → E3 → ℝ) (p : E3 × E3) (hp : p.1 ≠ p.2) :
    (flatChordMaps exitT).velAt p = (flatChordMaps exitT).vel p ∧
      ‖(flatChordMaps exitT).vel p‖ = 1 := by
  refine ⟨rfl, ?_⟩
  have : p.2 - p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hp)
  simp [flatChordMaps, norm_smul, this]

/-- **The gap.** A lens cap at `p ∈ S_r` lies above depth `η`: `r - η < ‖z‖`. So the shell
`r - 2η ≤ ‖x‖` of `V6aStatement` leaves a gap of depth `η` below the cap, unlike `r - η`. -/
theorem lensCap_gap {p z : E3} {d r η : ℝ} (hp : ‖p‖ = r) (hd : 0 ≤ d)
    (hz : z ∈ lensCap p d r η) : r - η < ‖z‖ := by
  have h1 := norm_add_le z (d • p)
  rw [norm_smul, Real.norm_of_nonneg hd, hp] at h1
  linarith [hz.2]

/-- The hypotheses of `V1Statement` other than the conclusion hold for the Euclidean metric with
`f = 0`, at every radius, with the flat flow package. -/
theorem v1_hyps_euclid (r₀ R' : ℝ) :
    ContDiff ℝ 4 euclid3D ∧ CollarMetricBounds euclid3D (fun _ _ _ => 0) r₀ R' 1 1 0 ∧
      3 / (2 * 1) * 0 * R' < 1 ∧ euclid3D = conformalChange (fun _ => 0) euclid3D ∧
      ContDiff ℝ 4 (fun _ : E3 => (0 : ℝ)) ∧
      ContDiffOn ℝ 2 (fun q : (E3 × E3) × ℝ => (euclidChordFlow r₀ R').DΦ₂ q.1 q.2)
        (univ ×ˢ Ici 0) ∧ ∀ q τ, 0 ≤ τ → IsUnit ((euclidChordFlow r₀ R').DΦ₂ q τ) := by
  refine ⟨contDiff_const, euclid_collarMetricBounds, by norm_num, ?_, contDiff_const, ?_,
    fun q τ _ => ⟨(flatEquiv τ).toUnit, rfl⟩⟩
  · funext z; simp [conformalChange]
  · exact (contDiff_const.add (contDiff_snd.smul contDiff_const)).contDiffOn

/-- The hypotheses of `V7Statement` other than `CollarGradInjectivityExit` (the output of `V6`)
hold for the Euclidean pair with `f = 0`. -/
theorem v7_hyps_euclid (r₀ R R' : ℝ) :
    CollarMetricBounds euclid3D (fun _ _ _ => 0) r₀ R' 1 1 0 ∧ 3 / (2 * 1) * 0 * R' < 1 ∧
      euclid3D = conformalChange (fun _ => 0) euclid3D ∧ ContDiff ℝ 1 (fun _ : E3 => (0 : ℝ)) ∧
      SameShellLensData euclid3D euclid3D (fun _ _ _ => 0) (fun _ _ _ => 0) r₀ R := by
  refine ⟨euclid_collarMetricBounds, by norm_num, ?_, contDiff_const,
    fun γ γ' γ'' T hγ _ _ => ⟨γ, γ', γ'', hγ, rfl, rfl, rfl, rfl⟩⟩
  funext z; simp [conformalChange]

end MathlibExt.Analysis.Scattering.VecThinCapDefs3D
