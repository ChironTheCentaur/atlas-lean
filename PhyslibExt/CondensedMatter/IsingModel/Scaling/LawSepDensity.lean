/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawStationary
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedDensity

/-!
# Separated Densities of the Limit Moments: Invariance and the Line-Centre Moment

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`reflection.tex`, `sec:regularity` (conclusion) and `angle.tex`, `sec:odd`: "Place the central
label at planar position zero and integrate its third coordinate against `f`. ... Its moment
`Q(θ)` is well defined by the analytic density."

Rung SD1 of the separated-block identity (`SepBlockIdentity`, `LawQiuBlocks`).

* `IsSepDensity hd k S` (with `sepSet`, `SepProdTest` of `SeparatedDensity`): `S` is continuous
  on the separated configurations and represents every limit moment of `δ`-separated tests,
  `isingMoment hd k A t = ∫ x, S x * ∏ i, t i (x i)`. Only continuity is asked: this is order `0`
  of `SeparatedDensity` (bridge `exists_isSepDensity_of_separatedDensity`). The planar offsets of
  `sec:odd` only translate tests, so their derivatives land on the tests after a change of
  variables, never on `S`.
* `eq_zero_of_integral_tents`: a continuous function on `sepSet` that integrates to zero
  against every product of small tents is zero there (density uniqueness).
* `IsSepDensity.comp_isometry`: **invariance of `S` under any measure-preserving isometry of
  `ℝ^d` that leaves the limit moments unchanged**, `S (φ ∘ x) = S x` on `sepSet`;
  `IsSepDensity.translate`: the instance of real translations (from `isingMoment_translate`).
  Nothing about `S` beyond `IsSepDensity` is assumed: invariance is derived.
* `PlanarFrame`, `PlanarFrame.perp`, `lineMoment`: the planar frame `(L, Y; e, u)` of the block,
  the projection onto the axis `{L = Y = 0}`, and the line-centre moment: the centre slot of `S`
  is read at `perp z` and integrated against the planar profile `ρ (L z, Y z) f z`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Metric
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.SepDensity

variable {d : ℕ}

/-! ## Separated densities -/

/-- **A separated density of order `k`** of the limit moments (the continuity and representation
clauses of `SeparatedDensity`, i.e. its order `0`): continuous on the separated configurations and
representing every limit moment of `δ`-separated tests in boxes. -/
def IsSepDensity [MomentScales d] (hd : 2 < d) (k : ℕ) (S : (Fin k → Fin d → ℝ) → ℝ) : Prop :=
  ContinuousOn S (sepSet d k) ∧ ∀ δ : ℝ, 0 < δ → ∀ A : Fin k → ℕ, (∀ i, 1 ≤ A i) →
    ∀ t : Fin k → (Fin d → ℝ) → ℝ, SepProdTest δ t → (∀ i, SupportedIn (A i : ℝ) (t i)) →
      isingMoment hd k A t = ∫ x, S x * ∏ i, t i (x i)

/-- **The bridge**: a separated density of any order `r` gives one in the sense of
`IsSepDensity`. -/
theorem exists_isSepDensity_of_separatedDensity [MomentScales d] {hd : 2 < d} {r k : ℕ}
    (h : SeparatedDensity hd r k) : ∃ S, IsSepDensity hd k S :=
  let ⟨S, h1, h2, _⟩ := h
  ⟨S, h1, h2⟩

/-! ## Tents -/

/-- The tent `y ↦ max 0 (r - dist y p)`. -/
noncomputable def tent (p : Fin d → ℝ) (r : ℝ) (y : Fin d → ℝ) : ℝ := max 0 (r - dist y p)

theorem continuous_tent (p : Fin d → ℝ) (r : ℝ) : Continuous (tent p r) :=
  continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))

theorem tent_nonneg (p : Fin d → ℝ) (r : ℝ) (y : Fin d → ℝ) : 0 ≤ tent p r y := le_max_left _ _

theorem tent_ne_zero_iff {p : Fin d → ℝ} {r : ℝ} {y : Fin d → ℝ} :
    tent p r y ≠ 0 ↔ dist y p < r := by
  rw [tent]
  constructor
  · intro h
    by_contra h'
    exact h (max_eq_left (by linarith [not_lt.1 h']))
  · intro h h0
    have : r - dist y p ≤ 0 := h0 ▸ le_max_right _ _
    linarith

theorem tent_supportedIn (p : Fin d → ℝ) {r : ℝ} :
    SupportedIn ((⌈‖p‖ + r⌉₊ + 1 : ℕ) : ℝ) (tent p r) := by
  intro y hy i
  have h1 := tent_ne_zero_iff.1 hy
  have h2 : |y i| ≤ ‖y‖ := by
    have := norm_le_pi_norm y i; rwa [Real.norm_eq_abs] at this
  have h3 : ‖y‖ ≤ ‖p‖ + dist y p := by
    rw [dist_eq_norm]
    have := norm_sub_norm_le y p
    linarith
  have h4 := Nat.le_ceil (‖p‖ + r)
  push_cast
  linarith

theorem tent_comp_symm (φ : (Fin d → ℝ) ≃ᵢ (Fin d → ℝ)) (p : Fin d → ℝ) (r : ℝ) :
    (fun y => tent p r (φ.symm y)) = tent (φ p) r := by
  funext y
  rw [tent, tent, ← φ.dist_eq (φ.symm y) p, φ.apply_symm_apply]

/-- The product of tents at the points of `x₀`. -/
noncomputable def tentProd {k : ℕ} (x₀ : Fin k → Fin d → ℝ) (r : ℝ) (x : Fin k → Fin d → ℝ) : ℝ :=
  ∏ i, tent (x₀ i) r (x i)

theorem tentProd_ne_zero_iff {k : ℕ} {x₀ x : Fin k → Fin d → ℝ} {r : ℝ} (hr : 0 < r) :
    tentProd x₀ r x ≠ 0 ↔ x ∈ ball x₀ r := by
  rw [tentProd, Finset.prod_ne_zero_iff, mem_ball, dist_pi_lt_iff hr]
  simp [tent_ne_zero_iff]

theorem tentProd_nonneg {k : ℕ} (x₀ x : Fin k → Fin d → ℝ) (r : ℝ) : 0 ≤ tentProd x₀ r x :=
  Finset.prod_nonneg fun _ _ => tent_nonneg _ _ _

theorem continuous_tentProd {k : ℕ} (x₀ : Fin k → Fin d → ℝ) (r : ℝ) :
    Continuous (tentProd x₀ r) :=
  continuous_finsetProd _ fun i _ => (continuous_tent _ _).comp (continuous_apply i)

theorem tsupport_tentProd_subset {k : ℕ} (x₀ : Fin k → Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    tsupport (tentProd x₀ r) ⊆ closedBall x₀ r := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  exact ball_subset_closedBall ((tentProd_ne_zero_iff hr).1 hx)

/-- Tents at the points of a configuration whose points are `> 3r` apart are `r`-separated. -/
theorem sepTests_tent {k : ℕ} {x₀ : Fin k → Fin d → ℝ} {r : ℝ}
    (hsep : ∀ i j, i ≠ j → 3 * r < dist (x₀ i) (x₀ j)) :
    SepProdTest r (fun i => tent (x₀ i) r) := by
  refine ⟨fun i => continuous_tent _ _, fun i j hij y y' hy hy' => ?_⟩
  have h1 := tent_ne_zero_iff.1 hy
  have h2 := tent_ne_zero_iff.1 hy'
  have h3 := hsep i j hij
  have h4 := dist_triangle4 (x₀ i) y y' (x₀ j)
  rw [dist_comm (x₀ i) y] at h4
  linarith

/-! ## Uniqueness of the density -/

/-- A function continuous on an open set `U` and vanishing off a compact subset of `U` is
integrable. -/
theorem integrable_of_tsupport {k : ℕ} {U : Set (Fin k → Fin d → ℝ)} (hU : IsOpen U)
    {g : (Fin k → Fin d → ℝ) → ℝ} (hg : ContinuousOn g U) {K : Set (Fin k → Fin d → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hsupp : tsupport g ⊆ K) : Integrable g := by
  have hc : Continuous g := hg.continuous_of_tsupport_subset hU (hsupp.trans hKU)
  exact hc.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport g) hsupp)

/-- **Density uniqueness**: a function continuous on `sepSet` whose integral against every
product of small tents at a separated configuration vanishes is zero on `sepSet`. -/
theorem eq_zero_of_integral_tents {k : ℕ} {g : (Fin k → Fin d → ℝ) → ℝ}
    (hg : ContinuousOn g (sepSet d k))
    (h0 : ∀ x₀ ∈ sepSet d k, ∀ r > 0, closedBall x₀ r ⊆ sepSet d k →
      (∀ i j, i ≠ j → 3 * r < dist (x₀ i) (x₀ j)) → ∫ x, g x * tentProd x₀ r x = 0)
    {x₀ : Fin k → Fin d → ℝ} (hx₀ : x₀ ∈ sepSet d k) : g x₀ = 0 := by
  by_contra hne
  set g' : (Fin k → Fin d → ℝ) → ℝ := fun x => g x₀ * g x with hg'
  have hpos : 0 < g' x₀ := by simp only [hg']; exact mul_self_pos.2 hne
  have hcont : ContinuousAt g' x₀ :=
    (continuousOn_const.mul hg).continuousAt (sepSet_isOpen.mem_nhds hx₀)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.eventually (lt_mem_nhds hpos)).and (sepSet_isOpen.mem_nhds hx₀))
  -- choose the tent radius
  have hlin : ∀ a : ℝ, Tendsto (fun r : ℝ => a * r) (𝓝[>] 0) (𝓝 0) := fun a => by
    have h : Tendsto (fun r : ℝ => a * r) (𝓝 0) (𝓝 (a * 0)) := tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ 2 * r < ε ∧
      ∀ i j, i ≠ j → 3 * r < dist (x₀ i) (x₀ j) := by
    refine (eventually_mem_nhdsWithin.mono fun r (hr : r ∈ Set.Ioi (0 : ℝ)) => (hr : 0 < r)).and
      ((Filter.Eventually.and ?_ ?_))
    · exact (hlin 2).eventually (gt_mem_nhds hε)
    · refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · have hd0 : 0 < dist (x₀ i) (x₀ j) := dist_pos.2 (hx₀ hij)
        exact ((hlin 3).eventually (gt_mem_nhds hd0)).mono fun r hr _ => hr
  obtain ⟨r, hr0, hrε, hrsep⟩ := hev.exists
  have hcl : closedBall x₀ r ⊆ ball x₀ ε :=
    closedBall_subset_ball (by linarith)
  have hclU : closedBall x₀ r ⊆ sepSet d k := fun x hx => (hball (hcl hx)).2
  have hint0 := h0 x₀ hx₀ r hr0 hclU hrsep
  -- the integral of g' * tents is positive
  have hsupp : tsupport (fun x => g' x * tentProd x₀ r x) ⊆ closedBall x₀ r :=
    (tsupport_mul_subset_right).trans (tsupport_tentProd_subset x₀ hr0)
  have hInt : Integrable (fun x => g' x * tentProd x₀ r x) :=
    integrable_of_tsupport sepSet_isOpen
      ((continuousOn_const.mul hg).mul (continuous_tentProd x₀ r).continuousOn)
      (isCompact_closedBall x₀ r) hclU hsupp
  have hnn : 0 ≤ fun x => g' x * tentProd x₀ r x := by
    intro x
    by_cases hx : x ∈ ball x₀ r
    · exact mul_nonneg (hball (hcl (ball_subset_closedBall hx))).1.le (tentProd_nonneg _ _ _)
    · have : tentProd x₀ r x = 0 := by
        by_contra h; exact hx ((tentProd_ne_zero_iff hr0).1 h)
      simp [this]
  have hsupp_eq : Function.support (fun x => g' x * tentProd x₀ r x) = ball x₀ r := by
    ext x
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨-, h⟩; exact (tentProd_ne_zero_iff hr0).1 h
    · intro hx
      exact ⟨(hball (hcl (ball_subset_closedBall hx))).1.ne', (tentProd_ne_zero_iff hr0).2 hx⟩
  have hposI : 0 < ∫ x, g' x * tentProd x₀ r x := by
    rw [integral_pos_iff_support_of_nonneg hnn hInt, hsupp_eq]
    exact measure_ball_pos _ _ hr0
  have : ∫ x, g' x * tentProd x₀ r x = g x₀ * ∫ x, g x * tentProd x₀ r x := by
    rw [← integral_const_mul]; congr 1; funext x; simp only [hg']; ring
  rw [this, hint0, mul_zero] at hposI
  exact lt_irrefl _ hposI

/-! ## Invariance of the density -/

variable {hd : 2 < d} {k : ℕ} {S : (Fin k → Fin d → ℝ) → ℝ}

theorem comp_mem_sepSet (φ : (Fin d → ℝ) ≃ᵢ (Fin d → ℝ)) {x : Fin k → Fin d → ℝ}
    (hx : x ∈ sepSet d k) : (fun i => φ (x i)) ∈ sepSet d k :=
  fun _ _ hij h => hx hij (φ.injective h)

/-- **Invariance of a separated density** under a measure-preserving isometry `φ` of `ℝ^d` that
leaves the limit moments unchanged: `S (φ ∘ x) = S x` on the separated configurations. -/
theorem IsSepDensity.comp_isometry [MomentScales d]
    (hS : IsSepDensity hd k S) (φ : (Fin d → ℝ) ≃ᵢ (Fin d → ℝ))
    (hφ : MeasurePreserving φ volume volume)
    (hmom : ∀ (t : Fin k → (Fin d → ℝ) → ℝ) (A A' : Fin k → ℕ), (∀ i, Continuous (t i)) →
      (∀ i, 1 ≤ A i) → (∀ i, 1 ≤ A' i) → (∀ i, SupportedIn (A i : ℝ) (t i)) →
      (∀ i, SupportedIn (A' i : ℝ) (fun y => t i (φ.symm y))) →
      isingMoment hd k A' (fun i y => t i (φ.symm y)) = isingMoment hd k A t)
    {x : Fin k → Fin d → ℝ} (hx : x ∈ sepSet d k) : S (fun i => φ (x i)) = S x := by
  set Φ : (Fin k → Fin d → ℝ) → (Fin k → Fin d → ℝ) := fun x i => φ (x i) with hΦ
  have hΦmp : MeasurePreserving Φ volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume) fun _ => hφ
  have hΦemb : MeasurableEmbedding Φ :=
    (MeasurableEquiv.piCongrRight fun _ => φ.toHomeomorph.toMeasurableEquiv).measurableEmbedding
  have hΦU : ∀ x ∈ sepSet d k, Φ x ∈ sepSet d k := fun x hx => comp_mem_sepSet φ hx
  have hcontΦ : ContinuousOn (fun x => S (Φ x)) (sepSet d k) :=
    hS.1.comp (continuous_pi fun i => φ.continuous.comp (continuous_apply i)).continuousOn hΦU
  have key := eq_zero_of_integral_tents (g := fun x => S (Φ x) - S x)
    (hcontΦ.sub hS.1) ?_ hx
  · exact sub_eq_zero.1 key
  intro x₀ hx₀ r hr hclU hsep
  have hsepT := sepTests_tent hsep
  have hA1 : ∀ i, 1 ≤ ⌈‖x₀ i‖ + r⌉₊ + 1 := fun _ => by omega
  have hA1' : ∀ i, 1 ≤ ⌈‖φ (x₀ i)‖ + r⌉₊ + 1 := fun _ => by omega
  -- the moment of the tents and of the moved tents
  have hrep := hS.2 r hr _ hA1 _ hsepT fun i => tent_supportedIn (x₀ i)
  have hsepT' : SepProdTest r (fun i y => tent (x₀ i) r (φ.symm y)) := by
    refine ⟨fun i => (continuous_tent _ _).comp φ.symm.continuous, fun i j hij y y' hy hy' => ?_⟩
    have := hsepT.2 i j hij _ _ hy hy'
    rwa [φ.symm.dist_eq] at this
  have hsupp' : ∀ i, SupportedIn ((⌈‖φ (x₀ i)‖ + r⌉₊ + 1 : ℕ) : ℝ)
      (fun y => tent (x₀ i) r (φ.symm y)) := fun i => by
    rw [tent_comp_symm]; exact tent_supportedIn _
  have hrep' := hS.2 r hr _ hA1' _ hsepT' hsupp'
  have hm := hmom (fun i => tent (x₀ i) r) _ _ (fun i => continuous_tent _ _) hA1 hA1'
    (fun i => tent_supportedIn (x₀ i)) hsupp'
  rw [hrep', hrep] at hm
  -- change of variables `x = Φ x'`
  have hcov : ∫ x, S x * ∏ i, tent (x₀ i) r (φ.symm (x i)) =
      ∫ x, S (Φ x) * tentProd x₀ r x := by
    rw [← hΦmp.integral_comp hΦemb]
    congr 1; funext x
    simp only [hΦ, tentProd, φ.symm_apply_apply]
  rw [hcov] at hm
  -- integrability of both pieces
  have hsuppT : tsupport (tentProd x₀ r) ⊆ closedBall x₀ r := tsupport_tentProd_subset x₀ hr
  have hI1 : Integrable fun x => S (Φ x) * tentProd x₀ r x :=
    integrable_of_tsupport sepSet_isOpen
      (hcontΦ.mul (continuous_tentProd x₀ r).continuousOn) (isCompact_closedBall x₀ r) hclU
      (tsupport_mul_subset_right.trans hsuppT)
  have hI2 : Integrable fun x => S x * tentProd x₀ r x :=
    integrable_of_tsupport sepSet_isOpen
      (hS.1.mul (continuous_tentProd x₀ r).continuousOn) (isCompact_closedBall x₀ r) hclU
      (tsupport_mul_subset_right.trans hsuppT)
  have : (fun x => (S (Φ x) - S x) * tentProd x₀ r x) =
      fun x => S (Φ x) * tentProd x₀ r x - S x * tentProd x₀ r x := by
    funext x; ring
  rw [this, integral_sub hI1 hI2]
  simp only [tentProd] at hm ⊢
  rw [hm, sub_self]

/-- **Real-translation invariance of a separated density**: `S (x + c) = S x` on `sepSet`, from
`isingMoment_translate` (#1185). -/
theorem IsSepDensity.translate [MomentScales d] (hS : IsSepDensity hd k S) (c : Fin d → ℝ)
    {x : Fin k → Fin d → ℝ} (hx : x ∈ sepSet d k) : S (fun i => x i + c) = S x := by
  have h := hS.comp_isometry (IsometryEquiv.addRight c) (measurePreserving_add_right volume c)
    ?_ hx
  · simpa using h
  intro t A A' ht hA hA' hs hs'
  have hs'' : ∀ i, SupportedIn (A' i : ℝ) (fun z => t i (z - c)) := fun i z hz => by
    have := hs' i z (by simpa [sub_eq_add_neg] using hz); exact this
  have hsupp : ∀ i, SupportedIn ((∑ j, A j : ℕ) : ℝ) (t i) := fun i => by
    have h1 : A i ≤ ∑ j, A j :=
      Finset.single_le_sum (f := fun j => A j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (A i : ℝ) ≤ ((∑ j, A j : ℕ) : ℝ) := by exact_mod_cast h1
    exact (hs i).mono h2
  have := isingMoment_translate hd ht (Nat.cast_nonneg _) (norm_nonneg c) hsupp c
    (fun j => by have := norm_le_pi_norm c j; rwa [Real.norm_eq_abs] at this) hA hA' hs hs''
  have e : (fun i y => t i ((IsometryEquiv.addRight c).symm y)) = fun i z => t i (z - c) := by
    funext i y; simp [sub_eq_add_neg]
  rw [e]; exact this

/-! ## The planar frame and the line-centre moment -/

/-- The planar frame of Qiu's block: the normal `L` and tangential `Y` coordinates (linear), with
the dual directions `e` (normal) and `u` (tangential). -/
structure PlanarFrame (d : ℕ) where
  /-- The normal coordinate. -/
  L : (Fin d → ℝ) →ₗ[ℝ] ℝ
  /-- The tangential coordinate. -/
  Y : (Fin d → ℝ) →ₗ[ℝ] ℝ
  /-- The normal direction. -/
  e : Fin d → ℝ
  /-- The tangential direction. -/
  u : Fin d → ℝ
  L_e : L e = 1
  L_u : L u = 0
  Y_e : Y e = 0
  Y_u : Y u = 1

/-- The projection onto the axis `{L = Y = 0}` along the plane `span {e, u}`. -/
def PlanarFrame.perp (P : PlanarFrame d) (z : Fin d → ℝ) : Fin d → ℝ :=
  z - P.L z • P.e - P.Y z • P.u

theorem PlanarFrame.L_perp (P : PlanarFrame d) (z : Fin d → ℝ) : P.L (P.perp z) = 0 := by
  simp [PlanarFrame.perp, P.L_e, P.L_u]

theorem PlanarFrame.Y_perp (P : PlanarFrame d) (z : Fin d → ℝ) : P.Y (P.perp z) = 0 := by
  simp [PlanarFrame.perp, P.Y_e, P.Y_u]

/-- The planar part `L z • e + Y z • u` plus the axis part is `z`. -/
theorem PlanarFrame.perp_add (P : PlanarFrame d) (z : Fin d → ℝ) :
    P.perp z + (P.L z • P.e + P.Y z • P.u) = z := by
  simp only [PlanarFrame.perp]; abel

/-- The centre slot `k₁` of a configuration `Fin (k₁ + (1 + k₂))`. -/
def centreIdx (k₁ k₂ : ℕ) : Fin (k₁ + (1 + k₂)) := Fin.natAdd k₁ (Fin.castAdd k₂ 0)

/-- The test list of a line-centred configuration: the left tests `gm`, the planar profile
`ρ (L z, Y z) f z` in the centre slot, the right tests `gp`. -/
noncomputable def lineTests (P : PlanarFrame d) {k₁ k₂ : ℕ} (gm : Fin k₁ → (Fin d → ℝ) → ℝ)
    (gp : Fin k₂ → (Fin d → ℝ) → ℝ) (ρ : ℝ × ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) :
    Fin (k₁ + (1 + k₂)) → (Fin d → ℝ) → ℝ :=
  Fin.append gm (Fin.append (fun _ => fun z => ρ (P.L z, P.Y z) * f z) gp)

/-- **The line-centre moment** (Qiu `sec:odd`): the centre slot of `S` is read on the axis,
at `perp z`, and `z` is integrated against the planar profile `ρ (L z, Y z) f z`; the outer
slots carry the tests `gm`, `gp`. For `f` constant along the plane on the support of `ρ`, this
is `(∫ ρ) ·` the moment of the configuration with the centre smeared along the axis only. -/
noncomputable def lineMoment (P : PlanarFrame d) {k₁ k₂ : ℕ}
    (S : (Fin (k₁ + (1 + k₂)) → Fin d → ℝ) → ℝ) (gm : Fin k₁ → (Fin d → ℝ) → ℝ)
    (gp : Fin k₂ → (Fin d → ℝ) → ℝ) (ρ : ℝ × ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x, S (Function.update x (centreIdx k₁ k₂) (P.perp (x (centreIdx k₁ k₂)))) *
    ∏ i, lineTests P gm gp ρ f i (x i)

/-- **Qiu's `Q`**: the line-centre moment of the configuration at angle `θ`, for outer test
lists `gm θ`, `gp θ` (the rotated, reflected and shifted outer tests). -/
noncomputable def lineQ (P : PlanarFrame d) {k₁ k₂ : ℕ}
    (S : (Fin (k₁ + (1 + k₂)) → Fin d → ℝ) → ℝ) (gm : ℝ → Fin k₁ → (Fin d → ℝ) → ℝ)
    (gp : ℝ → Fin k₂ → (Fin d → ℝ) → ℝ) (ρ : ℝ × ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) (θ : ℝ) : ℂ :=
  (lineMoment P S (gm θ) (gp θ) ρ f : ℂ)

end StatMech.Ising.Scaling.Law.SepBlock
