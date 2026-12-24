/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.MirrorSum
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawPairingHalf
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSCharts
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TruncatedCharts
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumTransferSymmetry

/-!
# One Hilbert Space for Every Frame on the Law Side

`TruncatedCharts.eq_one_of_truncations` (eq. `(one)` of Z. Qiu, *Universal rotational invariance
of three-dimensional spin models*, arXiv:2612.26587, `sec:odd`) fixes ONE Hilbert space `E` for the
chart data `P α k L : ChartPairing E …` of every frame `α ∈ (π/4)ℤ`. The law-side chart data of
`LawPairing.lawChartPairing` live on the reflection space `lawE F` of one mirror, and different
frames reflect in different mirrors. This file moves chart data between Hilbert spaces without
changing the chart function:

* `map_sqrt`: a star-algebra homomorphism of C⋆-algebras commutes with `CFC.sqrt` on `0 ≤ a`.
* `ChartPairing.mapₗᵢₑ e P`: transport of chart data along a linear isometry equivalence
  `e : E ≃ₗᵢ[ℂ] E'` (pairing `B(e⁻¹·, e⁻¹·)`, slab actions `e ∘ D n ∘ e⁻¹`, vectors `e ∘ W`), with
  `pairing_mapₗᵢₑ : (P.mapₗᵢₑ e).pairing = P.pairing`.
* `ChartPairing.toSum i P`: chart data on a summand `E i` as chart data on the `ℓ²` direct sum
  `PiLp 2 E` (pairing `B(xᵢ, yᵢ)`, slab actions `diag (Pi.single i (D n))`, vectors `inj i ∘ W`),
  with `pairing_toSum : (P.toSum i).pairing = P.pairing`.

* `ChartPairing.weaken`: the same chart data with larger constants `Cm, C₀, C₁` (so both mirror
  classes can share one set of constants).
* `framesP`, `framesP_cauchy`, `framesP_real`: `hcauchy` and `hreal` for every frame `α ∈ (π/4)ℤ`
  from the frames `0` and `π/4`, given `Q (θ + π/2) = Q θ`.
* `configQ`, `periodic_configQ`: Qiu's `Q(θ)` (the moment of the whole configuration rotated by
  `R_θ`, `R_θ f = f ∘ qRot i j (-θ)` as in #1176) has real period `π/2` (cubic symmetry,
  `IsMomentLimit.signedPerm_invariant`); `periodic_rotMoment` is the general form.

Both constructions keep the pairing and the outer vectors independent of the slab actions
(`mapₗᵢₑ_B`, `toSum_Wm`, … are `rfl`), so a truncation family `L ↦ (P L).toSum i` still has
literally the same `B`, `Wm`, `Wp` for every `L`, and the hypotheses `hcauchy`, `hreal` of
`eq_one_of_truncations` transfer verbatim through `pairing_mapₗᵢₑ` and `pairing_toSum`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.LawMirrorSum

open Complex Set
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.MirrorSum

/-! ## Square roots and star-algebra homomorphisms -/

section Sqrt

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **A star-algebra homomorphism of C⋆-algebras commutes with the square root** of a positive
element. -/
theorem map_sqrt (φ : A →⋆ₐ[ℂ] B) {a : A} (ha : 0 ≤ a) :
    CFC.sqrt (φ a) = φ (CFC.sqrt a) := by
  have h0 : 0 ≤ φ (CFC.sqrt a) := by
    have := OrderHomClass.mono φ (CFC.sqrt_nonneg a)
    rwa [map_zero] at this
  refine CFC.sqrt_unique ?_ h0
  rw [← map_mul, CFC.sqrt_mul_sqrt_self a ha]

/-- `slabAbs` through a star-algebra homomorphism of operator algebras. -/
theorem map_sqrt_star_mul_self (φ : A →⋆ₐ[ℂ] B) (D : A) :
    CFC.sqrt (star (φ D) * φ D) = φ (CFC.sqrt (star D * D)) := by
  rw [← map_star, ← map_mul]
  exact map_sqrt φ (star_mul_self_nonneg D)

end Sqrt

end StatMech.Ising.Scaling.LawMirrorSum

namespace StatMech.Ising.Scaling.OddOrder.ChartPairing

open Complex Set
open StatMech.Ising.Scaling.MirrorSum StatMech.Ising.Scaling.LawMirrorSum

variable {μ a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ}

/-! ## Transport along a linear isometry equivalence -/

section Map

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']

/-- The pulled-back pairing `B(e⁻¹ u, e⁻¹ v)`. -/
noncomputable def pullB (B : E →L[ℂ] E →L[ℂ] ℂ) (g : E' →L[ℂ] E) : E' →L[ℂ] E' →L[ℂ] ℂ :=
  B.bilinearComp g g

omit [CompleteSpace E] [CompleteSpace E'] in
theorem norm_pullB_le (B : E →L[ℂ] E →L[ℂ] ℂ) (hB : ‖B‖ ≤ 1) (g : E' →L[ℂ] E)
    (hg : ∀ u, ‖g u‖ ≤ ‖u‖) : ‖pullB B g‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun u v => ?_
  change ‖B (g u) (g v)‖ ≤ _
  calc ‖B (g u) (g v)‖ ≤ ‖B‖ * ‖g u‖ * ‖g v‖ := B.le_opNorm₂ _ _
    _ ≤ 1 * ‖u‖ * ‖v‖ := by gcongr; exacts [hg u, hg v]

/-- **Chart data transported along a linear isometry equivalence** `e : E ≃ₗᵢ[ℂ] E'`. -/
noncomputable def mapₗᵢₑ (e : E ≃ₗᵢ[ℂ] E') (P : ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁) :
    ChartPairing E' μ a₀ K₀ Y N M Cm C₀ C₁ where
  B := pullB P.B (e.symm : E' →L[ℂ] E)
  norm_B := norm_pullB_le P.B P.norm_B _ fun u => (e.symm.norm_map u).le
  D n := e.conjStarAlgEquiv (P.D n)
  Wm p z := e (P.Wm p z)
  Wp q z := e (P.Wp q z)
  hWm p := (e : E →L[ℂ] E').differentiable.comp_differentiableOn (P.hWm p)
  norm_Wm p z hz := by
    rw [e.norm_map]; exact P.norm_Wm p z hz
  hWp q := ((e : E →L[ℂ] E').differentiable.diffContOnCl (s := univ)).comp (P.hWp q)
    (mapsTo_univ _ _)
  norm_Wp q z hre him := by
    rw [e.norm_map]; exact P.norm_Wp q z hre him
  cost_real n q x hx := by
    have h : slabAbs (e.conjStarAlgEquiv (P.D n)) = e.conjStarAlgEquiv (slabAbs (P.D n)) :=
      map_sqrt_star_mul_self e.conjStarAlgEquiv.toStarAlgHom (P.D n)
    rw [h, ← map_pow]
    change ‖e.conjStarAlgEquiv ((slabAbs (P.D n)) ^ N) (e (P.Wp q x))‖ ≤ _
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply,
      e.norm_map]
    exact P.cost_real n q x hx

variable (e : E ≃ₗᵢ[ℂ] E') (P : ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁)

@[simp] theorem mapₗᵢₑ_B : (P.mapₗᵢₑ e).B = pullB P.B (e.symm : E' →L[ℂ] E) := rfl
@[simp] theorem mapₗᵢₑ_D (n : ℤ × ℤ) : (P.mapₗᵢₑ e).D n = e.conjStarAlgEquiv (P.D n) := rfl
@[simp] theorem mapₗᵢₑ_Wm (p : ℤ × ℤ) (z : ℂ) : (P.mapₗᵢₑ e).Wm p z = e (P.Wm p z) := rfl
@[simp] theorem mapₗᵢₑ_Wp (q : ℤ × ℤ) (z : ℂ) : (P.mapₗᵢₑ e).Wp q z = e (P.Wp q z) := rfl

theorem term_mapₗᵢₑ (p q : ℤ × ℤ) (z : ℂ) : (P.mapₗᵢₑ e).term p q z = P.term p q z := by
  change P.B (e.symm (e (P.Wm p z))) (e.symm (e (P.D (p + q) (e.symm (e (P.Wp q z)))))) = _
  simp only [LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- **Transport does not change the chart function.** -/
theorem pairing_mapₗᵢₑ : (P.mapₗᵢₑ e).pairing = P.pairing := by
  funext z
  simp only [pairing, term_mapₗᵢₑ]

end Map

/-! ## A summand of the direct sum -/

section Sum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

omit [DecidableEq ι] [∀ i, CompleteSpace (E i)] in
theorem norm_proj_apply_le (i : ι) (x : PiLp 2 E) : ‖PiLp.proj 2 (𝕜 := ℂ) E i x‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x i

omit [Fintype ι] [∀ i, CompleteSpace (E i)] in
theorem proj_inj (i : ι) (v : E i) : PiLp.proj 2 (𝕜 := ℂ) E i (inj i v) = v := by
  change (inj (E := E) i v) i = v
  rw [inj_apply, PiLp.single_eq_same]

/-- The slab action of a summand: `diag (Pi.single i D)`. -/
noncomputable def sumD (i : ι) (D : E i →L[ℂ] E i) : PiLp 2 E →L[ℂ] PiLp 2 E :=
  diag (Pi.single (M := fun j => E j →L[ℂ] E j) i D)

theorem slabAbs_sumD_pow_inj (i : ι) (D : E i →L[ℂ] E i) (N : ℕ) (v : E i) :
    ((slabAbs (sumD i D)) ^ N : PiLp 2 E →L[ℂ] PiLp 2 E) (inj i v) =
      inj i (((slabAbs D) ^ N : E i →L[ℂ] E i) v) := by
  set T : ∀ j, E j →L[ℂ] E j := Pi.single (M := fun j => E j →L[ℂ] E j) i D
  have h1 : slabAbs (sumD i D) = diagHom (CFC.sqrt (star T * T)) := by
    rw [slabAbs, sumD, ← diagHom_apply, map_sqrt_star_mul_self]
  have h2 : (CFC.sqrt (star T * T)) i = CFC.sqrt (star D * D) := by
    have h := map_sqrt (Pi.evalStarAlgHom ℂ (fun j => E j →L[ℂ] E j) i)
      (star_mul_self_nonneg T)
    change CFC.sqrt ((star T * T) i) = (CFC.sqrt (star T * T)) i at h
    rw [← h]
    simp [T]
  rw [h1, ← map_pow, diagHom_apply, diag_inj, Pi.pow_apply, h2]

/-- **Chart data on a summand as chart data on the direct sum** `PiLp 2 E`. -/
noncomputable def toSum (i : ι) (P : ChartPairing (E i) μ a₀ K₀ Y N M Cm C₀ C₁) :
    ChartPairing (PiLp 2 E) μ a₀ K₀ Y N M Cm C₀ C₁ where
  B := pullB P.B (PiLp.proj 2 (𝕜 := ℂ) E i)
  norm_B := norm_pullB_le P.B P.norm_B _ (norm_proj_apply_le i)
  D n := sumD i (P.D n)
  Wm p z := inj i (P.Wm p z)
  Wp q z := inj i (P.Wp q z)
  hWm p := (inj (E := E) i).differentiable.comp_differentiableOn (P.hWm p)
  norm_Wm p z hz := by
    change ‖inj (E := E) i (P.Wm p z)‖ ≤ _
    rw [norm_inj]; exact P.norm_Wm p z hz
  hWp q := ((inj (E := E) i).differentiable.diffContOnCl (s := univ)).comp (P.hWp q)
    (mapsTo_univ _ _)
  norm_Wp q z hre him := by
    change ‖inj (E := E) i (P.Wp q z)‖ ≤ _
    rw [norm_inj]; exact P.norm_Wp q z hre him
  cost_real n q x hx := by
    change ‖((slabAbs (sumD i (P.D n))) ^ N : PiLp 2 E →L[ℂ] PiLp 2 E) (inj i (P.Wp q x))‖ ≤ _
    rw [slabAbs_sumD_pow_inj, norm_inj]
    exact P.cost_real n q x hx

variable (i : ι) (P : ChartPairing (E i) μ a₀ K₀ Y N M Cm C₀ C₁)

@[simp] theorem toSum_B : (P.toSum i).B = pullB P.B (PiLp.proj 2 (𝕜 := ℂ) E i) := rfl
@[simp] theorem toSum_D (n : ℤ × ℤ) : (P.toSum i).D n = sumD i (P.D n) := rfl
@[simp] theorem toSum_Wm (p : ℤ × ℤ) (z : ℂ) : (P.toSum i).Wm p z = inj i (P.Wm p z) := rfl
@[simp] theorem toSum_Wp (q : ℤ × ℤ) (z : ℂ) : (P.toSum i).Wp q z = inj i (P.Wp q z) := rfl

theorem term_toSum (p q : ℤ × ℤ) (z : ℂ) : (P.toSum i).term p q z = P.term p q z := by
  simp only [term, toSum_B, toSum_D, toSum_Wm, toSum_Wp, pullB,
    ContinuousLinearMap.bilinearComp_apply, sumD, diag_inj, proj_inj]
  simp

/-- **A summand's chart data have the same chart function on the direct sum.** -/
theorem pairing_toSum : (P.toSum i).pairing = P.pairing := by
  funext z
  simp only [pairing, term_toSum]

end Sum

/-! ## Larger constants -/

section Weaken

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Chart data with larger constants** `Cm ≤ Cm'`, `C₀ ≤ C₀'`, `C₁ ≤ C₁'` (for `0 ≤ M`): the
same pairing, slab actions and vectors. Lets the two mirror classes share one set of constants
(take maxima). -/
def weaken (P : ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁) (hM : 0 ≤ M) {Cm' C₀' C₁' : ℝ}
    (h1 : Cm ≤ Cm') (h2 : C₀ ≤ C₀') (h3 : C₁ ≤ C₁') : ChartPairing E μ a₀ K₀ Y N M Cm' C₀' C₁' where
  B := P.B
  norm_B := P.norm_B
  D := P.D
  Wm := P.Wm
  Wp := P.Wp
  hWm := P.hWm
  norm_Wm p z hz := (P.norm_Wm p z hz).trans
    (mul_le_mul_of_nonneg_right h1 (AngleCharts.fourierWeight_nonneg p))
  hWp := P.hWp
  norm_Wp q z hre him := (P.norm_Wp q z hre him).trans
    (mul_le_mul_of_nonneg_right h2 (AngleCharts.fourierWeight_nonneg q))
  cost_real n q x hx := (P.cost_real n q x hx).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h3 (AngleCharts.fourierWeight_nonneg q)) (pow_nonneg hM N))

theorem pairing_weaken (P : ChartPairing E μ a₀ K₀ Y N M Cm C₀ C₁) (hM : 0 ≤ M)
    {Cm' C₀' C₁' : ℝ} (h1 : Cm ≤ Cm') (h2 : C₀ ≤ C₀') (h3 : C₁ ≤ C₁') :
    (P.weaken hM h1 h2 h3).pairing = P.pairing := rfl

end Weaken

end StatMech.Ising.Scaling.OddOrder.ChartPairing

namespace StatMech.Ising.Scaling.LawMirrorSum

open Complex Set
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.MirrorSum

/-! ## The law-side direct sum over mirror classes -/

section LawSum

open StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Transfer

variable {d : ℕ} [Fact (2 < d)] {T : TestFamily d} {c : Bool → ChartMirror d}

/-- **The law-side Hilbert space of all frames**: the `ℓ²` direct sum of the half-space
reflection spaces `lawE (F b)` of the coordinate class (`b = false`) and the diagonal class
(`b = true`), for one test family `T` and one limit law. -/
abbrev lawSumE (F : ∀ b, FamilyReflection T (c b).real) : Type :=
  PiLp 2 (fun b => lawE (F b))

end LawSum

/-! ## Every frame from the two representative frames -/

section Frames

open Filter Topology StatMech.Ising.Scaling.SlabCost StatMech.Ising.Scaling.Transfer

/-- The representative frame of a mirror class: `0` (coordinate), `π/4` (diagonal). -/
noncomputable def repFrame : Bool → ℝ
  | false => 0
  | true => Real.pi / 4

/-- **Every frame is its class representative plus a multiple of a quarter turn.** -/
theorem exists_eq_repFrame_add {α : ℝ} (hα : α ∈ frames) :
    ∃ m : ℤ, α = repFrame (frameClass α) + m * (Real.pi / 2) := by
  obtain ⟨n, rfl⟩ := hα
  rcases Int.even_or_odd' n with ⟨t, rfl | rfl⟩
  · have hc : frameClass ((2 * t : ℤ) * (Real.pi / 4)) = false := by
      unfold frameClass
      refine @decide_eq_false _ (Classical.propDecidable _) ?_
      rintro ⟨u, hu⟩
      have h := mul_right_cancel₀ (by positivity : Real.pi / 4 ≠ 0) hu
      have h' : (2 * t : ℤ) = 2 * u + 1 := by exact_mod_cast h
      omega
    refine ⟨t, ?_⟩
    rw [hc, repFrame]
    push_cast
    ring
  · have hc : frameClass ((2 * t + 1 : ℤ) * (Real.pi / 4)) = true := by
      unfold frameClass
      exact @decide_eq_true _ (Classical.propDecidable _) ⟨t, by push_cast; ring⟩
    refine ⟨t, ?_⟩
    rw [hc, repFrame]
    push_cast
    ring

variable {E : Bool → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℂ (E b)]
  [∀ b, CompleteSpace (E b)]
variable {μ a₀ K₀ : ℝ} {Y₀ : ℕ → ℝ} {N : ℕ → ℕ} {Mk : ℕ → ℝ} {Cm C₀ C₁ : ℝ}

/-- **The chart data of every frame** from the representative data of the two mirror classes:
frame `α` uses the data of its class `frameClass α`, placed in that summand of `PiLp 2 E`. -/
noncomputable def framesP
    (R : ∀ b : Bool, ∀ k : ℕ, ℕ → ChartPairing (E b) μ a₀ K₀ (Y₀ k) (N k) (Mk k) Cm C₀ C₁)
    (α : ℝ) (k L : ℕ) : ChartPairing (PiLp 2 E) μ a₀ K₀ (Y₀ k) (N k) (Mk k) Cm C₀ C₁ :=
  (R (frameClass α) k L).toSum (frameClass α)

variable (R : ∀ b : Bool, ∀ k : ℕ, ℕ → ChartPairing (E b) μ a₀ K₀ (Y₀ k) (N k) (Mk k) Cm C₀ C₁)

theorem pairing_framesP (α : ℝ) (k L : ℕ) :
    (framesP R α k L).pairing = (R (frameClass α) k L).pairing :=
  ChartPairing.pairing_toSum _ _

/-- **`hcauchy` of `eq_one_of_truncations` for every frame** from the two representatives. -/
theorem framesP_cauchy
    (hcauchy : ∀ b k, UniformCauchySeqOn (fun L => (R b k L).pairing) atTop (rect a₀ (Y₀ k - 1))) :
    ∀ α ∈ frames, ∀ k,
      UniformCauchySeqOn (fun L => (framesP R α k L).pairing) atTop (rect a₀ (Y₀ k - 1)) := by
  intro α _ k
  simp only [pairing_framesP]
  exact hcauchy _ k

/-- **`hreal` of `eq_one_of_truncations` for every frame** from the two representative frames
`0` and `π/4`, given the quarter-turn periodicity `Q (θ + π/2) = Q θ` of the angular moment. -/
theorem framesP_real {Q : ℝ → ℂ} (hQ : Function.Periodic Q (Real.pi / 2))
    (hreal : ∀ b k, ∀ x ∈ Set.Ioo (-a₀) a₀,
      Tendsto (fun L => (R b k L).pairing x) atTop (𝓝 (Q (repFrame b + x)))) :
    ∀ α ∈ frames, ∀ k, ∀ x ∈ Set.Ioo (-a₀) a₀,
      Tendsto (fun L => (framesP R α k L).pairing x) atTop (𝓝 (Q (α + x))) := by
  intro α hα k x hx
  obtain ⟨m, hm⟩ := exists_eq_repFrame_add hα
  have hQm : Q (α + x) = Q (repFrame (frameClass α) + x) := by
    conv_lhs => rw [hm]
    rw [show repFrame (frameClass α) + m * (Real.pi / 2) + x =
      repFrame (frameClass α) + x + m * (Real.pi / 2) by ring]
    exact (hQ.int_mul m) _
  simp only [pairing_framesP, hQm]
  exact hreal _ k x hx

end Frames

/-! ## Quarter-turn periodicity of rotated limit moments -/

section Periodic

open StatMech.Ising.Scaling.Transfer

variable {d : ℕ}

/-- **Rotated limit moments are `π/2`-periodic in the angle** when a quarter turn of the
rotation family is a signed permutation of coordinates (a lattice symmetry): from
`IsMomentLimit.signedPerm_invariant` (#1074). -/
theorem periodic_rotMoment {φ : ℕ → ℕ}
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (A : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i) (f : Fin k → (Fin d → ℝ) → ℝ)
    (rot : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (hf : ∀ θ i, Continuous (f i ∘ rot θ))
    (σ : Equiv.Perm (Fin d)) (s : Fin d → ℤˣ)
    (hrot : ∀ θ, rot (θ + Real.pi / 2) = rot θ ∘ signedPermR σ s) :
    Function.Periodic (fun θ => M k A (fun i => f i ∘ rot θ)) (Real.pi / 2) := by
  intro θ
  simp only [hrot]
  exact hM.signedPerm_invariant A hA (fun i => f i ∘ rot θ) (hf θ) σ s

/-- The rotation by `θ` in the coordinate plane `(z_i, z_j)`. -/
noncomputable def qRot (i j : Fin d) (θ : ℝ) (z : Fin d → ℝ) : Fin d → ℝ := fun l =>
  if l = i then Real.cos θ * z i - Real.sin θ * z j
  else if l = j then Real.sin θ * z i + Real.cos θ * z j else z l

/-- The quarter turn `(z_i, z_j) ↦ (-z_j, z_i)` as a signed permutation: signs. -/
def quarterSigns (i : Fin d) : Fin d → ℤˣ := fun l => if l = i then -1 else 1

theorem continuous_qRot (i j : Fin d) (θ : ℝ) : Continuous (qRot i j θ) := by
  refine continuous_pi fun l => ?_
  unfold qRot
  split_ifs <;> fun_prop

/-- **A quarter turn of the plane rotation is a signed permutation**:
`qRot (θ + π/2) = qRot θ ∘ (z ↦ (-z_j, z_i))`. -/
theorem qRot_add_pi_div_two {i j : Fin d} (hij : i ≠ j) (θ : ℝ) :
    qRot i j (θ + Real.pi / 2) = qRot i j θ ∘ signedPermR (Equiv.swap i j) (quarterSigns i) := by
  funext z l
  simp only [qRot, Function.comp_apply, signedPermR, quarterSigns, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two, Equiv.swap_apply_left, Equiv.swap_apply_right]
  by_cases hl : l = i
  · subst hl; simp [hij.symm]; ring
  · by_cases hl' : l = j
    · subst hl'; simp [hl]; ring
    · simp [hl, hl', Equiv.swap_apply_of_ne_of_ne hl hl']

/-- **The plane-rotated limit moments are `π/2`-periodic.** -/
theorem periodic_qRotMoment {φ : ℕ → ℕ}
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (A : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i) (f : Fin k → (Fin d → ℝ) → ℝ)
    (hf : ∀ i, Continuous (f i)) {i j : Fin d} (hij : i ≠ j) :
    Function.Periodic (fun θ => M k A (fun l => f l ∘ qRot i j θ)) (Real.pi / 2) :=
  periodic_rotMoment hM A hA f (qRot i j) (fun θ l => (hf l).comp (continuous_qRot i j θ))
    (Equiv.swap i j) (quarterSigns i) (qRot_add_pi_div_two hij)

/-- **Qiu's convention** (as in #1176, `rot s = planeRot (-s)`): a quarter turn of
`θ ↦ qRot i j (-θ)` is the signed permutation `z ↦ (z_j, -z_i)` (signs on `j`). -/
theorem qRot_neg_add_pi_div_two {i j : Fin d} (hij : i ≠ j) (θ : ℝ) :
    qRot i j (-(θ + Real.pi / 2)) =
      qRot i j (-θ) ∘ signedPermR (Equiv.swap i j) (quarterSigns j) := by
  funext z l
  simp only [qRot, Function.comp_apply, signedPermR, quarterSigns, Real.cos_neg, Real.sin_neg,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  by_cases hl : l = i
  · subst hl; simp [hij]; ring
  · by_cases hl' : l = j
    · subst hl'; simp [hl, hij]; ring
    · simp [hl, hl', Equiv.swap_apply_of_ne_of_ne hl hl']

/-- **Qiu's `Q`** (angle.tex, `sec:odd`: "Rotate the entire configuration by a real angle `θ`. Its
moment `Q(θ)`"): the limit moment of every test rotated by `R_θ` in the `(i, j)` plane, with
`R_θ f = f ∘ qRot i j (-θ)` (#1176's convention). -/
noncomputable def configQ (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ) {k : ℕ}
    (A : Fin k → ℕ) (f : Fin k → (Fin d → ℝ) → ℝ) (i j : Fin d) (θ : ℝ) : ℂ :=
  (M k A (fun l => f l ∘ qRot i j (-θ)) : ℂ)

/-- **Qiu's `Q` has real period `π/2`** ("Cubic symmetry gives real period `π/2`",
angle.tex `sec:ang`): the hypothesis `hQ` of `framesP_real`. -/
theorem periodic_configQ {φ : ℕ → ℕ}
    {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ} (hM : IsMomentLimit d φ M)
    {k : ℕ} (A : Fin k → ℕ) (hA : ∀ i, 1 ≤ A i) (f : Fin k → (Fin d → ℝ) → ℝ)
    (hf : ∀ i, Continuous (f i)) {i j : Fin d} (hij : i ≠ j) :
    Function.Periodic (configQ M A f i j) (Real.pi / 2) := by
  have h := periodic_rotMoment hM A hA f (fun θ => qRot i j (-θ))
    (fun θ l => (hf l).comp (continuous_qRot i j (-θ))) (Equiv.swap i j) (quarterSigns j)
    (qRot_neg_add_pi_div_two hij)
  intro θ
  simp only [configQ]
  exact congrArg (fun r : ℝ => (r : ℂ)) (h θ)

end Periodic

end StatMech.Ising.Scaling.LawMirrorSum
