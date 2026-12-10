/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.PackingDensityAnyDim

/-!
# Periodic approximation and the Cohn–Elkies bound for `Δ_d` in every dimension

Source: H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of
Mathematics 157 (2003), 689--714, arXiv:math/0110009, Theorem 3.1 and Appendix A.

The four-dimensional `PeriodicApproximation` written for `ℝ^d`:

* `periodicApproximation`: for every `ε > 0` some periodic packing `P` has
  `Δ_d ≤ upperDensity P + ε`. Route as in `d = 4`: a densest cube of side `s` inside a ball where a
  packing is nearly optimal, periodized along `(s + 4ρ) ℤ^d`; the cube `[0, a)^d` lies in the
  closed ball of radius `(d + 1) a`, and the two losses are Bernoulli factors with exponent `d`.
* `spherePackingDensity_le_of_cohnElkies`: CE2003 Theorem 3.1 for `Δ_d`. If a Schwartz `f` on
  `ℝ^d` has `Re f(y) ≤ 0` for `‖y‖ ≥ r`, `Re 𝓕 f ≥ 0` and `Re 𝓕 f(0) > 0`, then
  `Δ_d ≤ vol(B_{r/2}) · Re f(0) / Re 𝓕 f(0)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Metric
open scoped FourierTransform SchwartzMap
open MathlibExt.Analysis.Fourier.CohnElkiesLP

noncomputable section

namespace MathlibExt.Geometry.PackingDensityAnyDim

variable {d : ℕ}

section Cube

/-- The basis `a e₁, …, a e_d` of `ℝ^d`, whose lattice is `a ℤ^d`. -/
def cubeBasis (d : ℕ) (a : ℝ) (ha : 0 < a) : Module.Basis (Fin d) ℝ (Space d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.isUnitSMul (w := fun _ => a)
    (fun _ => IsUnit.mk0 a ha.ne')

theorem cubeBasis_repr (a : ℝ) (ha : 0 < a) (x : Space d) (i : Fin d) :
    (cubeBasis d a ha).repr x i = x i / a := by
  rw [cubeBasis, Module.Basis.repr_isUnitSMul]
  simp [Units.smul_def, div_eq_inv_mul]

/-- The fundamental domain of `a ℤ^d` is the half-open cube `[0, a)^d`. -/
theorem mem_cube {a : ℝ} (ha : 0 < a) (x : Space d) :
    x ∈ ZSpan.fundamentalDomain (cubeBasis d a ha) ↔ ∀ i, 0 ≤ x i ∧ x i < a := by
  simp only [ZSpan.mem_fundamentalDomain, cubeBasis_repr, Set.mem_Ico]
  refine forall_congr' fun i => ?_
  rw [div_nonneg_iff, div_lt_one ha]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact ⟨h.1, h'⟩
    · exact absurd h.2 (not_le.2 ha)
  · rintro ⟨h, h'⟩
    exact ⟨Or.inl ⟨h, ha.le⟩, h'⟩

/-- The cube `[0, a)^d` lies in the closed ball of radius `(d + 1) a` about `0`. -/
theorem cube_subset_closedBall {a : ℝ} (ha : 0 < a) :
    ZSpan.fundamentalDomain (cubeBasis d a ha) ⊆ closedBall 0 (((d : ℝ) + 1) * a) := by
  intro x hx
  rw [mem_cube] at hx
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h4 : ∑ i, ‖x i‖ ^ 2 ≤ (((d : ℝ) + 1) * a) * (((d : ℝ) + 1) * a) := by
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, a ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [hx i]
      _ = (d : ℝ) * a ^ 2 := by simp
      _ ≤ (((d : ℝ) + 1) * a) * (((d : ℝ) + 1) * a) := by nlinarith [sq_nonneg a]
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √((((d : ℝ) + 1) * a) * (((d : ℝ) + 1) * a)) := Real.sqrt_le_sqrt h4
    _ = ((d : ℝ) + 1) * a := Real.sqrt_mul_self (by positivity)

theorem volume_cube {a : ℝ} (ha : 0 < a) :
    volume (ZSpan.fundamentalDomain (cubeBasis d a ha)) = ENNReal.ofReal (a ^ d) := by
  have hD : ZSpan.fundamentalDomain (cubeBasis d a ha) =
      (WithLp.ofLp (p := 2) (V := Fin d → ℝ)) ⁻¹'
        Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) a) := by
    ext x
    rw [mem_cube]
    simp
  rw [hD, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet]
  simp [volume_pi_pi, Real.volume_Ico, ENNReal.ofReal_pow ha.le]

end Cube

section Lattice

variable (b : Module.Basis (Fin d) ℝ (Space d))

/-- Every point lies in a lattice translate of the fundamental domain. -/
theorem exists_sub_mem (x : Space d) :
    ∃ w ∈ (Submodule.span ℤ (Set.range b) : Set (Space d)),
      x - w ∈ ZSpan.fundamentalDomain b :=
  ⟨ZSpan.floor b x, (ZSpan.floor b x).2, by
    rw [← ZSpan.fract_apply]; exact ZSpan.fract_mem_fundamentalDomain b x⟩

/-- Lattice translates of the fundamental domain are disjoint. -/
theorem eq_of_sub_mem {w₁ w₂ : Space d} (h₁ : w₁ ∈ Submodule.span ℤ (Set.range b))
    (h₂ : w₂ ∈ Submodule.span ℤ (Set.range b)) {z : Space d}
    (hz₁ : z - w₁ ∈ ZSpan.fundamentalDomain b) (hz₂ : z - w₂ ∈ ZSpan.fundamentalDomain b) :
    w₁ = w₂ := by
  have hu := ZSpan.exist_unique_vadd_mem_fundamentalDomain b z
  have e₁ : (⟨-w₁, neg_mem h₁⟩ : Submodule.span ℤ (Set.range b)) +ᵥ z = z - w₁ := by
    rw [Submodule.vadd_def, vadd_eq_add, sub_eq_neg_add]
  have e₂ : (⟨-w₂, neg_mem h₂⟩ : Submodule.span ℤ (Set.range b)) +ᵥ z = z - w₂ := by
    rw [Submodule.vadd_def, vadd_eq_add, sub_eq_neg_add]
  have := hu.unique (e₁ ▸ hz₁) (e₂ ▸ hz₂)
  simpa using congrArg Subtype.val this

theorem volume_cell (w : Space d) :
    volume {x : Space d | x - w ∈ ZSpan.fundamentalDomain b} =
      volume (ZSpan.fundamentalDomain b) := by
  have : {x : Space d | x - w ∈ ZSpan.fundamentalDomain b} =
      (fun x => x + -w) ⁻¹' ZSpan.fundamentalDomain b := by
    ext x; simp [sub_eq_add_neg]
  rw [this, measure_preimage_add_right]

theorem measurableSet_cell (w : Space d) :
    MeasurableSet {x : Space d | x - w ∈ ZSpan.fundamentalDomain b} :=
  (ZSpan.fundamentalDomain_measurableSet b).preimage (measurable_id.sub_const w)

end Lattice

section Packing

variable [NeZero d]

/-- The volume of a ball in `ℝ^d` in terms of the unit ball. -/
theorem volume_ball_eq (x : Space d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (ball x ρ) = ENNReal.ofReal (ρ ^ d * (volume (ball (0 : Space d) 1)).toReal) := by
  rw [Measure.addHaar_ball volume x hρ, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hρ d), ENNReal.ofReal_toReal measure_ball_ne_top]

omit [NeZero d] in
/-- **Disjoint balls inside a ball.** `#T · vol(B_ρ) ≤ vol(U ∩ B(p, R))` when the open balls of
the centres in `T` lie in `B(p, R)`. -/
theorem card_mul_volume_le (P : Packing d) (T : Finset (Space d))
    (hT : (T : Set (Space d)) ⊆ P.centers)
    (p : Space d) (R : ℝ) (hin : ∀ c ∈ T, ball c P.radius ⊆ ball p R) :
    (T.card : ENNReal) * volume (ball (0 : Space d) P.radius) ≤
      volume (packingRegion P ∩ ball p R) := by
  calc (T.card : ENNReal) * volume (ball (0 : Space d) P.radius)
      = ∑ c ∈ T, volume (ball c P.radius) := by
        simp [Measure.addHaar_ball_center]
    _ = volume (⋃ c ∈ T, ball c P.radius) :=
        (measure_biUnion_finset (P.interior_disjoint.subset hT)
          (fun _ _ => measurableSet_ball)).symm
    _ ≤ volume (packingRegion P ∩ ball p R) := by
        refine measure_mono (Set.iUnion₂_subset fun c hc => Set.subset_inter ?_ (hin c hc))
        intro x hx
        exact Set.mem_biUnion (hT hc) (ball_subset_closedBall hx)

omit [NeZero d] in
/-- A packing has finitely many centres in a bounded set. -/
theorem centers_inter_closedBall_finite (P : Packing d) (q : Space d) (M : ℝ) :
    (P.centers ∩ closedBall q M).Finite := by
  set S := P.centers ∩ closedBall q M
  have hpos : 0 < volume (ball (0 : Space d) P.radius) := measure_ball_pos volume _ P.radius_pos
  have h := Measure.finite_const_le_meas_of_disjoint_iUnion₀ (volume : Measure (Space d)) hpos
    (As := fun c : S => ball (c : Space d) P.radius)
    (fun _ => measurableSet_ball.nullMeasurableSet)
    (fun c c' hne => (P.interior_disjoint c.2.1 c'.2.1
      (fun h => hne (Subtype.ext h))).aedisjoint)
    (ne_top_of_le_ne_top (measure_ball_ne_top (x := q) (r := M + P.radius))
      (measure_mono (Set.iUnion_subset fun c => ball_subset_ball' (by
        have := c.2.2
        rw [mem_closedBall] at this
        linarith))))
  have hu : {c : S | volume (ball (0 : Space d) P.radius) ≤
      volume (ball (c : Space d) P.radius)} = Set.univ := by
    ext c; simp [Measure.addHaar_ball_center]
  rw [hu] at h
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp h)

/-- **Step 1: a dense cell.** Some translate of the cube `[0, s)^d` is met by the closed balls of
a finite set `S` of centres of `Q` with
`vol(U ∩ B(p, R)) · s^d ≤ #S · vol(B_ρ) · vol(B(p, R + 2(d+1)s))`, and every centre of `S` lies
within `ρ` of the cube in each coordinate. -/
theorem exists_dense_cell (Q : Packing d) {s : ℝ} (hs : 0 < s) (p : Space d) {R : ℝ}
    (hR : 0 < R) :
    ∃ (S : Finset (Space d)) (w : Space d), (S : Set (Space d)) ⊆ Q.centers ∧
      (∀ c ∈ S, ∀ i, -Q.radius ≤ c i - w i ∧ c i - w i ≤ s + Q.radius) ∧
      volume (packingRegion Q ∩ ball p R) * ENNReal.ofReal (s ^ d) ≤
        ((S.card : ENNReal) * volume (ball (0 : Space d) Q.radius)) *
          volume (ball p (R + 2 * (((d : ℝ) + 1) * s))) := by
  classical
  set k : ℝ := ((d : ℝ) + 1) * s with hk
  have hk0 : 0 < k := by positivity
  set b := cubeBasis d s hs
  set F := ZSpan.fundamentalDomain b
  set Λ : Set (Space d) := (Submodule.span ℤ (Set.range b) : Set (Space d))
  set cell : Space d → Set (Space d) := fun w => {x | x - w ∈ F}
  have hF : F ⊆ closedBall 0 k := cube_subset_closedBall hs
  have hnorm : ∀ {x w : Space d}, x - w ∈ F → dist x w ≤ k := fun h => by
    simpa [dist_eq_norm] using hF h
  have hfin : (ball p (R + k) ∩ Λ).Finite := ZSpan.setFinite_inter b isBounded_ball
  set K := hfin.toFinset
  have hK : ∀ w, w ∈ K ↔ w ∈ ball p (R + k) ∧ w ∈ Λ := fun w => by simp [K]
  have hcov : packingRegion Q ∩ ball p R ⊆ ⋃ w ∈ K, packingRegion Q ∩ cell w := by
    rintro x ⟨hx, hxp⟩
    obtain ⟨w, hw, hxw⟩ := exists_sub_mem b x
    refine Set.mem_biUnion ((hK w).2 ⟨?_, hw⟩) ⟨hx, hxw⟩
    rw [mem_ball] at hxp ⊢
    have := hnorm hxw
    calc dist w p ≤ dist x w + dist x p := dist_triangle_left _ _ _
      _ < R + k := by linarith
  have hcount : (K.card : ENNReal) * ENNReal.ofReal (s ^ d) ≤ volume (ball p (R + 2 * k)) := by
    rw [← volume_cube hs]
    calc (K.card : ENNReal) * volume F = ∑ w ∈ K, volume (cell w) := by
          rw [Finset.sum_congr rfl fun w _ => volume_cell b w, Finset.sum_const, nsmul_eq_mul]
      _ = volume (⋃ w ∈ K, cell w) :=
          (measure_biUnion_finset (fun w hw w' hw' hne => Set.disjoint_left.2 fun z hz hz' =>
            hne (eq_of_sub_mem b ((hK w).1 hw).2 ((hK w').1 hw').2 hz hz'))
            (fun w _ => measurableSet_cell b w)).symm
      _ ≤ _ := measure_mono (Set.iUnion₂_subset fun w hw z hz => by
          have h1 := ((hK w).1 hw).1
          have h2 := hnorm hz
          rw [mem_ball] at h1 ⊢
          calc dist z p ≤ dist z w + dist w p := dist_triangle _ _ _
            _ < R + 2 * k := by linarith)
  have hKne : K.Nonempty := by
    obtain ⟨w, hw, hpw⟩ := exists_sub_mem b p
    refine ⟨w, (hK w).2 ⟨?_, hw⟩⟩
    rw [mem_ball, dist_comm]
    linarith [hnorm hpw]
  obtain ⟨w, -, hwmax⟩ :=
    K.exists_max_image (fun w => volume (packingRegion Q ∩ cell w)) hKne
  have hpig : volume (packingRegion Q ∩ ball p R) ≤
      K.card * volume (packingRegion Q ∩ cell w) :=
    calc _ ≤ ∑ w' ∈ K, volume (packingRegion Q ∩ cell w') :=
          (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _w' ∈ K, volume (packingRegion Q ∩ cell w) := Finset.sum_le_sum hwmax
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  set S0 : Set (Space d) := Q.centers ∩ {c | ∃ y ∈ cell w, dist c y ≤ Q.radius}
  have hS0fin : S0.Finite := (centers_inter_closedBall_finite Q w (k + Q.radius)).subset (by
    rintro c ⟨hc, y, hy, hcy⟩
    refine ⟨hc, ?_⟩
    rw [mem_closedBall]
    have := hnorm hy
    calc dist c w ≤ dist c y + dist y w := dist_triangle _ _ _
      _ ≤ k + Q.radius := by linarith)
  set S := hS0fin.toFinset
  refine ⟨S, w, fun c hc => ((hS0fin.mem_toFinset).1 hc).1, ?_, ?_⟩
  · intro c hc i
    obtain ⟨-, y, hy, hcy⟩ := (hS0fin.mem_toFinset).1 hc
    have hyi := (mem_cube hs _).1 hy i
    have hci : |c i - y i| ≤ Q.radius := by
      have h := PiLp.norm_apply_le (c - y) i
      rw [← dist_eq_norm] at h
      simpa [Real.norm_eq_abs] using h.trans hcy
    have := abs_le.1 hci
    simp only [PiLp.sub_apply] at hyi
    constructor <;> linarith [hyi.1, hyi.2]
  · have hcellS : packingRegion Q ∩ cell w ⊆ ⋃ c ∈ S, closedBall c Q.radius := by
      rintro x ⟨hx, hxw⟩
      simp only [packingRegion, packedBall, Set.mem_iUnion] at hx
      obtain ⟨c, hc, hxc⟩ := hx
      refine Set.mem_biUnion ((hS0fin.mem_toFinset).2 ⟨hc, x, hxw, ?_⟩) hxc
      rw [mem_closedBall] at hxc
      rwa [dist_comm]
    have hvS : volume (packingRegion Q ∩ cell w) ≤
        S.card * volume (ball (0 : Space d) Q.radius) :=
      calc _ ≤ ∑ c ∈ S, volume (closedBall c Q.radius) :=
            (measure_mono hcellS).trans (measure_biUnion_finset_le _ _)
        _ = _ := by
            simp [Measure.addHaar_closedBall_center,
              Measure.addHaar_closedBall_eq_addHaar_ball]
    calc volume (packingRegion Q ∩ ball p R) * ENNReal.ofReal (s ^ d)
        ≤ (K.card * (S.card * volume (ball (0 : Space d) Q.radius))) *
            ENNReal.ofReal (s ^ d) := by
          gcongr
          exact hpig.trans (by gcongr)
      _ = (S.card * volume (ball (0 : Space d) Q.radius)) *
            (K.card * ENNReal.ofReal (s ^ d)) := by ring
      _ ≤ _ := by gcongr

/-- **Step 2: periodize a dense cell.** Translate `S` into the cube `[0, s + 4ρ)^d` and repeat it
along `(s + 4ρ) ℤ^d`: a periodic packing of the same radius with upper density at least
`#S · vol(B_ρ) / (s + 4ρ)^d · (1 - η)`, for any `η > 0`. -/
theorem exists_periodic_of_cell (Q : Packing d) {s : ℝ} (hs : 0 < s) (S : Finset (Space d))
    (w : Space d) (hS : (S : Set (Space d)) ⊆ Q.centers)
    (hcoord : ∀ c ∈ S, ∀ i, -Q.radius ≤ c i - w i ∧ c i - w i ≤ s + Q.radius)
    {η : ℝ} (hη : 0 < η) :
    ∃ P : Packing d, P.IsPeriodic ∧
      ENNReal.ofReal (S.card * (Q.radius ^ d * (volume (ball (0 : Space d) 1)).toReal) /
        (s + 4 * Q.radius) ^ d * (1 - η)) ≤ upperDensity P := by
  classical
  set r := Q.radius
  have hr : 0 < r := Q.radius_pos
  set L := s + 4 * r
  have hL : 0 < L := by positivity
  set k : ℝ := ((d : ℝ) + 1) * L with hk
  have hk0 : 0 < k := by positivity
  have hdk : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
  set b := cubeBasis d L hL
  set F := ZSpan.fundamentalDomain b
  set Λ : Set (Space d) := (Submodule.span ℤ (Set.range b) : Set (Space d))
  have hF : F ⊆ closedBall 0 k := cube_subset_closedBall hL
  have hnorm : ∀ {x w : Space d}, x - w ∈ F → dist x w ≤ k := fun h => by
    simpa [dist_eq_norm] using hF h
  set v : Space d := WithLp.toLp 2 (fun _ : Fin d => 2 * r) - w
  set O : Finset (Space d) := S.image (· + v)
  have hOcard : O.card = S.card := Finset.card_image_of_injective _ (add_left_injective v)
  have hOball : ∀ c ∈ O, ball c r ⊆ F := by
    intro c hc z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hc
    rw [mem_cube]
    intro i
    have h1 := hcoord e he i
    have h2 : |z i - (e + v) i| < r := by
      have h := PiLp.norm_apply_le (z - (e + v)) i
      rw [mem_ball, dist_eq_norm] at hz
      simpa [Real.norm_eq_abs] using h.trans_lt hz
    have := abs_lt.1 h2
    simp only [v, PiLp.add_apply, PiLp.sub_apply] at this
    constructor <;> linarith [this.1, this.2]
  have hOF : ∀ c ∈ O, c ∈ F := fun c hc => hOball c hc (mem_ball_self hr)
  have hshift : ∀ {z c u : Space d}, z ∈ ball (c + u) r → z - u ∈ ball c r := by
    intro z c u hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    convert hz using 2
    abel
  have hdisj : (⋃ c ∈ O, (fun u : Space d => c + u) '' Λ).PairwiseDisjoint
      (fun c => ball c r) := by
    intro x hx x' hx' hne
    simp only [Set.mem_iUnion, Set.mem_image] at hx hx'
    obtain ⟨c₁, hc₁, u₁, hu₁, rfl⟩ := hx
    obtain ⟨c₂, hc₂, u₂, hu₂, rfl⟩ := hx'
    change Disjoint (ball (c₁ + u₁) r) (ball (c₂ + u₂) r)
    rw [Set.disjoint_left]
    intro z hz hz'
    by_cases hu : u₁ = u₂
    · obtain ⟨d₁, hd₁, e₁⟩ := Finset.mem_image.1 hc₁
      obtain ⟨d₂, hd₂, e₂⟩ := Finset.mem_image.1 hc₂
      have hd : d₁ ≠ d₂ := by
        rintro rfl
        exact hne (by rw [← e₁, ← e₂, hu])
      have hQ := Set.disjoint_left.1 (Q.interior_disjoint (hS hd₁) (hS hd₂) hd)
      have hz₁ : z ∈ ball (d₁ + (v + u₁)) r := by
        rw [← add_assoc]; rw [← e₁] at hz; exact hz
      have hz₂ : z ∈ ball (d₂ + (v + u₁)) r := by
        rw [← add_assoc, hu]; rw [← e₂] at hz'; exact hz'
      exact hQ (hshift hz₁) (hshift hz₂)
    · exact hu (eq_of_sub_mem b hu₁ hu₂ (hOball c₁ hc₁ (hshift hz)) (hOball c₂ hc₂ (hshift hz')))
  let P : Packing d := ⟨r, hr, ⋃ c ∈ O, (fun u : Space d => c + u) '' Λ, hdisj⟩
  refine ⟨P, ⟨b, O, rfl⟩, ?_⟩
  set u := (volume (ball (0 : Space d) 1)).toReal
  have hu : 0 < u := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_ne_top
  set a : ℝ := S.card * (r ^ d * u) / L ^ d
  have ha : 0 ≤ a := by positivity
  set R₀ : ℝ := ((d : ℝ) + 1) * (2 * k) / η + 2 * k
  have hR₀ : 0 < R₀ := by positivity
  have : Nonempty PositiveRadius := ⟨⟨1, one_pos⟩⟩
  have hev : ∀ᶠ R' : PositiveRadius in atTop,
      ENNReal.ofReal (a * (1 - η)) ≤ centeredRadiusDensity P R' := by
    filter_upwards [eventually_ge_atTop (⟨R₀, hR₀⟩ : PositiveRadius)] with R' hR'
    have hρR₀ : R₀ ≤ (R' : ℝ) := hR'
    set ρ : ℝ := (R' : ℝ)
    have hρ : 0 < ρ := R'.2
    refine le_trans ?_ (le_iSup (fun q => finiteRadiusDensity P q R') 0)
    -- lattice points well inside the ball
    have hWfin : (ball (0 : Space d) (ρ - k) ∩ Λ).Finite :=
      ZSpan.setFinite_inter b isBounded_ball
    set W := hWfin.toFinset
    have hW : ∀ u, u ∈ W ↔ u ∈ ball (0 : Space d) (ρ - k) ∧ u ∈ Λ := fun u => by simp [W]
    set T : Finset (Space d) := (O ×ˢ W).image (fun q => q.1 + q.2)
    have hinj : Set.InjOn (fun q : Space d × Space d => q.1 + q.2) (O ×ˢ W : Finset _) := by
      rintro ⟨c₁, u₁⟩ hq₁ ⟨c₂, u₂⟩ hq₂ heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hq₁ hq₂ heq
      have hu : u₁ = u₂ := eq_of_sub_mem b ((hW u₁).1 hq₁.2).2 ((hW u₂).1 hq₂.2).2
        (z := c₁ + u₁) (by rw [add_sub_cancel_right]; exact hOF c₁ hq₁.1)
        (by rw [heq, add_sub_cancel_right]; exact hOF c₂ hq₂.1)
      subst hu
      simp only [Prod.mk.injEq, and_true]
      exact add_right_cancel heq
    have hTcard : T.card = O.card * W.card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    have hTsub : (T : Set (Space d)) ⊆ P.centers := by
      intro x hx
      obtain ⟨⟨c, u'⟩, hq, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_product] at hq
      exact Set.mem_biUnion hq.1 ⟨u', ((hW u').1 hq.2).2, rfl⟩
    have hTin : ∀ c ∈ T, ball c P.radius ⊆ ball 0 ρ := by
      intro x hx z hz
      obtain ⟨⟨c, u'⟩, hq, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_product] at hq
      have h1 := hnorm (hOball c hq.1 (hshift hz))
      have h2 := ((hW u').1 hq.2).1
      rw [mem_ball] at h2 ⊢
      calc dist z 0 ≤ dist z u' + dist u' 0 := dist_triangle _ _ _
        _ < ρ := by linarith
    have hA := card_mul_volume_le P T hTsub 0 ρ hTin
    have hcov : ball (0 : Space d) (ρ - 2 * k) ⊆ ⋃ u' ∈ W, {x : Space d | x - u' ∈ F} := by
      intro x hx
      obtain ⟨u', hu', hxu⟩ := exists_sub_mem b x
      refine Set.mem_biUnion ((hW u').2 ⟨?_, hu'⟩) hxu
      have := hnorm hxu
      rw [mem_ball] at hx ⊢
      calc dist u' 0 ≤ dist x u' + dist x 0 := dist_triangle_left _ _ _
        _ < ρ - k := by linarith
    have hcovv : volume (ball (0 : Space d) (ρ - 2 * k)) ≤ W.card * ENNReal.ofReal (L ^ d) := by
      rw [← volume_cube hL]
      calc _ ≤ ∑ u' ∈ W, volume {x : Space d | x - u' ∈ F} :=
            (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
        _ = _ := by
            rw [Finset.sum_congr rfl fun u' _ => volume_cell b u', Finset.sum_const,
              nsmul_eq_mul]
    have hmain : volume (ball (0 : Space d) (ρ - 2 * k)) *
        ((O.card : ENNReal) * volume (ball (0 : Space d) r)) ≤
          ENNReal.ofReal (L ^ d) * volume (packingRegion P ∩ ball 0 ρ) :=
      calc _ ≤ (W.card * ENNReal.ofReal (L ^ d)) *
            ((O.card : ENNReal) * volume (ball (0 : Space d) r)) := by gcongr
        _ = ENNReal.ofReal (L ^ d) *
              ((T.card : ENNReal) * volume (ball (0 : Space d) P.radius)) := by
            rw [hTcard]; push_cast; ring
        _ ≤ _ := by gcongr
    -- pass to real numbers
    have hρL : 0 ≤ ρ - 2 * k := by
      have : 0 ≤ ((d : ℝ) + 1) * (2 * k) / η := by positivity
      linarith
    set m := volume (packingRegion P ∩ ball (0 : Space d) ρ)
    have hm : m ≠ ⊤ := ne_top_of_le_ne_top measure_ball_ne_top (measure_mono Set.inter_subset_right)
    rw [volume_ball_eq 0 hρL, volume_ball_eq 0 hr.le, ← ENNReal.ofReal_toReal hm,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
    rw [finiteRadiusDensity]
    change ENNReal.ofReal (a * (1 - η)) ≤ m / volume (ball (0 : Space d) ρ)
    rw [← ENNReal.ofReal_toReal hm, volume_ball_eq 0 hρ.le,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    -- Bernoulli
    have hb1 : (d : ℝ) * (2 * k / ρ) ≤ η := by
      have h := (div_le_iff₀ hη).1 (show ((d : ℝ) + 1) * (2 * k) / η ≤ ρ by linarith)
      rw [mul_div_assoc', div_le_iff₀ hρ]
      nlinarith [hk0]
    have hb2 : -2 ≤ -(2 * k / ρ) := by
      have : 2 * k / ρ ≤ 2 := by
        rw [div_le_iff₀ hρ]
        have : 0 ≤ ((d : ℝ) + 1) * (2 * k) / η := by positivity
        nlinarith
      linarith
    have hbern := one_add_mul_le_pow hb2 d
    have hratio : 1 + -(2 * k / ρ) = (ρ - 2 * k) / ρ := by field_simp; ring
    rw [hratio] at hbern
    have hfac : 1 - η ≤ ((ρ - 2 * k) / ρ) ^ d := by
      have : (d : ℝ) * -(2 * k / ρ) = -((d : ℝ) * (2 * k / ρ)) := by ring
      linarith
    rw [hOcard] at hmain
    calc a * (1 - η) ≤ a * ((ρ - 2 * k) / ρ) ^ d := mul_le_mul_of_nonneg_left hfac ha
      _ = (ρ - 2 * k) ^ d * u * (S.card * (r ^ d * u)) / (L ^ d * (ρ ^ d * u)) := by
          simp only [a, div_pow]; field_simp
      _ ≤ L ^ d * m.toReal / (L ^ d * (ρ ^ d * u)) := by gcongr
      _ = m.toReal / (ρ ^ d * u) := by field_simp
  exact le_limsup_of_frequently_le hev.frequently

end Packing

section Assembly

variable (d) in
/-- The packing with no balls. -/
def emptyPacking : Packing d := ⟨1, one_pos, ∅, Set.pairwiseDisjoint_empty⟩

/-- The packing with no balls is periodic, with no offsets. -/
theorem emptyPacking_isPeriodic : (emptyPacking d).IsPeriodic :=
  ⟨cubeBasis d 1 one_pos, ∅, by simp [emptyPacking]⟩

/-- For `δ, x, y, z ∈ [0, 1]`, `δ x y z ≥ δ - (1 - x) - (1 - y) - (1 - z)`. -/
theorem sub_sub_sub_le_mul {δ x y z : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz1 : z ≤ 1) :
    δ - (1 - x) - (1 - y) - (1 - z) ≤ δ * x * y * z := by
  have h1 : δ - (1 - x) ≤ δ * x := by
    nlinarith [mul_le_mul_of_nonneg_right hd1 (sub_nonneg.2 hx1)]
  have hdx0 : 0 ≤ δ * x := mul_nonneg hd0 hx0
  have hdx1 : δ * x ≤ 1 := by nlinarith
  have h2 : δ * x - (1 - y) ≤ δ * x * y := by
    nlinarith [mul_le_mul_of_nonneg_right hdx1 (sub_nonneg.2 hy1)]
  have hdxy0 : 0 ≤ δ * x * y := mul_nonneg hdx0 hy0
  have hdxy1 : δ * x * y ≤ 1 := by nlinarith
  have h3 : δ * x * y - (1 - z) ≤ δ * x * y * z := by
    nlinarith [mul_le_mul_of_nonneg_right hdxy1 (sub_nonneg.2 hz1)]
  linarith

/-- Bernoulli for a ratio: `(t / (t + c))^d ≥ 1 - d c / t`. -/
theorem one_sub_le_ratio_pow (d : ℕ) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    1 - d * (c / t) ≤ (t / (t + c)) ^ d := by
  have htc : 0 < t + c := by linarith
  have hq : c / (t + c) ≤ c / t := div_le_div_of_nonneg_left hc ht (by linarith)
  have hq1 : c / (t + c) ≤ 1 := (div_le_one htc).2 (by linarith)
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(c / (t + c)) by linarith) d
  have he : 1 + -(c / (t + c)) = t / (t + c) := by field_simp; ring
  rw [he] at hb
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [mul_le_mul_of_nonneg_left hq hd]

theorem ratio_pow_le_one (d : ℕ) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    (t / (t + c)) ^ d ≤ 1 :=
  pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 (by linarith))

end Assembly

variable (d) in
/-- **Statement that periodic packings approach `Δ_d`:** for every `ε > 0` there is a periodic
packing `P` of congruent balls in `ℝ^d` with `Δ_d ≤ upperDensity P + ε`. -/
def periodicApproximation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : Packing d,
    P.IsPeriodic ∧ spherePackingDensity d ≤ upperDensity P + ENNReal.ofReal ε

/-- **Periodic packings approach the optimal density in every dimension** (Cohn–Elkies 2003,
Appendix A). -/
theorem periodicApproximation_holds [NeZero d] : periodicApproximation d := by
  intro ε hε
  by_cases hΔ : spherePackingDensity d ≤ ENNReal.ofReal ε
  · exact ⟨emptyPacking d, emptyPacking_isPeriodic, hΔ.trans le_add_self⟩
  push Not at hΔ
  have hΔ1 : spherePackingDensity d ≤ 1 := spherePackingDensity_le_one
  have hΔtop : spherePackingDensity d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hΔ1
  set Δ := (spherePackingDensity d).toReal
  have hΔeq : ENNReal.ofReal Δ = spherePackingDensity d := ENNReal.ofReal_toReal hΔtop
  have hεΔ : ε < Δ := by
    rw [← hΔeq] at hΔ
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).1 hΔ
  have hΔle1 : Δ ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hΔ1
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = Δ - ε / 4 := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδdef]; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : Packing d, ENNReal.ofReal δ < upperDensity Q := by
    have : ENNReal.ofReal δ < spherePackingDensity d := by
      rw [← hΔeq]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ0).2 (by rw [hδdef]; linarith)
    exact lt_iSup_iff.1 this
  set r := Q.radius
  have hr : 0 < r := Q.radius_pos
  set κ : ℝ := (d : ℝ) + 1
  have hκ : 0 < κ := by positivity
  have hdκ : (d : ℝ) ≤ κ := by simp [κ]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set s := 16 * κ * r / ε
  have hs : 0 < s := by positivity
  set R₀ := 32 * κ * κ * s / ε
  have hR₀ : 0 < R₀ := by positivity
  have : Nonempty PositiveRadius := ⟨⟨1, one_pos⟩⟩
  have hfreq : ∃ᶠ R in atTop, ENNReal.ofReal δ < centeredRadiusDensity Q R :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hQ
  obtain ⟨R, hRge, hRδ⟩ :=
    ((eventually_ge_atTop (⟨R₀, hR₀⟩ : PositiveRadius)).and_frequently hfreq).exists
  obtain ⟨p, hp⟩ := lt_iSup_iff.1 hRδ
  have hRpos : (0 : ℝ) < R := R.2
  have hRR₀ : R₀ ≤ (R : ℝ) := hRge
  obtain ⟨S, w, hS, hcoord, hcell⟩ := exists_dense_cell Q hs p hRpos
  obtain ⟨P, hPper, hPdens⟩ :=
    exists_periodic_of_cell Q hs S w hS hcoord (η := ε / 4) (by positivity)
  refine ⟨P, hPper, ?_⟩
  set u := (volume (ball (0 : Space d) 1)).toReal
  have hu : 0 < u :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_ne_top
  set m := volume (packingRegion Q ∩ ball p (R : ℝ))
  have hm : m ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_ne_top (measure_mono Set.inter_subset_right)
  have hdm : δ < m.toReal / ((R : ℝ) ^ d * u) := by
    rw [finiteRadiusDensity] at hp
    change ENNReal.ofReal δ < m / volume (ball p (R : ℝ)) at hp
    rw [← ENNReal.ofReal_toReal hm, volume_ball_eq p hRpos.le,
      ← ENNReal.ofReal_div_of_pos (by positivity)] at hp
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ0).1 hp
  set c := 2 * (κ * s)
  have hc : 0 ≤ c := by positivity
  have hcellR : m.toReal * s ^ d ≤ S.card * (r ^ d * u) * (((R : ℝ) + c) ^ d * u) := by
    rw [volume_ball_eq 0 hr.le, volume_ball_eq p (by positivity), ← ENNReal.ofReal_toReal hm,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcell
    exact hcell
  set a := S.card * (r ^ d * u) / (s + 4 * r) ^ d
  set x := ((R : ℝ) / (R + c)) ^ d
  set y := (s / (s + 4 * r)) ^ d
  have hax : m.toReal / ((R : ℝ) ^ d * u) * x * y ≤ a := by
    calc m.toReal / ((R : ℝ) ^ d * u) * x * y
        = (m.toReal * s ^ d) / (u * ((R : ℝ) + c) ^ d * (s + 4 * r) ^ d) := by
          simp only [x, y, div_pow]; field_simp
      _ ≤ (S.card * (r ^ d * u) * (((R : ℝ) + c) ^ d * u)) /
            (u * ((R : ℝ) + c) ^ d * (s + 4 * r) ^ d) := by gcongr
      _ = a := by simp only [a]; field_simp
  have hx1 : x ≤ 1 := ratio_pow_le_one d hRpos hc
  have hy1 : y ≤ 1 := ratio_pow_le_one d hs (by positivity)
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hxε : 1 - ε / 4 ≤ x := by
    refine le_trans ?_ (one_sub_le_ratio_pow d hRpos hc)
    have h1 : c / (R : ℝ) ≤ ε / (16 * κ) := by
      rw [div_le_div_iff₀ hRpos (by positivity)]
      have h := (div_le_iff₀ hε).1 hRR₀
      simp only [c]
      nlinarith
    have h2 : (d : ℝ) * (c / R) ≤ κ * (ε / (16 * κ)) :=
      mul_le_mul hdκ h1 (by positivity) hκ.le
    have h3 : κ * (ε / (16 * κ)) = ε / 16 := by field_simp
    linarith
  have hyε : 1 - ε / 4 ≤ y := by
    refine le_trans ?_ (one_sub_le_ratio_pow d hs (by positivity : (0 : ℝ) ≤ 4 * r))
    have h1 : 4 * r / s = ε / (4 * κ) := by simp only [s]; field_simp; ring
    have h2 : (d : ℝ) * (4 * r / s) ≤ κ * (ε / (4 * κ)) := by
      rw [h1]; exact mul_le_mul_of_nonneg_right hdκ (by positivity)
    have h3 : κ * (ε / (4 * κ)) = ε / 4 := by field_simp
    linarith
  have hfinal : Δ - ε ≤ a * (1 - ε / 4) := by
    have hkey := sub_sub_sub_le_mul hδ0 (by rw [hδdef]; linarith : δ ≤ 1) hx0 hx1 hy0 hy1
      (by linarith : 1 - ε / 4 ≤ 1)
    have hz : 0 ≤ 1 - ε / 4 := by linarith
    have hmono : δ * x * y * (1 - ε / 4) ≤ a * (1 - ε / 4) := by
      refine mul_le_mul_of_nonneg_right ?_ hz
      calc δ * x * y ≤ m.toReal / ((R : ℝ) ^ d * u) * x * y := by gcongr
        _ ≤ a := hax
    rw [hδdef] at hkey hmono
    linarith
  calc spherePackingDensity d = ENNReal.ofReal ((Δ - ε) + ε) := by rw [sub_add_cancel, hΔeq]
    _ ≤ ENNReal.ofReal (Δ - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ ≤ upperDensity P + ENNReal.ofReal ε := by
        gcongr
        exact (ENNReal.ofReal_le_ofReal hfinal).trans hPdens

section CohnElkies

variable [NeZero d]

/-- Scaling by a nonzero real as a continuous linear equivalence of `ℝ^d`. -/
def scaleEquiv (d : ℕ) (t : ℝ) (ht : t ≠ 0) : Space d ≃L[ℝ] Space d :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 t ht)

omit [NeZero d] in
theorem scaleEquiv_apply (t : ℝ) (ht : t ≠ 0) (x : Space d) : scaleEquiv d t ht x = t • x := rfl

omit [NeZero d] in
/-- The covolume of `t • ℤ^d` is `|t|^d`. -/
theorem latticeDet_scaleEquiv (t : ℝ) (ht : t ≠ 0) :
    latticeDet (scaleEquiv d t ht) = |t| ^ d := by
  have h : (scaleEquiv d t ht).toLinearEquiv.toLinearMap = t • LinearMap.id := by
    ext x; simp [scaleEquiv_apply]
  rw [latticeDet, h, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow,
    finrank_euclideanSpace, Fintype.card_fin]

/-- **Cohn–Elkies bound for one periodic packing, any minimal distance.** A Schwartz `f` with
`Re f(y) ≤ 0` for `‖y‖ ≥ r`, `Re 𝓕 f ≥ 0` and `Re 𝓕 f(0) > 0` bounds every periodic packing by
`vol(B_{r/2}) · Re f(0) / Re 𝓕 f(0)`: rescale `f` to minimal distance `2ρ`. -/
theorem upperDensity_le_of_isPeriodic_of_cohnElkies {r : ℝ} (hr : 0 < r) (f : 𝓢(Space d, ℂ))
    (hf : ∀ y, r ≤ ‖y‖ → (f y).re ≤ 0) (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re)
    (hF0 : 0 < (𝓕 (⇑f) 0).re) {P : Packing d} (hP : P.IsPeriodic) :
    upperDensity P ≤ ENNReal.ofReal
      ((volume (ball (0 : Space d) (r / 2))).toReal * (f 0).re / (𝓕 (⇑f) 0).re) := by
  rcases P.centers.eq_empty_or_nonempty with hemp | hne
  · rw [upperDensity_eq_zero_of_centers_eq_empty hemp]; exact zero_le
  set ρ := P.radius with hρdef
  have hρ : 0 < ρ := P.radius_pos
  set t : ℝ := r / (2 * ρ) with ht_def
  have ht : 0 < t := by positivity
  set A := scaleEquiv d t ht.ne'
  set g : 𝓢(Space d, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  have hg : ∀ x, g x = f (t • x) := fun x => rfl
  have hdet : latticeDet A = t ^ d := by rw [latticeDet_scaleEquiv, abs_of_pos ht]
  have hFg : ∀ ξ, 𝓕 (⇑g) ξ = ((t ^ d)⁻¹ : ℝ) • 𝓕 (⇑f) (dualMap A ξ) := fun ξ => by
    have h := fourier_comp_continuousLinearEquiv A (⇑f) ξ
    rw [hdet] at h
    exact h
  have hFg_re : ∀ ξ, (𝓕 (⇑g) ξ).re = (t ^ d)⁻¹ * (𝓕 (⇑f) (dualMap A ξ)).re := fun ξ => by
    rw [hFg, Complex.real_smul, Complex.re_ofReal_mul]
  have hdual0 : dualMap A 0 = 0 := map_zero _
  have hg_neg : ∀ y, 2 * P.radius ≤ ‖y‖ → (g y).re ≤ 0 := fun y hy => by
    rw [hg]
    refine hf _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    calc r = t * (2 * ρ) := by simp only [t]; field_simp
      _ ≤ t * ‖y‖ := mul_le_mul_of_nonneg_left hy ht.le
  have hg_F : ∀ ξ, 0 ≤ (𝓕 (⇑g) ξ).re := fun ξ => by
    rw [hFg_re]; exact mul_nonneg (by positivity) (hFf _)
  have hg_F0 : 0 < (𝓕 (⇑g) 0).re := by
    rw [hFg_re, hdual0]; exact mul_pos (by positivity) hF0
  refine (upperDensity_le_of_isPeriodic_cohnElkies hP hne g hg_neg hg_F hg_F0).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  set u := (volume (ball (0 : Space d) 1)).toReal
  have hvol : ∀ {a : ℝ}, 0 ≤ a → (volume (ball (0 : Space d) a)).toReal = a ^ d * u := by
    intro a ha
    rw [volume_ball_eq 0 ha, ENNReal.toReal_ofReal (by positivity)]
  rw [hFg_re, hdual0, hg 0, smul_zero, hvol hρ.le, hvol (by positivity : (0 : ℝ) ≤ r / 2)]
  have htρ : t * ρ = r / 2 := by simp only [t]; field_simp
  have hF0' := hF0.ne'
  field_simp
  rw [← htρ, mul_pow]
  ring

/-- **Cohn–Elkies bound for `Δ_d`** (CE2003 Theorem 3.1, with Appendix A). If a Schwartz
`f : ℝ^d → ℂ` has `Re f(y) ≤ 0` for `‖y‖ ≥ r > 0`, `Re 𝓕 f ≥ 0` everywhere and `Re 𝓕 f(0) > 0`,
then the sphere-packing density of `ℝ^d` is at most `vol(B_{r/2}) · Re f(0) / Re 𝓕 f(0)`. -/
theorem spherePackingDensity_le_of_cohnElkies {r : ℝ} (hr : 0 < r) (f : 𝓢(Space d, ℂ))
    (hf : ∀ y, r ≤ ‖y‖ → (f y).re ≤ 0) (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re)
    (hF0 : 0 < (𝓕 (⇑f) 0).re) :
    spherePackingDensity d ≤ ENNReal.ofReal
      ((volume (ball (0 : Space d) (r / 2))).toReal * (f 0).re / (𝓕 (⇑f) 0).re) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨P, hP, hle⟩ := periodicApproximation_holds (d := d) ε hε
  set B := ENNReal.ofReal
    ((volume (ball (0 : Space d) (r / 2))).toReal * (f 0).re / (𝓕 (⇑f) 0).re)
  calc spherePackingDensity d ≤ upperDensity P + ENNReal.ofReal ε := hle
    _ ≤ B + ENNReal.ofReal ε := by
        gcongr; exact upperDensity_le_of_isPeriodic_of_cohnElkies hr f hf hFf hF0 hP
    _ = B + ε := by rw [ENNReal.ofReal_coe_nnreal]

end CohnElkies

end MathlibExt.Geometry.PackingDensityAnyDim
