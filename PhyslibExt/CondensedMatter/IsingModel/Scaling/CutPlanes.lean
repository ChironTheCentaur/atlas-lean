/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutBound
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CutGeometry
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TransferStepCritical

/-!
# Cut planes for allowed normals (Qiu, `sec:raw`, piece 3e-3d)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:raw`. An allowed normal `b` (`e_c`, or `e_c − e_{c'}`) and an integer height `h`
give a reflection-positive transfer step along `b`: the axial step through the site plane
`x_c = h`, or the diagonal step through `x_c − x_{c'} = h`. Its height function is
`b·x − h`, and a step raises it by `κ ∈ {1, 2}`. So a gap `G ≥ 4ℓ + 4S` in the projections
`b·Y_i` between the labels in `U` and the rest, with coefficients supported in `|z_l| ≤ S`,
puts the upper sites `ℓ` steps above and the lower sites `ℓ` steps below one plane:

* `exists_cut_step`: the step and its height function;
* `exists_cut_plane`: the plane and the margins `hup`, `hlo` of `CutBound`;
* `norm_Hcut_diff_le_of_gap`, `exists_Hcut_slice_of_gap`: the two consequences for `H`.
-/

@[expose] public section

open MeasureTheory Finset

namespace StatMech.Ising.Scaling.CutPlanes

open StatMech.Lattice StatMech.Ising StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.TransferStep StatMech.Ising.Scaling.TransferStepLattice
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.CutGeometry
open StatMech.Ising.Scaling.CutBound StatMech.Ising.Scaling.CutoffBinomial
open StatMech.Ising.Scaling.RawDiffInversion StatMech.Ising.Scaling.HcutSmeared
open StatMech.Ising.Scaling.SmearedObservables StatMech.Ising.Scaling.Transfer

/-- The integer projection `b·x`. -/
def dotZ (b : Fin 3 → ℤ) (x : Site 3) : ℤ := ∑ l, b l * x l

theorem dotZ_single (c : Fin 3) (x : Site 3) : dotZ (Pi.single c 1) x = x c := by
  simp [dotZ, Pi.single_apply]

theorem dotZ_diag (c c' : Fin 3) (x : Site 3) :
    dotZ (Pi.single c 1 - Pi.single c' 1) x = x c - x c' := by
  simp [dotZ, Pi.single_apply, sub_mul, sum_sub_distrib]

theorem dotZ_add (b : Fin 3 → ℤ) (x y : Site 3) : dotZ b (x + y) = dotZ b x + dotZ b y := by
  simp [dotZ, mul_add, sum_add_distrib]

theorem abs_dotZ_le {b : Fin 3 → ℤ} {c : Fin 3} (hb : IsAllowedNormal b c) {z : Site 3} {S : ℤ}
    (hz : ∀ l, |z l| ≤ S) : |dotZ b z| ≤ 2 * S := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (hz c)
  rcases hb with rfl | ⟨c', _, rfl⟩
  · rw [dotZ_single]; linarith [hz c]
  · rw [dotZ_diag]
    calc |z c - z c'| ≤ |z c| + |z c'| := abs_sub _ _
      _ ≤ 2 * S := by linarith [hz c, hz c']

/-- **The transfer step along an allowed normal.** -/
theorem exists_cut_step {b : Fin 3 → ℤ} {c : Fin 3} (hb : IsAllowedNormal b c) (h : ℤ) :
    ∃ (R₀ : SiteReflection 3) (A : Site 3)
      (D : StepData (reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt (by norm_num) A))
        (halfL2 (critFree 3) {x | 0 ≤ R₀.ℓ (x - A)})),
      (∀ x, D.U x = stepL2 (by norm_num) b x) ∧ (∀ x, D.U' x = stepL2 (by norm_num) (-b) x) ∧
      ∃ κ : ℤ, 1 ≤ κ ∧ κ ≤ 2 ∧
        (∀ x (m : ℤ), R₀.ℓ (x - m • b - A) = dotZ b x - h - m * κ) ∧
        (∀ x (m : ℤ), R₀.ℓ (R₀.θ (x - A) - m • b) = h - dotZ b x - m * κ) := by
  rcases hb with rfl | ⟨c', hc', rfl⟩
  · refine ⟨coordRefl c, Pi.single c h, axialStepCrit (by norm_num) c h, fun _ => rfl,
      fun _ => rfl, 1, le_rfl, by norm_num, fun x m => ?_, fun x m => ?_⟩
    · simp [coordRefl, dotZ_single]; ring
    · simp [coordRefl, dotZ_single]
  · have hcc : c ≠ c' := Ne.symm hc'
    refine ⟨diagRefl hcc, Pi.single c h, diagStep (by norm_num) hcc (Pi.single c h),
      fun _ => rfl, fun _ => rfl, 2, by norm_num, le_rfl, fun x m => ?_, fun x m => ?_⟩
    · simp [diagRefl, dotZ_diag, hc']; ring
    · simp [diagRefl, dotZ_diag, hc', hcc]; ring

/-- A threshold between two finite families with a gap. -/
theorem exists_threshold {ι : Type*} (s t : Finset ι) (a : ι → ℤ) (G : ℤ)
    (h : ∀ i ∈ s, ∀ j ∈ t, a i + G ≤ a j) :
    ∃ τ : ℤ, (∀ i ∈ s, a i ≤ τ) ∧ ∀ j ∈ t, τ + G ≤ a j := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨0, by simp, by simp⟩
    · refine ⟨t.inf' ht a - G, by simp, fun j hj => ?_⟩
      have := inf'_le a hj; linarith
  · refine ⟨s.sup' hs a, fun i hi => le_sup' a hi, fun j hj => ?_⟩
    obtain ⟨i, hi, hia⟩ := exists_mem_eq_sup' hs a
    rw [hia]; exact h i hi j hj

/-- **The cut plane**: a gap `G ≥ 4ℓ + 4S` between the projections of the labels in `U` and the
rest gives the step along `b` with upper sites `ℓ` steps above, lower sites `ℓ` steps below. -/
theorem exists_cut_plane {b : Fin 3 → ℤ} {c : Fin 3} (hb : IsAllowedNormal b c) {k : ℕ}
    (Y : Fin k → Site 3) (φ : Fin k → Site 3 →₀ ℂ) (U : Finset (Fin k)) (S : ℤ)
    (hS : ∀ i, ∀ z ∈ (φ i).support, ∀ l, |z l| ≤ S) (ℓ : ℕ) (G : ℤ)
    (hG : 4 * (ℓ : ℤ) + 4 * S ≤ G)
    (hgap : ∀ i ∈ U, ∀ i' ∈ Uᶜ, dotZ b (Y i') + G ≤ dotZ b (Y i)) :
    ∃ (R₀ : SiteReflection 3) (A : Site 3)
      (D : StepData (reflL2 (R₀.actAt A) (R₀.measurePreserving_actAt (by norm_num) A))
        (halfL2 (critFree 3) {x | 0 ≤ R₀.ℓ (x - A)})),
      (∀ x, D.U x = stepL2 (by norm_num) b x) ∧ (∀ x, D.U' x = stepL2 (by norm_num) (-b) x) ∧
      (∀ i ∈ U, ∀ z ∈ (φ i).support, 0 ≤ R₀.ℓ (Y i + z - (ℓ : ℤ) • b - A)) ∧
      (∀ i ∈ Uᶜ, ∀ z ∈ (φ i).support, 0 ≤ R₀.ℓ (R₀.θ (Y i + z - A) - (ℓ : ℤ) • b)) := by
  obtain ⟨τ, hlo, hup⟩ := exists_threshold Uᶜ U (fun i => dotZ b (Y i)) G
    fun i' hi' i hi => hgap i hi i' hi'
  obtain ⟨R₀, A, D, hU, hU', κ, hκ1, hκ2, hℓ, hθ⟩ := exists_cut_step hb (τ + 2 * S + 2 * ℓ)
  have hℓκ : (ℓ : ℤ) * κ ≤ ℓ * 2 := mul_le_mul_of_nonneg_left hκ2 (by positivity)
  have hℓκ0 : 0 ≤ (ℓ : ℤ) * κ := mul_nonneg (by positivity) (by omega)
  refine ⟨R₀, A, D, hU, hU', fun i hi z hz => ?_, fun i hi z hz => ?_⟩
  · rw [hℓ, dotZ_add]
    have := abs_le.1 (abs_dotZ_le hb (hS i z hz))
    have := hup i hi
    linarith
  · rw [hθ, dotZ_add]
    have := abs_le.1 (abs_dotZ_le hb (hS i z hz))
    have := hlo i hi
    linarith

/-- **The difference of `H` across a gap.** -/
theorem norm_Hcut_diff_le_of_gap {b : Fin 3 → ℤ} {c : Fin 3} (hb : IsAllowedNormal b c) {k : ℕ}
    {n : ℕ} (hn : 2 ≤ n) (ξ : Fin (k * 3) → ℝ)
    (Y : Fin k → Site 3) (φ : Fin k → Site 3 →₀ ℂ) (U : Finset (Fin k)) (S : ℤ)
    (hS : ∀ i, ∀ z ∈ (φ i).support, ∀ l, |z l| ≤ S) (ℓ p : ℕ) (hℓ : 1 ≤ ℓ) (G : ℤ)
    (hG : 4 * (ℓ : ℤ) + 4 * S ≤ G)
    (hgap : ∀ i ∈ U, ∀ i' ∈ Uᶜ, dotZ b (Y i') + G ≤ dotZ b (Y i))
    {K R : ℕ} (hR : R ≤ K * n) (hY : ∀ i, ∀ z ∈ (φ i).support, Y i + z ∈ symBox 3 R) :
    ‖((shiftY (flatSite k (cutDir b U)) - 1) ^ p) (Hcut n ξ (flatCorr n k) (ptCut k φ))
        (flatSite k Y)‖ ≤
      (fieldNorm 3 n ^ k)⁻¹ * (fixedB 3 K n Uᶜ.card * fixedB 3 K n U.card *
        ∏ i, l2 (φ i)) * ((p : ℝ) / (2 * ℓ)) ^ p := by
  obtain ⟨R₀, A, D, hU, hU', hup, hlo⟩ := exists_cut_plane hb Y φ U S hS ℓ G hG hgap
  exact norm_Hcut_diff_le R₀ A b D hU hU' hn ξ Y φ U ℓ p hℓ hup hlo hR hY

/-- **The slice of `H` across a gap.** -/
theorem exists_Hcut_slice_of_gap {b : Fin 3 → ℤ} {c : Fin 3} (hb : IsAllowedNormal b c) {k : ℕ}
    {n : ℕ} (hn : 2 ≤ n) (ξ : Fin (k * 3) → ℝ)
    (Y : Fin k → Site 3) (φ : Fin k → Site 3 →₀ ℂ) (U : Finset (Fin k)) (S : ℤ)
    (hS : ∀ i, ∀ z ∈ (φ i).support, ∀ l, |z l| ≤ S) (ℓ : ℕ) (G : ℤ)
    (hG : 4 * (ℓ : ℤ) + 4 * S ≤ G)
    (hgap : ∀ i ∈ U, ∀ i' ∈ Uᶜ, dotZ b (Y i') + G ≤ dotZ b (Y i))
    {K R : ℕ} (hR : R ≤ K * n) (hY : ∀ i, ∀ z ∈ (φ i).support, Y i + z ∈ symBox 3 R)
    {u : ℝ} (h8 : 8 * u * n < 2 * ℓ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.closedBall 0 (8 * u)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (8 * u), ‖f z‖ ≤
        (fieldNorm 3 n ^ k)⁻¹ * (fixedB 3 K n Uᶜ.card * fixedB 3 K n U.card * ∏ i, l2 (φ i))) ∧
      ∀ j : ℤ, -(2 * ℓ : ℤ) < j → f (((j : ℝ) / n : ℝ) : ℂ) =
        Hcut n ξ (flatCorr n k) (ptCut k φ) (flatSite k (Y + j • cutDir b U)) := by
  obtain ⟨R₀, A, D, hU, hU', hup, hlo⟩ := exists_cut_plane hb Y φ U S hS ℓ G hG hgap
  exact exists_Hcut_slice R₀ A b D hU hU' hn ξ Y φ U ℓ hup hlo hR hY h8

end StatMech.Ising.Scaling.CutPlanes
