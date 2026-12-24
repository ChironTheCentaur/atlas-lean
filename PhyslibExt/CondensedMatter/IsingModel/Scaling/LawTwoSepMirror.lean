/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepOuter

/-!
# The Mirrors and the Margins of Qiu's Two-Block Identity (rung TS4)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`: the chart of a mirror reads the configuration at angle `x` from the mirror
normal. This file collects what a mirror and a shift frame `(n, m)` have to satisfy (`MirrorFrame`),
proves it for the coordinate mirrors and for the diagonal mirrors with a unit frame, and proves that
the outer tests stay at a positive distance from the mirror for all angles of a closed chart
interval.

* `MirrorFrame`: the plane of the mirror is the plane of the configuration, and
  `R_{α + x} e_i = cos x n + sin x m`;
* `MirrorFrame.ofCoord`, `MirrorFrame.ofCoordSwap`, `MirrorFrame.ofDiag`: **the three instances**;
* `MirrorFrame.L_planeRot`: the height of a rotated point;
* `exists_offsetBox`: **one bound `h⋆` for the slab scale and one box, for every angle in
  `[0, a₀]`**, `a₀ + π/128 < π/2`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Filter Topology Set Function
open StatMech.Ising.Scaling.Transfer hiding coordFrame diagFrame
open StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction
open scoped ContDiff Real

variable {d : ℕ}

/-- **A mirror and a shift frame in Qiu's position** for the plane `(i, j)`. -/
structure MirrorFrame (c : ChartMirror d) {i j : Fin d} (hij : i ≠ j)
    (Fr : ShiftFrame c.real) where
  /-- The block normal. -/
  E : QiuNormal c
  /-- The planar frame of the mirror. -/
  Pl : PlanarFrame d
  L_eq : ∀ z, Pl.L z = c.real.L z
  e_eq : Pl.e = E.e
  perp_eq : ∀ z, Pl.perp z = (coordFrame hij).perp z
  /-- The ratio of the block scale to the scale of the shift frame. -/
  κ : ℝ
  κ_pos : 0 < κ
  n_eq : κ • Pl.e = Fr.n
  m_eq : κ • Pl.u = Fr.m
  τperp : ∀ z, c.real.τ ((coordFrame hij).perp z) = (coordFrame hij).perp z
  /-- The block normal is rational. -/
  w : Fin d → ℚ
  w_eq : realVec w = E.e
  /-- The angle of the mirror normal. -/
  α : ℝ
  frame : ∀ x, planeRot i j (α + x) (coordFrame hij).e = Real.cos x • Fr.n + Real.sin x • Fr.m

namespace MirrorFrame

variable {c : ChartMirror d} {i j : Fin d} {hij : i ≠ j} {Fr : ShiftFrame c.real}
  (M : MirrorFrame c hij Fr)

include M

theorem scale_n (h₀ : ℝ) : (M.κ * h₀) • M.Pl.e = h₀ • Fr.n := by
  rw [← M.n_eq, smul_smul, mul_comm]

theorem scale_m (h₀ : ℝ) : (M.κ * h₀) • M.Pl.u = h₀ • Fr.m := by
  rw [← M.m_eq, smul_smul, mul_comm]

theorem L_n : c.real.L Fr.n = M.κ := by
  rw [← M.L_eq, ← M.n_eq, map_smul, M.Pl.L_e, smul_eq_mul, mul_one]

/-- The reflection in the coordinates of the mirror. -/
theorem τ_eq (z : Fin d → ℝ) : c.real.τ z = z - (2 * M.Pl.L z) • M.Pl.e := by
  have hadd : ∀ a b, c.real.τ (a + b) = c.real.τ a + c.real.τ b := fun a b => by
    rw [show a + b = a - (-1 : ℝ) • b by module, Fr.τsub, Fr.τsmul]; module
  have he : M.Pl.e = M.κ⁻¹ • Fr.n := by
    rw [← M.n_eq, smul_smul, inv_mul_cancel₀ M.κ_pos.ne', one_smul]
  have hu : M.Pl.u = M.κ⁻¹ • Fr.m := by
    rw [← M.m_eq, smul_smul, inv_mul_cancel₀ M.κ_pos.ne', one_smul]
  have he' : c.real.τ M.Pl.e = -M.Pl.e := by rw [he, Fr.τsmul, Fr.τn, smul_neg]
  have hu' : c.real.τ M.Pl.u = M.Pl.u := by rw [hu, Fr.τsmul, Fr.τm]
  conv_lhs => rw [← M.Pl.perp_add z]
  rw [hadd, hadd, Fr.τsmul, Fr.τsmul, he', hu', M.perp_eq, M.τperp, ← M.perp_eq, PlanarFrame.perp]
  module

theorem L_τ (z : Fin d → ℝ) : c.real.L (c.real.τ z) = -c.real.L z := by
  rw [M.τ_eq, ← M.L_eq, ← M.L_eq, map_sub, map_smul, M.Pl.L_e, smul_eq_mul]; ring

theorem contDiff_τ : ContDiff ℝ ∞ c.real.τ := by
  rw [funext M.τ_eq]
  exact contDiff_id.sub ((contDiff_const.mul
    (LinearMap.toContinuousLinearMap M.Pl.L).contDiff).smul contDiff_const)

/-- The reflection acts on the frame by the sign of the normal. -/
theorem τ_frame (h₀ a b : ℝ) :
    c.real.τ (h₀ • (a • Fr.n + b • Fr.m)) =
      h₀ • (((((-1 : ℤˣ) : ℤ) : ℝ) * a) • Fr.n + b • Fr.m) := by
  rw [M.τ_eq, map_smul, map_add, map_smul, map_smul, M.L_eq, M.L_n, ← M.m_eq, map_smul, M.Pl.L_u,
    ← M.n_eq]
  simp only [smul_eq_mul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  module

/-- **The height of a rotated point** over the mirror. -/
theorem L_planeRot (x : ℝ) (z : Fin d → ℝ) :
    c.real.L (planeRot i j (M.α + x) z) = M.κ * (Real.cos x * z i - Real.sin x * z j) := by
  have h1 : planeRot i j (π / 2) (coordFrame hij).e = (coordFrame hij).u := by
    funext l
    simp only [planeRot, Real.cos_pi_div_two, Real.sin_pi_div_two, coordFrame]
    by_cases hli : l = i
    · subst hli; simp [hij, hij.symm]
    · by_cases hlj : l = j
      · subst hlj; simp [hli]
      · simp [hli, hlj]
  have h2 : planeRot i j (M.α + x) (coordFrame hij).u =
      -Real.sin x • Fr.n + Real.cos x • Fr.m := by
    rw [← h1, planeRot_add hij, add_assoc, M.frame, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
  have h3 : planeRot i j (M.α + x) z = (coordFrame hij).perp z +
      (z i • (Real.cos x • Fr.n + Real.sin x • Fr.m) +
        z j • (-Real.sin x • Fr.n + Real.cos x • Fr.m)) := by
    conv_lhs => rw [← (coordFrame hij).perp_add z]
    rw [planeRot_add', planeRot_add', planeRot_smul', planeRot_smul', M.frame, h2, planeRot_perp]
    rfl
  have hm : M.Pl.L Fr.m = 0 := by rw [← M.m_eq, map_smul, M.Pl.L_u, smul_zero]
  have hn : M.Pl.L Fr.n = M.κ := by rw [M.L_eq, M.L_n]
  rw [h3, ← M.L_eq, map_add, ← M.perp_eq, M.Pl.L_perp]
  simp only [map_add, map_smul, hm, hn, smul_eq_mul]
  ring

end MirrorFrame

/-! ## The mirrors -/

section Instances

variable {i j : Fin d}

theorem planeRot_e (hij : i ≠ j) (s : ℝ) : planeRot i j s (coordFrame hij).e =
    Real.cos s • Pi.single i (1 : ℝ) + Real.sin s • Pi.single j (1 : ℝ) := by
  funext l
  simp only [planeRot, coordFrame, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hli : l = i
  · subst hli; simp [hij, hij.symm]
  · by_cases hlj : l = j
    · subst hlj; simp [hli]
    · simp [hli, hlj]

theorem norm_single_le (i : Fin d) : ‖(Pi.single i 1 : Fin d → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
  by_cases h : l = i
  · subst h; simp
  · simp [h]

/-- **The coordinate mirror `x_i = 0`**, `α = 0`. -/
noncomputable def MirrorFrame.ofCoord (hij : i ≠ j) (Fr : ShiftFrame (ChartMirror.coord i).real)
    (hn : Fr.n = Pi.single i 1) (hm : Fr.m = Pi.single j 1) :
    MirrorFrame (ChartMirror.coord i) hij Fr where
  E := ⟨Pi.single i 1, by simp [ChartMirror.real, coordReal], norm_single_le i⟩
  Pl := coordFrame hij
  L_eq _ := rfl
  e_eq := rfl
  perp_eq _ := rfl
  κ := 1
  κ_pos := one_pos
  n_eq := by rw [one_smul, hn]; rfl
  m_eq := by rw [one_smul, hm]; rfl
  τperp z := by
    funext k
    change (if k = i then (-1 : ℝ) else 1) * (coordFrame hij).perp z k = _
    by_cases hk : k = i
    · rw [hk, perp_apply_i hij, mul_zero]
    · rw [ite_eq_right hk, one_mul]
  w := Pi.single i 1
  w_eq := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [realVec]
    · simp [realVec, hk]
  α := 0
  frame x := by rw [zero_add, planeRot_e, hn, hm]

/-- The planar frame of the mirror `x_j = 0` in the plane `(i, j)`. -/
noncomputable def swapPlane (hij : i ≠ j) : PlanarFrame d where
  L := LinearMap.proj j
  Y := -LinearMap.proj i
  e := Pi.single j 1
  u := -Pi.single i 1
  L_e := by simp
  L_u := by simp [hij.symm]
  Y_e := by simp [hij]
  Y_u := by simp

/-- **The coordinate mirror `x_j = 0`**, `α = π/2`. -/
noncomputable def MirrorFrame.ofCoordSwap (hij : i ≠ j)
    (Fr : ShiftFrame (ChartMirror.coord j).real)
    (hn : Fr.n = Pi.single j 1) (hm : Fr.m = -Pi.single i 1) :
    MirrorFrame (ChartMirror.coord j) hij Fr where
  E := ⟨Pi.single j 1, by simp [ChartMirror.real, coordReal], norm_single_le j⟩
  Pl := swapPlane hij
  L_eq _ := rfl
  e_eq := rfl
  perp_eq z := by
    simp only [PlanarFrame.perp, swapPlane, coordFrame, LinearMap.neg_apply, LinearMap.proj_apply]
    module
  κ := 1
  κ_pos := one_pos
  n_eq := by rw [one_smul, hn]; rfl
  m_eq := by rw [one_smul, hm]; rfl
  τperp z := by
    funext k
    change (if k = j then (-1 : ℝ) else 1) * (coordFrame hij).perp z k = _
    by_cases hk : k = j
    · rw [hk, perp_apply_j hij, mul_zero]
    · rw [ite_eq_right hk, one_mul]
  w := Pi.single j 1
  w_eq := by
    funext k
    by_cases hk : k = j
    · subst hk; simp [realVec]
    · simp [realVec, hk]
  α := π / 2
  frame x := by
    rw [planeRot_e, hn, hm, add_comm (π / 2), Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    module

/-- The planar frame of the mirror `x_i = x_j`. -/
noncomputable def diagPlane (hij : i ≠ j) : PlanarFrame d where
  L := (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j
  Y := (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj j
  e := (1 / 2 : ℝ) • (Pi.single i 1 - Pi.single j 1)
  u := (1 / 2 : ℝ) • (Pi.single i 1 + Pi.single j 1)
  L_e := by simp [hij, hij.symm]; norm_num
  L_u := by simp [hij, hij.symm]
  Y_e := by simp [hij, hij.symm]
  Y_u := by simp [hij, hij.symm]; norm_num

/-- **The diagonal mirror `x_i = x_j`** with the unit frame `(e_i ∓ e_j)/√2`, `α = -π/4`. The block
scale is `√2` times the scale of the frame. -/
noncomputable def MirrorFrame.ofDiag (hij : i ≠ j) (Fr : ShiftFrame (ChartMirror.diag i j hij).real)
    (hn : Fr.n = (√2 / 2) • (Pi.single i 1 - Pi.single j 1))
    (hm : Fr.m = (√2 / 2) • (Pi.single i 1 + Pi.single j 1)) :
    MirrorFrame (ChartMirror.diag i j hij) hij Fr where
  E := ⟨(1 / 2 : ℝ) • (Pi.single i 1 - Pi.single j 1), by
      simp [ChartMirror.real, diagReal, hij, hij.symm]; norm_num, by
    rw [norm_smul]
    have := (norm_sub_le (Pi.single i 1 : Fin d → ℝ) (Pi.single j 1)).trans
      (add_le_add (norm_single_le i) (norm_single_le j))
    rw [Real.norm_of_nonneg (by norm_num)]
    linarith⟩
  Pl := diagPlane hij
  L_eq _ := rfl
  e_eq := rfl
  perp_eq z := by
    simp only [PlanarFrame.perp, diagPlane, coordFrame, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.proj_apply]
    module
  κ := √2
  κ_pos := by positivity
  n_eq := by rw [hn, diagPlane, smul_smul]; congr 1; ring
  m_eq := by rw [hm, diagPlane, smul_smul]; congr 1; ring
  τperp z := by
    funext k
    change (coordFrame hij).perp z (Equiv.swap i j k) = _
    by_cases hk : k = i
    · rw [hk, Equiv.swap_apply_left, perp_apply_i hij, perp_apply_j hij]
    · by_cases hk' : k = j
      · rw [hk', Equiv.swap_apply_right, perp_apply_i hij, perp_apply_j hij]
      · rw [Equiv.swap_apply_of_ne_of_ne hk hk']
  w := (1 / 2 : ℚ) • (Pi.single i 1 - Pi.single j 1)
  w_eq := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [realVec, hij]
    · by_cases hk' : k = j
      · subst hk'; simp [realVec, hk]
      · simp [realVec, hk, hk']
  α := -(π / 4)
  frame x := by
    rw [planeRot_e, hn, hm, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    module

end Instances

/-! ## The margin -/

section Margin

variable {i j : Fin d}

/-- The lower bound of the height of a sector over the angles `[0, a₀]`. -/
theorem sector_height {a₀ x : ℝ} (ha : a₀ + π / 128 < π / 2) (hx : x ∈ Icc 0 a₀) {s t : ℝ}
    (hs : 0 < s) (ht : |t| < tanδ * s) :
    s * (Real.cos a₀ - tanδ * Real.sin a₀) ≤ Real.cos x * s - Real.sin x * t := by
  have hπ := Real.pi_pos
  have h1 : Real.cos a₀ ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith) hx.2
  have h2 : Real.sin x ≤ Real.sin a₀ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1]) (by linarith) hx.2
  have h3 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
  have h4 : Real.sin x * t ≤ Real.sin a₀ * (tanδ * s) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self t).trans ht.le) h3).trans
      (mul_le_mul_of_nonneg_right h2 ((abs_nonneg t).trans ht.le))
  nlinarith

theorem sector_const_pos {a₀ : ℝ} (ha0 : 0 ≤ a₀) (ha : a₀ + π / 128 < π / 2) :
    0 < Real.cos a₀ - tanδ * Real.sin a₀ := by
  have hπ := Real.pi_pos
  have h1 : 0 < Real.cos (π / 128) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : 0 < Real.cos (a₀ + π / 128) := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha⟩
  rw [Real.cos_add] at h2
  have h3 : Real.cos a₀ - tanδ * Real.sin a₀ =
      (Real.cos a₀ * Real.cos (π / 128) - Real.sin a₀ * Real.sin (π / 128)) /
        Real.cos (π / 128) := by
    rw [tanδ, Real.tan_eq_sin_div_cos]; field_simp
  rw [h3]; positivity

variable {c : ChartMirror d} {hij : i ≠ j} {Fr : ShiftFrame c.real} (M : MirrorFrame c hij Fr)

theorem mem_tsupport_rotTests {k : ℕ} {g : Fin k → (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Fin d → ℝ}
    (hσ : Continuous σ) (θ : ℝ) (l : Fin k) {w : Fin d → ℝ}
    (hw : w ∈ tsupport (rotTests i j g θ l ∘ σ)) : planeRot i j (-θ) (σ w) ∈ tsupport (g l) :=
  tsupport_comp_subset_preimage (g l) ((continuous_planeRot' (-θ)).comp hσ) hw

include M in
/-- **One slab scale and one box for all angles of a closed chart interval.** The outer tests lie in
the sector of sign `s`, are read through `σ` (the reflection for `s = -1`, the identity for
`s = 1`), and are rotated by `α + x`, `x ∈ [0, a₀]`. -/
theorem exists_offsetBox {a₀ : ℝ} (ha0 : 0 ≤ a₀) (ha : a₀ + π / 128 < π / 2) (s : ℤˣ)
    {σ : (Fin d → ℝ) → Fin d → ℝ} (hσ : Continuous σ)
    (hσL : ∀ w, c.real.L w = ((s : ℤ) : ℝ) * c.real.L (σ w))
    (hσb : ∀ (B : ℝ) w, (∀ l, |σ w l| ≤ B) → ∀ l, |w l| ≤ B) {k : ℕ}
    {g : Fin k → (Fin d → ℝ) → ℝ} (hgc : ∀ l, HasCompactSupport (g l))
    (hsec : ∀ l, ∀ z ∈ tsupport (g l), 0 < ((s : ℤ) : ℝ) * z i ∧
      |z j| < tanδ * (((s : ℤ) : ℝ) * z i)) :
    ∃ hs > 0, ∃ R : Fin k → ℕ, (∀ l, 1 ≤ R l) ∧ ∀ h₀ ∈ Ioc 0 hs, ∀ x ∈ Icc 0 a₀,
      OffsetBox c.real (fun l => rotTests i j g (M.α + x) l ∘ σ) ((2 * h₀) • Fr.n)
        ((h₀ * -((s : ℤ) : ℝ)) • Fr.n) (-(h₀ • Fr.m)) R := by
  -- a lower bound of the height and an upper bound of the coordinates on the supports
  have hη : ∀ l, ∃ η > 0, ∀ z ∈ tsupport (g l), η ≤ ((s : ℤ) : ℝ) * z i := fun l => by
    rcases (tsupport (g l)).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by simp [he] at hz⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := (hgc l).isCompact.exists_isMinOn hne
        (continuous_const.mul (continuous_apply i) :
          Continuous fun z : Fin d → ℝ => ((s : ℤ) : ℝ) * z i).continuousOn
      exact ⟨_, (hsec l z₀ hz₀).1, fun z hz => hmin hz⟩
  choose η hη0 hη using hη
  choose C hC using fun l => (hgc l).isCompact.isBounded.exists_norm_le
  obtain ⟨η₀, hη₀, hηle⟩ : ∃ η₀ > 0, ∀ l, η₀ ≤ η l := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨1, one_pos, fun l => hk.elim l⟩
    · obtain ⟨l₀, hl₀⟩ := Finite.exists_min η
      exact ⟨η l₀, hη0 l₀, hl₀⟩
  set m₀ := Real.cos a₀ - tanδ * Real.sin a₀
  have hm₀ : 0 < m₀ := sector_const_pos ha0 ha
  have hs2 := unit_mul_self_real s
  have hs1 : |((s : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  refine ⟨min 1 (η₀ * m₀ / 4), by positivity,
    fun l => ⌈2 * C l + 4 * (‖Fr.n‖ + ‖Fr.m‖)⌉₊ + 1,
    fun l => Nat.le_add_left 1 _, fun h₀ hh x hx => ?_⟩
  have hh1 : h₀ ≤ 1 := hh.2.trans (min_le_left _ _)
  have hh2 : h₀ ≤ η₀ * m₀ / 4 := hh.2.trans (min_le_right _ _)
  refine offsetBox_of_margin (Pl := M.Pl) M.L_eq (h := M.κ * h₀)
    (mul_pos M.κ_pos hh.1).le hh.1.le (M.scale_n h₀) (M.scale_m h₀) s (fun l w hw => ?_)
    fun l w hw k' => ?_
  · have hz := mem_tsupport_rotTests hσ _ l hw
    set z := planeRot i j (-(M.α + x)) (σ w)
    have hzw : σ w = planeRot i j (M.α + x) z := by
      rw [planeRot_add hij, add_neg_cancel, planeRot_zero]
    obtain ⟨h1, h2⟩ := hsec l z hz
    have h3 := sector_height ha hx (t := ((s : ℤ) : ℝ) * z j) h1 (by rwa [abs_mul, hs1, one_mul])
    have h4 : η₀ * m₀ ≤ (((s : ℤ) : ℝ) * z i) * m₀ :=
      mul_le_mul_of_nonneg_right ((hηle l).trans (hη l z hz)) hm₀.le
    rw [hσL, hzw, M.L_planeRot]
    have h5 : 4 * h₀ ≤ ((s : ℤ) : ℝ) * (Real.cos x * z i - Real.sin x * z j) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 M.κ_pos.le
    linarith
  · have hz := mem_tsupport_rotTests hσ _ l hw
    have h1 := hσb (2 * C l) w (planeRot_bound hij _ _ (C l) fun l' =>
      ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ l')).trans (hC l _ hz)) k'
    have h2 : h₀ * (‖Fr.n‖ + ‖Fr.m‖) ≤ ‖Fr.n‖ + ‖Fr.m‖ :=
      mul_le_of_le_one_left (by positivity) hh1
    push_cast
    linarith [Nat.le_ceil (2 * C l + 4 * (‖Fr.n‖ + ‖Fr.m‖))]

theorem contDiff_rotTests {k : ℕ} {g : Fin k → (Fin d → ℝ) → ℝ} (hg : ∀ l, ContDiff ℝ ∞ (g l))
    {σ : (Fin d → ℝ) → Fin d → ℝ} (hσ : ContDiff ℝ ∞ σ) (θ : ℝ) (l : Fin k) :
    ContDiff ℝ ∞ (rotTests i j g θ l ∘ σ) :=
  (hg l).comp (((contDiff_planeRot (i := i) (j := j)).comp
    (contDiff_const.prodMk contDiff_id)).comp hσ)

include hij in
theorem hasCompactSupport_rotTests {k : ℕ} {g : Fin k → (Fin d → ℝ) → ℝ}
    (hgc : ∀ l, HasCompactSupport (g l)) {σ : (Fin d → ℝ) → Fin d → ℝ}
    (hσb : ∀ (B : ℝ) w, (∀ l, |σ w l| ≤ B) → ∀ l, |w l| ≤ B) (θ : ℝ) (l : Fin k) :
    HasCompactSupport (rotTests i j g θ l ∘ σ) := by
  obtain ⟨C, hC⟩ := (hgc l).isCompact.isBounded.exists_norm_le
  refine HasCompactSupport.intro (isCompact_Icc (a := fun _ : Fin d => -(2 * C))
    (b := fun _ => 2 * C)) fun w hw => ?_
  by_contra h
  have h1 := hσb (2 * C) w (planeRot_bound hij (-θ) _ C fun l' =>
    ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm _ l')).trans
      (hC _ (subset_tsupport _ h)))
  exact hw ⟨fun l' => (abs_le.1 (h1 l')).1, fun l' => (abs_le.1 (h1 l')).2⟩

/-- The reflection keeps the boxes. -/
theorem abs_le_of_τ (Fr : ShiftFrame c.real) (B : ℝ) (w : Fin d → ℝ)
    (hw : ∀ l, |c.real.τ w l| ≤ B) (l : Fin d) : |w l| ≤ B := by
  classical
  refine Fr.τbox B (fun z => if ∀ l, |z l| ≤ B then 1 else 0) (fun z hz => ?_) w ?_ l
  · by_contra h; exact hz (ite_eq_right h)
  · rw [comp_apply, ite_eq_left hw]; exact one_ne_zero

end Margin

end StatMech.Ising.Scaling.Law.TwoSep
