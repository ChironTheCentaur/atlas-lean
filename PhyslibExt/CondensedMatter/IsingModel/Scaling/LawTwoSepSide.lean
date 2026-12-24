/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepGeom

/-!
# The Side Conditions of Qiu's Blocks (rung TS4, block tests)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`: the slab blocks carry a planar density and the test of the remaining
coordinates, the planar mass of the centre test. This file builds the block profile from the centre
test of the two-centre configuration and proves that the resulting edge tests are Qiu's
(`IsQiuSide`).

* `planarMass`: the planar mass of a centre test `ρ ⊗ f` over the point `P.perp z`, continuous,
  bounded and supported over `tsupport f`, with no slab scale in it;
* `fibreMass_qiuPos`: **`fibreMass = h⁻² planarMass`** for the position map of the slab of scale
  `h`, with either sign;
* `SideData`, `SideData.profile`: Qiu's block profile of scale `h`; the box and the sup bounds do
  not depend on `h`;
* `qiuSide`, `isQiuSide_qiuSide`: **the edge tests of one side are Qiu's**, for the sign `-1` (left,
  read in the mirror) and `+1` (right).

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Filter Topology Set Function
open StatMech.Ising.Scaling.Transfer hiding coordFrame
open StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.LawL4 StatMech.Ising.Scaling.TruncatedEvenLaw
open StatMech.Ising.Scaling.Law.Polar StatMech.Ising.Scaling.RealAxisPairing
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction

variable {d : ℕ}

/-! ## The planar mass -/

section Mass

/-- A sign on the first coordinate does not change a planar integral. -/
theorem integral_sign (s : ℤˣ) (F : (Fin 2 → ℝ) → ℝ) :
    ∫ p : Fin 2 → ℝ, F ![((s : ℤ) : ℝ) * p 0, p 1] = ∫ p, F p := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine integral_congr_ae (Eventually.of_forall fun p => congrArg F ?_)
    ext i; fin_cases i <;> simp
  · have h := volume_preserving_pi (f := ![fun t : ℝ => -t, fun t : ℝ => t]) fun i => by
      fin_cases i
      · exact Measure.measurePreserving_neg volume
      · exact MeasurePreserving.id volume
    have he : MeasurableEmbedding fun (a : Fin 2 → ℝ) (i : Fin 2) =>
        (![fun t : ℝ => -t, fun t : ℝ => t] : Fin 2 → ℝ → ℝ) i (a i) := by
      refine Continuous.measurableEmbedding (continuous_pi fun i => ?_) fun a b hab => ?_
      · fin_cases i
        · exact (continuous_apply 0).neg
        · exact continuous_apply 1
      · funext i
        have := congrFun hab i
        fin_cases i
        · exact neg_injective this
        · exact this
    rw [← h.integral_comp he]
    refine integral_congr_ae (Eventually.of_forall fun p => congrArg F ?_)
    ext i; fin_cases i <;> simp

variable (P Pl : PlanarFrame d)

/-- The planar point `q₁ e + q₂ u` of a frame. -/
noncomputable def planarPt (q : Fin 2 → ℝ) : Fin d → ℝ := q 0 • Pl.e + q 1 • Pl.u

theorem continuous_planarPt : Continuous (planarPt Pl) := by unfold planarPt; fun_prop

theorem planarPt_L (q : Fin 2 → ℝ) : Pl.L (planarPt Pl q) = q 0 := by
  simp [planarPt, Pl.L_e, Pl.L_u]

theorem planarPt_Y (q : Fin 2 → ℝ) : Pl.Y (planarPt Pl q) = q 1 := by
  simp [planarPt, Pl.Y_e, Pl.Y_u]

theorem perp_planarPt (q : Fin 2 → ℝ) : Pl.perp (planarPt Pl q) = 0 := by
  rw [PlanarFrame.perp, planarPt_L, planarPt_Y, planarPt]; abel

theorem perp_add' (z w : Fin d → ℝ) : P.perp (z + w) = P.perp z + P.perp w := by
  simp only [PlanarFrame.perp, map_add]; module

theorem perp_perp (z : Fin d → ℝ) : P.perp (P.perp z) = P.perp z := by
  conv_lhs => rw [PlanarFrame.perp, P.L_perp, P.Y_perp]
  simp

/-- The planar weight of a centre test, in the coordinates of the mirror frame. -/
noncomputable def planarWt (ρ : ℝ × ℝ → ℝ) (q : Fin 2 → ℝ) : ℝ :=
  ρ (P.L (planarPt Pl q), P.Y (planarPt Pl q))

/-- **The planar mass of the centre test** `ρ ⊗ f` over the axis point `P.perp z`. -/
noncomputable def planarMass (ρ : ℝ × ℝ → ℝ) (f : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) : ℝ :=
  ∫ q, planarWt P Pl ρ q * f (P.perp z + planarPt Pl q)

variable {P Pl} {ρ : ℝ × ℝ → ℝ} {f : (Fin d → ℝ) → ℝ}

theorem continuous_planarWt (hρ : Continuous ρ) : Continuous (planarWt P Pl ρ) :=
  hρ.comp ((P.L.continuous_of_finiteDimensional.comp (continuous_planarPt Pl)).prodMk
    (P.Y.continuous_of_finiteDimensional.comp (continuous_planarPt Pl)))

theorem hasCompactSupport_planarWt (hP : ∀ z, Pl.perp z = P.perp z) (hρc : HasCompactSupport ρ) :
    HasCompactSupport (planarWt P Pl ρ) := by
  set Ψ : ℝ × ℝ → Fin 2 → ℝ := fun a =>
    ![Pl.L (a.1 • P.e + a.2 • P.u), Pl.Y (a.1 • P.e + a.2 • P.u)]
  have hw : Continuous fun a : ℝ × ℝ => a.1 • P.e + a.2 • P.u := by fun_prop
  have hΨ : Continuous Ψ := continuous_pi fun i => by
    fin_cases i
    · exact Pl.L.continuous_of_finiteDimensional.comp hw
    · exact Pl.Y.continuous_of_finiteDimensional.comp hw
  refine HasCompactSupport.intro (hρc.isCompact.image hΨ) fun q hq => ?_
  by_contra h
  refine hq ⟨_, subset_tsupport _ h, ?_⟩
  have h1 : P.L (planarPt Pl q) • P.e + P.Y (planarPt Pl q) • P.u = planarPt Pl q := by
    have := P.perp_add (planarPt Pl q)
    rwa [← hP, perp_planarPt, zero_add] at this
  ext i
  fin_cases i
  · exact (congrArg Pl.L h1).trans (planarPt_L Pl q)
  · exact (congrArg Pl.Y h1).trans (planarPt_Y Pl q)

theorem integrable_planarWt (hP : ∀ z, Pl.perp z = P.perp z) (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) : Integrable (planarWt P Pl ρ) :=
  (continuous_planarWt hρ).integrable_of_hasCompactSupport (hasCompactSupport_planarWt hP hρc)

theorem continuous_perp' (P : PlanarFrame d) : Continuous P.perp :=
  (continuous_id.sub (P.L.continuous_of_finiteDimensional.smul continuous_const)).sub
    (P.Y.continuous_of_finiteDimensional.smul continuous_const)

theorem continuous_planarMass (hP : ∀ z, Pl.perp z = P.perp z) (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) (hf : Continuous f) {Bf : ℝ} (hBf : ∀ z, |f z| ≤ Bf) :
    Continuous (planarMass P Pl ρ f) := by
  refine continuous_of_dominated (bound := fun q => |planarWt P Pl ρ q| * Bf) (fun z => ?_)
    (fun z => Eventually.of_forall fun q => ?_)
    ((integrable_planarWt hP hρ hρc).abs.mul_const _) (Eventually.of_forall fun q => ?_)
  · exact ((continuous_planarWt hρ).mul
      (hf.comp (continuous_const.add (continuous_planarPt Pl)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hBf _) (abs_nonneg _)
  · exact continuous_const.mul (hf.comp ((continuous_perp' P).add continuous_const))

theorem abs_planarMass_le (hP : ∀ z, Pl.perp z = P.perp z) (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) {Bf : ℝ} (hBf : ∀ z, |f z| ≤ Bf) (z : Fin d → ℝ) :
    |planarMass P Pl ρ f z| ≤ (∫ q, |planarWt P Pl ρ q|) * Bf := by
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_planarWt hP hρ hρc).abs.mul_const _)
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hBf _) (abs_nonneg _)

theorem planarMass_ne (hP : ∀ z, Pl.perp z = P.perp z) {z : Fin d → ℝ}
    (hz : planarMass P Pl ρ f z ≠ 0) : ∃ p ∈ tsupport f, P.perp z = P.perp p := by
  obtain ⟨q, hq⟩ : ∃ q, planarWt P Pl ρ q * f (P.perp z + planarPt Pl q) ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hz (integral_eq_zero_of_ae (Eventually.of_forall hcon))
  refine ⟨_, subset_tsupport _ (right_ne_zero_of_mul hq), ?_⟩
  rw [perp_add', perp_perp, ← hP (planarPt Pl q), perp_planarPt, add_zero]

theorem planarMass_add (hP : ∀ z, Pl.perp z = P.perp z) (z : Fin d → ℝ) (a : ℝ) :
    planarMass P Pl ρ f (z - a • Pl.e) = planarMass P Pl ρ f z := by
  have h1 : P.perp (z - a • Pl.e) = P.perp z := by
    rw [← hP, ← hP]
    simp only [PlanarFrame.perp, map_sub, map_smul, Pl.L_e, Pl.Y_e, smul_eq_mul]
    module
  simp only [planarMass, h1]

theorem qiuPos_move_zero (Pl : PlanarFrame d) {h : ℝ} (hh : h ≠ 0) (s : ℤˣ) (z : Fin d → ℝ) :
    (qiuPos Pl hh s).move z 0 = Pl.perp z + (2 * h) • Pl.e := by
  have hs := unit_mul_self_real s
  have h1 : (s : ℤ) * -((s : ℤ) * Pl.L z / h + -2 * (s : ℤ)) = -(Pl.L z / h) + 2 := by
    linear_combination (-(Pl.L z / h) + 2) * hs
  have h2 : (qiuPos Pl hh s).move z 0 = z + h • (((s : ℤ) *
      -((s : ℤ) * Pl.L z / h + -2 * (s : ℤ))) • Pl.e + (-(Pl.Y z / h + 0)) • Pl.u) := by
    simp only [PosMap.move, PosMap.pos, zero_sub]; rfl
  rw [h2, h1, PlanarFrame.perp, smul_add, smul_smul, smul_smul,
    show h * (-(Pl.L z / h) + 2) = -Pl.L z + 2 * h by field_simp,
    show h * -(Pl.Y z / h + 0) = -Pl.Y z by field_simp; ring]
  module

/-- **The mass on the fibres of Qiu's position map** is `h⁻²` times the planar mass. -/
theorem fibreMass_qiuPos (hP : ∀ z, Pl.perp z = P.perp z) {h : ℝ} (hh : 0 < h) (s : ℤˣ)
    (z : Fin d → ℝ) :
    fibreMass P (qiuPos Pl hh.ne' s) ρ f z = (h ^ 2)⁻¹ * planarMass P Pl ρ f z := by
  set Φ : (Fin 2 → ℝ) → ℝ := fun q => planarWt P Pl ρ q * f (P.perp z + planarPt Pl q) with hΦ
  have hmove : ∀ p, (qiuPos Pl hh.ne' s).move z p =
      P.perp z + planarPt Pl (![2 * h, 0] + h • ![((s : ℤ) : ℝ) * p 0, p 1]) := fun p => by
    rw [PosMap.move_eq, qiuPos_move_zero, qiuPos_D, hP]
    simp only [planarPt, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    module
  have h1 : ∀ p, ρ (P.L ((qiuPos Pl hh.ne' s).move z p), P.Y ((qiuPos Pl hh.ne' s).move z p)) *
      f ((qiuPos Pl hh.ne' s).move z p) =
      (fun p => Φ (![2 * h, 0] + h • p)) ![((s : ℤ) : ℝ) * p 0, p 1] := fun p => by
    simp only [hmove, hΦ, planarWt, map_add P.L (P.perp z), map_add P.Y (P.perp z), P.L_perp,
      P.Y_perp, zero_add]
  rw [fibreMass]
  simp only [h1]
  rw [integral_sign s fun p => Φ (![2 * h, 0] + h • p),
    Measure.integral_comp_smul volume (fun p => Φ (![2 * h, 0] + p)) h,
    integral_add_left_eq_self Φ ![2 * h, 0]]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]
  rw [abs_of_pos (inv_pos.2 (pow_pos hh 2))]
  rfl

end Mass

/-! ## The block profile -/

section Profile

/-- A continuous plateau: `1` on `[-1, 1]`, `0` off `(-2, 2)`. -/
noncomputable def plateau (t : ℝ) : ℝ := max 0 (min 1 (2 - |t|))

theorem continuous_plateau : Continuous plateau := by unfold plateau; fun_prop

theorem plateau_eq_one {t : ℝ} (ht : |t| ≤ 1) : plateau t = 1 := by
  rw [plateau, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem abs_lt_of_plateau_ne {t : ℝ} (ht : plateau t ≠ 0) : |t| < 2 := by
  by_contra h
  push Not at h
  exact ht (by rw [plateau, max_eq_left ((min_le_right _ _).trans (by linarith))])

theorem abs_plateau_le (t : ℝ) : |plateau t| ≤ 1 := by
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

/-- **The data of the blocks of one side**: the frame `P` of the configuration and the frame `Pl`
of the mirror span the same plane; `ρ ⊗ f` is the centre test, `ρ₀` the planar density of the
blocks, supported in `[-r, r]²` with `r < 1`, of total mass one. -/
structure SideData (d : ℕ) where
  /-- The frame of the configuration. -/
  P : PlanarFrame d
  /-- The frame of the mirror. -/
  Pl : PlanarFrame d
  perp_eq : ∀ z, Pl.perp z = P.perp z
  /-- The planar centre profile. -/
  ρ : ℝ × ℝ → ℝ
  ρ_cont : Continuous ρ
  ρ_cpt : HasCompactSupport ρ
  /-- The centre test. -/
  f : (Fin d → ℝ) → ℝ
  f_cont : Continuous f
  f_cpt : HasCompactSupport f
  /-- The planar density of the blocks. -/
  ρ₀ : ℝ × ℝ → ℝ
  ρ₀_cont : Continuous ρ₀
  /-- The support radius of the density. -/
  r : ℝ
  r_lt : r < 1
  ρ₀_supp : ∀ p, ρ₀ p ≠ 0 → |p.1| ≤ r ∧ |p.2| ≤ r
  ρ₀_int : ∫ y : Fin 2 → ℝ, ρ₀ (y 0, y 1) = 1

namespace SideData

variable (S : SideData d)

/-- The transverse test of the blocks: the planar mass, cut off in the plane. -/
noncomputable def F (z : Fin d → ℝ) : ℝ :=
  plateau (S.Pl.L z) * plateau (S.Pl.Y z) * planarMass S.P S.Pl S.ρ S.f z

theorem exists_f_bdd : ∃ B, ∀ z, |S.f z| ≤ B := by
  obtain ⟨B, hB⟩ := S.f_cpt.exists_bound_of_continuous S.f_cont
  exact ⟨B, hB⟩

theorem continuous_mass : Continuous (planarMass S.P S.Pl S.ρ S.f) :=
  continuous_planarMass S.perp_eq S.ρ_cont S.ρ_cpt S.f_cont S.exists_f_bdd.choose_spec

theorem continuous_F : Continuous S.F :=
  ((continuous_plateau.comp S.Pl.L.continuous_of_finiteDimensional).mul
    (continuous_plateau.comp S.Pl.Y.continuous_of_finiteDimensional)).mul S.continuous_mass

theorem exists_F_bdd : ∃ B, ∀ z, |S.F z| ≤ B := by
  obtain ⟨Bf, hBf⟩ := S.exists_f_bdd
  refine ⟨(∫ q, |planarWt S.P S.Pl S.ρ q|) * Bf, fun z => ?_⟩
  rw [F, abs_mul, abs_mul]
  have h1 : |plateau (S.Pl.L z)| * |plateau (S.Pl.Y z)| ≤ 1 :=
    (mul_le_mul (abs_plateau_le _) (abs_plateau_le _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans
    (abs_planarMass_le S.perp_eq S.ρ_cont S.ρ_cpt hBf z)

theorem exists_F_box : ∃ A : ℕ, 1 ≤ A ∧ SupportedIn (A : ℝ) S.F := by
  obtain ⟨C, hC⟩ := (S.f_cpt.isCompact.image (continuous_perp' S.P)).isBounded.exists_norm_le
  refine ⟨⌈C + 2 * ‖S.Pl.e‖ + 2 * ‖S.Pl.u‖⌉₊ + 1, by omega, fun z hz k => ?_⟩
  have h1 : plateau (S.Pl.L z) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have h2 : plateau (S.Pl.Y z) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  obtain ⟨p, hp, hzp⟩ := planarMass_ne S.perp_eq (right_ne_zero_of_mul hz)
  have h3 : ‖S.Pl.perp z‖ ≤ C := by rw [S.perp_eq, hzp]; exact hC _ ⟨p, hp, rfl⟩
  have h4 : ‖S.Pl.L z • S.Pl.e‖ ≤ 2 * ‖S.Pl.e‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (abs_lt_of_plateau_ne h1).le (norm_nonneg _)
  have h5 : ‖S.Pl.Y z • S.Pl.u‖ ≤ 2 * ‖S.Pl.u‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (abs_lt_of_plateau_ne h2).le (norm_nonneg _)
  have h6 : ‖z‖ ≤ C + 2 * ‖S.Pl.e‖ + 2 * ‖S.Pl.u‖ := by
    conv_lhs => rw [← S.Pl.perp_add z]
    linarith [norm_add_le (S.Pl.perp z) (S.Pl.L z • S.Pl.e + S.Pl.Y z • S.Pl.u),
      norm_add_le (S.Pl.L z • S.Pl.e) (S.Pl.Y z • S.Pl.u)]
  have h7 := norm_le_pi_norm z k
  rw [Real.norm_eq_abs] at h7
  push_cast
  linarith [Nat.le_ceil (C + 2 * ‖S.Pl.e‖ + 2 * ‖S.Pl.u‖)]

theorem exists_ρ₀_bdd : ∃ B, ∀ p, |S.ρ₀ p| ≤ B := by
  have hc : HasCompactSupport S.ρ₀ :=
    HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc : IsCompact
      (Icc (-S.r) S.r ×ˢ Icc (-S.r) S.r)) fun p hp => by
        by_contra h
        obtain ⟨h1, h2⟩ := S.ρ₀_supp p h
        exact hp ⟨abs_le.1 h1, abs_le.1 h2⟩
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous S.ρ₀_cont
  exact ⟨B, hB⟩

/-- **Qiu's block profile of scale `h`**: density `ρ₀`, transverse test the planar mass of the
centre test. The box and the sup bounds are the same for every `h`. -/
noncomputable def profile {h : ℝ} (hh : 0 < h) (hh4 : h ≤ 1 / 4) : QiuProfile d where
  h := h
  Y := S.Pl.Y
  ρ := S.ρ₀
  f := S.F
  A := S.exists_F_box.choose
  Bρ := S.exists_ρ₀_bdd.choose
  Bf := S.exists_F_bdd.choose
  h_pos := hh
  h_le := hh4
  one_le := S.exists_F_box.choose_spec.1
  Y_cont := S.Pl.Y.continuous_of_finiteDimensional
  ρ_cont := S.ρ₀_cont
  f_cont := S.continuous_F
  ρ_bdd := S.exists_ρ₀_bdd.choose_spec
  f_bdd := S.exists_F_bdd.choose_spec
  ρ_supp p hp := (S.ρ₀_supp p hp).1.trans_lt S.r_lt
  f_supp := S.exists_F_box.choose_spec.2

/-- Where the density does not vanish, the transverse profile is the mass on the fibres. -/
theorem qiuTrans_eq {c : ChartMirror d} (E : QiuNormal c) (he : S.Pl.e = E.e) {h : ℝ} (hh : 0 < h)
    (hh4 : h ≤ 1 / 4) (s : ℤˣ) {z : Fin d → ℝ}
    (hz : qiuPlanar (S.profile hh hh4) s ((qiuPos S.Pl hh.ne' s).pos z) ≠ 0) :
    qiuTrans (S.profile hh hh4) E z = fibreMass S.P (qiuPos S.Pl hh.ne' s) S.ρ S.f z := by
  have hs := unit_mul_self_real s
  obtain ⟨h1, h2⟩ := S.ρ₀_supp _ hz
  simp only [qiuPos_pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at h1 h2
  rw [← mul_assoc, hs, one_mul] at h1
  have key : ∀ a : ℝ, |a / h| ≤ S.r → |a| ≤ 1 := fun a ha => by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh] at ha
    nlinarith [S.r_lt]
  rw [fibreMass_qiuPos S.perp_eq hh]
  change (h ^ 2)⁻¹ * S.F (z - (2 * h) • E.e) = _
  rw [← he, F, plateau_eq_one (key _ h1), plateau_eq_one (key _ h2), planarMass_add S.perp_eq,
    one_mul, one_mul]

end SideData

end Profile

/-! ## The edge tests of one side -/

section Side

variable [MomentScales d]

variable [hd' : Fact (2 < d)] {B : Type*} [Countable B] {base : B → SuppBase d}
  {c : ChartMirror d} {D : SlabBlockData base c} {χ' : ℝ × ℝ → ℝ} {x : ℝ}
  {Wf : ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)}
  (S : SideData d) (E : QiuNormal c) {h : ℝ} (hh : 0 < h) (hh4 : h ≤ 1 / 4) (s : ℤˣ)

/-- **The edge tests of one side of Qiu's two-block identity**: `EdgeTests.ofQiu` for the profile
of `S`, with the transverse profile written as the mass on the fibres. -/
noncomputable def qiuSide
    (hD : ∀ b n, blkTest D b n = qiuShifted (S.profile hh hh4) E b (signIdx s n))
    (hL : ∀ z, S.Pl.L z = c.real.L z) (he : S.Pl.e = E.e) (H : EdgeData D.toTruncBlocks χ' Wf x)
    {k : ℕ} {G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ} {R : Fin k → ℕ} (hR : ∀ i, 1 ≤ R i)
    (hu : ∀ A, χ' A ≠ 0 → ∃ a : MonoApprox (suppFamily (sumBase base)) hd'.out id (H.u A) (G A) R,
      ∀ n i, a.j n i ∈ posIdx (suppFamily (sumBase base)) c.real) :
    EdgeTests (T := suppFamily (sumBase base)) (c := c) χ' H.g k :=
  (EdgeTests.ofQiu (S.profile hh hh4) E s hD S.Pl hL (fun _ => rfl) he H hR hu).withProfile
    (fibreMass S.P (qiuPos S.Pl hh.ne' s) S.ρ S.f) fun _ hz => S.qiuTrans_eq E he hh hh4 s hz

/-- **The edge tests of one side are Qiu's.** The slab scale `h` of the profile and the scale `h₀`
of the shift frame `(n, m)` satisfy `h e = h₀ n`, `h u = h₀ m`; `σ` acts on the plane by the sign
`s` (the reflection for `s = -1`, the identity for `s = 1`); the outer tests are those of the
offset data, `G A i z = g i (σ (z + 2h₀ n - h₀ (s A₁ n + A₂ m)))` where the cutoff is nonzero. -/
theorem isQiuSide_qiuSide
    (hD : ∀ b n, blkTest D b n = qiuShifted (S.profile hh hh4) E b (signIdx s n))
    (hL : ∀ z, S.Pl.L z = c.real.L z) (he : S.Pl.e = E.e) (H : EdgeData D.toTruncBlocks χ' Wf x)
    {k : ℕ} {G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ} {R : Fin k → ℕ} (hR : ∀ i, 1 ≤ R i)
    (hu : ∀ A, χ' A ≠ 0 → ∃ a : MonoApprox (suppFamily (sumBase base)) hd'.out id (H.u A) (G A) R,
      ∀ n i, a.j n i ∈ posIdx (suppFamily (sumBase base)) c.real)
    {n m : Fin d → ℝ} {h₀ : ℝ} (hn : h • S.Pl.e = h₀ • n) (hm : h • S.Pl.u = h₀ • m)
    (hv : realVec D.v = (4 * h) • E.e) {σ : (Fin d → ℝ) → Fin d → ℝ}
    (hσ : ∀ a b : ℝ, σ (h₀ • (a • n + b • m)) = h₀ • ((((s : ℤ) : ℝ) * a) • n + b • m))
    {g : Fin k → (Fin d → ℝ) → ℝ}
    (hG : ∀ A, χ' A ≠ 0 → ∀ i z, G A i z = g i (σ (z + (2 * h₀) • n -
      h₀ • ((((s : ℤ) : ℝ) * A.1) • n + A.2 • m)))) :
    IsQiuSide (qiuSide S E hh hh4 s hD hL he H hR hu) S.P n m h₀ σ S.ρ S.f g where
  move_zero z := by
    have h2 : (2 * h) • S.Pl.e = (2 * h₀) • n := by rw [mul_smul, hn, mul_smul]
    rw [← h2, ← S.perp_eq]
    exact qiuPos_move_zero S.Pl hh.ne' s z
  D_eq p := by
    rw [hσ]
    change h • (((s : ℤ) * p 0) • S.Pl.e + p 1 • S.Pl.u) = _
    rw [smul_add, smul_comm h, smul_comm h (p 1), hn, hm]; module
  φ_eq _ := rfl
  φ_cont := by
    change Continuous (fibreMass S.P (qiuPos S.Pl hh.ne' s) S.ρ S.f)
    rw [funext fun z => fibreMass_qiuPos (ρ := S.ρ) (f := S.f) S.perp_eq hh s z]
    exact continuous_const.mul S.continuous_mass
  amp_cont := S.ρ₀_cont.comp ((continuous_const.mul (continuous_apply 0)).prodMk
    (continuous_apply 1))
  amp_supp p hp := by
    have hs : |((s : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or s with h | h <;> simp [h]
    obtain ⟨h1, h2⟩ := S.ρ₀_supp _ hp
    simp only [abs_mul, hs, one_mul] at h1
    intro i
    fin_cases i
    · exact h1.trans S.r_lt.le
    · exact h2.trans S.r_lt.le
  amp_int := (integral_sign s fun y => S.ρ₀ (y 0, y 1)).trans S.ρ₀_int
  Gb_cont b n := by
    change Continuous (blkTest D b n)
    rw [hD]; exact continuous_qiuShifted _ _ _ _
  G_eq p hp i z := by
    change G (RealAxisPairing.toPair p) i (z - realVec D.v) = _
    have hD' : (qiuSide S E hh hh4 s hD hL he H hR hu).Q.D p =
        h₀ • ((((s : ℤ) : ℝ) * p 0) • n + p 1 • m) := by
      change h • (((s : ℤ) * p 0) • S.Pl.e + p 1 • S.Pl.u) = _
      rw [smul_add, smul_comm h, smul_comm h (p 1), hn, hm]; module
    have h4 : (4 * h) • E.e = (4 * h₀) • n := by rw [← he, mul_smul, hn, mul_smul]
    rw [hG _ hp, hD', hv, h4]
    congr 2
    simp only [RealAxisPairing.toPair]
    module

/-- On the support of the planar density, the positions lie in `[-r, r]²`. -/
theorem abs_le_of_qiuSide_amp
    (hD : ∀ b n, blkTest D b n = qiuShifted (S.profile hh hh4) E b (signIdx s n))
    (hL : ∀ z, S.Pl.L z = c.real.L z) (he : S.Pl.e = E.e) (H : EdgeData D.toTruncBlocks χ' Wf x)
    {k : ℕ} {G : ℝ × ℝ → Fin k → (Fin d → ℝ) → ℝ} {R : Fin k → ℕ} (hR : ∀ i, 1 ≤ R i)
    (hu : ∀ A, χ' A ≠ 0 → ∃ a : MonoApprox (suppFamily (sumBase base)) hd'.out id (H.u A) (G A) R,
      ∀ n i, a.j n i ∈ posIdx (suppFamily (sumBase base)) c.real)
    {p : Fin 2 → ℝ} (hp : (qiuSide S E hh hh4 s hD hL he H hR hu).amp p ≠ 0) (i : Fin 2) :
    |p i| ≤ S.r := by
  have hs : |((s : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  obtain ⟨h1, h2⟩ := S.ρ₀_supp _ hp
  simp only [abs_mul, hs, one_mul] at h1
  fin_cases i
  · exact h1
  · exact h2

end Side

end StatMech.Ising.Scaling.Law.TwoSep
