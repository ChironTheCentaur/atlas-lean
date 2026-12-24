/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepStation
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawQiuTower
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Qiu's profile in a planar frame, and a concrete profile meeting every planar condition

`sepBlockIdentity_of_sep` (`LawSepStation`) is stated for a `PlanarFrame` (linear `L`, `Y`) and
`blockAmp`/`blockPos`; Qiu's blocks (`qiuTowerData`, `LawQiuTower`) are stated for a `QiuProfile`
(`Y` only continuous) and `qiuShifted`. This file joins the two and shows that the planar
conditions can all hold at once, in Lean.

* `chartL c`: the chart height `c.real.L` as a linear map; `qiuFrame c E Y u …`: the planar frame
  with `L = c.real.L`, `e = E.e` (Qiu's normal) and a linear tangential coordinate `Y`;
* **bridge** (any frame `P` with `P.L = c.real.L`, `P.e = E.e`, and profile `Pq` with
  `Pq.Y = P.Y`): `blockPos_eq_qiu`, `blockAmp_eq_qiuAmp` (`blockAmp = qiuAmp (· - 2he)`),
  `qiuShifted_add_I` (Qiu's shifted pair is `blockAmp · offsetChar n (blockPos ·)`), `qiuMu`
  (the `hμ` of `sepBlockIdentity_of_sep` with `Gre n = qiuShifted … true n`,
  `Gim n = qiuShifted … false n`) and `integrable_blockAmp` (its `hμi`);
* `QiuProfile.withFrameY`: a profile with its `Y` replaced by a linear one (same `h, ρ, f`); since
  `qiuProfileAt` keeps `Y`, the bridge then holds at every height `k`
  (`qiuProfileAt_Y`);
* **concrete profile**: `sqBump r R` (smooth bump on `ℝ × ℝ`, sup norm, so its support is an
  open square), `cρ = sqBump (1/4) (1/2)`, `cχ = sqBump 1 (5/4)`, and
  `cf P z = f₀ (perp z) · φ (L z, Y z)` with `f₀` a smooth bump on `ℝ^d` and `φ = sqBump 1 2`.
  `concrete_planar`: all of `hρ`, `hf`, `hχc`, `hcχ` (with `cχ = 5/4 ≤ 3/2`), `hχs`, `hχ1`
  together, plus `χ` smooth (`ContDiff ℝ n` for every `n : ℕ∞`), `ρ 0 = 1`, `f 0 = 1`;
* `concreteProfile P h`: the concrete data as a `QiuProfile` (with `Y = P.Y`), and
  `coordQiuFrame`, `diagQiuFrame` (frames over the coordinate and diagonal mirrors).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Complex Set
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.RealAxisPairing
open StatMech.Ising.Scaling.LawSlab
open scoped ENNReal Real

variable {d : ℕ}

/-! ## The planar frame of a chart mirror -/

/-- The chart height `c.real.L` as a linear map. -/
noncomputable def chartL (c : ChartMirror d) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun := c.real.L
  map_add' := c.L_add
  map_smul' a z := by simpa using c.L_smul a z

@[simp] theorem chartL_apply (c : ChartMirror d) (z : Fin d → ℝ) : chartL c z = c.real.L z :=
  rfl

/-- **The planar frame of Qiu's blocks**: normal coordinate the chart height, normal direction
Qiu's normal `E.e`, and a linear tangential coordinate `Y` with direction `u`. -/
noncomputable def qiuFrame (c : ChartMirror d) (E : QiuNormal c) (Y : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    (u : Fin d → ℝ) (hYe : Y E.e = 0) (hLu : c.real.L u = 0) (hYu : Y u = 1) :
    PlanarFrame d where
  L := chartL c
  Y := Y
  e := E.e
  u := u
  L_e := E.L_e
  L_u := hLu
  Y_e := hYe
  Y_u := hYu

/-- A profile with its tangential coordinate replaced by the (linear) one of a frame. -/
noncomputable def _root_.StatMech.Ising.Scaling.Law.QiuProfile.withFrameY (Pq : QiuProfile d)
    (P : PlanarFrame d) : QiuProfile d :=
  { Pq with
    Y := P.Y
    Y_cont := P.Y.continuous_of_finiteDimensional }

theorem _root_.StatMech.Ising.Scaling.Law.QiuProfile.withFrameY_Y (Pq : QiuProfile d)
    (P : PlanarFrame d) (z : Fin d → ℝ) :
    (Pq.withFrameY P).Y z = P.Y z := rfl

/-- `qiuProfileAt` changes only the scale: the tangential coordinate is kept at every height. -/
theorem qiuProfileAt_Y (P₀ : QiuProfile d) {μ cs : ℝ} (hμ : 0 < μ) (hcs : 0 < cs)
    (hcs8 : cs ≤ 1 / 8) {Y₀ : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y₀ k) (k : ℕ) :
    (qiuProfileAt P₀ hμ hcs hcs8 hY k).Y = P₀.Y := rfl

theorem qiuProfileAt_ρ (P₀ : QiuProfile d) {μ cs : ℝ} (hμ : 0 < μ) (hcs : 0 < cs)
    (hcs8 : cs ≤ 1 / 8) {Y₀ : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y₀ k) (k : ℕ) :
    (qiuProfileAt P₀ hμ hcs hcs8 hY k).ρ = P₀.ρ := rfl

theorem qiuProfileAt_f (P₀ : QiuProfile d) {μ cs : ℝ} (hμ : 0 < μ) (hcs : 0 < cs)
    (hcs8 : cs ≤ 1 / 8) {Y₀ : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y₀ k) (k : ℕ) :
    (qiuProfileAt P₀ hμ hcs hcs8 hY k).f = P₀.f := rfl

/-! ## The bridge between `blockAmp` and Qiu's shifted tests -/

section Bridge

variable {c : ChartMirror d} (E : QiuNormal c) (P : PlanarFrame d) (Pq : QiuProfile d)
  (hL : ∀ z, P.L z = c.real.L z) (he : P.e = E.e) (hY : ∀ z, Pq.Y z = P.Y z)
include hL he hY

theorem blockPos_eq_qiu (z : Fin d → ℝ) :
    blockPos P Pq.h z = (c.real.L (z - (2 * Pq.h) • E.e) / Pq.h,
      Pq.Y (z - (2 * Pq.h) • E.e) / Pq.h) := by
  simp only [blockPos, hL, hY, he]

/-- **`blockAmp` is Qiu's amplitude translated by `2he`.** -/
theorem blockAmp_eq_qiuAmp (z : Fin d → ℝ) :
    blockAmp P Pq.h Pq.ρ Pq.f z = qiuAmp c Pq (z - (2 * Pq.h) • E.e) := by
  rw [blockAmp, qiuAmp, blockPos_eq_qiu E P Pq hL he hY, he]

/-- **Qiu's shifted pair is the planar block test**:
`qiuShifted re + i qiuShifted im = blockAmp · offsetChar n (blockPos ·)`. -/
theorem qiuShifted_add_I (n : ℤ × ℤ) (z : Fin d → ℝ) :
    (qiuShifted Pq E true n z : ℂ) + Complex.I * (qiuShifted Pq E false n z : ℂ) =
      (blockAmp P Pq.h Pq.ρ Pq.f z : ℂ) * offsetChar n (blockPos P Pq.h z) := by
  simp only [qiuShifted, ite_true, Bool.false_eq_true, ite_false]
  rw [qiuRe_add_I_qiuIm, blockAmp_eq_qiuAmp E P Pq hL he hY, blockPos_eq_qiu E P Pq hL he hY]

/-- **The `hμ` of `sepBlockIdentity_of_sep`** for Qiu's middle tests (one test each). -/
theorem qiuMu (n : ℤ × ℤ) (z : Fin 1 → Fin d → ℝ) :
    ((∏ i, (fun (_ : Fin 1) => qiuShifted Pq E true n) i (z i) : ℝ) : ℂ) +
      Complex.I * ((∏ i, (fun (_ : Fin 1) => qiuShifted Pq E false n) i (z i) : ℝ) : ℂ) =
        (blockAmp P Pq.h Pq.ρ Pq.f (z 0) : ℂ) * offsetChar n (blockPos P Pq.h (z 0)) := by
  simp only [Fin.prod_univ_one]
  exact qiuShifted_add_I E P Pq hL he hY n (z 0)

omit hL hY in
theorem continuous_blockAmp (hL : ∀ z, P.L z = c.real.L z) (hY : ∀ z, Pq.Y z = P.Y z) :
    Continuous (blockAmp P Pq.h Pq.ρ Pq.f) := by
  have : blockAmp P Pq.h Pq.ρ Pq.f = fun z => qiuAmp c Pq (z - (2 * Pq.h) • E.e) :=
    funext (blockAmp_eq_qiuAmp E P Pq hL he hY)
  rw [this]
  exact (continuous_qiuAmp c Pq).comp (continuous_id.sub continuous_const)

theorem blockAmp_supp {z : Fin d → ℝ} (hz : blockAmp P Pq.h Pq.ρ Pq.f z ≠ 0) (k : Fin d) :
    |z k| ≤ Pq.A + 1 := by
  rw [blockAmp_eq_qiuAmp E P Pq hL he hY] at hz
  have hf := Pq.f_supp _ (f_ne_of_qiuAmp_ne c Pq hz) k
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hf
  have hek : |E.e k| ≤ 1 := by
    have := norm_le_pi_norm E.e k
    rw [Real.norm_eq_abs] at this; linarith [E.norm_e]
  have h2 : |2 * Pq.h * E.e k| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith [Pq.h_pos] : (0 : ℝ) < 2 * Pq.h)]
    nlinarith [Pq.h_le, Pq.h_pos, abs_nonneg (E.e k)]
  have := abs_sub_abs_le_abs_sub (z k) (2 * Pq.h * E.e k)
  linarith

/-- **The `hμi` of `sepBlockIdentity_of_sep`**: the block amplitude is integrable. -/
theorem integrable_blockAmp :
    Integrable fun z : Fin 1 → Fin d → ℝ => (blockAmp P Pq.h Pq.ρ Pq.f (z 0) : ℂ) := by
  have hc : Continuous fun z : Fin 1 → Fin d → ℝ => (blockAmp P Pq.h Pq.ρ Pq.f (z 0) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_blockAmp E P Pq he hL hY).comp
      (continuous_apply 0))
  refine hc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 1 → Fin d → ℝ) (Pq.A + 1)) ?_
  intro z hz
  by_contra h0
  apply hz
  have h0' : blockAmp P Pq.h Pq.ρ Pq.f (z 0) ≠ 0 := by exact_mod_cast h0
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Subsingleton.elim i 0]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [Real.norm_eq_abs]
  exact blockAmp_supp E P Pq hL he hY h0' k

end Bridge

/-! ## A concrete profile -/

section Concrete

/-- The smooth bump on `ℝ × ℝ` (sup norm) equal to `1` on the square `[-r, r]²`, supported in the
open square `(-R, R)²`. -/
noncomputable def sqBump (r R : ℝ) (hr : 0 < r) (hrR : r < R) : ContDiffBump (0 : ℝ × ℝ) :=
  ⟨r, R, hr, hrR⟩

theorem sqBump_supp {r R : ℝ} {hr : 0 < r} {hrR : r < R} {p : ℝ × ℝ}
    (hp : sqBump r R hr hrR p ≠ 0) : |p.1| < R ∧ |p.2| < R := by
  have : p ∈ Function.support (sqBump r R hr hrR) := hp
  rw [ContDiffBump.support_eq, Metric.mem_ball, dist_zero_right] at this
  have h1 := norm_fst_le p
  have h2 := norm_snd_le p
  rw [Real.norm_eq_abs] at h1 h2
  exact ⟨lt_of_le_of_lt h1 this, lt_of_le_of_lt h2 this⟩

theorem sqBump_one {r R : ℝ} {hr : 0 < r} {hrR : r < R} {p : ℝ × ℝ} (h1 : |p.1| ≤ r)
    (h2 : |p.2| ≤ r) : sqBump r R hr hrR p = 1 := by
  refine ContDiffBump.one_of_mem_closedBall _ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact max_le h1 h2

/-- The concrete planar density: `1` on `[-1/4, 1/4]²`, supported in `(-1/2, 1/2)²`. -/
noncomputable def cρ : ℝ × ℝ → ℝ := sqBump (1 / 4) (1 / 2) (by norm_num) (by norm_num)

/-- The concrete offset cutoff: `1` on `[-1, 1]²`, supported in `(-5/4, 5/4)²`. -/
noncomputable def cχ : ℝ × ℝ → ℝ := sqBump 1 (5 / 4) (by norm_num) (by norm_num)

/-- The planar factor of the concrete `f`: `1` on `[-1, 1]²`, supported in `(-2, 2)²`. -/
noncomputable def cφ : ℝ × ℝ → ℝ := sqBump 1 2 (by norm_num) (by norm_num)

/-- The axis factor of the concrete `f`: a smooth bump on `ℝ^d`, `1` near `0`, support in the
open unit cube. -/
noncomputable def cf₀ : (Fin d → ℝ) → ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : Fin d → ℝ))

/-- **The concrete axis test**: `f z = f₀ (perp z) · φ (L z, Y z)`. -/
noncomputable def cf (P : PlanarFrame d) (z : Fin d → ℝ) : ℝ :=
  cf₀ (P.perp z) * cφ (P.L z, P.Y z)

theorem cφ_eq_one {p : ℝ × ℝ} (h1 : |p.1| ≤ 1) (h2 : |p.2| ≤ 1) : cφ p = 1 := sqBump_one h1 h2

theorem cχ_eq_one {p : ℝ × ℝ} (h1 : |p.1| ≤ 1) (h2 : |p.2| ≤ 1) : cχ p = 1 := sqBump_one h1 h2

theorem cρ_eq_one {p : ℝ × ℝ} (h1 : |p.1| ≤ 1 / 4) (h2 : |p.2| ≤ 1 / 4) : cρ p = 1 :=
  sqBump_one h1 h2

theorem cρ_supp {p : ℝ × ℝ} (h : cρ p ≠ 0) : |p.1| < 1 / 2 ∧ |p.2| < 1 / 2 := sqBump_supp h

theorem cχ_supp {p : ℝ × ℝ} (h : cχ p ≠ 0) : |p.1| < 5 / 4 ∧ |p.2| < 5 / 4 := sqBump_supp h

theorem cφ_supp {p : ℝ × ℝ} (h : cφ p ≠ 0) : |p.1| < 2 ∧ |p.2| < 2 := sqBump_supp h

theorem cf₀_zero : cf₀ (0 : Fin d → ℝ) = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by simp)

theorem perp_perp (P : PlanarFrame d) (z : Fin d → ℝ) : P.perp (P.perp z) = P.perp z := by
  rw [PlanarFrame.perp, P.L_perp, P.Y_perp, zero_smul, zero_smul, sub_zero, sub_zero]

theorem continuous_cρ : Continuous cρ := ContDiffBump.continuous _
theorem continuous_cχ : Continuous cχ := ContDiffBump.continuous _

theorem contDiff_cχ (n : ℕ∞) : ContDiff ℝ n cχ := ContDiffBump.contDiff _

theorem continuous_cf (P : PlanarFrame d) : Continuous (cf P) := by
  have hL : Continuous P.L := P.L.continuous_of_finiteDimensional
  have hY : Continuous P.Y := P.Y.continuous_of_finiteDimensional
  have hp : Continuous P.perp := by
    unfold PlanarFrame.perp
    fun_prop
  exact ((ContDiffBump.continuous _).comp hp).mul
    ((ContDiffBump.continuous _).comp (hL.prodMk hY))

theorem abs_cρ_le (p : ℝ × ℝ) : |cρ p| ≤ 1 := by
  unfold cρ; rw [abs_of_nonneg (ContDiffBump.nonneg _)]; exact ContDiffBump.le_one _

theorem abs_cf_le (P : PlanarFrame d) (z : Fin d → ℝ) : |cf P z| ≤ 1 := by
  unfold cf cf₀ cφ
  rw [abs_mul, abs_of_nonneg (ContDiffBump.nonneg _), abs_of_nonneg (ContDiffBump.nonneg _)]
  have h1 := ContDiffBump.le_one (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump
    (0 : Fin d → ℝ)) (x := P.perp z)
  have h2 := ContDiffBump.le_one (sqBump 1 2 (by norm_num) (by norm_num)) (x := (P.L z, P.Y z))
  have h3 := ContDiffBump.nonneg (sqBump 1 2 (by norm_num) (by norm_num)) (x := (P.L z, P.Y z))
  nlinarith

/-- The box of the concrete `f`: `1 + 2(‖e‖ + ‖u‖)`, rounded up. -/
noncomputable def cfBox (P : PlanarFrame d) : ℕ := ⌈1 + 2 * (‖P.e‖ + ‖P.u‖)⌉₊

theorem one_le_cfBox (P : PlanarFrame d) : 1 ≤ cfBox P := by
  unfold cfBox
  exact Nat.one_le_iff_ne_zero.2 fun h => by
    rw [Nat.ceil_eq_zero] at h
    linarith [norm_nonneg P.e, norm_nonneg P.u]

theorem cf_supp (P : PlanarFrame d) : SupportedIn (cfBox P : ℝ) (cf P) := by
  intro z hz k
  have h0 : cf₀ (P.perp z) ≠ 0 := fun h => hz (by rw [cf, h, zero_mul])
  have h1 : cφ (P.L z, P.Y z) ≠ 0 := fun h => hz (by rw [cf, h, mul_zero])
  have hp : ‖P.perp z‖ < 1 := by
    have : P.perp z ∈ Function.support (cf₀ (d := d)) := h0
    rw [cf₀, ContDiffBump.support_eq, Metric.mem_ball, dist_zero_right] at this
    exact this
  obtain ⟨hLz, hYz⟩ := cφ_supp h1
  have hz' : z = P.perp z + P.L z • P.e + P.Y z • P.u := by
    simp only [PlanarFrame.perp]; abel
  have hn : ‖z‖ ≤ 1 + 2 * (‖P.e‖ + ‖P.u‖) := by
    rw [hz']
    have := norm_add₃_le (a := P.perp z) (b := P.L z • P.e) (c := P.Y z • P.u)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at this
    have hLe : |P.L z| * ‖P.e‖ ≤ 2 * ‖P.e‖ :=
      mul_le_mul_of_nonneg_right hLz.le (norm_nonneg _)
    have hYu : |P.Y z| * ‖P.u‖ ≤ 2 * ‖P.u‖ :=
      mul_le_mul_of_nonneg_right hYz.le (norm_nonneg _)
    linarith
  have hk := norm_le_pi_norm z k
  rw [Real.norm_eq_abs] at hk
  exact hk.trans (hn.trans (Nat.le_ceil _))

/-- **Every planar condition of `sepBlockIdentity_of_sep` holds for the concrete profile, at
once**: `hρ`, `hf`, `hχc`, `hcχ`/`hχs` (with `cχ = 5/4`, also `≤ 3/2` for `offU`), `hχ1`; and the
profile is not trivial (`ρ 0 = 1`, `f 0 = 1`), `χ` is `C^n` for every finite `n`. -/
theorem concrete_planar (P : PlanarFrame d) :
    (∀ p, cρ p ≠ 0 → |p.1| < 1 ∧ |p.2| < 1) ∧
    (∀ z, |P.L z| < 1 → |P.Y z| < 1 → cf P z = cf P (P.perp z)) ∧
    Continuous cχ ∧ (5 / 4 : ℝ) < 2 ∧ (5 / 4 : ℝ) ≤ 3 / 2 ∧
    (∀ A, cχ A ≠ 0 → A ∈ Icc (-(5 / 4 : ℝ)) (5 / 4) ×ˢ Icc (-(5 / 4 : ℝ)) (5 / 4)) ∧
    (∀ p, cρ p ≠ 0 → cχ p = 1) ∧
    (∀ n : ℕ∞, ContDiff ℝ n cχ) ∧ cρ 0 = 1 ∧ cf P 0 = 1 := by
  refine ⟨?_, ?_, continuous_cχ, by norm_num, by norm_num, ?_, ?_, contDiff_cχ, ?_, ?_⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := cρ_supp hp
    exact ⟨by linarith, by linarith⟩
  · intro z hL hY
    rw [cf, cf, perp_perp, P.L_perp, P.Y_perp, cφ_eq_one hL.le hY.le,
      cφ_eq_one (by simp) (by simp)]
  · intro A hA
    obtain ⟨h1, h2⟩ := cχ_supp hA
    exact ⟨⟨by linarith [neg_abs_le A.1], by linarith [le_abs_self A.1]⟩,
      ⟨by linarith [neg_abs_le A.2], by linarith [le_abs_self A.2]⟩⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := cρ_supp hp
    exact cχ_eq_one (by linarith) (by linarith)
  · exact cρ_eq_one (by simp) (by simp)
  · have h0 : P.perp 0 = 0 := by simp [PlanarFrame.perp]
    rw [cf, h0, cf₀_zero, map_zero, map_zero, cφ_eq_one (by simp) (by simp), mul_one]

/-- **The concrete profile as a `QiuProfile`** at scale `h ≤ 1/4`, with linear `Y = P.Y`. -/
noncomputable def concreteProfile (P : PlanarFrame d) (h : ℝ) (hh : 0 < h) (hh4 : h ≤ 1 / 4) :
    QiuProfile d where
  h := h
  Y := P.Y
  ρ := cρ
  f := cf P
  A := cfBox P
  Bρ := 1
  Bf := 1
  h_pos := hh
  h_le := hh4
  one_le := one_le_cfBox P
  Y_cont := P.Y.continuous_of_finiteDimensional
  ρ_cont := continuous_cρ
  f_cont := continuous_cf P
  ρ_bdd := abs_cρ_le
  f_bdd := abs_cf_le P
  ρ_supp p hp := (by obtain ⟨h1, _⟩ := cρ_supp hp; linarith)
  f_supp := cf_supp P

end Concrete

/-! ## Frames over the coordinate and diagonal mirrors -/

section Frames

/-- Qiu's normal over the coordinate mirror `x_i = 0`: `e = e_i`. -/
noncomputable def coordNormal (i : Fin d) : QiuNormal (ChartMirror.coord i) where
  e := Pi.single i 1
  L_e := by simp [ChartMirror.real, coordReal]
  norm_e := by rw [Pi.norm_single, norm_one]

/-- Qiu's normal over the diagonal mirror `x_i = x_j`: `e = e_i`. -/
noncomputable def diagNormal {i j : Fin d} (hij : i ≠ j) :
    QiuNormal (ChartMirror.diag i j hij) where
  e := Pi.single i 1
  L_e := by simp [ChartMirror.real, diagReal, hij.symm]
  norm_e := by rw [Pi.norm_single, norm_one]

/-- The `j`-th coordinate as a linear map. -/
noncomputable def coordY (j : Fin d) : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j

/-- **The frame over `x_i = 0`** (tangential coordinate `x_j`, `u = e_j`). -/
noncomputable def coordQiuFrame {i j : Fin d} (hij : i ≠ j) : PlanarFrame d :=
  qiuFrame (ChartMirror.coord i) (coordNormal i) (coordY j) (Pi.single j 1)
    (by simp [coordY, coordNormal, hij.symm])
    (by simp [ChartMirror.real, coordReal, hij])
    (by simp [coordY])

/-- **The frame over `x_i = x_j`** (tangential coordinate `x_j`, `u = e_i + e_j`). -/
noncomputable def diagQiuFrame {i j : Fin d} (hij : i ≠ j) : PlanarFrame d :=
  qiuFrame (ChartMirror.diag i j hij) (diagNormal hij) (coordY j)
    (Pi.single i 1 + Pi.single j 1)
    (by simp [coordY, diagNormal, hij.symm])
    (by simp [ChartMirror.real, diagReal, hij, hij.symm])
    (by simp [coordY, hij.symm])

end Frames

/-! ## The concrete profile over the coordinate frame: the bridge holds by `rfl` -/

section ConcreteBridge

/-- **`hμ` for the concrete profile over the coordinate mirror** (`L = x_i`, `Y = x_j`, `e = e_i`):
every hypothesis of the bridge is `rfl`. -/
theorem concrete_coord_mu {i j : Fin d} (hij : i ≠ j) {h : ℝ} (hh : 0 < h) (hh4 : h ≤ 1 / 4)
    (n : ℤ × ℤ) (z : Fin 1 → Fin d → ℝ) :
    ((∏ k, (fun (_ : Fin 1) => qiuShifted (concreteProfile (coordQiuFrame hij) h hh hh4)
        (coordNormal i) true n) k (z k) : ℝ) : ℂ) +
      Complex.I * ((∏ k, (fun (_ : Fin 1) => qiuShifted (concreteProfile (coordQiuFrame hij) h hh
        hh4) (coordNormal i) false n) k (z k) : ℝ) : ℂ) =
        (blockAmp (coordQiuFrame hij) h cρ (cf (coordQiuFrame hij)) (z 0) : ℂ) *
          offsetChar n (blockPos (coordQiuFrame hij) h (z 0)) :=
  qiuMu (coordNormal i) (coordQiuFrame hij) (concreteProfile (coordQiuFrame hij) h hh hh4)
    (fun _ => rfl) rfl (fun _ => rfl) n z

/-- **`hμi` for the concrete profile over the coordinate mirror.** -/
theorem concrete_coord_integrable {i j : Fin d} (hij : i ≠ j) {h : ℝ} (hh : 0 < h)
    (hh4 : h ≤ 1 / 4) :
    Integrable fun z : Fin 1 → Fin d → ℝ =>
      (blockAmp (coordQiuFrame hij) h cρ (cf (coordQiuFrame hij)) (z 0) : ℂ) :=
  integrable_blockAmp (coordNormal i) (coordQiuFrame hij)
    (concreteProfile (coordQiuFrame hij) h hh hh4) (fun _ => rfl) rfl (fun _ => rfl)

end ConcreteBridge

end StatMech.Ising.Scaling.Law.SepBlock
