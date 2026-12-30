/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawQiuTower

/-!
# Eq. `(one)` from one coordinate mirror

`eq_one_qiuAt` (`LawQiuTower`) covers the real line by the charts `|θ - α| < a₀` at the eight
frames `α ∈ (π/4)ℤ`, but it uses one chart mirror `c` for all of them. A diagonal frame
(`α = π/4 mod π/2`) needs strip vectors rotated by up to `π/4 + π/(2μ) > π/2` from the axis of a
coordinate mirror, so with one mirror its inputs `hm`, `hp`, `hdata` cannot all be supplied by
rotated tests. For a `π/2`-periodic `Q` the diagonal frames are not needed: the charts at
`α ∈ (π/2)ℤ` cover the line as soon as `a₀ > π/4`, which `μ < 2` allows
(`a₀ ≤ π/(2μ)`, `μ = 6/5` gives `5π/12`), and by periodicity they are all the chart at `0`.

* `eq_one_qiuAt_quarter`: **eq. `(one)` from the single chart at `0`**: strip vectors `Wm k`,
  `Wp k` and the data of `eq_one_qiuAt` at `α = 0` only, `Q` periodic with period `π/2`,
  `π/4 < a₀`. The proof is `eq_one_qiu` for `t ↦ Q (2t)` at rate `2μ` and heights `Y₀/2`: the
  frames `(π/4)ℤ` in `t` are the frames `(π/2)ℤ` in `θ = 2t`, and `μ Y₀`, hence the block scale
  `h_k` and the chain length `N_k`, do not change. The conclusion is `ContourGrowth F (2μ) Y`
  (unfolded) for `Y k = Y₀ k - 2`.

Credit: Qiu, arXiv:2612.26587 (`sec:odd`, eq.(one)); the reduction to one mirror is ours.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate Real
open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.RealAxisPairing StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open StatMech.Ising.Scaling.OddOrder

variable {d : ℕ}

/-- Doubling maps the half-size rectangle into the rectangle. -/
theorem mapsTo_two_mul_rect (a Y : ℝ) :
    MapsTo (fun z : ℂ => 2 * z) (rect (a / 2) (Y / 2)) (rect a Y) := by
  intro z hz
  simp only [rect, Complex.mem_reProdIm, mem_Ioo] at hz ⊢
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, add_zero]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **A bounded strip vector on the rectangle, read at `2z`.** -/
theorem strip_two_mul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {W : ℂ → H}
    {a Y C : ℝ} (h : DiffContOnCl ℂ W (rect a Y) ∧
      ∀ z : ℂ, |z.re| ≤ a → |z.im| ≤ Y → ‖W z‖ ≤ C) :
    DiffContOnCl ℂ (fun z => W (2 * z)) (rect (a / 2) (Y / 2)) ∧
      ∀ z : ℂ, |z.re| ≤ a / 2 → |z.im| ≤ Y / 2 → ‖W (2 * z)‖ ≤ C := by
  refine ⟨h.1.comp ((differentiable_id.const_mul (2 : ℂ)).diffContOnCl)
    (mapsTo_two_mul_rect a Y), fun z h1 h2 => h.2 _ ?_ ?_⟩
  · simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, abs_mul,
      abs_two]
    linarith
  · simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, abs_mul,
      abs_two]
    linarith

/-- A `π/2`-periodic function does not see the frames `2α`, `α ∈ (π/4)ℤ`. -/
theorem periodic_frames {Q : ℝ → ℂ} (hQ : ∀ x, Q (x + π / 2) = Q x) {α : ℝ} (hα : α ∈ frames)
    (x : ℝ) : Q (2 * α + x) = Q x := by
  obtain ⟨n, rfl⟩ := hα
  have hp : Function.Periodic Q (π / 2) := hQ
  rw [show 2 * ((n : ℝ) * (π / 4)) + x = x + n * (π / 2) by ring]
  exact hp.int_mul n x

section EqOneQuarter

variable {B₀ : Type*} [Countable B₀] {c : ChartMirror d} [hd' : Fact (2 < d)]

/-- **Eq. `(one)` for Qiu's blocks from the single chart at `0`** (one chart mirror): `Q` has
period `π/2` and `π/4 < a₀ ≤ π/(2μ)`. Inputs: strip vectors `Wm k`, `Wp k` with `hm`, `hp`, the
`L⁴` representatives `hrep`, and `hdata` at `α = 0`. -/
theorem eq_one_qiuAt_quarter [MomentScales d]
    {Q : ℝ → ℂ} (hQper : ∀ x, Q (x + π / 2) = Q x) {μc a₀ K₀ : ℝ} (hμ : 0 < μc)
    (ha₀ : π / 4 < a₀) (ha₀μ : a₀ ≤ π / (2 * μc))
    (hK : 1 ≤ K₀ * Real.cos (μc * a₀) * (1 - Real.exp (-(2 * μc))))
    {Y₀ : ℕ → ℝ} (hY₀4 : ∀ k, 4 ≤ Y₀ k) (hY₀ : Tendsto Y₀ atTop atTop)
    (hY : ∀ k, 0 ≤ Y₀ k) {cs : ℝ} (hcs : 0 < cs) (hcs8 : cs ≤ 1 / 8) {Cm C₀ C₁ : ℝ}
    (hCm : 0 < Cm) (hC₁ : 0 ≤ C₁)
    (base₀ : B₀ → SuppBase d) (P₀ : QiuProfile d) (E : QiuNormal c) (e₀ : Fin d → ℚ)
    (he : E.e = realVec e₀)
    (Wm Wp : ℕ → ℤ × ℤ → ℂ → lawE (suppRefl (sumBase (qiuTowerBase base₀
      (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c))
    (hm : ∀ k i, DiffContOnCl ℂ (Wm k i) (rect (π / (2 * μc)) (Y₀ k)) ∧
      ∀ z : ℂ, |z.re| ≤ π / (2 * μc) → |z.im| ≤ Y₀ k → ‖Wm k i z‖ ≤ Cm * fourierWeight i)
    (hp : ∀ k i, DiffContOnCl ℂ (Wp k i) (rect (π / (2 * μc)) (Y₀ k)) ∧
      ∀ z : ℂ, |z.re| ≤ π / (2 * μc) → |z.im| ≤ Y₀ k → ‖Wp k i z‖ ≤ C₀ * fourierWeight i)
    (hrep : ∀ k q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ∃ W : OSVec (reflL2 (lawRefl (suppRefl (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)))
          (halfV (T := suppFamily (sumBase (qiuTowerBase base₀
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E)))
            (posIdx (suppFamily (sumBase (qiuTowerBase base₀
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) c.real) hd'.out),
        (W : lawE (suppRefl (sumBase (qiuTowerBase base₀
          (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)) = Wp k q x ∧
        MemLp (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) hd'.out :
            Measure (ℕ → ℝ)) ∧
        eLpNorm (W.vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) hd'.out :
            Measure (ℕ → ℝ)) ≤
          ENNReal.ofReal (C₁ * fourierWeight q))
    (hdata : ∀ k, ∀ x ∈ Ioo (-a₀) a₀,
      ∃ (A C' : ℤ × ℤ → OSVec (reflL2 (lawRefl (suppRefl (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)))
          (halfV (T := suppFamily (sumBase (qiuTowerBase base₀
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E)))
            (posIdx (suppFamily (sumBase (qiuTowerBase base₀
              (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) c.real) hd'.out))
        (Cm' C₁' : ℝ), 0 ≤ Cm' ∧ 0 ≤ C₁' ∧
        (∀ p, (A p : lawE (suppRefl (sumBase (qiuTowerBase base₀
          (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)) = Wm k p x) ∧
        (∀ q, (C' q : lawE (suppRefl (sumBase (qiuTowerBase base₀
          (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c)) = Wp k q x) ∧
        (∀ p, eLpNorm ((A p).vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) hd'.out :
            Measure (ℕ → ℝ)) ≤ ENNReal.ofReal (Cm' * fourierWeight p)) ∧
        (∀ q, eLpNorm ((C' q).vec : (ℕ → ℝ) → ℂ) 4
          (isingLaw (suppFamily (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E))) hd'.out :
            Measure (ℕ → ℝ)) ≤ ENNReal.ofReal (C₁' * fourierWeight q)) ∧
        SepBlockIdentity (suppRefl (sumBase (qiuTowerBase base₀
            (qiuProfileAt P₀ hμ hcs hcs8 hY) E)) c) Q 0 x
          (qiuTowerData base₀ (qiuProfileAt P₀ hμ hcs hcs8 hY) E
            (qiuShiftAt μc cs Y₀ e₀)
            (fun k => realVec_qiuShift E e₀ he (qiuH μc cs Y₀ k)) k).toContBlocks A C') :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, F x = Q x) ∧
      ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ θ : ℂ, |θ.im| = Y k - 2 →
          ‖F θ‖ ≤ Real.exp ((2 * μc + ε k) * (Y k - 2)) := by
  have hK₀ := K₀_pos_of_hK hμ (by linarith [Real.pi_pos]) ha₀μ hK
  have hρ0 : 0 ≤ P₀.Bρ := (abs_nonneg _).trans (P₀.ρ_bdd (0, 0))
  have hf0 : 0 ≤ P₀.Bf := (abs_nonneg _).trans (P₀.f_bdd 0)
  have eμY : ∀ k, 2 * μc * (Y₀ k / 2) = μc * Y₀ k := fun k => by ring
  have ea : π / (2 * (2 * μc)) = π / (2 * μc) / 2 := by field_simp
  have hcos : 0 ≤ Real.cos (μc * a₀) := by
    by_contra h
    have h1 : 0 ≤ 1 - Real.exp (-(2 * μc)) := by
      have := Real.exp_le_one_iff.2 (by linarith : -(2 * μc) ≤ 0); linarith
    have := mul_nonneg (mul_nonneg hK₀.le (neg_nonneg.2 (not_le.1 h).le)) h1
    nlinarith
  have hK' : 1 ≤ K₀ * Real.cos (2 * μc * (a₀ / 2)) * (1 - Real.exp (-(2 * (2 * μc)))) := by
    rw [show 2 * μc * (a₀ / 2) = μc * a₀ by ring]
    refine hK.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK₀.le hcos))
    have := Real.exp_le_exp.2 (by linarith : -(2 * (2 * μc)) ≤ -(2 * μc))
    linarith
  obtain ⟨F, hF, hFQ, ε, hε, hb⟩ := eq_one_qiu (Q := fun t => Q (2 * t)) (μc := 2 * μc)
    (a₀ := a₀ / 2) (K₀ := K₀) (by positivity) (by linarith) (by rw [ea]; linarith) hK'
    (Y₀ := fun k => Y₀ k / 2) (fun k => by have := hY₀4 k; linarith)
    (hY₀.atTop_div_const (by norm_num)) (N := qiuN μc K₀ Y₀)
    (fun k => by rw [eμY]; exact Nat.le_ceil _)
    (fun k => Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity))))
    hcs hCm hC₁ base₀ (qiuProfileAt P₀ hμ hcs hcs8 hY) E (qiuShiftAt μc cs Y₀ e₀)
    (fun k => realVec_qiuShift E e₀ he (qiuH μc cs Y₀ k)) (A₁ := P₀.A) (fun _ => le_rfl)
    (Bρf := P₀.Bρ * P₀.Bf) (mul_nonneg hρ0 hf0) (fun _ => le_rfl)
    (fun k => by rw [eμY]; exact (qiuH_spec hcs Y₀ k).1.le) (H := 2 * cs * (K₀ + 1))
    (fun k => natCeil_mul_le hμ hcs hK₀.le (hY k) (qiuH_pos hcs Y₀ k).le
      (qiuH_spec hcs Y₀ k).2.le)
    (fun _ k i z => Wm k i (2 * z)) (fun _ k i z => Wp k i (2 * z))
    (fun _ k i => by rw [ea]; exact strip_two_mul (hm k i))
    (fun _ k i => by rw [ea]; exact strip_two_mul (hp k i))
    (fun _ k q x hx => by
      have h2 : |2 * x| ≤ π / (2 * μc) := by
        rw [abs_mul, abs_two]; rw [ea] at hx; linarith
      simpa using hrep k q (2 * x) h2)
    (fun α hα k x hx => by
      have h2 : 2 * x ∈ Ioo (-a₀) a₀ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨A, C', Cm', C₁', h0, h1, hA, hC, hA4, hC4, hs⟩ := hdata k (2 * x) h2
      refine ⟨A, C', Cm', C₁', h0, h1, fun p => ?_, fun q => ?_, hA4, hC4, ?_⟩
      · simpa using hA p
      · simpa using hC q
      · unfold SepBlockIdentity at hs ⊢
        beta_reduce
        rw [mul_add, periodic_frames hQper hα, ← hs, zero_add])
  refine ⟨fun θ => F (θ / 2), hF.comp (differentiable_id.div_const 2), fun x => ?_,
    fun k => Y₀ k - 2, tendsto_atTop_add_const_right _ (-2) hY₀, fun k => ε k / 2, ?_, ?_⟩
  · have := hFQ (x / 2)
    push_cast at this
    beta_reduce
    rw [this]; congr 1; ring
  · simpa using hε.div_const 2
  · filter_upwards [hb] with k hk θ hθ
    have e1 : (θ / 2).im = θ.im / 2 := by simp
    refine (hk (θ / 2) (by rw [e1, abs_div, abs_two, hθ]; ring)).trans (le_of_eq ?_)
    congr 1; ring

end EqOneQuarter

end StatMech.Ising.Scaling.Law
