/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawBlocks
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawRealLimit
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RealAxisPairing

/-!
# Qiu's blocks `B_{j,n}` as slab blocks, and `hreal` from the separated block identity

Qiu (arXiv:2612.26587, `angle.tex`, eq.(block)) uses the slab variables
`B_{j,n} = X_j(h⁻² ρ((t,y)/h) e^{iπ n·(t,y)/(2h)} f(w))`, translated by `2h` in the normal
direction `t` ("we translate the entire test, including its phase"), in a slab of width `4h`.
Here `t = L z` is the signed height over the mirror and `y = Y z` any continuous tangential
coordinate.

* `qiuRe`, `qiuIm`: the real and imaginary parts of that test; `qiuRe_add_I_qiuIm` identifies
  `qiuRe + i qiuIm` with `h⁻² ρ f · offsetChar n (t/h, y/h)`;
* `qiuBase`: the shifted tests as `SuppBase`s (box `A + 1`, sup bound `h⁻² Bρ Bf`);
* `qiuSupp_slab`: **they lie in the open slab `{0 < L < 4h}`** (`h < L < 3h`);
* `qiuBlockData`: the `SlabBlockData` with `w = L(v) = 4h`, whose `toContBlocks` has
  `blk n = X(Re b_n) + i X(Im b_n)` for Qiu's test `b_n`;
* `eLpNorm_β_le`: the uniform `L²` bound of the blocks (`hβ2` of `tendsto_pairing_truncBlocks`),
  from `polar_law`'s machinery with one factor;
* `SepBlockIdentity`, `hreal_of_sepBlockIdentity`: `hreal` of `eq_one_of_truncations` for
  `lawChartPairing` from one named input, Qiu's "separated density" identity.

## Why not `hβ` of `LawRealResum.tendsto_pairing_of_offsetAverage` (#1168)

That route asks for `β_n = ∫ ρ(A) e_n(A) • Blk(A) dA` with every `Blk(A)` **a bounded `L²`
variable**. In Qiu, `Blk(A)` is the central label at one planar point, smeared only in the third
coordinate against `f`: a line-smeared field. It is not a test of any `TestFamily` (not
continuous on `ℝ^d`), and its variance is finite only if `2Δ < 1`, which fails for the 3D Ising
spin (`Δ_σ ≈ 0.518`). A fixed `d`-dimensional central test does not help either: its averaged test
is wider than the slab of width `4h → 0`. **So `hβ` cannot be met for Qiu's blocks; do not build on
it.** `SepBlockIdentity` states instead the identity the moments satisfy, with every term an
ordinary moment of family tests at separated points.

Credit: Qiu, arXiv:2612.26587 (eq.(block), `lem:slab`, `lem:cost`, `sec:odd`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate Real
open StatMech.Lattice StatMech.Ising StatMech.Ising.Criticality
open StatMech.Ising.Scaling StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.SlabInsertion StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.RealAxisPairing StatMech.Ising.Scaling.ReflectionSemigroup
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.SlabCost
open StatMech.Ising.Scaling.OddOrder

variable {d : ℕ}

theorem _root_.StatMech.Ising.Scaling.Transfer.ChartMirror.L_smul (c : ChartMirror d) (a : ℝ)
    (z : Fin d → ℝ) : c.real.L (a • z) = a * c.real.L z := by
  cases c with
  | coord i => simp [ChartMirror.real, coordReal]
  | diag i j hij => simp [ChartMirror.real, diagReal]; ring

/-! ## Qiu's block test -/

section Test

/-- The profile data of Qiu's block: slab scale `h`, tangential coordinate `Y`, planar density
`ρ` (`ρ(a, b) ≠ 0 → |a| < 1`), and the third-coordinate test `f` (box `A`).

The family needs cube-supported tests, so `f` is supported on all of `ℝ^d`. Qiu's `f(w)`
depends on the third coordinate only: use `f(z) = f(w) χ(t, y)` with `χ = 1` on `[-1, 1]²`. For
`ρ` supported in `(-1, 1)²` and `h ≤ 1/4` the product `ρ(t/h, y/h) f` is then unchanged. -/
structure QiuProfile (d : ℕ) where
  /-- The slab scale. -/
  h : ℝ
  /-- The tangential planar coordinate. -/
  Y : (Fin d → ℝ) → ℝ
  /-- The planar density. -/
  ρ : ℝ × ℝ → ℝ
  /-- The test in the remaining coordinates. -/
  f : (Fin d → ℝ) → ℝ
  /-- The box of `f`. -/
  A : ℕ
  /-- Sup bounds. -/
  Bρ : ℝ
  Bf : ℝ
  h_pos : 0 < h
  h_le : h ≤ 1 / 4
  one_le : 1 ≤ A
  Y_cont : Continuous Y
  ρ_cont : Continuous ρ
  f_cont : Continuous f
  ρ_bdd : ∀ p, |ρ p| ≤ Bρ
  f_bdd : ∀ z, |f z| ≤ Bf
  ρ_supp : ∀ p, ρ p ≠ 0 → |p.1| < 1
  f_supp : SupportedIn (A : ℝ) f

variable (c : ChartMirror d) (P : QiuProfile d)

/-- The phase angle `π/2 · (n₁ t/h + n₂ y/h)`. -/
noncomputable def qiuPhase (n : ℤ × ℤ) (z : Fin d → ℝ) : ℝ :=
  π / 2 * ((n.1 : ℝ) * (c.real.L z / P.h) + (n.2 : ℝ) * (P.Y z / P.h))

/-- The unshifted planar amplitude `h⁻² ρ(t/h, y/h) f`. -/
noncomputable def qiuAmp (z : Fin d → ℝ) : ℝ :=
  (P.h ^ 2)⁻¹ * P.ρ (c.real.L z / P.h, P.Y z / P.h) * P.f z

/-- Real part of Qiu's test (unshifted). -/
noncomputable def qiuRe (n : ℤ × ℤ) (z : Fin d → ℝ) : ℝ :=
  qiuAmp c P z * Real.cos (qiuPhase c P n z)

/-- Imaginary part of Qiu's test (unshifted). -/
noncomputable def qiuIm (n : ℤ × ℤ) (z : Fin d → ℝ) : ℝ :=
  qiuAmp c P z * Real.sin (qiuPhase c P n z)

/-- **`qiuRe + i qiuIm` is Qiu's complex test** `h⁻² ρ(t/h, y/h) e^{iπ n·(t,y)/(2h)} f`. -/
theorem qiuRe_add_I_qiuIm (n : ℤ × ℤ) (z : Fin d → ℝ) :
    (qiuRe c P n z : ℂ) + Complex.I * qiuIm c P n z =
      (qiuAmp c P z : ℂ) * offsetChar n (c.real.L z / P.h, P.Y z / P.h) := by
  have h : offsetChar n (c.real.L z / P.h, P.Y z / P.h) =
      Complex.exp ((qiuPhase c P n z : ℂ) * Complex.I) := by
    rw [offsetChar, qiuPhase]; congr 1; push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, qiuRe, qiuIm]
  push_cast; ring

theorem continuous_L : Continuous c.real.L := by
  cases c with
  | coord i => exact continuous_apply i
  | diag i j hij => exact (continuous_apply i).sub (continuous_apply j)

theorem continuous_qiuAmp : Continuous (qiuAmp c P) :=
  (continuous_const.mul (P.ρ_cont.comp (((continuous_L c).div_const _).prodMk
    (P.Y_cont.div_const _)))).mul P.f_cont

theorem continuous_qiuPhase (n : ℤ × ℤ) : Continuous (qiuPhase c P n) :=
  continuous_const.mul ((continuous_const.mul ((continuous_L c).div_const _)).add
    (continuous_const.mul (P.Y_cont.div_const _)))

theorem abs_qiuAmp_le (z : Fin d → ℝ) : |qiuAmp c P z| ≤ (P.h ^ 2)⁻¹ * P.Bρ * P.Bf := by
  have hh : 0 < (P.h ^ 2)⁻¹ := inv_pos.2 (pow_pos P.h_pos 2)
  rw [qiuAmp, abs_mul, abs_mul, abs_of_pos hh]
  have h1 := P.ρ_bdd (c.real.L z / P.h, P.Y z / P.h)
  have h2 := P.f_bdd z
  have hρ0 : 0 ≤ P.Bρ := (abs_nonneg _).trans h1
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hh.le) h2 (abs_nonneg _)
    (mul_nonneg hh.le hρ0)

/-- **The unshifted test lies in `{|L| < h}`.** -/
theorem abs_L_lt_of_qiuAmp_ne {z : Fin d → ℝ} (hz : qiuAmp c P z ≠ 0) : |c.real.L z| < P.h := by
  have hρ : P.ρ (c.real.L z / P.h, P.Y z / P.h) ≠ 0 := by
    intro h0; apply hz; rw [qiuAmp, h0]; ring
  have := P.ρ_supp _ hρ
  rw [abs_div, abs_of_pos P.h_pos, div_lt_one P.h_pos] at this
  exact this

theorem f_ne_of_qiuAmp_ne {z : Fin d → ℝ} (hz : qiuAmp c P z ≠ 0) : P.f z ≠ 0 := by
  intro h0; apply hz; rw [qiuAmp, h0, mul_zero]

/-- The normal shift data: a unit-height normal `e` (`L e = 1`, `‖e‖ ≤ 1`). -/
structure QiuNormal (c : ChartMirror d) where
  /-- The normal vector. -/
  e : Fin d → ℝ
  L_e : c.real.L e = 1
  norm_e : ‖e‖ ≤ 1

variable {c} (E : QiuNormal c)

/-- **Qiu's shifted test**: the whole test (phase included) translated by `2h e`. -/
noncomputable def qiuShifted (re : Bool) (n : ℤ × ℤ) (z : Fin d → ℝ) : ℝ :=
  (if re then qiuRe c P n else qiuIm c P n) (z - (2 * P.h) • E.e)

theorem qiuShifted_ne {re : Bool} {n : ℤ × ℤ} {z : Fin d → ℝ} (hz : qiuShifted P E re n z ≠ 0) :
    qiuAmp c P (z - (2 * P.h) • E.e) ≠ 0 := by
  intro h0; apply hz
  cases re <;> simp [qiuShifted, qiuRe, qiuIm, h0]

/-- **Qiu's shifted test lies in the open slab `{0 < L < 4h}`** (in fact `h < L < 3h`). -/
theorem qiuSupp_slab {re : Bool} {n : ℤ × ℤ} {z : Fin d → ℝ} (hz : qiuShifted P E re n z ≠ 0) :
    0 < c.real.L z ∧ c.real.L z < 4 * P.h := by
  have h := abs_L_lt_of_qiuAmp_ne c P (qiuShifted_ne P E hz)
  rw [c.L_sub, c.L_smul, E.L_e, mul_one] at h
  have := abs_lt.1 h
  constructor <;> linarith [P.h_pos]

theorem qiuSupp_box {re : Bool} {n : ℤ × ℤ} :
    SupportedIn ((P.A + 1 : ℕ) : ℝ) (qiuShifted P E re n) := by
  intro z hz k
  have hf := P.f_supp _ (f_ne_of_qiuAmp_ne c P (qiuShifted_ne P E hz)) k
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hf
  have hek : |E.e k| ≤ 1 := by
    have := norm_le_pi_norm E.e k
    rw [Real.norm_eq_abs] at this; linarith [E.norm_e]
  have h2 : |2 * P.h * E.e k| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith [P.h_pos] : (0 : ℝ) < 2 * P.h)]
    nlinarith [P.h_le, P.h_pos, abs_nonneg (E.e k)]
  have := abs_sub_abs_le_abs_sub (z k) (2 * P.h * E.e k)
  push_cast; linarith

theorem continuous_qiuShifted (re : Bool) (n : ℤ × ℤ) : Continuous (qiuShifted P E re n) := by
  have hs : Continuous fun z : Fin d → ℝ => z - (2 * P.h) • E.e :=
    continuous_id.sub continuous_const
  cases re
  · exact ((continuous_qiuAmp c P).mul
      (Real.continuous_sin.comp (continuous_qiuPhase c P n))).comp hs
  · exact ((continuous_qiuAmp c P).mul
      (Real.continuous_cos.comp (continuous_qiuPhase c P n))).comp hs

theorem abs_qiuShifted_le (re : Bool) (n : ℤ × ℤ) (z : Fin d → ℝ) :
    |qiuShifted P E re n z| ≤ (P.h ^ 2)⁻¹ * P.Bρ * P.Bf := by
  have h := abs_qiuAmp_le c P (z - (2 * P.h) • E.e)
  cases re
  · simp only [qiuShifted, qiuIm, Bool.false_eq_true, ite_false, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h
  · simp only [qiuShifted, qiuRe, ite_true, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h

/-- Qiu's shifted test as a supported base test (box `A + 1`). -/
noncomputable def qiuSuppBase (re : Bool) (n : ℤ × ℤ) : SuppBase d where
  A := P.A + 1
  f := qiuShifted P E re n
  one_le := by omega
  cont := continuous_qiuShifted P E re n
  bdd := ⟨_, abs_qiuShifted_le P E re n⟩
  supp := qiuSupp_box P E

end Test

/-! ## Qiu's blocks as slab block data -/

section Data

variable {B₀ : Type*} [Countable B₀] {c : ChartMirror d}

/-- The base `base₀ ⊕ {Qiu's tests}`. -/
noncomputable def qiuBase (base₀ : B₀ → SuppBase d) (P : QiuProfile d) (E : QiuNormal c) :
    B₀ ⊕ ((ℤ × ℤ) × Bool) → SuppBase d
  | .inl b => base₀ b
  | .inr p => qiuSuppBase P E p.2 p.1

/-- **Qiu's blocks as `SlabBlockData`**: `re n`, `im n` are Qiu's shifted tests, width
`w = 4h`, shift `v` with `v = 4h e` (rational). -/
noncomputable def qiuBlockData (base₀ : B₀ → SuppBase d) (P : QiuProfile d) (E : QiuNormal c)
    (v : Fin d → ℚ) (hv : realVec v = (4 * P.h) • E.e) :
    SlabBlockData (qiuBase base₀ P E) c where
  re n := Sum.inr (n, true)
  im n := Sum.inr (n, false)
  w := 4 * P.h
  v := v
  hw0 := by linarith [P.h_pos]
  hw := by rw [hv, c.L_smul, E.L_e, mul_one]
  slab_re n z hz := qiuSupp_slab P E (re := true) (n := n) (z := z) hz
  slab_im n z hz := qiuSupp_slab P E (re := false) (n := n) (z := z) hz

omit [Countable B₀] in
theorem qiuBlockData_re_f (base₀ : B₀ → SuppBase d) (P : QiuProfile d) (E : QiuNormal c)
    (v : Fin d → ℚ) (hv : realVec v = (4 * P.h) • E.e) (n : ℤ × ℤ) :
    (qiuBase base₀ P E ((qiuBlockData base₀ P E v hv).re n)).f = qiuShifted P E true n := rfl

omit [Countable B₀] in
theorem qiuBlockData_im_f (base₀ : B₀ → SuppBase d) (P : QiuProfile d) (E : QiuNormal c)
    (v : Fin d → ℚ) (hv : realVec v = (4 * P.h) • E.e) (n : ℤ × ℤ) :
    (qiuBase base₀ P E ((qiuBlockData base₀ P E v hv).im n)).f = qiuShifted P E false n := rfl

end Data

/-! ## The uniform `L²` bound of the blocks -/

section L2

variable {B : Type*} [Countable B] {base : B → SuppBase d} {c : ChartMirror d}
variable [hd' : Fact (2 < d)]

/-- **The blocks are uniformly in `L²`** (`hβ2` of `tendsto_pairing_truncBlocks`):
`‖B_n‖₂ ≤ polarConst d A₀ 2 Bd`, from `eLpNorm_prod_le_law` with one factor. -/
theorem SlabBlockData.eLpNorm_β_le [MomentScales d]
    (D : SlabBlockData base c) {A₀ : ℕ} (hA₀ : 1 ≤ A₀) {Bd : ℝ}
    (hB0 : 0 ≤ Bd) (n : ℤ × ℤ)
    (hAr : (base (D.re n)).A ≤ A₀) (hAs : (base (D.im n)).A ≤ A₀)
    (hBr : ∀ z, |(base (D.re n)).f z| ≤ Bd) (hBs : ∀ z, |(base (D.im n)).f z| ≤ Bd) :
    eLpNorm (D.β n) 2 (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (polarConst d A₀ 2 Bd) := by
  have hfo : ∀ x, D.β n x = (((1 : ℤ) : ℂ) * (x (D.rIdx n) : ℂ) +
      Complex.I * (((1 : ℤ) : ℂ) * (x (D.sIdx n) : ℂ))) := fun x => by
    simp [SlabBlockData.β, SlabBlockData.toContBlocks, restr]
  have hmeas : AEStronglyMeasurable (D.β n)
      (isingLaw (suppFamily (sumBase base)) hd'.out : Measure (ℕ → ℝ)) := by
    rw [show D.β n = _ from funext hfo]
    exact (Continuous.add (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_apply _))) (continuous_const.mul (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply _))))).aestronglyMeasurable
  have hrA : (suppFamily (sumBase base)).A (D.rIdx n) ≤ A₀ := by
    rw [SlabBlockData.rIdx, SlabBlockData.idx_A]; exact hAr
  have hsA : (suppFamily (sumBase base)).A (D.sIdx n) ≤ A₀ := by
    rw [SlabBlockData.sIdx, SlabBlockData.idx_A]; exact hAs
  have hsum := hsum_of_sumFamily base hd'.out (J := 1) (fun _ => D.β n) (fun _ => D.rIdx n)
    (fun _ => D.sIdx n) (fun _ => 1) (fun _ => 1) (fun _ => by simp) (fun _ => by simp) hA₀ hB0
    (fun _ => hrA) (fun _ => hsA)
    (fun _ y => by rw [SlabBlockData.rIdx, SlabBlockData.idx_f]; exact hBr y)
    (fun _ y => by rw [SlabBlockData.sIdx, SlabBlockData.idx_f]; exact hBs y)
    (fun ℓ ℓ' _ hne => absurd (Subsingleton.elim ℓ ℓ') hne)
    (fun ℓ ℓ' _ hne => absurd (Subsingleton.elim ℓ ℓ') hne)
    (fun _ => Eventually.of_forall hfo)
  have h := (eLpNorm_prod_le_law (suppFamily (sumBase base)) hd'.out (J := 1) le_rfl (r := 2)
    (by norm_num) hB0 (fun _ => D.β n) (fun _ => hmeas) hsum).2
  simpa using h

end L2

/-! ## `hreal` from the separated block identity -/

section Real

variable {T : TestFamily d} [hd' : Fact (2 < d)] {c : ChartMirror d}
  (F : FamilyReflection T c.real)

/-- **The separated block identity** (Qiu `sec:odd`: "expand the translated outer tests in the
smooth topology and use the separated density"), replacing `hβ` + `hav` of #1168: the moment
`Q(α + x)` equals the resummed real-axis limit, every term of which is an ordinary moment of the
outer representatives `A p`, `C q` (offset Fourier coefficients) across the block `B_{p+q}`. -/
def SepBlockIdentity [MomentScales d] (Q : ℝ → ℂ) (α x : ℝ) (B : ContBlocks F)
    (A C : ℤ × ℤ → OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
      (halfV (T := T) (posIdx T c.real) hd'.out)) : Prop :=
  Q (α + x) = ∑' pq : (ℤ × ℤ) × (ℤ × ℤ), ∫ ω, (A pq.1).vec (lawRefl F.θ ω) *
    (B.blk (pq.1 + pq.2) (restr (posIdx T c.real) ω) *
      (C pq.2).vec (lawRefl (B.σ (pq.1 + pq.2)) ω)) ∂(isingLaw T hd'.out : Measure (ℕ → ℝ))

/-- **`hreal` of `eq_one_of_truncations` for `lawChartPairing`** from `SepBlockIdentity`, on top
of `tendsto_pairing_truncBlocks` (SR3a). -/
theorem hreal_of_sepBlockIdentity [MomentScales d] {μc a₀ K₀ Y : ℝ} {N : ℕ} {M Cm C₀ C₁ : ℝ}
    (ha₀ : a₀ ≤ π / (2 * μc)) (B : ContBlocks F) (Wm Wp : ℤ × ℤ → ℂ → lawE F)
    (hm : ∀ i, DiffContOnCl ℂ (Wm i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wm i z‖ ≤ Cm * fourierWeight i)
    (hp : ∀ i, DiffContOnCl ℂ (Wp i) (rect (π / (2 * μc)) Y) ∧ ∀ z : ℂ, |z.re| ≤ π / (2 * μc) →
      |z.im| ≤ Y → ‖Wp i z‖ ≤ C₀ * fourierWeight i)
    (hcost : ∀ L, ∀ n q, ∀ x : ℝ, |x| ≤ π / (2 * μc) →
      ‖((slabAbs ((truncSlabData F B L).D n)) ^ N : _ →L[ℂ] _) (Wp q x)‖ ≤
        C₁ * fourierWeight q * M ^ N)
    {Cβ : ℝ} (hCβ : 0 ≤ Cβ)
    (hβ2 : ∀ n, eLpNorm (fun x => B.blk n (restr (posIdx T c.real) x)) 2
      (isingLaw T hd'.out : Measure (ℕ → ℝ)) ≤ ENNReal.ofReal Cβ) (x : ℝ)
    (A C : ℤ × ℤ → OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
      (halfV (T := T) (posIdx T c.real) hd'.out))
    (hA : ∀ p, (A p : lawE F) = Wm p x) (hC : ∀ q, (C q : lawE F) = Wp q x) {Cm' C₁' : ℝ}
    (hCm : 0 ≤ Cm') (hC₁ : 0 ≤ C₁')
    (hA4 : ∀ p, eLpNorm ((A p).vec : (ℕ → ℝ) → ℂ) 4 (isingLaw T hd'.out : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (Cm' * fourierWeight p))
    (hC4 : ∀ q, eLpNorm ((C q).vec : (ℕ → ℝ) → ℂ) 4 (isingLaw T hd'.out : Measure (ℕ → ℝ)) ≤
      ENNReal.ofReal (C₁' * fourierWeight q))
    {Q : ℝ → ℂ} {α : ℝ} (hsep : SepBlockIdentity F Q α x B A C) :
    Tendsto (fun L => (lawChartPairing (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F)
        star_mem_halfV (K₀ := K₀) ha₀ (truncSlabData F B L) Wm Wp hm hp (hcost L)).pairing x)
      atTop (𝓝 (Q (α + x))) := by
  rw [hsep]
  exact tendsto_pairing_truncBlocks F ha₀ B Wm Wp hm hp hcost hCβ hβ2 x A C hA hC hCm hC₁ hA4 hC4

end Real

end StatMech.Ising.Scaling.Law
