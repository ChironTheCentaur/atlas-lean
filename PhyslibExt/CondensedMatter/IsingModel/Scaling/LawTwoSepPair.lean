/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepMirror
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepAssembly

/-!
# Both Sides of Qiu's Two-Block Identity (rung TS4)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`, dimension three. This file joins the edge data of the two sides into the
position `IsQiuPair` asked by `twoSepIdentity_evenQ_qiu`.

* `PlanarDensity`, `exists_planarDensity`: the planar density of the blocks;
* `OffsetCut`, `exists_offsetCut`: the offset cutoff, `1` on the support of the density;
* `MirrorFrame.side`: the block data of one centre test;
* `exists_isQiuPair`: **`IsQiuPair` for Qiu's outer vectors**;
* `exists_offsetBox_pair`: one slab scale and one box for all angles of the chart interval;
* `twoSepIdentity_evenQ_of_offW`: **`TwoSepIdentity` for `Q = Q_g` from the outer vectors**: the
  inputs left are the values `offW` of the outer vectors at the real angle, the smoothness of the
  outer tests and the summability of the four-index sum;
* `mirrorCoord`, `mirrorDiag`: the two frames of the mirrors, at `α = 0` and `α = -π/4`;
* `isQiuBlock_qiuFamData`: Qiu's family blocks satisfy the hypotheses on the blocks.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Filter Topology Set Function
open StatMech.Ising.Scaling.Transfer hiding coordFrame
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.TruncatedEvenLawReal
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.KernelWiring StatMech.Ising.Scaling.OffsetDerivsMove
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.TorusInversion StatMech.Ising.Scaling.BlockCost
open StatMech.Ising.Scaling.KernelSum
open scoped ContDiff Real

/-! ## The planar density and the cutoff -/

/-- **The planar density of the blocks**: continuous, supported in `[-r, r]²`, of mass one. -/
structure PlanarDensity (r : ℝ) where
  /-- The density. -/
  ρ : ℝ × ℝ → ℝ
  cont : Continuous ρ
  supp : ∀ p, ρ p ≠ 0 → |p.1| ≤ r ∧ |p.2| ≤ r
  mass : ∫ y : Fin 2 → ℝ, ρ (y 0, y 1) = 1

theorem exists_planarDensity {r : ℝ} (hr : 0 < r) : Nonempty (PlanarDensity r) := by
  let f : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  have hs : ∀ x, f.normed volume x ≠ 0 → |x| ≤ r := fun x hx => by
    have h : x ∈ support (f.normed volume) := hx
    rw [f.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h
    exact h.le
  refine ⟨⟨fun p => f.normed volume p.1 * f.normed volume p.2,
    (f.continuous_normed.comp continuous_fst).mul (f.continuous_normed.comp continuous_snd),
    fun p hp => ⟨hs _ (left_ne_zero_of_mul hp), hs _ (right_ne_zero_of_mul hp)⟩, ?_⟩⟩
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (ι := Fin 2)
    fun _ x => f.normed volume x
  simp only [Fin.prod_univ_two, f.integral_normed, mul_one] at h
  exact h

/-- **The offset cutoff**: smooth, `1` on `[-r, r]`, `0` off `[-1, 1]`, with bounded derivatives. -/
structure OffsetCut (r : ℝ) where
  /-- The cutoff and its derivatives. -/
  q : ℕ → ℝ → ℝ
  cut : Cutoff1 q
  smooth : ContDiff ℝ ∞ (q 0)
  one : ∀ x, |x| ≤ r → q 0 x = 1
  /-- The bound of the cutoff and its derivatives. -/
  K : ℝ
  K_nonneg : 0 ≤ K
  bound : ∀ i ≤ 2, ∀ x, |q i x| ≤ K

theorem exists_offsetCut {r : ℝ} (hr0 : 0 < r) (hr : r < 1) : Nonempty (OffsetCut r) := by
  obtain ⟨q, h1, h2, h3, K, h4, h5⟩ := exists_cutoff1 hr0 hr
  exact ⟨⟨q, h1, h2, h3, K, h4, h5⟩⟩

namespace OffsetCut

variable {r : ℝ} (X : OffsetCut r)

/-- The cutoff of the pairing kernel, with the Gaussian normalisation. -/
noncomputable def ker (σ : ℝ) (y : Fin 4 → ℝ) : ℂ :=
  ((cut2 X.q (offL y) * cut2 X.q (offR y) : ℝ) : ℂ) * gaussNorm σ

theorem contDiff_ker (σ : ℝ) : ContDiff ℝ ∞ (X.ker σ) := by
  have hL : ContDiff ℝ ∞ offL := by unfold offL RealAxisPairing.toPair fstHalf; fun_prop
  have hR : ContDiff ℝ ∞ offR := by unfold offR RealAxisPairing.toPair sndHalf; fun_prop
  exact (Complex.ofRealCLM.contDiff.comp (((contDiff_cut2 X.smooth).comp hL).mul
    ((contDiff_cut2 X.smooth).comp hR))).mul contDiff_const

theorem support_ker (σ : ℝ) : support (X.ker σ) ⊆ cBox 4 1 := fun y hy => by
  have h : cut2 X.q (offL y) * cut2 X.q (offR y) ≠ 0 := fun h =>
    hy (by rw [ker, h, Complex.ofReal_zero, zero_mul])
  obtain ⟨h0, h1⟩ := abs_le_of_cut2_ne X.cut (left_ne_zero_of_mul h)
  obtain ⟨h2, h3⟩ := abs_le_of_cut2_ne X.cut (right_ne_zero_of_mul h)
  have hy' : ∀ i, |y i| ≤ 1 := fun i => by
    fin_cases i
    exacts [h0, h1, h2, h3]
  exact ⟨fun i => (abs_le.1 (hy' i)).1, fun i => (abs_le.1 (hy' i)).2⟩

end OffsetCut

/-! ## The blocks of the two sides -/

section Pair

variable {n : ℕ} {i j : Fin 3} {B : Type*} [Countable B] {base : B → SuppBase 3}
  {c : ChartMirror 3} {hij : i ≠ j} {Fr : ShiftFrame c.real}

/-- **The block data of the centre test `ρ ⊗ f`** at the mirror of `M`, with density `P`. -/
noncomputable def MirrorFrame.side (M : MirrorFrame c hij Fr) {ρ : ℝ × ℝ → ℝ} (hρ : Continuous ρ)
    (hρc : HasCompactSupport ρ) {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {r : ℝ} (hr : r < 1) (P : PlanarDensity r) : SideData 3 where
  P := coordFrame hij
  Pl := M.Pl
  perp_eq := M.perp_eq
  ρ := ρ
  ρ_cont := hρ
  ρ_cpt := hρc
  f := f
  f_cont := hf
  f_cpt := hfc
  ρ₀ := P.ρ
  ρ₀_cont := P.cont
  r := r
  r_lt := hr
  ρ₀_supp := P.supp
  ρ₀_int := P.mass

/-- The left block data of a configuration. -/
noncomputable def MirrorFrame.left (M : MirrorFrame c hij Fr) (cfg : TwoConfig 3 n i j) {r : ℝ}
    (hr : r < 1) (P : PlanarDensity r) : SideData 3 :=
  M.side cfg.ρ_cont cfg.ρ_cpt cfg.fm_cont cfg.fm_cpt hr P

/-- The right block data of a configuration. -/
noncomputable def MirrorFrame.right (M : MirrorFrame c hij Fr) (cfg : TwoConfig 3 n i j) {r : ℝ}
    (hr : r < 1) (P : PlanarDensity r) : SideData 3 :=
  M.side cfg.ρ_cont cfg.ρ_cpt cfg.fp_cont cfg.fp_cpt hr P

/-- **The blocks of scale `κ h`, side `s` and block data `S`**: the tests and the slab shift. -/
structure IsQiuBlock (M : MirrorFrame c hij Fr) (S : SideData 3) (s : ℤˣ) (h : ℝ)
    (D : SlabBlockData base c) : Prop where
  pos : 0 < M.κ * h
  le : M.κ * h ≤ 1 / 4
  tests : ∀ b n, blkTest D b n = qiuShifted (S.profile pos le) M.E b (signIdx s n)
  shift : realVec D.v = (4 * (M.κ * h)) • M.E.e

/-- **`IsQiuPair` for Qiu's outer vectors.** At a real angle `x`, for blocks of the two sides
(`IsQiuBlock`), smooth outer tests and outer vectors that at `x` are the chart vectors of the moved
tests, there are edge data and edge tests in Qiu's position. -/
theorem exists_isQiuPair [MomentScales 3] (hT : IsSuppDense (suppFamily (sumBase base)) c.real)
    (M : MirrorFrame c hij Fr) (cfg : TwoConfig 3 n i j) (hgm : ∀ l, ContDiff ℝ ∞ (cfg.gm.g l))
    (hgp : ∀ l, ContDiff ℝ ∞ (cfg.gp.g l)) {r : ℝ} (hr : r < 1) (P : PlanarDensity r)
    (X : OffsetCut r) {Dm Dp : SlabBlockData base c} {h : ℝ} (hh : 0 ≤ h)
    (hDm : IsQiuBlock M (M.left cfg hr P) (-1) h Dm) (hDp : IsQiuBlock M (M.right cfg hr P) 1 h Dp)
    {Rm Rp : Fin n → ℕ} (hRm : ∀ l, 1 ≤ Rm l) (hRp : ∀ l, 1 ≤ Rp l) {x : ℝ}
    (hBm : OffsetBox c.real (fun l => rotTests i j cfg.gm.g (M.α + x) l ∘ c.real.τ)
      ((2 * h) • Fr.n) ((h * -(((-1 : ℤˣ) : ℤ) : ℝ)) • Fr.n) (-(h • Fr.m)) Rm)
    (hBp : OffsetBox c.real (fun l => rotTests i j cfg.gp.g (M.α + x) l ∘ id)
      ((2 * h) • Fr.n) ((h * -(((1 : ℤˣ) : ℤ) : ℝ)) • Fr.n) (-(h • Fr.m)) Rp)
    {Wfm Wfp : ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)}
    (hWm : ∀ A, cut2 X.q A ≠ 0 → Wfm A x =
      offW (suppRefl (sumBase base) c) hT (contDiff_rotTests hgm M.contDiff_τ (M.α + x)) hBm A)
    (hWp : ∀ A, cut2 X.q A ≠ 0 → Wfp A x =
      offW (suppRefl (sumBase base) c) hT (contDiff_rotTests hgp contDiff_id (M.α + x)) hBp A)
    {σ δ b a₀ R : ℝ} (hδ : 16 * h * (‖Fr.n‖ + ‖Fr.m‖) ≤ δ)
    (hR : 32 * h ≤ Real.sin b * Real.cos a₀ * R) :
    ∃ (Hm : EdgeData Dm.toTruncBlocks (cut2 X.q) Wfm x)
      (Hp : EdgeData Dp.toTruncBlocks (cut2 X.q) Wfp x)
      (Em : EdgeTests (T := suppFamily (sumBase base)) (c := c) (cut2 X.q) Hm.g n)
      (Ep : EdgeTests (T := suppFamily (sumBase base)) (c := c) (cut2 X.q) Hp.g n),
      IsQiuPair cfg hij Fr Hm Hp Em Ep (offsetCoeff (cut2 X.q) Wfm) (offsetCoeff (cut2 X.q) Wfp)
        (X.ker σ) 1 M.α σ δ b a₀ h R := by
  obtain ⟨Hm, Em, sL, cL, suL, aL⟩ := exists_isQiuSide hT (M.left cfg hr P) M.E hDm.pos hDm.le (-1)
    hDm.tests hDm.shift M.L_eq M.e_eq (M.scale_n h) (M.scale_m h) (M.τ_frame h) hRm
    (contDiff_rotTests hgm M.contDiff_τ (M.α + x))
    (hasCompactSupport_rotTests (hij := hij) cfg.gm.cpt (abs_le_of_τ Fr) (M.α + x)) hBm X.cut
    X.K_nonneg X.bound hWm
  obtain ⟨Hp, Ep, sR, cR, suR, aR⟩ := exists_isQiuSide hT (M.right cfg hr P) M.E hDp.pos hDp.le 1
    hDp.tests hDp.shift M.L_eq M.e_eq (M.scale_n h) (M.scale_m h) (σ := id)
    (fun a b => by simp) hRp (contDiff_rotTests hgp contDiff_id (M.α + x))
    (hasCompactSupport_rotTests (hij := hij) cfg.gp.cpt (fun _ _ h => h) (M.α + x)) hBp X.cut
    X.K_nonneg X.bound hWp
  have h8 : ((8 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  exact ⟨Hm, Hp, Em, Ep,
    { sideL := sL
      sideR := sR
      coeffL := fun _ => rfl
      coeffR := fun _ => rfl
      summableL := suL
      summableR := suR
      χm_smooth := (contDiff_cut2 X.smooth).of_le h8
      χp_smooth := (contDiff_cut2 X.smooth).of_le h8
      χ_smooth := (X.contDiff_ker σ).of_le h8
      one_le_C := le_rfl
      C_lt := by norm_num
      hCm := cL.le
      hCp := cR.le
      χ_supp := X.support_ker σ
      χ_eq := fun y hy => by
        have hL := aL _ (left_ne_zero_of_mul hy)
        have hR := aR _ (right_ne_zero_of_mul hy)
        have e1 : cut2 X.q (offL y) = 1 := cut2_eq_one X.one (hL 0) (hL 1)
        have e2 : cut2 X.q (offR y) = 1 := cut2_eq_one X.one (hR 0) (hR 1)
        rw [OffsetCut.ker, e1, e2]; simp
      h_nonneg := hh
      h_le_δ := hδ
      h_le_R := hR }⟩

/-- **One slab scale and one box for both sides** and all angles of the chart interval. -/
theorem exists_offsetBox_pair (M : MirrorFrame c hij Fr) (cfg : TwoConfig 3 n i j) {a₀ : ℝ}
    (ha0 : 0 ≤ a₀) (ha : a₀ + π / 128 < π / 2) :
    ∃ hs > 0, ∃ Rm Rp : Fin n → ℕ, (∀ l, 1 ≤ Rm l) ∧ (∀ l, 1 ≤ Rp l) ∧
      ∀ h ∈ Ioc 0 hs, ∀ x ∈ Icc 0 a₀,
        OffsetBox c.real (fun l => rotTests i j cfg.gm.g (M.α + x) l ∘ c.real.τ)
          ((2 * h) • Fr.n) ((h * -(((-1 : ℤˣ) : ℤ) : ℝ)) • Fr.n) (-(h • Fr.m)) Rm ∧
        OffsetBox c.real (fun l => rotTests i j cfg.gp.g (M.α + x) l ∘ id)
          ((2 * h) • Fr.n) ((h * -(((1 : ℤˣ) : ℤ) : ℝ)) • Fr.n) (-(h • Fr.m)) Rp := by
  obtain ⟨h1, h1p, Rm, hRm, H1⟩ := exists_offsetBox M ha0 ha (-1) c.real.cont
    (fun w => by rw [M.L_τ]; simp) (abs_le_of_τ Fr) cfg.gm.cpt fun l z hz => by
      have := cfg.gm.sub l hz
      simpa [negSector] using this
  obtain ⟨h2, h2p, Rp, hRp, H2⟩ := exists_offsetBox M ha0 ha 1 continuous_id
    (fun w => by simp) (fun _ _ h => h) cfg.gp.cpt fun l z hz => by
      have := cfg.gp.sub l hz
      simpa [posSector] using this
  exact ⟨min h1 h2, lt_min h1p h2p, Rm, Rp, hRm, hRp, fun h hh x hx =>
    ⟨H1 h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ x hx,
      H2 h ⟨hh.1, hh.2.trans (min_le_right _ _)⟩ x hx⟩⟩

/-- **`TwoSepIdentity` for `Q = Q_g` from Qiu's outer vectors** (Qiu, `sec:two`, dimension 3). There
are a bound `hs` of the slab scales and boxes `Rm`, `Rp` such that at every real angle `x` of the
chart interval, for blocks of scales `h k ≤ hs`, `32 h k ≤ sin b cos a₀ 2^k`, and outer vectors that
at `x` are the chart vectors of the moved outer tests, `TwoSepIdentity` holds as soon as the
four-index sums converge. -/
theorem twoSepIdentity_evenQ_of_offW [MomentScales 3]
    (hT : IsSuppDense (suppFamily (sumBase base)) c.real)
    (M : MirrorFrame c hij Fr) (cfg : TwoConfig 3 n i j) (hgm : ∀ l, ContDiff ℝ ∞ (cfg.gm.g l))
    (hgp : ∀ l, ContDiff ℝ ∞ (cfg.gp.g l)) {S : (n : ℕ) → (Fin n → Fin 3 → ℝ) → ℝ}
    (hS : ∀ n, IsSepDensity (by norm_num : 2 < 3) n (S n))
    (hperp : Disjoint ((coordFrame hij).perp '' tsupport cfg.fm)
      ((coordFrame hij).perp '' tsupport cfg.fp))
    {σ : ℝ} (hvar : (cfg.var : ℝ) = σ ^ 2) {r : ℝ} (hr : r < 1) (P : PlanarDensity r)
    (X : OffsetCut r) {b a₀ : ℝ} (hb : 0 < b) (hba : b ≤ a₀) (ha : a₀ + π / 128 < π / 2) :
    ∃ hs > 0, ∃ Rm Rp : Fin n → ℕ, ∃ hB : ∀ h ∈ Ioc 0 hs, ∀ x ∈ Icc b a₀,
        OffsetBox c.real (fun l => rotTests i j cfg.gm.g (M.α + x) l ∘ c.real.τ)
          ((2 * h) • Fr.n) ((h * -(((-1 : ℤˣ) : ℤ) : ℝ)) • Fr.n) (-(h • Fr.m)) Rm ∧
        OffsetBox c.real (fun l => rotTests i j cfg.gp.g (M.α + x) l ∘ id)
          ((2 * h) • Fr.n) ((h * -(((1 : ℤˣ) : ℤ) : ℝ)) • Fr.n) (-(h • Fr.m)) Rp,
      ∀ {x : ℝ} (hx : x ∈ Icc b a₀) {h : ℤ → ℝ} (hh : ∀ k, h k ∈ Ioc 0 hs)
        {Dm Dp : ℤ → SlabBlockData base c}
        {Wfm Wfp : ℤ → ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)},
      (∀ k, 32 * h k ≤ Real.sin b * Real.cos a₀ * 2 ^ k) →
      (∀ k, IsQiuBlock M (M.left cfg hr P) (-1) (h k) (Dm k)) →
      (∀ k, IsQiuBlock M (M.right cfg hr P) 1 (h k) (Dp k)) →
      (∀ k A, cut2 X.q A ≠ 0 → Wfm k A x = offW (suppRefl (sumBase base) c) hT
        (contDiff_rotTests hgm M.contDiff_τ (M.α + x)) (hB (h k) (hh k) x hx).1 A) →
      (∀ k A, cut2 X.q A ≠ 0 → Wfp k A x = offW (suppRefl (sumBase base) c) hT
        (contDiff_rotTests hgp contDiff_id (M.α + x)) (hB (h k) (hh k) x hx).2 A) →
      (∀ k : ℤ, ∀ v ∈ Icc ((2 : ℝ) ^ k / 4) (3 * 2 ^ k),
        Summable fun y : Idx => term (lawPairRS (suppRefl (sumBase base) c))
          (constEdge (edgeLim (Dm k).toTruncBlocks (offsetCoeff (cut2 X.q) (Wfm k)) x))
          (constEdge (edgeLim (Dp k).toTruncBlocks (offsetCoeff (cut2 X.q) (Wfp k)) x))
          (TruncatedEvenLawJ.qiuKernelU (lawP (suppRefl (sumBase base) c) hT Fr) (X.ker σ)
            dyadicBumpC σ cfg.mean (h k) (2 ^ k)
            (lawU (suppRefl (sumBase base) c) hT Fr)) y x v) →
      TwoSepIdentity (evenQ hij S n cfg) M.α x (lawPairRS (suppRefl (sumBase base) c))
        (fun k => (Dm k).toTruncBlocks) (fun k => (Dp k).toTruncBlocks)
        (fun k => offsetCoeff (cut2 X.q) (Wfm k)) (fun k => offsetCoeff (cut2 X.q) (Wfp k)) fun k =>
          TruncatedEvenLawJ.qiuKernelU (lawP (suppRefl (sumBase base) c) hT Fr) (X.ker σ)
            dyadicBumpC σ cfg.mean (h k) (2 ^ k) (lawU (suppRefl (sumBase base) c) hT Fr) := by
  obtain ⟨δ, hδ, H⟩ := twoSepIdentity_evenQ_qiu hT hij cfg Fr hS hperp M.τperp hvar
  obtain ⟨h1, h1p, Rm, Rp, hRm, hRp, hB⟩ := exists_offsetBox_pair M cfg (hb.le.trans hba) ha
  set N := ‖Fr.n‖ + ‖Fr.m‖
  have hN : 0 ≤ N := by positivity
  refine ⟨min h1 (δ / (16 * N + 1)), lt_min h1p (by positivity), Rm, Rp, fun h hh x hx =>
    hB h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ x ⟨hb.le.trans hx.1, hx.2⟩, ?_⟩
  intro x hx h hh Dm Dp Wfm Wfp hR hDm hDp hWm hWp hsum
  have hδ' : ∀ k, 16 * h k * N ≤ δ := fun k => by
    have h2 := (hh k).2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    linarith [(hh k).1]
  choose Hm Hp Em Ep Q using fun k => exists_isQiuPair hT M cfg hgm hgp hr P X (hh k).1.le (hDm k)
    (hDp k) hRm hRp _ _ (hWm k) (hWp k) (σ := σ) (hδ' k) (hR k)
  exact H hb (by linarith [Real.pi_pos]) hx (M.frame x) Q hsum

end Pair

/-! ## The two mirrors -/

/-- **The frame of the coordinate mirror `x_i = 0`**: `α = 0`, `κ = 1`. -/
noncomputable def mirrorCoord {i j : Fin 3} (hij : i ≠ j) :
    MirrorFrame (ChartMirror.coord i) hij (Transfer.coordFrame hij) :=
  .ofCoord hij _ rfl rfl

/-- **The frame of the diagonal mirror `x_i = x_j`**: the unit frame, `α = -π/4`, `κ = √2`. -/
noncomputable def mirrorDiag {i j : Fin 3} (hij : i ≠ j) :
    MirrorFrame (ChartMirror.diag i j hij) hij
      ((diagFrame hij).rescale (a := √2 / 2) (by positivity) (√2 / 2)) :=
  .ofDiag hij _ rfl rfl

theorem mirrorCoord_α {i j : Fin 3} (hij : i ≠ j) : (mirrorCoord hij).α = 0 := rfl

theorem mirrorDiag_α {i j : Fin 3} (hij : i ≠ j) : (mirrorDiag hij).α = -(π / 4) := rfl

/-! ## Qiu's family blocks -/

section Fam

variable {i j : Fin 3} {c : ChartMirror 3} {hij : i ≠ j} {Fr : ShiftFrame c.real}
  {B₀ : Type*} {ι : Type*}

/-- The slab shift of a block of rational scale. -/
theorem MirrorFrame.realVec_shift (M : MirrorFrame c hij Fr) {h : ℝ} {t : ℚ} (ht : M.κ * h = t) :
    realVec ((4 * t) • M.w) = (4 * (M.κ * h)) • M.E.e := by
  rw [← M.w_eq, ht]; funext k; simp [realVec]

/-- **Qiu's family blocks with the sign `s` are `IsQiuBlock`.** -/
theorem isQiuBlock_qiuFamData (M : MirrorFrame c hij Fr) (S : SideData 3) (s : ℤˣ) {h : ℝ}
    (hh : 0 < M.κ * h) (hh4 : M.κ * h ≤ 1 / 4) (base₀ : B₀ → SuppBase 3) (Pr : ι → QiuProfile 3)
    (v : ι → Fin 3 → ℚ) (hv : ∀ a, realVec (v a) = (4 * (Pr a).h) • M.E.e) {a : ι}
    (ha : Pr a = S.profile hh hh4) :
    IsQiuBlock M S s h ((qiuFamData base₀ Pr (fun _ => M.E) v hv a).signed s) where
  pos := hh
  le := hh4
  tests b n := by rw [← ha]; cases b <;> rfl
  shift := by
    change realVec (v a) = _
    rw [hv a, ha]; rfl

end Fam

end StatMech.Ising.Scaling.Law.TwoSep
