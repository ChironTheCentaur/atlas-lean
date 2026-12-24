/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepCutoff
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepDensityHolds
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawOffsetDerivs

/-!
# The data `hdata` of eq. `(one)` at one height and one real angle

`eq_one_qiuAt` (`LawQiuTower`) asks, at every height `k` and real angle, for half-space vectors
`A p`, `C' q` with the values of the strip vectors, `L⁴` bounds with Fourier weights, and
`SepBlockIdentity`. `sepBlockIdentity_of_sep` (`LawSepStation`) gives the identity from a long list
of inputs. This file supplies every one of them for Qiu's tower:

* `exists_supportedIn`, `exists_iterD_bound`: supports and derivative bounds of smooth compactly
  supported tests;
* `qiuSupp_mid`: the middle tests live in `h ≤ L ≤ 3h`;
* `exists_offRep_bound`: the coefficients `A p` with their `L⁴` bound `≤ Cm' fourierWeight p`
  (`offsetDerivs_offU`, `norm_coeffE_le`);
* `exists_hdata_point`: **the assembled data**: outer base tests `G0L` (left group, reflected into
  the positive half space) and `G0R` (right group), smooth, compactly supported, admissible on the
  offset box (`OffsetBox`), pairwise separated; strip vectors equal to the model offset vector
  `offW` where the cutoff `pχ` does not vanish; and the value of `Q` as the planar integral of the
  separated kernel. No bound uniform in the height is asked or claimed for `Cm'`, `C₁'`
  (`eq_one_qiuAt` does not need one).

Credit: Qiu, arXiv:2612.26587 (`sec:odd`, eq.(one)).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.SepBlock

open MeasureTheory Filter Topology Set UniformSpace
open StatMech.Ising StatMech.Ising.Scaling
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.Law.Polar StatMech.Ising.Scaling.LawSlab
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.RealAxisPairing StatMech.Ising.Scaling.OffsetDerivsMove
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.LatticeReflection
open scoped ENNReal ContDiff

variable {d : ℕ}

/-! ## Bounds of compactly supported tests -/

/-- A finite list of compactly supported tests lives in one box. -/
theorem exists_supportedIn {k : ℕ} {g : Fin k → (Fin d → ℝ) → ℝ}
    (hg : ∀ i, HasCompactSupport (g i)) : ∃ R : ℝ, 0 ≤ R ∧ ∀ i, SupportedIn R (g i) := by
  have h : ∀ i, ∃ R : ℝ, ∀ z ∈ tsupport (g i), ‖z‖ ≤ R := fun i => by
    obtain ⟨R, hR⟩ := (hg i).isCompact.isBounded.exists_norm_le
    exact ⟨R, hR⟩
  choose R hR using h
  refine ⟨∑ i, |R i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i z hz j => ?_⟩
  have h1 := norm_le_pi_norm z j
  rw [Real.norm_eq_abs] at h1
  exact h1.trans ((hR i z (subset_tsupport _ hz)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |R i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))

/-- A finite list of continuous compactly supported tests has a common bound. -/
theorem exists_abs_bound {k : ℕ} {g : Fin k → (Fin d → ℝ) → ℝ} (hc : ∀ i, Continuous (g i))
    (hg : ∀ i, HasCompactSupport (g i)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i z, |g i z| ≤ M := by
  have h : ∀ i, ∃ M : ℝ, ∀ z, ‖g i z‖ ≤ M := fun i =>
    (hg i).exists_bound_of_continuous (hc i)
  choose M hM using h
  refine ⟨∑ i, |M i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i z => ?_⟩
  exact (hM i z).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

/-- A common bound of the derivatives `D_b^q D_a^p` with `p, q ≤ 2`. -/
theorem exists_iterD_bound {k : ℕ} {g : Fin k → (Fin d → ℝ) → ℝ}
    (hG : ∀ i, ContDiff ℝ ∞ (g i)) (hg : ∀ i, HasCompactSupport (g i)) (a b : Fin d → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ≤ 2, ∀ q ≤ 2, ∀ i z, |iterD a b p q (g i) z| ≤ B := by
  have h : ∀ p q : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ i z, |iterD a b p q (g i) z| ≤ M := fun p q =>
    exists_abs_bound (fun i => (contDiff_iterD (hG i) a b p q).continuous)
      fun i => hasCompactSupport_iterD (hg i) a b p q
  choose M hM0 hM using h
  refine ⟨∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3, M p q,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hM0 _ _, fun p hp q hq i z => ?_⟩
  refine (hM p q i z).trans ?_
  refine (Finset.single_le_sum (f := fun q => M p q) (fun _ _ => hM0 _ _)
    (Finset.mem_range.2 (by omega : q < 3))).trans ?_
  exact Finset.single_le_sum (f := fun p => ∑ q ∈ Finset.range 3, M p q)
    (fun _ _ => Finset.sum_nonneg fun _ _ => hM0 _ _) (Finset.mem_range.2 (by omega : p < 3))

/-- The derivatives of order `≤ 2` of the cutoff bump are bounded. -/
theorem exists_bumpDerivs_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ i ≤ 2, ∀ x, |bumpDerivs i x| ≤ K := by
  have hcs : HasCompactSupport (bump1 : ℝ → ℝ) := bump1.hasCompactSupport
  have h : ∀ i : ℕ, ∃ M : ℝ, ∀ x, i ≤ 2 → ‖bumpDerivs i x‖ ≤ M := fun i => by
    by_cases hi : i ≤ 2
    · obtain ⟨M, hM⟩ := (hcs.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
        ((contDiff_bump1 i).continuous_iteratedFDeriv le_rfl)
      exact ⟨M, fun x _ => by
        rw [bumpDerivs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hM x⟩
    · exact ⟨0, fun _ h => absurd h hi⟩
  choose M hM using h
  refine ⟨∑ i ∈ Finset.range 3, |M i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun i hi x => ?_⟩
  exact (hM i x hi).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |M i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega : i < 3))))

theorem _root_.StatMech.Ising.Scaling.SepDensity.SepProdTest.mono' {k : ℕ} {δ δ' : ℝ}
    {t : Fin k → (Fin d → ℝ) → ℝ} (ht : SepProdTest δ' t) (h : δ ≤ δ') : SepProdTest δ t :=
  ⟨ht.1, fun i i' hii y y' hy hy' => h.trans (ht.2 i i' hii y y' hy hy')⟩

/-! ## The middle tests -/

/-- **Qiu's shifted tests live in `h ≤ L ≤ 3h`** (sharper than the slab `(0, 4h)`). -/
theorem qiuSupp_mid {c : ChartMirror d} (P : QiuProfile d) (E : QiuNormal c) {re : Bool}
    {n : ℤ × ℤ} {z : Fin d → ℝ} (hz : qiuShifted P E re n z ≠ 0) :
    P.h ≤ c.real.L z ∧ c.real.L z ≤ 3 * P.h := by
  have h := abs_L_lt_of_qiuAmp_ne c P (qiuShifted_ne P E hz)
  rw [c.L_sub, c.L_smul, E.L_e, mul_one] at h
  have := abs_lt.1 h
  constructor <;> linarith

/-- One continuous test is a separated list. -/
theorem sepProdTest_one {δ : ℝ} {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) :
    SepProdTest δ (fun _ : Fin 1 => g) :=
  ⟨fun _ => hg, fun i i' h => absurd (Subsingleton.elim i i') h⟩

variable [hd' : Fact (2 < d)] {T : TestFamily d} {c : ChartMirror d}

/-! ## The outer coefficients with their `L⁴` bound -/

/-- **The outer half-space vectors**: for a strip vector `W` equal to the model offset vector where
`pχ ≠ 0`, the offset coefficients are classes of half-space vectors, a.e. the `L⁴` coefficients of
`offU`, with `L⁴` norm `≤ M fourierWeight q` for some `M ≥ 0`. -/
theorem exists_offRep_bound [MomentScales d]
    {k : ℕ} {G0 : Fin k → (Fin d → ℝ) → ℝ} {e₀ a b : Fin d → ℝ}
    {R : Fin k → ℕ} (F : FamilyReflection T c.real) (hT : IsSuppDense T c.real)
    (hR : ∀ i, 1 ≤ R i) (hG : ∀ i, ContDiff ℝ ∞ (G0 i)) (hGc : ∀ i, HasCompactSupport (G0 i))
    (hB : OffsetBox c.real G0 e₀ a b R) {W : ℝ × ℝ → ℂ → lawE F} {z : ℂ}
    (hW : ∀ A, pχ A ≠ 0 → W A z = offW F hT hG hB A) :
    ∃ (Wq : ℤ × ℤ → OSVec (reflL2 (lawRefl F.θ) (measurePreserving_lawRefl hd'.out F))
        (halfV (T := T) (posIdx T c.real) hd'.out)) (M : ℝ), 0 ≤ M ∧
      (∀ q, (Wq q : lawE F) = offsetCoeff pχ W q z) ∧
      (∀ q, ((coeffE pχ (offU (hd := hd'.out) hT hR hG hB) q : Lp ℂ 4 (isingLaw T hd'.out :
          Measure (ℕ → ℝ))) : (ℕ → ℝ) → ℂ) =ᵐ[(isingLaw T hd'.out : Measure (ℕ → ℝ))]
            (Wq q).vec) ∧
      ∀ q, eLpNorm ((Wq q).vec : (ℕ → ℝ) → ℂ) 4 (isingLaw T hd'.out : Measure (ℕ → ℝ)) ≤
        ENNReal.ofReal (M * fourierWeight q) := by
  choose Wq h1 h2 using fun q => exists_osvec_offRep F hT hR hG hGc hB continuous_pχ (W := W)
    (z := z) (fun A _ h => hW A h) q
  obtain ⟨K, hK0, hK⟩ := exists_bumpDerivs_bound
  obtain ⟨Bd, hB0, hBd⟩ := exists_iterD_bound hG hGc a b
  obtain ⟨D, hD⟩ := offsetDerivs_offU (hd := hd'.out) hT hR hG hGc hB cutoff1_bumpDerivs
    cutoff1_bumpDerivs hK0 hK hK hB0 hBd
  refine ⟨Wq, 4 * (16 * K ^ 2 * offN d R Bd), ?_, h1, h2, fun q => ?_⟩
  · have := offN_nonneg d R hB0; positivity
  · rw [← eLpNorm_congr_ae (h2 q), ← Lp.eNorm_def, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : pχ = fun A => bumpDerivs 0 A.1 * bumpDerivs 0 A.2 := pχ_eq_cutoff
    rw [e]
    exact norm_coeffE_le D hD q

/-! ## The assembled data -/

section Assemble

variable {B₀ : Type*} [Countable B₀]

/-- **`hdata` at one height**: the half-space vectors `A`, `C'` of the strip vectors `Wl`, `Wr` at
`z`, their `L⁴` bounds, and `SepBlockIdentity` for Qiu's block of height `k`. The left base tests
`G0L` are the left outer tests reflected by the chart mirror; `S` is the separated density. -/
theorem exists_hdata_point [MomentScales d]
    (base₀ : B₀ → SuppBase d) (P : ℕ → QiuProfile d) (E : QiuNormal c)
    (v : ℕ → Fin d → ℚ) (hv : ∀ k, realVec (v k) = (4 * (P k).h) • E.e) (k : ℕ)
    (hT : IsSuppDense (suppFamily (sumBase (qiuTowerBase base₀ P E))) c.real)
    -- the planar frame over the mirror, and the profile
    (Pf : PlanarFrame d) (hPL : ∀ z, Pf.L z = c.real.L z) (he : Pf.e = E.e)
    (hτe : c.real.τ Pf.e = -Pf.e) (hτu : c.real.τ Pf.u = Pf.u)
    (hY : ∀ z, (P k).Y z = Pf.Y z) (hρ : ∀ p, (P k).ρ p ≠ 0 → |p.1| < 1 ∧ |p.2| < 1)
    (hf : ∀ z, |Pf.L z| < 1 → |Pf.Y z| < 1 → (P k).f z = (P k).f (Pf.perp z))
    (hχ1 : ∀ p, (P k).ρ p ≠ 0 → pχ p = 1)
    -- the outer base tests
    {k₁ k₃ : ℕ} {G0L : Fin k₁ → (Fin d → ℝ) → ℝ} {G0R : Fin k₃ → (Fin d → ℝ) → ℝ}
    {RL : Fin k₁ → ℕ} {RR : Fin k₃ → ℕ} (hRL : ∀ i, 1 ≤ RL i) (hRR : ∀ i, 1 ≤ RR i)
    (hGL : ∀ i, ContDiff ℝ ∞ (G0L i)) (hGR : ∀ i, ContDiff ℝ ∞ (G0R i))
    (hGLc : ∀ i, HasCompactSupport (G0L i)) (hGRc : ∀ i, HasCompactSupport (G0R i))
    (hBL : OffsetBox c.real G0L ((2 * (P k).h) • Pf.e) (((P k).h * 1) • Pf.e)
      (-((P k).h • Pf.u)) RL)
    (hBR : OffsetBox c.real G0R ((2 * (P k).h) • Pf.e) (((P k).h * -1) • Pf.e)
      (-((P k).h • Pf.u)) RR)
    {δ' : ℝ} (hδ' : 0 < δ') (hsL : SepProdTest δ' fun i y => G0L i (c.real.τ y))
    (hsR : SepProdTest δ' G0R)
    -- the strip vectors
    {Wl Wr : ℝ × ℝ → ℂ → lawE (suppRefl (sumBase (qiuTowerBase base₀ P E)) c)} {z : ℂ}
    (hWl : ∀ A, pχ A ≠ 0 → Wl A z = offW _ hT hGL hBL A)
    (hWr : ∀ A, pχ A ≠ 0 → Wr A z = offW _ hT hGR hBR A)
    -- the separated density and the value of `Q`
    {S : (Fin (k₁ + (1 + k₃)) → Fin d → ℝ) → ℝ} (hS : IsSepDensity hd'.out _ S)
    (hSc : ContDiffOn ℝ 8 S (sepSet d _)) {Q : ℝ → ℂ} {α x : ℝ}
    (hQ : Q (α + x) = ∫ w, (((P k).ρ (Pf.L w, Pf.Y w) * (P k).f w : ℝ) : ℂ) *
      (sepKernel S (fun i y => G0L i (c.real.τ y)) G0R (fun _ => Pf.perp w) : ℂ)) :
    ∃ (A C' : ℤ × ℤ → OSVec (reflL2 (lawRefl (suppRefl (sumBase (qiuTowerBase base₀ P E)) c).θ)
          (measurePreserving_lawRefl hd'.out (suppRefl (sumBase (qiuTowerBase base₀ P E)) c)))
          (halfV (T := suppFamily (sumBase (qiuTowerBase base₀ P E)))
            (posIdx (suppFamily (sumBase (qiuTowerBase base₀ P E))) c.real) hd'.out))
      (Cm' C₁' : ℝ), 0 ≤ Cm' ∧ 0 ≤ C₁' ∧
      (∀ p, (A p : lawE (suppRefl (sumBase (qiuTowerBase base₀ P E)) c)) =
        offsetCoeff pχ Wl p z) ∧
      (∀ q, (C' q : lawE (suppRefl (sumBase (qiuTowerBase base₀ P E)) c)) =
        offsetCoeff pχ Wr q z) ∧
      (∀ p, eLpNorm ((A p).vec : (ℕ → ℝ) → ℂ) 4
        (isingLaw (suppFamily (sumBase (qiuTowerBase base₀ P E))) hd'.out :
          Measure (ℕ → ℝ)) ≤ ENNReal.ofReal (Cm' * fourierWeight p)) ∧
      (∀ q, eLpNorm ((C' q).vec : (ℕ → ℝ) → ℂ) 4
        (isingLaw (suppFamily (sumBase (qiuTowerBase base₀ P E))) hd'.out :
          Measure (ℕ → ℝ)) ≤ ENNReal.ofReal (C₁' * fourierWeight q)) ∧
      SepBlockIdentity (suppRefl (sumBase (qiuTowerBase base₀ P E)) c) Q α x
        (qiuTowerData base₀ P E v hv k).toContBlocks A C' := by
  set F := suppRefl (sumBase (qiuTowerBase base₀ P E)) c with hF
  set D := qiuTowerData base₀ P E v hv k with hDdef
  have hh := (P k).h_pos
  have hh1 : (P k).h ≤ 1 := (P k).h_le.trans (by norm_num)
  obtain ⟨A, Cm', hCm, hA, hAe, hA4⟩ := exists_offRep_bound F hT hRL hGL hGLc hBL hWl
  obtain ⟨C', C₁', hC₁, hC, hCe, hC4⟩ := exists_offRep_bound F hT hRR hGR hGRc hBR hWr
  refine ⟨A, C', Cm', C₁', hCm, hC₁, hA, hC, hA4, hC4, ?_⟩
  -- bounds of the outer tests
  have hτc : Continuous c.real.τ := c.real.cont
  set G0m : Fin k₁ → (Fin d → ℝ) → ℝ := fun i y => G0L i (c.real.τ y) with hG0m
  have hG0mc : ∀ i, Continuous (G0m i) := fun i => (hGL i).continuous.comp hτc
  have hG0ms : ∀ i, HasCompactSupport (G0m i) := fun i => by
    let φ : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) := ⟨⟨c.real.τ, c.real.τ, c.tau_tau, c.tau_tau⟩, hτc, hτc⟩
    exact (hGLc i).comp_homeomorph φ
  have hG0pc : ∀ i, Continuous (G0R i) := fun i => (hGR i).continuous
  obtain ⟨ML, -, hML⟩ := exists_abs_bound (fun i => (hGL i).continuous) hGLc
  obtain ⟨MR, -, hMR⟩ := exists_abs_bound hG0pc hGRc
  obtain ⟨RmL, hRmL0, hRmL⟩ := exists_supportedIn hG0ms
  obtain ⟨RmR, hRmR0, hRmR⟩ := exists_supportedIn hGRc
  set sh : ℝ := (P k).h * ((2 + 1) * ‖Pf.e‖ + 1 * ‖Pf.u‖) with hsh
  have hsh0 : 0 ≤ sh := by positivity
  set Rt : ℝ := RmL + RmR + sh + (((P k).A + 1 : ℕ) : ℝ) with hRt
  have hAn : (0 : ℝ) ≤ (((P k).A + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hRt0 : 0 ≤ Rt := by positivity
  -- the separation
  set δ : ℝ := min (3 / 4 * (P k).h) δ' with hδdef
  have hδ : 0 < δ := lt_min (by positivity) hδ'
  have hgap : (P k).h * 1 + 2 * δ ≤ 5 / 2 * (P k).h := gap_pχ (min_le_left _ _)
  have hLK : ∀ w, |Pf.L w| ≤ 2 * ‖w‖ := fun w => by rw [hPL]; exact abs_chartL_le c w
  have hχb : ∀ {A : ℝ × ℝ}, pχ A ≠ 0 → |A.1| ≤ 1 ∧ |A.2| ≤ 1 := fun h =>
    ⟨(pχ_supp h).1.le, (pχ_supp h).2.le⟩
  have hsep : ∀ re n (A' A'' : ℝ × ℝ), pχ A' ≠ 0 → pχ A'' ≠ 0 → SepProdTest δ
      (offsetTests (fun a i y => G0m i (y - blockShift Pf (P k).h a))
        (fun _ : Fin 1 => qiuShifted (P k) E re n)
        (fun a i y => G0R i (y - blockShift Pf (P k).h a)) A' A'') := fun re n A' A'' h1 h2 =>
    sepProdTest_offsetTests Pf (K := 2) (cχ := 1) (by norm_num) hLK hh.le hδ.le
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (hsL.mono' (min_le_right _ _))
      (hsR.mono' (min_le_right _ _)) (sepProdTest_one (continuous_qiuShifted (P k) E re n))
      (fun _ y hy => by rw [hPL]; exact qiuSupp_mid (P k) E hy)
      (gap_left Pf (fun z => (hPL z).symm) hBL (L_tau_frame Pf c hPL) hgap)
      (gap_right Pf (fun z => (hPL z).symm) hBR hgap) (hχb h1).1 (hχb h2).1
  have hcm : ∀ A' : ℝ × ℝ, pχ A' ≠ 0 → ∀ i,
      SupportedIn Rt fun y => G0m i (y - blockShift Pf (P k).h A') := fun A' h i =>
    supportedIn_mono (supportedIn_blockShift Pf hh.le (hRmL i) (hχb h).1 (hχb h).2)
      (by linarith)
  have hcp : ∀ A' : ℝ × ℝ, pχ A' ≠ 0 → ∀ i,
      SupportedIn Rt fun y => G0R i (y - blockShift Pf (P k).h A') := fun A' h i =>
    supportedIn_mono (supportedIn_blockShift Pf hh.le (hRmR i) (hχb h).1 (hχb h).2)
      (by linarith)
  have hcb : ∀ (n : ℤ × ℤ) (i : Fin 1),
      SupportedIn Rt ((fun _ : Fin 1 => qiuShifted (P k) E true n) i) ∧
        SupportedIn Rt ((fun _ : Fin 1 => qiuShifted (P k) E false n) i) := fun n i =>
    ⟨supportedIn_mono (qiuTower_hcb P E k n i).1 (by linarith),
      supportedIn_mono (qiuTower_hcb P E k n i).2 (by linarith)⟩
  have hμ := fun n z => qiuMu E Pf (P k) hPL he hY n z
  have hχs : ∀ A, pχ A ≠ 0 → A ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun A h => pχ_box h
  have hv' : realVec (v k) = (4 * (P k).h) • Pf.e := by rw [hv k, he]
  obtain ⟨N, hN⟩ := exists_nat_ge ‖realVec (v k)‖
  refine sepBlockIdentity_of_sep F D.toContBlocks (σ := D.σB) (fun _ => rfl)
    (measurePreserving_suppσ hd'.out (sumBase (qiuTowerBase base₀ P E)) (trG D.v)) A C'
    hAe hCe D.gblk_ae Pf hh hh1 hρ hf continuous_pχ (cχ := 1) (by norm_num) hχs hχ1
    (offRep hT hRL hGL hGLc hBL hML continuous_pχ) (offRep hT hRR hGR hGRc hBR hMR continuous_pχ)
    (leftApprox Pf F hT hRL hGL hGLc hBL hML continuous_pχ (fun _ h => pχ_box32 h) hτe hτu)
    (rightApprox Pf hT hRR hGR hGRc hBR hMR continuous_pχ (fun _ h => pχ_box32 h) (v k) hv' hN)
    (G0m := G0m) (G0p := G0R) (fun _ _ _ => rfl) (fun _ _ _ => rfl) D.gblk_eq
    (D.abre ((P k).A + 1) fun _ => le_rfl) (D.abim ((P k).A + 1) fun _ => le_rfl)
    hRL (fun _ => by omega) (fun i => le_add_right (hRR i)) hμ
    (integrable_blockAmp E Pf (P k) hPL he hY) hS hδ hRt0 (hsep true) (hsep false) hcm hcp hcb
    (Bt := max ML MR) (fun _ _ i y => (hML i _).trans (le_max_left _ _))
    (fun _ _ i y => (hMR i _).trans (le_max_right _ _))
    (fun i => continuous_translate Pf (P k).h (hG0mc i))
    (fun i => continuous_translate Pf (P k).h (hG0pc i)) ?_ hQ
  exact outerKernelRegular_of_blockShift Pf (P k).h (contDiff_pχ 8) (by norm_num) hχs hSc hδ hRt0
    hG0mc hG0pc (fun _ _ _ => rfl) (fun _ _ _ => rfl) (hsep true) (hsep false) hcm hcp hcb hμ

end Assemble

end StatMech.Ising.Scaling.Law.SepBlock
