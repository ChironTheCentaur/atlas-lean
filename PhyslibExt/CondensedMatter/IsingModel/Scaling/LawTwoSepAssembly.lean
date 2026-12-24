/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepGeom
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepInputs
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepUniformHolds

/-!
# `TwoSepIdentity` for Qiu's Blocks from the Edge Tests (rung TS3, assembly)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`, eq. `(contraction)` and `(qg)` at a real angle, in dimension three.

* `blockFn_qiu_eq_qgProfile`: one dyadic block of the two-block sum is
  `∫ η₀(u/R) b_x(u) Q_{u / sin x}(α + x) du`;
* `twoSepIdentity_evenQ_qiu`: **`TwoSepIdentity` for `Q = Q_g`**. The pairing representation, the
  regularity of the pairing kernel, its diagonal value, the separation of the clusters, the density
  bounds and the dyadic resummation are discharged. The inputs left are the edge data of the two
  sides (`EdgeData`, `EdgeTests`, `IsQiuSide`) and the summability of the four-index sum;
* `ShiftFrame.rescale`, `planeRot_e_coordFrame`, `planeRot_e_diagFrame`: the frame condition holds
  at the coordinate mirror (`α = 0`) and, with unit vectors, at the diagonal mirror (`α = -π/4`);
* `summable_term_of_isQiuPair`: that summability, from the cost inputs of `eq_two_law`.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

-- `MomentScales 3` is a parameter (which scales); a global instance would fix one choice
set_option linter.concreteInstances false

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Set Function Filter Topology
open StatMech.Ising.Scaling.Transfer hiding coordFrame
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.LawSlab StatMech.Ising.Scaling.LawPairing
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.LawL4
open StatMech.Ising.Scaling.TruncatedEvenLaw StatMech.Ising.Scaling.TruncatedEvenLawReal
open StatMech.Ising.Scaling.OddOrder StatMech.Ising.Scaling.Law.Polar
open StatMech.Ising.Scaling.KernelDerivative StatMech.Ising.Scaling.KernelWiring
open StatMech.Ising.Scaling.BlockCost StatMech.Ising.Scaling.KernelSum
open StatMech.Ising.Scaling.Law.SepBlock StatMech.Ising.Scaling.AngularInduction
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.TorusInversion
open scoped Real

/-! ## The kernel scalar and the gap -/

/-- A smooth function with compact support has bounded derivatives. -/
theorem exists_bound_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {l : ℕ} (hf : ContDiff ℝ l f)
    (hc : HasCompactSupport f) : ∃ M : ℝ, ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ M := by
  have hb : ∀ i : ℕ, ∃ M : ℝ, i ≤ l → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ M := fun i => by
    by_cases hi : i ≤ l
    · obtain ⟨M, hM⟩ := (hc.iteratedFDeriv i).exists_bound_of_continuous
        (hf.continuous_iteratedFDeriv (by exact_mod_cast hi))
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose M hM using hb
  refine ⟨∑ i ∈ Finset.range (l + 1), |M i|, fun i hi x => ((hM i hi x).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega)))⟩

/-- The scalar of Qiu's kernel is smooth. -/
theorem contDiff_kerScal {l : ℕ} {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ)
    (hη : ContDiff ℝ l η) (hχbox : tsupport χ ⊆ torusBox 4) (hηs : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m b a₀ x h R : ℝ} (hb : 0 < b) (ha₀ : a₀ < π / 2) (hx : x ∈ Icc b a₀) (hR : 0 < R)
    (hh : 0 ≤ h) (hhx : 32 * h ≤ Real.sin b * Real.cos a₀ * R) (v : ℝ) :
    ContDiff ℝ l (kerScal χ η σ m h R x v) := by
  obtain ⟨Mχ, hMχ⟩ := exists_bound_iteratedFDeriv hχ
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hχbox)
  obtain ⟨Mη, hMη⟩ := exists_bound_iteratedFDeriv hη
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hηs)
  have h1 := (kernelDerivBound_qiu (m := m) (σ := σ) (v := v) (fun _ => (1 : ℂ))
    (differentiableOn_const _) (CΦ := 1) (by simp) hχ hη hMχ hMη hχbox hηs hb ha₀ (z := (x : ℂ))
    (by simpa using hx.1) (by simpa using hx.2) (Y0 := 0) (by simp) hR hh
    (by simpa using hhx)).contDiff
  have e : qiuKernelFn (fun _ => (1 : ℂ)) χ η σ m h R (x : ℂ) v = kerScal χ η σ m h R x v := by
    funext x'
    rw [qiuKernelFn_real, smul_eq_mul, mul_one]
  rwa [e] at h1

/-- Where the dyadic cut-off lives, `u ∈ [R/2, 2R]`. -/
theorem u_mem_of_dyadicBumpC {R u : ℝ} (hR : 0 < R) (h : dyadicBumpC (u / R) ≠ 0) :
    R / 2 ≤ u ∧ u ≤ 2 * R := by
  have h1 := tsupport_dyadicBumpC_subset (subset_tsupport _ h)
  have h2 := h1.1
  have h3 := h1.2
  rw [le_div_iff₀ hR] at h2
  rw [div_le_iff₀ hR] at h3
  exact ⟨by linarith, h3⟩

/-- **The gap between the slabs is positive** on the support of the cut-offs. -/
theorem gap_pos {b a₀ x h R v : ℝ} (hb : 0 < b) (ha₀ : a₀ < π / 2) (hx : x ∈ Icc b a₀) (hR : 0 < R)
    (hh : 0 ≤ h) (hhx : 32 * h ≤ Real.sin b * Real.cos a₀ * R) {x' : Fin 4 → ℝ}
    (hx' : ∀ i, |x' i| ≤ 2) (hu : R / 2 ≤ v + corrU h x') : 0 < gap h x v x' := by
  have hπ := Real.pi_pos
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hca : 0 < Real.cos a₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, hx.2], ha₀⟩
  have hc : Real.cos a₀ ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith) hx.2
  have h1 : Real.cos a₀ ≤ Real.cos x / Real.sin x := by
    rw [le_div_iff₀ hs]
    nlinarith [Real.sin_le_one x]
  have h2 : R / 2 * Real.cos a₀ ≤ (v + corrU h x') * (Real.cos x / Real.sin x) :=
    mul_le_mul hu h1 hca.le (by linarith)
  have h3 : Real.sin b * Real.cos a₀ * R ≤ Real.cos a₀ * R :=
    mul_le_mul_of_nonneg_right (by nlinarith [Real.sin_le_one b]) hR.le
  have h4 : x' 2 - x' 0 ≤ 4 := by linarith [abs_le.1 (hx' 2), abs_le.1 (hx' 0)]
  have h5 : h * (x' 2 - x' 0) ≤ h * 4 := mul_le_mul_of_nonneg_left h4 hh
  have h6 : 0 < Real.cos a₀ * R := mul_pos hca hR
  unfold gap
  nlinarith

section Shift

variable {d n : ℕ}
    [MomentScales d] {i j : Fin d} {T : TestFamily d} [hd' : Fact (2 < d)] {c : ChartMirror d}
  {χm χp : ℝ × ℝ → ℝ} {gm gp : ℤ × ℤ → ℝ × ℝ → LawSlab.halfV (T := T) (posIdx T c.real) hd'.out}
  {Em : EdgeTests (T := T) (c := c) χm gm n} {Ep : EdgeTests (T := T) (c := c) χp gp n}
  {hij : i ≠ j} {cfg : TwoConfig d n i j} {Fr : ShiftFrame c.real} {h θ : ℝ}

/-- **Qiu's change of variables** (eq. `(correction)`): the relative translation of the clusters at
offsets `x'` puts the centres of the outer groups at `(u cot x, u)`, `u = v + h (B_y - A_y)`. -/
theorem gapShift_relative
    (Hm : IsQiuSide Em (coordFrame hij) Fr.n Fr.m h c.real.τ cfg.ρ cfg.fm
      (rotTests i j cfg.gm.g θ))
    (Hp : IsQiuSide Ep (coordFrame hij) Fr.n Fr.m h id cfg.ρ cfg.fp (rotTests i j cfg.gp.g θ))
    (x v : ℝ) (x' : Fin 4 → ℝ) :
    gapShift Fr h x v x' + Ep.Q.D (sndHalf x') - c.real.τ (Em.Q.D (fstHalf x')) =
      ((v + corrU h x') * (Real.cos x / Real.sin x) - 4 * h) • Fr.n + (v + corrU h x') • Fr.m := by
  rw [Hm.D_eq, Hp.D_eq, c.tau_tau]
  change (gap h x v x' • Fr.n + v • Fr.m) + h • (x' 2 • Fr.n + x' 3 • Fr.m) -
    h • (x' 0 • Fr.n + x' 1 • Fr.m) = _
  rw [gap, corrU_apply]
  module

omit hd' [MomentScales d] in
/-- The relative translation in polar form, in a frame at angle `x` of the configuration. -/
theorem relative_eq_polar {P : PlanarFrame d} {x : ℝ} (hs : Real.sin x ≠ 0)
    (hframe : planeRot i j θ P.e = Real.cos x • Fr.n + Real.sin x • Fr.m) (u : ℝ) :
    (u * (Real.cos x / Real.sin x) - 4 * h) • Fr.n + u • Fr.m + (4 * h) • Fr.n =
      (u / Real.sin x) • planeRot i j θ P.e := by
  rw [hframe, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hs,
    show u / Real.sin x * Real.cos x = u * (Real.cos x / Real.sin x) by ring]
  module

end Shift

/-! ## Unit frames at the coordinate and diagonal mirrors -/

/-- The shift frame with rescaled normal and tangential directions. The identity of this file needs
the frame vectors `R_α e` and `R_{α + π/2} e` of length one (`hframe`); for the diagonal mirrors
they are rescalings of the integer vectors. -/
def _root_.StatMech.Ising.Scaling.Transfer.ShiftFrame.rescale {d : ℕ} {R : SiteReflection d}
    {ρ : RealReflection R}
    (F : ShiftFrame ρ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : ShiftFrame ρ where
  n := a • F.n
  m := b • F.m
  τsub := F.τsub
  τsmul := F.τsmul
  τinv := F.τinv
  τbox := F.τbox
  τn := by rw [F.τsmul, F.τn, smul_neg]
  τm := by rw [F.τsmul, F.τm]
  Ln z t ht hz := by rw [smul_smul]; exact F.Ln z _ (mul_nonneg ht ha) hz
  Lm z y := by rw [smul_smul]; exact F.Lm z _

/-- **The frame condition at the coordinate mirror**, `α = 0`: `R_x e_i = cos x e_i + sin x e_j`. -/
theorem planeRot_e_coordFrame {d : ℕ} {i j : Fin d} (hij : i ≠ j) (x : ℝ) :
    planeRot i j (0 + x) (coordFrame hij).e =
      Real.cos x • (Transfer.coordFrame hij).n + Real.sin x • (Transfer.coordFrame hij).m := by
  funext k
  change planeRot i j (0 + x) (Pi.single i 1) k =
    (Real.cos x • (Pi.single i 1 : Fin d → ℝ) + Real.sin x • (Pi.single j 1 : Fin d → ℝ)) k
  rcases eq_or_ne k i with rfl | hki
  · simp [planeRot_i, hij, hij.symm]
  · rcases eq_or_ne k j with rfl | hkj
    · simp [planeRot_j hij, hij.symm]
    · simp [planeRot_other hki hkj, hki, hkj]

/-- **The frame condition at the diagonal mirror**, `α = -π/4`:
`R_{x - π/4} e_i = cos x (e_i - e_j)/√2 + sin x (e_i + e_j)/√2`. -/
theorem planeRot_e_diagFrame {d : ℕ} {i j : Fin d} (hij : i ≠ j) (x : ℝ) :
    planeRot i j (-(π / 4) + x) (coordFrame hij).e =
      Real.cos x • ((diagFrame hij).rescale (a := √2 / 2) (by positivity) (√2 / 2)).n +
        Real.sin x • ((diagFrame hij).rescale (a := √2 / 2) (by positivity) (√2 / 2)).m := by
  funext k
  change planeRot i j (-(π / 4) + x) (Pi.single i 1) k =
    (Real.cos x • ((√2 / 2) • (Pi.single i 1 - Pi.single j 1 : Fin d → ℝ)) +
      Real.sin x • ((√2 / 2) • (Pi.single i 1 + Pi.single j 1 : Fin d → ℝ))) k
  rcases eq_or_ne k i with rfl | hki
  · simp [planeRot_i, hij, hij.symm, Real.cos_add]
    ring
  · rcases eq_or_ne k j with rfl | hkj
    · simp [planeRot_j hij, hij.symm, Real.sin_add]
      ring
    · simp [planeRot_other hki hkj, hki, hkj]

/-- The coordinate mirror fixes the axis points (`hτP`). -/
theorem coordReal_perp {d : ℕ} {i j : Fin d} (hij : i ≠ j) (z : Fin d → ℝ) :
    (coordReal i).τ ((coordFrame hij).perp z) = (coordFrame hij).perp z := by
  funext k
  change (if k = i then -1 else 1) * (coordFrame hij).perp z k = _
  split_ifs with h
  · rw [h, perp_apply_i hij, mul_zero]
  · rw [one_mul]

/-- The diagonal mirror fixes the axis points (`hτP`). -/
theorem diagReal_perp {d : ℕ} {i j : Fin d} (hij : i ≠ j) (z : Fin d → ℝ) :
    (diagReal hij).τ ((coordFrame hij).perp z) = (coordFrame hij).perp z := by
  funext k
  change (coordFrame hij).perp z (Equiv.swap i j k) = _
  rcases eq_or_ne k i with rfl | hki
  · rw [Equiv.swap_apply_left, perp_apply_i hij, perp_apply_j hij]
  · rcases eq_or_ne k j with rfl | hkj
    · rw [Equiv.swap_apply_right, perp_apply_i hij, perp_apply_j hij]
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-! ## One dyadic block -/

section Block

variable {n : ℕ} {i j : Fin 3} {B : Type*} [Countable B]
  {base : B → SuppBase 3} {c : ChartMirror 3}

/-- **The edge data of one dyadic block of Qiu's two-block sum at a real angle `x` are in Qiu's
position**: both sides are `IsQiuSide`, the coefficients `Wm`, `Wp` are the offset coefficients of
the moved outer vectors, the smooth cut-offs `χm`, `χp`, `χ` multiply to the Gaussian normalisation
where the planar density lives, and `h` is small against the separation `δ` of the configuration
and against the scale `R`. -/
structure IsQiuPair [MomentScales 3]
    (cfg : TwoConfig 3 n i j) (hij : i ≠ j) (Fr : ShiftFrame c.real)
    {Dm Dp : SlabBlockData base c} {χm χp : ℝ × ℝ → ℝ}
    {Wfm Wfp : ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)} {x : ℝ}
    (Hm : EdgeData Dm.toTruncBlocks χm Wfm x) (Hp : EdgeData Dp.toTruncBlocks χp Wfp x)
    (Em : EdgeTests (T := suppFamily (sumBase base)) (c := c) χm Hm.g n)
    (Ep : EdgeTests (T := suppFamily (sumBase base)) (c := c) χp Hp.g n)
    (Wm Wp : ℤ × ℤ → ℂ → lawRS (suppRefl (sumBase base) c)) (χ : (Fin 4 → ℝ) → ℂ)
    (C α σ δ b a₀ h R : ℝ) : Prop where
  sideL : IsQiuSide Em (coordFrame hij) Fr.n Fr.m h c.real.τ cfg.ρ cfg.fm
    (rotTests i j cfg.gm.g (α + x))
  sideR : IsQiuSide Ep (coordFrame hij) Fr.n Fr.m h id cfg.ρ cfg.fp (rotTests i j cfg.gp.g (α + x))
  coeffL : ∀ q, Wm q x = offsetCoeff χm Wfm q x
  coeffR : ∀ q, Wp q x = offsetCoeff χp Wfp q x
  summableL : Summable fun q => ‖coeffE χm Hm.u q‖
  summableR : Summable fun q => ‖coeffE χp Hp.u q‖
  χm_smooth : ContDiff ℝ 8 χm
  χp_smooth : ContDiff ℝ 8 χp
  χ_smooth : ContDiff ℝ 8 χ
  one_le_C : 1 ≤ C
  C_lt : C < 2
  hCm : Hm.c ≤ C
  hCp : Hp.c ≤ C
  χ_supp : Function.support χ ⊆ cBox 4 C
  χ_eq : ∀ y : Fin 4 → ℝ, pairAmp Em Ep y ≠ 0 →
    ((χm (offL y) * χp (offR y) : ℝ) : ℂ) * χ y = gaussNorm σ
  h_nonneg : 0 ≤ h
  h_le_δ : 16 * h * (‖Fr.n‖ + ‖Fr.m‖) ≤ δ
  h_le_R : 32 * h ≤ Real.sin b * Real.cos a₀ * R

/-- **One dyadic block of eq. `(two)` at a real angle** (Qiu, eq. `(contraction)`, dimension 3):
`∑_{a,b,p,q}` of the slab pairings, integrated over `v`, is `∫ η₀(u/R) b_x(u) Q_{u/sin x}(α+x) du`.
The configuration kernel of the pairing is regular because separated densities are smooth, and on
the diagonal it is `Q_r` by translation invariance. -/
theorem blockFn_qiu_eq_qgProfile [MomentScales 3]
    (hT : IsSuppDense (suppFamily (sumBase base)) c.real)
    {hij : i ≠ j} {cfg : TwoConfig 3 n i j} {Fr : ShiftFrame c.real}
    {S : (n : ℕ) → (Fin n → Fin 3 → ℝ) → ℝ} (hS : ∀ n, IsSepDensity (by norm_num : 2 < 3) n (S n))
    (hperp : Disjoint ((coordFrame hij).perp '' tsupport cfg.fm)
      ((coordFrame hij).perp '' tsupport cfg.fp))
    (hτP : ∀ z, c.real.τ ((coordFrame hij).perp z) = (coordFrame hij).perp z)
    {Dm Dp : SlabBlockData base c} {χm χp : ℝ × ℝ → ℝ}
    {Wfm Wfp : ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)} {x : ℝ}
    {Hm : EdgeData Dm.toTruncBlocks χm Wfm x} {Hp : EdgeData Dp.toTruncBlocks χp Wfp x}
    {Em : EdgeTests (T := suppFamily (sumBase base)) (c := c) χm Hm.g n}
    {Ep : EdgeTests (T := suppFamily (sumBase base)) (c := c) χp Hp.g n}
    {Wm Wp : ℤ × ℤ → ℂ → lawRS (suppRefl (sumBase base) c)}
    {χ : (Fin 4 → ℝ) → ℂ} {C α σ δ b a₀ h R : ℝ} (hσ : σ ≠ 0) (hδ : 0 < δ)
    (hr : ∀ r : ℝ, 0 ≤ r → ∀ a b, a ≠ b → ∀ p ∈ slotSet hij cfg (α + x) r a,
      ∀ q ∈ slotSet hij cfg (α + x) r b, δ ≤ dist p q)
    (hb : 0 < b) (ha₀ : a₀ < π / 2) (hx : x ∈ Icc b a₀) (hR : 0 < R)
    (hframe : planeRot i j (α + x) (coordFrame hij).e = Real.cos x • Fr.n + Real.sin x • Fr.m)
    (D : IsQiuPair cfg hij Fr Hm Hp Em Ep Wm Wp χ C α σ δ b a₀ h R)
    (hsum : ∀ v ∈ Icc (R / 4) (3 * R),
      Summable fun y : Idx => term (lawPairRS (suppRefl (sumBase base) c))
        (constEdge (edgeLim Dm.toTruncBlocks Wm x)) (constEdge (edgeLim Dp.toTruncBlocks Wp x))
        (TruncatedEvenLawJ.qiuKernelU (lawP (suppRefl (sumBase base) c) hT Fr) χ dyadicBumpC σ
          cfg.mean h R (lawU (suppRefl (sumBase base) c) hT Fr)) y x v) :
    blockFn (lawPairRS (suppRefl (sumBase base) c)) (constEdge (edgeLim Dm.toTruncBlocks Wm x))
      (constEdge (edgeLim Dp.toTruncBlocks Wp x))
      (TruncatedEvenLawJ.qiuKernelU (lawP (suppRefl (sumBase base) c) hT Fr) χ dyadicBumpC σ
        cfg.mean h R (lawU (suppRefl (sumBase base) c) hT Fr)) R x =
        ∫ u, (dyadicBump (u / R) : ℂ) * qgProfile hij S n cfg σ cfg.mean x (α + x) u := by
  obtain ⟨sL, sR, hWm, hWp, hsum_m, hsum_p, hχm, hχp, hχ, hC1, hC2, hCm, hCp, hχs, hχe, hh, hhδ,
    hhx⟩ := D
  have hπ := Real.pi_pos
  have hsin : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hgn : gaussNorm σ ≠ 0 := by
    unfold gaussNorm; have := sq_pos_of_ne_zero hσ; positivity
  have hS₁ := hS ((1 + n) + (1 + n))
  have hχbox : tsupport χ ⊆ torusBox 4 := (closure_minimal hχs isClosed_Icc).trans
    (Icc_subset_Icc (fun _ => by linarith) (fun _ => hC2.le))
  obtain ⟨Mχ, hMχ⟩ := exists_bound_iteratedFDeriv hχ
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hχbox)
  obtain ⟨Mη, hMη⟩ := exists_bound_iteratedFDeriv_dyadicBumpC 8
  have hη : ContDiff ℝ (8 : ℕ) dyadicBumpC := contDiff_dyadicBumpC (n := 8)
  -- the planar density of the two blocks
  set m₀ : (Fin 4 → ℝ) → ℝ := pairAmp Em Ep with hm₀
  have hm₀c : Continuous m₀ :=
    (sL.amp_cont.comp continuous_fstHalf).mul (sR.amp_cont.comp continuous_sndHalf)
  have hm₀1 : ∀ y, m₀ y ≠ 0 → ∀ i, |y i| ≤ 1 := fun y hy =>
    Fin.addCases (m := 2) (n := 2) (motive := fun i => |y i| ≤ 1)
      (sL.amp_supp _ (left_ne_zero_of_mul hy)) (sR.amp_supp _ (right_ne_zero_of_mul hy))
  have hm₀s : Function.support m₀ ⊆ cBox 4 C := fun y hy =>
    ⟨fun i => by linarith [(abs_le.1 (hm₀1 y hy i)).1], fun i => by
      linarith [(abs_le.1 (hm₀1 y hy i)).2]⟩
  have hm₀k : HasCompactSupport m₀ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hm₀s
  have hm₀i : Integrable m₀ := hm₀c.integrable_of_hasCompactSupport hm₀k
  have hm₀int : ∫ y, m₀ y = 1 := by
    have := integral_halves Em.amp Ep.amp
    rw [sL.amp_int, sR.amp_int, one_mul] at this
    exact this
  -- offsets in the cut-off
  have hoff : ∀ x' : Fin 4 → ℝ, χ x' ≠ 0 → ∀ i, |x' i| ≤ 2 := fun x' h0 i => by
    have := hχs h0
    exact abs_le.2 ⟨by linarith [this.1 i], by linarith [this.2 i]⟩
  -- the relative translation is Qiu's displacement
  have hrel : ∀ v x', gapShift Fr h x v x' + Ep.Q.D (sndHalf x') -
      c.real.τ (Em.Q.D (fstHalf x')) + (4 * h) • Fr.n =
        ((v + corrU h x') / Real.sin x) • planeRot i j (α + x) (coordFrame hij).e := fun v x' => by
    rw [gapShift_relative sL sR, relative_eq_polar hsin.ne' hframe]
  have hcut : ∀ v x', cutoff χ dyadicBumpC v h R x' ≠ 0 →
      (∀ i, |x' i| ≤ 2) ∧ R / 2 ≤ v + corrU h x' := fun v x' h0 =>
    ⟨hoff x' (left_ne_zero_of_mul h0), (u_mem_of_dyadicBumpC hR (right_ne_zero_of_mul h0)).1⟩
  have hsepv : ∀ v x', cutoff χ dyadicBumpC v h R x' ≠ 0 → ∀ a b, a ≠ b →
      ∀ p ∈ slotSet hij cfg (α + x) ((v + corrU h x') / Real.sin x) a,
      ∀ q ∈ slotSet hij cfg (α + x) ((v + corrU h x') / Real.sin x) b, δ ≤ dist p q :=
    fun v x' h0 => hr _ (div_nonneg (by linarith [(hcut v x' h0).2]) hsin.le)
  have hclus : ∀ v x', cutoff χ dyadicBumpC v h R x' ≠ 0 → χm (offL x') ≠ 0 → χp (offR x') ≠ 0 →
      ClusterSep Em Ep (gapShift Fr h x v x') x' := fun v x' h0 hA hB =>
    clusterSep_of_isQiuSide hτP sL sR hh hδ (hsepv v x' h0) hhδ (hcut v x' h0).1 hA hB (hrel v x')
  -- the base tests
  have hτh : ∀ {g : (Fin 3 → ℝ) → ℝ}, HasCompactSupport g →
      HasCompactSupport fun z => g (c.real.τ (z - (2 * h) • Fr.n)) := fun {g} hg => by
    refine HasCompactSupport.intro (K := (fun q => c.real.τ q + (2 * h) • Fr.n) '' tsupport g)
      (hg.isCompact.image (c.real.cont.add continuous_const)) fun z hz => ?_
    by_contra h0
    exact hz ⟨_, subset_tsupport _ h0, by simp only [c.tau_tau, sub_add_cancel]⟩
  set G0m : Fin n → (Fin 3 → ℝ) → ℝ := fun l z =>
    rotTests i j cfg.gm.g (α + x) l (c.real.τ (z - (2 * h) • Fr.n)) with hG0m
  set G0p : Fin n → (Fin 3 → ℝ) → ℝ := fun l z =>
    rotTests i j cfg.gp.g (α + x) l (z - (2 * h) • Fr.n) with hG0p
  have hG0mc : ∀ l, Continuous (G0m l) := fun l =>
    ((cfg.gm.cont l).comp (continuous_planeRot' _)).comp
      (c.real.cont.comp (continuous_id.sub continuous_const))
  have hG0pc : ∀ l, Continuous (G0p l) := fun l =>
    ((cfg.gp.cont l).comp (continuous_planeRot' _)).comp (continuous_id.sub continuous_const)
  have hG0mk : ∀ l, HasCompactSupport (G0m l) := fun l =>
    hτh (hasCompactSupport_comp_rot hij (cfg.gm.cpt l) _)
  have hG0pk : ∀ l, HasCompactSupport (G0p l) := fun l =>
    hasCompactSupport_comp_rot_sub hij (cfg.gp.cpt l) _ _
  obtain ⟨r₁, hr₁⟩ := (cfg.fm_cpt.isCompact.image (continuous_perp hij)).isBounded.exists_norm_le
  obtain ⟨r₂, hr₂⟩ := (cfg.fp_cpt.isCompact.image (continuous_perp hij)).isBounded.exists_norm_le
  set r₀ := max r₁ r₂ + ‖(2 * h) • Fr.n‖
  have hφmb : ∀ z, Em.φ (Em.Q.move z 0) ≠ 0 → ‖Em.Q.move z 0‖ ≤ r₀ := fun z hz => by
    obtain ⟨p, hp, h1⟩ := sL.perp_mem_of_φ hz
    rw [sL.perp_move] at h1
    rw [sL.move_zero, h1]
    exact (norm_add_le _ _).trans
      (add_le_add ((hr₁ _ (mem_image_of_mem _ hp)).trans (le_max_left _ _)) le_rfl)
  have hφpb : ∀ z, Ep.φ (Ep.Q.move z 0) ≠ 0 → ‖Ep.Q.move z 0‖ ≤ r₀ := fun z hz => by
    obtain ⟨p, hp, h1⟩ := sR.perp_mem_of_φ hz
    rw [sR.perp_move] at h1
    rw [sR.move_zero, h1]
    exact (norm_add_le _ _).trans
      (add_le_add ((hr₂ _ (mem_image_of_mem _ hp)).trans (le_max_right _ _)) le_rfl)
  set Ψ := baseTest Em.Q Ep.Q m₀ Em.φ Ep.φ G0m G0p with hΨ
  have hΨc : Continuous Ψ := continuous_baseTest _ _ hm₀c sL.φ_cont sR.φ_cont hG0mc hG0pc
  have hΨk : HasCompactSupport Ψ := hasCompactSupport_baseTest _ _ hm₀k hφmb hφpb hG0mk hG0pk
  set am : (Fin 4 → ℝ) → Fin 3 → ℝ := fun x' => Em.Q.D (fstHalf x') with ham
  set ap : (Fin 4 → ℝ) → Fin 3 → ℝ := fun x' => Ep.Q.D (sndHalf x') with hap
  have hfst : ContDiff ℝ 8 fstHalf := contDiff_pi.2 fun i=> by
    fin_cases i
    exacts [contDiff_apply ℝ (fun _ => ℝ) (0 : Fin 4), contDiff_apply ℝ (fun _ => ℝ) (1 : Fin 4)]
  have hsnd : ContDiff ℝ 8 sndHalf := contDiff_pi.2 fun i=> by
    fin_cases i
    exacts [contDiff_apply ℝ (fun _ => ℝ) (2 : Fin 4), contDiff_apply ℝ (fun _ => ℝ) (3 : Fin 4)]
  have hamc : ContDiff ℝ 8 am := (LinearMap.toContinuousLinearMap Em.Q.D).contDiff.comp hfst
  have hapc : ContDiff ℝ 8 ap := (LinearMap.toContinuousLinearMap Ep.Q.D).contDiff.comp hsnd
  have hshift : ∀ v, ContDiff ℝ 8 (gapShift Fr h x v) := fun v => by
    have h2 : ContDiff ℝ 8 fun x' : Fin 4 → ℝ => x' 2 := contDiff_apply ℝ (fun _ => ℝ) _
    have h0 : ContDiff ℝ 8 fun x' : Fin 4 → ℝ => x' 0 := contDiff_apply ℝ (fun _ => ℝ) _
    have hgap : ContDiff ℝ 8 (gap h x v) :=
      (((contDiff_const.add (corrU h).contDiff).mul contDiff_const).sub
        (contDiff_const.mul (h2.sub h0))).sub contDiff_const
    exact (hgap.smul contDiff_const).add contDiff_const
  have hoffL : ContDiff ℝ 8 offL :=
    (contDiff_apply ℝ (fun _ => ℝ) (0 : Fin 4)).prodMk (contDiff_apply ℝ (fun _ => ℝ) (1 : Fin 4))
  have hoffR : ContDiff ℝ 8 offR :=
    (contDiff_apply ℝ (fun _ => ℝ) (2 : Fin 4)).prodMk (contDiff_apply ℝ (fun _ => ℝ) (3 : Fin 4))
  set wt : ℝ → (Fin 4 → ℝ) → ℂ := fun v x' => ((χm (offL x') * χp (offR x') : ℝ) : ℂ) *
    kerScal χ dyadicBumpC σ cfg.mean h R x v x' with hwt
  have hwtc : ∀ v, ContDiff ℝ 8 (wt v) := fun v =>
    (Complex.ofRealCLM.contDiff.comp ((hχm.comp hoffL).mul (hχp.comp hoffR))).mul
      (contDiff_kerScal (l := 8) hχ hη hχbox tsupport_dyadicBumpC_subset hb ha₀ hx hR hh hhx v)
  have hwt0 : ∀ v x', wt v x' ≠ 0 → cutoff χ dyadicBumpC v h R x' ≠ 0 := fun v x' h0 =>
    left_ne_zero_of_mul (right_ne_zero_of_mul h0)
  -- the pairing kernel as a `smoothKer`
  have hGm : ∀ x', χm (offL x') ≠ 0 → ∀ i z, Em.G (offL x') i z = G0m i (z - am x') :=
    fun x' h0 l z => by
      rw [offL, sL.G_eq _ h0]
      simp only [hG0m, ham]
      rw [sub_right_comm]
  have hGp : ∀ x', χp (offR x') ≠ 0 → ∀ i z, Ep.G (offR x') i z = G0p i (z - ap x') :=
    fun x' h0 l z => by
      rw [offR, sR.G_eq _ h0]
      simp only [hG0p, hap, id]
      rw [sub_right_comm]
  have hker : ∀ v x' y, pairKer (S _) Em Ep m₀ (fun _ => 1)
      (kerScal χ dyadicBumpC σ cfg.mean h R x v) (gapShift Fr h x v) x' y =
        smoothKer volume (wt v) Ψ (S ((1 + n) + (1 + n)))
          (pairFamily c.real.τ Em.Q Ep.Q (gapShift Fr h x v) am ap) x' y := fun v x' y =>
    pairKer_eq_smoothKer _ Em Ep m₀ _ _ am ap hGm hGp sL.φ_move sR.φ_move rfl x'
  -- the Gaussian weight and the relative translation as functions of `u`
  set K : ℝ → ℂ := fun u => gaussNorm σ * (dyadicBumpC (u / R) *
    gaussLog ((2 * σ ^ 2)⁻¹) (Complex.log (Complex.sin x) + cfg.mean) (u : ℂ)) with hK
  refine blockFn_eq_integral_of_smoothKer Hm Hp hWm hWp hsum_m hsum_p _ hR
    (differentiableOn_lawP _ hT Fr) (fun w hw => norm_lawP_le _ hT Fr hw) (l := 8) hχ hη hMχ hMη hC2
    hCm hCp hχs tsupport_dyadicBumpC_subset hb ha₀ hx hh hhx hsum (ρ := fun y => (m₀ y : ℂ))
    (Complex.continuous_ofReal.comp hm₀c) (fun y hy => hm₀s (Complex.ofReal_ne_zero.1 hy)) ?_
    volume (fun v _ => hwtc v) (fun v _ x' h0 => hχs (left_ne_zero_of_mul (hwt0 v x' h0)))
    hΨc hΨk (contDiffOn_of_isSepDensity hS₁)
    (T := fun v => pairFamily c.real.τ Em.Q Ep.Q (gapShift Fr h x v) am ap)
    (fun v _ => contDiff_pairFamily (tau_add c) c.real.cont _ _ (hshift v) hamc hapc)
    (fun v _ => ?_) (fun v _ a b x' => ?_)
    (continuous_dyadicBump_mul_qgProfile hij S cfg σ cfg.mean hsin (α + x)
      ((continuousOn_evenQr hij (hS _).1 cfg hperp (α + x)).mono Ioi_subset_Ici_self) hR)
    (support_dyadicBump_mul_subset hR _) (fun v _ y hy => ?_)
  · rw [integral_complex_ofReal, hm₀int, Complex.ofReal_one]
  · -- uniform separation in a box
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := fun _ : Fin 4 => (-2 : ℝ)) (b := fun _ => 2)).prod
      (isCompact_Icc (a := fun _ : Fin 4 => (-2 : ℝ)) (b := fun _ => 2)) |>.prod
        hΨk.isCompact).exists_bound_of_continuousOn
      (contDiff_pairFamily (tau_add c) c.real.cont Em.Q Ep.Q (hshift v) hamc
        hapc).continuous.continuousOn
    refine ⟨δ / 2, half_pos hδ, M, fun x' y X h1 h2 h3 => ⟨fun a => ?_, ?_⟩⟩
    · have hx' := (hcut v x' (hwt0 v x' h1)).1
      have hy := hm₀1 y (Complex.ofReal_ne_zero.1 h2)
      refine (norm_le_pi_norm _ a).trans (hM ((y, x'), X) ⟨⟨⟨fun i => ?_, fun i => ?_⟩,
        ⟨fun i => ?_, fun i => ?_⟩⟩, subset_tsupport _ h3⟩)
      · linarith [(abs_le.1 (hy i)).1]
      · linarith [(abs_le.1 (hy i)).2]
      · exact (abs_le.1 (hx' i)).1
      · exact (abs_le.1 (hx' i)).2
    · have h0 := hwt0 v x' h1
      exact pairFamily_separated hτP sL sR hh (hsepv v x' h0) hhδ (hcut v x' h0).1
        (fun i => (hm₀1 y (Complex.ofReal_ne_zero.1 h2) i).trans one_le_two) (hrel v x') h3
  · -- the pairing representation
    rw [pairFn_qiu_eq_integral hT Fr Hm Hp Em Ep hS₁ hm₀i hm₀int (ϑ := fun _ => 1) (fun _ _ => rfl)
      χ dyadicBumpC σ cfg.mean h R v
      (fun h0 => gap_pos hb ha₀ hx hR hh hhx (hcut v x' h0).1 (hcut v x' h0).2) (hclus v x') a b]
    simp only [hker]
    rfl
  · -- the diagonal
    have hy0 : m₀ y ≠ 0 := Complex.ofReal_ne_zero.1 hy
    set u := v + corrU h y with hu
    have hχy := hχe y hy0
    have hχy0 : ((χm (offL y) * χp (offR y) : ℝ) : ℂ) * χ y ≠ 0 := by
      rw [hχy]; exact_mod_cast hgn
    have hAB : χm (offL y) * χp (offR y) ≠ 0 :=
      Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul hχy0)
    rw [← hker]
    by_cases hη0 : dyadicBumpC (u / R) = 0
    · have e1 : (dyadicBump (u / R) : ℂ) = 0 := hη0
      have e2 : kerScal χ dyadicBumpC σ cfg.mean h R x v y = 0 := by
        rw [kerScal, KernelDerivative.cutoff, ← hu, hη0, mul_zero, zero_mul]
      rw [e1, zero_mul, pairKer, e2, mul_zero, zero_mul]
    have hcy : KernelDerivative.cutoff χ dyadicBumpC v h R y ≠ 0 :=
      mul_ne_zero (right_ne_zero_of_mul hχy0) hη0
    have hKu : ((χm (offL y) * χp (offR y) : ℝ) : ℂ) *
        kerScal χ dyadicBumpC σ cfg.mean h R x v y = K u := by
      simp only [hK]
      rw [kerScal, KernelDerivative.cutoff, ← hu, ← hχy]; ring
    rw [pairKer_diag hS₁ Em Ep (fun _ _ => rfl) hy0
      (hclus v y hcy (left_ne_zero_of_mul hAB) (right_ne_zero_of_mul hAB))
      (hGm y (left_ne_zero_of_mul hAB)) (hGp y (right_ne_zero_of_mul hAB))
      (fun z => sL.φ_move z _) (fun z => sR.φ_move z _) hKu
      (w₀ := fun u => (u * (Real.cos x / Real.sin x) - 4 * h) • Fr.n + u • Fr.m)
      (gapShift_relative sL sR x v y)]
    have hu0 : 0 ≤ u / Real.sin x := div_nonneg (by linarith [(hcut v y hcy).2]) hsin.le
    rw [sepConf_zero_eq_evenQr hij hS₁ (hS _) cfg hperp hu0 c.tau_tau c.real.cont (tau_add c)
      (measurePreserving_tau c) hτP sL.move_zero sR.move_zero hm₀i hm₀int (θ := α + x)
      (fun z => ?_) (fun z => ?_) (fun l z => ?_) (fun l z => ?_) ?_]
    · simp only [hK, qgProfile, dyadicBumpC]; ring
    · rw [← relative_eq_polar (h := h) hsin.ne' hframe u, Fr.τsmul, Fr.τn]
      module
    · rw [sL.φ_eq]; simp only [fibreMass, PosMap.move_move]
    · rw [sR.φ_eq]; simp only [fibreMass, PosMap.move_move]
    · simp only [hG0m, add_sub_cancel_right]
    · simp only [hG0p, add_sub_cancel_right]

/-- **`TwoSepIdentity` for `Q = Q_g`** (Qiu, `sec:two`, dimension 3): there is a separation `δ > 0`
of the configuration such that at every real angle `x` of the chart the four-index sum of the slab
pairings over all dyadic blocks is `Q_g(α + x)`, for any edge data in Qiu's position with `h` small
against `δ` and the scale. -/
theorem twoSepIdentity_evenQ_qiu [MomentScales 3]
    (hT : IsSuppDense (suppFamily (sumBase base)) c.real)
    (hij : i ≠ j) (cfg : TwoConfig 3 n i j) (Fr : ShiftFrame c.real)
    {S : (n : ℕ) → (Fin n → Fin 3 → ℝ) → ℝ} (hS : ∀ n, IsSepDensity (by norm_num : 2 < 3) n (S n))
    (hperp : Disjoint ((coordFrame hij).perp '' tsupport cfg.fm)
      ((coordFrame hij).perp '' tsupport cfg.fp))
    (hτP : ∀ z, c.real.τ ((coordFrame hij).perp z) = (coordFrame hij).perp z)
    {σ : ℝ} (hvar : (cfg.var : ℝ) = σ ^ 2) :
    ∃ δ > 0, ∀ {α b a₀ x : ℝ}, 0 < b → a₀ < π / 2 → x ∈ Icc b a₀ →
      planeRot i j (α + x) (coordFrame hij).e = Real.cos x • Fr.n + Real.sin x • Fr.m →
      ∀ {Dm Dp : ℤ → SlabBlockData base c} {χm χp : ℤ → ℝ × ℝ → ℝ}
        {Wfm Wfp : ℤ → ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)}
        {Hm : ∀ k, EdgeData (Dm k).toTruncBlocks (χm k) (Wfm k) x}
        {Hp : ∀ k, EdgeData (Dp k).toTruncBlocks (χp k) (Wfp k) x}
        {Em : ∀ k, EdgeTests (T := suppFamily (sumBase base)) (c := c) (χm k) (Hm k).g n}
        {Ep : ∀ k, EdgeTests (T := suppFamily (sumBase base)) (c := c) (χp k) (Hp k).g n}
        {Wm Wp : ℤ → ℤ × ℤ → ℂ → lawRS (suppRefl (sumBase base) c)}
        {χ : ℤ → (Fin 4 → ℝ) → ℂ} {C h : ℤ → ℝ},
      (∀ k, IsQiuPair cfg hij Fr (Hm k) (Hp k) (Em k) (Ep k) (Wm k) (Wp k) (χ k) (C k) α σ δ b a₀
        (h k) (2 ^ k)) →
      (∀ k : ℤ, ∀ v ∈ Icc ((2 : ℝ) ^ k / 4) (3 * 2 ^ k),
        Summable fun y : Idx => term (lawPairRS (suppRefl (sumBase base) c))
          (constEdge (edgeLim (Dm k).toTruncBlocks (Wm k) x))
          (constEdge (edgeLim (Dp k).toTruncBlocks (Wp k) x))
          (TruncatedEvenLawJ.qiuKernelU (lawP (suppRefl (sumBase base) c) hT Fr) (χ k) dyadicBumpC σ
            cfg.mean (h k) (2 ^ k) (lawU (suppRefl (sumBase base) c) hT Fr)) y x v) →
      TwoSepIdentity (evenQ hij S n cfg) α x (lawPairRS (suppRefl (sumBase base) c))
        (fun k => (Dm k).toTruncBlocks) (fun k => (Dp k).toTruncBlocks) Wm Wp fun k =>
          TruncatedEvenLawJ.qiuKernelU (lawP (suppRefl (sumBase base) c) hT Fr) (χ k) dyadicBumpC σ
            cfg.mean (h k) (2 ^ k) (lawU (suppRefl (sumBase base) c) hT Fr) := by
  obtain ⟨δ, hδ, hr⟩ := exists_slotSet_sep hij cfg hperp
  refine ⟨δ, hδ, fun {α b a₀ x} hb ha₀ hx hframe {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} D hsum => ?_⟩
  have hσ : σ ≠ 0 := fun h0 => cfg.var_ne (NNReal.coe_eq_zero.1 (by rw [hvar, h0]; simp))
  exact twoSepIdentity_evenQ_of_blocks_sep hij (hS _).1 (SepUniform.sepUniformBound_holds S hS) cfg
    hperp hvar (lt_of_lt_of_le hb hx.1) (by linarith [hx.2, Real.pi_pos]) fun k =>
      blockFn_qiu_eq_qgProfile hT hS hperp hτP hσ hδ (hr _) hb ha₀ hx (by positivity) hframe
        (D k) (hsum k)

/-- **The summability input `hsum` of `twoSepIdentity_evenQ_qiu`** at one dyadic block, from the
hypotheses of `eq_two_law` at that scale: `lem:cost` for the two block families (`Polar`, `RealL4`,
`CoeffDecay`), blocks in `L⁴`, and `h` small against `R` at the height `Y₀`. The kernel data
(semigroup, tangential shift, cut-offs) are discharged. -/
theorem summable_term_of_isQiuPair [MomentScales 3]
    (hT : IsSuppDense (suppFamily (sumBase base)) c.real)
    {hij : i ≠ j} {cfg : TwoConfig 3 n i j} {Fr : ShiftFrame c.real}
    {Dm Dp : SlabBlockData base c} {χm χp : ℝ × ℝ → ℝ}
    {Wfm Wfp : ℝ × ℝ → ℂ → lawRS (suppRefl (sumBase base) c)} {x : ℝ}
    {Hm : EdgeData Dm.toTruncBlocks χm Wfm x} {Hp : EdgeData Dp.toTruncBlocks χp Wfp x}
    {Em : EdgeTests (T := suppFamily (sumBase base)) (c := c) χm Hm.g n}
    {Ep : EdgeTests (T := suppFamily (sumBase base)) (c := c) χp Hp.g n}
    {Wm Wp : ℤ × ℤ → ℂ → lawRS (suppRefl (sumBase base) c)}
    {χ : (Fin 4 → ℝ) → ℂ} {C α σ δ b a₀ h R : ℝ} (hσ : σ ≠ 0)
    (D : IsQiuPair cfg hij Fr Hm Hp Em Ep Wm Wp χ C α σ δ b a₀ h R)
    {μ' C₀ C₁ K₀ Y₀ Mm Mp : ℝ} {N : ℕ} (hμ : 1 ≤ μ') (hb0 : 0 < b) (ha₀π : a₀ < π / 2)
    (hb : -a₀ ≤ b) (ha₀' : a₀ ≤ π / (2 * μ')) (hC₁ : 0 ≤ C₁)
    (hK : 1 ≤ K₀ * Real.cos (μ' * a₀) * (1 - Real.exp (-(2 * μ')))) (hY₀2 : 2 ≤ Y₀)
    (hNK : K₀ * Real.exp (μ' * Y₀) ≤ N)
    (hWm : BlockInputs.CoeffDecay Wm (π / (2 * μ')) Y₀ C₀)
    (hWp : BlockInputs.CoeffDecay Wp (π / (2 * μ')) Y₀ C₀)
    (hWm4 : RealL4 Wm (π / (2 * μ')) C₁) (hWp4 : RealL4 Wp (π / (2 * μ')) C₁)
    (hMm : 0 < Mm) (hMp : 0 < Mp) (hpm : Dm.toTruncBlocks.Polar N Mm)
    (hpp : Dp.toTruncBlocks.Polar N Mp)
    (hm4 : ∀ m, MemLp (Dm.toTruncBlocks.B m) 4
      (isingLaw (suppFamily (sumBase base)) (by norm_num : 2 < 3) : Measure (ℕ → ℝ)))
    (hp4 : ∀ m, MemLp (Dp.toTruncBlocks.B m) 4
      (isingLaw (suppFamily (sumBase base)) (by norm_num : 2 < 3) : Measure (ℕ → ℝ)))
    (hR : 0 < R)
    (hhR : 32 * h ≤ Real.sin b * Real.cos a₀ * Real.exp (-(2 * (Y₀ - 1))) * R)
    (hx : x ∈ Ioo b a₀) {v : ℝ} (hv : v ∈ Icc (R / 4) (3 * R)) :
    Summable fun y : Idx => term (lawPairRS (suppRefl (sumBase base) c))
      (constEdge (edgeLim Dm.toTruncBlocks Wm x)) (constEdge (edgeLim Dp.toTruncBlocks Wp x))
      (TruncatedEvenLawJ.qiuKernelU (lawP (suppRefl (sumBase base) c) hT Fr) χ dyadicBumpC σ
        cfg.mean h R (lawU (suppRefl (sumBase base) c) hT Fr)) y x v := by
  have hχbox : tsupport χ ⊆ torusBox 4 := (closure_minimal D.χ_supp isClosed_Icc).trans
    (Icc_subset_Icc (fun _ => by linarith [D.C_lt]) (fun _ => D.C_lt.le))
  obtain ⟨Mχ, hMχ⟩ := exists_bound_iteratedFDeriv D.χ_smooth
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hχbox)
  obtain ⟨Mη, hMη⟩ := exists_bound_iteratedFDeriv_dyadicBumpC 8
  exact summable_term_edgeLim_qiuKernelU hμ hb0 ha₀π hb ha₀' hC₁ (by norm_num : 4 < 8) hK hY₀2 hNK
    (norm_lawPairRS_le _) hWm hWp hWm4 hWp4 hMm hMp hpm hpp hm4 hp4
    (differentiableOn_lawP _ hT Fr) (fun w hw => norm_lawP_le _ hT Fr hw) D.χ_smooth
    (contDiff_dyadicBumpC (n := 8)) hMχ hMη hχbox tsupport_dyadicBumpC_subset hσ hR D.h_nonneg hhR
    (norm_lawU_le _ hT Fr) (continuous_lawU_apply _ hT Fr) hx hv

end Block

end StatMech.Ising.Scaling.Law.TwoSep
