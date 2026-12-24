/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepKernelRegular
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepRep

/-!
# Regularity of the Two-Block Pairing Kernel

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:two`: "Separation holds uniformly for the independent offsets in these compact
supports. Fourier inversion in the first two variables thus converges absolutely and uniformly,
including on the diagonal." These are the inputs `hS`, `hSs`, `hw`, `hbound` of
`blockFn_eq_integral_of_edgeData`.

* `contDiff_integral_mul`: `q ↦ ∫ f(X) H(q, X) dX` is `C^n` for `f` continuous with compact support
  and `H` jointly `C^n`;
* `smoothKer`: a weight in the offsets times the density integrated along a smooth family of
  configurations against a fixed test;
* `exists_regular_smoothKer`: such a kernel agrees, wherever the planar density lives, with a
  jointly continuous one whose torus coefficients are `≤ C · quadWeight n` uniformly in the block
  positions;
* `pairKer_eq_smoothKer`: the pairing kernel of `LawTwoSepRep` is a `smoothKer`: when the outer
  tests are translates of fixed profiles, a change of variables moves the offsets into the density.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Law.TwoSep

open MeasureTheory Filter Topology Set Metric
open StatMech.Ising.Scaling.Transfer StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.SepDensity StatMech.Ising.Scaling.Law.SepBlock
open StatMech.Ising.Scaling.TorusFourierDecay StatMech.Ising.Scaling.TorusInversion
open scoped Real

variable {d : ℕ}

/-! ## Smooth dependence of an integral on parameters -/

/-- `q ↦ ∫ f(X) H(q, X) dX` is `C^n` for `f` continuous with compact support and `H` jointly
`C^n`. -/
theorem contDiff_integral_mul {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G]
    [BorelSpace G] {μ : Measure G} [IsLocallyFiniteMeasure μ] {n : ℕ∞} {f : G → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) {H : P × G → ℝ} (hH : ContDiff ℝ n H) :
    ContDiff ℝ n fun q => ∫ X, f X * H (q, X) ∂μ := by
  have := FiniteDimensional.proper_real G
  obtain ⟨b, hb, -, hbs, hb1⟩ := exists_contDiff_support_eq_eq_one_iff (n := n)
    (isOpen_thickening (δ := 1) (E := tsupport f)) (isClosed_tsupport f)
    (self_subset_thickening one_pos _)
  have hbc : HasCompactSupport b := by
    refine (IsCompact.cthickening hfc.isCompact (r := 1)).of_isClosed_subset
      (isClosed_tsupport b) ?_
    rw [tsupport, hbs]; exact closure_thickening_subset_cthickening 1 _
  have hg : ContDiff ℝ n fun p : P × G => b (-p.2) * H (p.1, -p.2) :=
    (hb.comp contDiff_snd.neg).mul (hH.comp (contDiff_fst.prodMk contDiff_snd.neg))
  have h := contDiffOn_convolution_right_with_param_comp (μ := μ) (f := f)
    (ContinuousLinearMap.lsmul ℝ ℝ) (s := univ) (v := fun _ : P => (0 : G))
    (g := fun q w => b (-w) * H (q, -w)) contDiffOn_const isOpen_univ hbc.isCompact.neg
    (fun q w _ hw => by
      have : b (-w) = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (by simpa using h)
      simp [this]) hf.locallyIntegrable hg.contDiffOn
  rw [contDiffOn_univ] at h
  convert h using 2 with q
  rw [convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [zero_sub, neg_neg, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  by_cases hX : f X = 0
  · simp [hX]
  · rw [(hb1 X).1 (subset_tsupport f hX), one_mul]

/-! ## Kernels that are smooth in the offsets and the block positions -/

section SmoothKer

variable {k : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- A weight in the offsets `x'` times the density integrated against a fixed test along the
configurations `T ((y, x'), X)`. -/
noncomputable def smoothKer (μ : Measure G) (wt : (Fin 4 → ℝ) → ℂ) (Φ : G → ℝ)
    (S : (Fin k → Fin d → ℝ) → ℝ)
    (T : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × G → Fin k → Fin d → ℝ) (x' y : Fin 4 → ℝ) : ℂ :=
  wt x' * ((∫ X, Φ X * S (T ((y, x'), X)) ∂μ : ℝ) : ℂ)

/-- **Regularity of a smooth kernel**: if the weight is `C⁸` and supported in `[-c, c]⁴`, `c < 2`,
the density is `C⁸` on separated configurations, the configurations depend on all variables in a
`C⁸` way and stay in `sepBox δ R` where the weight, the planar density `ρ` and the test are
nonzero, then on the support of `ρ` the kernel agrees with a jointly continuous kernel supported in
`[-c, c]⁴` in the offsets, whose torus coefficients are `≤ C · quadWeight n` uniformly in `y`. -/
theorem exists_regular_smoothKer (μ : Measure G) [IsLocallyFiniteMeasure μ]
    {wt : (Fin 4 → ℝ) → ℂ} (hwt : ContDiff ℝ 8 wt) {c : ℝ} (hc : c < 2)
    (hwts : Function.support wt ⊆ cBox 4 c) {Φ : G → ℝ} (hΦ : Continuous Φ)
    (hΦc : HasCompactSupport Φ) {S : (Fin k → Fin d → ℝ) → ℝ}
    (hS : ContDiffOn ℝ 8 S (sepSet d k))
    {T : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × G → Fin k → Fin d → ℝ} (hT : ContDiff ℝ 8 T)
    {ρ : (Fin 4 → ℝ) → ℂ} (hρs : Function.support ρ ⊆ cBox 4 c) {δ R : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x' y X, wt x' ≠ 0 → ρ y ≠ 0 → Φ X ≠ 0 → T ((y, x'), X) ∈ sepBox d k δ R) :
    ∃ S' : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ,
      (∀ x' y, ρ y ≠ 0 → S' x' y = smoothKer μ wt Φ S T x' y) ∧
      Continuous (Function.uncurry S') ∧
      (∀ y, Function.support (fun x' => S' x' y) ⊆ cBox 4 c) ∧
      ∃ C : ℝ, ∀ y n, ‖torusCoeff (fun x' => S' x' y) n‖ ≤ C * quadWeight n := by
  obtain ⟨ψ, hψ, hψc, hψs, hψ1⟩ := exists_bump_sepBox (d := d) k hδ R
  have hSψ : ContDiff ℝ 8 fun x => ψ x * S x := contDiff_mul_of_tsupport hS hψ hψs
  have hcpt : IsCompact (cBox 4 c) := isCompact_Icc
  obtain ⟨β, hβ, -, hβs, hβ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 8)
    (isOpen_thickening (δ := 1) (E := cBox 4 c)) hcpt.isClosed (self_subset_thickening one_pos _)
  have hβc : HasCompactSupport β := by
    refine (hcpt.cthickening (r := 1)).of_isClosed_subset (isClosed_tsupport β) ?_
    rw [tsupport, hβs]; exact closure_thickening_subset_cthickening 1 _
  have hI : ContDiff ℝ 8 fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
      ∫ X, Φ X * (ψ (T (q, X)) * S (T (q, X))) ∂μ :=
    contDiff_integral_mul (n := 8) (H := fun p => ψ (T p) * S (T p)) hΦ hΦc (hSψ.comp hT)
  set Gc : (Fin 4 → ℝ) × (Fin 4 → ℝ) → ℂ := fun q => (β q.1 : ℂ) * (wt q.2 *
    ((∫ X, Φ X * (ψ (T (q, X)) * S (T (q, X))) ∂μ : ℝ) : ℂ)) with hGc
  have hGd : ContDiff ℝ 8 Gc := (Complex.ofRealCLM.contDiff.comp (hβ.comp contDiff_fst)).mul
    ((hwt.comp contDiff_snd).mul (Complex.ofRealCLM.contDiff.comp hI))
  have hGcpt : HasCompactSupport Gc := by
    refine HasCompactSupport.intro (hβc.isCompact.prod hcpt) fun q hq => ?_
    by_cases h1 : β q.1 = 0
    · simp [hGc, h1]
    by_cases h2 : wt q.2 = 0
    · simp [hGc, h2]
    exact absurd ⟨subset_tsupport β h1, hwts h2⟩ hq
  have hbox : ∀ q, Gc q ≠ 0 → q.2 ∈ cBox 4 c := fun q hq => hwts fun h => hq (by simp [hGc, h])
  obtain ⟨C, hC⟩ := torusCoeff_bound_of_joint hGd hGcpt fun q hq =>
    Icc_subset_Icc (fun _ => by linarith) (fun _ => hc.le) (hbox q hq)
  refine ⟨fun x' y => Gc (y, x'), fun x' y hy => ?_, hGd.continuous.comp continuous_swap,
    fun y x' hx' => hbox _ hx', C, fun y n => (hC y).2 n⟩
  simp only [hGc, smoothKer]
  rw [(hβ1 y).1 (hρs hy), Complex.ofReal_one, one_mul]
  by_cases hx : wt x' = 0
  · simp [hx]
  congr 3
  funext X
  by_cases hX : Φ X = 0
  · simp [hX]
  · rw [hψ1 _ (hsep x' y X hx hy hX), one_mul]

end SmoothKer

/-! ## The pairing kernel -/

section PairKer

variable {k₁ k₂ : ℕ}

/-- The fixed test of the pairing kernel: the weight in the planar positions, the transverse
profiles read at position zero, and the base outer tests. -/
noncomputable def baseTest (Qm Qp : PosMap (Fin d → ℝ) (Fin 2 → ℝ)) (m : (Fin 4 → ℝ) → ℝ)
    (φm φp : (Fin d → ℝ) → ℝ) (G0m : Fin k₁ → (Fin d → ℝ) → ℝ) (G0p : Fin k₂ → (Fin d → ℝ) → ℝ)
    (X : Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) : ℝ :=
  m ((pairPos k₁ k₂ Qm Qp).pos X) * (φm (Qm.move (X (blkL k₁ k₂)) 0) *
    φp (Qp.move (X (blkR k₁ k₂)) 0) * ((∏ i, G0m i (X (outL i))) * ∏ i, G0p i (X (outR i))))

/-- The configurations of the pairing kernel: the outer points moved by the offsets, the block
points read at `y`, the left cluster reflected and the right one translated by `w x'`. -/
noncomputable def pairFamily (τ : (Fin d → ℝ) → Fin d → ℝ) (Qm Qp : PosMap (Fin d → ℝ) (Fin 2 → ℝ))
    (w am ap : (Fin 4 → ℝ) → Fin d → ℝ)
    (p : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ)) :
    Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ :=
  pairMap τ (w p.1.2) ((pairPos k₁ k₂ Qm Qp).move
    (p.2 + quad 0 (fun _ => am p.1.2) 0 (fun _ => ap p.1.2)) p.1.1)

theorem contDiff_quad {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞}
    {a b : P → Fin d → ℝ} (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) :
    ContDiff ℝ n fun p => (quad 0 (fun _ => a p) 0 (fun _ => b p) :
      Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) := by
  refine contDiff_pi.2 fun i => slot_cases (p := fun i => ContDiff ℝ n fun p =>
    (quad 0 (fun _ => a p) 0 (fun _ => b p) : Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) i)
    ?_ (fun i => ?_) ?_ (fun i => ?_) i
  · simpa using contDiff_const
  · simpa using ha
  · simpa using contDiff_const
  · simpa using hb

theorem contDiff_move {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Q : PosMap E P) {n : WithTop ℕ∞} : ContDiff ℝ n fun p : E × P => Q.move p.1 p.2 := by
  have h1 : ContDiff ℝ n Q.ℓ := (LinearMap.toContinuousLinearMap Q.ℓ).contDiff
  have h2 : ContDiff ℝ n Q.D := (LinearMap.toContinuousLinearMap Q.D).contDiff
  exact contDiff_fst.add (h2.comp (contDiff_snd.sub ((h1.comp contDiff_fst).add contDiff_const)))

theorem contDiff_of_additive {τ : (Fin d → ℝ) → Fin d → ℝ} (hτ : ∀ z z', τ (z + z') = τ z + τ z')
    (hτc : Continuous τ) {n : WithTop ℕ∞} : ContDiff ℝ n τ :=
  ((AddMonoidHom.mk' τ hτ).toRealLinearMap hτc).contDiff

theorem contDiff_pairFamily {τ : (Fin d → ℝ) → Fin d → ℝ}
    (hτ : ∀ z z', τ (z + z') = τ z + τ z') (hτc : Continuous τ)
    (Qm Qp : PosMap (Fin d → ℝ) (Fin 2 → ℝ)) {n : WithTop ℕ∞}
    {w am ap : (Fin 4 → ℝ) → Fin d → ℝ} (hw : ContDiff ℝ n w) (ham : ContDiff ℝ n am)
    (hap : ContDiff ℝ n ap) :
    ContDiff ℝ n (pairFamily (k₁ := k₁) (k₂ := k₂) τ Qm Qp w am ap) := by
  have hx : ContDiff ℝ n fun p : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ×
      (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) => p.1.2 := contDiff_snd.comp contDiff_fst
  have hy : ContDiff ℝ n fun p : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ×
      (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) => p.1.1 := contDiff_fst.comp contDiff_fst
  have hm := (contDiff_move (pairPos k₁ k₂ Qm Qp) (n := n)).comp
    ((contDiff_snd.add (contDiff_quad (ham.comp hx) (hap.comp hx))).prodMk hy)
  refine contDiff_pi.2 fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [pairFamily, pairMap, Fin.append_left]
    exact (contDiff_of_additive hτ hτc).comp ((contDiff_apply ℝ _ _).comp hm)
  · simp only [pairFamily, pairMap, Fin.append_right]
    exact ((contDiff_apply ℝ _ _).comp hm).add (hw.comp hx)

/-- **The configuration kernel with moved outer tests is the density along `pairFamily` against
the fixed `baseTest`**: the change of variables that moves the offsets into the density. -/
theorem sepConf_eq_integral (S : (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) → ℝ)
    (τ : (Fin d → ℝ) → Fin d → ℝ) (Qm Qp : PosMap (Fin d → ℝ) (Fin 2 → ℝ))
    (m : (Fin 4 → ℝ) → ℝ) {φm φp : (Fin d → ℝ) → ℝ} {Gm G0m : Fin k₁ → (Fin d → ℝ) → ℝ}
    {Gp G0p : Fin k₂ → (Fin d → ℝ) → ℝ} (w am ap : (Fin 4 → ℝ) → Fin d → ℝ) {x' : Fin 4 → ℝ}
    (hGm : ∀ i z, Gm i z = G0m i (z - am x')) (hGp : ∀ i z, Gp i z = G0p i (z - ap x'))
    (hφm : ∀ z y, φm (Qm.move z y) = φm (Qm.move z 0))
    (hφp : ∀ z y, φp (Qp.move z y) = φp (Qp.move z 0)) (y : Fin 4 → ℝ) :
    sepConf S τ Qm Qp m φm φp Gm Gp (w x') y =
      ((∫ X, baseTest Qm Qp m φm φp G0m G0p X * S (pairFamily τ Qm Qp w am ap ((y, x'), X)) : ℝ)
        : ℂ) := by
  set V : Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ :=
    quad 0 (fun _ => am x') 0 (fun _ => ap x') with hV
  rw [sepConf, ← integral_add_right_eq_self _ V, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have hVL : (X + V) (blkL k₁ k₂) = X (blkL k₁ k₂) := by simp [hV]
  have hVR : (X + V) (blkR k₁ k₂) = X (blkR k₁ k₂) := by simp [hV]
  have hpos : (pairPos k₁ k₂ Qm Qp).pos (X + V) = (pairPos k₁ k₂ Qm Qp).pos X :=
    half_ext (by rw [fstHalf_pos, fstHalf_pos, hVL]) (by rw [sndHalf_pos, sndHalf_pos, hVR])
  have h1 : ∀ i, Gm i ((X + V) (outL i)) = G0m i (X (outL i)) := fun i => by
    rw [hGm]; simp [hV]
  have h2 : ∀ i, Gp i ((X + V) (outR i)) = G0p i (X (outR i)) := fun i => by
    rw [hGp]; simp [hV]
  simp only [hpos, confFn, move_blkL, move_blkR, move_outL, move_outR, hVL, hVR, h1, h2,
    hφm _ (fstHalf y), hφp _ (sndHalf y), baseTest, pairFamily, ← hV]
  push_cast
  ring

theorem continuous_baseTest (Qm Qp : PosMap (Fin d → ℝ) (Fin 2 → ℝ)) {m : (Fin 4 → ℝ) → ℝ}
    (hm : Continuous m) {φm φp : (Fin d → ℝ) → ℝ} (hφm : Continuous φm) (hφp : Continuous φp)
    {G0m : Fin k₁ → (Fin d → ℝ) → ℝ} {G0p : Fin k₂ → (Fin d → ℝ) → ℝ}
    (hGm : ∀ i, Continuous (G0m i)) (hGp : ∀ i, Continuous (G0p i)) :
    Continuous (baseTest Qm Qp m φm φp G0m G0p) := by
  have h1 : Continuous fun z => Qm.move z 0 :=
    Qm.continuous_move.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous fun z => Qp.move z 0 :=
    Qp.continuous_move.comp (continuous_id.prodMk continuous_const)
  exact (hm.comp (pairPos k₁ k₂ Qm Qp).continuous_pos).mul
    (((hφm.comp (h1.comp (continuous_apply _))).mul (hφp.comp (h2.comp (continuous_apply _)))).mul
      ((continuous_finsetProd _ fun i _ => (hGm i).comp (continuous_apply _)).mul
        (continuous_finsetProd _ fun i _ => (hGp i).comp (continuous_apply _))))

/-- The fixed test has compact support: the planar weight bounds the block positions, and the
transverse profiles are bounded in the transverse directions. -/
theorem hasCompactSupport_baseTest (Qm Qp : PosMap (Fin d → ℝ) (Fin 2 → ℝ))
    {m : (Fin 4 → ℝ) → ℝ} (hm : HasCompactSupport m) {φm φp : (Fin d → ℝ) → ℝ} {r : ℝ}
    (hφm : ∀ z, φm (Qm.move z 0) ≠ 0 → ‖Qm.move z 0‖ ≤ r)
    (hφp : ∀ z, φp (Qp.move z 0) ≠ 0 → ‖Qp.move z 0‖ ≤ r)
    {G0m : Fin k₁ → (Fin d → ℝ) → ℝ} {G0p : Fin k₂ → (Fin d → ℝ) → ℝ}
    (hGm : ∀ i, HasCompactSupport (G0m i)) (hGp : ∀ i, HasCompactSupport (G0p i)) :
    HasCompactSupport (baseTest Qm Qp m φm φp G0m G0p) := by
  have hbd : ∀ Q : PosMap (Fin d → ℝ) (Fin 2 → ℝ), ∃ M, ∀ y : Fin 4 → ℝ, m y ≠ 0 →
      ‖Q.D (fstHalf y)‖ ≤ M ∧ ‖Q.D (sndHalf y)‖ ≤ M := fun Q => by
    have hD := Q.D.continuous_of_finiteDimensional
    have hf : Continuous fstHalf := continuous_pi fun i => continuous_apply _
    have hs : Continuous sndHalf := continuous_pi fun i => continuous_apply _
    obtain ⟨M₁, h1⟩ := hm.isCompact.exists_bound_of_continuousOn (hD.comp hf).continuousOn
    obtain ⟨M₂, h2⟩ := hm.isCompact.exists_bound_of_continuousOn (hD.comp hs).continuousOn
    exact ⟨max M₁ M₂, fun y hy => ⟨(h1 y (subset_tsupport m hy)).trans (le_max_left _ _),
      (h2 y (subset_tsupport m hy)).trans (le_max_right _ _)⟩⟩
  obtain ⟨M₁, hM₁⟩ := hbd Qm
  obtain ⟨M₂, hM₂⟩ := hbd Qp
  have hg : ∀ {k : ℕ} {G : Fin k → (Fin d → ℝ) → ℝ}, (∀ i, HasCompactSupport (G i)) →
      ∃ M, ∀ i z, G i z ≠ 0 → ‖z‖ ≤ M := fun {k G} hG => by
    choose M hM using fun i => (hG i).isCompact.isBounded.exists_norm_le
    refine ⟨∑ i, |M i|, fun i z hz => ((hM i z (subset_tsupport _ hz)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))⟩
  obtain ⟨M₃, hM₃⟩ := hg hGm
  obtain ⟨M₄, hM₄⟩ := hg hGp
  set M := |r| + |M₁| + |M₂| + |M₃| + |M₄| with hMd
  refine HasCompactSupport.intro (isCompact_closedBall 0 M) fun X hX => ?_
  by_contra h
  simp only [baseTest, mul_eq_zero, not_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    not_exists] at h
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := h
  have hL : X (blkL k₁ k₂) = Qm.move (X (blkL k₁ k₂)) 0 +
      Qm.D (fstHalf ((pairPos k₁ k₂ Qm Qp).pos X)) := by
    rw [fstHalf_pos, ← Qm.move_eq, Qm.move_pos]
  have hR : X (blkR k₁ k₂) = Qp.move (X (blkR k₁ k₂)) 0 +
      Qp.D (sndHalf ((pairPos k₁ k₂ Qm Qp).pos X)) := by
    rw [sndHalf_pos, ← Qp.move_eq, Qp.move_pos]
  have e0 := le_abs_self r
  have e1 := le_abs_self M₁
  have e2 := le_abs_self M₂
  have e3 := le_abs_self M₃
  have e4 := le_abs_self M₄
  have n0 := abs_nonneg r
  have n1 := abs_nonneg M₁
  have n2 := abs_nonneg M₂
  have n3 := abs_nonneg M₃
  have n4 := abs_nonneg M₄
  refine hX (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 ?_))
  refine slot_cases (p := fun i => ‖X i‖ ≤ M) ?_ (fun i => ?_) ?_ (fun i => ?_)
  · rw [hL]
    linarith [norm_add_le (Qm.move (X (blkL k₁ k₂)) 0)
      (Qm.D (fstHalf ((pairPos k₁ k₂ Qm Qp).pos X))), hφm _ h1, (hM₁ _ h0).1]
  · linarith [hM₃ i _ (h3 i)]
  · rw [hR]
    linarith [norm_add_le (Qp.move (X (blkR k₁ k₂)) 0)
      (Qp.D (sndHalf ((pairPos k₁ k₂ Qm Qp).pos X))), hφp _ h2, (hM₂ _ h0).2]
  · linarith [hM₄ i _ (h4 i)]

section Edge

variable [MomentScales d]

variable {T : TestFamily d} [hd' : Fact (2 < d)] {c : ChartMirror d}
  {F : FamilyReflection T c.real} {χm χp : ℝ × ℝ → ℝ}
  {gm gp : ℤ × ℤ → ℝ × ℝ → LawSlab.halfV (T := T) (posIdx T c.real) hd'.out}

/-- **The pairing kernel is a `smoothKer`** where its free cut-off is one: the cut-offs and the
scalar form the weight, the offsets move into the density. -/
theorem pairKer_eq_smoothKer (S : (Fin ((1 + k₁) + (1 + k₂)) → Fin d → ℝ) → ℝ)
    (Em : EdgeTests (T := T) (c := c) χm gm k₁) (Ep : EdgeTests (T := T) (c := c) χp gp k₂)
    (m : (Fin 4 → ℝ) → ℝ) {ϑ : (Fin 4 → ℝ) → ℝ} (κ : (Fin 4 → ℝ) → ℂ)
    (w am ap : (Fin 4 → ℝ) → Fin d → ℝ) {G0m : Fin k₁ → (Fin d → ℝ) → ℝ}
    {G0p : Fin k₂ → (Fin d → ℝ) → ℝ}
    (hGm : ∀ x', χm (offL x') ≠ 0 → ∀ i z, Em.G (offL x') i z = G0m i (z - am x'))
    (hGp : ∀ x', χp (offR x') ≠ 0 → ∀ i z, Ep.G (offR x') i z = G0p i (z - ap x'))
    (hφm : ∀ z y, Em.φ (Em.Q.move z y) = Em.φ (Em.Q.move z 0))
    (hφp : ∀ z y, Ep.φ (Ep.Q.move z y) = Ep.φ (Ep.Q.move z 0)) {y : Fin 4 → ℝ} (hy : ϑ y = 1)
    (x' : Fin 4 → ℝ) :
    pairKer S Em Ep m ϑ κ w x' y =
      smoothKer volume (fun x' => ((χm (offL x') * χp (offR x') : ℝ) : ℂ) * κ x')
        (baseTest Em.Q Ep.Q m Em.φ Ep.φ G0m G0p) S (pairFamily c.real.τ Em.Q Ep.Q w am ap)
        x' y := by
  rw [pairKer, smoothKer, hy, mul_one]
  by_cases hA : χm (offL x') = 0
  · simp [hA]
  by_cases hB : χp (offR x') = 0
  · simp [hB]
  rw [sepConf_eq_integral S c.real.τ Em.Q Ep.Q m w am ap (hGm x' hA) (hGp x' hB) hφm hφp]

end Edge

end PairKer

/-! ## One dyadic block from the pairing and the diagonal -/

section Block

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Θ : Ω → Ω}
  {hΘ : MeasurePreserving Θ μ μ} {V : Submodule ℂ (Lp ℂ 2 μ)}
  [Fact ((∀ x, ReflectionSemigroup.reflL2 Θ hΘ (ReflectionSemigroup.reflL2 Θ hΘ x) = x) ∧
    ReflectionSemigroup.IsRP (ReflectionSemigroup.reflL2 Θ hΘ) V)]
  {k : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

open TruncatedEvenLaw TruncatedEvenLawReal BlockCost KernelSum LawL4 in
/-- **One dyadic block for Qiu's kernel, from `hrep` and `hdiag` alone** on the analytic side:
`blockFn_eq_integral_of_edgeData` for `qiuKernelU` and a pairing kernel of the form `smoothKer`.
The regularity of the pairing kernel (`exists_regular_smoothKer`), the continuity, support and
coefficients of the operator kernel, and the size of the shift `h (y₃ - y₁)` are discharged. -/
theorem blockFn_eq_integral_of_smoothKer {Sm Sp : TruncBlocks Θ hΘ V} {χm χp : ℝ × ℝ → ℝ}
    {Wfm Wfp : ℝ × ℝ → ℂ → RS Θ hΘ V} {x : ℝ} (Hm : EdgeData Sm χm Wfm x)
    (Hp : EdgeData Sp χp Wfp x) {Wm Wp : ℤ × ℤ → ℂ → RS Θ hΘ V}
    (hWm : ∀ q, Wm q x = OddOrder.offsetCoeff χm Wfm q x)
    (hWp : ∀ q, Wp q x = OddOrder.offsetCoeff χp Wfp q x)
    (hsum_m : Summable fun q => ‖coeffE χm Hm.u q‖) (hsum_p : Summable fun q => ‖coeffE χp Hp.u q‖)
    (B : RS Θ hΘ V →L[ℂ] RS Θ hΘ V →L[ℂ] ℂ) {R : ℝ} (hR : 0 < R)
    {U : ℝ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V} {Φ : ℂ → RS Θ hΘ V →L[ℂ] RS Θ hΘ V}
    (hΦ : DifferentiableOn ℂ Φ {w | 0 < w.re}) {CΦ : ℝ} (hΦb : ∀ w : ℂ, 0 < w.re → ‖Φ w‖ ≤ CΦ)
    {l : ℕ} {χ : (Fin 4 → ℝ) → ℂ} {η : ℝ → ℂ} (hχ : ContDiff ℝ l χ) (hη : ContDiff ℝ l η)
    {Mχ Mη : ℝ} (hMχ : ∀ i ≤ l, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ Mχ)
    (hMη : ∀ i ≤ l, ∀ t, ‖iteratedFDeriv ℝ i η t‖ ≤ Mη)
    {c : ℝ} (hc : c < 2) (hcm : Hm.c ≤ c) (hcp : Hp.c ≤ c)
    (hχs : Function.support χ ⊆ cBox 4 c) (hηsupp : tsupport η ⊆ Icc (1 / 2) 2)
    {σ m b a₀ h : ℝ} (hb : 0 < b) (ha₀ : a₀ < π / 2) (hx : x ∈ Icc b a₀) (hh : 0 ≤ h)
    (hhx : 32 * h ≤ Real.sin b * Real.cos a₀ * R)
    (hsum : ∀ v ∈ Icc (R / 4) (3 * R), Summable fun y : Idx =>
      term B (constEdge (edgeLim Sm Wm x)) (constEdge (edgeLim Sp Wp x))
        (TruncatedEvenLawJ.qiuKernelU Φ χ η σ m h R U) y x v)
    {ρ : (Fin 4 → ℝ) → ℂ} (hρ : Continuous ρ) (hρs : Function.support ρ ⊆ cBox 4 c)
    (hρ1 : ∫ y, ρ y = 1)
    (ν : Measure G) [IsLocallyFiniteMeasure ν] {wt : ℝ → (Fin 4 → ℝ) → ℂ}
    (hwt : ∀ v ∈ Icc (R / 4) (3 * R), ContDiff ℝ 8 (wt v))
    (hwts : ∀ v ∈ Icc (R / 4) (3 * R), Function.support (wt v) ⊆ cBox 4 c)
    {Ψ : G → ℝ} (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ)
    {S : (Fin k → Fin d → ℝ) → ℝ} (hS : ContDiffOn ℝ 8 S (sepSet d k))
    {T : ℝ → ((Fin 4 → ℝ) × (Fin 4 → ℝ)) × G → Fin k → Fin d → ℝ}
    (hT : ∀ v ∈ Icc (R / 4) (3 * R), ContDiff ℝ 8 (T v))
    (hsep : ∀ v ∈ Icc (R / 4) (3 * R), ∃ δ > 0, ∃ r : ℝ, ∀ x' y X, wt v x' ≠ 0 → ρ y ≠ 0 →
      Ψ X ≠ 0 → T v ((y, x'), X) ∈ sepBox d k δ r)
    (hrep : ∀ v ∈ Icc (R / 4) (3 * R), ∀ a b x', pairFn B (U v) (edgeFn Sm χm Wfm x)
      (edgeFn Sp χp Wfp x) (KernelWiring.qiuKernelFn Φ χ η σ m h R x v) a b x' =
        ∫ y, (ρ y * torusChar (-(Fin.append a b)) y) • smoothKer ν (wt v) Ψ S (T v) x' y)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hφs : Function.support φ ⊆ Icc (R / 2) (2 * R))
    (hdiag : ∀ v ∈ Icc (R / 4) (3 * R), ∀ y, ρ y ≠ 0 →
      smoothKer ν (wt v) Ψ S (T v) y y = φ (v + KernelDerivative.corrU h y)) :
    blockFn B (constEdge (edgeLim Sm Wm x)) (constEdge (edgeLim Sp Wp x))
      (TruncatedEvenLawJ.qiuKernelU Φ χ η σ m h R U) R x = ∫ u, φ u := by
  have hreg : ∀ v ∈ Icc (R / 4) (3 * R), ∃ S' : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℂ,
      (∀ x' y, ρ y ≠ 0 → S' x' y = smoothKer ν (wt v) Ψ S (T v) x' y) ∧
      Continuous (Function.uncurry S') ∧
      (∀ y, Function.support (fun x' => S' x' y) ⊆ cBox 4 c) ∧
      ∃ C : ℝ, ∀ y n, ‖torusCoeff (fun x' => S' x' y) n‖ ≤ C * quadWeight n := fun v hv => by
    obtain ⟨δ, hδ, r, h⟩ := hsep v hv
    exact exists_regular_smoothKer ν (hwt v hv) hc (hwts v hv) hΨ hΨc hS (hT v hv) hρs hδ h
  choose! S' hS'e hS'c hS's C hC using hreg
  have hχbox : tsupport χ ⊆ torusBox 4 := (closure_minimal hχs isClosed_Icc).trans
    (Icc_subset_Icc (fun _ => by linarith) (fun _ => hc.le))
  have hK := fun v => KernelWiring.kernelDerivBound_qiu (m := m) (σ := σ) (v := v) Φ hΦ hΦb hχ hη
    hMχ hMη hχbox hηsupp hb ha₀ (z := (x : ℂ)) (by simpa using hx.1) (by simpa using hx.2)
    (Y0 := 0) (by simp) hR hh (by simpa using hhx)
  refine blockFn_eq_integral_of_edgeData Hm Hp hWm hWp hsum_m hsum_p B hR
    (U := U) (F := KernelWiring.qiuKernelFn Φ χ η σ m h R x)
    (fun v _ => (hK v).contDiff.continuous) hc hcm hcp (fun v _ y hy => hχs fun h0 => hy ?_)
    (fun v _ n => qiuKernelU_eq Φ χ η σ m h R U n x v) hsum hρ hρs hρ1 hS'c hS's
    (w := fun v n => C v * quadWeight n) (fun v _ => summable_quadWeight.mul_left _) hC
    (fun v hv a b x' => ?_) (KernelDerivative.corrU h).continuous (fun y hy => ?_) hφ hφs
    (fun v hv y hy => (hS'e v hv y y hy).trans (hdiag v hv y hy))
  · simp [KernelWiring.qiuKernelFn, KernelDerivative.kernelFn, KernelDerivative.cutoff, h0]
  · rw [hrep v hv]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    by_cases hy : ρ y = 0
    · simp [hy]
    · rw [hS'e v hv x' y hy]
  · have hyb := hρs hy
    have h3 := abs_le.2 ⟨hyb.1 3, hyb.2 3⟩
    have h1 := abs_le.2 ⟨hyb.1 1, hyb.2 1⟩
    rw [KernelDerivative.corrU_apply, abs_mul, abs_of_nonneg hh]
    have h4 : |y 3 - y 1| ≤ 4 := (abs_sub _ _).trans (by linarith)
    have h5 : h * |y 3 - y 1| ≤ h * 4 := mul_le_mul_of_nonneg_left h4 hh
    have hca : 0 ≤ Real.cos a₀ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, hx.1.trans hx.2], ha₀.le⟩
    have h6 : Real.sin b * Real.cos a₀ ≤ 1 := by
      nlinarith [Real.sin_le_one b, Real.cos_le_one a₀]
    have h7 : Real.sin b * Real.cos a₀ * R ≤ 1 * R := mul_le_mul_of_nonneg_right h6 hR.le
    linarith

end Block

end StatMech.Ising.Scaling.Law.TwoSep
