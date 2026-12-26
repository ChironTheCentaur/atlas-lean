/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.Chi3MaxwellPolar3D
public import MathlibExt.Analysis.Scattering.KerrMaxwellAssembly3D
public import MathlibExt.Analysis.Scattering.Chi3R4Export

/-!
# Theorem T from Lemma T₂ (χ⁽³⁾ line, rung R5)

The assembly of Theorem K (`KerrMaxwellAssembly3D.kerrStab_of_PK`) with the scalar symbol
replaced by the tensor one. For every Fourier mode `ξ` with `|ξ| < T`, the R4 export
(`Chi3R4.lemmaT2Stmt`) gives finitely many plane-wave configurations whose symbols control the
Fourier tensor of `χ − χ′` (`‖X‖_F ≤ K_T max_r |symT X|`); each symbol is a difference
`IT χ − IT χ′` of plane-wave four-linear forms (`IT_planeWave_real`), which R3's Lemma P bounds.
Parseval, entry by entry, then gives the rate.

* `chi3Stab_of_T2`: **`Chi3StabThmT` holds if `lemmaT2Stmt` does**, with
  `C = 9 √(1 + 36M²) (50π)⁴` and `T = log(1/δ)/(50π)`; `δ₀` exists but is not explicit.

The test field `E₀` is also a complex wave in R4's configurations, so `E₀` has the size `m` of
the other three and the high frequencies need `ε = e^{−10πT}` (Theorem K used `e^{−8πT}`).
`lemmaT2Stmt` is a hypothesis here; it is R4's theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped ComplexConjugate

namespace MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D

open MathlibExt.Analysis.Scattering.QuadGradForward3D
open MathlibExt.Analysis.Scattering.QuadGradStability3D
open MathlibExt.Analysis.Scattering.KerrMaxwellStability3D
open MathlibExt.Analysis.Scattering.Chi3MaxwellStability3D
open MathlibExt.Analysis.Scattering.Chi3R4

/-! ### Linearity and plane waves -/

/-- The difference tensor `χ − χ′`. -/
def tDiff (χ χ' : Tens4) : Tens4 := fun x i j s l => χ x i j s l - χ' x i j s l

lemma symTx_sub (χ χ' : Tens4) (x : R3) (Ea Eb Ec E0 : Fin 3 → ℂ) :
    symTx χ x Ea Eb Ec E0 - symTx χ' x Ea Eb Ec E0 = symTx (tDiff χ χ') x Ea Eb Ec E0 := by
  simp only [symTx, tDiff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => ?_
  push_cast; ring

lemma continuous_symTx {χ : Tens4} (hχ : ∀ i j s l, Continuous fun x => χ x i j s l)
    {Ea Eb Ec E0 : VF} (ha : Continuous Ea) (hb : Continuous Eb) (hc : Continuous Ec)
    (h0 : Continuous E0) :
    Continuous fun x => symTx χ x (Ea x) (Eb x) (Ec x) (E0 x) := by
  unfold symTx
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun l _ => ?_
  exact (((Complex.continuous_ofReal.comp (hχ i j s l)).mul ((continuous_apply i).comp h0)).mul
    ((((continuous_apply j).comp ha).mul ((continuous_apply l).comp hc)).add
      (((continuous_apply j).comp hc).mul ((continuous_apply l).comp ha)))).mul
    (continuous_star.comp ((continuous_apply s).comp hb))

lemma integrableOn_cubeQ_of_continuous {E : Type*} [NormedAddCommGroup E] {g : R3 → E}
    (hg : Continuous g) : IntegrableOn g cubeQ :=
  (hg.continuousOn.integrableOn_compact isCompact_cubeQc).mono_set cubeQ_subset_cubeQc

lemma IT_sub {χ χ' : Tens4} (hχ : ∀ i j s l, Continuous fun x => χ x i j s l)
    (hχ' : ∀ i j s l, Continuous fun x => χ' x i j s l)
    {Ea Eb Ec E0 : VF} (ha : Continuous Ea) (hb : Continuous Eb) (hc : Continuous Ec)
    (h0 : Continuous E0) :
    IT χ Ea Eb Ec E0 - IT χ' Ea Eb Ec E0 = IT (tDiff χ χ') Ea Eb Ec E0 := by
  rw [IT, IT, IT, ← integral_sub
    (integrableOn_cubeQ_of_continuous (continuous_symTx hχ ha hb hc h0))
    (integrableOn_cubeQ_of_continuous (continuous_symTx hχ' ha hb hc h0))]
  congr 1
  funext x
  exact symTx_sub χ χ' x _ _ _ _

lemma integral_sum4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R3 → E}
    (hf : ∀ i j s l, IntegrableOn (f i j s l) cubeQ) :
    ∫ x in cubeQ, ∑ i, ∑ j, ∑ s, ∑ l, f i j s l x =
      ∑ i, ∑ j, ∑ s, ∑ l, ∫ x in cubeQ, f i j s l x := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun l _ => hf i j s l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun s _ =>
    integrable_finsetSum _ fun l _ => hf i j s l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun l _ => hf i j s l]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun l _ => hf i j s l]

/-- The Fourier tensor `X_ijkl = ∫_Q d_ijkl e^{−iξ·x}` of a tensor field. -/
def fTens (d : Tens4) (ξ : R3) : CTens4 := fun i j s l =>
  ∫ x in cubeQ, (d x i j s l : ℂ) * Complex.exp (-(Complex.I * ∑ m, (ξ m : ℂ) * (x m : ℂ)))

/-- **(4.1) with a tensor**: at plane waves with real frequency `−ξ`, the four-linear form is
the R4 symbol of the Fourier tensor. -/
theorem IT_planeWave_real {d : Tens4} (hd : ∀ i j s l, Continuous fun x => d x i j s l)
    {ζa ζb ζc ζ0 pa pb pc p0 : Fin 3 → ℂ} {ξ : R3}
    (hf : ∀ i, freqK ζa ζb ζc ζ0 i = ((-ξ i : ℝ) : ℂ)) :
    IT d (planeWave ζa pa) (planeWave ζb pb) (planeWave ζc pc) (planeWave ζ0 p0) =
      symT (fTens d ξ) pa pb pc p0 := by
  set e : R3 → ℂ := fun x => Complex.exp (-(Complex.I * ∑ m, (ξ m : ℂ) * (x m : ℂ))) with hedef
  have hec : Continuous e := by rw [hedef]; fun_prop
  have he : ∀ x, Complex.exp (pwL ζa x) * star (Complex.exp (pwL ζb x)) *
      Complex.exp (pwL ζc x) * Complex.exp (pwL ζ0 x) = e x := by
    intro x
    rw [exp_prod_planeWave, hedef]
    congr 1
    simp only [pwL_apply, hf, Fin.sum_univ_three]
    push_cast
    ring
  have hpt : ∀ x, symTx d x (planeWave ζa pa x) (planeWave ζb pb x) (planeWave ζc pc x)
      (planeWave ζ0 p0 x) = ∑ i, ∑ j, ∑ s, ∑ l,
        (d x i j s l : ℂ) * e x * (p0 i * (pa j * pc l + pc j * pa l) * star (pb s)) := by
    intro x
    simp only [symTx, planeWave]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← he x]
    simp only [star_mul']
    ring
  rw [IT]
  simp only [hpt]
  rw [integral_sum4 (f := fun i j s l x =>
      (d x i j s l : ℂ) * e x * (p0 i * (pa j * pc l + pc j * pa l) * star (pb s)))
    fun i j s l => integrableOn_cubeQ_of_continuous
      (((Complex.continuous_ofReal.comp (hd i j s l)).mul hec).mul continuous_const)]
  simp only [symT, fTens, ← integral_mul_const]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  funext x
  rw [hedef]
  ring

lemma isSymJL_fTens {d : Tens4} (hd : ∀ x i j s l, d x i j s l = d x i l s j) (ξ : R3) :
    IsSymJL (fTens d ξ) := by
  intro i j s l
  change (∫ x in cubeQ, _) = ∫ x in cubeQ, _
  congr 1
  funext x
  rw [hd x i j s l]

lemma tSymm_tDiff {χ χ' : Tens4} (hχ : TSymm χ) (hχ' : TSymm χ') :
    ∀ x i j s l, tDiff χ χ' x i j s l = tDiff χ χ' x i l s j := fun x i j s l => by
  unfold tDiff
  rw [hχ x i j s l, hχ' x i j s l]

lemma norm_le_sqrt_frobSq (X : CTens4) (i j s l : Fin 3) : ‖X i j s l‖ ≤ √(frobSq X) := by
  apply Real.le_sqrt_of_sq_le
  unfold frobSq
  have h4 := Finset.single_le_sum (f := fun l => ‖X i j s l‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ l)
  have h3 := Finset.single_le_sum (f := fun s => ∑ l, ‖X i j s l‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ s)
  have h2 := Finset.single_le_sum (f := fun j => ∑ s, ∑ l, ‖X i j s l‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)
  have h1 := Finset.single_le_sum (f := fun i => ∑ j, ∑ s, ∑ l, ‖X i j s l‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

lemma KT_nonneg : 0 ≤ KT := by norm_num [KT]

/-! ### One Fourier coefficient of every entry -/

/-- Every Fourier coefficient below `T` of every entry of `χ − χ′`, through Lemma T₂ and a bound
`W` on `|IT χ − IT χ′|` for Maxwell fields of `C⁴` size `m`. -/
lemma norm_cf_diffT_le {a M k T m W : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hT2 : lemmaT2Stmt) {χ χ' : Tens4} (hχ : TClass a M χ) (hχ' : TClass a M χ')
    (hmW : Real.exp (π * (3 * (T + 3 * k))) * (1 + 3 * (T + 3 * k)) ^ 4 ≤ m)
    (hI : ∀ Ea Eb Ec E0 : VF, IsMaxData k Ea → IsMaxData k Eb → IsMaxData k Ec →
      IsMaxData k E0 → C4LeV Ea m → C4LeV Eb m → C4LeV Ec m → C4LeV E0 m →
      ‖IT χ Ea Eb Ec E0 - IT χ' Ea Eb Ec E0‖ ≤ W)
    (kk : Z3) (hkk : kn kk < T) (i j s l : Fin 3) :
    ‖cf (fun x => χ x i j s l - χ' x i j s l) kk‖ ≤ ((2 * π) ^ 3)⁻¹ * (KT * W) := by
  have hk0 := hk.le
  have hc : ∀ i j s l, Continuous fun x => χ x i j s l := continuous_of_tClass hχ
  have hc' : ∀ i j s l, Continuous fun x => χ' x i j s l := continuous_of_tClass hχ'
  have hdc : ∀ i j s l, Continuous fun x => tDiff χ χ' x i j s l := fun i j s l =>
    (hc i j s l).sub (hc' i j s l)
  obtain ⟨n, ζa, ζb, ζc, ζ0, pa, pb, pc, p0, hD, hf, hp, hz, hX⟩ := hT2 k hk (zR kk)
  set X := fTens (tDiff χ χ') (zR kk) with hXdef
  set t := QuadGradForward3D.eNorm (zR kk) + 2 * k with htdef
  have ht0 : 0 ≤ t := by
    have : 0 ≤ QuadGradForward3D.eNorm (zR kk) := Real.sqrt_nonneg _
    rw [htdef]; linarith
  have hr : QuadGradForward3D.eNorm (zR kk) ≤ T := by rw [eNorm_zR]; exact hkk.le
  have hsz : ∀ (ζ p : Fin 3 → ℂ), nsq p = 1 → nsq ζ ≤ t ^ 2 → C4LeV (planeWave ζ p) m := by
    intro ζ p hp1 hζ
    refine c4LeV_mono (c4LeV_planeWave_of ht0 hk0 hp1 (by nlinarith)) (le_trans ?_ hmW)
    have htk : t + k ≤ T + 3 * k := by rw [htdef]; linarith
    gcongr
  have hB : ∀ r, ‖symT X (pa r) (pb r) (pc r) (p0 r)‖ ≤ W := by
    intro r
    obtain ⟨hDa, hDb, hDc, hD0⟩ := hD r
    obtain ⟨hpa, hpb, hpc, hp0⟩ := hp r
    obtain ⟨hza, hzb, hzc, hz0⟩ := hz r
    rw [hXdef, ← IT_planeWave_real hdc (hf r), ← IT_sub hc hc' hDa.1.continuous
      hDb.1.continuous hDc.1.continuous hD0.1.continuous]
    exact hI _ _ _ _ hDa hDb hDc hD0 (hsz _ _ hpa hza) (hsz _ _ hpb hzb) (hsz _ _ hpc hzc)
      (hsz _ _ hp0 hz0)
  have hF := hX X (isSymJL_fTens (tSymm_tDiff hχ.1 hχ'.1) _) W hB
  have hds := (kClass_diff ha (hχ.2 i j s l) (hχ'.2 i j s l)).2.1
  have hn : ‖(1 / (2 * π) ^ 3 : ℂ)‖ = ((2 * π) ^ 3)⁻¹ := by
    rw [norm_div, norm_one, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
  rw [cf_eq_int ha hds, norm_mul, hn]
  gcongr
  exact (norm_le_sqrt_frobSq X i j s l).trans hF

/-! ### The choice of `T` (`κ = 10π`) -/

/-- **Numerics.** With `ε = e^{−10πT}` and `m = A(1+T)⁴e^{3πT}` (the size of all four waves): for
`T` large the low-frequency part is `≤ T⁻⁸` and `3εm ≤ ρ`. -/
lemma numericT {E A ρ Kc : ℝ} (hE : 0 ≤ E) (hA : 0 ≤ A) (hρ : 0 < ρ) (hKc : 0 ≤ Kc) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T →
      (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (Kc *
        (Real.exp (-(10 * π * T)) ^ 2 * E *
          (1 + (3 * (A * (1 + T) ^ 4 * Real.exp (3 * π * T))) ^ 5) *
            (A * (1 + T) ^ 4 * Real.exp (3 * π * T))))) ^ 2 ≤ 1 / T ^ 8 ∧
      3 * Real.exp (-(10 * π * T)) * (A * (1 + T) ^ 4 * Real.exp (3 * π * T)) ≤ ρ := by
  set K := 1 + (3 * A) ^ 5 with hK
  have hK0 : 0 ≤ K := by positivity
  set c := ((2 * π) ^ 3)⁻¹ * Kc * E * K * A with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨T₁, hT₁, h₁⟩ := exists_T0 ((2 * π) ^ 3 * c ^ 2 * 27) 59
  obtain ⟨T₂, -, h₂⟩ := exists_T0 (3 * A / ρ) 4
  refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), fun T hT => ?_⟩
  have hT0 : 1 ≤ T := hT₁.trans ((le_max_left _ _).trans hT)
  have hTpos : 0 < T := by linarith
  have hpi := Real.pi_gt_three
  set P := 1 + T with hP
  have hP1 : 1 ≤ P := by linarith
  set X := Real.exp (3 * π * T) with hX
  set ε := Real.exp (-(10 * π * T)) with hε
  have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hεX : ε * X ≤ Real.exp (-T) := by
    rw [hε, hX, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  constructor
  · have hm5 : 1 + (3 * (A * P ^ 4 * X)) ^ 5 ≤ K * (P ^ 20 * X ^ 5) := by
      have h1 : 1 ≤ P ^ 20 * X ^ 5 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) (one_le_pow₀ hX1)
      have e : (3 * (A * P ^ 4 * X)) ^ 5 = (3 * A) ^ 5 * (P ^ 20 * X ^ 5) := by ring
      have h3 : 0 ≤ (3 * A) ^ 5 := by positivity
      rw [e, hK]; nlinarith
    have hεX6 : ε ^ 2 * X ^ 6 ≤ Real.exp (-T) := by
      have : ε ^ 2 * X ^ 6 = Real.exp (-(2 * π * T)) := by
        rw [hε, hX, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [this]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hin0 : 0 ≤ ((2 * π) ^ 3)⁻¹ * (Kc *
        (ε ^ 2 * E * (1 + (3 * (A * P ^ 4 * X)) ^ 5) * (A * P ^ 4 * X))) := by positivity
    have hin : ((2 * π) ^ 3)⁻¹ * (Kc *
        (ε ^ 2 * E * (1 + (3 * (A * P ^ 4 * X)) ^ 5) * (A * P ^ 4 * X)))
        ≤ c * P ^ 24 * Real.exp (-T) := by
      calc _ ≤ ((2 * π) ^ 3)⁻¹ * (Kc *
            (ε ^ 2 * E * (K * (P ^ 20 * X ^ 5)) * (A * P ^ 4 * X))) := by
            gcongr
        _ = c * P ^ 24 * (ε ^ 2 * X ^ 6) := by rw [hc]; ring
        _ ≤ c * P ^ 24 * Real.exp (-T) := by gcongr
    have hsq := pow_le_pow_left₀ hin0 hin 2
    have hpoly : (2 * T + 3) ^ 3 * T ^ 8 ≤ 27 * P ^ 11 := by
      have h1 : 2 * T + 3 ≤ 3 * P := by linarith
      have h2 : T ≤ P := by linarith
      calc (2 * T + 3) ^ 3 * T ^ 8 ≤ (3 * P) ^ 3 * P ^ 8 := by gcongr
        _ = 27 * P ^ 11 := by ring
    have hee : Real.exp (-T) ^ 2 ≤ Real.exp (-T) := by
      rw [sq]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
    have hmain := h₁ T ((le_max_left _ _).trans hT)
    rw [le_div_iff₀ (by positivity)]
    calc (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (((2 * π) ^ 3)⁻¹ * (Kc *
          (ε ^ 2 * E * (1 + (3 * (A * P ^ 4 * X)) ^ 5) * (A * P ^ 4 * X)))) ^ 2 * T ^ 8
        ≤ (2 * π) ^ 3 * (2 * T + 3) ^ 3 * (c * P ^ 24 * Real.exp (-T)) ^ 2 * T ^ 8 := by
          gcongr
      _ = (2 * π) ^ 3 * c ^ 2 * ((2 * T + 3) ^ 3 * T ^ 8) * P ^ 48 * Real.exp (-T) ^ 2 := by
          ring
      _ ≤ (2 * π) ^ 3 * c ^ 2 * (27 * P ^ 11) * P ^ 48 * Real.exp (-T) := by gcongr
      _ = (2 * π) ^ 3 * c ^ 2 * 27 * P ^ 59 * Real.exp (-T) := by ring
      _ ≤ 1 := hmain
  · have hmain := h₂ T ((le_max_right _ _).trans hT)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hρ] at hmain
    calc 3 * ε * (A * P ^ 4 * X) = 3 * A * P ^ 4 * (ε * X) := by ring
      _ ≤ 3 * A * P ^ 4 * Real.exp (-T) := by gcongr
      _ ≤ ρ := hmain

/-! ### One entry -/

/-- Parseval for one entry: Fourier coefficients `≤ B_c` below `T`, with `(2π)³(2T+3)³B_c² ≤ T⁻⁸`,
give `∫_Q d² ≤ (1 + 36M²)/T⁸`. -/
lemma entry_le {a M T Bc : ℝ} (ha : 0 < a) {g : R3 → ℝ} (hd4 : ContDiff ℝ 4 g)
    (hds : tsupport g ⊆ cubeK a) (hd36 : ∑ i, ∑ j, ∫ x, lap (pd i (pd j g)) x ^ 2 ≤ 36 * M ^ 2)
    (hT1 : 1 ≤ T) (hcf : ∀ kk : Z3, kn kk < T → ‖cf g kk‖ ≤ Bc)
    (hnum : (2 * π) ^ 3 * (2 * T + 3) ^ 3 * Bc ^ 2 ≤ 1 / T ^ 8) :
    ∫ x in cubeQ, g x ^ 2 ≤ (1 + 36 * M ^ 2) / T ^ 8 := by
  have hT0 : 0 < T := by linarith
  have hpi := Real.pi_pos
  have hP8 := parseval_split8 ha hd4 hds hT0 hcf
  simp only [← Finset.mul_sum] at hP8
  have hπ3 : 0 < (2 * π) ^ 3 := by positivity
  have hceil : (2 * (⌈T⌉₊ : ℝ) + 1) ^ 3 ≤ (2 * T + 3) ^ 3 := by
    have := Nat.ceil_lt_add_one hT0.le
    exact pow_le_pow_left₀ (by positivity) (by linarith only [this]) 3
  have hT8 : 0 < T ^ 8 := by positivity
  have hP2 : ((2 * π) ^ 3)⁻¹ * ∫ x, g x ^ 2 ≤
      (2 * T + 3) ^ 3 * Bc ^ 2 + (T ^ 8)⁻¹ * (((2 * π) ^ 3)⁻¹ * (36 * M ^ 2)) := by
    refine hP8.trans (add_le_add (by gcongr) ?_)
    gcongr
  have hmul := mul_le_mul_of_nonneg_left hP2 hπ3.le
  rw [← mul_assoc, mul_inv_cancel₀ hπ3.ne', one_mul] at hmul
  have hQ : ∫ x in cubeQ, g x ^ 2 = ∫ x, g x ^ 2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (cubeK_subset_cubeQ ha (hds h))
    rw [this]; ring
  rw [hQ]
  calc ∫ x, g x ^ 2 ≤ (2 * π) ^ 3 * ((2 * T + 3) ^ 3 * Bc ^ 2 +
        (T ^ 8)⁻¹ * (((2 * π) ^ 3)⁻¹ * (36 * M ^ 2))) := hmul
    _ = (2 * π) ^ 3 * (2 * T + 3) ^ 3 * Bc ^ 2 + 36 * M ^ 2 / T ^ 8 := by field_simp
    _ ≤ 1 / T ^ 8 + 36 * M ^ 2 / T ^ 8 := by gcongr
    _ = (1 + 36 * M ^ 2) / T ^ 8 := by ring

/-! ### The assembly -/

/-- **Theorem T from Lemma T₂.** If R4's `lemmaT2Stmt` holds, R0's frozen `Chi3StabThmT` holds,
with `C = 9 √(1 + 36M²) (50π)⁴` and `T = log(1/δ)/(50π)`. -/
theorem chi3Stab_of_T2 (hT2 : lemmaT2Stmt) : Chi3StabThmT := by
  intro a ha ha2 M hM k hk hk2
  obtain ⟨r₁, hr₁, ρ₁, hρ₁, E, hE, hP⟩ := lemmaPT ha ha2 M hk hk2
  have hpi := Real.pi_pos
  have hL0 : 0 < √(1 + 36 * M ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨9 * √(1 + 36 * M ^ 2) * (50 * π) ^ 4, by positivity, r₁, hr₁, ?_⟩
  intro ρ₀ r₀ hρ₀ hr₀ hρ₀1 hr₀1
  have hk0 := hk.le
  set A := Real.exp (9 * π * k) * (3 + 9 * k) ^ 4 with hAdef
  have hA : 0 ≤ A := by positivity
  obtain ⟨T₀, hT₀1, hT₀⟩ := numericT hE hA (lt_min hρ₀ hρ₁) KT_nonneg
  have h50 : 0 < 50 * π * T₀ := by positivity
  refine ⟨Real.exp (-(50 * π * T₀)), Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith only [h50]), ?_⟩
  intro χ χ' hχ hχ' δ hδ hδ₀ hD
  set T := Real.log (1 / δ) / (50 * π) with hTdef
  have hlog : 50 * π * T₀ ≤ Real.log (1 / δ) := by
    rw [one_div, Real.log_inv, le_neg]
    calc Real.log δ ≤ Real.log (Real.exp (-(50 * π * T₀))) := Real.log_le_log hδ hδ₀
      _ = -(50 * π * T₀) := Real.log_exp _
  have hTT₀ : T₀ ≤ T := by rw [hTdef, le_div_iff₀ (by positivity)]; linarith only [hlog]
  have hT1 : 1 ≤ T := hT₀1.trans hTT₀
  have hT0 : 0 < T := by linarith only [hT1]
  obtain ⟨hnum, hsm⟩ := hT₀ T hTT₀
  set ε := Real.exp (-(10 * π * T)) with hεdef
  have hε0 : 0 < ε := Real.exp_pos _
  have hε5 : ε ^ 5 = δ := by
    rw [hεdef, ← Real.exp_nat_mul]
    have : ((5 : ℕ) : ℝ) * -(10 * π * T) = -Real.log (1 / δ) := by
      rw [hTdef]; field_simp; push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]; simp
  set m := A * (1 + T) ^ 4 * Real.exp (3 * π * T) with hmdef
  have hmW : Real.exp (π * (3 * (T + 3 * k))) * (1 + 3 * (T + 3 * k)) ^ 4 ≤ m := by
    have e : Real.exp (π * (3 * (T + 3 * k))) = Real.exp (9 * π * k) * Real.exp (3 * π * T) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : 1 + 3 * (T + 3 * k) ≤ (3 + 9 * k) * (1 + T) := by
      have hkT := mul_nonneg hk0 hT0.le
      linarith only [hkT, show (3 + 9 * k) * (1 + T) = 3 + 3 * T + 9 * k + 9 * (k * T) by ring,
        hk0]
    rw [e, hmdef, hAdef]
    calc Real.exp (9 * π * k) * Real.exp (3 * π * T) * (1 + 3 * (T + 3 * k)) ^ 4
        ≤ Real.exp (9 * π * k) * Real.exp (3 * π * T) * ((3 + 9 * k) * (1 + T)) ^ 4 := by
          gcongr
      _ = _ := by ring
  have hsm0 : 3 * ε * m ≤ ρ₀ := hsm.trans (min_le_left _ _)
  have hsm1 : 3 * ε * m ≤ ρ₁ := hsm.trans (min_le_right _ _)
  set W := ε ^ 2 * E * (1 + (3 * m) ^ 5) * m with hWdef
  have hcf : ∀ i j s l, ∀ kk : Z3, kn kk < T →
      ‖cf (fun x => χ x i j s l - χ' x i j s l) kk‖ ≤ ((2 * π) ^ 3)⁻¹ * (KT * W) :=
    fun i j s l kk hkk => norm_cf_diffT_le ha hk hT2 hχ hχ' hmW
      (fun Ea Eb Ec E0 hEa hEb hEc hE0 ca cb cc c0 =>
        hP ρ₀ r₀ hρ₀ hr₀ hρ₀1 hr₀1 χ χ' hχ hχ' δ hδ hD ε hε0 hε5 Ea Eb Ec E0 hEa hEb hEc
          hE0 m m ca cb cc c0 hsm0 hsm1) kk hkk i j s l
  clear hP hD
  have hentry : ∀ i j s l, ∫ x in cubeQ, (χ x i j s l - χ' x i j s l) ^ 2 ≤
      (1 + 36 * M ^ 2) / T ^ 8 := fun i j s l => by
    obtain ⟨hd4, hds, hd36⟩ := kClass_diff ha (hχ.2 i j s l) (hχ'.2 i j s l)
    exact entry_le ha hd4 hds hd36 hT1 (hcf i j s l) hnum
  have hc := continuous_of_tClass hχ
  have hc' := continuous_of_tClass hχ'
  have hsum : ∫ x in cubeQ, ∑ i, ∑ j, ∑ s, ∑ l, (χ x i j s l - χ' x i j s l) ^ 2 ≤
      81 * ((1 + 36 * M ^ 2) / T ^ 8) := by
    rw [integral_sum4 (f := fun i j s l x => (χ x i j s l - χ' x i j s l) ^ 2)
      fun i j s l => integrableOn_cubeQ_of_continuous
      (((hc i j s l).sub (hc' i j s l)).pow 2)]
    calc ∑ i, ∑ j, ∑ s, ∑ l, ∫ x in cubeQ, (χ x i j s l - χ' x i j s l) ^ 2
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _s : Fin 3, ∑ _l : Fin 3, (1 + 36 * M ^ 2) / T ^ 8 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun l _ => hentry i j s l
      _ = 81 * ((1 + 36 * M ^ 2) / T ^ 8) := by simp; ring
  have hT4 : 0 < T ^ 4 := by positivity
  have hsqrt : √(81 * ((1 + 36 * M ^ 2) / T ^ 8)) = 9 * √(1 + 36 * M ^ 2) / T ^ 4 := by
    rw [Real.sqrt_mul (by norm_num), show (81 : ℝ) = 9 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_div' _ (by positivity),
      show T ^ 8 = (T ^ 4) ^ 2 by ring, Real.sqrt_sq hT4.le]
    ring
  have hlogpos : 0 < Real.log (1 / δ) := by linarith only [hlog, h50]
  have hTdef4 : T ^ 4 = Real.log (1 / δ) ^ 4 / (50 * π) ^ 4 := by
    rw [hTdef, div_pow]
  have hrp : Real.log (1 / δ) ^ (-4 : ℝ) = 1 / Real.log (1 / δ) ^ 4 := by
    rw [Real.rpow_neg hlogpos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, inv_eq_one_div]
  calc √(∫ x in cubeQ, ∑ i, ∑ j, ∑ s, ∑ l, (χ x i j s l - χ' x i j s l) ^ 2)
      ≤ √(81 * ((1 + 36 * M ^ 2) / T ^ 8)) := Real.sqrt_le_sqrt hsum
    _ = 9 * √(1 + 36 * M ^ 2) / T ^ 4 := hsqrt
    _ = 9 * √(1 + 36 * M ^ 2) * (50 * π) ^ 4 * Real.log (1 / δ) ^ (-4 : ℝ) := by
        rw [hrp, hTdef4]; field_simp

end MathlibExt.Analysis.Scattering.Chi3MaxwellForward3D
