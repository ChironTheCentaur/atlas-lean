/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchJacJoint3D
public import MathlibExt.Analysis.Scattering.LaunchBoxFeed3D

/-!
# The launch coordinates with their JOINT `(Z, Δ)` derivative (K2B-4c, step 3, part o)

The joint step for `λ`, `s` and the directions, as `LaunchJacJoint3D` did for the Jacobian.
The launch vectors are `U(Z, Δ) = boxU ψ (z(Z)) a t Δ` (true) and `V(Z, Δ) = boxV ψ (z(Z)) a Δ`
(frozen, own coefficients at `z(Z)`). Their `Z`-partials are `LaunchCoordDerivZ3D`'s
`boxUZ'`, `frozenVZ'`, their `Δ`-partials `boxU'`, `frozenV'`.

* `hasFDerivAt_of_partials`: if `f` is differentiable at `p` on a product, its derivative is
  `A ∘ fst + B ∘ snd` with `A`, `B` ANY two partial derivatives (uniqueness). This turns the
  two proved partials into the joint derivative without recomputing it.
* `hasFDerivAt_jUv`, `hasFDerivAt_jVv`: the joint derivatives `boxUZ' ∘ fst + boxU' ∘ snd`,
  `frozenVZ' ∘ fst + frozenV'(own z) ∘ snd`.
* `joint_coord_bounds`: `‖U − V‖ ≤ δ`, `‖U′ − V′‖ ≤ δ′ + (3/2)(M₃/a) t ‖Δ‖²`,
  `‖V′‖ ≤ L + (M₃/(2a)) t ‖Δ‖²` on `E3 × E3` (`δ, δ′, L` as in `box_coord_cmps`).
* `joint_coord_cmps` (headline): the `Cmp` pairs of `λ = cylL`, `s = cylS` and the two
  directions on `E3 × E3`, i.e. `box_coord_cmps` with `δ′ ↦ δ′_J = δ′ + (3/2)(M₃/a)t‖Δ‖²` and
  `L ↦ L_J = L + (M₃/(2a))t‖Δ‖²`.

The bend `κ(Z, Δ) = bendForm(own(z(Z)))(dir)` has `Z`-dependent coefficients; its joint pair is
NOT here (the `Z`-derivative of the coefficients enters both sides equally).
-/

@[expose] public section

noncomputable section

open Set Filter

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA boxMapA e0 bendQ frozenPsi)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS cylL)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ei ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D (boxU boxU' frozenV' sD lD dirD
  hasFDerivAt_boxU hasFDerivAt_frozenV norm_frozenV'_le)
open MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D (dg dg_apply dS dSi boxUZ' frozenVZ'
  hasFDerivAt_boxUZ hasFDerivAt_frozenVZ norm_boxUZ'_le norm_frozenVZ'_le)
open MathlibExt.Analysis.Scattering.LaunchJacDeriv3D (Sc)
open MathlibExt.Analysis.Scattering.LaunchBoxFeed3D (BoxHyp boxV boxV_cylS)
open MathlibExt.Analysis.Scattering.LaunchFactorCmp3D (cmp_cylS cmp_cylL cmp_dir)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchCoordJoint3D

/-! ## Joint derivative from the two partials -/

/-- **A joint derivative is determined by its partials.** -/
theorem hasFDerivAt_of_partials {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {p : E × F} (hf : DifferentiableAt ℝ f p) {A : E →L[ℝ] G} {B : F →L[ℝ] G}
    (hA : HasFDerivAt (fun x => f (x, p.2)) A p.1) (hB : HasFDerivAt (fun y => f (p.1, y)) B p.2) :
    HasFDerivAt f (A.comp (ContinuousLinearMap.fst ℝ E F) + B.comp (ContinuousLinearMap.snd ℝ E F))
      p := by
  set D := fderiv ℝ f p
  have hD : HasFDerivAt f D p := hf.hasFDerivAt
  have hl : HasFDerivAt (fun x : E => ((x, p.2) : E × F)) (ContinuousLinearMap.inl ℝ E F) p.1 := by
    have := ((ContinuousLinearMap.inl ℝ E F).hasFDerivAt (x := p.1)).const_add ((0 : E), p.2)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    ext <;> simp
  have hr : HasFDerivAt (fun y : F => ((p.1, y) : E × F)) (ContinuousLinearMap.inr ℝ E F) p.2 := by
    have := ((ContinuousLinearMap.inr ℝ E F).hasFDerivAt (x := p.2)).const_add (p.1, (0 : F))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    ext <;> simp
  have hA' : A = D.comp (ContinuousLinearMap.inl ℝ E F) :=
    hA.unique (hD.comp p.1 (by simpa using hl))
  have hB' : B = D.comp (ContinuousLinearMap.inr ℝ E F) :=
    hB.unique (hD.comp p.2 (by simpa using hr))
  refine hD.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  rw [hA', hB']
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-! ## The launch vectors on `E3 × E3` -/

/-- The true launch vector as a function of `p = (Z, Δ)`. -/
def jUv (ψ : E3 × E3 → E3) (c : E3) (a t : ℝ) (p : E3 × E3) : E3 :=
  boxU ψ (boxMapA a t c p.1) a t p.2

/-- The frozen launch vector as a function of `p = (Z, Δ)`. -/
def jVv (ψ : E3 × E3 → E3) (c : E3) (a t : ℝ) (p : E3 × E3) : E3 :=
  boxV ψ (boxMapA a t c p.1) a p.2

/-- The true joint derivative. -/
def jUv' (ψ : E3 × E3 → E3) (c : E3) (a t : ℝ) (p : E3 × E3) : E3 × E3 →L[ℝ] E3 :=
  (boxUZ' ψ (boxMapA a t c p.1) a t p.2).comp (ContinuousLinearMap.fst ℝ E3 E3) +
    (boxU' ψ (boxMapA a t c p.1) a t p.2).comp (ContinuousLinearMap.snd ℝ E3 E3)

/-- The frozen joint derivative. -/
def jVv' (ψ : E3 × E3 → E3) (c : E3) (a t : ℝ) (p : E3 × E3) : E3 × E3 →L[ℝ] E3 :=
  (frozenVZ' ψ (boxMapA a t c p.1) a t p.2).comp (ContinuousLinearMap.fst ℝ E3 E3) +
    (frozenV' (ownA₁ a ψ (boxMapA a t c p.1)) (ownA₂ a ψ (boxMapA a t c p.1))
      (ownB a ψ (boxMapA a t c p.1)) p.2).comp (ContinuousLinearMap.snd ℝ E3 E3)

theorem hasFDerivAt_jUv {ψ : E3 × E3 → E3} {c : E3} {a t : ℝ} {p : E3 × E3}
    (hψ : DifferentiableAt ℝ ψ
      (boxMapA a t c p.1, boxMapA a t c p.1 + diagLin (boxScaleA a t) p.2)) :
    HasFDerivAt (jUv ψ c a t) (jUv' ψ c a t p) p := by
  have hq : HasFDerivAt (fun w : E3 × E3 => ((boxMapA a t c w.1,
      boxMapA a t c w.1 + diagLin (boxScaleA a t) w.2) : E3 × E3))
      ((dg.comp (dS a t)).comp (ContinuousLinearMap.fst ℝ E3 E3) +
        ((ContinuousLinearMap.inr ℝ E3 E3).comp (Sc a t)).comp
          (ContinuousLinearMap.snd ℝ E3 E3)) p := by
    have := (((dg.comp (dS a t)).comp (ContinuousLinearMap.fst ℝ E3 E3) +
        ((ContinuousLinearMap.inr ℝ E3 E3).comp (Sc a t)).comp
          (ContinuousLinearMap.snd ℝ E3 E3)).hasFDerivAt (x := p)).const_add ((c, c) : E3 × E3)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    ext <;> simp [boxMapA, dg_apply, dS, Sc]; abel
  have hd : DifferentiableAt ℝ (jUv ψ c a t) p :=
    ((dSi a t).hasFDerivAt.comp p (hψ.hasFDerivAt.comp p hq)).differentiableAt
  exact hasFDerivAt_of_partials hd (hasFDerivAt_boxUZ hψ) (hasFDerivAt_boxU hψ)

theorem hasFDerivAt_jVv {ψ : E3 × E3 → E3} {c : E3} {a t : ℝ} {p : E3 × E3} (ha : a ≠ 0)
    (hψ : ContDiffAt ℝ 3 ψ (boxMapA a t c p.1, boxMapA a t c p.1)) :
    HasFDerivAt (jVv ψ c a t) (jVv' ψ c a t p) p := by
  have hz : HasFDerivAt (fun w : E3 × E3 => boxMapA a t c w.1)
      ((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)) p := by
    have := (((dS a t).comp (ContinuousLinearMap.fst ℝ E3 E3)).hasFDerivAt (x := p)).const_add c
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [boxMapA, dS]
  have d1 : DifferentiableAt ℝ (fun w : E3 × E3 => ownA₁ a ψ (boxMapA a t c w.1)) p :=
    (((LaunchJacDerivZF3D.hasFDerivAt_gamZ hψ (ei 1) (ei 1)).comp p hz).const_mul
      (-(1 / (2 * a)))).differentiableAt
  have d2 : DifferentiableAt ℝ (fun w : E3 × E3 => ownA₂ a ψ (boxMapA a t c w.1)) p :=
    (((LaunchJacDerivZF3D.hasFDerivAt_gamZ hψ (ei 2) (ei 2)).comp p hz).const_mul
      (-(1 / (2 * a)))).differentiableAt
  have d3 : DifferentiableAt ℝ (fun w : E3 × E3 => ownB a ψ (boxMapA a t c w.1)) p :=
    (((((LaunchJacDerivZF3D.hasFDerivAt_gamZ hψ (ei 1) (ei 2)).comp p hz).add
      ((LaunchJacDerivZF3D.hasFDerivAt_gamZ hψ (ei 2) (ei 1)).comp p hz))).const_mul
      (-(1 / (4 * a)))).differentiableAt
  have hc : ∀ i : Fin 3, DifferentiableAt ℝ (fun w : E3 × E3 => w.2 i) p := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ E3 E3)).differentiableAt
  have hs : DifferentiableAt ℝ (fun w : E3 × E3 => w.2) p := differentiableAt_snd
  have hd : DifferentiableAt ℝ (jVv ψ c a t) p := by
    have hb : DifferentiableAt ℝ (fun w : E3 × E3 =>
        ownA₁ a ψ (boxMapA a t c w.1) * w.2 1 ^ 2 +
          2 * ownB a ψ (boxMapA a t c w.1) * w.2 1 * w.2 2 +
          ownA₂ a ψ (boxMapA a t c w.1) * w.2 2 ^ 2) p := by
      have h1 := hc 1; have h2 := hc 2
      fun_prop
    have := hs.sub (hb.smul_const e0)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only [jVv, boxV, frozenPsi, sub_zero, bendQ, Pi.sub_apply,
      ScatteringTensorSymbol3D.bendForm]
  have hZ : HasFDerivAt (fun x => jVv ψ c a t (x, p.2))
      (frozenVZ' ψ (boxMapA a t c p.1) a t p.2) p.1 := hasFDerivAt_frozenVZ ha hψ
  have hΔ : HasFDerivAt (fun y => jVv ψ c a t (p.1, y))
      (frozenV' (ownA₁ a ψ (boxMapA a t c p.1)) (ownA₂ a ψ (boxMapA a t c p.1))
        (ownB a ψ (boxMapA a t c p.1)) p.2) p.2 :=
    hasFDerivAt_frozenV (ownA₁ a ψ (boxMapA a t c p.1)) (ownA₂ a ψ (boxMapA a t c p.1))
      (ownB a ψ (boxMapA a t c p.1)) p.2
  exact hasFDerivAt_of_partials hd hZ hΔ

/-! ## The bounds on `E3 × E3` -/

theorem norm_pair_le (A B : E3 →L[ℝ] E3) :
    ‖A.comp (ContinuousLinearMap.fst ℝ E3 E3) + B.comp (ContinuousLinearMap.snd ℝ E3 E3)‖ ≤
      ‖A‖ + ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have n1 := norm_fst_le x; have n2 := norm_snd_le x
  calc _ ≤ ‖A x.1‖ + ‖B x.2‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖x.1‖ + ‖B‖ * ‖x.2‖ := add_le_add (A.le_opNorm _) (B.le_opNorm _)
    _ ≤ ‖A‖ * ‖x‖ + ‖B‖ * ‖x‖ := by gcongr
    _ = _ := by ring

/-- **The three launch-vector bounds on `E3 × E3`.** -/
theorem joint_coord_bounds {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}
    (h : BoxHyp ψ (boxMapA a t c Z) Δ a t M₂ M₃)
    (hG0 : ∀ k : E3, fderiv ℝ ψ (boxMapA a t c Z, boxMapA a t c Z) (k, k) = 0)
    (hG1 : ∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (boxMapA a t c Z, boxMapA a t c Z) (k, k)
      ((0 : E3), v) = 0) :
    let z := boxMapA a t c Z
    ‖jUv ψ c a t (Z, Δ) - jVv ψ c a t (Z, Δ)‖ ≤
        t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) ∧
      ‖jUv' ψ c a t (Z, Δ) - jVv' ψ c a t (Z, Δ)‖ ≤
        t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2) + 3 / 2 * (M₃ / a) * t * ‖Δ‖ ^ 2 ∧
      ‖jVv' ψ c a t (Z, Δ)‖ ≤
        1 + 2 * (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * ‖Δ‖ +
          M₃ / (2 * a) * t * ‖Δ‖ ^ 2 := by
  intro z
  have hM₃z : ‖iteratedFDeriv ℝ 3 ψ (z, z)‖ ≤ M₃ := by
    simpa using h.hM₃ 0 ⟨le_rfl, zero_le_one⟩
  have hUZ := norm_boxUZ'_le h.ha h.ht h.hat hG0 hG1 h.hψ h.hM₃
  have hVZ := norm_frozenVZ'_le h.ha h.ht h.hat hM₃z Δ
  refine ⟨h.hδ, ?_, ?_⟩
  · have e : jUv' ψ c a t (Z, Δ) - jVv' ψ c a t (Z, Δ) =
        (boxUZ' ψ z a t Δ - frozenVZ' ψ z a t Δ).comp (ContinuousLinearMap.fst ℝ E3 E3) +
          (boxU' ψ z a t Δ - frozenV' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ).comp
            (ContinuousLinearMap.snd ℝ E3 E3) := by
      simp only [jUv', jVv', ContinuousLinearMap.sub_comp]; abel
    rw [e]
    refine (norm_pair_le _ _).trans ?_
    have hZ : ‖boxUZ' ψ z a t Δ - frozenVZ' ψ z a t Δ‖ ≤ 3 / 2 * (M₃ / a) * t * ‖Δ‖ ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have : M₃ / (2 * a) = (1 / 2) * (M₃ / a) := by field_simp
      rw [this] at hVZ
      linarith
    linarith [h.hδ']
  · refine (norm_pair_le _ _).trans ?_
    linarith [norm_frozenV'_le (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ]

/-- **Headline: the launch coordinates as joint comparisons on `E3 × E3`.** -/
theorem joint_coord_cmps {ψ : E3 × E3 → E3} {c Z Δ : E3} {a t M₂ M₃ : ℝ}
    (h : BoxHyp ψ (boxMapA a t c Z) Δ a t M₂ M₃)
    (hG0 : ∀ k : E3, fderiv ℝ ψ (boxMapA a t c Z, boxMapA a t c Z) (k, k) = 0)
    (hG1 : ∀ k v : E3, fderiv ℝ (fderiv ℝ ψ) (boxMapA a t c Z, boxMapA a t c Z) (k, k)
      ((0 : E3), v) = 0)
    (hΔ : 0 < √(Δ 1 ^ 2 + Δ 2 ^ 2))
    (hsmall : t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3) ≤ √(Δ 1 ^ 2 + Δ 2 ^ 2) / 2) :
    let z := boxMapA a t c Z
    let p : E3 × E3 := (Z, Δ)
    let U := jUv ψ c a t
    let V := jVv ψ c a t
    let U' := jUv' ψ c a t p
    let V' := jVv' ψ c a t p
    let δ := t * (2 * M₂ * ‖Δ‖ ^ 2 + M₃ / (2 * a) * ‖Δ‖ ^ 3)
    let δ' := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2) + 3 / 2 * (M₃ / a) * t * ‖Δ‖ ^ 2
    let L := 1 + 2 * (|ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|) * ‖Δ‖ +
      M₃ / (2 * a) * t * ‖Δ‖ ^ 2
    let s := √(Δ 1 ^ 2 + Δ 2 ^ 2)
    Cmp (fun y => cylL (U y)) (fun y => cylL (V y)) ((lD (U p)).comp U') ((lD (V p)).comp V') p
        (2 * (1 + |cylL (V p)|) * δ / s)
        (32 * (1 + |cylL (V p)|) * δ / s ^ 2 * (L + δ') + (1 + |cylL (V p)|) / s * δ')
        |cylL (V p)| ((1 + |cylL (V p)|) / s * L) ∧
    Cmp (fun y => cylS (U y)) (fun y => cylS (V y)) ((sD (U p)).comp U') ((sD (V p)).comp V') p
        δ (8 * δ / s * (L + δ') + δ') s L ∧
    ∀ i : Fin 3, i ≠ 0 →
      Cmp (fun y => U y i / cylS (U y)) (fun y => V y i / cylS (V y)) ((dirD (U p) i).comp U')
        ((dirD (V p) i).comp V') p (4 * δ / s)
        (48 * δ / s ^ 2 * (L + δ') + 2 / s * δ') 1 (2 / s * L) := by
  intro z p U V U' V' δ δ' L s
  obtain ⟨b1, b2, b3⟩ := joint_coord_bounds h hG0 hG1
  have hpt0 : (z, z) + (0 : ℝ) • ((0 : E3), diagLin (boxScaleA a t) Δ) = (z, z) := by simp
  have hc3 : ContDiffAt ℝ 3 ψ (z, z) := by
    have := h.hψ 0 ⟨le_rfl, zero_le_one⟩
    rwa [hpt0] at this
  have hU : HasFDerivAt U U' p := hasFDerivAt_jUv (p := (Z, Δ)) h.differentiableAt
  have hV : HasFDerivAt V V' p := hasFDerivAt_jVv (p := (Z, Δ)) h.ha.ne' hc3
  have hsV : cylS (V p) = s := boxV_cylS ψ z a Δ
  have hv : 0 < cylS (V p) := by rw [hsV]; exact hΔ
  have hδs : δ ≤ cylS (V p) / 2 := by rw [hsV]; exact hsmall
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · have := cmp_cylL hU hV hv b1 hδs b3 b2
    rwa [hsV] at this
  · have := cmp_cylS hU hV hv b1 hδs b3 b2
    rwa [hsV] at this
  · have := cmp_dir hU hV hv b1 hδs b3 b2 i hi
    rwa [hsV] at this

end MathlibExt.Analysis.Scattering.LaunchCoordJoint3D
