/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSStrip
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSRotation
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawOffsetTests

/-!
# The tangential derivatives `V₁`, `V₂` of the rotated chart vectors

Rung R5 of the strip vectors of the 3D Ising limit (Z. Qiu, *Universal rotational invariance of
three-dimensional spin models*, arXiv:2612.26587, `angle.tex`, `sec:odd`): the inputs `hdW` of
`isingSum_inputs` ask for vectors `W 0, W 1, W 2` with `d/dy U_y (W j) = U_y (W (j+1))`, where
`U_y = tanU` is the tangential translation. For the rotated chart vector
`V₀(s) = [(f_q ∘ R_s)_q]` (`R_s = rot s = planeRot i j (-s)`, Qiu's `R_s f`) the derivative in `y`
moves through the rotation: `∂_y (f ∘ R_s)(z + y m) = (D_{R_s m} f)(R_s (z + y m))`, because `R_s`
is linear. Hence (Leibniz in the slots, `derivPair_tanU_hvec`)

`V₁(s) = -∑_l [(update f l (D_{R_s m} f_l)) ∘ R_s]`,
`V₂(s) = -∑_l V₁-of-(update f l (D_{R_s m} f_l))(s)`.

* `planeRot_add_smul`, `planeRot_single_j`: `planeRot` is linear,
  `R_s e_j = sin s • e_i + cos s • e_j` (the tangent of a coordinate frame turns in the plane);
* `hasDerivAt_rot_shift`: the chain rule through the rotation;
* `RotAdm C B s f`: smooth tests, supported in the cube `B`, with `R_s (tsupport f_q)` on the
  positive side (so every derivative tuple stays admissible); `RotAdm.dir`;
* `rotVec`, `rotVec1`, `rotVec2`: `V₀`, `V₁`, `V₂`;
* `derivPair_rotVec`, `derivPair_rotVec1`: **`DerivPair tanU V₀ V₁` and `DerivPair tanU V₁ V₂`**,
  i.e. `hdW` for `j < 2`, at every angle `s` (no constant depends on `s`);
* `rotVec_dir_split`: for the coordinate tangent `m = e_j`,
  `[update (f ∘ R_s) l ((D_{R_s e_j} f_l) ∘ R_s)] = sin s • [… D_{e_i} …] + cos s • [… D_{e_j} …]`:
  the angle enters `V₁` only through `sin`, `cos` (entire, `|·| ≤ 1` on the real axis), and the
  remaining vectors are rotated vectors of **angle-independent** tuples (`towerVec_rotTower_zero`);
* `norm_rotVec_le`: `‖V₀(s)‖ ≤ √(Lip · Mb²)` with constants independent of `s` (the rotated
  tuple has the sup bound and the box of `f`).

Not here: the strip continuation of `V₁`, `V₂` (`StripVector` of `isingSum_inputs`).
Credit: Z. Qiu.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.Transfer

open Finset Filter Topology Set
open StatMech.Lattice StatMech.ConfigSpace StatMech.Ising StatMech.Ising.Triviality
open StatMech.Ising.Criticality StatMech.Ising.Scaling StatMech.Ising.Scaling.LatticeReflection
open StatMech.Ising.Scaling.ReflectionSemigroup StatMech.Ising.Scaling.WideStrip
open StatMech.Ising.Scaling.LawL4 (dirD contDiff_dirD tsupport_dirD_subset)
open scoped ContDiff

variable {d : ℕ}

/-! ## Plane rotations are linear -/

theorem planeRot_add_smul (i j : Fin d) (s : ℝ) (z m : Fin d → ℝ) (y : ℝ) :
    planeRot i j s (z + y • m) = planeRot i j s z + y • planeRot i j s m := by
  funext l
  simp only [planeRot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The coordinate tangent turns in the plane: `R_s e_j = sin s • e_i + cos s • e_j`. -/
theorem planeRot_single_j {i j : Fin d} (hij : i ≠ j) (s : ℝ) :
    planeRot i j (-s) (Pi.single j 1) =
      Real.sin s • Pi.single i (1 : ℝ) + Real.cos s • Pi.single j (1 : ℝ) := by
  funext l
  by_cases hli : l = i
  · subst hli
    simp [planeRot, hij, Real.cos_neg, Real.sin_neg]
  by_cases hlj : l = j
  · subst hlj
    simp [planeRot, hli, Real.cos_neg, Real.sin_neg]
  · simp [planeRot, hli, hlj]

/-- `dirD` is linear in the direction. -/
theorem dirD_add_smul (a b : ℝ) (u v : Fin d → ℝ) (g : (Fin d → ℝ) → ℝ) :
    dirD (a • u + b • v) g = a • dirD u g + b • dirD v g := by
  funext z
  simp only [dirD, map_add, map_smul, Pi.add_apply, Pi.smul_apply]

/-- **The chain rule through the rotation.** -/
theorem hasDerivAt_rot_shift {g : (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g) (i j : Fin d)
    (s : ℝ) (z m : Fin d → ℝ) (y : ℝ) :
    HasDerivAt (fun y => g (planeRot i j s (z + y • m)))
      (dirD (planeRot i j s m) g (planeRot i j s (z + y • m))) y := by
  have h1 : HasDerivAt (fun y : ℝ => planeRot i j s z + y • planeRot i j s m)
      (planeRot i j s m) y := by
    simpa using ((hasDerivAt_id y).smul_const (planeRot i j s m)).const_add (planeRot i j s z)
  have h2 := (hg (planeRot i j s z + y • planeRot i j s m)).hasFDerivAt.comp_hasDerivAt y h1
  simp_rw [planeRot_add_smul]
  exact h2

/-! ## Admissible rotated tuples -/

variable {R : SiteReflection d} {ρ : RealReflection R}

theorem mem_cube_of_mem_tsupport {B : ℝ} {g : (Fin d → ℝ) → ℝ} (hg : SupportedIn B g)
    {z : Fin d → ℝ} (hz : z ∈ tsupport g) : ∀ l, |z l| ≤ B := by
  have hcl : IsClosed {z : Fin d → ℝ | ∀ l, |z l| ≤ B} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le ((continuous_apply l).abs) continuous_const
  exact closure_minimal (fun z hz => hg z hz) hcl hz

/-- **Admissibility at angle `s`**: smooth tests, supported in the cube `B`, whose closed supports
are carried by `R_s` into the positive side. -/
structure RotAdm (C : ChartRot ρ) (B : ℕ) (s : ℝ) {k : ℕ} (f : Fin k → (Fin d → ℝ) → ℝ) :
    Prop where
  smooth : ∀ q, ContDiff ℝ ∞ (f q)
  supp : ∀ q, SupportedIn (B : ℝ) (f q)
  pos : ∀ q z, C.rot s z ∈ tsupport (f q) → 0 ≤ ρ.L z

namespace RotAdm

variable {C : ChartRot ρ} {B : ℕ} {s : ℝ} {k : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ}

/-- The rotated tests are admissible (box `2B`). -/
theorem goodT (h : RotAdm C B s f) (q : Fin k) : GoodT ρ (2 * B) (f q ∘ C.rot s) where
  cont := (h.smooth q).continuous.comp (C.continuous_rot s)
  supp z hz l := by
    have hc := mem_cube_of_mem_tsupport (h.supp q) (subset_tsupport _ hz)
    have := C.bound s z B hc l
    push_cast
    exact this
  pos z hz := h.pos q z (subset_tsupport _ hz)

theorem supportedIn_dirD {g : (Fin d → ℝ) → ℝ} {A : ℝ} (hg : SupportedIn A g)
    (v : Fin d → ℝ) : SupportedIn A (dirD v g) := fun _z hz =>
  mem_cube_of_mem_tsupport hg (tsupport_dirD_subset g v (subset_tsupport _ hz))

/-- **The derivative tuples stay admissible**: replace slot `l` by `D_v f_l`. -/
theorem dir (h : RotAdm C B s f) (v : Fin d → ℝ) (l : Fin k) :
    RotAdm C B s (Function.update f l (dirD v (f l))) where
  smooth q := by
    rcases eq_or_ne q l with rfl | hq
    · simpa using contDiff_dirD (h.smooth q) v
    · rw [Function.update_of_ne hq]; exact h.smooth q
  supp q := by
    rcases eq_or_ne q l with rfl | hq
    · simpa using supportedIn_dirD (h.supp q) v
    · rw [Function.update_of_ne hq]; exact h.supp q
  pos q z hz := by
    rcases eq_or_ne q l with rfl | hq
    · simp only [Function.update_self] at hz
      exact h.pos q z (tsupport_dirD_subset _ v hz)
    · rw [Function.update_of_ne hq] at hz; exact h.pos q z hz

end RotAdm

/-! ## The vectors `V₀`, `V₁`, `V₂` -/

variable {M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ}
variable [Fact (IsPSDKernel (cKernel M ρ))]
variable {C : ChartRot ρ} {B : ℕ} {s : ℝ} {k : ℕ} {f : Fin k → (Fin d → ℝ) → ℝ}

variable (M) in
/-- `V₀(s) = [(f_q ∘ R_s)_q]`. -/
noncomputable def rotVec (h : RotAdm C B s f) : KernelHilbert (cKernel M ρ) :=
  hvec (CMono.of (fun q => f q ∘ C.rot s) (GoodT.tests h.goodT))

variable (M) in
/-- `V₁(s) = -∑_l [(update f l (D_{R_s m} f_l)) ∘ R_s]`. -/
noncomputable def rotVec1 (m : Fin d → ℝ) (h : RotAdm C B s f) : KernelHilbert (cKernel M ρ) :=
  -∑ l, rotVec M (h.dir (C.rot s m) l)

variable (M) in
/-- `V₂(s) = -∑_l V₁(update f l (D_{R_s m} f_l))(s)`. -/
noncomputable def rotVec2 (m : Fin d → ℝ) (h : RotAdm C B s f) : KernelHilbert (cKernel M ρ) :=
  -∑ l, rotVec1 M m (h.dir (C.rot s m) l)

omit [Fact (IsPSDKernel (cKernel M ρ))] in
/-- The slot-`l` derivative tuple, rotated, is the rotated tuple with its slot `l` replaced. -/
theorem update_comp_rot (f : Fin k → (Fin d → ℝ) → ℝ) (l : Fin k) (g : (Fin d → ℝ) → ℝ) :
    (fun q => Function.update f l g q ∘ C.rot s) =
      Function.update (fun q => f q ∘ C.rot s) l (g ∘ C.rot s) := by
  funext q
  rcases eq_or_ne q l with rfl | hq
  · simp
  · simp [Function.update_of_ne hq]

/-- **`DerivPair tanU V₀ V₁`** (`hdW` at `j = 0`), at every angle, for a chart rotation of the
`(i, j)` plane (`rot s = planeRot i j (-s)`, as `coordRot` and `diagRot`). -/
theorem derivPair_rotVec (F : ShiftFrame ρ) (hd : 2 < d) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M) {i j : Fin d}
    (hC : ∀ s z, C.rot s z = planeRot i j (-s) z) (h : RotAdm C B s f) :
    DerivPair (tanU F M hd hφ hM) (rotVec M h) (rotVec1 M F.m h) := by
  have hpair := derivPair_tanU_hvec F hd hφ hM (M := M) (f := fun q => f q ∘ C.rot s)
    (g := fun q => dirD (C.rot s F.m) (f q) ∘ C.rot s) h.goodT
    (fun q => (h.dir (C.rot s F.m) q).goodT q |> fun hg => by simpa using hg)
    (fun q z t => by
      have hdiff : Differentiable ℝ (f q) := (h.smooth q).differentiable (by simp)
      have := hasDerivAt_rot_shift hdiff i j (-s) z F.m t
      simpa only [Function.comp_apply, hC] using this)
  unfold rotVec1 rotVec
  convert hpair using 2
  refine Finset.sum_congr rfl fun l _ => hvec_of_congr ?_ _ _
  rw [update_comp_rot]

/-- **`DerivPair tanU V₁ V₂`** (`hdW` at `j = 1`), at every angle. -/
theorem derivPair_rotVec1 (F : ShiftFrame ρ) (hd : 2 < d) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M) {i j : Fin d}
    (hC : ∀ s z, C.rot s z = planeRot i j (-s) z) (h : RotAdm C B s f) :
    DerivPair (tanU F M hd hφ hM) (rotVec1 M F.m h) (rotVec2 M F.m h) := by
  unfold rotVec1 rotVec2
  have hs := DerivPair.sum (U := tanU F M hd hφ hM) Finset.univ
    (v := fun l => rotVec M (h.dir (C.rot s F.m) l))
    (w := fun l => rotVec1 M F.m (h.dir (C.rot s F.m) l))
    (fun l _ => derivPair_rotVec F hd hφ hM hC (h.dir (C.rot s F.m) l))
  have hn := hs.smul (-1)
  simpa only [neg_one_smul] using hn

/-- **`hdW` for the three vectors** `W 0 = V₀`, `W 1 = V₁`, `W 2 = V₂`, in the indexing of
`isingSum_inputs` (`j < 2`). -/
theorem derivPair_rotVecs (F : ShiftFrame ρ) (hd : 2 < d) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M) {i j : Fin d}
    (hC : ∀ s z, C.rot s z = planeRot i j (-s) z) (h : RotAdm C B s f) :
    let W : ℕ → KernelHilbert (cKernel M ρ) := fun n =>
      if n = 0 then rotVec M h else if n = 1 then rotVec1 M F.m h else rotVec2 M F.m h
    ∀ n < 2, DerivPair (tanU F M hd hφ hM) (W n) (W (n + 1)) := by
  intro W n hn
  interval_cases n
  · exact derivPair_rotVec F hd hφ hM hC h
  · exact derivPair_rotVec1 F hd hφ hM hC h

/-! ## The angle enters through `sin` and `cos` only -/

/-- **The split of a `V₁` term for the coordinate tangent `m = e_j`**:
`[update (f ∘ R_s) l ((D_{R_s e_j} f_l) ∘ R_s)]
  = sin s • [update (f ∘ R_s) l ((D_{e_i} f_l) ∘ R_s)] + cos s • [… (D_{e_j} f_l) …]`. -/
theorem rotVec_dir_split {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M)
    (F : ShiftFrame ρ) {i j : Fin d} (hij : i ≠ j) (hC : ∀ s z, C.rot s z = planeRot i j (-s) z)
    (h : RotAdm C B s f) (l : Fin k) :
    rotVec M (h.dir (C.rot s (Pi.single j 1)) l) =
      (Real.sin s : ℂ) • rotVec M (h.dir (Pi.single i 1) l) +
        (Real.cos s : ℂ) • rotVec M (h.dir (Pi.single j 1) l) := by
  have hv : C.rot s (Pi.single j 1) =
      Real.sin s • Pi.single i (1 : ℝ) + Real.cos s • Pi.single j (1 : ℝ) := by
    rw [hC]; exact planeRot_single_j hij s
  have hu := (h.dir (Pi.single i 1) l).goodT l
  have hw := (h.dir (Pi.single j 1) l).goodT l
  simp only [Function.update_self] at hu hw
  have hsum := hvec_update_add hφ hM F h.goodT l (hu.smul (Real.sin s)) (hw.smul (Real.cos s))
    (M := M)
  rw [hvec_update_smul hφ hM F h.goodT l hu, hvec_update_smul hφ hM F h.goodT l hw] at hsum
  have e1 : (fun q => Function.update f l (dirD (C.rot s (Pi.single j 1)) (f l)) q ∘ C.rot s) =
      Function.update (fun q => f q ∘ C.rot s) l
        (Real.sin s • (dirD (Pi.single i 1) (f l) ∘ C.rot s) +
          Real.cos s • (dirD (Pi.single j 1) (f l) ∘ C.rot s)) := by
    rw [update_comp_rot]
    congr 1
    funext z
    simp only [Function.comp_apply, hv, dirD_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold rotVec
  rw [hvec_of_congr e1 _ (GoodT.tests (GoodT.update h.goodT l
      ((hu.smul (Real.sin s)).add (hw.smul (Real.cos s))))), hsum,
    hvec_of_congr (update_comp_rot f l (dirD (Pi.single i 1) (f l))) _
      (GoodT.tests (GoodT.update h.goodT l hu)),
    hvec_of_congr (update_comp_rot f l (dirD (Pi.single j 1) (f l))) _
      (GoodT.tests (GoodT.update h.goodT l hw))]

/-! ## Bounds uniform in the angle -/

/-- **`‖V₀(s)‖` is bounded uniformly in the angle**: the rotated tuple keeps the sup bound `Mb`
and the box `2B` of `f`. -/
theorem norm_rotVec_le (F : ShiftFrame ρ) (hd : 2 < d) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hM : IsMomentLimit d φ M) (h : RotAdm C B s f) (l : Fin k)
    {Mb : ℝ} (hMb : 0 < Mb) (hf : ∀ q z, |f q z| ≤ Mb) :
    ‖rotVec M h‖ ≤ Real.sqrt (momentLipConst d (k + k) (fun _ => 2 * B + 1) Mb * Mb) :=
  norm_hvec_le hd hφ hM F h.goodT l hMb hMb.le (fun q _ => hf q _) (fun _ => hf l _)

end StatMech.Ising.Scaling.Transfer
