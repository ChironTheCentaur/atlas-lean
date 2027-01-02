/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootLiteral
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootCheck
public import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootTerms

/-!
# Every lane of the root tensor

The kernel runs `sliceCheck` on each of the 45 slices of the root tensor (`slice_0`, …,
`slice_44`, one declaration each, about 7 s each) against the literal terms `termsLit`, which
`termsB_42` shows equal to `termsB 42`. With `sliceCheck_sound` this gives `root_lane`: lane
`i + 43 b + 3741 x` (66 bits) of `rootP` is

`⌊bernE (termsB 42) x i b / (C(44,x) C(42,i) C(86,b) 2⁹²)⌋ + 2⁵⁰`,

the normalized Bernstein coefficient of index `(i, x, b)` of
`E(r, ξ, B) = Σ_{(m,x,p) ∈ termsB 42} S_m(r) ξˣ p(B)` in degrees `(42, 44, 86)`, rounded down at
scale `2⁻⁹²` and biased by `2⁵⁰`.

`Elab.async` is off in this file: with it on, the kernel checks of the slices run concurrently
and the file needs about 13 GiB instead of about 5 GiB.
-/

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace D4Packing.Scalar.Dep.Root

open Nat

/-- The literal terms fit the check. -/
theorem termsOK_lit : termsOK termsLit = true := by decide +kernel

theorem slice_0 : sliceCheck termsLit (rootS 0) 0 = true := by decide +kernel
theorem slice_1 : sliceCheck termsLit (rootS 1) 1 = true := by decide +kernel
theorem slice_2 : sliceCheck termsLit (rootS 2) 2 = true := by decide +kernel
theorem slice_3 : sliceCheck termsLit (rootS 3) 3 = true := by decide +kernel
theorem slice_4 : sliceCheck termsLit (rootS 4) 4 = true := by decide +kernel
theorem slice_5 : sliceCheck termsLit (rootS 5) 5 = true := by decide +kernel
theorem slice_6 : sliceCheck termsLit (rootS 6) 6 = true := by decide +kernel
theorem slice_7 : sliceCheck termsLit (rootS 7) 7 = true := by decide +kernel
theorem slice_8 : sliceCheck termsLit (rootS 8) 8 = true := by decide +kernel
theorem slice_9 : sliceCheck termsLit (rootS 9) 9 = true := by decide +kernel
theorem slice_10 : sliceCheck termsLit (rootS 10) 10 = true := by decide +kernel
theorem slice_11 : sliceCheck termsLit (rootS 11) 11 = true := by decide +kernel
theorem slice_12 : sliceCheck termsLit (rootS 12) 12 = true := by decide +kernel
theorem slice_13 : sliceCheck termsLit (rootS 13) 13 = true := by decide +kernel
theorem slice_14 : sliceCheck termsLit (rootS 14) 14 = true := by decide +kernel
theorem slice_15 : sliceCheck termsLit (rootS 15) 15 = true := by decide +kernel
theorem slice_16 : sliceCheck termsLit (rootS 16) 16 = true := by decide +kernel
theorem slice_17 : sliceCheck termsLit (rootS 17) 17 = true := by decide +kernel
theorem slice_18 : sliceCheck termsLit (rootS 18) 18 = true := by decide +kernel
theorem slice_19 : sliceCheck termsLit (rootS 19) 19 = true := by decide +kernel
theorem slice_20 : sliceCheck termsLit (rootS 20) 20 = true := by decide +kernel
theorem slice_21 : sliceCheck termsLit (rootS 21) 21 = true := by decide +kernel
theorem slice_22 : sliceCheck termsLit (rootS 22) 22 = true := by decide +kernel
theorem slice_23 : sliceCheck termsLit (rootS 23) 23 = true := by decide +kernel
theorem slice_24 : sliceCheck termsLit (rootS 24) 24 = true := by decide +kernel
theorem slice_25 : sliceCheck termsLit (rootS 25) 25 = true := by decide +kernel
theorem slice_26 : sliceCheck termsLit (rootS 26) 26 = true := by decide +kernel
theorem slice_27 : sliceCheck termsLit (rootS 27) 27 = true := by decide +kernel
theorem slice_28 : sliceCheck termsLit (rootS 28) 28 = true := by decide +kernel
theorem slice_29 : sliceCheck termsLit (rootS 29) 29 = true := by decide +kernel
theorem slice_30 : sliceCheck termsLit (rootS 30) 30 = true := by decide +kernel
theorem slice_31 : sliceCheck termsLit (rootS 31) 31 = true := by decide +kernel
theorem slice_32 : sliceCheck termsLit (rootS 32) 32 = true := by decide +kernel
theorem slice_33 : sliceCheck termsLit (rootS 33) 33 = true := by decide +kernel
theorem slice_34 : sliceCheck termsLit (rootS 34) 34 = true := by decide +kernel
theorem slice_35 : sliceCheck termsLit (rootS 35) 35 = true := by decide +kernel
theorem slice_36 : sliceCheck termsLit (rootS 36) 36 = true := by decide +kernel
theorem slice_37 : sliceCheck termsLit (rootS 37) 37 = true := by decide +kernel
theorem slice_38 : sliceCheck termsLit (rootS 38) 38 = true := by decide +kernel
theorem slice_39 : sliceCheck termsLit (rootS 39) 39 = true := by decide +kernel
theorem slice_40 : sliceCheck termsLit (rootS 40) 40 = true := by decide +kernel
theorem slice_41 : sliceCheck termsLit (rootS 41) 41 = true := by decide +kernel
theorem slice_42 : sliceCheck termsLit (rootS 42) 42 = true := by decide +kernel
theorem slice_43 : sliceCheck termsLit (rootS 43) 43 = true := by decide +kernel
theorem slice_44 : sliceCheck termsLit (rootS 44) 44 = true := by decide +kernel

/-- Every slice passes. -/
theorem sliceCheck_root : ∀ x, x ≤ 44 → sliceCheck termsLit (rootS x) x = true
  | 0, _ => slice_0
  | 1, _ => slice_1
  | 2, _ => slice_2
  | 3, _ => slice_3
  | 4, _ => slice_4
  | 5, _ => slice_5
  | 6, _ => slice_6
  | 7, _ => slice_7
  | 8, _ => slice_8
  | 9, _ => slice_9
  | 10, _ => slice_10
  | 11, _ => slice_11
  | 12, _ => slice_12
  | 13, _ => slice_13
  | 14, _ => slice_14
  | 15, _ => slice_15
  | 16, _ => slice_16
  | 17, _ => slice_17
  | 18, _ => slice_18
  | 19, _ => slice_19
  | 20, _ => slice_20
  | 21, _ => slice_21
  | 22, _ => slice_22
  | 23, _ => slice_23
  | 24, _ => slice_24
  | 25, _ => slice_25
  | 26, _ => slice_26
  | 27, _ => slice_27
  | 28, _ => slice_28
  | 29, _ => slice_29
  | 30, _ => slice_30
  | 31, _ => slice_31
  | 32, _ => slice_32
  | 33, _ => slice_33
  | 34, _ => slice_34
  | 35, _ => slice_35
  | 36, _ => slice_36
  | 37, _ => slice_37
  | 38, _ => slice_38
  | 39, _ => slice_39
  | 40, _ => slice_40
  | 41, _ => slice_41
  | 42, _ => slice_42
  | 43, _ => slice_43
  | 44, _ => slice_44
  | _ + 45, h => absurd h (by omega)

/-- **The root tensor**: slice `x` in lanes `3741 x, …, 3741 x + 3740` (66 bits each). -/
noncomputable def rootP : ℕ := lanePack (66 * 3741) 45 rootS

theorem lane_rootP {x ℓ : ℕ} (hx : x ≤ 44) (hℓ : ℓ < 3741) :
    lane 66 rootP (ℓ + 3741 * x) = lane 66 (rootS x) ℓ := by
  have hlt : LanesLt (66 * 3741) 45 rootS := fun k hk => by
    have := sliceCheck_lt (sliceCheck_root k (by omega))
    rwa [SL_val] at this
  rw [← lane_lane (w := 66) (m := 3741) _ _ _ hℓ, rootP, lane_lanePack hlt]
  simp [show x < 45 by omega]

/-- **Every lane of the root tensor** is the normalized Bernstein coefficient of `E` of its
index, rounded down at scale `2⁻⁹²`, plus `2⁵⁰`. -/
theorem root_lane {x i b : ℕ} (hx : x ≤ 44) (hi : i ≤ 42) (hb : b ≤ 86) :
    (lane 66 rootP (i + 43 * b + 3741 * x) : ℤ) = bernE (termsB 42) x i b /
      (((44 : ℕ).choose x * (42 : ℕ).choose i * (86 : ℕ).choose b : ℕ) * 2 ^ 92 : ℤ) + 2 ^ 50 := by
  rw [lane_rootP hx (by omega), termsB_42]
  exact sliceCheck_sound termsOK_lit hx (sliceCheck_root x hx) hi hb

end D4Packing.Scalar.Dep.Root
