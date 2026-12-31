/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoxWienerFourier3D

/-!
# Tests for `BoxWienerFourier3D` (W6g′ starters: box Fourier facts)
-/

namespace MathlibExtTest.Analysis.Scattering.BoxWienerFourier3D

open MathlibExt.Analysis.Scattering.BoxWienerFourier3D
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3)
open MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D (cM)
open scoped SchwartzMap

/-- The cM-finiteness facts in the form `absorb_bound_D0'` consumes. -/
example (f g : 𝓢(E3, ℂ)) : cM (FourierTransform.fourier ⇑f) ≠ ⊤ ∧
    cM (FourierTransform.fourier ⇑g) ≠ ⊤ := ⟨cM_fourier_ne_top f, cM_fourier_ne_top g⟩

/--
info: 'MathlibExt.Analysis.Scattering.BoxWienerFourier3D.fourier_mul_eq_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fourier_mul_eq_conv

/--
info: 'MathlibExt.Analysis.Scattering.BoxWienerFourier3D.fourier_schwartz_mul_eq_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fourier_schwartz_mul_eq_conv

/--
info: 'MathlibExt.Analysis.Scattering.BoxWienerFourier3D.fourier_D0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fourier_D0

/--
info: 'MathlibExt.Analysis.Scattering.BoxWienerFourier3D.fourier_lineDeriv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fourier_lineDeriv_apply

/--
info: 'MathlibExt.Analysis.Scattering.BoxWienerFourier3D.wienerW_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms wienerW_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.BoxWienerFourier3D.cM_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cM_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.BoxWienerFourier3D.cM_fourier_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cM_fourier_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.BoxWienerFourier3D.cM_fourier_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cM_fourier_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.BoxWienerFourier3D.cM_dV_fourier_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cM_dV_fourier_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.BoxWienerFourier3D.absorb_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms absorb_unique

/--
info: 'MathlibExt.Analysis.Scattering.BoxWienerFourier3D.cube_le_needs_16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cube_le_needs_16

end MathlibExtTest.Analysis.Scattering.BoxWienerFourier3D
