/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov

namespace MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov.tendsto_log_norm_pow_div_of_det_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_log_norm_pow_div_of_det_eq_one

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov.lyapunovExponent_rat_eq_integral_log_sl2SpecRad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lyapunovExponent_rat_eq_integral_log_sl2SpecRad

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov.continuous_lyapunovExponent_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_lyapunovExponent_energy

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov.trace_almostMathieuCocycle_eq_chambersQReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_almostMathieuCocycle_eq_chambersQReal

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov.lyapunovExponent_eq_max_log_of_mem_spectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lyapunovExponent_eq_max_log_of_mem_spectrum

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov.exists_lyapunov_uniform_upper_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_lyapunov_uniform_upper_bound

end MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov
