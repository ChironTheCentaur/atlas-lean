# GNS null kernels and closed null submodules

This contribution adds two MathlibExt modules for a positive complex-linear functional
`τ : A →ₚ[ℂ] ℂ` on a possibly nonunital C-star algebra `A` with a compatible partial
order and star order. Its GNS coefficient map has kernel
`{a : A | τ (star a * a) = 0}`. The kernel is closed in the C-star norm topology and
stable under left multiplication. `gnsNullSubmodule τ` packages it as a
`ClosedSubmodule ℂ A`. For the zero functional, the kernel and closed submodule are
both the full space. The zero algebra is included, and no normalization or nonzero
hypothesis is required.

The contribution exports `NullKernel.lean` and `NullSubmodule.lean`. Their existing
GNS dependencies come from the parent contribution. The accompanying smoke consumer
exercises these interfaces; it is not an additional production module.

`files.jsonl` contains two source/export records. The two `.lean.txt` files under
`source/MathlibExt/Analysis/CStarAlgebra/GNS/` are whole, byte-exact original snapshots.
They retain all author notices and mathematical documentation. Each record binds its
snapshot by SHA-256 and Git blob, and records the source revision
`632b19d0721122e67fcdd66ab75bd37a9f89de86` and documentation revision
`bd599a2704f61645eea9650a5caa8da7f27b9c44`.

Both exports add the required Meta header and retain the original imports,
statements, hypotheses, scalar actions, universes, author notices and zero cases.
The NullKernel proof of ker_toGNS_zero omits one unused iff_true simp argument; its
current proof text therefore differs from the whole original snapshot. Every other
source byte is retained. The preceding header-only export and its complete source-body
preservation remain recorded as historical fields. NullSubmodule still preserves
every original source byte after its header. Only the two GNS exports and their two records belong to
this component. Validation and review are recorded by the pull request checks.
