# Completed tensor-operator API source snapshots

The five new MathlibExt modules provide continuous bilinear completed tensor
operators, rank-one and compact tensor operators, compact-map transport, and
an algebraic nonunital star action on the Hilbert tensor completion. Scalars
and factor universes are independent. Zero and incomplete factors are allowed
where stated; compactness and adjoint results retain their completeness hypotheses.
The separately recorded Basis module makes six new production modules in this split,
with one existing OperatorFaithfulness caller. The initial split included three consumers.

Six readable original snapshots preserve the exact source bytes of the five
new modules and the existing OperatorFaithfulness refactor. Five new current
provenance rows are in files.jsonl. The Basis module has its own whole original
snapshot and single export record under kernel-spectral-tensor-apis.

The caller keeps its preceding original archive and refactor history. Its historical
operator-measure ledger records export 78c8972d, and the current-review overlay records
composed export 66266b0c. The current caller retains the BilinearMap import and bilinear
lift implementation together with the parent's mathematical docs; the two hashes
identify successive forms of that source.

Exports add the Atlas copyright header and mathematical module introductions.
The current OperatorAlgebra multiplication theorem uses the section H/K variables
and applies to incomplete factors, because its proof does not use completeness.
Its star and nonunital star-homomorphism declarations retain complete-factor
hypotheses. The multiplication proof and all operator constructor values are
unchanged. CompactMap replaces a brittle instance-projection path in its tensor
induction add proof by a typed continuous-linear-map equality and coe_add.
Its public types and compact-operator values are unchanged. Basis removes an
unsupported scalar-specialization sentence from its introduction; its public
basis construction and declaration documentation are unchanged.

The current rows record these adaptations and preserve the original source hashes
and snapshot references. Their preceding exported hashes and records describe
historical source forms. Original author notices and whole source snapshots remain
exact. Consumer changes are documented by the pull request.
