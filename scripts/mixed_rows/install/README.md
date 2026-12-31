# Installing the VM's mixedA/mixedB build (vmq-1231)

The spot VM built the 870-module closure at c22526abffcb (gate PASS, 8/8 plants red; `VERDICT_vmq-1231.txt`,
copied from jaswal-sp4-data claude/project-thread-bf16ef @ 7613a6c77469 `mixed/`). Files here, all machine copies:
`OLEANS.sha256` (the VM's record, 3012 files = 502 modules x 6), `CLOSURE.txt` (the VM's all_order.txt),
`TAR.sha256` (sha256 + size of `mixed-oleans.tar.zst`, cut from the VM's README).

`install_mixed.sh OLEAN_TAR [REPLAY_TAR]` checks the tree holds the pinned closure bytes, stages the rows, checks
both archives, installs without overwriting, then asks Lake to replay the two test twins (`--no-build` exit 0),
shows that a hidden `.olean.hash` turns that red, and re-elaborates both twins (axiom pins).

Lake needs more than the `.olean*` files to replay a module. Tested here on one row module: with `.olean*` only,
`lake build --no-build` exits 3; it exits 0 once `.ilean`, `.ir`, `.ir.sig`, `.trace` (with their `.hash` files)
and `ir/<m>.c.hash` + `ir/<m>.c` are present, and an empty `.c` is enough. So REPLAY_TAR = those files for the same
502 modules, from the VM's tree, with a SHA256SUMS of paths relative to the repository root.
Without it the script stops with exit 2 after installing the oleans.
