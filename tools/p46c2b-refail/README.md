# P46-C2B re-emitted tiles (failed at generation on the VMs, 2026-12-11)

Stacked on feat/p46c2b-slab-gluing. Each batch adds `.lean` files at their tree path
(PhyslibExt/CondensedMatter/IsingModel/Criticality/), a per-module SHA256SUMS in tools/p46c2b-refail/sums/, and a
bundle-format manifest in tools/p46c2b-refail/manifests/gcp_manifest_refail_<batch>.json. Modules import the shared
Bootstrap3DEqTableL11S35 / Bootstrap3DHalfPoleSchurCert already on the build tree.
Emitter: tools/p46c2b-emitters b203bbd + run_refail.py; certs data/p46c1-cert-results c7fdc6d (+ seam certs in tools/p46c2b-refail/certs/).
Not yet Lean-built: each batch still needs scripts/check.sh with a planted control.
Verify: for f in tools/p46c2b-refail/sums/*.SHA256SUMS; do (cd PhyslibExt/CondensedMatter/IsingModel/Criticality && sha256sum -c --quiet ../../../../$f); done
