#!/usr/bin/env bash
# axcheck7.sh <output file> <theorem>: 0 only if the theorem was reported and uses only the three standard axioms.
t=$(tr '\n' ' ' < "$1")
case "$t" in *"error"*) exit 1 ;; esac
case "$t" in *"'$2' does not depend on any axioms"*) exit 0 ;; *"'$2' depends on axioms: ["*) ;; *) exit 1 ;; esac
a=${t#*depends on axioms: [}; a=${a%%]*}
for x in ${a//,/ }; do case "$x" in propext|Classical.choice|Quot.sound) ;; *) echo "unexpected axiom: $x"; exit 1 ;; esac; done
