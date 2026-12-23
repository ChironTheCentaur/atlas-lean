# Build record of the generated ExtraTab modules (cloud, lake env lean, 2026-12-23)

| module | sha256 | build | #print axioms tab_FB_psd, tab_sym |
|---|---|---|---|
| X_N22_m5 | `b8811eb705d91b724b91d558fd6489590f730a4e2a4b8fe7d878608903c4f1aa` | exit 0 | std (2 of 2) |
| X_28_20_m6 | `3a1adac5380d94575c603c5c7ca5a3c3aabbee06dbdb6d487c871148d05ebd7e` | exit 0 | std (2 of 2) |
| X_28_20_m7 | `817bed2273ea1a2f5e7eb2ccf8922364a087b443d6bf5ff22d0ba3becd38e874` | exit 0 | std (2 of 2) |
| X_28_20_m8 | `3463e3c92e77d7a1cfd00748ba6a7c6f1954e7bf2dc0c8a17bf1cd4d3f18d4a9` | exit 0 | std (2 of 2) |

Plants (generated from pairs/28-20/m6.json with `gen_extra.py ... cong|sym`; each must fail):

- cong: `c5542d1c8de77f1aa0b76bb4fecc20ab38e9c670b283d4b624c792af1828aaf9`, build exit 1, 1 error(s): error: Tactic `decide` proved that the proposition
- sym: `b11cbc206ed04b0ddce62d9e13539493dffffd10092d5a463a92fa80d0391da7`, build exit 1, 2 error(s): error: Tactic `decide` proved that the proposition

The axiom audit ran on copies of the modules with `#print axioms` appended before the final `end`; the module bytes above are the ones that ship.

## 28-20 base tables (FileTab) and side conditions

`gen_data_rootb.py` = BB7-T2e `gen_data.py` with `marked.Certificate` replaced by the fixed-steps checker's `ExtraCertificate` (the base part only is used). `sideconds_2820.json`: ubar = the file's h (c_r = 0, so lamS = 1). Self-check (Lean mirror == lamS*(rows0 + upper) of the deposit's step (c)) printed OK for 3 pairs, 4 triples on each file.

| module | sha256 | build |
|---|---|---|
| F28_20_m6 | `abaad97594fdd29681268d35e6353c74fccd879d364fa868e07cf43c01168ce3` | exit 0 |
| F28_20_m7 | `2bd8989677dbd7536034e48d54c19b6240fedc1dfa8bf9d11a2e0fca057f8b24` | exit 0 |
| F28_20_m8 | `66e1a703868d6d46658740e182db0c2b497d090a28900234c86434f163f5a384` | exit 0 |
| Side2820 | `21d4d6998bf2f4c2ff129d5138301722e6df5dec6e1f00da5aa341db5de5b654` | exit 0 |

Side2820: stepH <= ubar <= 1, 0 < ubar, caps and slopes for the three conjuncts of Cert2820F (step parameters cut from ExplicitCertificates.lean); 9/9 audited theorems std axioms. Plants: `h` (file h of class 0 of m6 written as 0) fails 2 theorems; `b` (b[1][1] of m8 lowered by 0.1) fails caps_m8.
