> Release copy, redacted by hand: internal paths and internal names of builds, folders and project lanes were replaced by plain descriptions; the content is unchanged. Line numbers refer to the release copy that was audited, before the fixes listed in the response.

# Response to the final audit of the unified Paper IV Lean v1 release copy

Audit verdict: PASS-with-fixes (MUST 1, SHOULD 6, NOTE 10). None of the findings concerns the mathematics or any
`.lean` file. The Lean sources, `build_final/` and every source hash are unchanged; only documentation and the
redacted audit copies were regenerated.

| Item | Action |
|---|---|
| M1 internal build-unit id in a bridge audit copy | Removed ("an earlier build"). The redaction scan now also checks for long hex identifiers outside the hash tables. |
| S1 headline universe | README: "with `F` and the matrix index types `a b` in `Type`". |
| S2 `PR < 2^d k` | README: "for `d ≥ 2` and `2 ≤ k ≤ q`". |
| S3 `H12Base` missing from the hypotheses table | Added, with its status: its `M(9)` clause is proved, which leaves `H12Base'`. |
| S4 bridge audit copies vs. edited bundle READMEs | Each bridge audit copy now opens with a note. The bundle READMEs were edited after the audit (README remarks applied), so the cited bundle SHA256SUMS differ from the vendored bundles. The vendored Lean files are byte-identical to the audited ones. |
| S5 garbled redactions | Fixed throughout: R1/R2 and the working-copy sentences are rephrased as plain prose; builds are now numbered ("build 1" … "build 7") instead of collapsed into one placeholder; archive references no longer leave a stray backtick; "the final `main.tex`" is used where the source named the internal final version. |
| S6 truncated REPORT cells | REPORT now shows each full docstring, with no truncation. |
| N1 `Rigidity4` status | "proved for every infinite `K`". |
| N2 intro | Now names the `O_d(q^{-2})` exception, and a colon introduces the citation. |
| N3 responses | Review row reworded. This audit and this response are shipped. |
| N4 audit file versions | The header note of each PaperIV audit copy says the cited file versions and line numbers are those audited, which predate the fixes listed in the response. |
| N5 awkward placeholders | Rephrased (see S5). |
| N6 "..." cuts in REPORT | Gone (full docstrings). |
| N7 "in build order" | Now "in a dependency order". |
| N8 build options | `VERIFICATION.md` has a "Build procedure" section: the `lean` command line and options, a new empty olean directory, and the prebuilt Mathlib commit. |
| N9 byte-identity claim | Now limited to the Lean sources, matched against the hashes the build recorded; `LICENSE` is described as the Apache-2.0 text. |
| N10 licence of vendored files / "37 files" | README: the vendored files are covered by `LICENSE` (Apache-2.0, also the licence of the MLNC record); `MLNC/` holds all 37 modules of the record's `MLNC/` folder, and the root `MLNC.lean` is not vendored. |

The line numbers in the audit above refer to the copy that was audited, before these fixes.

A delta check by the same auditor confirmed all of the above. It found two further problems, both fixed: the
automatically redacted copy of this audit had been garbled, so this audit and this response are now redacted by
hand; and the note about edited bundle READMEs had also been put on the MZ52 bridge audit copy, where it does
not apply (the bundle hashes cited there are those of the vendored bundle). It also asked that the build
procedure mention Mathlib's dependency packages, and that four phrases in the renumbered audit copies be made
grammatical; both are done.
