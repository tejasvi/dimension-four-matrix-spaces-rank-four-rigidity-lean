# Response to the audit of version 3 of the PaperIV Lean record

The audit (`AUDIT_P4V3.md`) found the version-3 Lean content correct (sections (a)–(d): PASS, with one optional nit in
(a)) and made four documentation findings in (e). All five findings are applied. The Lean changes are confined to
docstrings and the new check module; a new clean build of all 142 modules followed (see below).

| # | Finding | Action |
|---|---|---|
| A1 | `CdqRem.lean` cites line 156 for the remainder of [MZ26, Lemma 5.6]'s constant; the expansion is at line 524. | Applied. The module title now cites lines 156 and 520–525; the `CMZ_rem` bullet of the module docstring and the `CMZ_rem` docstring cite line 524. Docstrings only. |
| E1 | "cover every `PaperIV` declaration" was false: 3 definitions and 9 lemmas of the new modules had no `#print axioms` line. | Applied by adding the twelve lines: `lean/PaperIVCheck/AxThm13Ext.lean` now prints all 33 declarations of `ExtField.lean` and `CdqRem.lean`, and its docstring says "every declaration". The release description now counts 271 axiom lines (210 + 28 + 33). |
| E2 | The module docstrings of `Cdq.lean` and `Table2.lean` (which stay byte-identical) are stale and were not flagged. | Applied. A sentence at the end of "What is new in version 3" in the release description, and the declaration map header, say that these docstrings describe versions 1–2 and that `CdqRem.lean` and `ExtField.lean` supersede them. |
| E3 | The declaration map header called two different pairs of sections "the last two sections". | Applied. `NoNamedInput.lean` and `AnyFieldSR.lean` are now marked "(version 2)"; only `ExtField.lean` and `CdqRem.lean` are called the last two sections. |
| E4 | The `d ≥ 1` assumption of `PR_le_ext_Cdq`, `PR_le_ext` and `PR_le_prime_ext` was not mentioned. | Applied in both places of the release description. |

## Rebuild

After these changes, a new clean build of all 142 modules into an empty olean directory was run (`build_final/` of the
release). All version-2 files are still byte-identical, and the only changed Lean files are `PaperIV/CdqRem.lean`
(docstrings) and `PaperIVCheck/AxThm13Ext.lean` (twelve added `#print axioms` lines and its docstring).
