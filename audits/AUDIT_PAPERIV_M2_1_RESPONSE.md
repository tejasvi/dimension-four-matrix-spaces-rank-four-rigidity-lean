> Release copy: absolute paths were made package-relative and internal build identifiers were replaced by neutral names ("build 1", ..., "build 7", numbered in chronological order; not every build is cited); the content is otherwise unchanged. File versions and line numbers cited here are those audited, which predate the fixes listed in the corresponding response.

# Response to AUDIT_PAPERIV_M2_1 (the PaperIV record M2: H*_12, Theorem 1.2(1), M(9) ≤ 14)

Audit verdict: PASS-with-fixes. MUST 0, SHOULD 1, NOTE 9. No statement needed changing.

| Item | Action |
|---|---|
| S1 incomplete "not formalized" list (Rig4Final) | Replaced with the full list: the lower bounds `M(9) ≥ 14` (via `X(2,5) ⊕ Alt₃ ⊕ E₁₁`) and `M(10) ≥ 16` (via `X(2,5) ⊕ Alt₃^{⊕2}`); `M(10) ≤ 16`; the exact values and the table at line 119; the remaining base cases (`H12Base'`); the slice-rank consequence (line 125); and the field-extension invariance ([Tom26c, Lemma 2.1]) that relates `H12Base'` over non-closed infinite fields to the paper's `F̄` statement (N4). |
| N1 line 87 → 88 (Rig4Dual) | Fixed in all three places. |
| N2 H12 docstring | `ncrk_le_H12s` is now marked conditional on `H12Base K`. The base cases are stated as upper bounds (`≤`). The docstring points to `Rig4Final.ncrk_le_H12s'` / `Mmax_le_H12s'`, where `crk = 9` is discharged. |
| N3 missing `Mmax_le_H12s'` | Added (Rig4Final): `Mmax r ≤ H*_12(r)` given `H12Base'` over all algebraically closed `K : Type`. |
| N4 Lemma 2.1 not mentioned | Covered in the S1 list. |
| N5 "fits in a 6 × 6 block" | No change. The Lean statement is the paper's own "i.e." form, `d_Q = d_Q^row = 6`. |
| N6–N9 | No action needed. |

**Final clean rebuild:** the output of build 7, in a fresh olean root.
- 35/35 modules rc=0, with 0 warnings and 0 errors.
- AxPaperIV: 204/204 `#print axioms` lines are within `[propext, Classical.choice, Quot.sound]`; 184 use all three.
- 35/35 source sha256 hashes match the work tree.
- 0 occurrences of sorry, admit, axiom or native_decide.

The old versions of the changed files are in an internal archive (20261221T073220Z).
