> Release copy: absolute paths were made package-relative and internal build identifiers were replaced by neutral names ("build 1", ..., "build 7", numbered in chronological order; not every build is cited); the content is otherwise unchanged. File versions and line numbers cited here are those audited, which predate the fixes listed in the corresponding response.

# Response to AUDIT_PAPERIV_M1_2 (delta audit, the PaperIV record M1)

Delta audit verdict: PASS, with MUST 0, SHOULD 1 and NOTE 6. All of AUDIT_PAPERIV_M1_1's items were confirmed resolved.

| Item | Action |
|---|---|
| D-S1 `e` not in the d = 3, 4 statements | All eight extension-row theorems now begin with the conjunct `(value : ℝ) = e * C(q^e)` at the table's `e` (3, 4, 2, 3, 6, 7, 8, 9), followed by the `IsLeast` statement. The module docstring now describes that form. |
| D-N1 `q ≥ 1` in the module bullet | Added "for `q ≥ 1` (and `d ≥ 1` for `CMZ`; the bound fails at `q = 0`, e.g. `C_2(0) = 4/3`)". |
| D-N2 crk vs ncrk invariance | The Thm13PR docstring now credits crk invariance to the minor argument and ncrk invariance to Paper III's filtration lemma. |
| D-N3 `10.316` | `table2_decimals` now also checks `72/5 = 14.4` and `|196/19 − 10.316| < 5·10⁻⁴`. |
| D-N4..N6 | No action needed. |

Clean rebuild (build 5), in a fresh olean root:
- 14/14 modules rc=0, 0 warnings.
- AxPaperIV: 106/106 entries within `[propext, Classical.choice, Quot.sound]`.
- 14/14 pushed sources match the work tree by sha256.
- 0 occurrences of sorry, admit, axiom or native_decide.

Old versions of the changed files are in an internal archive (20261221T045441Z).
