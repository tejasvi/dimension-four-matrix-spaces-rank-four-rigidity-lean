> Release copy: absolute paths were made package-relative and internal build identifiers were replaced by neutral names ("build 1", ..., "build 7", numbered in chronological order; not every build is cited); the content is otherwise unchanged. File versions and line numbers cited here are those audited, which predate the fixes listed in the corresponding response.

# Response to AUDIT_PAPERIV_M1_1 (the PaperIV record M1, Paper IV Theorem 1.3)

Audit verdict: PASS, with MUST 0, SHOULD 3 and NOTE 10. All three SHOULD items are addressed below, along with N1 and N4.
Clean rebuild after the fixes: the output of build 4, in a fresh olean root.
- 14/14 modules rc=0, 0 warnings, 0 errors.
- AxPaperIV: 106/106 entries within `[propext, Classical.choice, Quot.sound]` (103 use all three; `Var`, `modeWt` and `one_le_pow_aux` use fewer).
- 0 occurrences of sorry, admit, axiom or native_decide.
- The pushed sources match the work tree (14/14 sha256).

| Item | Action |
|---|---|
| S1(a) Table 2 rows `d = 3, 4` | New `PaperIV/Table2.lean`: `table2_d3q2_ours` (63504/1133, e = 6), `table2_d3q2_MZ` (114709448/1755769, e = 7), `table2_d4q2_ours` (2122416000/14756081, e = 8), `table2_d4q2_MZ` (1402645919472/8669996473, e = 9); `table2_decimals` checks the printed roundings 56.049 / 65.333 / 143.833 / 161.782 (and 22.086, 14.232, 16.800, 10.667) to within 5·10⁻⁴. |
| S1(b) minimality of `e` | Every extension row and column is stated as `IsLeast {e · C(q^e) : e ≥ 1, denominator(q^e) > 0} value`. The proof uses `two_pow_le_Cdq` / `two_pow_le_CMZ` (both constants are ≥ 2^d where defined; `binom_ineq` gives this for `C_d`) to cut the search to finitely many `e`, then checks those `e` exactly. This covers all 8 cells of the four `(ext.)` rows. |
| S1(c) extension-field PR inequalities | Listed as **not formalized** in the Table2 module docstring. They would need MZ Lemma 5.7 and CR invariance under field extension; only the constants are verified. |
| S1(d) MZ's `q ≥ 6` threshold | `DMZ_two_pos_iff`: for `q ≥ 1`, `D^{MZ}_2(q) > 0 ↔ 6 ≤ q`. |
| S1(e) `MRk = q` in the sharpness example | `sharpEx_MRk_eq` (Thm13Part1): `MRk (sharpEx …) = card F`. At the point with `x_{1,2} = 0` and every other variable `1`, exactly the `c = 0` diagonal entry vanishes. |
| S2 stale line references | Re-pointed every reference in MultilinDefs, Thm13PR, Thm13Part2, Cdq and Thm13Part1 to the final `main.tex`; also checked those the audit did not list (e.g. 146/150/152 in Cdq, 139/143 in Thm13Part1/Thm13PR, 486–518 in Thm13Part2). |
| S3 `Mmax` justification | The Thm13PR module docstring now gives the reduction to a countable algebraically closed field (closure of the prime field plus the entries of a basis of `L`), uses Paper III's filtration lemma for invariance of `ncrk` and of the generic `crk`, and says that `Mmax = M(r)` is a mathematical remark that is not formalized (only `Mmax_le` / `two_le_deltaM` are proved). |
| N1 padding | A paragraph was added to the Thm13Part2 module docstring: pad to a common block length with dummy variables; substituting 0 in `[M/A]_p` keeps it an `𝓜_d`-matrix and does not increase CR or PR. |
| N4 docstring | `sharp_at_q_succ` now states "`n_1 ≥ 2` and all `n_i ≥ 1`". |
| N5 `O_d(q^{-2})` | Unchanged: still documented as `o(1/q)` (optional item). |
| N7 build evidence | Cite the output of build 4 (supersedes builds 1 and 3). |

Old versions of every changed file are in an internal archive (timestamps 20261221T0444–0449Z).
