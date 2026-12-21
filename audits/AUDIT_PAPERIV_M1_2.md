> Release copy: absolute paths were made package-relative and internal build identifiers were replaced by neutral names ("build 1", ..., "build 7", numbered in chronological order; not every build is cited); the content is otherwise unchanged. File versions and line numbers cited here are those audited, which predate the fixes listed in the corresponding response.

# AUDIT PaperIV M1 #2: delta audit (Paper IV Theorem 1.3, Table 2)

Auditor: the same independent auditor as `AUDIT_PAPERIV_M1_1.md`. Date: 2026-12-21. Read-only: no builds, and no
search prompts containing our text.

Baseline: the sources I audited in #1 are identical to the pushed sources of build 3. Each changed file was diffed against
that baseline.
Current sources: the source tree. Their 14 hashes match the output of build 4 (`RESULTS.txt`) (`sha256sum -c`: all OK), and
`diff -r` between the pushed sources of build 4 and the source tree shows no differences.

## Verdict: **PASS**

**Counts: MUST 0, SHOULD 1, NOTE 6.**

All SHOULD items from #1 (S1, S2, S3) are resolved, as are notes N1 and N4. The new statements in
`Table2.lean` and `sharpEx_MRk_eq` faithfully transcribe Table 2 and line 484. One new docstring wording issue
(D-S1) remains: for the `d = 3, 4` rows, the minimising `e` is described as part of each statement but appears
only in the proof.

## What changed (verified by diff against the pushed sources of build 3)

| File | Change | Code change? |
|---|---|---|
| MultilinDefs, Cdq, Thm13PR, Thm13Part2 | Docstrings: line references re-pointed; Thm13PR gains the `Mmax` argument; Thm13Part2 gains the padding paragraph; Cdq points to Table2 | **No** (comment lines only) |
| Thm13Part1 | Docstrings re-pointed; `n_i ≥ 1` added to the `sharp_at_q_succ` doc; new `sharpEx_MRk_eq` | New theorem only |
| Table2 (new) | `DMZ`, `DMZ_two_pos_iff`, `binom_ineq`, `two_pow_le_Cdq`, `two_pow_le_CMZ`, `ext_min_aux`, 8 `IsLeast` theorems, `table2_decimals` | New module |
| AxPaperIV | Imports Table2; 19 new `#print axioms` (87 → 106) | — |
| Nonvanish, RankMinor, TensorRanksII/* | unchanged | — |

## Status of the #1 findings

| #1 item | Status | Evidence |
|---|---|---|
| S1(a) Table 2 rows `d = 3, 4` | **Resolved** | `table2_d3q2_ours/MZ`, `table2_d4q2_ours/MZ` |
| S1(b) minimality over `e` | **Resolved** | 8 `IsLeast` theorems (see the faithfulness section below) |
| S1(c) extension-field PR bounds | **Resolved** (listed as not formalized) | Table2.lean:23–26. The description (Lemma 5.7, CR invariance, `PR_le_Cdq` over `F_{q^e}`) is accurate |
| S1(d) MZ needs `q ≥ 6` at `d = 2` | **Resolved** | `DMZ_two_pos_iff` (`q ≥ 1`; the hypothesis is needed because `D^{MZ}_2(0) = 3 > 0`) |
| S1(e) `MRk = q` in the sharpness example | **Resolved** | `sharpEx_MRk_eq : MRk (sharpEx …) = card F`, matching line 484 ("so MRk_{F_q}(M) = q < q + 1"). The witness point (`x_{1,2} = 0`, all other variables `1`) is correct: only the `c = 0` entry vanishes |
| S2 line references | **Resolved** | Every `main.tex` reference in all 8 PaperIV modules checked against the final `main.tex` (list below) |
| S3 `Mmax` universe justification | **Resolved** | Thm13PR:16–26 gives the countable-algebraically-closed-subfield and filtration-lemma argument, and says `Mmax = M(r)` is not formalized and only `Mmax_le` is proved. See D-N2 for a wording point |
| N1 padding | **Resolved** | Thm13Part2:26–29 matches my suggested argument |
| N4 `n_i ≥ 1` in the doc | **Resolved** | Thm13Part1:97 |

Line references checked against Paper IV `main.tex` (all now correct):
- 68–72, 68, 70, 71, 72 (definitions)
- 114 (`M(r)`), 133 (`δ_M`), 139, 139–143, 143
- 144–151, 144–156, 146 (`D_d`), 150 (`C_d`), 152, 152–154, 152–155, 156
- 160 (extension remark), 476, 478, 480–484, 482, 484, 486–518, 486–525, 488 (`M[p_S]`), 492–496
- 502–507 (binomial identity), 520–546, 527–546, 536–541 (`d = 2` rows)

Paper III lines 65 (abstract `M(r)`) and 80 (`crk`, `ncrk(L) := ncrk_{F̄}(L)`) are also correct.

## Faithfulness of the new statements

**`IsLeast` reading of "min_e e·C_d(q^e)".** Each theorem states
`IsLeast {x | ∃ e : ℕ, 1 ≤ e ∧ 0 < D(q^e) ∧ x = e · C(q^e)} v`. Here `D, C` are `Dd, Cdq` for the
Theorem 1.3(2) column and `DMZ, CMZ` for the MZ column. This is the right reading:
- By MZ Lemma 5.7, `PR_{F_q} ≤ e·PR_{F_{q^e}}`, and CR is invariant under extension. So the bound
  `e·C(q^e)·CR` is available exactly for the `e ≥ 1` at which the base theorem applies over `F_{q^e}`, i.e.
  `D(q^e) > 0`.
- `e = 1` (the direct case) is included, and `e = 0` (no field) is excluded.
- Strict positivity matters: `D_2(3) = 0`, so `e = 1` at `q = 3` is correctly excluded.
- The MZ column's admissibility condition `DMZ > 0` is the table's "dashes indicate D^MZ ≤ 0".

**Values and `e`.** I recomputed all eight minima with exact rationals over `e = 1..39`:

| Row / column | Lean value | proof witness `e` | Table `e` | argmin unique? | runner-up |
|---|---|---|---|---|---|
| d=2, q=2, ours | 84/5 | 3 | 3 | yes | 18.462 |
| d=2, q=2, MZ | 3600/163 | 4 | 4 | yes | 23.018 |
| d=2, q=3, ours | 32/3 | 2 | 2 | yes | 13.000 |
| d=2, q=3, MZ | 1352/95 | 3 | 3 | yes | 16.848 |
| d=3, q=2, ours | 63504/1133 | 6 | 6 | yes | 56.613 |
| d=3, q=2, MZ | 114709448/1755769 | 7 | 7 | yes | 67.632 |
| d=4, q=2, ours | 2122416000/14756081 | 8 | 8 | yes | 143.883 |
| d=4, q=2, MZ | 1402645919472/8669996473 | 9 | 9 | yes | 164.293 |

All values equal the exact minima, and all witnesses match the table. The tail bound `ext_min_aux` with
`two_pow_le_Cdq/CMZ` (`C ≥ 2^d`, hence `e·C ≥ e₀·2^d ≥ v` for `e ≥ e₀`) is a sound reduction to finitely many
`e`, and it is proved.

**`table2_decimals`.** Strict `|v − printed| < 0.0005` is sufficient for correct three-decimal rounding. It
covers 22.086, 14.232, 56.049, 65.333, 143.833, 161.782, 16.800 and 10.667. The docstring lists exactly these
values (see D-N3).

**`DMZ_two_pos_iff`.** `D^{MZ}_2(q) = q² − 6q + 3` has roots `3 ± √6 ≈ 0.55, 5.45`. So for `q ≥ 1`, positivity
is equivalent to `q ≥ 6`. This matches the "q ≥ 4 vs. q ≥ 6" note (with `Dd_two_pos` for the other half).

## Findings

### SHOULD

**D-S1. For the `d = 3, 4` rows, the minimising `e` is described as part of the statement but is only a proof
witness.**
*Where:* Table2.lean:16–18 (the module docstring says "`IsLeast` states that the given value is the minimum …,
attained at the `e` printed in the table"), and the theorem docstrings at Table2.lean:159, 170–171, 183–184,
196–197 (e.g. "`min_e e C_3(2^e) = 6 C_3(64) = 63504/1133`").
*Issue:* `IsLeast S v` asserts only `v ∈ S` (with some `e`) and `v ≤ S`. The `e` (6, 7, 8, 9) is chosen inside
the proof (`refine ⟨⟨6, …⟩, …⟩`) and does not appear in the statement. For the `d = 2` rows, the equalities
`3·C_2(8) = 84/5`, `2·C_2(9) = 32/3`, `4·C^{MZ}_2(16) = 3600/163` and `3·C^{MZ}_2(27) = 1352/95` are in
`Cdq.table2`, so there the link is at statement level. For `d = 3, 4` it is not. The table's `e` column is a
claim of the paper. I verified it numerically (all argmins are unique), but the Lean statements do not
record it.
*Fix:* Add a conjunct to each `d = 3, 4` theorem, e.g. `∧ (63504/1133 : ℝ) = 6 * Cdq 3 (2^6)` (and likewise
`7·CMZ 3 (2^7)`, `8·Cdq 4 (2^8)`, `9·CMZ 4 (2^9)`), or extend `Cdq.table2`. Alternatively, reword the
docstrings to "the minimum (attained at `e = 6`, witness in the proof)". Optionally also state uniqueness of
the argmin.

### NOTE

**D-N1.** Table2.lean:14–15: the module bullet "both constants are at least `2^d` wherever their denominators
are positive" omits the side conditions `q ≥ 1` (and `d ≥ 1` for `CMZ`) that the lemma statements carry. The
`q ≥ 1` condition is genuinely needed: `Dd 2 0 = 3 > 0` but `Cdq 2 0 = 4/3 < 4`. These are auxiliary lemmas and
`q = 0` is not a field size, so this is cosmetic. Fix: add "(for `q ≥ 1`)".

**D-N2.** Thm13PR:21–24: "by Paper III's filtration lemma (minimal compression size is invariant under field
extension) it has the same `crk` and `ncrk`". The filtration lemma gives invariance of `ncrk`. Invariance of
`crk` is the elementary invariance of generic rank (nonvanishing minors). This is a wording point only; the
argument is correct.

**D-N3.** `table2_decimals` does not check the MZ `d = 2, q = 8` printed value `10.316`. The value is correct:
`196/19 = 10.3158`, and the exact value is in `Cdq.table2`. The docstring lists exactly which roundings are
checked, so this is not an overclaim. `14.400` and `5.600` are exact via `Cdq.table2`.

**D-N4.** Build evidence (build 4):
- All 14 targets `rc=0`, with empty `.out` files (no warnings) apart from AxPaperIV.
- `PaperIVCheck_AxPaperIV.out` has 106 lines, all within `[propext, Classical.choice, Quot.sound]`.
  `Var` and `modeWt` use no axioms; `one_le_pow_aux` uses only `[propext]`.
- Hashes match the work tree, and the pushed sources of build 4 are byte-identical to the source tree.
- A grep for `sorry`, `admit`, `axiom`, `native_decide`, `decide`, `implemented_by`, `extern`, `unsafe`,
  `opaque` and `set_option` over `PaperIV/` and `PaperIVCheck/` finds nothing.

**D-N5.** The statements of `MZ_Lemma52`, `MZ_Schur`, `PaperIII_Thm13`, `PR_le_Cdq`, `PR_le_d2`,
`PR_consequences`, `MRk_eq_CR`, `sharp_at_q_succ` and all of `Cdq.lean` are unchanged; the diffs touch comments
only. The #1 conclusions on them therefore stand.

**D-N6.** `sharpEx_MRk_eq` has the same side conditions as `sharp_at_q_succ` (`0 < d`, `∀ i, 0 < n i`,
`2 ≤ n_1`), which are what the example needs. Together with `sharp_at_q_succ`, it gives the paper's full
"`CR = q + 1`, `MRk = q`".
