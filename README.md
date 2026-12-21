# PaperIV — Lean 4 companion record (version 1)

Lean 4 / Mathlib formalization of Theorem 1.3 (except the `O_d(q^{-2})` form of the remainder of `C_d(q)`),
Theorem 1.2(1), the bound `M(9) ≤ 14` and the `H*_12` statements of Theorem 1.2(2) of the paper:

> Tejasvi Singh Tomar, *Improving the 5/3 Bound for 4-Dimensional Matrix Spaces, Rank-4 Rigidity, and
> Sharper Finite-Field Multilinear Partition-Rank Bounds* (2026). Zenodo `10.5281/zenodo.25468760`.

References of the form "line N" point to lines of the paper's LaTeX source `main.tex`. "[Tom26c]" is the
companion paper on multilinear non-commutative rank (Zenodo `10.5281/zenodo.25458155`); "[MZ26]" is
Moshkovitz–Zhu, arXiv:2603.11038.

License: Apache-2.0 (see `LICENSE`).

## Headline results

Over every finite field `F = F_q`, with `F` and the matrix index types `a b` in `Type`, and with no named
hypotheses:
* **Theorem 1.3(1)**:
  - `MRk_eq_CR`: `MRk_{F_q}(M) = CR(M)` whenever `CR(M) ≤ q`.
  - Sharpness at `q + 1`: `sharp_at_q_succ`, `sharpEx_MRk_eq`.
  - `PR_consequences_uncond`: `PR = 1` at `k = 1`; `PR ≤ 4k − δ_M(k)` (`d = 2`); `PR ≤ 2^d k − d δ_M(k)`
    (`d ≥ 3`); `PR < 2^d k` for `d ≥ 2` and `2 ≤ k ≤ q`.
* **Theorem 1.3(2)**:
  - `PR_le_Cdq_uncond`: `PR(M) ≤ C_d(q) CR(M)` whenever `D_d(q) > 0`.
  - `PR_le_d2_uncond`: `PR ≤ 4(q−1)/(q−3) CR = (4 + 8/(q−3)) CR` for `d = 2`, `q ≥ 4`.
  - The constants, the halved leading `1/q` coefficient, and all of Table 2.

Over every infinite field, with no named hypotheses:
* **Theorem 1.2(1)**: `rank4_rigidity`. `crk Q = 4` and `ncrk Q = 6` imply `d_Q = d_Q^row = 6`.
* **`M(9) ≤ 14`**: `ncrk_le_14`, `Mmax_nine_le`.

Also: the closed form of `H*_12` (`H12s_closed`), and `M(r) ≤ H*_12(r)` (`ncrk_le_H12s'`) from the four
remaining base cases (the named hypothesis `H12Base'`).

## Status

| | |
|---|---|
| Toolchain | Lean `v4.35.0` (`lean/lean-toolchain`) |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Modules | 89. Library: 25 `lean/PaperIV/*.lean` (namespace `PaperIV`); 10 `lean/TensorRanksII/Ncrk*.lean` (namespace `TensorRanksII`, byte-identical to the corresponding modules of the published TensorRanksII Lean record version 2); 16 `lean/Bridge/*.lean` and 37 `lean/MLNC/*.lean` (vendored, see "Attribution"). Check: 1 module, `lean/PaperIVCheck/AxPaperIV.lean`. |
| Build | clean from-scratch build into an empty olean directory: 89/89 modules compiled, 0 errors, 0 warnings (`build_final/`) |
| Axioms | all 210 `#print axioms` lines depend only on `[propext, Classical.choice, Quot.sound]` or a subset (see `VERIFICATION.md`). They cover every `PaperIV` declaration, the three bridge theorems and the premise-free forms of Theorem 1.3. |
| Forbidden constructs | no `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque` |
| Review | independent statement-faithfulness audits of the `PaperIV` modules (three passes, with responses), independent proof audits of the three bridges, and a final audit of this release copy (with response); all in `audits/` |

## Attribution

`lean/MLNC/` is the Lean library of the MLNC Lean record (Zenodo concept `10.5281/zenodo.25468399`). It holds
all 37 modules of that record's `MLNC/` folder, byte-identical to its version 2 (`10.5281/zenodo.25475235`). The
record's root import file `MLNC.lean` is not vendored.

`lean/Bridge/` comes from that record's author. It derives three results from that library and from Mathlib,
which in this record were first taken as the named hypotheses `PaperIII_Thm13`, `MZ_Lemma52` and `MZ_Schur`:
* `MLNCBridge.PaperIII_Thm13_holds` (`Bridge/Iface`, `Encode`, `Mmax`, `Main`). It translates between the
  polynomial `𝓜_d`-matrices used here and the coefficient arrays of the MLNC library, and proves
  `MLNC.Mmax ≤ PaperIV.Mmax`.
* `MZBridge.MZ_Lemma52_holds` (`Bridge/MZIface`, `Dkss`, `Order`, `MZGlue`, `MZMain`). It uses a multiplicity
  Schwartz–Zippel lemma.
* `MZSBridge.MZ_Schur_holds` (`Bridge/MZSIface`, `MZSDomain`, `MZSInit`, `MZSRank`, `MZSPrAux`, `MZSPr`,
  `MZSMain`). It uses a power-series Schur complement.

Both directories are vendored unchanged and are covered by `LICENSE` (Apache-2.0, the licence of the MLNC record
too). The independent proof audits of the three bridges are in `audits/` (`AUDIT_BRIDGE_*`).

## Building

The recorded build compiled each file directly with `lean` (single-threaded, options
`-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false`) against a prebuilt Mathlib at the
commit above. It ran in the dependency order listed in `lean/BUILD_ORDER.txt`: 37 waves of at most four
files, each wave depending only on earlier ones.

`lean/lakefile.toml` is provided for convenience (`lake exe cache get && lake build`), but the recorded
build did not go through Lake.

## What is formalized

"Named hypothesis" means a cited result taken as an explicit premise (a `Prop`-valued definition) of the
theorems that use it.

### Conventions
- **`𝓜_d`-matrices** (`MultilinDefs.lean`) are matrices over `MvPolynomial (Var n) F` with
  `Var n = Σ i : Fin d, Fin (n i)`, and every entry multilinear in the `d` blocks (`IsMdMatrix`).
  - `CR` is the rank over the fraction field.
  - `MRk` is the maximum rank over all `F`-points.
  - `PR` is the partition rank: the `sInf` over decompositions into outer products `u(x_S) v(x_{[d]∖S})ᵀ`.
    `exists_hasPRDecomp` shows that this set is nonempty.
  - `pevalM S p M` is the partial evaluation `M[p_S]`.
- **Matrix spaces** use the TensorRanksII definitions: `crk` is the maximum rank over the points of the space
  and `ncrk` is the minimal compression size. Over an infinite field `crk` is the generic rank, so the
  matrix-space results are stated over every infinite field `K`; the paper states them over `F̄`.
- **`d_Q` and `d_Q^row`** (line 88): `d_Q = dQ Q` is the dimension of the span of all images (column-space
  dimension); `d_Q^row = dQrow Q` is the dimension of the span of all row spaces.
- **`M(r)`**, the maximum `ncrk` over spaces with `crk = r` over all fields, is `Mmax r`: the supremum over
  algebraically closed fields `K : Type`. `Thm13PR.lean` explains why this equals the paper's `M(r)`; that
  equality is not formalized.

### Theorem 1.3 (finite-field partition rank), lines 136–158
- **(1)**
  - `MRk_eq_CR`; sharpness `sharp_at_q_succ` (`CR = q + 1`, `MRk ≤ q`) and `sharpEx_MRk_eq` (`MRk = q`).
  - Partition-rank consequences: `PR_consequences`, with the named hypothesis `PaperIII_Thm13`
    ([Tom26c, Theorem 1.3(1)–(2)]), for all universes. `PR_consequences_uncond` has no hypotheses, for
    `F a b : Type`.
  - `two_le_deltaM`: `δ_M(k) ≥ 2`.
- **(2)**
  - `PR_le_Cdq` and `PR_le_d2`, with the named hypotheses `MZ_Lemma52` ([MZ26, Lemma 5.2]) and `MZ_Schur`
    ([MZ26, Definition 4.3, Propositions 4.4–4.5]), for all universes.
  - `PR_le_Cdq_uncond` and `PR_le_d2_uncond` have no hypotheses, for `F a b : Type`.
  - The averaging argument itself is proved in `Thm13Part2.lean`.
- **Constants** (`Cdq.lean`):
  - `C_1(q) = 2`, `D_2(q) = (q−1)(q−3)`, `C_2(q) = 4(q−1)/(q−3)`.
  - The leading `1/q` coefficients: `q(C_d(q) − 2^d) → d 2^{d−1}(2^d − 2)` and
    `q(C^{MZ}_d(q) − 2^d) → d 2^d(2^d − 2)` (`tendsto_Cdq`, `tendsto_CMZ`). `leading_coeff_half`: the first
    is half the second.
- **Table 2** (`Cdq.lean`, `Table2.lean`):
  - All entries.
  - For each extension row and both columns, the value is the exact minimum of `e · C(q^e)` over admissible
    `e ≥ 1`, attained at the printed `e` (`IsLeast`).
  - MZ's `d = 2` threshold `q ≥ 6` (`DMZ_two_pos_iff`) and the printed roundings (`table2_decimals`).

### Theorem 1.2(1) (rank-4 rigidity), line 116
- `rank4_rigidity`, with no hypotheses.
- The proof follows lines 413–430: the six-column case by the type of `R(Q_0)`, the general case by a minimal
  compression `(p, q)`.
- Where the paper uses the `Alt₃` normal form, [Tom26c, Lemma 3.2] and the gcd of `2 × 2` minors, the Lean
  proof uses instead:
  - generic-point rank arguments (`rank_le_of_generic`);
  - the rank-2 structure theorem of the TensorRanksII record;
  - `crk ≤ 1 ⇒ ncrk ≤ 1`.
- `block_RPQ` proves [Tom26c, Lemma 3.1(1)] at `k = 1` (`R P Q = 0`).

### Theorem 1.2(2): `M(9) ≤ 14` and `H*_12`, lines 117–125, 436, 468
- `ncrk_le_14` and `Mmax_nine_le`, with no hypotheses.
- `H12s` (the recursion of line 121), `H12s_closed` (the closed form of line 123, in `ℤ`), `H12s_strictMono`,
  `H12s_values_0_12`, `H12s_values_13_25` (line 468).
- `ncrk_le_H12s'` and `Mmax_le_H12s'`: `M(r) ≤ H*_12(r)`, by the induction of [Tom26c, Lemma 3.1(2)]
  (`ncrk_le_of_rec`).
  - Proved base cases: `r = 4` (TensorRanksII record) and `r = 9` (`ncrk_le_14`).
  - Named hypothesis `H12Base'`: `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16`, `M(12) ≤ 21`.

## Named hypotheses

| Name | Content | Status |
|---|---|---|
| `MZ_Lemma52` | [MZ26, Lemma 5.2] | proved for `F a b : Type` (`MZBridge.MZ_Lemma52_holds`) |
| `MZ_Schur` | [MZ26, Def. 4.3, Props. 4.4–4.5] | proved for `F a b : Type` (`MZSBridge.MZ_Schur_holds`) |
| `PaperIII_Thm13` | [Tom26c, Theorem 1.3(1)–(2)], finite-field case | proved for `F a b : Type` (`MLNCBridge.PaperIII_Thm13_holds`) |
| `Rigidity4` | Theorem 1.2(1) over `K` (index types in `Type`) | proved for every infinite `K` (`rigidity4_holds`) |
| `H12Base` | the five base cases `M(5) ≤ 7`, `M(8) ≤ 13`, `M(9) ≤ 14`, `M(10) ≤ 16`, `M(12) ≤ 21` | premise of `ncrk_le_H12s`, `Mmax_le_H12s`; its `M(9)` clause is proved (`ncrk_le_14`), which leaves `H12Base'` |
| `H12Base'` | `M(5) ≤ 7`, `M(8) ≤ 13`, `M(12) ≤ 21` ([Tom26c]) and `M(10) ≤ 16` (Theorem 1.2(2)) | open; premise of `ncrk_le_H12s'`, `Mmax_le_H12s'` |

## Not formalized
- **Theorem 1.1.**
- **Theorem 1.2(2), beyond the items above:**
  - the lower bounds `M(9) ≥ 14` and `M(10) ≥ 16`;
  - the upper bound `M(10) ≤ 16`;
  - the exact values and the table at line 119;
  - the slice-rank consequence at line 125;
  - the four base cases of `H12Base'`.
- **The remainder of `C_d(q)`** (line 156): its `O_d(q^{-2})` form is not proved. Only the limit of
  `q(C_d(q) − 2^d)`, i.e. an `o(1/q)` remainder, is proved.
- **The partition-rank inequalities over `F_2` and `F_3`** (line 160): only their constants are verified.
- **`Mmax` and field extensions:** the equality of `Mmax` with the paper's `M(r)`, and the field-extension
  invariance of `ncrk` ([Tom26c, Lemma 2.1]).

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the
work and takes full responsibility for its content. The audit reports in `audits/` are independent
readings of the Lean sources against the paper by AI agents that did not write the code.

## Contents

| Path | |
|---|---|
| `lean/` | Lean sources, `lean-toolchain`, `lakefile.toml`, `BUILD_ORDER.txt` |
| `build_final/` | output of the recorded clean build (`RESULTS.txt` with per-module exit codes and source hashes, one `.out` file per module) |
| `audits/` | independent audits and responses |
| `REPORT.md` | declaration-by-declaration map of the `PaperIV` modules |
| `VERIFICATION.md` | checks run on this release copy |
| `SHA256SUMS` | SHA-256 of every file |
