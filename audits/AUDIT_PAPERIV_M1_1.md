> Release copy: absolute paths were made package-relative and internal build identifiers were replaced by neutral names ("build 1", ..., "build 7", numbered in chronological order; not every build is cited); the content is otherwise unchanged. File versions and line numbers cited here are those audited, which predate the fixes listed in the corresponding response.

# AUDIT PaperIV M1 #1: statement faithfulness of the Paper IV Theorem 1.3 formalization

Auditor: independent (did not write the formalization). Date: 2026-12-21.

Scope: Theorem 1.3 (`thm:finite-field-pr`) of Paper IV
(`main.tex`: statement lines 131–156, proof lines 475–525,
Table 2 lines 527–546), checked against
`lean/PaperIV/{MultilinDefs,RankMinor,Nonvanish,Thm13Part1,Cdq,Thm13Part2,Thm13PR}.lean`,
`lean/PaperIVCheck/AxPaperIV.lean`, `lean/TensorRanksII/{NcrkDefs,NcrkPopcount}.lean`.
Paper III (`the Paper III main.tex`, lines 70–190) was used for `M(r)`, `δ_M`,
crk/ncrk and its Theorem 1.3. For MZ26 I read arXiv:2603.11038v1 (HTML, fetched by ID and saved only as text
under `a private scratch folder`): Section 4.2 (Def. 4.3, Props. 4.4, 4.5) and Section 5 (Lemma 5.2,
Cor. 5.3, Prop. 5.5, Lemmas 5.6, 5.7). I did not run any build. Nothing was typed into a search engine.

Note: `RankMinor.lean` and `Thm13Part1.lean` changed on disk during the audit (04:30:32Z). The only change
is that unused `[DecidableEq a] [DecidableEq b]` binders were dropped. This audit covers the current files.
See N7 for which build evidence matches them.

## Verdict: **PASS**

There are no MUST findings. Every claim in Theorem 1.3 is either proved, proved from a named hypothesis that
faithfully transcribes the cited result, or (for the `O_d(q^{-2})` remainder) honestly labelled as only
partly formalized. The three SHOULD items concern documentation only and are non-blocking.

Counts: **MUST 0, SHOULD 3, NOTE 10.**

## Theorem 1.3: part → Lean declaration → status

| Paper claim (main.tex) | Lean declaration | Status |
|---|---|---|
| Definitions: `𝓜_d`-matrix, `MRk`, `CR`, `PR` (68–72; Paper III 70–76) | `Var`, `modeWt`, `IsMultilinOn`, `IsMdMatrix`, `evalS`, `pevalM`, `CR`, `rankAt`, `MRk`, `IsPRDecomp`, `HasPRDecomp`, `PR`, `exists_hasPRDecomp` (MultilinDefs) | Faithful (see "Definitions" below) |
| `δ_M(k)` with Paper III's `M(r)` (131–134) | `Mmax`, `deltaM` (Thm13PR:33–41) | Faithful. Universe restriction is harmless but not justified in the docstring (S3) |
| (1) `k ≤ q ⇒ MRk_{F_q}(M) = CR(M) = k` (139) | `MRk_eq_CR` (Thm13Part1:43) | **Proved, no hypotheses** |
| (1) `PR = 1` at `k = 1` (139) | `PR_consequences`.1 (Thm13PR:103) | From named hypothesis `PaperIII_Thm13` (faithful) |
| (1) `d = 2`: `PR ≤ 4k − δ_M(k)`, `2 ≤ k ≤ q` (140–141) | `PR_consequences` | From `PaperIII_Thm13` + `MRk_eq_CR` |
| (1) `d ≥ 3`: `PR ≤ 2^d k − d δ_M(k)` (141) | `PR_consequences` | From `PaperIII_Thm13` + `MRk_eq_CR` |
| (1) `PR < 2^d k` (143) | `PR_consequences` + `two_le_deltaM` (Thm13PR:68) | `two_le_deltaM` proved outright, using the formalized Paper II bound |
| (1) the threshold is sharp at `k = q+1` for every `d ≥ 1` (143; proof 480–484) | `sharpEx`, `sharp_at_q_succ` (Thm13Part1:70, 99) | **Proved**. Side conditions `0<d`, `∀i, n_i ≥ 1`, `n_1 ≥ 2` are exactly what the example needs. Lean shows `MRk ≤ q`; the proof text says `= q` (N4) |
| (2) `D_d(q) > 0 ⇒ PR ≤ C_d(q) CR` (144–151) | `PR_le_Cdq` (Thm13Part2:316) | From named hypotheses `MZ_Lemma52`, `MZ_Schur` (both faithful to MZ26) |
| (2) `C_1(q) = 2` for `q ≥ 2` (153) | `Cdq_one` (Cdq:42) | **Proved** |
| (2) `D_2(q) = (q−1)(q−3) > 0` for `q ≥ 4` (153) | `Dd_two`, `Dd_two_pos` (Cdq:50, 52) | **Proved** |
| (2) `PR ≤ 4(q−1)/(q−3)·CR = (4 + 8/(q−3))·CR`, `q ≥ 4` (154–155) | `PR_le_d2` (Thm13Part2:333), `Cdq_two` | From the MZ hypotheses (faithful) |
| (2) `C_d(q) = 2^d + d2^{d−1}(2^d−2)/q + O_d(q^{-2})` (156) | `tendsto_Cdq` (Cdq:163) | **Partial**: limit of `q(C_d − 2^d)` only, i.e. an `o(1/q)` remainder. Documented at Cdq:18–21 (N5) |
| (2) MZ's coefficient `d2^d(2^d−2)` and the halving (156) | `CMZ`, `tendsto_CMZ`, `leading_coeff_half` (Cdq:36, 181, 197) | **Proved**. `CMZ` equals MZ Lemma 5.6's constant exactly (N9) |
| Table 2, `d = 2` rows (536–541) | `table2` (Cdq:207) | **Proved** (all 10 values, plus MZ's negative denominators at `q = 4, 5`) |
| Table 2, `d = 3, 4` rows; minimality of `e` in `min_e e·C_d(q^e)` | — | Not formalized and not listed as such (S1). Numerically correct (I recomputed them) |
| Extension-field bounds over `F_2`, `F_3` via MZ Lemma 5.7 (160) | numerics only in `table2` | The PR inequality is not formalized and not listed as such (S1) |

## Definitions (checklist item 1)

- `Var n = Σ i : Fin d, Fin (n i)` and `modeWt i` count the mode-`i` degree. `IsMultilinOn T f` says: for every
  `i`, `f` is weighted-homogeneous of mode-`i` degree 1 if `i ∈ T` and 0 otherwise. So every monomial has exactly
  one variable from each mode in `T` and none from any other mode. That is exactly `𝓜_T`, so
  `IsMdMatrix` (`T = univ`) is "entries in `𝓜_d`". If `n_i = 0` for some `i ∈ T`, this forces `0`, which is
  consistent with the paper.
- `evalS S p` substitutes `x_v ↦ p v` for `v.1 ∈ S` and leaves the other variables alone. `pevalM` applies this
  entrywise, giving `M[p_S]`. The lemmas `pevalM_empty`, `CR_pevalM_univ` and `evalS_evalS` behave as expected.
- `CR` is `Matrix.rank` over `FractionRing (MvPolynomial (Var n) F) = F(x)`. That is the generic rank, matching
  the paper's `rank_{F(x)}`, and it is *not* a max over `F_q`-points. `rankAt` is the rank of `M.map (eval p)`.
  `MRk` is `Finset.univ.sup` over all `p : Var n → F`, i.e. over `∏ F_q^{n_i}`. Both match.
- `PR` is `sInf {R | HasPRDecomp M R}`, where `IsPRDecomp` requires `u_t ∈ 𝓜_{S_t}^a`,
  `v_t ∈ 𝓜_{[d]∖S_t}^b`, `S_t` varying per summand (`∅` and `[d]` allowed, as in MZ26 §1 and Paper III), and
  `M = Σ_t vecMulVec u_t v_t`. `exists_hasPRDecomp` gives nonemptiness for every `𝓜_d`-matrix with finite index
  types, so the value is never the junk `sInf ∅ = 0`. Every use of `PR` (on `M`, `M'`, `M − M'`, and in
  `PaperIII_Thm13`) is on an `𝓜_d`-matrix (N10).
- In `TensorRanksII`, `crk` is the max rank over `K`-points, which is the generic rank because `Mmax` uses
  algebraically closed (hence infinite) `K`. `ncrk` is the minimal `dim Y + codim U` with `A(U) ⊆ Y`, which is
  the paper's `(p, q)`-compression with `Y = W^⊥`. Both match Paper III's `crk(L) = max_{A ∈ L⊗F̄} rank A`
  and `ncrk(L) = ncrk_{F̄}(L)`.

## Named hypotheses (checklist items 2–3)

- **`MZ_Lemma52`** (Thm13Part2:79–84) states: `∀ T, j ∈ T, M` multilinear on `T`:
  `(1 − 1/q)·CR M·|Ω| ≤ Σ_{p∈Ω} CR(M[p_{{j}}])`. MZ Lemma 5.2 (verbatim: "Suppose F = F_q and M is an
  M_d-matrix for some d ≥ 1. Then E_{p_d∈F^n} CR(M[p_d]) ≥ (1 − 1/q) CR(M)") gives this after three standard
  reductions: relabel so `j` is last; regard `M` as an `𝓜_T`-matrix (`|T| ≥ 1`), using that rank over
  `F(x_T)` equals rank over `F(x)`; and pad to MZ's common block size (N1). The normalisation is right:
  the summand depends only on `p_j`, so `Σ_Ω = |Ω|·E_{p_j}`. The hypothesis is not stronger than MZ and is
  not vacuous.
- **`MZ_Schur`** (Thm13Part2:90–97) states: `∀ M ∈ 𝓜_d, ∀ p r f g`, if `det(M(p)[f,g]) ≠ 0` then there is
  `M' ∈ 𝓜_d` (an `a × b` matrix) with `PR(M − M') ≤ 2^d r` and `CR M' ≤ Σ_{S ⊆ [d]} (CR M[p_S] − r)` (a real
  sum). MZ §4.2 (verbatim): "Let M be an M_d-matrix, A be an r×r submatrix of M, and p … be such that A(p)
  is invertible". Def. 4.3: "[M/A]_p … the M_d-matrix". Prop. 4.4: "PR(M − [M/A]_p) ≤ 2^d r". Prop. 4.5:
  "rank([M/A]_p) ≤ Σ_{S⊆[d]}(rank M[p_S] − r)". In §4.1, `M/A` keeps the full size, with zero blocks. So:
  - **Arbitrary `r`** (not only `r = rank M(p)`) is exactly MZ's generality.
  - **The sum over all `S` including `[d]`** is MZ's form. The paper writes `S ⊊ [d]` because it uses
    `r = r(p*)`, where the `S = [d]` term vanishes. The Lean proof removes that term with `CR_pevalM_univ`
    (Thm13Part2:292–293).
  - **Real subtraction**, not truncated `ℕ` subtraction. In any case every term is `≥ 0`, since
    `r ≤ rank M(p) ≤ CR M[p_S]`.
  - **`r = 0`**: the empty minor has det 1, and `M' = M` satisfies both conclusions (the `S = ∅` term is
    `CR M`). This instance is true, not vacuous.
  - **Non-injective `f, g`** force `det = 0`, so the hypothesis is never applied to a fake submatrix.

  Neither hypothesis is accidentally false or vacuous.
- **`PaperIII_Thm13`** (Thm13PR:92–98) states: `(CR=1 → PR=1) ∧ (2 ≤ CR → MRk = CR → (d=2 → PR ≤ 4CR − δ) ∧
  (3≤d → PR ≤ 2^d CR − dδ))`. This is Paper III Thm 1.3(1)–(2) restricted to finite `F` with
  `MR_F(M) = CR(M) = r`. The `ℕ` subtractions never truncate, since `δ ≤ 2k` and `d·2k ≤ 2^d k` for `d ≥ 3`.
  The only extension is `d = 0` in clause (1), which is true (N6). It is not a stronger transcription,
  provided `Mmax = M` (see S3: true, but not argued in the docstring).
- **`Mmax` / `deltaM`**: Paper III's `M(r)` is a max over all fields `F` of `ncrk_{F̄}(L)` with
  `crk(L) = max_{L⊗F̄} rank`. Base change to `F̄` shows it is attained over algebraically closed fields. A
  countable algebraically closed subfield of definition, together with field-extension invariance of `crk`
  (generic rank) and `ncrk` (Paper III Lemma 2.1 / FR04), shows it is attained in `Type 0`. Hence
  `Mmax = M`. `deltaM` ranges over `{(x,y) : x+y ≤ k}` with `min(k,·)`, and `2k − sup` never truncates.
  `two_le_deltaM` is a real proof from `ncrk ≤ 2crk − s₂(crk)` (Paper II, `Infinite K`; satisfied because
  `K` is algebraically closed).

## Findings

### SHOULD

**S1. The "not formalized" items around Theorem 1.3 / Table 2 are not listed explicitly.**
*Where:* Cdq.lean:11–23 (module docstring), Cdq.lean:203–206 (`table2` docstring), Thm13Part1.lean:13–15.
*Issue:* The `O_d(q^{-2})` limitation is documented, but the following are silently absent:
(a) Table 2 rows `d = 3` (56.049 / 65.333) and `d = 4` (143.833 / 161.782);
(b) the minimality in `min_e e·C_d(q^e)` behind every "(ext.)" row (e.g. that `e = 3` is optimal for `q = 2`);
(c) the extension-field PR bounds `PR_{F_2}(M) ≤ (84/5)CR(M)` and `PR_{F_3}(M) ≤ (32/3)CR(M)` (line 160, via
MZ Lemma 5.7). Only the numbers `3C_2(8)`, `2C_2(9)` are checked;
(d) the claim that MZ's `d = 2` bound needs `q ≥ 6` (Table 2 notes). Only negativity at `q = 4, 5` is checked;
(e) `MRk = q` exactly for the sharpness example (only `≤ q` is proved).
I recomputed (a) and (b) with exact rationals and the paper's values are correct, so this is a coverage and
documentation gap, not an error.
*Fix:* Add a "Not formalized" bullet list with (a)–(e) to the Cdq.lean module docstring (and (e) to
Thm13Part1). Optionally, extend `table2` with the `d = 3, 4` values and prove (d) as `∀ q ≥ 6, 0 < denom` and
`denom ≤ 0` for `2 ≤ q ≤ 5`.

**S2. Stale or wrong `main.tex` line references in docstrings.**
*Where and what:*
- MultilinDefs.lean:12 says "lines 72–78"; the definitions are at 68–72.
- MultilinDefs.lean:49 says "line 72" for `𝓜_d`-matrix; it is at 68.
- MultilinDefs.lean:82 says `M[p_S]` "line 496"; it is at 488.
- MultilinDefs.lean:186 says `CR` "line 76"; it is at 71.
- MultilinDefs.lean:195 says `MRk` "line 75"; it is at 70.
- MultilinDefs.lean:203 and 215 say `PR` "line 77"; it is at 72.
- Thm13PR.lean:9 says "480"; the "Applying [Tom26c…]" sentence is at 478.
- Thm13PR.lean:31 says `M(r)` "main.tex line 75". That line is blank in Paper IV; the definition is at Paper III
  line 130/133 (or Paper IV 76/114).
- Thm13PR.lean:38 says `δ_M` "line 137"; it is at 133.
- Thm13Part2.lean:24 and 141 say the conditional-expectation bound is at "504–507"; it is at 492–496.
- Cdq.lean:76 says the binomial identity is at "line 516"; it is at 502–507.
- Cdq.lean:203 says `d = 2` rows "535–540"; they are at 536–541.

*Fix:* Re-point every reference to the final `main.tex`, and say which paper (III or IV) is meant where it
is ambiguous.

**S3. The `Mmax` docstring does not justify restricting to algebraically closed `K : Type`.**
*Where:* Thm13PR.lean:15–20 and 31–36.
*Issue:* `PaperIII_Thm13` is faithful only if `Mmax(x) ≥` Paper III's `M(x)`. If `Mmax` were smaller,
`deltaM` would be larger and the named hypothesis would be stronger than Paper III. The docstring justifies
the passage to `F̄`, but for the universe restriction it says only "with fields restricted to `Type`". The
restriction is harmless: `L ⊗ F̄` is defined over a countable algebraically closed subfield, and `crk` and
`ncrk` are invariant under field extension (Paper III Lemma 2.1). But this argument is not recorded. The
docstring also does not say that only the upper bound `Mmax_le` is proved, not `Mmax = M`.
*Fix:* Add two sentences to the docstring: the countable-subfield / extension-invariance argument showing
`Mmax = M(r)`, and a remark that the equality is mathematical, not formalized.

### NOTE

**N1. MZ uses one block size `n` for all modes; Lean uses `n : Fin d → ℕ`** (Thm13Part2:76–78, 86–89). The
reduction is padding with dummy variables. For `MZ_Schur`, if the padded `[M/A]_p` involved dummy variables,
substitute 0 for them: this preserves multilinearity, does not increase `CR` or `PR`, and fixes `M`. The
docstring mentions relabelling but not padding. Suggest adding one sentence.

**N2. `MZ_Schur` is faithful in full generality** (any `r`, all `S ⊆ [d]`, same-size `M'`, `𝓜_d`-valued),
as checked verbatim against MZ §4.1–4.2. The `r = 0` instance is trivially satisfiable.

**N3. `MZ_Lemma52` is faithful.** The `|Ω|` normalisation is correct. The "multilinear on `T`, any `j ∈ T`"
form follows from MZ's last-mode form by relabelling and field-extension invariance of rank. The iteration
(`iter_Lemma52`, `sum_le_of_Lemma52`) is proved, not assumed. It matches MZ Cor. 5.3's iteration and the
paper's lines 492–496.

**N4. `sharp_at_q_succ` side conditions** (Thm13Part1:99). `0 < d`, `∀ i, 0 < n i` and `2 ≤ n_1` are exactly
what the paper's example uses (`x_{1,1}`, `x_{1,2}`, `x_{i,1}`). They are necessary in general: with all
`n_i = 1`, `MRk = CR` always. The paper's claim is existential in the format; Lean proves it for every
admissible format, which is stronger. The theorem docstring (line 97) mentions only `n_1 ≥ 2`; add
`n_i ≥ 1`. Lean proves `MRk ≤ q`, while the proof text (line 484) says `= q`. The theorem statement only needs
`MRk < CR` (see S1(e)).

**N5. The `O_d(q^{-2})` remainder is only an `o(1/q)` remainder**, via `tendsto_Cdq` / `tendsto_CMZ`. This is
honestly documented at Cdq.lean:18–21, and the theorem docstrings do not overclaim. The "halving" claim
concerns only the leading coefficients, and it *is* fully captured. Optional: state
`(fun q => Cdq d q − 2^d − c/q) =O[atTop] (fun q => 1/q^2)`, which is routine for this rational function.

**N6. `PaperIII_Thm13` and `PR_consequences` do not require `d ≥ 1`.** For `d ∈ {0, 1}` only clause (1)
applies, and at `d = 0` it is true (a constant rank-1 matrix has `PR = 1`), so the hypothesis is not
substantively stronger than Paper III. `PR_consequences` is `H` + `MRk_eq_CR` + `two_le_deltaM`, which
mirrors the paper's one-line proof ("Applying [Tom26c, Theorem 1.3(1)–(2)] immediately yields").

**N7. Build evidence.** The brief cites the output of build 1, but its hashes for `RankMinor.lean` and `Thm13Part1.lean`
(7d07d6…, 247feb…) do not match the current files (9bd969…, 7866a8…). The later edits only drop unused
`DecidableEq a/b` binders. The output of build 3 (04:30:57–04:31:31Z) matches **all 13** current hashes
(`sha256sum -c` OK), with every target `rc=0`, empty `.out` files (no warnings), and 87 `#print axioms` lines,
all within `[propext, Classical.choice, Quot.sound]` (`Var` and `modeWt` use none). Cite the output of build 3.

**N8. Hygiene.** No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`,
`opaque` or `set_option` in the source tree. The three external results are `def … : Prop` passed as explicit
hypotheses. `leading_coeff_half` is a pure arithmetic identity, and the factor-2 statement is the conjunction
`tendsto_Cdq ∧ tendsto_CMZ ∧ leading_coeff_half`. Consider packaging it as a single theorem. `tendsto_*`
range over all `q ∈ ℕ`, which is stronger than prime powers.

**N9. `CMZ` matches MZ Lemma 5.6** ("PR(M) ≤ 2^d(q−1)^d / ((2^d−1)(q−1)^d − (2^d−2)q^d) · CR(M), provided the
denominator is positive"), so `tendsto_CMZ` really is about MZ's constant. I recomputed all `table2` values by
hand and with exact rationals.

**N10. `PR` junk values are ruled out where they matter.** `exists_hasPRDecomp` covers every `𝓜_d`-matrix.
`MZ_Schur` requires `IsMdMatrix M'`, so `M − M'` is `𝓜_d`. `PR_le_Cdq`, `PR_le_d2`, `PR_consequences` and
`PaperIII_Thm13` all assume `IsMdMatrix M`. `Cdq` divides by `Dd`, but every use assumes `0 < Dd` or
`4 ≤ q`; the limits only use eventually-positive `q`.

## Summary of the checks on PR_le_Cdq's hypotheses

- `hd : 1 ≤ d` is the paper's `d ≥ 1`. It is used to show `∅ ≠ univ` (Thm13Part2:220–225).
- `hD : 0 < Dd d q` is exactly the paper's `D_d(q) > 0`.
- The conclusion `(PR M : ℝ) ≤ Cdq d q * CR M` holds for every `𝓜_d`-matrix `M`. The hypotheses are taken
  for the same `(F, n, a, b)`, which is the weakest form and is satisfied by MZ.
- `PR_le_d2` fixes `n : Fin 2 → ℕ` and assumes `4 ≤ q`, giving both displayed forms. This matches lines
  153–155.
