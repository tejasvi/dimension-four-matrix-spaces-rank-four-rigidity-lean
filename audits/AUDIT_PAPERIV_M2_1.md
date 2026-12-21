> Release copy: absolute paths were made package-relative and internal build identifiers were replaced by neutral names ("build 1", ..., "build 7", numbered in chronological order; not every build is cited); the content is otherwise unchanged. File versions and line numbers cited here are those audited, which predate the fixes listed in the corresponding response.

# AUDIT PaperIV M2 (pass 1): statement faithfulness of Paper IV Theorem 1.2(1), M(9) ≤ 14, and H*_12

Auditor: independent, fresh context. I did not run any build. Sources were read as text.

- Paper: `main.tex`. Lines 88, 111, 113–127, 413–431, 433–436, 468.
- Paper III: `the Paper III main.tex`. Lines 65–90 (M(r), crk, ncrk); 285–305 (Lemma 3.1).
- Lean: `lean/{PaperIV,TensorRanksII,PaperIVCheck}`.
- Build evidence: the output of build 6.

## Verdict: PASS-with-fixes

All audited statements are faithful to the paper:
- `rank4_rigidity`
- `ncrk_le_14`, `Mmax_nine_le`
- `H12s`, `IndP`, `H12s_closed`, `H12s_values_*`, `H12s_strictMono`
- `ncrk_le_of_rec`, `ncrk_le_H12s'`, `Mmax_le_H12s`
- `dQ`, `dQrow`

None of them is vacuous, mis-quantified, or weaker than claimed. I found no MUST issues. One SHOULD fix is documentation only: the list of what is not formalized for Theorem 1.2 is incomplete in the top-level module. The remaining items are NOTEs.

Counts: **MUST 0 · SHOULD 1 · NOTE 9**

---

## Findings

### SHOULD

**S1. `PaperIV/Rig4Final.lean:22` (module docstring): the not-formalized list for Theorem 1.2 is incomplete and partly mislabelled.**

The line reads: "Not formalized: the lower bounds `M(9) ≥ 14`, `M(10) ≥ 16` (via `X(2,5) ⊕ Alt₃ ⊕ E₁₁`) and `M(10) ≤ 16`." This is the module that claims Theorem 1.2(1) and M(9) ≤ 14. It does not mention three things:

- (a) The value table at `main.tex` line 119, `(M(0),…,M(10)) = (0,1,3,4,6,7,10,11,13,14,16)`. Nothing in the source tree formalizes it, and no docstring lists it as unformalized.
- (b) The slice-rank consequence `SR_F(T) ≤ H*_12(r)` at line 125. This is listed only in `H12.lean:28`.
- (c) The parenthetical names only the M(9) construction. The paper's line 434 uses `X(2,5) ⊕ Alt₃^{⊕2}` for M(10) ≥ 16. As written, the line reads as if one construction gives both bounds.

A reader of the top-level file could infer that lines 119 and 125 are covered.

**Fix:** replace line 22 with something like:

> Not formalized: the lower bounds `M(9) ≥ 14` (via `X(2,5) ⊕ Alt₃ ⊕ E₁₁`) and `M(10) ≥ 16` (via `X(2,5) ⊕ Alt₃^{⊕2}`); `M(10) ≤ 16`; hence the exact values `M(9) = 14`, `M(10) = 16` and the table at line 119; the base cases `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16`, `M(12) ≤ 21` of `M(r) ≤ H*_12(r)` (named hypothesis `H12Base'`); and the slice-rank consequence `SR_F(T) ≤ H*_12(r)` (line 125).

### NOTE

**N1. `PaperIV/Rig4Dual.lean:8, 130, 134`: line reference off by one.**
The docstrings cite "`main.tex` line 87" for `d_Q` and `d_Q^row`. Line 87 is blank; the definition is at line 88. Fix: change to `line 88`.

**N2. `PaperIV/H12.lean:22–26` (module docstring): the bullet head reads as unconditional, and the text is stale relative to `Rig4Final`.**
- The bullet "`ncrk_le_H12s`: `ncrk L ≤ H*_12(crk L)` over every infinite field" is qualified only two lines later ("enter as the named hypothesis `H12Base K`").
- It also says "`M(9) = 14` and `M(10) = 16` … enter as the named hypothesis". Only the upper bounds ≤ 14 and ≤ 16 enter, and the same applies to "`M(5) = 7`, `M(8) = 13`". The `H12Base` docstring at line 252 correctly says ≤.
- `crk = 9` is now discharged in `Rig4Final.ncrk_le_H12s'`.

Fix: write "`ncrk_le_H12s` (given `H12Base K`)". Replace "= 7 / = 13 / = 14 / = 16" with "≤". Add "see `Rig4Final.ncrk_le_H12s'`, where the base case `crk = 9` is proved".

**N3. `PaperIV/Rig4Final.lean:50` `Mmax_nine_le : Mmax 9 ≤ 14`: depends on the ℕ-`sSup` junk value in principle.**
`Mmax` is an ℕ-`sSup` (`Thm13PR.lean:40`). On its own, "`sSup S ≤ 14`" also holds when `S` is unbounded, because then `sSup = 0`. Here this does not matter, for two reasons:
- `S` is bounded by `Mmax_le` (2r − 1).
- The proof goes through `csSup_le'` and bounds every element, using `ncrk_le_14`.

`ncrk_le_14` is the direct, junk-free statement of M(9) ≤ 14. No change is needed. Optionally, state in the docstring that `ncrk_le_14` is the primary statement.

**N4. No `Mmax` version of `ncrk_le_H12s'`.**
`Mmax_le_H12s` (`H12.lean:281`) still requires the full `H12Base` (which includes r = 9) over every algebraically closed `K : Type`. Fix (optional): add `Mmax_le_H12s'`, taking `hB : ∀ (K : Type) [Field K] [IsAlgClosed K], H12Base' K`. Its proof is the same `csSup_le'` argument, applied to `ncrk_le_H12s'`.

**N5. `H12Base` / `H12Base'` over a non-algebraically-closed infinite `K`.**
These hypotheses are stated with `K`-rational `crk` (max over `K`-points) and `K`-rational `ncrk`.
- For algebraically closed `K`, they are verbatim the paper's M(r) bounds. This is all that `Mmax_le_H12s` needs.
- For a general infinite `K` (as used by `ncrk_le_H12s'`), `H12Base' K` follows from the paper's M(r) bounds via two facts: `crk_K` equals the generic rank, and Paper III Lemma 2.1 (`ncrk_K = ncrk_{K̄}`). Neither fact is formalized.

The hypothesis is therefore true, not vacuous, and honestly named. But the docstrings at `H12.lean:252` and `Rig4Final.lean:55` do not mention this bridge. Fix (optional): add one sentence noting it.

**N6. Theorem 1.2(1): the "6 × 6 block" wording is not stated as such.**
The paper says "fits inside a 6 × 6 block after basis changes, i.e., `d_Q = d_Q^row = 6`". Lean states the "i.e." form, `dQ Q = 6 ∧ dQrow Q = 6`. The paper itself presents the two as equivalent: take `Y = imgSpan Q` and `U = (row span)^⊥`. So this is faithful. Optional: add a two-line corollary producing the compression `(U, Y)` with `finrank Y = 6` and `codim U = 6`.

**N7. Satisfiability of the hypotheses of `rank4_rigidity` is not shown in Lean.**
`crk Q = 4 ∧ ncrk Q = 6` is satisfiable over every infinite field: `Alt₃ ⊕ Alt₃` in independent variables. It is also the extremal case of the proved bound `ncrk_le_six_of_crk_eq_four`. So the theorem is not vacuous mathematically, but no Lean example exhibits such a space. This is a NOTE only; such examples are not customary.

**N8. Universes.**
- `rank4_rigidity` quantifies over `K m n : Type*`, which is the strongest form.
- `Rigidity4 K` (`M9.lean:28`) restricts `m n` to `Type`. This is harmless: it is only an intermediate hypothesis, and `rigidity4_holds` discharges it from `rank4_rigidity`.
- `H12Base`, `H12Base'`, and `ncrk_le_of_rec`'s `hbase` quantify over `m n : Type`. Their conclusions are for `Type*`, because the proofs transport to `Fin`-indexed spaces.
- `Mmax` restricts to `K m n : Type`. This was justified in the earlier audit of `Thm13PR.lean`.

No action needed.

**N9. Build evidence vs current sources.**
- All 35 files listed in `RESULTS.txt` match the current source tree by sha256, except `PaperIV/Rig4D.lean`.
- I diffed `PaperIV/Rig4D.lean` in the pushed sources of build 6 (the hash recorded in `RESULTS.txt`) against the current file. The only change is line 53: `omit [DecidableEq ι] [DecidableEq m'] in` became `omit [DecidableEq ι] [DecidableEq m'] [DecidableEq n'] in`. This is the lint fix and only drops an unused instance argument from `plane_contra`.
- All 35 modules have rc=0.
- `PaperIVCheck_AxPaperIV.out` has 203 lines: 201 "depends on axioms", all within {propext, Classical.choice, Quot.sound}, and 2 "does not depend on any axioms". Every declaration named in this audit appears there, including `'PaperIV.ncrk_le_H12s''` and `'PaperIV.H12Base''`.

---

## Detailed checks

### 1. `H12.lean`
- **`H12s` (line 39) vs line 121.** Base values: 0 ↦ 0, 4 ↦ 6, 5 ↦ 7, 8 ↦ 13, 9 ↦ 14, 10 ↦ 16, 12 ↦ 21. Otherwise `r + H12s (r/2)` (ℕ division is the floor). This is the paper's recursion exactly; `H12sBase = {4,5,8,9,10,12}`, with 0 handled separately.
- **`IndP a b r := ∃ t : ℕ, a * 2^t ≤ r ∧ r < b * 2^t` (line 88)** is exactly line 111's `I(r; a, b)` with t ≥ 0. `ind` is the 0/1 indicator.
- **`H12s_closed` (line 177).** For `1 ≤ r`, `(H12s r : ℤ) = 2*r − popc r − ind 4 6 r − ind 8 11 r − ind 12 13 r`. The `binrel%` elaborator puts the casts at the leaves, so this is ℤ subtraction. The proof (`simp only` against `Hcl`'s explicit-ℤ body) would not close otherwise. `popc` is the binary digit sum (`NcrkDefs.lean:112`). This matches line 123.
- **Values.** I hand-checked the recursion. `H12s_values_0_12` matches line 468's `(0,1,3,4,6,7,10,11,13,14,16,18,21)`. `H12s_values_13_25` matches `(23,25,26,29,30,32,33,36,37,40,41,45,46)`. I also checked the closed form at r = 12: 24 − 2 − 0 − 0 − 1 = 21.
- **`H12s_strictMono`** is `StrictMono` on all of ℕ. This is stronger than line 468's "1 ≤ r ≤ 25, then induction".
- **`ncrk_le_of_rec` (line 236).** Hypotheses: `[Infinite K]`, `H` monotone, `k + H(k/2) ≤ H k` for `k > 0, k ∉ B`, and `hbase` for `crk L ∈ B`. Conclusion: `ncrk L ≤ H (crk L)` for every `L`.
  - The proof uses the proved block lemmas `ncrk_le_add_ncrk_blkQ/R` (`ncrk ≤ r + ncrk Q`, `ncrk ≤ r + ncrk R`) and `crk_blkQ_add_crk_blkR` (`r_Q + r_R ≤ r`). These are Lemma 3.1(2) of Paper III.
  - It recurses on whichever of `Q(L)` and `R(L)` has the smaller `crk`, which is at most ⌊r/2⌋, and then uses monotonicity.
  - `crk = 0` is handled unconditionally. If `b = r` or `c = r`, the block is empty, and the argument still goes through.
  - No hidden vacuity: `hbase` is only consulted on `B`, and `hrec` is the paper's recursion inequality, with equality for `H12s`.
  - This is a faithful general form of the line-468 induction.
- **`H12Base` / `H12Base'`** are named, explicit Props listing exactly the remaining base cases, with sources. They are true for every infinite `K`; see N5.
- **`Mmax_le_H12s`** uses `Mmax` correctly. It applies `csSup_le'` to the defining set and destructures `⟨K, _, _, m, n, _, _, L, hc, rfl⟩`. The hypothesis quantifies over the same class (algebraically closed `K : Type`) as `Mmax`.

### 2. `d_Q`, `d_Q^row` (`Rig4Dual.lean`)
- **`imgSpan L = ⨆ A ∈ L, range (mulVecLin A) ⊆ K^m`**, where `L ⊆ Matrix m n K` has `m` rows. `dQ = finrank (imgSpan L)` is the dimension of the span of `im X ⊆ F^c` in the paper's convention `Q ⊆ Mat_{c×b}`, `im X ⊆ F^c`. This is the column-space dimension, correctly oriented.
- **`trSp L = {Aᵀ : A ∈ L}`** (`map` by `transposeLinearEquiv`). `dQrow L = dQ (trSp L)` is the span of `im Aᵀ ⊆ K^n`, i.e. the span of the row spaces. Correct.
- **`crk_trSp`** (via `rank_transpose`) and **`ncrk_trSp`** (compression `(U,Y)` ↦ `(Y^⊥, U^⊥)`, same size) are correct invariance statements.
- **`ncrk_le_dQ`** uses the compression `(⊤, imgSpan L)`. Correct.

### 3. Theorem 1.2(1): `rank4_rigidity` (`Rig4Final.lean:33`)
- **Statement:** `[Infinite K] {m n : Type*} … (Q) (hc : crk Q = 4) (hn : ncrk Q = 6) : dQ Q = 6 ∧ dQrow Q = 6`.
- **Algebraically closed `K`** (an instance of `Infinite`): `crk` (max over `K`-points) is the generic rank, and `ncrk` is the minimal compression size over `K = F̄`. So the statement is verbatim the paper's line 116. This is at least as strong as the paper.
- **Infinite non-closed `K`:** the Lean statement is a correct, non-vacuous `K`-rational statement. It is equivalent to the paper's statement for `Q ⊗ K̄`, via `crk_K` = generic rank, `ncrk_K = ncrk_{K̄}` (Paper III Lemma 2.1), and `dim_K span = dim_{K̄} span`. The bridge is not needed for the theorem as stated, and the docstring makes no claim about it.
- **Hypotheses** `crk Q = 4 ∧ ncrk Q = 6` are the paper's. The `DecidableEq m n` instances do not appear in `crk`, `ncrk`, `dQ`, or `dQrow`, so they are harmless.
- **Proof structure:** `rig_col` gives `dQ ≤ 6`, applied to `Q` and to `trSp Q`. `ncrk_le_dQ` gives `6 ≤ dQ`.
- **Supporting statements:** `rig_col`, `rig_six`, `six_col_dQ`, `six_caseA/B2/B3`, `plane_contra`, `dQ_le_three`, and `m9_core` all have hypotheses matching the paper's setting:
  - normalised `diag(I_r,0) ∈ L` with `crk L ≤ r`;
  - `R Q = 0`, `R P Q = 0` (`block_core`, `block_core_RPQ`);
  - the "no compression of size ≤ 5" hypothesis `hN`.

### 4. M(9) ≤ 14
- **`ncrk_le_14`** (`[Infinite K]`, `crk L = 9 ⇒ ncrk L ≤ 14`) is the paper's M(9) ≤ 14. The paper's `M(r)` uses the generic `crk` and `ncrk_{F̄}`, and Lean covers every algebraically closed field directly. The paper's own reduction "pass to `L_{F̄}`" (line 434) is exactly what makes this sufficient for "over every field".
- **`Mmax_nine_le`** gives the same result for Paper III's `M(r)`; see N3.
- **`ncrk_le_14_of_crk_eq_nine`**, through `m9_normal` and `m9_core`, follows line 436: `ncrk ≤ 9 + min`, `r_Q + r_R ≤ 9`, `M(3) = 4 < 6` forces both ≥ 4, transpose if needed, then rigidity gives `d_Q = 6`.
- **Not-formalized parts.** The lower bounds and M(10) ≤ 16 are listed in `Rig4Final:22`. Slice rank is listed in `H12:28`. The line-119 table is not listed anywhere (S1).

### 5. Docstrings of proof modules
- **`Rig4Infra`, `Rig4Gen`, `Rig4A`:** the genericity lemmas `rank_le_of_generic`, `rank_le_of_generic₂`, and `exists_common_generic` are stated and described accurately.
- **`Rig4C`:** "replaces the paper's case analysis on the gcd of the 2 × 2 minors of Q₂". This is honest: the paper's Type (1,1) argument uses the primitive minors vector with `d₀ ∈ {0,1,2}`, and Lean uses a `crk ≤ 1 ⇒ ncrk ≤ 1` compression instead.
- **`Rig4D`:** "replaces the paper's appeal to the Alt₃ normal form and [Tom26c, Lemma 3.2]". Honest. It openly relies on `rank2_structure` (a proved Paper II result: three consequences of the Alt₃ case, not the classification itself) for a common kernel vector.
- **`Rig4M9`:** "replaces 'R̄ is full Alt₃ …' and Lemma 3.2 by rank arguments". Honest; it names `rank2_structure`, `rank_le_of_generic`, and `ncrk_le_one_of_crk_le_one`.
- **`Rig4B`, `Rig4E`, `Rig4F`:** the case descriptions match the statements. `Rig4F` covers (6,0), (3,3) and (0,6) directly and kills the other shapes by the `M(1..3)` upper bounds, which are proved from `ncrk ≤ f(crk)`. This differs slightly from the paper, which uses transposition for (4,2) and (5,1), and the docstring describes it accurately.
- **No overclaims found.**
- **Line references checked:** 111, 116, 117, 121, 123, 125, 414, 417, 418, 422–430, 427, 436, 468, and 114 (Thm13PR). All are correct except 87 → 88 (N1).

### 6. Hygiene
I grepped the whole source tree for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `set_option`, `instance`, `attribute [`, and `macro`/`elab`/`syntax`/`notation`. There are no hits in code. The only `notation` hits are in comments in `Thm13Part2.lean`, which is outside scope.

---

## Claim-to-declaration table

| Paper claim (main.tex) | Lean declaration | Status |
|---|---|---|
| L88: `d_Q = dim span{im X}` (column space, `im X ⊆ F^c`) | `Rig4Dual.dQ` (via `imgSpan`) | Faithful (orientation correct) |
| L88: `d_Q^row = dim span{row X}` | `Rig4Dual.dQrow = dQ ∘ trSp` | Faithful |
| L111: `I(r; a, b)`, t ≥ 0 | `H12.IndP`, `H12.ind` | Faithful |
| L114: `M(r) = max_{crk L = r} ncrk L` over all fields | `Thm13PR.Mmax` (algebraically closed `K : Type`) | Faithful (previously audited; `Mmax = M(r)` is a remark) |
| L116: Thm 1.2(1), `crk Q = 4 ∧ ncrk Q = 6 ⇒ d_Q = d_Q^row = 6` over F̄ | `Rig4Final.rank4_rigidity` (any infinite `K`, `Type*`); `rigidity4_holds` | **Proved**, at least as strong as the paper (verbatim for algebraically closed `K`); "6×6 block" phrasing via "i.e." (N6) |
| L117: M(9) ≤ 14 | `Rig4Final.ncrk_le_14`; `Rig4Final.Mmax_nine_le`; `M9.ncrk_le_14_of_crk_eq_nine` | **Proved** |
| L117: M(9) ≥ 14, M(10) = 16 | none | Not formalized; listed in `Rig4Final:22` (M(10) example mislabelled, S1) |
| L119: table `M(0..10)` | none | Not formalized; **not listed** (S1) |
| L121: recursion `H*_12` | `H12.H12s`, `H12s_rec`, `H12s_base` | Faithful |
| L123: `H*_12(r) = 2r − s₂ − I(4,6) − I(8,11) − I(12,13)`, r ≥ 1 | `H12.H12s_closed` (ℤ); `H12s_eq_Hcl` (all r) | **Proved** |
| L123: `M(r) ≤ H*_12(r)` | `Rig4Final.ncrk_le_H12s'` (hyp. `H12Base'`: r = 5, 8, 10, 12); `H12.ncrk_le_H12s` (hyp. `H12Base`); `H12.Mmax_le_H12s` | **Conditional** on named base-case hypotheses (r = 4 and r = 9 proved). Faithful induction via `ncrk_le_of_rec` |
| L125: `SR_F(T) ≤ H*_12(r)` | none | Not formalized; listed in `H12:28` only (S1) |
| L468: `H*_12(0..12)` values | `H12.H12s_values_0_12` | **Proved** |
| L468: `H*_12(13..25)` values | `H12.H12s_values_13_25` | **Proved** |
| L468: strict monotonicity | `H12.H12s_strictMono` (all of ℕ) | **Proved** (stronger) |
| L468: `H*_cl(r) − H*_cl(⌊r/2⌋) = r` for r ≥ 13 | `H12.Hcl_rec`, `IndP_div2` | **Proved** |
| L468: induction by [Tom26c, Lemma 3.1(2)] | `H12.ncrk_le_of_rec` | **Proved**, general form, no vacuity |
| Paper III Lemma 3.1(1) (k = 0, 1) and (2) | `TensorRanksII.block_core`, `PaperIV.block_core_RPQ`, `crk_blkQ_add_crk_blkR`, `ncrk_le_add_ncrk_blkQ/R` | Proved (used as tools) |
