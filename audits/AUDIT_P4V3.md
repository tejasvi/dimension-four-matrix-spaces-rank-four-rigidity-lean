# Audit of the Paper IV Lean record, version 3

Independent, read-only audit of version 3 of the Lean 4 formalization record of Paper IV. I did not write this code.
Nothing was compiled: the Lean files were read and the mathematics re-derived by hand. The clean-build log was
parsed. Constants were recomputed with exact rational arithmetic, and a dependency order was recomputed from the
source tree's import list `DEPS.txt`. All of this was done with small Python tools.

**Scope.**
- The new files are `lean/PaperIV/ExtField.lean` (277 lines), `lean/PaperIV/CdqRem.lean` (243 lines) and
  `lean/PaperIVCheck/AxThm13Ext.lean` (31 lines).
- The definitions they rely on are in `lean/PaperIV/MultilinDefs.lean`, `lean/PaperIV/Cdq.lean`,
  `lean/PaperIV/Table2.lean`, `lean/PaperIV/Thm13Uncond.lean` and `lean/PaperIV/RankMinor.lean`.
- Also audited: the import list, the clean-build log (`RESULTS.txt`, one `.out` file per module, `SOURCES.sha256`;
  `build_final/` in the release), the draft release description and the draft declaration map (`REPORT.md`). Both
  drafts were present and both were audited.
- Paper references are to Paper IV's `main.tex`. Line numbers prefixed "draft" are lines of the draft release
  description.

## (a) Statements — PASS with nits

- **`PR_le_finrank_mul_PR`.** The statement is `PR M ≤ Module.finrank F E * PR (M.map (map (algebraMap F E)))`.
  - It holds for arbitrary fields `F`, `E` with `[Algebra F E] [FiniteDimensional F E]`, for finite index types with
    decidable equality (all in `Type*`), and for `IsMdMatrix M`.
  - It is at least as strong as what the paper uses. Line 160 and the caption of Table 2 use [MZ26, Lemma 5.7] only
    in the form "`PR_{F_q}(M) ≤ e · C_d(q^e) · CR(M)`" (extension bounds `min_e e C_d(q^e)`). That form follows from
    this theorem, `CR_baseChange` and `PR_le_Cdq_uncond` applied over `E`, and `PR_le_ext_Cdq` derives it in exactly
    this way.
  - The assumptions are appropriate. Finite dimension is necessary: for an infinite extension `finrank` is `0` and
    the bound would fail for every nonzero `M`. `IsMdMatrix M` is the paper's setting. Strictly, it is not even
    needed for truth: any matrix with a decomposition is an `𝓜_d`-matrix, so for any other matrix `PR` is
    `sInf ∅ = 0`. The decomposition allows every `S ⊆ [d]`, as in the paper's definition (line 72).
- **`CR_baseChange`.** `CR (M.map (map (algebraMap F E))) = CR M`. It holds for every field extension (finiteness is
  not needed) and finite index types.
- **`PR_le_ext_Cdq`, `PR_le_ext`, `PR_le_prime_ext`.**
  - `PR_le_ext_Cdq` assumes `1 ≤ d` and `0 < Dd d |E|` and proves `PR M ≤ [E : F] · C_d(|E|) · CR M`.
  - `PR_le_ext` is the same statement with `|E|` written as `q^e` (`q = |F|`, `e = [E : F]`).
  - `PR_le_prime_ext` covers `F = ZMod p` with `E = GaloisField p e`, under `1 ≤ e`, `1 ≤ d` and `0 < Dd d (p^e)`.
    The assumption `e ≥ 1` is necessary: at `e = 0` the bound would read `PR ≤ 0`.
  - `F`, `E` and the index types are in `Type`, inherited from `PR_le_Cdq_uncond`. These are exactly
    `PR_F(M) ≤ e · C_d(q^e) · CR(M)` under `D_d(q^e) > 0`, with the paper's standing assumption `d ≥ 1`.
- **`PR_le_F2_d2`, `PR_le_F3_d2`, `PR_le_F2_d3`, `PR_le_F2_d4`.** These are exactly the inequalities of line 160 and
  of the extension rows of Table 2.
  - Each covers every `𝓜_d`-matrix (`n : Fin d → ℕ` arbitrary) over `ZMod 2` or `ZMod 3`, for `d = 2, 2, 3, 4`.
  - Each has the conclusion `(PR M : ℝ) ≤ c * CR M` with `c = 84/5`, `32/3`, `63504/1133`, `2122416000/14756081`.
  - There is no extra assumption: only `IsMdMatrix M` and finite, decidable index types in `Type`.
  - I recomputed exactly that `c = e · C_d(q^e)` at the table's `e` (3, 2, 6, 8):
    - the denominators are `D = 35, 48, 214137, 3762800655 > 0`;
    - each `c` is the minimum over `1 ≤ e ≤ 40`, and version 2's `IsLeast` theorems prove minimality over all `e`;
    - `63504/1133 = 56.04943…` and `2122416000/14756081 = 143.83331…`, so the printed `56.049` and `143.833` are
      their roundings.
- **`Cdq_rem`, `CMZ_rem`, `Cdq_isBigO`, `CMZ_isBigO`.**
  - Form of the bound: the statement is `∀ d, (1 ≤ d →) ∃ K q₀, ∀ q ≥ q₀, |… − (2^d + c₁ / q)| ≤ K / q²`. `K` and
    `q₀` are chosen after `d`, so they depend on `d` only, and `q` ranges over all naturals, not only prime powers.
    This is the `O_d(q^{−2})` statement itself, not a limit form. Version 2's `tendsto_Cdq` and `tendsto_CMZ`
    follow from it.
  - Leading coefficients: `c₁ = d 2^{d−1}(2^d − 2)` (line 156) and `d 2^d (2^d − 2)` (line 524), the paper's.
  - The `IsBigO` forms are equivalent restatements.
  - `Cdq_rem` assumes `d ≥ 1`, while the paper has `d ≥ 2`. The Lean statement is therefore stronger. At `d = 1`
    both sides equal 2. The statement also holds at `d = 0`, so the assumption is not even needed.
  - Numerical check: `q² · (remainder)` converges for `d = 1, …, 7` (for example to 24 and 88 at `d = 2`). This is
    consistent with the leading coefficients.

**Finding A1 (nit, optional).**
- *Location:* `lean/PaperIV/CdqRem.lean`, the module title (line 15), the `CMZ_rem` bullet (lines 24–25) and the
  `CMZ_rem` docstring (line 210). The declaration map reproduces them in the `CdqRem.lean` section title and the
  `CMZ_rem` entry.
- *Issue:* these cite line 156 for the expansion of [MZ26, Lemma 5.6]'s constant. Line 156 gives only its leading
  coefficient; the expansion with `O_d(q^{−2})` is at line 524. The release description already cites line 524.
- *Fix:* cite line 524. Changing a docstring means recompiling `CdqRem.lean` and `AxThm13Ext.lean`, so leaving it as
  is is acceptable.

## (b) Proofs — PASS

I re-derived every step.

- **`coefMap` lemmas.**
  - `coeff_coefMap`: `coeff m (coefMap l g) = l (coeff m g)`, with `l 0 = 0` off the support.
  - `coefMap_sum`: `coefMap l` is additive.
  - `coefMap_map_mul`: termwise `l(algebraMap(f_a) · g_b) = l(f_a • g_b) = f_a · l(g_b)` by `F`-linearity.
  - `coefMap_map`: `l(algebraMap(f_m)) = f_m · l(1) = f_m`.
  - Weighted homogeneity is preserved because the support of `coefMap l g` lies in that of `g`. The same argument
    gives `map_isWeightedHomogeneous` and `IsMdMatrix.baseChange`.
- **`eq_sum_basis`.** This is `Basis.sum_repr` applied coefficientwise:
  `coeff m g = ∑_i ω.repr(coeff m g)_i • ω_i = ∑_i ω_i · algebraMap(ω.coord_i(coeff m g))`.
- **`exists_linearMap_one`.** `ω.repr 1 ≠ 0`, so some coordinate `ω.repr 1 i` is nonzero. Then
  `l = (ω.repr 1 i)⁻¹ • ω.coord i` satisfies `l(1) = 1`.
- **Restriction of scalars (`PR_le_finrank_mul_PR`).** Take a minimal decomposition `M_E = ∑_{t<R} u_t v_tᵀ`. The new
  terms are indexed by `(t, i) ∈ Fin R × Fin e`, with the set `S_t`, the left factor
  `u'_{t,i} = coefMap (ω.coord i) u_t` and the right factor `v'_{t,i} = coefMap l (C(ω_i) · v_t)`.
  - The entries agree:
    `M = coefMap l (M_E)` (by `l(1) = 1`)
    `= ∑_t coefMap l (u_t v_t)`
    `= ∑_t ∑_i coefMap l (map(u'_{t,i}) · C(ω_i) v_t)` (by `eq_sum_basis`)
    `= ∑_{t,i} u'_{t,i} v'_{t,i}` (by `coefMap_map_mul`).
  - The left factors keep the degrees of `u_t`. In the right factors, `C(ω_i)` has weight 0, so `C(ω_i) v_t` keeps
    the degrees of `v_t`.
  - The count is `|Fin R × Fin e| = R · e`, commuted to `e · R`.
- **`CR_baseChange`.** The map `algebraMap ∘ map (algebraMap F E) : F[x] → Frac(E[x])` is injective, so
  `φ = IsFractionRing.lift` exists. Applying `φ` to `M` over `Frac(F[x])` gives `M_E` over `Frac(E[x])` entrywise
  (`IsFractionRing.lift_algebraMap`). Rank is preserved by `rank_map_ringHom` from version 2 (a ring map between fields
  preserves nonzero minors).
- **Cardinality and `GaloisField`.** `|E| = q^e` is `Module.card_eq_pow_finrank`. For `GaloisField p e`:
  - `Fintype` comes from `Finite` and `DecidableEq` classically;
  - `finrank = e` for `e ≠ 0` (`GaloisField.finrank`);
  - `|ZMod p| = p` (`ZMod.card`, with `NeZero p` supplied).
  The four row theorems apply `PR_le_prime_ext` at `(p, e) = (2, 3), (3, 2), (2, 6), (2, 8)` and take the constant
  from `table2_*_ours.1`.
- **`eval_eq_divX_divX`.** From `G = divX G · X + C(G₀)` and `divX G = divX(divX G) · X + C(G₁)`, with
  `(divX G)₀ = G₁ = −a`, we get `G(u) = (Q(u) u − a) u + 1 = 1 − a u + u² Q(u)`.
- **`rem_poly`.** Let `B` bound `|Q|` on `[0, 1]` (by compactness). The proof takes `K = 8|c|(a² + |B| + |a||B|) + 2|ca|`
  and `q₀ = ⌈2(|a| + |B| + 1)⌉ + 2`, and puts `u = 1/(q − 1)`. Every inequality holds for `q ≥ q₀`:
  1. `2(|a| + |B| + 1) u ≤ 1`, hence `u ≤ 1/2`.
  2. `|Q(u)| ≤ |B|`.
  3. `G(u) ≥ 1 − (|a| + |B|) u ≥ 1/2`, using `u² ≤ u`.
  4. The identity `c/G − c − c a u = c u² (a² − t − a u t)/G` with `t = Q(u)`.
  5. `|a² − t − a u t| ≤ a² + |B| + |a||B|`.
  6. `1/G ≤ 2`.
  7. `c a u − c a/q = c a/(q(q − 1))` with `q² ≤ 2q(q − 1)` for `q ≥ 2`.
  8. `u ≤ 2/q`, hence `u² ≤ 4/q²`.
  9. Adding up gives `K/q²`.
- **`GCd` and `GMZ`.**
  - `GCd = C(2^d) + (X + 1)^d − (X + 2)^d` has coefficient 0 equal to `2^d + 1 − 2^d = 1` and coefficient 1 equal to
    `d − d 2^{d−1}`. It evaluates to the denominator in `Cdq_eq`.
  - `GMZ = C(2^d − 1) − C(2^d − 2)(X + 1)^d` has coefficient 0 equal to `1` and coefficient 1 equal to
    `−d(2^d − 2)`. It evaluates to the denominator in `CMZ_eq`.
  - With `c = 2^d`, `c · a` is `d 2^{d−1}(2^d − 2)` and `d 2^d (2^d − 2)` respectively. `q₀` is raised to at least 2
    for `Cdq_eq` and `CMZ_eq`.
- **Forbidden constructs.** None of the three new files contains `sorry`, `admit`, an `axiom` declaration,
  `native_decide` or `set_option`. In the whole tree the only `set_option` is a linter switch
  (`linter.unusedSectionVars`) in the unchanged version-2 file `lean/MLNC/TightSup.lean`.

## (c) Byte identity — PASS

- **Lean files.** All 139 Lean files of version 2 are byte-identical (SHA-256) in the version-3 tree. The tree adds
  exactly the three new files and removes nothing.
- **`DEPS.txt`.** The first 139 lines of the version-3 import list are identical to version 2's. The three added lines
  match the project imports of the new files exactly:
  - `ExtField` imports `Thm13Uncond`, `Table2` and `RankMinor`;
  - `CdqRem` imports `Cdq`;
  - `AxThm13Ext` imports `ExtField` and `CdqRem`.
  Beyond that, all 142 lines match the project imports of their files, including the `public import` lines of
  `lean/PaperIII/`.

## (d) Build — PASS

- **Exit codes.** `RESULTS.txt` has 142 module lines. Every one has `rc=0`, and their set equals the tree's 142
  modules. All per-module timing records report exit status 0, with one compile command (Lean `v4.35.0`,
  `-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`).
- **Outputs.** Only the three check modules have non-empty output: 210 lines (`AxPaperIV`), 28 (`AxNoNamedInput`) and
  21 (`AxThm13Ext`), 259 in all. Every line is within `[propext, Classical.choice, Quot.sound]`:
  - 239 lines list exactly these three, including all 21 lines of `AxThm13Ext`;
  - 18 lines of `AxPaperIV` list a proper subset;
  - 2 lines of `AxPaperIV` (`Var`, `modeWt`) depend on no axiom.
- **Checksums.** `SOURCES.sha256` lists 143 files (the 142 Lean files and `DEPS.txt`), and all hashes match the tree.
  The log's copy of `DEPS.txt` equals the tree's.
- **Timestamps.** No module started before all its imports had finished, and at most four were compiling at once.

## (e) Draft — PASS with nits

**Checked and correct.**
- **Names.** Every backticked Lean name in both drafts exists.
- **Constants.** The constants and the `F_8`, `F_9`, `F_64`, `F_256` routes are right.
- **Counts.**
  - 142 modules: 29 `PaperIV`, 10 `TensorRanksII`, 16 `Bridge`, 37 `MLNC`, 31 `PaperIII`, 14 `PaperVI`, 2 `PaperVII`
    and 3 check modules.
  - 142/142 compiled.
  - 259 = 210 + 28 + 21 axiom lines.
  - 139 unchanged files.
  - The declaration map has 250 entries, which is every `PaperIV` declaration. The 33 new entries match the source
    kinds and docstrings exactly.
- **Version 2 DOI.** It agrees with the identifier recorded for version 2. I did not check it online.
- **Wording.** Both drafts use the "named input" framing throughout, and neither contains any of the excluded
  phrasings.
- **Not formalized list.** It now holds exactly what remains:
  - The two version-2 items (the `O_d(q^{−2})` remainder and the inequalities over `F_2`, `F_3`) are correctly
    removed.
  - The remaining items (Theorem 1.1; `Mmax` and `PR_F = ncrk_F`) are still not formalized here.
  - Nothing else in the paper is missing. The [MZ26] column of Table 2 gives weaker inequalities that follow from the
    new ones.
  - "With these, every part of Theorem 1.3 is formalized" (draft line 21) holds.
- **Building paragraph** (draft lines 163–167). It says that `lean/BUILD_ORDER.txt` lists "a dependency order in 55
  waves of at most four files". I recomputed this from `DEPS.txt`:
  - Wave by wave, take up to four ready files in `DEPS.txt` order. On the version-2 list this reproduces version 2's
    order exactly (55 waves). On the version-3 list it gives 55 waves again.
  - The new files land in waves 23 (`ExtField`), 25 (`CdqRem`) and 26 (`AxThm13Ext`), and no version-2 file moves.
  - The `lean/BUILD_ORDER.txt` prepared for the release is exactly this order and is valid: all 142 files, at most
    four per wave, every import in an earlier wave.
  - So "55" is correct for version 3; it is not a stale version-2 count. The fewest waves possible is 41 (the longest
    import chain), but the text does not claim minimality.
  - The rest of the paragraph matches the log: single-threaded `lean`, the three options, dependency order respected,
    at most four at a time.

**Finding E1 (fix before release).**
- *Location:* the release description's Status table, row "Axioms" (draft line 132), and the docstring of
  `lean/PaperIVCheck/AxThm13Ext.lean` (lines 8–9).
- *Issue:* the Status row says the `#print axioms` lines "cover every `PaperIV` declaration". The docstring says every
  theorem of the two new modules is checked.
  - Versions 1–2 did print every `PaperIV` declaration, including definitions and auxiliary lemmas.
  - `AxThm13Ext.lean` prints 21 of the 33 new declarations. It omits the definitions `coefMap`, `GCd` and `GMZ` and
    nine lemmas: `coefMap_sum`, `coefMap_isWeightedHomogeneous`, `map_isWeightedHomogeneous`, `GCd_eval`,
    `GCd_coeff_zero`, `GCd_coeff_one`, `GMZ_eval`, `GMZ_coeff_zero` and `GMZ_coeff_one`.
  - No axiom is hidden: each of the twelve is used by a printed theorem (`PR_le_finrank_mul_PR`,
    `IsMdMatrix.baseChange`, `Cdq_rem`, `CMZ_rem`), whose output includes its axioms. The claim is still literally
    false.
- *Fix:* either add the twelve `#print axioms` lines and recompile the check module (the counts become 271 and 33),
  or reword both texts. For example: "every `PaperIV` declaration of versions 1–2 and every theorem of the version-3
  modules; their three definitions and nine auxiliary lemmas are used by printed theorems".

**Finding E2 (fix before release).**
- *Location:* the release description, "What is new in version 3" (draft lines 16–48), and the declaration map
  header (lines 5–7).
- *Issue:* two version-1 module docstrings, which must stay byte-identical, now contradict the record:
  - `lean/PaperIV/Cdq.lean` lines 20–21 say "the `O_d(q^{-2})` form of the remainder in line 156 is recorded only as
    `o(q^{-1})`";
  - `lean/PaperIV/Table2.lean` lines 24–27 say "Not formalized: the partition-rank inequalities … themselves … only
    the constants are verified here".
  The only supersession note is the version-2 one (draft lines 83–84). It points to `NoNamedInput.lean` and
  `AnyFieldSR.lean`, not to the new modules.
- *Fix:* add a sentence to both drafts, for example: "The module docstrings of `Cdq.lean` (remainder 'recorded only as
  `o(q^{-1})`') and `Table2.lean` ('Not formalized: the partition-rank inequalities …') describe versions 1–2;
  `CdqRem.lean` and `ExtField.lean` supersede them."

**Finding E3 (fix before release).**
- *Location:* the declaration map header (lines 5–7).
- *Issue:* the header says "`PaperIV/NoNamedInput.lean` and `PaperIV/AnyFieldSR.lean` (the last two sections)
  supersede them". The next sentence says "The last two sections, `PaperIV/ExtField.lean` and `PaperIV/CdqRem.lean`,
  are new in version 3." The second is right: the `NoNamedInput` and `AnyFieldSR` sections are now third and fourth
  from the end.
- *Fix:* replace "(the last two sections)" by "(the two sections before the last two)" or drop it. Add the E2 note.

**Finding E4 (nit).**
- *Location:* the release description, draft lines 30–32 and 224–225.
- *Issue:* `PR_le_ext_Cdq`, `PR_le_ext` and `PR_le_prime_ext` also assume `1 ≤ d`. The text lists `D_d(q^e) > 0` (and
  `e ≥ 1`) but not `d ≥ 1`. This matches the paper's standing assumption, so it is a completeness nit only.
- *Fix:* add "`d ≥ 1`".

## Overall verdict — PASS with nits

The version-3 Lean content is correct and states what the paper claims:
- the extension-field bound, with the four inequalities over `F_2` and `F_3` exactly as in line 160 and Table 2;
- the `O_d(q^{−2})` remainders with the right leading coefficients, as explicit `K/q²` bounds;
- all version-2 files unchanged;
- a clean build with only the standard axioms.

All findings are documentation fixes. E1 can alternatively be fixed by adding twelve check lines.

| # | Section | Severity | One line |
|---|---|---|---|
| A1 | (a) | nit, optional | `CdqRem.lean` cites line 156 for the [MZ26, Lemma 5.6] remainder; it is at line 524. |
| E1 | (e) | fix | "cover every `PaperIV` declaration" is false in version 3: 3 definitions and 9 lemmas of the new modules have no `#print axioms` line (no axiom hidden). |
| E2 | (e) | fix | The stale `Cdq.lean`/`Table2.lean` docstrings ("recorded only as `o(q^{-1})`", "Not formalized: the partition-rank inequalities") are not flagged as superseded. |
| E3 | (e) | fix | The declaration map header calls both `NoNamedInput`/`AnyFieldSR` and `ExtField`/`CdqRem` "the last two sections". |
| E4 | (e) | nit | The `d ≥ 1` assumption of `PR_le_ext_Cdq`, `PR_le_ext` and `PR_le_prime_ext` is not mentioned. |
