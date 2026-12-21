> Release copy, redacted by hand: internal paths and internal names of builds, folders and project lanes were replaced by plain descriptions; the findings are unchanged. Line numbers refer to the release copy that was audited, before the fixes listed in the response.

# AUDIT PaperIV V1 FINAL #1: pre-publication audit of the PaperIV Lean release copy

Auditor: independent; I did not write the formalization. Date: 2026-12-21.
Scope: this release copy, read-only. I ran no lake, lean or build. Nothing from the paper or the Lean
was typed into an external search engine or service.

## Verdict: **PASS-with-fixes**

MUST 1 · SHOULD 6 · NOTE 10.

- The mathematics, integrity and build evidence all check out.
- The new premise-free theorems are exactly the hypothesis-carrying ones with the three hypotheses discharged.
- The one MUST is a leftover internal build-unit identifier in a redacted audit copy. That identifier makes the
  release's own redaction claims false.
- The SHOULDs are README precision fixes and readability fixes in the redacted audits and in REPORT.md.
- None of the fixes touches a `.lean` file. After editing, regenerate `SHA256SUMS`.

## 1. What was verified (no findings)

**Integrity**
- `sha256sum -c SHA256SUMS`: 196/196 OK. The list covers every file except `SHA256SUMS` itself; I checked the set
  equality both ways.
- All 89 `lean/**/*.lean` are byte-identical (`cmp`) to the internal working sources, and no working source file is
  missing from the release.
- `lean/Bridge/` and `lean/MLNC/` were checked against the three bundles' `SHA256SUMS`, run from the release root:
  - first bridge bundle: 41/41 OK (4 Bridge + 37 MLNC);
  - second bridge bundle: 5/5 OK;
  - third bridge bundle: 7/7 OK.
  - The union of the bundle files equals the release's 16 + 37 files exactly.
- The bundles' `PAPERIV_DEPENDENCIES.txt` hashes (10, 7 and 7 entries) all match the release's PaperIV and
  TensorRanksII files.
- The 10 `TensorRanksII/Ncrk*.lean` are byte-identical to the corresponding files of the published
  TensorRanksII Lean record version 2.
- The 37 MLNC files are byte-identical to the `MLNC/` folder of the MLNC Lean record version 2.

**`VERIFICATION.md` against `build_final/`**
- `RESULTS.txt` has 89 source hashes, all OK against the release files, and 89 `rc=0` lines with no other rc.
- The `.out` files correspond 1:1 to the 89 modules. 88 are 0 bytes.
- `PaperIVCheck_AxPaperIV.out` has 210 lines, one per `#print axioms` in `AxPaperIV.lean`, in the same order:
  - 190 lines with exactly `[propext, Classical.choice, Quot.sound]`;
  - 18 with a proper subset;
  - 2 with no axioms;
  - nothing else.
- The 210 entries are all 203 PaperIV declarations, the 3 bridge theorems and 4 TensorRanksII results.
- The per-file line counts and hashes in the table all match. The total is 15982 lines.
- I found 0 forbidden tokens in the 89 files (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`, `extern`, `opaque`).

**`Thm13Uncond.lean`**
- `PR_le_Cdq_uncond`, `PR_le_d2_uncond` and `PR_consequences_uncond` have binders and conclusions identical to:
  - `PR_le_Cdq` (`Thm13Part2.lean:321–323`);
  - `PR_le_d2` (`:338–341`);
  - `PR_consequences` (`Thm13PR.lean:110–115`).
- The only differences are these:
  - The hypotheses `HL`, `HS` and `H` are removed.
  - `F a b` go from `Type*` to `Type`.
- The instance binders are identical: `[Field F] [Fintype F] [DecidableEq F] [Fintype a] [Fintype b]
  [DecidableEq a] [DecidableEq b]`.
- `hd : 1 ≤ d`, `hD`, `hq : 4 ≤ q` and `hkq` are kept unchanged, and no conclusion is weakened.
- The proofs pass exactly `MZBridge.MZ_Lemma52_holds F n a b`, `MZSBridge.MZ_Schur_holds F n a b` and
  `MLNCBridge.PaperIII_Thm13_holds F n a b`.
- The bridge theorems' types are literally `PaperIV.MZ_Lemma52 F n a b` (`Bridge/MZMain.lean:13–14`),
  `PaperIV.MZ_Schur F n a b` (`Bridge/MZSMain.lean:40–41`) and `PaperIV.PaperIII_Thm13 F n a b`
  (`Bridge/Main.lean:60–61`).
  - Their binders match the definitions, with `F a b : Type`.
  - `Bridge/` contains no `Type*` at all.
- `Bridge/` (16 files) and `MLNC/` (37 files) contain none of: `axiom`, `sorry`, `admit`, `native_decide`,
  `implemented_by`, `extern`, `unsafe`, `opaque`, `instance`, `attribute`, `@[`, `macro`, `elab`, `syntax`,
  `notation`, `local` or `scoped` declarations.
  - The only `set_option` is `linter.unusedSectionVars` in `MLNC/TightSup.lean:14`.
  - Neither folder reopens `namespace PaperIV` or `TensorRanksII`.
  - PaperIV and TensorRanksII themselves have no `instance` or `attribute`.
  - Nothing in the vendored code can change the meaning of a PaperIV statement.

**README**
- Every declaration that README names exists, with the stated hypotheses. Checked individually:
  - Theorem 1.3: `MRk_eq_CR`, `sharp_at_q_succ`, `sharpEx_MRk_eq`, `PR_consequences(_uncond)`,
    `PR_le_Cdq(_uncond)`, `PR_le_d2(_uncond)`, `two_le_deltaM`;
  - constants and Table 2: `tendsto_Cdq`, `tendsto_CMZ`, `leading_coeff_half`, `DMZ_two_pos_iff`,
    `table2_decimals`;
  - rigidity and `M(9) ≤ 14`: `rank4_rigidity`, `rank_le_of_generic`, `block_RPQ`, `ncrk_le_14`, `Mmax_nine_le`,
    `Rigidity4`, `rigidity4_holds`;
  - `H*_12`: `H12s*`, `ncrk_le_H12s'`, `Mmax_le_H12s'`, `ncrk_le_of_rec`, `H12Base'`;
  - definitions and bridge: `exists_hasPRDecomp`, `MLNC.Mmax`, `PaperIV.Mmax`.
- "Not formalized" is complete against Theorem 1.2 (113–127), Theorem 1.3 (136–158), line 160 and Table 2
  (527–546).
  - Table 2 is fully covered: the direct rows by `table2`, the dashes at q = 4, 5 by `table2` and
    `DMZ_two_pos_iff`, the 8 extension values with `IsLeast` by `table2_d{2,3,4}q*`, and the roundings by
    `table2_decimals`.
- All `main.tex` line references in README, REPORT and the 25 PaperIV files are correct, including those in
  `Thm13Uncond.lean`: 136–158, 139–143, 144–151 and 152–155.
- Attribution is accurate:
  - 37 MLNC files, byte-identical to MLNC record version 2.
  - The DOIs agree with the internal notes: concept `25468399`, v2 `25475235`, Paper IV `25468760`, Tom26c
    `25458155`; MZ26 is `arXiv:2603.11038` per `refs.bib`.
  - The 16 Bridge files split per bridge as listed: 4, 5 and 7.
  - Only the PaperIII bridge imports MLNC.
  - Both licences are Apache-2.0.
- `BUILD_ORDER.txt` was checked by script against every `import` line:
  - It lists all 89 files once each, in 37 consecutive waves of at most 4.
  - It has 0 violations: every import is in an earlier wave or is Mathlib.
  - The wave start times in `RESULTS.txt` agree.
- `lakefile.toml`:
  - It has 5 libs with `X.+` globs. `PaperIV.+` does not capture `PaperIVCheck`.
  - Mathlib rev is `56a005855ea17e0b0958f73ec801ae140b0a1679`, and `lean-toolchain` is `v4.35.0`.

**Leaks**
- None of the required tokens appears, except:
  - substrings inside SHA-256 hex strings;
  - "from-scratch" (`scratch`);
  - `build_final/PaperIV_*.out` file names (case-insensitive `paperiv_`).
- No email addresses, no non-Apache/GitHub URLs and no internal paths are present. The one remaining leak is M1.

**REPORT.md**
- It lists all 203 PaperIV declarations, set-equal to the source. Kinds match the source for all 203.
- It covers the 3 `Thm13Uncond` theorems, and its total line is right.
- I found no overclaim: conditional theorems are marked as "assuming …", and the uncond docstrings are accurate.

## 2. Findings

### MUST

**M1. A leftover internal build-unit identifier contradicts the redaction claims.**
- `audits/AUDIT_BRIDGE_PAPERIII_THM13_1.md:40` still contained an internal build-unit identifier (a 15-digit
  number, in a parenthesis "(unit … and earlier)").
- The original line was not touched by redaction.
- This contradicts:
  - the file's own header (line 1: "Internal paths, build-host and unit names were removed");
  - `VERIFICATION.md:106–107` ("build host and internal build identifiers removed").
- *Fix:* replace the parenthesis with "(in earlier build units)", then regenerate `SHA256SUMS`.

### SHOULD

**S1. The headline universe restriction is incomplete.**
- `README.md:17` says "Over every finite field `F = F_q` with `F : Type`".
- The three `_uncond` theorems also require the matrix index types `a b : Type` (`Thm13Uncond.lean:37–38`).
- The detailed sections (`README.md:101–102, 107`, table rows 144–146) correctly say `F a b : Type`.
- *Fix:* "with `F` and the matrix index types `a`, `b` in `Type`".

**S2. The headline drops `d ≥ 2` from `PR < 2^d k`.**
- `README.md:21–22` reads "…; `PR < 2^d k` for `2 ≤ k ≤ q`".
- The Lean conclusion is `2 ≤ d → PR M < 2 ^ d * CR M` (`Thm13Uncond.lean:63`), as in the paper (line 139, "for
  every `d ≥ 2`").
- *Fix:* "`PR < 2^d k` (`d ≥ 2`), all for `2 ≤ k ≤ q`".

**S3. The hypotheses table omits `H12Base`.**
- `README.md:140–148` does not list `H12Base` (`H12.lean:256`). It is a `def … : Prop` premise of
  `ncrk_le_H12s` (`H12.lean:264`) and `Mmax_le_H12s` (`H12.lean:283`), both of which are shipped and
  axiom-checked.
- *Fix:* add the row "`H12Base` | `M(5) ≤ 7`, `M(8) ≤ 13`, `M(9) ≤ 14`, `M(10) ≤ 16`, `M(12) ≤ 21` | superseded
  by `H12Base'` (its `r = 9` case is `ncrk_le_14`); premise of `ncrk_le_H12s`, `Mmax_le_H12s`".

**S4. The bridge audit copies lack their post-audit notes.**
- The internal delivery notes record that the README remarks were applied after the audits:
  - the first bridge's delivery note (lines 28–29): R1 and R2 applied;
  - the third bridge's delivery note (line 34): N1 applied, "README only".
- So the folder `SHA256SUMS` cited in the audits differs from that of the bundles actually vendored:

  | Audit | Cited `SHA256SUMS` | Current bundle `SHA256SUMS` |
  |---|---|---|
  | `AUDIT_BRIDGE_PAPERIII_THM13_1.md:6` | `7322c629…` | `56ecfe9a…` |
  | `AUDIT_BRIDGE_MZS_1.md:6` | `6f3be8e3…` (tarball `2c292f31…`) | `7fa86673…` (tarball `b779f352…`) |

- The Lean files are unaffected: the release matches the current bundle sums.
- A reader of the release sees unresolved README issues (THM13 §5, R1 and R2) and hashes that match nothing.
- *Fix:* extend each header note (line 1):
  - THM13: "After this audit the bundle README was revised per R1–R2 (README only); the bundle `SHA256SUMS` is now
    `56ecfe9a…`."
  - MZS: likewise for N1 and `7fa86673…`.

**S5. Some redaction substitutions made the audit copies garbled or self-contradictory.**
- (a) THM13 R1 and R2 no longer make sense.
  - `AUDIT_BRIDGE_PAPERIII_THM13_1.md:117` says "R1. 'on a fresh build host' (l.30) is internal
    build-infrastructure vocabulary". Replacing the internal word with "host" destroyed the point of
    the remark.
  - `:121`: "The file name `the dependency list` also carries an internal label" is meaningless.
  - Similarly, `AUDIT_BRIDGE_MZ52_1.md:119` lists "build host" as an internal label.
  - *Fix:*
    - R1: "R1. The README used internal build-infrastructure vocabulary (l.30). Suggest 'in a fresh build
      directory'…".
    - R2: "…and the dependency list's original file name carry internal labels".
    - MZ52: "no internal build vocabulary".
- (b) Distinct builds were collapsed into one placeholder.
  - `AUDIT_PAPERIV_M1_1.md:192–196` (N7) now says that the brief's build does not match the current hashes, that
    the same build matches all 13, and to cite the same build.
  - The same collapse occurs in:
    - `AUDIT_PAPERIV_M1_1_RESPONSE.md:24` (a dangling reference to two earlier builds);
    - `AUDIT_PAPERIV_M1_2.md:8, 22` (baseline build) against `:10, 127` (current build);
    - `M1_2:11`: "`diff -r the src directory of the build the source tree`".
  - *Fix:* use numbered placeholders ("build 1", "build 3", "build 4", "build 5") consistently.
- (c) Three response files have an unbalanced backtick: `AUDIT_PAPERIV_M1_1_RESPONSE.md:26`,
  `AUDIT_PAPERIV_M1_2_RESPONSE.md:21` and `AUDIT_PAPERIV_M2_1_RESPONSE.md:23`, each reading "in \`the internal
  archive (…).".
  - *Fix:* "in an internal archive (…)."

**S6. Two REPORT docstring cells are cut mid-sentence.**
- The first-sentence extractor split at an abbreviation:
  - `REPORT.md:105` (`DMZ_two_pos_iff`) ends at "(Table 2 notes, "`q ≥ 4` vs.";
  - `REPORT.md:205` (`dQrow`) ends at "…line 88), i.e.".
- *Fix:* use the full sentences (`Table2.lean:39–40`, `Rig4Dual.lean:134`).

### NOTE

- **N1.** `README.md:147`: the `Rigidity4` status "proved (`rigidity4_holds`)" holds only for infinite `K`
  (`Rig4Final.lean:49`, `[Infinite K]`). *Fix:* "proved for every infinite `K`".
- **N2.** `README.md:3–4`: "formalization of Theorem 1.3" omits that the `O_d(q^{-2})` remainder is not
  formalized (this is listed under "Not formalized"). The sentence also lacks a colon before the citation block.
  *Fix:* "…of Theorem 1.3 (except the `O_d(q^{-2})` remainder), … of the paper:".
- **N3.** `README.md:45`: "with responses" applies only to the PaperIV audits; the bridge audits have none. None of
  the shipped audits covers `Thm13Uncond.lean`; it is checked only in this audit. *Fix:* "(responses for the
  PaperIV audits)". Optionally ship this audit.
- **N4.** The `AUDIT_PAPERIV_*.md:1` headers say only that paths were made package-relative. As a result
  `lean/...` reads as if the shipped files were audited, but the audited versions predate the fixes. For example,
  `M1_1:193` gives `Thm13Part1` as `7866a8…`, while the release has `7583a713…`. *Fix:* add "the file versions
  audited predate the fixes listed in the responses".
- **N5.** Some placeholders produce double articles or awkward phrases:
  - "the copy `a working copy`" and "current `the Paper IV library sources`" in `AUDIT_BRIDGE_PAPERIII_THM13_1.md:30–31`
    and `AUDIT_BRIDGE_MZ52_1.md:23–24`;
  - "the current `the source tree`" in `AUDIT_PAPERIV_M2_1.md:89`;
  - "checked against final" in `AUDIT_PAPERIV_M1_2.md:41`.

  *Fix:* rephrase as plain prose.
- **N6.** `REPORT.md:96` (`table2`) and `:130` (`MZ_Schur`) are cut with "..." mid-word or mid-formula. *Fix:* end
  at a sentence boundary.
- **N7.** `REPORT.md:3` says "(in build order)". The module order is a valid dependency order, but it is not
  `BUILD_ORDER.txt`'s: `Cdq` is in wave 1 but listed fifth, and `Thm13Uncond` is in wave 24 but listed last.
  *Fix:* "in a dependency order".
- **N8.** Some build claims have no evidence in `build_final/`:
  - the build options at `README.md:67–70`;
  - "into an empty olean directory" at `README.md:42`.

  `RESULTS.txt` records no command line. *Fix:* record the command and options in the `RESULTS.txt` header or in
  `VERIFICATION.md`.
- **N9.** `VERIFICATION.md:107–108` says the `LICENSE` files, `lakefile.toml` and `lean-toolchain` are
  byte-identical to "the internal record". The internal documentation folder contains only `README.md` and
  `REPORT.md` (both identical), so the claim cannot be checked. *Fix:* limit it to the Lean sources, or name the
  reference.
- **N10.** The vendored files carry no copyright or licence header, unlike the PaperIV and TensorRanksII files.
  Licensing is still consistent, since the MLNC record is Apache-2.0 too. Also, "The 37 files"
  (`README.md:49–50`) are 37 of that record's 38 Lean files; the root `MLNC.lean` is not vendored. *Fix
  (optional):* at `README.md:13`, add "vendored files are covered by `LICENSE`; see Attribution". At line 50, say
  "all of its `MLNC/` modules".

## 3. Fix checklist

1. Fix M1 (`AUDIT_BRIDGE_PAPERIII_THM13_1.md:40`).
2. Fix S4 and S5 in `audits/`.
3. Fix S1, S2 and S3 in `README.md`.
4. Fix S6 in `REPORT.md`.
5. Optionally apply the NOTEs.
6. Regenerate `SHA256SUMS` and re-run `sha256sum -c`.
7. Re-grep for the leak tokens and for `\b[0-9a-f]{12,63}\b` outside the hash tables.

No `.lean` file needs to change, so `build_final/` and the hashes in the `VERIFICATION.md` table stay valid.
