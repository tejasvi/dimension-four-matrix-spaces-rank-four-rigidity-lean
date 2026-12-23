# PaperIV — Lean 4 companion record (version 4)

Lean 4 / Mathlib formalization of Theorem 1.3 (including the `O_d(q^{-2})` remainder of `C_d(q)` and, through
field extensions, the partition-rank bounds over `F_2` and `F_3` of line 160 and Table 2), Theorem 1.2(1) and
Theorem 1.2(2), including its slice-rank consequence and its table of `M(0), …, M(10)` over every field, of the paper,
with no named input:

> Tejasvi Singh Tomar, *Improving the 5/3 Bound for 4-Dimensional Matrix Spaces, Rank-4 Rigidity, and
> Sharper Finite-Field Multilinear Partition-Rank Bounds* (2026). Zenodo `10.5281/zenodo.25468760`.

References of the form "line N" point to lines of the paper's LaTeX source `main.tex`. "[Tom26c]" is the
companion paper on multilinear non-commutative rank (Zenodo `10.5281/zenodo.25458155`); "[MZ26]" is
Moshkovitz–Zhu, arXiv:2603.11038.

License: Apache-2.0 (see `LICENSE`).

## What is new in version 4

Version 3 of this record is Zenodo `10.5281/zenodo.25544201` (concept `10.5281/zenodo.25480024`). Version 4 adds, with
no named input, one module, `lean/PaperIV/EveryField.lean`, with the check module `lean/PaperIVCheck/AxEveryField.lean`.
All 142 Lean files of version 3 are unchanged (`lean/lakefile.toml` and `lean/BUILD_ORDER.txt` are replaced).

- **The table of Theorem 1.2(2) over every field** (`MF_values`, lines 113–125). Theorem 1.2 defines `M(r)` as a maximum
  over all fields and formats and states the values "over every field `F`". For a field `F : Type`, `MF F r` is `M(r)`
  over `F`: the largest `ncrk_F(L)` over matrix spaces `L ⊆ Mat_{m×n}(F)` (index types in `Type`) whose commutative rank
  over `F̄` is `r` (`crk (PaperIII.bc (AlgebraicClosure F) L)`). For every field `F`, finite or infinite,
  `MF F 0, …, MF F 10` are 0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16.
  - The upper bounds are the bounds over every field, `ncrk_F(L) ≤ H*_12(crk(L_{F̄}))` (`ncrk_le_H12s_anyField`).
  - The lower bounds are spaces defined over `F` itself: the three-generator spaces `L_r` of the MLNC record (built over
    every field; `crk = r` over `F̄`, `ncrk = ⌊3r/2⌋`, `wit_dim3`) and `X(2, 5)` (`crk = 6` over `F̄`, `crk_bc_Xsp`;
    `ncrk = 10`), combined as `L_r` (`r ≤ 5`) and `X(2, 5) ⊕ L_{r−6}` (`6 ≤ r ≤ 10`), with `PaperVI.dsum`. Their commutative rank over `F̄` comes from the base change of a span and of a direct sum
    (`bc_span`, `bc_dsum`) and `MLNCBridge.crk_span_eq`.

## What is new in version 3

Version 2 of this record is Zenodo `10.5281/zenodo.25539230` (concept `10.5281/zenodo.25480024`). Version 3 adds, with
no named input, two modules, `lean/PaperIV/ExtField.lean` and `lean/PaperIV/CdqRem.lean`, with the check module
`lean/PaperIVCheck/AxThm13Ext.lean`. All 139 Lean files of version 2 are unchanged (`lean/lakefile.toml` and
`lean/BUILD_ORDER.txt` are replaced). With these, every part of Theorem 1.3 is formalized.

- **The extension-field argument** of [MZ26, Lemma 5.7] (line 160), in `ExtField.lean`:
  - `PR_le_finrank_mul_PR`: for every finite field extension `E/F` (any fields) and every `𝓜_d`-matrix `M` over `F`,
    `PR_F(M) ≤ [E : F] · PR_E(M_E)`, where `M_E` is `M` with its coefficients mapped into `E`. The proof is by
    restriction of scalars: each left factor of a decomposition over `E` is written in an `F`-basis of `E`, and an
    `F`-linear map `l : E → F` with `l(1) = 1` is applied to the coefficients, so each term over `E` gives `[E : F]`
    terms over `F`.
  - `CR_baseChange`: `CR(M_E) = CR(M)`.
- **Theorem 1.3(2) through an extension:** `PR_le_ext_Cdq` and `PR_le_ext`: over finite fields `F ⊆ E` with
  `q = |F|`, `e = [E : F]`, `d ≥ 1` and `D_d(q^e) > 0`, `PR_F(M) ≤ e · C_d(q^e) · CR(M)`. `PR_le_prime_ext`: over
  `F_p` (`ZMod p`), the same for every `e ≥ 1` with `D_d(p^e) > 0` (the extension is `GaloisField p e`).
- **The bounds of line 160 and Table 2 as inequalities**, for every `𝓜_d`-matrix `M` (index types in `Type`):
  - `PR_le_F2_d2`: `PR_{F_2}(M) ≤ (84/5) CR(M)` for `d = 2`, via `F_8`;
  - `PR_le_F3_d2`: `PR_{F_3}(M) ≤ (32/3) CR(M)` for `d = 2`, via `F_9`;
  - `PR_le_F2_d3`: `PR_{F_2}(M) ≤ (63504/1133) CR(M)` (`≈ 56.049`) for `d = 3`, via `F_64`;
  - `PR_le_F2_d4`: `PR_{F_2}(M) ≤ (2122416000/14756081) CR(M)` (`≈ 143.833`) for `d = 4`, via `F_256`.

  Here `F_2 = ZMod 2` and `F_3 = ZMod 3`. Version 2 verified only these constants and their minimality over `e`
  (`PaperIV.Table2`).
- **The remainder of line 156**, in `CdqRem.lean`:
  - `Cdq_rem`: for every `d ≥ 1` there are `K` and `q₀` such that
    `|C_d(q) − (2^d + d 2^{d−1}(2^d − 2)/q)| ≤ K/q²` for all `q ≥ q₀`, i.e.
    `C_d(q) = 2^d + d 2^{d−1}(2^d − 2)/q + O_d(q^{−2})`.
  - `CMZ_rem`: the same for the constant of [MZ26, Lemma 5.6], with leading coefficient `d 2^d (2^d − 2)` (line 524).
  - `Cdq_isBigO`, `CMZ_isBigO`: the same statements in `Asymptotics.IsBigO` form as `q → ∞`.

  Version 2 proved only the limits of `q(C_d(q) − 2^d)` and `q(C^{MZ}_d(q) − 2^d)`.
- The module docstrings of `Cdq.lean` (the remainder "recorded only as `o(q^{-1})`") and `Table2.lean` ("Not
  formalized: the partition-rank inequalities …") describe versions 1–2; `CdqRem.lean` and `ExtField.lean`
  supersede them.

## What is new in version 2

Version 1 of this record is Zenodo `10.5281/zenodo.25480026`. Version 2 proves the named inputs `H12Base'` and
`H12Base` of version 1 over every infinite field, so that `M(r) ≤ H*_12(r)` holds with no named input, and completes
Theorem 1.2(2), including its slice-rank consequence. No statement or proof of version 1 changed: its theorems keep their
named inputs, and the new module `lean/PaperIV/NoNamedInput.lean` proves the inputs and states the results without
them (names ending in `_final` or `_holds`).

- `M(5) ≤ 7` and `M(8) ≤ 13` (Paper III, Propositions 3.3 and 3.5): `PaperVII.base5`, `PaperVII.base8`, which
  transfer the proofs of the Paper III Sections 3–4 Lean record (version 6, Zenodo `10.5281/zenodo.25500860`) over
  every infinite field. `M(12) ≤ 21` (Paper III, Theorem 1.2(1)):
  `PaperIII.ncrkBound_twelve_final`.
- `M(10) ≤ 16` (`ncrk_le_16_final`, for index types `m n : Type`, as for `H12Base'`) is derived through Paper VI's
  Theorem 1.1(2), `M(11) ≤ 17`, by adding a `1 × 1` block: a space with `crk = 10` plus a `1 × 1` block has
  `crk = 11` and one more in `ncrk` (`PaperVI.crk_dsum`, `PaperVI.ncrk_dsum`), so `PaperVI.ncrk_le_17` gives
  `M(10) ≤ 16`. This is a different route from the paper's own proof (lines 438–466), which is not formalized, and it
  is why `PaperVI` modules are included.
- Hence `h12Base'_holds` and `h12Base_holds`, and `M(r) ≤ H*_12(r)` with no named input (`ncrk_le_H12s_final`,
  `Mmax_le_H12s_final`).
- The lower bounds `M(9) ≥ 14` and `M(10) ≥ 16`, from the spaces `X(2,5) ⊕ L₃` and `X(2,5) ⊕ L₄` (`L_r` the
  three-generator space of the MLNC record with `crk = r` and `ncrk = ⌊3r/2⌋`, `PaperVI.exists_dim3_space`; the paper,
  at line 434, uses `X(2,5) ⊕ Alt₃ ⊕ E₁₁` and `X(2,5) ⊕ Alt₃^{⊕2}` in independent variables), give
  `M(9) = 14` and `M(10) = 16` (`Mmax_nine_eq_final`, `Mmax_ten_eq_final`), and the table
  `(M(0), …, M(10)) = (0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16)` of Theorem 1.2(2) (`Mmax_values_final`).
- Over every field and for slice rank (`lean/PaperIV/AnyFieldSR.lean`): `ncrk_le_H12s_anyField`, over every field
  `F`, `ncrk_F(L) ≤ H*_12(r)` with `r = crk(L_{F̄})`; and `sliceRank_le_H12s`, the slice-rank consequence of
  Theorem 1.2(2) (line 125): every order-3 tensor `T` over `F` has `SR_F(T) ≤ H*_12(r)` with
  `r = max_{x ∈ F̄^a} rank M(x)` (the paper states it for `r ≥ 1`; it holds for every `r`). Index types are in `Type`.
  They follow from the bounds over the algebraically closed field `F̄`, Paper III, Lemma 2.1 (`ncrk_F(L) ≤ ncrk(L_{F̄})`)
  and `SR_F(T) ≤ ncrk_F` of the slice pencil, from the included modules `PaperIII.AnyField` and `PaperIII.SliceRank`.
- No named input remains in the results of this paper. Modules included from other records keep their own forms
  with named inputs (in the included `PaperVI` modules, `ncrk_le_H17s'` and `ncrk_le_H17s` with `H17Base'` and
  `H17Base`); the results of this paper do not use them, and the PaperVI Lean record, version 2, proves those inputs.
- Docstrings of version-1 modules describe version 1; where they call an item not formalized or a named input (for
  example in `Rig4Final.lean` and `H12.lean`), `NoNamedInput.lean` and `AnyFieldSR.lean` supersede them.
- The new modules use 47 modules included byte-identically from the Paper VII Lean record, version 2 (Zenodo
  `10.5281/zenodo.25511722`): 31 `PaperIII` modules (from the Paper III Sections 3–4 Lean record that it includes),
  14 `PaperVI` modules (from the PaperVI Lean record, version 1, Zenodo `10.5281/zenodo.25494294`, that it includes)
  and 2 `PaperVII` modules (`PaperIIIBase`, `Statements`). All 89 Lean files of version 1 are unchanged, including the
  check module `lean/PaperIVCheck/AxPaperIV.lean` (`lean/lakefile.toml` and `lean/BUILD_ORDER.txt` are replaced); the new
  files are `lean/PaperIV/NoNamedInput.lean`, `lean/PaperIV/AnyFieldSR.lean` and the check module
  `lean/PaperIVCheck/AxNoNamedInput.lean`, which prints the axioms of the new declarations and of the theorems of the included modules that they use.

## Headline results

Over every finite field `F = F_q`, with `F` and the matrix index types `a b` in `Type`, and with no named
input:
* **Theorem 1.3(1)**:
  - `MRk_eq_CR`: `MRk_{F_q}(M) = CR(M)` whenever `CR(M) ≤ q`.
  - Sharpness at `q + 1`: `sharp_at_q_succ`, `sharpEx_MRk_eq`.
  - `PR_consequences_uncond`: `PR = 1` at `k = 1`; `PR ≤ 4k − δ_M(k)` (`d = 2`); `PR ≤ 2^d k − d δ_M(k)`
    (`d ≥ 3`); `PR < 2^d k` for `d ≥ 2` and `2 ≤ k ≤ q`.
* **Theorem 1.3(2)**:
  - `PR_le_Cdq_uncond`: `PR(M) ≤ C_d(q) CR(M)` whenever `D_d(q) > 0`.
  - `PR_le_d2_uncond`: `PR ≤ 4(q−1)/(q−3) CR = (4 + 8/(q−3)) CR` for `d = 2`, `q ≥ 4`.
  - The constants, the halved leading `1/q` coefficient, and all of Table 2.
  - New in version 3: the `O_d(q^{-2})` remainders `Cdq_rem` and `CMZ_rem`; the extension-field bound
    `PR_le_finrank_mul_PR`, `PR_le_ext` and `PR_le_prime_ext`; and the inequalities of line 160 and Table 2:
    `PR ≤ (84/5) CR` over `F_2` and `PR ≤ (32/3) CR` over `F_3` (`d = 2`), and the `d = 3, 4` rows over `F_2`
    (`PR_le_F2_d2`, `PR_le_F3_d2`, `PR_le_F2_d3`, `PR_le_F2_d4`).

Over every infinite field, with no named input:
* **Theorem 1.2(1)**: `rank4_rigidity`. `crk Q = 4` and `ncrk Q = 6` imply `d_Q = d_Q^row = 6`.
* **`M(9) ≤ 14`**: `ncrk_le_14`, `Mmax_nine_le`.
* **Theorem 1.2(2)** (new in version 2): `M(r) ≤ H*_12(r)` (`ncrk_le_H12s_final`; `Mmax_le_H12s_final` for
  Paper III's `M(r)`), `M(10) ≤ 16` (`ncrk_le_16_final`), and, for Paper III's `M(r)` (`Mmax`), `M(9) = 14` and
  `M(10) = 16` (`Mmax_nine_eq_final`, `Mmax_ten_eq_final`) and the table
  `(M(0), …, M(10)) = (0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16)` (`Mmax_values_final`); the closed form of `H*_12` (`H12s_closed`). Version 1's forms with the named input
  `H12Base'` (`ncrk_le_H12s'`, `Mmax_le_H12s'`) are kept, and `H12Base'` is proved (`h12Base'_holds`).

Over every field `F` (index types in `Type`), with no named input (new in version 2):
* **Theorem 1.2(2)**: `ncrk_le_H12s_anyField`, `ncrk_F(L) ≤ H*_12(r)` with `r = crk(L_{F̄})`; and its slice-rank
  consequence `sliceRank_le_H12s`, `SR_F(T) ≤ H*_12(r)` with `r = max_{x ∈ F̄^a} rank M(x)`.

## Status

| | |
|---|---|
| Toolchain | Lean `v4.35.0` (`lean/lean-toolchain`) |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Modules | 144. Library: 30 `lean/PaperIV/*.lean` (namespace `PaperIV`; `NoNamedInput.lean` and `AnyFieldSR.lean` are new in version 2, `ExtField.lean` and `CdqRem.lean` in version 3, `EveryField.lean` in version 4); 10 `lean/TensorRanksII/Ncrk*.lean` (namespace `TensorRanksII`, byte-identical to the corresponding modules of the published TensorRanksII Lean record version 2); 16 `lean/Bridge/*.lean` and 37 `lean/MLNC/*.lean` (vendored, see "Attribution"); 31 `lean/PaperIII`, 14 `lean/PaperVI` and 2 `lean/PaperVII` modules (included from the Paper VII Lean record, version 2, see "Attribution"). Check: 4 modules, `lean/PaperIVCheck/AxPaperIV.lean` (version 1), `lean/PaperIVCheck/AxNoNamedInput.lean` (version 2), `lean/PaperIVCheck/AxThm13Ext.lean` (version 3) and `lean/PaperIVCheck/AxEveryField.lean` (version 4). |
| Build | clean from-scratch build into an empty olean directory: 144/144 modules compiled, 0 errors, 0 warnings (`build_final/`) |
| Axioms | all 280 `#print axioms` lines (210 in `AxPaperIV`, 28 in `AxNoNamedInput`, 33 in `AxThm13Ext`, 9 in `AxEveryField`) depend only on `[propext, Classical.choice, Quot.sound]` or a subset (see `VERIFICATION.md`). They cover every `PaperIV` declaration, the three bridge theorems, the forms of Theorem 1.3 with no named input, and the theorems of the included modules that the new modules use. |
| Forbidden constructs | no `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque` |
| Review | independent statement-faithfulness audits of the `PaperIV` modules (three passes, with responses), independent proof audits of the three bridges, and a final audit of the version-1 release copy (with response); for version 2, an independent audit of the new module and the documentation changes, by an auditor that did not write the code, with response (`audits/AUDIT_V2_P4P6.md`, `audits/AUDIT_V2_P4P6_RESPONSE.md`; the report covers version 2 of this record and of the PaperVI Lean record), and a delta audit of the slice-rank and every-field forms (`audits/AUDIT_V2_P4P6_DELTA.md`, with response `audits/AUDIT_V2_P4P6_DELTA_RESPONSE.md`); for version 3, an independent audit of the two new modules and the documentation changes, with response (`audits/AUDIT_P4V3.md`, `audits/AUDIT_P4V3_RESPONSE.md`); for version 4, an independent audit of the new module, together with the corresponding module of the PaperVI Lean record (`audits/AUDIT_P6V5_P4V4.md`, `audits/AUDIT_P6V5_P4V4_RESPONSE.md`); all in `audits/` |

## Attribution

`lean/MLNC/` is the Lean library of the MLNC Lean record (Zenodo concept `10.5281/zenodo.25468399`). It holds
all 37 modules of that record's `MLNC/` folder, byte-identical to its version 2 (`10.5281/zenodo.25475235`). The
record's root import file `MLNC.lean` is not vendored.

`lean/Bridge/` comes from that record's author. It derives three results from that library and from Mathlib,
which in this record were first taken as the named inputs `PaperIII_Thm13`, `MZ_Lemma52` and `MZ_Schur`:
* `MLNCBridge.PaperIII_Thm13_holds` (`Bridge/Iface`, `Encode`, `Mmax`, `Main`). It translates between the
  polynomial `𝓜_d`-matrices used here and the coefficient arrays of the MLNC library, and proves
  `MLNC.Mmax ≤ PaperIV.Mmax`.
* `MZBridge.MZ_Lemma52_holds` (`Bridge/MZIface`, `Dkss`, `Order`, `MZGlue`, `MZMain`). It uses a multiplicity
  Schwartz–Zippel lemma.
* `MZSBridge.MZ_Schur_holds` (`Bridge/MZSIface`, `MZSDomain`, `MZSInit`, `MZSRank`, `MZSPrAux`, `MZSPr`,
  `MZSMain`). It uses a power-series Schur complement.

Both directories are vendored unchanged and are covered by `LICENSE` (Apache-2.0, the licence of the MLNC record
too). The independent proof audits of the three bridges are in `audits/` (`AUDIT_BRIDGE_*`).

`lean/PaperIII/` (31 modules), `lean/PaperVI/` (14 modules) and `lean/PaperVII/` (2 modules) are included
byte-identically from the Paper VII Lean record, version 2 (Zenodo `10.5281/zenodo.25511722`, concept
`10.5281/zenodo.25508795`), which itself includes the Paper III Sections 3–4 Lean record (version 6, Zenodo
`10.5281/zenodo.25500860`) and the PaperVI Lean record (version 1, Zenodo `10.5281/zenodo.25494294`). They are the import closure of `PaperVII.PaperIIIBase`,
`PaperVI.M11Upper`, `PaperVI.Lower` and `PaperIII.SliceRank`; their hashes are listed in `VERIFICATION.md`.

## Building

The recorded build compiled each file directly with `lean` (single-threaded, options
`-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false`) against a prebuilt Mathlib at the
commit above, into an empty olean directory. Every module was compiled once all its imports were compiled, at
most four at a time; `lean/BUILD_ORDER.txt` lists a dependency order in 56 waves of at most four files, each wave
depending only on earlier ones.

`lean/lakefile.toml` is provided for convenience (`lake exe cache get && lake build`), but the recorded
build did not go through Lake.

## What is formalized

"Named input" means a cited result taken as an explicit hypothesis (a `Prop`-valued definition) of the theorems
that use it. Every named input of this record is proved (see "Named inputs"); none remains.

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
  matrix-space results are stated over every infinite field `K`; the paper states them over `F̄`. The forms of
  Theorem 1.2(2) in `AnyFieldSR.lean` hold over every field `F`, with `r = crk(L_{F̄})`.
- **`d_Q` and `d_Q^row`** (line 88): `d_Q = dQ Q` is the dimension of the span of all images (column-space
  dimension); `d_Q^row = dQrow Q` is the dimension of the span of all row spaces.
- **`M(r)`**, the maximum `ncrk` over spaces with `crk = r` over all fields, is `Mmax r`: the supremum over
  algebraically closed fields `K : Type`. `Thm13PR.lean` explains why this equals the paper's `M(r)`; that
  equality is not formalized.

### Theorem 1.3 (finite-field partition rank), lines 136–158
- **(1)**
  - `MRk_eq_CR`; sharpness `sharp_at_q_succ` (`CR = q + 1`, `MRk ≤ q`) and `sharpEx_MRk_eq` (`MRk = q`).
  - Partition-rank consequences: `PR_consequences`, with the named input `PaperIII_Thm13`
    ([Tom26c, Theorem 1.3(1)–(2)]), for all universes. `PR_consequences_uncond` has no named input, for
    `F a b : Type`.
  - `two_le_deltaM`: `δ_M(k) ≥ 2`.
- **(2)**
  - `PR_le_Cdq` and `PR_le_d2`, with the named inputs `MZ_Lemma52` ([MZ26, Lemma 5.2]) and `MZ_Schur`
    ([MZ26, Definition 4.3, Propositions 4.4–4.5]), for all universes.
  - `PR_le_Cdq_uncond` and `PR_le_d2_uncond` have no named input, for `F a b : Type`.
  - The averaging argument itself is proved in `Thm13Part2.lean`.
- **Constants** (`Cdq.lean`, `CdqRem.lean`):
  - `C_1(q) = 2`, `D_2(q) = (q−1)(q−3)`, `C_2(q) = 4(q−1)/(q−3)`.
  - The leading `1/q` coefficients: `q(C_d(q) − 2^d) → d 2^{d−1}(2^d − 2)` and
    `q(C^{MZ}_d(q) − 2^d) → d 2^d(2^d − 2)` (`tendsto_Cdq`, `tendsto_CMZ`). `leading_coeff_half`: the first
    is half the second.
  - The remainders (line 156; new in version 3): `Cdq_rem`, `|C_d(q) − (2^d + d 2^{d−1}(2^d − 2)/q)| ≤ K/q²` for
    `q ≥ q₀`, with `K` and `q₀` depending only on `d` (`d ≥ 1`); `CMZ_rem`, the same for `C^{MZ}_d(q)` with leading
    coefficient `d 2^d (2^d − 2)`; `Cdq_isBigO`, `CMZ_isBigO` in `IsBigO` form. The proof writes
    `C_d(q) = 2^d / G(u)` with `u = 1/(q−1)` and a polynomial `G` with `G(0) = 1` (`rem_poly`).
- **Table 2** (`Cdq.lean`, `Table2.lean`):
  - All entries.
  - For each extension row and both columns, the value is the exact minimum of `e · C(q^e)` over admissible
    `e ≥ 1`, attained at the printed `e` (`IsLeast`).
  - MZ's `d = 2` threshold `q ≥ 6` (`DMZ_two_pos_iff`) and the printed roundings (`table2_decimals`).
- **Extension fields** (line 160 and Table 2; `ExtField.lean`, new in version 3):
  - `PR_le_finrank_mul_PR`: `PR_F(M) ≤ [E : F] · PR_E(M_E)` for every finite extension `E/F` ([MZ26, Lemma 5.7]),
    and `CR_baseChange`: `CR(M_E) = CR(M)`.
  - `PR_le_ext_Cdq`, `PR_le_ext`: `PR_F(M) ≤ e · C_d(q^e) · CR(M)` over finite fields `F ⊆ E` with `d ≥ 1` and
    `D_d(q^e) > 0`; `PR_le_prime_ext` over `F_p` with `E = GaloisField p e`.
  - The extension rows of Table 2 as inequalities: `PR_le_F2_d2` (`84/5`, `F_2`), `PR_le_F3_d2` (`32/3`, `F_3`),
    `PR_le_F2_d3` (`63504/1133`, `F_2`, `d = 3`), `PR_le_F2_d4` (`2122416000/14756081`, `F_2`, `d = 4`).

### Theorem 1.2(1) (rank-4 rigidity), line 116
- `rank4_rigidity`, with no named input.
- The proof follows lines 413–430: the six-column case by the type of `R(Q_0)`, the general case by a minimal
  compression `(p, q)`.
- Where the paper uses the `Alt₃` normal form, [Tom26c, Lemma 3.2] and the gcd of `2 × 2` minors, the Lean
  proof uses instead:
  - generic-point rank arguments (`rank_le_of_generic`);
  - the rank-2 structure theorem of the TensorRanksII record;
  - `crk ≤ 1 ⇒ ncrk ≤ 1`.
- `block_RPQ` proves [Tom26c, Lemma 3.1(1)] at `k = 1` (`R P Q = 0`).

### Theorem 1.2(2): `M(9)`, `M(10)` and `H*_12`, lines 117–125, 436, 468
- `ncrk_le_14` and `Mmax_nine_le`, with no named input.
- New in version 2, with no named input: `ncrk_le_16_final` (`M(10) ≤ 16`, through Paper VI's `M(11) ≤ 17` by
  adding a `1 × 1` block), `Mmax_nine_eq_final`, `Mmax_ten_eq_final` and `Mmax_values_final` (the table
  `(M(0), …, M(10))`), `ncrk_le_H12s_final` and `Mmax_le_H12s_final` (`M(r) ≤ H*_12(r)`).
- New in version 2, over every field `F` (index types in `Type`): `ncrk_le_H12s_anyField` (`ncrk_F(L) ≤ H*_12(r)`,
  `r = crk(L_{F̄})`) and `sliceRank_le_H12s` (the slice-rank consequence at line 125, `SR_F(T) ≤ H*_12(r)`,
  `r = max_{x ∈ F̄^a} rank M(x)`), in `AnyFieldSR.lean`.
- `H12s` (the recursion of line 121), `H12s_closed` (the closed form of line 123, in `ℤ`), `H12s_strictMono`,
  `H12s_values_0_12`, `H12s_values_13_25` (line 468).
- `ncrk_le_H12s'` and `Mmax_le_H12s'`: `M(r) ≤ H*_12(r)`, by the induction of [Tom26c, Lemma 3.1(2)]
  (`ncrk_le_of_rec`).
  - Proved base cases: `r = 4` (TensorRanksII record) and `r = 9` (`ncrk_le_14`).
  - Named input `H12Base'`: `M(5) ≤ 7`, `M(8) ≤ 13`, `M(10) ≤ 16`, `M(12) ≤ 21`, proved in version 2
    (`h12Base'_holds`).

## Named inputs

| Name | Content | Status |
|---|---|---|
| `MZ_Lemma52` | [MZ26, Lemma 5.2] | proved for `F a b : Type` (`MZBridge.MZ_Lemma52_holds`) |
| `MZ_Schur` | [MZ26, Def. 4.3, Props. 4.4–4.5] | proved for `F a b : Type` (`MZSBridge.MZ_Schur_holds`) |
| `PaperIII_Thm13` | [Tom26c, Theorem 1.3(1)–(2)], finite-field case | proved for `F a b : Type` (`MLNCBridge.PaperIII_Thm13_holds`) |
| `Rigidity4` | Theorem 1.2(1) over `K` (index types in `Type`) | proved for every infinite `K` (`rigidity4_holds`) |
| `H12Base` | the five base cases `M(5) ≤ 7`, `M(8) ≤ 13`, `M(9) ≤ 14`, `M(10) ≤ 16`, `M(12) ≤ 21` | proved for every infinite `K` (`h12Base_holds`, version 2); hypothesis of `ncrk_le_H12s`, `Mmax_le_H12s` |
| `H12Base'` | `M(5) ≤ 7`, `M(8) ≤ 13`, `M(12) ≤ 21` ([Tom26c]) and `M(10) ≤ 16` (Theorem 1.2(2)) | proved for every infinite `K` (`h12Base'_holds`, version 2); hypothesis of `ncrk_le_H12s'`, `Mmax_le_H12s'` |

## Not formalized
- **Theorem 1.1.** It is not formalized in this record. It is formalized, with no named input, in the KDV Lean
  record, version 7 (Zenodo `10.5281/zenodo.25509970`), as `KDV.p4_thm11_1` and `KDV.p4_thm11_2`, derived there
  from the stronger results of Paper V.
- **`M(r)` over all fields:** Theorem 1.2 defines `M(r)` as a maximum over all fields and formats. The Lean states the
  values for `Mmax` (algebraically closed fields `K : Type`) and, from version 4, for `M(r)` over each field `F : Type`
  (`MF_values`); fields and index types in other universes are not covered. The bounds over every field are stated
  directly (`ncrk_le_H12s_anyField`, `sliceRank_le_H12s`). The equality `ncrk_F(L) = ncrk(L_{F̄})` of [Tom26c, Lemma 2.1] is
  in the included Paper III modules (`PaperIII.ncrk_bc_eq`); its identity `PR_F = ncrk_F` is not formalized here.

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the
work and takes full responsibility for its content. The audit reports in `audits/` are independent
readings of the Lean sources against the paper by AI agents that did not write the code.

## Contents

| Path | |
|---|---|
| `lean/` | Lean sources, `lean-toolchain`, `lakefile.toml`, `BUILD_ORDER.txt` |
| `build_final/` | output of the recorded clean build (`RESULTS.txt` with per-module exit codes, `SOURCES.sha256` with the SHA-256 of the compiled sources, one `.out` file per module) |
| `audits/` | independent audits and responses |
| `REPORT.md` | declaration-by-declaration map of the `PaperIV` modules (the included modules are documented in their records) |
| `VERIFICATION.md` | checks run on this release copy |
| `SHA256SUMS` | SHA-256 of every file |
