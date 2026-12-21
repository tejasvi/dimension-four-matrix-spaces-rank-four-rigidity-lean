> Release copy: proof audit of a vendored bridge, by the bridge author's independent auditor. Internal paths, build-host and unit names were removed; the findings are otherwise unchanged. The bundle hashes cited below are those of the vendored bundle.

# Proof audit: the second Paper IV bridge, [MZ26, Lemma 5.2] (the second bridge bundle)

The bridge proves the named hypothesis `PaperIV.MZ_Lemma52 F n a b` of the Paper IV formalization as
`MZBridge.MZ_Lemma52_holds`, for `F a b : Type`. Folder `SHA256SUMS` `abe0b9ad…`, tarball `90daf2d5…`. The MZ26
source text (`a text copy of [MZ26]`, l.355–395) was read as text only.

## 1. Verdict

| Item | Verdict |
|---|---|
| (1) The type is exactly the Paper IV definition at `Type`; dependencies identical to the Paper IV work tree; nothing edited | **SOUND** |
| (2) `stmt_dkss` and `stmt_order` correct (true; `ord`, `shift`, `shiftJ` as claimed); proofs and glue sound | **SOUND** |
| (3) Standard axioms, no forbidden tokens, README accurate, no internal labels | **SOUND** |

## 2. Files and build

- `sha256sum -c SHA256SUMS`: 8/8 OK. The tarball matches its `.sha256` file, and its 9 members are byte-identical to
  the folder, with no extra files on either side.
- **Dependencies.** The 7 modules in `PAPERIV_DEPENDENCIES.txt` (`PaperIV/{MultilinDefs, RankMinor, Nonvanish,
  Thm13Part1, Cdq, Thm13Part2}`, `TensorRanksII/NcrkDefs`; `Thm13Part2` sha `fcc8fa06…`):
  - each matches its listed sha256 in both the auditor's working copy and the Paper IV library sources of
    that time;
  - their imports are closed within the list;
  - none is shipped in the bridge folder, so none is modified.

  The five `Bridge` files are identical to the working copies.
- **Build** on a build host, a build unit (06:44–06:45:31Z, rc 0).
  - I added `Cdq`, `Thm13Part2` and the five `Bridge` modules to the build host, and re-verified the sha256 of all 7
    dependencies on the build host.
  - I passed the 12 modules of `BUILD_ORDER.txt` plus my probe `P3Audit/ReachMZ.lean`.
  - Results: `Cdq`, `Thm13Part2` and the 5 `Bridge` modules built with RC 0. The other 5 dependencies were `SKIP`,
    already built from the same hashes in the previous bridge audit. The probe built with RC 0. 0 warnings, 0 errors.

## 3. Item (1): the type

- `#print PaperIV.MZ_Lemma52` shows a definition polymorphic in three universes (for `F`, `a`, `b`), with binders
  `(F) [Field F] [Fintype F] [DecidableEq F] {d} (n) (a b) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]`.
- `MZ_Lemma52_holds` has exactly these binders, with `F a b : Type`, and conclusion `PaperIV.MZ_Lemma52 F n a b`.
- My probe checks:
  - `example (F : Type) … : PaperIV.MZ_Lemma52 F n a b := MZBridge.MZ_Lemma52_holds F n a b`;
  - that the result plugs into `PaperIV.sum_le_of_Lemma52`.
- **Paper IV constants reached.**
  - Definitions: `Var`, `modeWt`, `IsMultilinOn`, `evalS`, `pevalM`, `CR`, `MZ_Lemma52`.
  - Proved Paper IV lemmas: `exists_submatrix_det_ne_zero`, `le_rank_of_submatrix_det_ne_zero`, `isMultilinOn_evalS`,
    `sum_modeWt` and `evalS.eq_1`.
  - No `H_*` constant and no other named hypothesis of Paper IV (`MZ_Schur`, `PaperIII_Thm13`) is reachable.
- The bridge proves the Paper IV form directly: any `T ∋ j`, and block lengths `n : Fin d → ℕ` that may vary. So the
  "relabel the modes / pad to a common block length" remarks in `Thm13Part2`'s docstring are not needed for
  `MZ_Lemma52`.

## 4. Item (2): statements, proofs, glue

**Definitions** (`#print`ed):
- `ord f = sInf {∑_i s_i : s ∈ supp f}` is the least total degree of a monomial of `f`, with `0` for `f = 0` (the
  infimum of the empty set). This is MZ26's `mindeg`.
- `shift p = aeval (X_i ↦ X_i + C(p_i))` is the `R`-algebra map `f(y) ↦ f(y + p)`, so `ord (shift p f) = mult(f, p)`.
- `shiftJ j p = aeval (x_v ↦ x_v + C(p_v)` if `v` is in mode `j`, else `x_v)` is the shift of the mode-`j`
  variables only.

**`stmt_dkss`.** For a finite field `F`, a domain `R` that is an `F`-algebra, and nonzero
`f ∈ R[y_0, …, y_{m−1}]`: `(∑_{p ∈ F^m} ord(f(y+p))) · q ≤ deg(f) · q^m`.
- This is [DKSS13] (MZ26 l.364–373) with `S = F`, multiplied by `q`. The multiplication avoids `q^{m−1}` at `m = 0`;
  at `m = 0`, a nonzero constant has `ord = 0`, so the statement holds.
- The statement is true over any integral domain. The step `f = (y_0 − s) g` needs `mindeg(fg) ≤ mindeg f + mindeg g`,
  which holds in a domain. `F → R` is injective because `R` is nontrivial.
- The proof (`Dkss.lean`, its docstring matching MZ26's argument) inducts on `m` and, for fixed `m`, strongly on the
  degree. It splits on whether some `y_0 − s` divides `f`, using `ord_shift_lin_mul`, `totalDegree_lin_mul` and
  `ord_le_eval_zero`.

**`stmt_order`.** For an `r × r` matrix `N` whose entries are multilinear in the modes `T ∋ j`, and any `p`: every
monomial `s` of `det N(x_j + p_j)` has mode-`j` weight at least `r − CR(N[p_j])`.
- This is MZ26's claim (l.385–388).
- It is true: entries are homogeneous of degree 1 in mode `j`, so `N(x_j + p_j) = N + N[p_j]`. Mixed determinants with
  more than `CR(N[p_j])` rows from `N[p_j]` vanish.
- The statement is vacuous when `det N = 0`.
- The proof (`Order.lean`) takes a different but valid route:
  - `shiftJ_eq`: `f(x_j + p_j) = f + f[p_j]`.
  - The scaling `σ : x_{j,k} ↦ t x_{j,k}` into `F(x)[t]`, with `coeff_sigma` identifying the `t^i`-coefficient with
    the mode-`j` degree-`i` part.
  - `X_pow_dvd_det`: `t^{r − rank A} ∣ det(A + tB)` over a field, via transvection elimination
    `PAQ = diag(D)`.

**Glue** (`MZGlue.lean`).
- **Square reduction.** `exists_submatrix_det_ne_zero`, applied to `M` over `FractionRing F[x]`, gives an `r × r`
  submatrix `N` with `r = CR(M)`, the `change` being definitional, and `det N ≠ 0` (the ring map preserves `det`). This
  matches MZ26 l.381.
- **Change of variables.** `splitJ`/`phi` identify `F[x]` with `R'[y]`, where `y` are the mode-`j` variables and
  `R' = F[x_i : i ≠ j]` is a domain.
  - `f = phi(det N) ≠ 0` (`phi` is injective).
  - `f` is homogeneous of degree `r` in `y` (`det_isWeightedHomogeneous'`, `isHomogeneous_phi`), so `deg f = r`.
  - `phi_shiftJ` turns the mode-`j` shift into `shift p_j`.
  - `le_degree_of_mem_support_phi` turns mode-`j` weight into `y`-degree.
- **Pointwise bound.** `r ≤ ord f(y + p_j) + CR(N[p_j])`, from `stmt_order` and `le_ord`.
- **Summation.** `∑_{p∈Ω} ord(…)` equals `|F^{Rest}| · ∑_{p_j} ord(…)` (`sum_comp_modeJ`), and
  `|Ω| = |F^{Rest}| q^{n_j}` (`card_Omega`). So `stmt_dkss` gives `(∑_p ord) q ≤ r|Ω|`. With the pointwise bound:
  `r|Ω|q ≤ (∑ ord) q + q ∑ CR(N[p_j]) ≤ r|Ω| + q ∑ CR(N[p_j])`.
- **Monotonicity.** `CR(N[p_j]) ≤ CR(M[p_j])` (`CR_submatrix_le`; `pevalM` commutes with `submatrix`).
- **Real arithmetic.** Cast to `ℝ`, divide by `q > 0`: `r|Ω| − ∑ CR(M[p_j]) ≤ r|Ω|/q`, and
  `(1 − 1/q) r|Ω| = r|Ω| − r|Ω|/q` (`ring`). This gives exactly the definition's inequality. Correct.

## 5. Item (3): axioms, tokens, README

- `#print axioms` for `MZ_Lemma52_holds`, `dkss` and `order` gives `[propext, Classical.choice, Quot.sound]`. The
  reachability walk finds no other axiom and nothing `unsafe` or `partial`.
- The five `Bridge` files contain none of: `sorry`, `admit`, `axiom`, `native_decide`, `decide +kernel`,
  `ofReduceBool`, `unsafe`, `implemented_by`, `opaque`, `partial`, `set_option`, `attribute`, `@[`, `instance`, `#`
  commands. No line exceeds 120 characters. The module docstrings describe the mathematics and match the code.
- **README.** All of the following are accurate:
  - the displayed theorem;
  - the axiom claim;
  - "only Mathlib and the 7 listed modules";
  - the contents list (the `stmt_dkss` and `stmt_order` descriptions, the `Order` and `MZGlue` summaries);
  - the module counts (7 and 12);
  - the build description ("an empty build directory");
  - the integration options.

  There are no internal labels (no internal project or build vocabulary) in the README, the `Bridge` files or
  the two lists.
