> Release copy: proof audit of a vendored bridge, by the bridge author's independent auditor. Internal paths, build-host and unit names were removed; the findings are otherwise unchanged. The bridge README was edited after this audit (its README remarks were applied), so the bundle SHA256SUMS cited below differ from those of the vendored bundle; the vendored Lean files are byte-identical to the audited ones.

# Proof audit: the Paper IV bridge (the first bridge bundle)

The bridge proves the named hypothesis `PaperIV.PaperIII_Thm13 F n a b` of the Paper IV formalization as
`MLNCBridge.PaperIII_Thm13_holds`, for `F a b : Type`. Folder `SHA256SUMS` `7322c629…`.

## 1. Verdict

| Item | Verdict |
|---|---|
| (1) The theorem's type is exactly the Paper IV definition (universe `Type` only); the Paper IV modules are identical to the current ones and unedited | **SOUND** |
| (2) `encode` and `mmax_le`; the `δ_M` direction; definitions match | **SOUND** |
| (3) Standard axioms, no forbidden tokens, README | **SOUND** (proof side); README has two minor wording issues (§5) |

## 2. Files and build

- `sha256sum -c SHA256SUMS`: 44/44 OK. The 44 files are:
  - 4 `Bridge` modules;
  - 37 `MLNC` modules;
  - `README.md`, `BUILD_ORDER.txt` (51 modules) and `the dependency list`.
- **`lean/MLNC/`** is byte-identical to `lean/MLNC/` of the current `MLNC Lean record version 2` (37 files, no
  extras on either side), and so to the Lean files I audited in `AUDIT_MLNC_PROOFS2.md`.
  - That folder has been re-packed since my audit: `SHA256SUMS` `cd7d16f5…`, tarball `424fddda…` (I audited
    `feb8b8bd…` / `65963954…`).
  - All 39 of its Lean files are unchanged. Only `FORMALIZATION.md` and `SHA256SUMS` changed.
  - The README's tarball reference `424fddda…` is the current one.
- **The 10 Paper IV modules** (`PaperIV/{MultilinDefs, RankMinor, Nonvanish, Thm13Part1, Thm13PR}`,
  `TensorRanksII/{NcrkDefs, NcrkTransport, NcrkBlock, NcrkRec, NcrkPopcount}`):
  - Each matches the sha256 in `the dependency list`, both in the auditor's working copy and in the
    Paper IV library sources of that time.
  - Their imports are closed within the list.
  - The bridge folder ships none of them, so no Paper IV file is modified. The four `Bridge` files are identical to
    the working copies.
- **Build** on a build host, a build unit (06:24–06:25:24Z, rc 0).
  - I copied the 10 Paper IV modules (sha256 re-verified) and the 4 `Bridge` modules into the build host. The build host's `MLNC/`
    was already byte-identical to the bridge copy.
  - I passed all 51 modules of `BUILD_ORDER.txt`, plus my probe `P3Audit/ReachBridge.lean`.
  - Results: 10 Paper IV and 4 `Bridge` modules built with RC 0. The 37 `MLNC` modules were `SKIP`, already built from
    the identical sources in the MLNC audit (an earlier build). The probe built with RC 0. 0
    warnings, 0 errors.

## 3. Item (1): the type and the Paper IV files

- **Exact type.** `#print PaperIV.PaperIII_Thm13` shows a definition polymorphic in three universes (for `F`, `a`,
  `b`), with binders `(F) [Field F] [Fintype F] [DecidableEq F] {d} (n) (a b) [Fintype a] [Fintype b]
  [DecidableEq a] [DecidableEq b]`.
- `MLNCBridge.PaperIII_Thm13_holds` has exactly these binders, with `F a b : Type`, and conclusion
  `PaperIV.PaperIII_Thm13 F n a b`.
- My probe checks `example (F : Type) … (a b : Type) … : PaperIV.PaperIII_Thm13 F n a b :=
  MLNCBridge.PaperIII_Thm13_holds F n a b`.
- The only specialization is universe `0`. Theorems of Paper IV taking `H : PaperIII_Thm13 F n a b` can use the bridge
  when `F`, `a`, `b` live in `Type`. My probe checks this by applying `PaperIV.PR_consequences` to
  `PaperIII_Thm13_holds F n a b`.
- **Paper IV constants reached.** The theorem reaches only Paper IV definitions, and no Paper IV theorem:
  - `Var`, `modeWt`, `IsMultilinOn`, `IsMdMatrix`;
  - `CR`, `rankAt`, `MRk`;
  - `IsPRDecomp`, `HasPRDecomp`, `PR`;
  - `Mmax`, `deltaM`, `PaperIII_Thm13`.

  No constant named `H_*` is reachable.

## 4. Item (2): `encode`, `mmax_le`, and the assembly

**Definitions compared.**

| Paper IV | MLNC | Relation |
|---|---|---|
| `IsMdMatrix M`: each entry weighted-homogeneous of degree 1 in every mode (`modeWt`) | `MdMatrix F n a b`: coefficient arrays over `j : ∏_i Fin (n i)` | `entry_eq`: an `𝓜_d` entry equals `∑_j A x y j · x^j`, `A x y j` its coefficient of `x^j`. The monomials of degree 1 in every mode are exactly the `x^j` (`exists_mono_of_degI`) |
| `CR M`: rank of `M` over `FractionRing F[x]` | `commRank A`: rank of `generic A` over the same field | `cr_eq` |
| `MRk M`: `Finset.univ.sup` over `p : Var n → F` of `rank M(p)` (finite `F`) | `maxRank A`: `sSup` over points of `rank (evalAt A x)` | `mrk_eq`, via `evalAt_eq` |
| `PR M = sInf {R | HasPRDecomp M R}`, polynomial outer products, `u` multilinear on `S`, `v` on `univ \ S` | `partitionRank A = sInf {R | sum of R IsPR1 arrays}`, coefficient arrays on `S` and its complement | `pr_of_decomp`: each `IsPR1` term gives `U_l = ∑ u_l(j_S) x^{j_S}`, multilinear on `S_l`, and `V_l` on the complement, so `HasPRDecomp M (PR A)` and `PR M ≤ PR A`. Only this direction is needed |
| `TensorRanksII.crk L`: max rank of a member of `L ⊆ Mat(K)` | `commRank L` (generic rank) | `crk_span_eq`, for `L_E = span_E{A_j}`, `E` infinite: members are the evaluations of the base change (`mem_span_iff`), so `≤` by `rank_evalAt_le`, and `≥` by `exists_point`; `commRank_bc` gives invariance under `K → E` |
| `TensorRanksII.ncrk L`: least `dim Y + (card n − dim U)` with `A U ⊆ Y` for all `A ∈ L` | `ncrkOver E {A_j}`: the same over the spanning set | `ncrk_span_eq`: a compression of the span is the same thing as a compression of the generators (`span_induction`) |

**`encode : stmt_encode`.** It takes `A x y j := coeff (x^j) (M x y)` and proves `CR M = commRank A`,
`MRk M = maxRank A` and `HasPRDecomp M (partitionRank A)`, the last using a minimal decomposition of `A`
(`Nat.sInf_mem` of the nonempty set). Correct.

**`mmax_le : stmt_mmax_le`.**
- Every element of the MLNC set (a field `K : Type`, an `ℳ_1`-matrix `L` with `commRank L = r`,
  `s = ncrkOver K̄ {A_j}`) is an element of the Paper IV set, witnessed by `K̄` (algebraically closed, in `Type`),
  `Fin c`, `Fin b` and `span_{K̄}{A_j}`, with `crk = r` and `ncrk = s`.
- The Paper IV set is bounded by `2r` (`ncrk_le_two_mul_sub_popcount`, `K̄` infinite), so `le_csSup` applies, and
  `csSup_le'` concludes.
- The reverse inequality (the docstring remark `Mmax r = M(r)` in `Thm13PR.lean`) is not needed.

**Direction of `δ_M`.**
- `MLNC.Mmax ≤ PaperIV.Mmax` pointwise gives, termwise, `min(r, M_MLNC(x)) + min(r, M_MLNC(y)) ≤` the Paper IV
  term, so `sup_MLNC ≤ sup_IV`.
- Hence `PaperIV.deltaM r = 2r − sup_IV ≤ 2r − sup_MLNC = MLNC.deltaM r` (`deltaM_le`, via `Nat.sub_le_sub_left` and
  `Finset.sup_mono_fun`).
- Then `PR M ≤ PR A ≤ 4r − δ_MLNC ≤ 4r − δ_IV`, and likewise `2^d r − d δ_MLNC ≤ 2^d r − d δ_IV`. The direction is
  right: a larger defect gives a smaller bound.

**Assembly** (`PaperIII_Thm13_of`).
- **Part (1).** From `CR M = 1`, `MLNC.thm_cr_one` gives `PR A = 1`, so `PR M ≤ 1`. If `PR M = 0`, the 0-term
  decomposition forces `M = 0`, hence `CR M = 0`, a contradiction. So `PR M = 1`.
- **Part (2).** From `2 ≤ CR M` and `MRk M = CR M`, `MLNC.thm_pr_ub` is applied with its second alternative,
  `maxRank A = commRank A`, which suits a finite field. Correct.

## 5. Item (3): axioms, tokens, README

- `#print axioms` for `PaperIII_Thm13_holds`, `encode` and `mmax_le` gives `[propext, Classical.choice, Quot.sound]`.
  The reachability walk finds no other axiom and nothing `unsafe` or `partial`.
- The four `Bridge` files contain none of: `sorry`, `admit`, `axiom`, `native_decide`, `decide +kernel`,
  `ofReduceBool`, `unsafe`, `implemented_by`, `opaque`, `partial`, `set_option`, `attribute`, `@[`, `instance`, `#`
  commands. No line exceeds 120 characters. The module docstrings describe the mathematics and match the code.
- **README.** These claims are accurate:
  - the displayed theorem;
  - the axiom claim;
  - the contents list;
  - the module counts (37, 10, 51) and the MLNC tarball `424fddda…`;
  - the integration options.

  Minor wording ISSUEs, relevant if the README is vendored into the Paper IV record:
  - **R1.** One phrase (l.30) used internal build-infrastructure vocabulary. Suggest "in a fresh build
    directory" or simply "from source".
  - **R2.** "record version 2 candidate" (l.5, l.24) and an internal folder name will
    be stale once the MLNC record is published. Prefer the published version and DOI. The original file name
    of the dependency list also carried an internal label.
