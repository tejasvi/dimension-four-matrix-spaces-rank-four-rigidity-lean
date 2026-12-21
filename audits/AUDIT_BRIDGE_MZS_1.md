> Release copy: proof audit of a vendored bridge, by the bridge author's independent auditor. Internal paths, build-host and unit names were removed; the findings are otherwise unchanged. The bridge README was edited after this audit (its README remarks were applied), so the bundle SHA256SUMS cited below differ from those of the vendored bundle; the vendored Lean files are byte-identical to the audited ones.

# Proof audit: the third Paper IV bridge, [MZ26, Definition 4.3, Propositions 4.4, 4.5] (the third bridge bundle)

The bridge proves the named hypothesis `PaperIV.MZ_Schur F n a b` of the Paper IV formalization as
`MZSBridge.MZ_Schur_holds`, for `F a b : Type`. Folder `SHA256SUMS` `6f3be8e3…`, tarball `2c292f31…`. The MZ26 source
text (`a text copy of [MZ26]`, l.168–300) was read as text only.

## 1. Verdict

| Item | Verdict |
|---|---|
| (1) The type is exactly the Paper IV definition at `Type`; dependencies identical to the Paper IV work tree | **SOUND** |
| (2) Construction gives a valid witness; `stmt_initial`, `stmt_rankU`, `stmt_domain`, `stmt_pr` true and soundly proved; `cr_of` and `MZ_Schur_of` compose; README's `dschur = [M/A]_p` | **SOUND** |
| (3) Standard axioms, no forbidden tokens, README accurate, no internal labels | **SOUND** (one optional note) |

## 2. Files and build

- `sha256sum -c SHA256SUMS`: 10/10 OK. The tarball matches its `.sha256` file, and its 11 members are byte-identical
  to the folder, with no extra files on either side.
- **Dependencies.** `PAPERIV_DEPENDENCIES.txt` is identical to the MZ52 bridge's list (7 modules, `Thm13Part2`
  `fcc8fa06…`). Each module matches its listed sha256 in:
  - the auditor's working copy;
  - the Paper IV library sources of that time;
  - the auditor's build host.

  None is shipped in the bridge folder. The seven `Bridge` files are identical to the working copies.
- **Build** on a build host, a build unit (07:13–07:14:23Z, rc 0). I passed the 14 modules of
  `BUILD_ORDER.txt` plus my probe `P3Audit/ReachMZS.lean`.
  - The 7 dependencies were `SKIP`, already built from the same hashes in the MZ52 audit.
  - The 7 `Bridge` modules and the probe built with RC 0. 0 warnings, 0 errors.

## 3. Item (1): the type

- `#print PaperIV.MZ_Schur` shows a definition polymorphic in three universes (for `F`, `a`, `b`), with the binders
  `(F) [Field F] [Fintype F] [DecidableEq F] {d} (n) (a b) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]`.
- `MZ_Schur_holds` has exactly these binders, with `F a b : Type`. My probe checks
  `example (F : Type) … : PaperIV.MZ_Schur F n a b := MZSBridge.MZ_Schur_holds F n a b`.
- **Paper IV constants reached.**
  - Definitions: `Var`, `modeWt`, `IsMultilinOn`, `IsMdMatrix`, `evalS`, `pevalM`, `CR`, `IsPRDecomp`,
    `HasPRDecomp`, `PR`, `MZ_Schur`.
  - Proved Paper IV lemmas: `PR_le`, `hasPRDecomp_of_isPRDecomp`, `rank_map_ringHom`, `exists_submatrix_det_ne_zero`,
    `le_rank_of_submatrix_det_ne_zero`, `eval_evalS`.
  - No `H_*` constant and no other Paper IV named hypothesis is reachable.

## 4. Item (2): construction and statements

**Definitions** (`#print`ed).
- `tau p : x_v ↦ C(p_v) + t_{mode(v)} · X_v`, an `F`-algebra map `F[x] → F[x][[t_1, …, t_d]]`. This is
  `x_i ↦ p_i + t_i x_i`.
- `schurT = N − N[:, g] · N[f, g]⁻¹ · N[f, :]` with `N = M.map (tau p)`. `det N[f, g]` has constant coefficient
  `det A(p) ≠ 0` in `F ⊆ F[x]`, so it is a unit (`isUnit_det_tau`) and `⁻¹` is the true inverse. Rows `f` and
  columns `g` of `schurT` vanish, as in MZ26's `M/A`.
- `dschur = coeff_{t_1⋯t_d} schurT`.
- `killT U` keeps the coefficients of the `t^e` with `e_i = 0` for `i ∈ U`, which is setting `t_U = 0`.

**The witness.** `MZ_Schur_of` supplies `M' = dschur M p f g`, with `IsMdMatrix M'` and the partition-rank bound from
`stmt_pr`, and the rank bound from `stmt_cr`. Since `MZ_Schur` is existential, this suffices.

**README: `dschur = [M/A]_p`.** This is correct as mathematics (not formalized, and not needed).
- Substituting `x ↦ p + t ⋆ y` is a ring homomorphism from MZ26's localization `R_{d,p}` (l.170) into `F[y][[t]]`: a
  homogeneous denominator not vanishing at `p` maps to a series with nonzero constant term, which is a unit.
- It sends `M/A = M − M[:, g] A⁻¹ M[f, :]` (l.258–262, computed in `R_{d,p}`) to `schurT`.
- MZ26's `[h]_p(y) = ∂_{t_1}⋯∂_{t_d} h(p + t⋆y)|_{t=0}` (l.174) is the `t_1⋯t_d` Taylor coefficient. So
  `[M/A]_p = dschur`, up to renaming `y` to `x`.

**`stmt_domain`** (`MvPowerSeries (Fin d) R` is a domain for a domain `R`). True. Proof: Mathlib's
`NoZeroDivisors` and `Nontrivial` instances, then `NoZeroDivisors.to_isDomain`.

**`stmt_initial`.** For any `g ∈ Mat_{a×b}(R[[t_1, …, t_d]])`, `R` and `R[[t]]` domains:
`rank_{Frac R} g_{(1,…,1)} ≤ ∑_{U ⊆ [d]} rank_{Frac R[[t]]} g|_{t_U=0}`.

This is true with no other hypothesis.
- **Inclusion–exclusion.** At `t^e` the coefficient of `∑_U (−1)^{|U|} g|_{t_U=0}` is
  `∑_{U ⊆ [d] ∖ supp e} (−1)^{|U|} g_e`. This is `g_e` if `supp e = [d]`, and `0` otherwise (`sum_killT`).
- **Factorization.** So the sum is `t_1⋯t_d · h` with `h_e = g_{e+1}`, and `h(0) = g_{(1,…,1)}`.
- **Subadditivity.** `rank(t_1⋯t_d h) ≤ ∑_U rank g|_{t_U=0}`, by subadditivity and sign invariance.
- **Minor transfer.** A nonzero `k`-minor of `h(0)` over `R` is the constant coefficient of the same minor of `h`.
  The constant-coefficient map is a ring homomorphism, so that minor is nonzero in the domain `R[[t]]`, and so is its
  product with `(t_1⋯t_d)^k`. Hence `rank h(0) ≤ rank(t_1⋯t_d h)`.
- The Lean proof (`MZSInit.lean`) follows exactly this route.

**`stmt_rankU`.** For any `M` (the `𝓜_d` hypothesis is not needed), `p`, `f`, `g` with `det A(p) ≠ 0`, and any `U`:
`r ≤ CR(M[p_U])` and `rank_{Frac T}(schurT|_{t_U=0}) = CR(M[p_U]) − r`. True.
- `killT U` is a ring homomorphism (`killHom`), and `killT U ∘ tau p = tau p ∘ evalS U p` (`kill_tau`; check on
  generators: `x_v ↦ p_v` for mode `v ∈ U`, otherwise unchanged).
- Ring maps commute with the Schur complement when `det A` is a unit (`map_schurM`), so
  `schurT|_{t_U=0} = schurT(M[p_U])`.
- `tau p` is injective (`tau_injective`): it lands in polynomials in `t`, and `t = 1` followed by `x ↦ x − p` inverts
  it. Hence `rank_{Frac T} tau(M[p_U]) = CR(M[p_U])` (`rank_tau`).
- The block rank formula over a field, `rank N = r + rank(N/A)` (`rank_schur`), gives the value and `r ≤ CR(M[p_U])`.

**`stmt_cr`** via `cr_of`.
- `CR(dschur) = rank_{Frac F[x]} coeff_{ones}(schurT) ≤ ∑_U rank(schurT|_{t_U=0})` by `stmt_initial` with
  `R = F[x]`, then `= ∑_U (CR(M[p_U]) − r)` by `stmt_rankU`.
- The cast to `ℝ` uses `Nat.cast_sub` with `r ≤ CR(M[p_U])` from `stmt_rankU`. Correct.
- This is MZ26's Prop. 4.5 (l.246–253) combined with `rank(M/A) = rank M − r` (l.275).

**`stmt_pr`** (Prop. 4.4 and `𝓜_d`-ness), `MZSPr.lean` with `MZSPrAux.lean`.
- A series is balanced (`Bal`) when its `t^e`-coefficient is homogeneous of mode-`i` degree `e_i` for every `i`.
  Balanced series form a subring (`balSub`), contain `tau p(F[x])`, and are closed under `Ring.inverse` (from the
  coefficient recursion), hence under matrix inverse.
- So `schurT` is balanced, and its `t_1⋯t_d` coefficient is an `𝓜_d`-matrix.
- `coeff_ones_tau`: the `t_1⋯t_d` coefficient of `tau(m)` is `m` for `m ∈ 𝓜_d`. Therefore
  `M − dschur = coeff_{ones}(N[:, g] A⁻¹ · N[f, :])`, which expands as
  `∑_{k<r} ∑_{S⊆[d]} coeff_{1_S}(U_{:,k}) · coeff_{1_{[d]∖S}}(V_{k,:})` (`sum_antidiagonal_ones`). Each factor is
  `S`-multilinear, respectively `([d]∖S)`-multilinear, by balance.
- This gives an `IsPRDecomp` indexed by `Fin r × Finset (Fin d)`, so `PR ≤ r · 2^d`. This is MZ26's argument
  (l.234–243 and l.294–300) in power-series form. Correct.

**Composition.** `MZ_Schur_holds := MZ_Schur_of pr (cr_of domain initial rankU) F n a b`. All five component theorems
are closed, and my probe checks each against its `stmt_*`.

## 5. Item (3): axioms, tokens, README

- `#print axioms` for `MZ_Schur_holds`, `pr`, `initial`, `rankU`, `domain` and `cr_of` gives
  `[propext, Classical.choice, Quot.sound]`. The reachability walk finds no other axiom and nothing `unsafe` or
  `partial`.
- The seven `Bridge` files contain none of: `sorry`, `admit`, `axiom`, `native_decide`, `decide +kernel`,
  `ofReduceBool`, `unsafe`, `implemented_by`, `opaque`, `partial`, `set_option`, `attribute`, `@[`, `instance`, `#`
  commands. No line exceeds 120 characters. The module docstrings describe the mathematics and match the code.
- **README.** All of the following are accurate:
  - the displayed theorem;
  - the axiom claim;
  - "only Mathlib and the 7 listed modules";
  - the construction paragraph;
  - the contents (the descriptions of `stmt_initial`, `stmt_rankU`, `MZSPr`, `MZSInit` and `MZSRank`);
  - the module counts (7 and 14);
  - the build description ("an empty build directory");
  - the integration options.

  There are no internal labels in the README, the `Bridge` files or the two lists.

**NOTE N1** (optional). The README's identification of `dschur` with MZ26's `[M/A]_p` is correct but is a
mathematical remark, not a Lean statement. A half-sentence saying so would prevent misreading. The substitution
`x ↦ p + t⋆x` maps `R_{d,p}` homomorphically into `F[x][[t]]`, and `[−]_p` is the `t_1⋯t_d` Taylor coefficient.
