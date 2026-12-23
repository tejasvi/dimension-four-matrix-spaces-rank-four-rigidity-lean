# PaperIV Lean record (version 4): declaration map

For each module of `lean/PaperIV/` (in a dependency order): its topic and every declaration, with its
docstring. "line N" refers to the paper's `main.tex`. See `README.md` for the
summary by theorem and for the named inputs. Docstrings of version-1 modules describe version 1; where they call an
item not formalized or a named hypothesis that remains unproved, `PaperIV/NoNamedInput.lean` and `PaperIV/AnyFieldSR.lean` (version 2)
supersede them. The sections `PaperIV/ExtField.lean` and `PaperIV/CdqRem.lean` are new in version 3, and the last section, `PaperIV/EveryField.lean`, in version 4; they
supersede the module docstrings of `Cdq.lean` (the remainder "recorded only as `o(q^{-1})`") and `Table2.lean`
("Not formalized: the partition-rank inequalities …"), which describe versions 1–2.

## `PaperIV/MultilinDefs.lean`: Matrices of multilinear forms (`main.tex` lines 68–72)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.Var` | abbrev | The variables `x_{i,j}`, `i ∈ [d]`, `j ∈ [n_i]`. |
| `PaperIV.modeWt` | def | The weight counting the variables of mode `i`. |
| `PaperIV.IsMultilinOn` | def | `f` is multilinear in the modes `T`: homogeneous of degree `1` in each tuple `x_i` (`i ∈ T`) and of degree `0` in the tuples `x_i` (`i ∉ T`). |
| `PaperIV.IsMdMatrix` | def | An `𝓜_d`-matrix (`main.tex` line 68): every entry is multilinear in all `d` modes. |
| `PaperIV.isMultilinOn_zero` | lemma |  |
| `PaperIV.IsMultilinOn.add` | lemma |  |
| `PaperIV.IsMultilinOn.sub` | lemma |  |
| `PaperIV.IsMultilinOn.neg` | lemma |  |
| `PaperIV.IsMultilinOn.C_mul` | lemma |  |
| `PaperIV.isMultilinOn_one` | lemma |  |
| `PaperIV.IsMdMatrix.sub` | lemma |  |
| `PaperIV.evalS` | def | Substitute `x_i = p_i` for the modes `i ∈ S`. |
| `PaperIV.pevalM` | def | `M[p_S]`: the partial evaluation of a matrix (`main.tex` line 488). |
| `PaperIV.evalS_empty` | lemma |  |
| `PaperIV.pevalM_empty` | lemma |  |
| `PaperIV.evalS_univ` | lemma |  |
| `PaperIV.eval_evalS` | lemma |  |
| `PaperIV.evalS_evalS` | lemma |  |
| `PaperIV.evalS_congr` | lemma |  |
| `PaperIV.isMultilinOn_evalS` | lemma | Partial evaluation of the modes `S` turns a form multilinear in `T` into one multilinear in `T \ S`. |
| `PaperIV.IsMdMatrix.pevalM` | lemma |  |
| `PaperIV.CR` | def | The commutative rank `CR(M)`: the rank of `M` over `F(x) = FractionRing F[x]` (`main.tex` line 71). |
| `PaperIV.rankAt` | def | `rank_F M(p)`. |
| `PaperIV.MRk` | def | The max-rank `MRk_F(M) = max_p rank_F M(p)` over a finite field (`main.tex` line 70). |
| `PaperIV.IsPRDecomp` | def | A decomposition of `M` into multilinear outer products `u_t(x_{S_t}) v_t(x_{[d] \ S_t})ᵀ`, indexed by `ι` (`main.tex` line 72). |
| `PaperIV.HasPRDecomp` | def | `M` is a sum of `R` multilinear outer products. |
| `PaperIV.PR` | def | The partition rank `PR_F(M)` (`main.tex` line 72). |
| `PaperIV.hasPRDecomp_of_isPRDecomp` | lemma |  |
| `PaperIV.PR_le` | lemma |  |
| `PaperIV.hasPRDecomp_zero` | lemma |  |
| `PaperIV.PR_zero` | lemma |  |
| `PaperIV.hasPRDecomp_add` | lemma |  |
| `PaperIV.exists_hasPRDecomp` | lemma | Every `𝓜_d`-matrix has a partition-rank decomposition (one term per entry and monomial), so `PR` is the least length of an actual decomposition. |
| `PaperIV.hasPRDecomp_PR` | lemma |  |
| `PaperIV.PR_add_le` | lemma | Subadditivity of partition rank. |

## `PaperIV/RankMinor.lean`: Rank and minors

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.le_rank_of_submatrix_det_ne_zero` | lemma | A nonzero `k × k` minor gives rank `≥ k`. |
| `PaperIV.exists_submatrix_det_ne_zero` | theorem | **A rank-`r` matrix has a nonzero `r × r` minor.** |
| `PaperIV.rank_map_ringHom` | theorem | Rank is unchanged by a ring map between fields. |
| `PaperIV.rankAt_le_CR` | theorem | **Specialisation does not increase rank**: `rank_F M(p) ≤ CR(M)`. |
| `PaperIV.rankAt_le_CR_pevalM` | theorem | `rank_F M(p) ≤ CR(M[p_S])`. |
| `PaperIV.CR_pevalM_univ` | theorem | `CR(M[p_{[d]}]) = rank_F M(p)`. |

## `PaperIV/Nonvanish.lean`: Nonvanishing of multihomogeneous polynomials of degree `≤ q` over `F_q` (`main.tex` line 476)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.sum_modeWt` | lemma |  |
| `PaperIV.exists_eval_ne_zero_of_modeHomog` | theorem | **Nonvanishing lemma** (`main.tex` line 476): a nonzero polynomial homogeneous of degree `k ≤ q` in each tuple has a nonzero value on `∏ F_q^{n_i}`. |

## `PaperIV/Thm13Part1.lean`: Theorem 1.3(1): `MRk_{F_q}(M) = CR(M)` when `CR(M) ≤ q` (`main.tex` lines 139–143, 476–484)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.det_isWeightedHomogeneous` | lemma | The determinant of a `k × k` matrix with entries in `𝓜_d` is homogeneous of degree `k` in each tuple. |
| `PaperIV.MRk_eq_CR` | theorem | **Theorem 1.3(1)** (`main.tex` line 139): over `F_q`, an `𝓜_d`-matrix with `CR(M) ≤ q` has `MRk_{F_q}(M) = CR(M)`. |
| `PaperIV.sharpEx` | def | The `(q+1) × (q+1)` example of `main.tex` line 482, rows and columns indexed by `Option F`: `diag(x_{1,1}, (x_{1,2} − c x_{1,1})_{c ∈ F_q}) · ∏_{i ≥ 2} x_{i,1}`. |
| `PaperIV.sharpEx_entry_ne_zero` | lemma |  |
| `PaperIV.sharp_at_q_succ` | theorem | **Sharpness of `k ≤ q`** (`main.tex` lines 143, 480–484): for every `d ≥ 1` (with `n_1 ≥ 2` and all `n_i ≥ 1`), `sharpEx` is an `𝓜_d`-matrix with `CR = q + 1` and `MRk_{F_q} ≤ q < CR`. |
| `PaperIV.sharpEx_MRk_eq` | theorem | In the sharpness example, `MRk_{F_q} = q` exactly (`main.tex` line 484): at the point with `x_{1,2} = 0` and every other variable `1`, exactly one diagonal entry (`c = 0`) vanishes. |

## `PaperIV/Cdq.lean`: The constants `D_d(q)`, `C_d(q)` (`main.tex` lines 144–156, 520–546)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.Dd` | def | `D_d(q) = 2^d (q−1)^d + q^d − (2q−1)^d` (`main.tex` line 146). |
| `PaperIV.Cdq` | def | `C_d(q) = 2^d (q−1)^d / D_d(q)` (`main.tex` line 150). |
| `PaperIV.CMZ` | def | The constant of [MZ26, Lemma 5.6]: `2^d (q−1)^d / ((2^d−1)(q−1)^d − (2^d−2) q^d)`. |
| `PaperIV.Dd_one` | lemma |  |
| `PaperIV.Cdq_one` | lemma | `C_1(q) = 2` for every `q ≥ 2` (`main.tex` line 152). |
| `PaperIV.Dd_two` | lemma | `D_2(q) = (q−1)(q−3)` (`main.tex` line 152). |
| `PaperIV.Dd_two_pos` | lemma |  |
| `PaperIV.Cdq_two` | lemma | `C_2(q) = 4(q−1)/(q−3) = 4 + 8/(q−3)` for `q ≥ 4` (`main.tex` lines 152–154). |
| `PaperIV.Cdq_pos` | lemma |  |
| `PaperIV.binom_Dd` | lemma | The binomial identity of `main.tex` lines 502–507: with `t = q/(q−1)`, `2^d − (1 + t)^d + t^d = D_d(q)/(q−1)^d`. |
| `PaperIV.tendsto_aux` | lemma | If `g` has `g(0) = 1` and derivative `g'` at `0`, then `q (2^d/g(1/(q−1)) − 2^d) → −2^d g'`. |
| `PaperIV.Cdq_eq` | lemma | `D_d(q)/(q−1)^d = 2^d + (1+u)^d − (2+u)^d` with `u = 1/(q−1)`. |
| `PaperIV.CMZ_eq` | lemma |  |
| `PaperIV.tendsto_Cdq` | theorem | **Leading coefficient of `C_d(q)`** (`main.tex` line 156): `q (C_d(q) − 2^d) → d 2^{d−1}(2^d − 2)`. |
| `PaperIV.tendsto_CMZ` | theorem | **Leading coefficient of [MZ26, Lemma 5.6]** (`main.tex` line 156): `q (C^{MZ}_d(q) − 2^d) → d 2^d (2^d − 2)`. |
| `PaperIV.leading_coeff_half` | theorem | **Halving** (`main.tex` line 156): the leading `1/q` coefficient of `C_d(q)` is half that of [MZ26, Lemma 5.6], for every `d ≥ 1`. |
| `PaperIV.table2` | theorem | The `d = 2` entries of Table 2 (`main.tex` lines 536–541): `C_2(4) = 12`, `C_2(5) = 8`, `C_2(7) = 6`, `C_2(8) = 28/5`; `C^{MZ}_2(7) = 72/5`, `C^{MZ}_2(8) = 196/19`; the extension values `3 C_2(8) = 84/5`, `2 C_2(9) = 32/3`, `4 C^{MZ}_2(16) = 3600/163`, `3 C^{MZ}_2(27) = 1352/95`; and the denominator of `C^{MZ}_2(q)` is negative at `q = 4, 5`. |

## `PaperIV/Table2.lean`: Table 2: thresholds, extension rows and their minimality (`main.tex` lines 160, 527–546)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.DMZ` | def | The denominator of [MZ26, Lemma 5.6]'s constant: `(2^d−1)(q−1)^d − (2^d−2) q^d`. |
| `PaperIV.CMZ_eq_div_DMZ` | lemma |  |
| `PaperIV.DMZ_two` | lemma |  |
| `PaperIV.DMZ_two_pos_iff` | theorem | **MZ's `d = 2` threshold** (Table 2 notes, "`q ≥ 4` vs. `q ≥ 6`"): for `q ≥ 1`, `D^{MZ}_2(q) > 0` exactly when `q ≥ 6`. |
| `PaperIV.binom_ineq` | lemma | `(2^d − 1) t^d + (t + 1)^d ≤ (2t + 1)^d` for `t ≥ 0` (compare the binomial expansions term by term). |
| `PaperIV.two_pow_le_Cdq` | lemma | `C_d(q) ≥ 2^d` whenever `D_d(q) > 0` and `q ≥ 1`. |
| `PaperIV.two_pow_le_CMZ` | lemma | `C^{MZ}_d(q) ≥ 2^d` whenever `D^{MZ}_d(q) > 0`, `d ≥ 1` and `q ≥ 1`. |
| `PaperIV.ext_min_aux` | lemma | Reduction of `min_e e · c(e)` to finitely many `e`: if `c(e) ≥ 2^d` for admissible `e` and `v ≤ e₀ 2^d`, only `e < e₀` need checking. |
| `PaperIV.one_le_pow_aux` | lemma |  |
| `PaperIV.table2_d2q2_ours` | theorem | Table 2, `d = 2`, `q = 2` (Theorem 1.3(2) column): `min_e e C_2(2^e) = 3 C_2(8) = 84/5`. |
| `PaperIV.table2_d2q2_MZ` | theorem | Table 2, `d = 2`, `q = 2` ([MZ26, Lemma 5.6] column): `min_e e C^{MZ}_2(2^e) = 4 C^{MZ}_2(16) = 3600/163`. |
| `PaperIV.table2_d2q3_ours` | theorem | Table 2, `d = 2`, `q = 3` (Theorem 1.3(2) column): `min_e e C_2(3^e) = 2 C_2(9) = 32/3`. |
| `PaperIV.table2_d2q3_MZ` | theorem | Table 2, `d = 2`, `q = 3` ([MZ26, Lemma 5.6] column): `min_e e C^{MZ}_2(3^e) = 3 C^{MZ}_2(27) = 1352/95`. |
| `PaperIV.table2_d3q2_ours` | theorem | Table 2, `d = 3`, `q = 2` (Theorem 1.3(2) column): `min_e e C_3(2^e) = 6 C_3(64) = 63504/1133`. |
| `PaperIV.table2_d3q2_MZ` | theorem | Table 2, `d = 3`, `q = 2` ([MZ26, Lemma 5.6] column): `min_e e C^{MZ}_3(2^e) = 7 C^{MZ}_3(128) = 114709448/1755769`. |
| `PaperIV.table2_d4q2_ours` | theorem | Table 2, `d = 4`, `q = 2` (Theorem 1.3(2) column): `min_e e C_4(2^e) = 8 C_4(256) = 2122416000/14756081`. |
| `PaperIV.table2_d4q2_MZ` | theorem | Table 2, `d = 4`, `q = 2` ([MZ26, Lemma 5.6] column): `min_e e C^{MZ}_4(2^e) = 9 C^{MZ}_4(512) = 1402645919472/8669996473`. |
| `PaperIV.table2_decimals` | theorem | The printed roundings of Table 2: `22.086`, `14.232`, `56.049`, `65.333`, `143.833`, `161.782` (and `84/5 = 16.800`, `32/3 ≈ 10.667`, `C^{MZ}_2(7) = 72/5 = 14.400`, `C^{MZ}_2(8) = 196/19 ≈ 10.316`). |

## `PaperIV/Thm13Part2.lean`: Theorem 1.3(2): `PR_{F_q}(M) ≤ C_d(q) CR(M)` when `D_d(q) > 0` (`main.tex` lines 144–156, 486–525)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.merge` | def | `merge S p p'`: the coordinates of the modes in `S` from `p'`, the others from `p`. |
| `PaperIV.merge_self` | lemma |  |
| `PaperIV.sum_merge` | lemma | Averaging over `Ω × Ω` the merged point is the same as averaging over `Ω`. |
| `PaperIV.pevalM_pevalM_merge` | lemma |  |
| `PaperIV.MZ_Lemma52` | def | **[MZ26, Lemma 5.2]** (named hypothesis): for `M` multilinear in the modes `T` and `j ∈ T`, `E_{p_j}[CR(M[p_j])] ≥ (1 − 1/q) CR(M)`, written with sums over all `p ∈ Ω` (the summand depends only on `p_j`). [MZ26] states it for the last mode of an `𝓜_d`-matrix; the modes can be relabelled. |
| `PaperIV.MZ_Schur` | def | **[MZ26, Definition 4.3, Propositions 4.4 and 4.5]** (named hypothesis): if `A`, the `r × r` submatrix of `M` on rows `f` and columns `g`, is invertible at `p`, then the differential Schur complement `M' = [M/A]_p` is an `𝓜_d`-matrix with `PR(M − M') ≤ 2^d r` and `CR(M') ≤ ∑_{S ⊆ [d]} (CR(M[p_S]) − r)`. |
| `PaperIV.iter_Lemma52` | lemma | Iterating [MZ26, Lemma 5.2] over the modes in `T`: `E_p[CR(N[p_T])] ≥ (1 − 1/q)^{\|T\|} CR(N)`. |
| `PaperIV.sum_le_of_Lemma52` | lemma | **The conditional-expectation bound** (`main.tex` lines 492–496): `(1 − 1/q)^{d−\|S\|} ∑_p CR(M[p_S]) ≤ ∑_p rank M(p)`. |
| `PaperIV.eq_zero_of_CR_eq_zero` | lemma |  |
| `PaperIV.PR_le_of_gt` | theorem | The induction of `main.tex` lines 486–518 for a fixed `C > C_d(q)`. |
| `PaperIV.PR_le_Cdq` | theorem | **Theorem 1.3(2)** (`main.tex` lines 144–151): over `F_q` with `D_d(q) > 0`, every `𝓜_d`-matrix satisfies `PR_{F_q}(M) ≤ C_d(q) CR(M)`, assuming [MZ26, Lemma 5.2] (`MZ_Lemma52`) and [MZ26, Definition 4.3 and Propositions 4.4–4.5] (`MZ_Schur`). |
| `PaperIV.PR_le_d2` | theorem | **Theorem 1.3(2), `d = 2`** (`main.tex` lines 152–155): for `q ≥ 4`, `PR_{F_q}(M) ≤ 4(q−1)/(q−3) CR(M) = (4 + 8/(q−3)) CR(M)`. |

## `PaperIV/Thm13PR.lean`: Theorem 1.3(1), partition-rank consequences (`main.tex` lines 139–143, 478)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.Mmax` | def | Paper III's `M(r)` (Paper IV `main.tex` line 114): the largest `ncrk L` over algebraically closed fields `K : Type` and matrix spaces `L ⊆ Mat_{m×n}(K)` with `crk L = r`. |
| `PaperIV.deltaM` | def | `δ_M(k) = 2k − max_{x, y ≥ 0, x + y ≤ k} (min(k, M(x)) + min(k, M(y)))` (`main.tex` line 133). |
| `PaperIV.popc_pos` | lemma |  |
| `PaperIV.Mmax_zero` | lemma |  |
| `PaperIV.Mmax_le` | lemma |  |
| `PaperIV.two_le_deltaM` | theorem | `δ_M(k) ≥ 2` for `k ≥ 2` (`main.tex` line 143, "so `PR < 2^d k`"). |
| `PaperIV.PaperIII_Thm13` | def | **[Tom26c, Theorem 1.3(1)–(2)]** (Paper III, named hypothesis), finite-field case: for an `𝓜_d`-matrix with `r = CR(M)`, `r = 1 ⇒ PR(M) = 1`; and if `r ≥ 2` and `MRk_F(M) = CR(M) = r`, then `PR(M) ≤ 4r − δ_M(r)` (`d = 2`) and `PR(M) ≤ 2^d r − d δ_M(r)` (`d ≥ 3`). |
| `PaperIV.PR_consequences` | theorem | **Theorem 1.3(1), partition-rank part** (`main.tex` lines 139–143): over `F_q`, for an `𝓜_d`-matrix with `k = CR(M) ≤ q`: `PR = 1` at `k = 1`; for `2 ≤ k ≤ q`, `PR ≤ 4k − δ_M(k)` (`d = 2`), `PR ≤ 2^d k − d δ_M(k)` (`d ≥ 3`), and `PR < 2^d k` (`d ≥ 2`), assuming Paper III's Theorem 1.3. |

## `PaperIV/H12.lean`: The recursive bound `H*_12` (`main.tex` lines 121–124, 468)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.H12s` | def | `H*_12` (`main.tex` line 121). |
| `PaperIV.H12sBase` | def | The base cases of `H*_12`. |
| `PaperIV.H12s_rec` | lemma |  |
| `PaperIV.H12s_base` | lemma |  |
| `PaperIV.H12s_values_0_12` | theorem | `H*_12(0..12) = (0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16, 18, 21)` (`main.tex` line 468). |
| `PaperIV.H12s_values_13_25` | theorem | `H*_12(13..25) = (23, 25, 26, 29, 30, 32, 33, 36, 37, 40, 41, 45, 46)` (`main.tex` line 468). |
| `PaperIV.H12s_lt_succ` | lemma |  |
| `PaperIV.H12s_strictMono` | theorem | `H*_12` is strictly increasing (`main.tex` line 468). |
| `PaperIV.IndP` | def | `I(r; a, b)`: `a 2^t ≤ r < b 2^t` for some `t ≥ 0` (`main.tex` line 111). |
| `PaperIV.ind` | def | The indicator `I(r; a, b) ∈ {0, 1}`. |
| `PaperIV.Hcl` | def | The closed form `H*_cl(r) = 2r − s₂(r) − I(r; 4, 6) − I(r; 8, 11) − I(r; 12, 13)` (`r ≥ 1`), `H*_cl(0) = 0`, in `ℤ` (`main.tex` line 468). |
| `PaperIV.IndP_small` | lemma |  |
| `PaperIV.IndP_div2` | lemma | For `r ≥ b`, `I(r; a, b) = I(⌊r/2⌋; a, b)` (`main.tex` line 468: "shifting `r` right by one bit"). |
| `PaperIV.ind_div2` | lemma |  |
| `PaperIV.Hcl_rec` | lemma |  |
| `PaperIV.H12s_eq_Hcl` | theorem |  |
| `PaperIV.H12s_closed` | theorem | **Closed form of `H*_12`** (`main.tex` line 123): for `r ≥ 1`, `H*_12(r) = 2r − s₂(r) − I(r; 4, 6) − I(r; 8, 11) − I(r; 12, 13)`. |
| `PaperIV.ncrk_le_of_rec_aux` | theorem | The induction of [Tom26c, Lemma 3.1(2)] for a general bound `H`, over index types in `Type`. |
| `PaperIV.ncrk_le_of_rec` | theorem | **The induction of [Tom26c, Lemma 3.1(2)]** for a general bound `H` (`main.tex` line 468): over an infinite field, if `H` is monotone, `r + H(⌊r/2⌋) ≤ H(r)` for `r ≥ 1` outside `B`, and `ncrk L ≤ H(crk L)` whenever `crk L ∈ B`, then `ncrk L ≤ H(crk L)` for every `L`. |
| `PaperIV.H12Base` | def | The base cases of `M(r) ≤ H*_12(r)` other than `r = 4`, over `K` (named hypothesis): `M(5) ≤ 7`, `M(8) ≤ 13`, `M(12) ≤ 21` ([Tom26c]) and `M(9) ≤ 14`, `M(10) ≤ 16` (Theorem 1.2(2)). |
| `PaperIV.ncrk_le_H12s` | theorem | **`M(r) ≤ H*_12(r)`** (`main.tex` line 123), over an infinite field `K`: given the base cases `H12Base K`, every matrix space satisfies `ncrk L ≤ H*_12(crk L)`. The base case `crk L = 4` is proved (`ncrk_le_six_of_crk_eq_four`). |
| `PaperIV.Mmax_le_H12s` | theorem | **`M(r) ≤ H*_12(r)` for Paper III's `M(r)`** (`main.tex` line 123), given the base cases over every algebraically closed field `K : Type`. |

## `PaperIV/Rig4Infra.lean`: Infrastructure for rank-4 rigidity (Paper IV Theorem 1.2)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.minorPoly` | def | The determinant of a minor of `A + u • B` as a polynomial in `u`. |
| `PaperIV.eval_minorPoly` | lemma |  |
| `PaperIV.minorPoly_ne_zero` | lemma |  |
| `PaperIV.rank_le_of_generic` | theorem | **Genericity.** Over an infinite field: if `rank f(X) ≤ j` whenever `rank g(X) ≥ k`, and `rank g(X₀) ≥ k`, then `rank f(X) ≤ j` for all `X`. |

## `PaperIV/Rig4Dual.lean`: Transposed spaces and the dimensions `d_Q`, `d_Q^row` (Paper IV `main.tex` line 88)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.perp` | def | The dot-product orthogonal complement `S^⊥ ⊆ K^ι`. |
| `PaperIV.mem_perp` | lemma |  |
| `PaperIV.finrank_perp` | lemma |  |
| `PaperIV.trSp` | def | `Lᵀ = {Aᵀ : A ∈ L}`. |
| `PaperIV.mem_trSp` | lemma |  |
| `PaperIV.trSp_trSp` | lemma |  |
| `PaperIV.crk_trSp` | lemma |  |
| `PaperIV.ncrk_trSp_le` | lemma |  |
| `PaperIV.ncrk_trSp` | theorem | `ncrk(Lᵀ) = ncrk(L)`. |
| `PaperIV.fromBlocks_one_transpose` | lemma |  |
| `PaperIV.trSp_map_blkQ` | lemma | Transposition swaps `Q(L)` and `R(L)`. |
| `PaperIV.trSp_map_blkR` | lemma |  |
| `PaperIV.imgSpan` | def | `span{im X : X ∈ L} ⊆ K^m`. |
| `PaperIV.dQ` | def | `d_Q = dim span{im X : X ∈ L}` (`main.tex` line 88). |
| `PaperIV.dQrow` | def | `d_Q^row = dim span{row(X) : X ∈ L}` (`main.tex` line 88), i.e. `d` of the transposed space. |
| `PaperIV.mulVec_mem_imgSpan` | lemma |  |
| `PaperIV.ncrk_le_dQ` | lemma | `ncrk L ≤ d_Q`. |

## `PaperIV/Rig4Lin.lean`: Matrix linear-algebra helpers for rank-4 rigidity

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.rank_add_rank_le_of_mul_eq_zero` | lemma |  |
| `PaperIV.exists_mul_eq_of_range_le` | lemma |  |
| `PaperIV.exists_basisMat` | lemma |  |

## `PaperIV/Rig4M9a.lean`: Restriction and lifting tools for `M(9) ≤ 14`

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.mulRightLin` | def | Right multiplication by a fixed matrix, as a linear map. |
| `PaperIV.mulRightLin_apply` | lemma |  |
| `PaperIV.mulLeftLin` | def | Left multiplication by a fixed matrix, as a linear map. |
| `PaperIV.mulLeftLin_apply` | lemma |  |
| `PaperIV.crk_le_of_forall` | lemma |  |
| `PaperIV.exists_compl_mat` | lemma |  |
| `PaperIV.ncrk_lift` | lemma | Lifting compressions through right multiplication by `G`. |
| `PaperIV.rank_mul_add_rank_le` | lemma | If `A B = 0` and the columns of `B` and `G` lie in `V`, then `rank(A G) + rank B ≤ dim V`. |

## `PaperIV/Rig4M9.lean`: The core of `M(9) ≤ 14` (Paper IV `main.tex` line 436)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.m9_core` | theorem |  |

## `PaperIV/M9.lean`: `M(9) ≤ 14` from rank-4 rigidity (Paper IV Theorem 1.2(2), `main.tex` line 436)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.Rigidity4` | def | **Rank-4 rigidity**, Paper IV Theorem 1.2(1) over `K` (`main.tex` line 116): every matrix space `Q` with `crk Q = 4` and `ncrk Q = 6` has `d_Q = d_Q^row = 6`. |
| `PaperIV.range_blk_comp` | lemma |  |
| `PaperIV.fpc_three` | lemma |  |
| `PaperIV.m9_normal` | theorem | In a normalised space with `crk L ≤ 9`, `crk Q(L) = 4` and `ncrk Q(L), ncrk R(L) ≥ 6` is impossible (given rank-4 rigidity). |
| `PaperIV.ncrk_le_14_of_crk_eq_nine` | theorem | **`M(9) ≤ 14`** (`main.tex` line 117, proof at line 436), over an infinite field `K`, assuming rank-4 rigidity over `K`: every matrix space with `crk L = 9` has `ncrk L ≤ 14`. |

## `PaperIV/Rig4RPQ.lean`: `R(B) P(B) Q(B) = 0` ([Tom26c, Lemma 3.1(1)] at `k = 1`)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.block_RPQ` | theorem |  |
| `PaperIV.block_core_RPQ` | theorem | **`R(B) P(B) Q(B) = 0`** for a normalised matrix space ([Tom26c, Lemma 3.1(1)], `k = 1`). |

## `PaperIV/Rig4Gen.lean`: More generic-point tools for rank-4 rigidity

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.exists_common_generic` | theorem | Two "rank ≥ k" conditions, each satisfied somewhere, are satisfied at a common point. |
| `PaperIV.exists_leftInv_mat` | lemma | An injective matrix has a left inverse. |
| `PaperIV.dQ_le_three` | theorem | **`d ≤ 3`**: a matrix space with `crk ≤ 2` and `ncrk ≥ 3` has image span of dimension `≤ 3`. |

## `PaperIV/Rig4A.lean`: Rank-4 rigidity, part 1: tools for the six-column case

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.rank_le_of_generic₂` | theorem | **Genericity with two conditions.** |
| `PaperIV.dQ_le_normal` | lemma | In a normalised space with `S ≡ 0`, `span{im X}` lies in `K^r × span{im R(X)}`, so `d_L ≤ r + d_{R(L)}`. |
| `PaperIV.dQ_transport` | lemma | `d_Q` is invariant under `L ↦ P L Q` with `P`, `Q` invertible. |

## `PaperIV/Rig4B.lean`: Rank-4 rigidity, part 2: the six-column case when `R` has a 2-dimensional common kernel

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.eq_mul_mul_of_ker` | lemma | If `A` kills `N` and `v − G (Pm v) ∈ N` for every `v`, then `A = A G Pm`. |
| `PaperIV.six_caseB2` | theorem | **Type `(0, 2)`** (`main.tex` line 417): if `R` has a 2-dimensional common kernel, there is a compression of size 4. |

## `PaperIV/Rig4C.lean`: Rank-4 rigidity, part 3: the six-column case when `R` has a `(1, 1)`-compression

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.fromRowsLin` | def | Stacking two linear families of matrices. |
| `PaperIV.fromRowsLin_apply` | lemma |  |
| `PaperIV.pm_kill` | lemma | Projections onto a complement: `Pm` kills exactly `N`. |
| `PaperIV.six_caseB3` | theorem | **Type `(1, 1)`** (`main.tex` line 417): a `(1, 1)`-compression of `R` with `d_R ≥ 3` yields a compression of the whole space of size `≤ 5`. |

## `PaperIV/Rig4D.lean`: Rank-4 rigidity, part 4: the six-column case when `ncrk R = 3` (Type 4, full `Alt₃`)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.fromColsLin` | def | Juxtaposing two linear families of matrices. |
| `PaperIV.fromColsLin_apply` | lemma |  |
| `PaperIV.colMat` | def | The column matrix of a vector. |
| `PaperIV.colMat_mulVec` | lemma |  |
| `PaperIV.plane_contra` | theorem | If every `im Q(X)` lies in a fixed subspace of dimension `≤ 2` and `crk Q ≥ 2`, then `R` kills that subspace, so `ncrk R ≤ 2`. |
| `PaperIV.six_caseA` | theorem | **Type 4** (`main.tex` line 418): `ncrk R ≥ 3` yields a compression of the whole space of size `≤ 5`. |

## `PaperIV/Rig4E.lean`: Rank-4 rigidity, part 5: the six-column case (`main.tex` line 414)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.blkP` | def | `B ↦ P(B)`, the top-left `r × r` block. |
| `PaperIV.six_col_dQ` | theorem | In the normalised six-column setting, `d_R ≤ 2`. |
| `PaperIV.six_normal_dQ` | theorem | A normalised space with `r = 4`, two further columns and `ncrk ≥ 6` has `d ≤ 6`. |
| `PaperIV.rig_six` | theorem | **Rank-4 rigidity, six columns** (`main.tex` line 414): every matrix space `Q ⊆ Mat_{c × 6}` over an infinite field with `crk Q = 4` and `ncrk Q = 6` has `d_Q = 6`. |

## `PaperIV/Rig4F.lean`: Rank-4 rigidity, part 6: the general case (`main.tex` lines 422–430)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.card_le_rank_of_submatrix_det_ne_zero` | lemma |  |
| `PaperIV.rank_add_rank_le_block` | lemma | `rank [[A, B], [0, D]] ≥ rank A + rank D`. |
| `PaperIV.fpc_two` | lemma |  |
| `PaperIV.crk_ge_of_ncrk` | lemma | `M(0) = 0`, `M(1) = 1`, `M(2) = 3`, `M(3) = 4`, read as lower bounds for `crk` in terms of `ncrk`. |
| `PaperIV.rig_col` | theorem | **Rank-4 rigidity, column half** (`main.tex` lines 413–430): over an infinite field, every matrix space with `crk Q = 4` and `ncrk Q = 6` has `d_Q ≤ 6`. |

## `PaperIV/Rig4Final.lean`: Paper IV Theorem 1.2(1) and `M(9) ≤ 14` (`main.tex` lines 113–117, 413–436)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.rank4_rigidity` | theorem | **Theorem 1.2(1), rank-4 rigidity** (`main.tex` line 116), over every infinite field. |
| `PaperIV.rigidity4_holds` | theorem |  |
| `PaperIV.ncrk_le_14` | theorem | **`M(9) ≤ 14`** (`main.tex` line 117, proof at line 436), over every infinite field. |
| `PaperIV.Mmax_nine_le` | theorem | `M(9) ≤ 14` for Paper III's `M(r)` (`Mmax`, over algebraically closed fields `K : Type`). |
| `PaperIV.H12Base'` | def | The base cases of `M(r) ≤ H*_12(r)` that remain unproved (named hypothesis): `M(5) ≤ 7`, `M(8) ≤ 13`, `M(12) ≤ 21` ([Tom26c]) and `M(10) ≤ 16` (Theorem 1.2(2)). |
| `PaperIV.ncrk_le_H12s'` | theorem | **`M(r) ≤ H*_12(r)`** (`main.tex` line 123) over every infinite field, with the base cases `r = 4` (Tensor-Rank Paper II) and `r = 9` (`ncrk_le_14`) proved. |
| `PaperIV.Mmax_le_H12s'` | theorem | `M(r) ≤ H*_12(r)` for Paper III's `M(r)` (`Mmax`), given the remaining base cases over every algebraically closed field `K : Type`. |

## `PaperIV/Thm13Uncond.lean`: Theorem 1.3 without named hypotheses (finite fields `F : Type`, `main.tex` lines 136–158)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.PR_le_Cdq_uncond` | theorem | **Theorem 1.3(2)** (`main.tex` lines 144–151), with no named hypotheses: over `F_q` with `D_d(q) > 0`, every `𝓜_d`-matrix satisfies `PR(M) ≤ C_d(q) CR(M)`. |
| `PaperIV.PR_le_d2_uncond` | theorem | **Theorem 1.3(2), `d = 2`** (`main.tex` lines 152–155), with no named hypotheses: for `q ≥ 4`, `PR(M) ≤ 4(q−1)/(q−3) CR(M) = (4 + 8/(q−3)) CR(M)`. |
| `PaperIV.PR_consequences_uncond` | theorem | **Theorem 1.3(1), partition-rank part** (`main.tex` lines 139–143), with no named hypotheses: over `F_q`, for an `𝓜_d`-matrix with `k = CR(M) ≤ q`: `PR = 1` at `k = 1`; for `2 ≤ k ≤ q`, `PR ≤ 4k − δ_M(k)` (`d = 2`), `PR ≤ 2^d k − d δ_M(k)` (`d ≥ 3`), and `PR < 2^d k` (`d ≥ 2`). |

Total: 203 declarations in 25 modules.

## `PaperIV/NoNamedInput.lean`: Theorem 1.2(2) with no named input (version 2; `main.tex` lines 117–125)

The modules included from the Paper VII Lean record (`lean/PaperIII`, `lean/PaperVI`, `lean/PaperVII`) are documented in that record.

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.crk_top_one` | theorem | The full `1 × 1` matrix space has commutative rank `1`. |
| `PaperIV.ncrk_le_16_final` | theorem | **`M(10) ≤ 16`** (Theorem 1.2 (2)) over every infinite field: from `M(11) ≤ 17` (Paper VI, Theorem 1.1 (2)) by adding a `1 × 1` block. |
| `PaperIV.h12Base'_holds` | theorem | **The named input `H12Base'` holds** over every infinite field. |
| `PaperIV.h12Base_holds` | theorem | **The named input `H12Base` holds** over every infinite field. |
| `PaperIV.ncrk_le_H12s_final` | theorem | **`M(r) ≤ H*_12(r)`** (Theorem 1.2 (2)) over every infinite field, with no named input. |
| `PaperIV.Mmax_le_H12s_final` | theorem | **`M(r) ≤ H*_12(r)`** for Paper III's `M(r)` (`Mmax`), with no named input. |
| `PaperIV.Mmax_ten_le_final` | theorem | `M(10) ≤ 16` for Paper III's `M(r)` (`Mmax`). |
| `PaperIV.Mmax_nine_eq_final` | theorem | **`M(9) = 14`** (Theorem 1.2 (2)) for Paper III's `M(r)`: `X(2, 5) ⊕ L₃` has `crk = 9` and `ncrk = 14`. |
| `PaperIV.Mmax_ten_eq_final` | theorem | **`M(10) = 16`** (Theorem 1.2 (2)) for Paper III's `M(r)`: `X(2, 5) ⊕ L₄` has `crk = 10` and `ncrk = 16`. |
| `PaperIV.le_Mmax_dim3` | theorem | `⌊3r/2⌋ ≤ M(r)`: the three-generator space `L_r` of the included MLNC record (`PaperVI.exists_dim3_space`). |
| `PaperIV.le_Mmax_X` | theorem | `10 + ⌊3k/2⌋ ≤ M(6 + k)`: the space `X(2, 5) ⊕ L_k`. |
| `PaperIV.Mmax_values_final` | theorem | **Theorem 1.2 (2), the table** for Paper III's `M(r)` (`Mmax`): `(M(0), …, M(10)) = (0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16)`. The upper bounds are `M(r) ≤ H*_12(r)`; the lower bounds come from `L_r` for `r ≤ 5` and from `X(2, 5) ⊕ L_{r−6}` for `6 ≤ r ≤ 10`. |

## `PaperIV/AnyFieldSR.lean`: Theorem 1.2(2) over every field and for slice rank (version 2; `main.tex` lines 123–125)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.ncrk_le_H12s_anyField` | theorem | **`M(r) ≤ H*_12(r)` over every field `F`** (Theorem 1.2 (2)): `ncrk_F(L) ≤ H*_12(r)` with `r = crk(L_{F̄})`. |
| `PaperIV.sliceRank_le_H12s` | theorem | **The slice-rank consequence of Theorem 1.2 (2)**: over every field `F`, `SR_F(T) ≤ H*_12(r)` with `r = max_{x ∈ F̄^a} rank M(x)`, the commutative rank of the slice pencil over `F̄`. |

## `PaperIV/ExtField.lean`: The extension-field bound and the small-field constants of Theorem 1.3(2) (`main.tex` lines 158–160, Table 2)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.coefMap` | def | Coefficientwise application of an `F`-linear map `l : E → F` to a polynomial over `E`. |
| `PaperIV.coeff_coefMap` | lemma |  |
| `PaperIV.coefMap_sum` | lemma |  |
| `PaperIV.coefMap_map_mul` | lemma | Polynomials over `F` factor out of `coefMap l`, as `l` is `F`-linear. |
| `PaperIV.coefMap_map` | lemma | If `l(1) = 1`, then `coefMap l` undoes the coefficient map `F → E`. |
| `PaperIV.coefMap_isWeightedHomogeneous` | lemma |  |
| `PaperIV.map_isWeightedHomogeneous` | lemma |  |
| `PaperIV.eq_sum_basis` | lemma | A polynomial over `E` in an `F`-basis `ω` of `E`: `g = ∑_i ω_i · (coefficientwise i-th coordinate of g)`. |
| `PaperIV.exists_linearMap_one` | lemma | An `F`-linear map `l : E → F` with `l(1) = 1`. |
| `PaperIV.IsMdMatrix.baseChange` | lemma | Mapping the coefficients into `E` keeps an `𝓜_d`-matrix an `𝓜_d`-matrix. |
| `PaperIV.PR_le_finrank_mul_PR` | theorem | **The extension-field bound** ([MZ26, Lemma 5.7]; `main.tex` lines 158–160): for a finite extension `E/F` and an `𝓜_d`-matrix `M` over `F`, `PR_F(M) ≤ [E : F] · PR_E(M_E)`. |
| `PaperIV.CR_baseChange` | theorem | **Commutative rank is unchanged by field extension**: `CR(M_E) = CR(M)`. |
| `PaperIV.PR_le_ext_Cdq` | theorem | **Theorem 1.3(2) through an extension** (`main.tex` lines 158–160): for finite fields `F ⊆ E` with `D_d(\|E\|) > 0`, every `𝓜_d`-matrix over `F` satisfies `PR_F(M) ≤ [E : F] · C_d(\|E\|) · CR(M)`. |
| `PaperIV.PR_le_ext` | theorem | **Theorem 1.3(2) through an extension, with `\|E\| = q^e`**: for finite fields `F ⊆ E`, `q = \|F\|`, `e = [E : F]` and `D_d(q^e) > 0`, `PR_F(M) ≤ e · C_d(q^e) · CR(M)`. |
| `PaperIV.PR_le_prime_ext` | theorem | **Theorem 1.3(2) over `F_p` through `F_{p^e}`**: for a prime `p`, `e ≥ 1` and `D_d(p^e) > 0`, every `𝓜_d`-matrix over `F_p` satisfies `PR(M) ≤ e · C_d(p^e) · CR(M)`. |
| `PaperIV.PR_le_F2_d2` | theorem | **`main.tex` line 160, `F_2`** (`d = 2`, via `F_8`): `PR_{F_2}(M) ≤ (84/5) · CR(M)`. |
| `PaperIV.PR_le_F3_d2` | theorem | **`main.tex` line 160, `F_3`** (`d = 2`, via `F_9`): `PR_{F_3}(M) ≤ (32/3) · CR(M)`. |
| `PaperIV.PR_le_F2_d3` | theorem | **Table 2, `d = 3`, `q = 2`** (via `F_64`): `PR_{F_2}(M) ≤ (63504/1133) · CR(M)`, `63504/1133 ≈ 56.049`. |
| `PaperIV.PR_le_F2_d4` | theorem | **Table 2, `d = 4`, `q = 2`** (via `F_256`): `PR_{F_2}(M) ≤ (2122416000/14756081) · CR(M)`, `2122416000/14756081 ≈ 143.833`. |

## `PaperIV/CdqRem.lean`: The `O_d(q^{-2})` remainder of `C_d(q)` and of [MZ26, Lemma 5.6]'s constant (`main.tex` lines 156, 520–525)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.eval_eq_divX_divX` | lemma | `G(u) = 1 − a u + u² Q(u)` with `Q = divX (divX G)`, when `G(0) = 1` and `G'(0) = −a`. |
| `PaperIV.rem_poly` | lemma | **The `O(q^{-2})` remainder for `c / G(1/(q−1))`.** |
| `PaperIV.GCd` | def | `G(u) = 2^d + (u+1)^d − (u+2)^d`, so that `C_d(q) = 2^d / G(1/(q−1))`. |
| `PaperIV.GCd_eval` | lemma |  |
| `PaperIV.GCd_coeff_zero` | lemma |  |
| `PaperIV.GCd_coeff_one` | lemma |  |
| `PaperIV.Cdq_rem` | theorem | **`C_d(q) = 2^d + d 2^{d−1}(2^d − 2)/q + O_d(q^{-2})`** (`main.tex` line 156): for every `d ≥ 1` there are `K` and `q₀` such that `\|C_d(q) − (2^d + d 2^{d−1}(2^d − 2)/q)\| ≤ K / q²` for all `q ≥ q₀`. |
| `PaperIV.GMZ` | def | `G(u) = (2^d − 1) − (2^d − 2)(u+1)^d`, so that `C^{MZ}_d(q) = 2^d / G(1/(q−1))`. |
| `PaperIV.GMZ_eval` | lemma |  |
| `PaperIV.GMZ_coeff_zero` | lemma |  |
| `PaperIV.GMZ_coeff_one` | lemma |  |
| `PaperIV.CMZ_rem` | theorem | **`C^{MZ}_d(q) = 2^d + d 2^d (2^d − 2)/q + O_d(q^{-2})`** (`main.tex` line 524), for the constant of [MZ26, Lemma 5.6]: for every `d` there are `K` and `q₀` such that `\|C^{MZ}_d(q) − (2^d + d 2^d (2^d − 2)/q)\| ≤ K / q²` for all `q ≥ q₀`. |
| `PaperIV.Cdq_isBigO` | theorem | `Cdq_rem` in `IsBigO` form: `C_d(q) − (2^d + d 2^{d−1}(2^d − 2)/q) = O(q^{-2})` as `q → ∞`. |
| `PaperIV.CMZ_isBigO` | theorem | `CMZ_rem` in `IsBigO` form: `C^{MZ}_d(q) − (2^d + d 2^d (2^d − 2)/q) = O(q^{-2})` as `q → ∞`. |

## `PaperIV/EveryField.lean`: The exact values of Theorem 1.2(2) over every field (`main.tex` lines 113–120)

| Declaration | Kind | Docstring |
|---|---|---|
| `PaperIV.bc_span` | theorem | Base change of a span: `(span_F S)_K = span_K (S mapped into K)`. |
| `PaperIV.bc_dsum` | theorem | Base change of a direct sum: `(L₁ ⊕ L₂)_K = (L₁)_K ⊕ (L₂)_K`. |
| `PaperIV.crk_bc_spanM` | theorem | For an `ℳ₁`-matrix `M` over `F`, the span of its coefficient matrices has `crk = CR(M)` over `F̄`. |
| `PaperIV.wit_dim3` | theorem | **The spaces `L_r` over every field**: a space over `F` with `crk = r` over `F̄` and `ncrk = ⌊3r/2⌋`. |
| `PaperIV.crk_bc_Xsp` | theorem | **`X(2, 5)` over every field**: `crk = 6` over `F̄` (and `ncrk = 10`, `ncrk_Xsp`). |
| `PaperIV.MF` | def | `M(r)` over a field `F` (the per-field reading of Theorem 1.2(2), lines 117–120): the largest `ncrk_F(L)` over matrix spaces `L ⊆ Mat_{m×n}(F)` (index types in `Type`) whose commutative rank over `F̄` is `r`. |
| `PaperIV.MF_eq` | theorem | `MF F r = s` from an upper bound for every space and a witness. |
| `PaperIV.MF_ub` | theorem | The upper bound `ncrk_F(L) ≤ H*_12(crk(L_{F̄}))` over every field. |
| `PaperIV.MF_values` | theorem | **The table of Theorem 1.2(2) over every field** (`main.tex` lines 117–120): for every field `F : Type`, finite or infinite, `M(0), …, M(10)` over `F` are `0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16`. |
