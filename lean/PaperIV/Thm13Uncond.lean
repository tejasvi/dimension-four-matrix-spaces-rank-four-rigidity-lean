/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Bridge.Main
import Bridge.MZMain
import Bridge.MZSMain

/-!
# Theorem 1.3 without named hypotheses (finite fields `F : Type`, `main.tex` lines 136–158)

The theorems of `Thm13Part2.lean` and `Thm13PR.lean` take three cited results as named hypotheses:
* `MZ_Lemma52` ([MZ26, Lemma 5.2]);
* `MZ_Schur` ([MZ26, Definition 4.3, Propositions 4.4–4.5]);
* `PaperIII_Thm13` ([Tom26c, Theorem 1.3(1)–(2)]).

All three are proved, for `F a b : Type`, in the vendored modules `lean/Bridge/` from Mathlib and from the
Lean library `lean/MLNC/`:
* `MZBridge.MZ_Lemma52_holds`;
* `MZSBridge.MZ_Schur_holds`;
* `MLNCBridge.PaperIII_Thm13_holds`.

`lean/MLNC/` is the Lean library of the MLNC Lean record (Zenodo concept `10.5281/zenodo.25468399`). The 37
files are byte-identical to its version 2 (`10.5281/zenodo.25475235`).

This module states Theorem 1.3 with those hypotheses discharged:
* `PR_le_Cdq_uncond`, `PR_le_d2_uncond`: Theorem 1.3(2);
* `PR_consequences_uncond`: the partition-rank part of Theorem 1.3(1).

`MRk_eq_CR`, `sharp_at_q_succ` and `sharpEx_MRk_eq` never had named hypotheses.
-/

open MvPolynomial

namespace PaperIV

variable {d : ℕ} {n : Fin d → ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- **Theorem 1.3(2)** (`main.tex` lines 144–151), with no named hypotheses: over `F_q` with
`D_d(q) > 0`, every `𝓜_d`-matrix satisfies `PR(M) ≤ C_d(q) CR(M)`. -/
theorem PR_le_Cdq_uncond (hd : 1 ≤ d) (hD : 0 < Dd d (Fintype.card F))
    {M : Matrix a b (MvPolynomial (Var n) F)} (hM : IsMdMatrix M) :
    (PR M : ℝ) ≤ Cdq d (Fintype.card F) * CR M :=
  PR_le_Cdq hd (MZBridge.MZ_Lemma52_holds F n a b) (MZSBridge.MZ_Schur_holds F n a b) hD hM

/-- **Theorem 1.3(2), `d = 2`** (`main.tex` lines 152–155), with no named hypotheses: for `q ≥ 4`,
`PR(M) ≤ 4(q−1)/(q−3) CR(M) = (4 + 8/(q−3)) CR(M)`. -/
theorem PR_le_d2_uncond {n : Fin 2 → ℕ} (hq : 4 ≤ Fintype.card F)
    {M : Matrix a b (MvPolynomial (Var n) F)} (hM : IsMdMatrix M) :
    (PR M : ℝ) ≤ 4 * ((Fintype.card F : ℝ) - 1) / ((Fintype.card F : ℝ) - 3) * CR M ∧
      (PR M : ℝ) ≤ (4 + 8 / ((Fintype.card F : ℝ) - 3)) * CR M :=
  PR_le_d2 (MZBridge.MZ_Lemma52_holds F n a b) (MZSBridge.MZ_Schur_holds F n a b) hq hM

/-- **Theorem 1.3(1), partition-rank part** (`main.tex` lines 139–143), with no named hypotheses: over
`F_q`, for an `𝓜_d`-matrix with `k = CR(M) ≤ q`: `PR = 1` at `k = 1`; for `2 ≤ k ≤ q`,
`PR ≤ 4k − δ_M(k)` (`d = 2`), `PR ≤ 2^d k − d δ_M(k)` (`d ≥ 3`), and `PR < 2^d k` (`d ≥ 2`). -/
theorem PR_consequences_uncond {M : Matrix a b (MvPolynomial (Var n) F)} (hM : IsMdMatrix M)
    (hkq : CR M ≤ Fintype.card F) :
    (CR M = 1 → PR M = 1) ∧
    (2 ≤ CR M → (d = 2 → PR M ≤ 4 * CR M - deltaM (CR M)) ∧
      (3 ≤ d → PR M ≤ 2 ^ d * CR M - d * deltaM (CR M)) ∧
      (2 ≤ d → PR M < 2 ^ d * CR M)) :=
  PR_consequences (MLNCBridge.PaperIII_Thm13_holds F n a b) hM hkq

end PaperIV
