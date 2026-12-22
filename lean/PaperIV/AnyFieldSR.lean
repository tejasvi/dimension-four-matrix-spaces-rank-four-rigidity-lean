/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.NoNamedInput
import PaperIII.SliceRank

/-!
# Paper IV, Theorem 1.2 (2) over every field and for slice rank

From `M(r) ≤ H*_12(r)` over every infinite field (`ncrk_le_H12s_final`), with Paper III, Lemma 2.1
(`PaperIII.ncrk_le_ncrk_bc`: `ncrk_F(L) ≤ ncrk(L_{F̄})`) and the slice-rank bound `SR_F(T) ≤ ncrk_F(M)` of the slice
pencil `M` (`PaperIII.sliceRank_le_ncrk`, `PaperIII.genRank_eq_crk`), from the included modules of the Paper III
Sections 3–4 Lean record:

* `ncrk_le_H12s_anyField`: over every field `F`, every matrix space `L ⊆ Mat_{p×q}(F)` (index types in `Type`) has
  `ncrk_F(L) ≤ H*_12(r)` with `r = crk(L_{F̄})`, the commutative rank over the algebraic closure;
* `sliceRank_le_H12s`: **the slice-rank consequence of Theorem 1.2 (2)** (`main.tex` line 125): every order-3 tensor
  `T` over `F` (index types in `Type`) has `SR_F(T) ≤ H*_12(r)` with `r = max_{x ∈ F̄^a} rank M(x)`. The paper states it
  for `r ≥ 1`; here it holds for every `r` (`H*_12(0) = 0`).
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

/-- **`M(r) ≤ H*_12(r)` over every field `F`** (Theorem 1.2 (2)): `ncrk_F(L) ≤ H*_12(r)` with `r = crk(L_{F̄})`. -/
theorem ncrk_le_H12s_anyField (F : Type*) [Field F] {p q : Type} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (L : Submodule F (Matrix p q F)) :
    ncrk L ≤ H12s (crk (PaperIII.bc (AlgebraicClosure F) L)) := by
  have h1 := ncrk_le_H12s_final (K := AlgebraicClosure F) (PaperIII.bc (AlgebraicClosure F) L)
  have h2 := PaperIII.ncrk_le_ncrk_bc (K := AlgebraicClosure F) L
  rw [PaperVII.ncrk_eq_paperIII, PaperVII.ncrk_eq_paperIII] at h2
  exact h2.trans h1

/-- **The slice-rank consequence of Theorem 1.2 (2)**: over every field `F`, `SR_F(T) ≤ H*_12(r)` with
`r = max_{x ∈ F̄^a} rank M(x)`, the commutative rank of the slice pencil over `F̄`. -/
theorem sliceRank_le_H12s (F : Type*) [Field F] {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    [DecidableEq b] [DecidableEq c] (T : a → b → c → F) :
    PaperIII.sliceRank T ≤ H12s (PaperIII.genRank (AlgebraicClosure F) T) := by
  rw [PaperIII.genRank_eq_crk, PaperVII.crk_eq_paperIII]
  have h := PaperIII.sliceRank_le_ncrk T
  rw [PaperVII.ncrk_eq_paperIII] at h
  exact h.trans (ncrk_le_H12s_anyField F (PaperIII.pencil T))

end PaperIV
