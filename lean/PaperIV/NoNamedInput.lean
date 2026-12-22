/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Rig4Final
import PaperVI.Lower
import PaperVII.PaperIIIBase

/-!
# Paper IV, Theorem 1.2 (2) with no named input

Version 1 of this record proves `M(r) ≤ H*_12(r)` from the named input `H12Base'`, the base cases `M(5) ≤ 7`,
`M(8) ≤ 13`, `M(10) ≤ 16` and `M(12) ≤ 21`. This module proves them over every infinite field, using modules
included byte-identically from the Paper VII Lean record (version 2), which itself includes the Paper III and
Paper VI Lean records:

* `M(5) ≤ 7` and `M(8) ≤ 13`: `PaperVII.base5`, `PaperVII.base8` (Paper III, Propositions 3.3 and 3.5, as proved
  in the included Paper III record);
* `M(12) ≤ 21`: `PaperIII.ncrkBound_twelve_final` (Paper III, Theorem 1.2 (1));
* `M(10) ≤ 16` (`ncrk_le_16_final`): adding a `1 × 1` block to a space with `crk = 10` gives a space with
  `crk = 11` and one more in `ncrk` (`PaperVI.crk_dsum`, `PaperVI.ncrk_dsum`), and Paper VI, Theorem 1.1 (2),
  gives `M(11) ≤ 17` (`PaperVI.ncrk_le_17`, with `M(5) ≤ 7` from `PaperVII.base5`).

Hence `h12Base'_holds` and `h12Base_holds`, and `M(r) ≤ H*_12(r)` with no named input (`ncrk_le_H12s_final`,
`Mmax_le_H12s_final`). With the spaces `X(2, 5) ⊕ L₃` and `X(2, 5) ⊕ L₄` of the included Paper VI record (`L_r` the
three-generator space with `crk = r` and `ncrk = ⌊3r/2⌋`), the lower bounds `M(9) ≥ 14` and `M(10) ≥ 16` follow,
hence `M(9) = 14` and `M(10) = 16` (`Mmax_nine_eq_final`, `Mmax_ten_eq_final`), and the table
`(M(0), …, M(10)) = (0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16)` of Theorem 1.2 (2) (`Mmax_values_final`).
-/

open scoped BigOperators Matrix
open Module TensorRanksII

namespace PaperIV

variable {K : Type*} [Field K]

/-- The full `1 × 1` matrix space has commutative rank `1`. -/
theorem crk_top_one : crk (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K)) = 1 := by
  apply le_antisymm
  · obtain ⟨A, -, hA⟩ := exists_rank_eq_crk (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K))
    rw [← hA]
    simpa using Matrix.rank_le_card_width A
  · have h := rank_le_crk (L := (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K))) (A := 1) Submodule.mem_top
    simpa [Matrix.rank_one] using h

/-- **`M(10) ≤ 16`** (Theorem 1.2 (2)) over every infinite field: from `M(11) ≤ 17` (Paper VI, Theorem 1.1 (2))
by adding a `1 × 1` block. -/
theorem ncrk_le_16_final [Infinite K] {m n : Type} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K))
    (h10 : crk L = 10) : ncrk L ≤ 16 := by
  have hE : crk (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K)) = 1 := crk_top_one
  have hEn : 1 ≤ ncrk (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K)) := by
    have h := PaperVII.crk_le_ncrk' (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K))
    rwa [hE] at h
  have h11 : crk (PaperVI.dsum L (⊤ : Submodule K (Matrix (Fin 1) (Fin 1) K))) = 11 := by
    rw [PaperVI.crk_dsum, h10, hE]
  have h17 := PaperVI.ncrk_le_17 PaperVII.base5 _ h11
  rw [PaperVI.ncrk_dsum] at h17
  omega

/-- **The named input `H12Base'` holds** over every infinite field. -/
theorem h12Base'_holds [Infinite K] : H12Base' K := by
  intro m n _ _ L
  refine ⟨fun h => PaperVII.base5 m n L h, fun h => PaperVII.base8 m n L h, fun h => ncrk_le_16_final L h,
    fun h => ?_⟩
  classical
  rw [← PaperVII.ncrk_eq_paperIII]
  exact PaperIII.ncrkBound_twelve_final m n L ((PaperVII.crk_eq_paperIII L).trans h)

/-- **The named input `H12Base` holds** over every infinite field. -/
theorem h12Base_holds [Infinite K] : H12Base K := by
  intro m n _ _ L
  obtain ⟨b5, b8, b10, b12⟩ := h12Base'_holds (K := K) m n L
  exact ⟨b5, b8, ncrk_le_14 L, b10, b12⟩

/-- **`M(r) ≤ H*_12(r)`** (Theorem 1.2 (2)) over every infinite field, with no named input. -/
theorem ncrk_le_H12s_final [Infinite K] {m n : Type*} [Fintype m] [Fintype n] (L : Submodule K (Matrix m n K)) :
    ncrk L ≤ H12s (crk L) :=
  ncrk_le_H12s' h12Base'_holds L

/-- **`M(r) ≤ H*_12(r)`** for Paper III's `M(r)` (`Mmax`), with no named input. -/
theorem Mmax_le_H12s_final (r : ℕ) : Mmax r ≤ H12s r :=
  Mmax_le_H12s' (fun _ _ _ => h12Base'_holds) r

/-- `M(10) ≤ 16` for Paper III's `M(r)` (`Mmax`). -/
theorem Mmax_ten_le_final : Mmax 10 ≤ 16 := by
  refine csSup_le' fun s hs => ?_
  obtain ⟨K, _, _, m, n, _, _, L, hc, rfl⟩ := hs
  exact ncrk_le_16_final L hc

/-- **`M(9) = 14`** (Theorem 1.2 (2)) for Paper III's `M(r)`: `X(2, 5) ⊕ L₃` has `crk = 9` and `ncrk = 14`. -/
theorem Mmax_nine_eq_final : Mmax 9 = 14 := by
  refine le_antisymm Mmax_nine_le (PaperVI.le_Mmax_of_exists fun K _ _ => ?_)
  obtain ⟨c, b, L3, hc3, hn3⟩ := PaperVI.exists_dim3_space K 3
  exact ⟨_, _, inferInstance, inferInstance, PaperVI.dsum (PaperVI.Xsp K) L3,
    by rw [PaperVI.crk_dsum, PaperVI.crk_Xsp, hc3], by rw [PaperVI.ncrk_dsum, PaperVI.ncrk_Xsp, hn3]⟩

/-- **`M(10) = 16`** (Theorem 1.2 (2)) for Paper III's `M(r)`: `X(2, 5) ⊕ L₄` has `crk = 10` and `ncrk = 16`. -/
theorem Mmax_ten_eq_final : Mmax 10 = 16 := by
  refine le_antisymm Mmax_ten_le_final (PaperVI.le_Mmax_of_exists fun K _ _ => ?_)
  obtain ⟨c, b, L4, hc4, hn4⟩ := PaperVI.exists_dim3_space K 4
  exact ⟨_, _, inferInstance, inferInstance, PaperVI.dsum (PaperVI.Xsp K) L4,
    by rw [PaperVI.crk_dsum, PaperVI.crk_Xsp, hc4], by rw [PaperVI.ncrk_dsum, PaperVI.ncrk_Xsp, hn4]⟩

/-- `⌊3r/2⌋ ≤ M(r)`: the three-generator space `L_r` of the included MLNC record (`PaperVI.exists_dim3_space`). -/
theorem le_Mmax_dim3 (r : ℕ) : 3 * r / 2 ≤ Mmax r :=
  PaperVI.le_Mmax_of_exists fun K _ _ => by
    obtain ⟨c, b, L, hc, hn⟩ := PaperVI.exists_dim3_space K r
    exact ⟨_, _, inferInstance, inferInstance, L, hc, hn⟩

/-- `10 + ⌊3k/2⌋ ≤ M(6 + k)`: the space `X(2, 5) ⊕ L_k`. -/
theorem le_Mmax_X (k : ℕ) : 10 + 3 * k / 2 ≤ Mmax (6 + k) :=
  PaperVI.le_Mmax_of_exists fun K _ _ => by
    obtain ⟨c, b, L, hc, hn⟩ := PaperVI.exists_dim3_space K k
    exact ⟨_, _, inferInstance, inferInstance, PaperVI.dsum (PaperVI.Xsp K) L,
      by rw [PaperVI.crk_dsum, PaperVI.crk_Xsp, hc], by rw [PaperVI.ncrk_dsum, PaperVI.ncrk_Xsp, hn]⟩

/-- **Theorem 1.2 (2), the table** for Paper III's `M(r)` (`Mmax`):
`(M(0), …, M(10)) = (0, 1, 3, 4, 6, 7, 10, 11, 13, 14, 16)`. The upper bounds are `M(r) ≤ H*_12(r)`; the lower
bounds come from `L_r` for `r ≤ 5` and from `X(2, 5) ⊕ L_{r−6}` for `6 ≤ r ≤ 10`. -/
theorem Mmax_values_final : Mmax 0 = 0 ∧ Mmax 1 = 1 ∧ Mmax 2 = 3 ∧ Mmax 3 = 4 ∧ Mmax 4 = 6 ∧ Mmax 5 = 7 ∧
    Mmax 6 = 10 ∧ Mmax 7 = 11 ∧ Mmax 8 = 13 ∧ Mmax 9 = 14 ∧ Mmax 10 = 16 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -⟩ := H12s_values_0_12
  have u := Mmax_le_H12s_final
  have l1 : 1 ≤ Mmax 1 := by simpa using le_Mmax_dim3 1
  have l2 : 3 ≤ Mmax 2 := by simpa using le_Mmax_dim3 2
  have l3 : 4 ≤ Mmax 3 := by simpa using le_Mmax_dim3 3
  have l4 : 6 ≤ Mmax 4 := by simpa using le_Mmax_dim3 4
  have l5 : 7 ≤ Mmax 5 := by simpa using le_Mmax_dim3 5
  have l6 : 10 ≤ Mmax 6 := by simpa using le_Mmax_X 0
  have l7 : 11 ≤ Mmax 7 := by simpa using le_Mmax_X 1
  have l8 : 13 ≤ Mmax 8 := by simpa using le_Mmax_X 2
  have l9 : 14 ≤ Mmax 9 := by simpa using le_Mmax_X 3
  have l10 : 16 ≤ Mmax 10 := by simpa using le_Mmax_X 4
  exact ⟨le_antisymm ((u 0).trans h0.le) (Nat.zero_le _), le_antisymm ((u 1).trans h1.le) l1,
    le_antisymm ((u 2).trans h2.le) l2, le_antisymm ((u 3).trans h3.le) l3, le_antisymm ((u 4).trans h4.le) l4,
    le_antisymm ((u 5).trans h5.le) l5, le_antisymm ((u 6).trans h6.le) l6, le_antisymm ((u 7).trans h7.le) l7,
    le_antisymm ((u 8).trans h8.le) l8, le_antisymm ((u 9).trans h9.le) l9,
    le_antisymm ((u 10).trans h10.le) l10⟩

end PaperIV
