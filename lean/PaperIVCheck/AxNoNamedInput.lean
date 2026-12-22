/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.NoNamedInput
import PaperIV.AnyFieldSR

/-! Axiom check of version 2: every declaration of `PaperIV.NoNamedInput` and `PaperIV.AnyFieldSR`, and the theorems
of the included modules of the Paper VII Lean record that they use, must depend on at most
`[propext, Classical.choice, Quot.sound]`. -/

#print axioms PaperIV.crk_top_one
#print axioms PaperIV.ncrk_le_16_final
#print axioms PaperIV.h12Base'_holds
#print axioms PaperIV.h12Base_holds
#print axioms PaperIV.ncrk_le_H12s_final
#print axioms PaperIV.Mmax_le_H12s_final
#print axioms PaperIV.Mmax_ten_le_final
#print axioms PaperIV.Mmax_nine_eq_final
#print axioms PaperIV.Mmax_ten_eq_final
#print axioms PaperIV.le_Mmax_dim3
#print axioms PaperIV.le_Mmax_X
#print axioms PaperIV.Mmax_values_final
#print axioms PaperIV.ncrk_le_H12s_anyField
#print axioms PaperIV.sliceRank_le_H12s
#print axioms PaperVII.base5
#print axioms PaperVII.base8
#print axioms PaperVII.crk_le_ncrk'
#print axioms PaperIII.ncrkBound_twelve_final
#print axioms PaperVI.ncrk_le_17
#print axioms PaperVI.crk_dsum
#print axioms PaperVI.ncrk_dsum
#print axioms PaperVI.exists_dim3_space
#print axioms PaperVI.crk_Xsp
#print axioms PaperVI.ncrk_Xsp
#print axioms PaperVI.le_Mmax_of_exists
#print axioms PaperIII.ncrk_le_ncrk_bc
#print axioms PaperIII.sliceRank_le_ncrk
#print axioms PaperIII.genRank_eq_crk
