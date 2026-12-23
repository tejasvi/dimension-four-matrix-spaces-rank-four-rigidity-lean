/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.EveryField

/-! Axiom check: every declaration of `PaperIV.EveryField` must depend on at most
`[propext, Classical.choice, Quot.sound]`. -/

#print axioms PaperIV.bc_span
#print axioms PaperIV.bc_dsum
#print axioms PaperIV.crk_bc_spanM
#print axioms PaperIV.wit_dim3
#print axioms PaperIV.crk_bc_Xsp
#print axioms PaperIV.MF
#print axioms PaperIV.MF_eq
#print axioms PaperIV.MF_ub
#print axioms PaperIV.MF_values
