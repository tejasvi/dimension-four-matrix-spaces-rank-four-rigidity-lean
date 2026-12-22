/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.ExtField
import PaperIV.CdqRem

/-! Axiom check of version 3: every declaration of `PaperIV.ExtField` and `PaperIV.CdqRem` must depend on at most
`[propext, Classical.choice, Quot.sound]`. -/

#print axioms PaperIV.coefMap
#print axioms PaperIV.coeff_coefMap
#print axioms PaperIV.coefMap_sum
#print axioms PaperIV.coefMap_map_mul
#print axioms PaperIV.coefMap_map
#print axioms PaperIV.coefMap_isWeightedHomogeneous
#print axioms PaperIV.map_isWeightedHomogeneous
#print axioms PaperIV.eq_sum_basis
#print axioms PaperIV.exists_linearMap_one
#print axioms PaperIV.IsMdMatrix.baseChange
#print axioms PaperIV.PR_le_finrank_mul_PR
#print axioms PaperIV.CR_baseChange
#print axioms PaperIV.PR_le_ext_Cdq
#print axioms PaperIV.PR_le_ext
#print axioms PaperIV.PR_le_prime_ext
#print axioms PaperIV.PR_le_F2_d2
#print axioms PaperIV.PR_le_F3_d2
#print axioms PaperIV.PR_le_F2_d3
#print axioms PaperIV.PR_le_F2_d4
#print axioms PaperIV.eval_eq_divX_divX
#print axioms PaperIV.rem_poly
#print axioms PaperIV.GCd
#print axioms PaperIV.GCd_eval
#print axioms PaperIV.GCd_coeff_zero
#print axioms PaperIV.GCd_coeff_one
#print axioms PaperIV.Cdq_rem
#print axioms PaperIV.GMZ
#print axioms PaperIV.GMZ_eval
#print axioms PaperIV.GMZ_coeff_zero
#print axioms PaperIV.GMZ_coeff_one
#print axioms PaperIV.CMZ_rem
#print axioms PaperIV.Cdq_isBigO
#print axioms PaperIV.CMZ_isBigO
