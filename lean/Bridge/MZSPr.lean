import Bridge.MZSPrAux

/-!
# Proposition 4.4 of [MZ26]

With `N = M(p + t ⋆ x)`, `A = N[f, g]`, `U = N[:, g] A⁻¹` and `V = N[f, :]`, all entries of `N`, `U`, `V` and of
the Schur complement `N − U V` are balanced. Hence the coefficient `[M/A]_p` of `t_1 ⋯ t_d` in `N − U V` is an
`𝓜_d`-matrix, and since the coefficient of `t_1 ⋯ t_d` in `N` is `M`,
`M − [M/A]_p = [t_1 ⋯ t_d] U V = ∑_{k < r} ∑_{S ⊆ [d]} [t^{1_S}] U_{:,k} · [t^{1_{[d] \ S}}] V_{k,:}`,
a sum of `2^d r` outer products of an `S`-multilinear column and a `([d] \ S)`-multilinear row.
-/

namespace MZSBridge

open MvPolynomial Finset

/-- **Proposition 4.4**: `[M/A]_p` is an `𝓜_d`-matrix and `PR(M − [M/A]_p) ≤ 2^d r`. -/
theorem pr : stmt_pr := by
  intro F _ d n a b _ _ _ _ M hM p r f g _
  have hN : ∀ x y, Bal (M.map (tau p) x y) := fun x y => bal_tau p _
  have hU : ∀ x k, Bal (((M.map (tau p)).submatrix id g * ((M.map (tau p)).submatrix f g)⁻¹) x k) :=
    bal_matMul (fun x j => hN x (g j)) (bal_inv fun i j => hN (f i) (g j))
  have hV : ∀ k y, Bal ((M.map (tau p)).submatrix f id k y) := fun k y => hN (f k) y
  have hD : ∀ x y, dschur M p f g x y = M x y - MvPowerSeries.coeff (ones d)
      (((M.map (tau p)).submatrix id g * ((M.map (tau p)).submatrix f g)⁻¹ * (M.map (tau p)).submatrix f id) x y) := by
    intro x y
    rw [dschur, Matrix.map_apply, schurT, Matrix.sub_apply, map_sub, Matrix.map_apply, coeff_ones_tau p (hM x y)]
  refine ⟨fun x y => ?_, ?_⟩
  · have hb : Bal (schurT M p f g x y) := by
      rw [schurT, Matrix.sub_apply, sub_eq_add_neg]
      exact bal_add (hN x y) (bal_neg (bal_matMul hU hV x y))
    have h := isMultilinOn_coeff hb univ
    rw [← ones_eq_ind] at h
    exact h
  · let u : Fin r × Finset (Fin d) → a → MvPolynomial (PaperIV.Var n) F := fun t x =>
      MvPowerSeries.coeff (ind t.2) (((M.map (tau p)).submatrix id g * ((M.map (tau p)).submatrix f g)⁻¹) x t.1)
    let v : Fin r × Finset (Fin d) → b → MvPolynomial (PaperIV.Var n) F := fun t y =>
      MvPowerSeries.coeff (ind (univ \ t.2)) ((M.map (tau p)).submatrix f id t.1 y)
    have hdec : PaperIV.IsPRDecomp (M - dschur M p f g) (fun t => t.2) u v := by
      refine ⟨fun t x => isMultilinOn_coeff (hU x t.1) t.2, fun t y => isMultilinOn_coeff (hV t.1 y) _, ?_⟩
      refine Matrix.ext fun x y => ?_
      rw [Matrix.sub_apply, hD, sub_sub_cancel, Matrix.mul_apply, map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPowerSeries.coeff_mul, sum_antidiagonal_ones]
      rfl
    have hc := PaperIV.hasPRDecomp_of_isPRDecomp hdec
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_fin] at hc
    exact (PaperIV.PR_le hc).trans_eq (mul_comm _ _)

end MZSBridge
