import Bridge.MZSIface

/-!
# The rank of the coefficient of `t_1 ⋯ t_d` in a matrix of power series

`initial : stmt_initial`: for a matrix `g` over `T = R[[t_1, …, t_d]]` (`R` and `T` domains),
`rank g_{(1,…,1)} ≤ ∑_{U ⊆ [d]} rank g|_{t_U = 0}`, where `g_{(1,…,1)}` is the coefficient of `t_1 ⋯ t_d`.

By inclusion–exclusion, `∑_{U ⊆ [d]} (−1)^{|U|} g|_{t_U = 0}` keeps exactly the monomials `t^e` of `g` with
`e_i ≥ 1` for every `i` (`sum_killT`), so it equals `t_1 ⋯ t_d · h` with `h_e = g_{e + (1,…,1)}`; in particular
`h(0) = g_{(1,…,1)}`. Rank is subadditive and not increased by scalars, so
`rank(t_1 ⋯ t_d · h) ≤ ∑_U rank g|_{t_U = 0}`. A nonzero minor `det h(0)_{I,J}` of `h(0)` gives a nonzero minor of
`t_1 ⋯ t_d · h`: `det h_{I,J}` has constant coefficient `det h(0)_{I,J} ≠ 0`, and `T` is a domain.
-/

open scoped BigOperators Matrix
open MvPowerSeries

namespace MZSBridge

section Rank

variable {K : Type} [Field K] {a b : Type} [Fintype a] [Fintype b]

omit [Fintype a] in
/-- Subadditivity of rank. -/
lemma rank_add_le' (A B : Matrix a b K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rank_smul_le' [DecidableEq a] (c : K) (A : Matrix a b K) : (c • A).rank ≤ A.rank := by
  rw [Matrix.smul_eq_diagonal_mul]
  exact Matrix.rank_mul_le_right _ _

omit [Fintype a] in
lemma rank_sum_le' {ι : Type} (s : Finset ι) (A : ι → Matrix a b K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rank_add_le' _ _).trans (Nat.add_le_add_left ih _)

end Rank

section Series

variable {R : Type} [CommRing R] {d : ℕ}

/-- `down φ`, with coefficients `(down φ)_e = φ_{e + (1,…,1)}`. -/
noncomputable def down (φ : MvPowerSeries (Fin d) R) : MvPowerSeries (Fin d) R :=
  show (Fin d →₀ ℕ) → R from fun e => coeff (e + ones d) φ

lemma coeff_down (φ : MvPowerSeries (Fin d) R) (e : Fin d →₀ ℕ) :
    coeff e (down φ) = coeff (e + ones d) φ :=
  rfl

lemma coeff_killT (U : Finset (Fin d)) (φ : MvPowerSeries (Fin d) R) (e : Fin d →₀ ℕ) :
    coeff e (killT U φ) = if ∀ i ∈ U, e i = 0 then coeff e φ else 0 := by
  rw [coeff_apply]
  unfold killT
  by_cases h : ∀ i ∈ U, e i = 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

lemma ones_le_iff (e : Fin d →₀ ℕ) : ones d ≤ e ↔ ∀ i, e i ≠ 0 := by
  rw [Finsupp.le_def]
  refine forall_congr' fun i => ?_
  have : ones d i = 1 := rfl
  rw [this]
  exact Nat.one_le_iff_ne_zero

/-- Inclusion–exclusion: `∑_{U ⊆ [d]} (−1)^{|U|} φ|_{t_U = 0} = t_1 ⋯ t_d · down φ`. -/
lemma sum_killT (φ : MvPowerSeries (Fin d) R) :
    ∑ U ∈ (Finset.univ : Finset (Fin d)).powerset, (-1 : MvPowerSeries (Fin d) R) ^ U.card * killT U φ =
      monomial (ones d) 1 * down φ := by
  classical
  ext e
  rw [map_sum, coeff_monomial_mul]
  set Z := Finset.univ.filter fun i => e i = 0 with hZ
  have h1 : ∀ U ∈ (Finset.univ : Finset (Fin d)).powerset,
      coeff e ((-1 : MvPowerSeries (Fin d) R) ^ U.card * killT U φ) =
        if ∀ i ∈ U, e i = 0 then (-1 : R) ^ U.card * coeff e φ else 0 := by
    intro U _
    rw [show (-1 : MvPowerSeries (Fin d) R) ^ U.card = C ((-1 : R) ^ U.card) by
      rw [map_pow, map_neg, map_one], coeff_C_mul, coeff_killT, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have h2 : (Finset.univ : Finset (Fin d)).powerset.filter (fun U => ∀ i ∈ U, e i = 0) =
      Z.powerset := by
    ext U
    simp [hZ, Finset.subset_iff]
  have h3 : ∑ U ∈ Z.powerset, (-1 : R) ^ U.card = if Z = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card (x := Z))
    push_cast at this
    exact this
  rw [h2, ← Finset.sum_mul, h3, coeff_down]
  have h4 : Z = ∅ ↔ ones d ≤ e := by
    rw [ones_le_iff, hZ, Finset.filter_eq_empty_iff]
    simp
  by_cases h : ones d ≤ e
  · simp only [h4.mpr h, h, ite_true, one_mul, tsub_add_cancel_of_le h]
  · simp only [mt h4.mp h, h, ite_false, zero_mul]

/-- The matrix `t_1 ⋯ t_d · down g`. -/
noncomputable def gFull {a b : Type} (g : Matrix a b (MvPowerSeries (Fin d) R)) :
    Matrix a b (MvPowerSeries (Fin d) R) :=
  g.map fun φ => monomial (ones d) 1 * down φ

end Series

/-- **The rank inequality for the coefficient of `t_1 ⋯ t_d`.** -/
theorem initial : stmt_initial := by
  intro R _ _ d a b _ _ _ _ _ g
  -- `gFull g = ∑_U (−1)^{|U|} g|_{t_U = 0}`, so its rank is at most `∑_U rank g|_{t_U = 0}`
  have hsum : (gFull g).map (algebraMap _ (FractionRing (MvPowerSeries (Fin d) R))) =
      ∑ U ∈ (Finset.univ : Finset (Fin d)).powerset, ((-1 : FractionRing (MvPowerSeries (Fin d) R)) ^ U.card) •
        (g.map (killT U)).map (algebraMap _ (FractionRing (MvPowerSeries (Fin d) R))) := by
    refine Matrix.ext fun x y => ?_
    simp only [gFull, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← sum_killT, map_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [map_mul, map_pow, map_neg, map_one]
  have h1 : ((gFull g).map (algebraMap _ (FractionRing (MvPowerSeries (Fin d) R)))).rank ≤
      ∑ U ∈ (Finset.univ : Finset (Fin d)).powerset,
        ((g.map (killT U)).map (algebraMap _ (FractionRing (MvPowerSeries (Fin d) R)))).rank := by
    rw [hsum]
    exact (rank_sum_le' _ _).trans (Finset.sum_le_sum fun U _ => rank_smul_le' _ _)
  refine le_trans ?_ h1
  -- a nonzero minor of `g_{(1,…,1)}` gives a nonzero minor of `gFull g`
  obtain ⟨f, f', hff⟩ := PaperIV.exists_submatrix_det_ne_zero
    ((g.map (coeff (ones d))).map (algebraMap R (FractionRing R)))
  refine PaperIV.le_rank_of_submatrix_det_ne_zero _ f f' ?_
  have hR : ((g.map (coeff (ones d))).submatrix f f').det ≠ 0 := by
    intro h0
    apply hff
    change ((algebraMap R (FractionRing R)).mapMatrix ((g.map (coeff (ones d))).submatrix f f')).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hD : ((g.map down).submatrix f f').det ≠ 0 := by
    intro h0
    apply hR
    have h2 : constantCoeff ((g.map down).submatrix f f').det = 0 := by rw [h0, map_zero]
    rw [RingHom.map_det] at h2
    convert h2 using 2
    refine Matrix.ext fun x y => ?_
    change coeff (ones d) (g (f x) (f' y)) = constantCoeff (down (g (f x) (f' y)))
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_down, zero_add]
  have hT : ((gFull g).submatrix f f').det ≠ 0 := by
    have h2 : (gFull g).submatrix f f' = monomial (ones d) (1 : R) • (g.map down).submatrix f f' := by
      refine Matrix.ext fun x y => ?_
      simp only [gFull, Matrix.submatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h2, Matrix.det_smul]
    refine mul_ne_zero (pow_ne_zero _ fun h0 => ?_) hD
    have h3 := congrArg (coeff (ones d)) h0
    rw [coeff_monomial_same, map_zero] at h3
    exact one_ne_zero h3
  change (((algebraMap _ (FractionRing (MvPowerSeries (Fin d) R))).mapMatrix
    ((gFull g).submatrix f f')).det ≠ 0)
  rw [← RingHom.map_det]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hT

end MZSBridge
