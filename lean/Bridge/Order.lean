import Bridge.MZIface
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.Polynomial.Div

/-!
# Bridge: the order bound in the proof of [MZ26, Lemma 5.2]

Let `N` be an `r × r` matrix whose entries are multilinear in the modes `T ∋ j`, let `N₀ = N[p_j]` and
`c = CR(N₀)`.

* Each entry `f` is linear in the variables of mode `j`, so `f(x_j + p_j) = f + f[p_j]` (`shiftJ_eq`): a monomial
  of mode-`j` degree `1` is `x_v` times a monomial free of mode `j`.
* The scaling `σ : x_{j,k} ↦ t x_{j,k}` from `F[x]` into `F(x)[t]` sends a polynomial homogeneous of mode-`j` degree
  `i` to `t^i` times itself (`sigma_homog`); the `t^i`-coefficient of `σ g` is the mode-`j` degree-`i` component of
  `g` (`coeff_sigma`).
* `σ(det N(x_j + p_j)) = det(N₀ + t N)`, and over a field `t^{r − rank A}` divides `det(A + t B)`
  (`X_pow_dvd_det`): elimination by transvections gives `P A Q = diag(D)` with `det P = det Q = 1` and exactly
  `r − rank A` zero entries of `D`, and the corresponding rows of `P (A + t B) Q` are divisible by `t`.

Hence every monomial of `det N(x_j + p_j)` has mode-`j` degree at least `r − c` (`order`).
-/

namespace MZBridge

open MvPolynomial PaperIV

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ}

/-! ### The shift of a form linear in one mode -/

/-- A monomial of mode-`j` degree `1` is `x_{v₀}` times a monomial free of mode `j`. -/
theorem exists_split {j : Fin d} {s : Var n →₀ ℕ} (hs : Finsupp.weight (modeWt j) s = 1) :
    ∃ v₀ : Var n, v₀.1 = j ∧ s = Finsupp.single v₀ 1 + s.erase v₀ ∧ ∀ v ∈ (s.erase v₀).support, v.1 ≠ j := by
  classical
  rw [sum_modeWt] at hs
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun v : Var n => s v * modeWt j v) (by rw [hs]; exact one_ne_zero)
  have hj : v₀.1 = j := by
    by_contra h
    exact hv₀ (by simp [modeWt, h])
  have hw : modeWt j v₀ = 1 := by simp [modeWt, hj]
  have hsplit : s v₀ * modeWt j v₀ + ∑ v ∈ Finset.univ.erase v₀, s v * modeWt j v = 1 := by
    exact (Finset.add_sum_erase Finset.univ (fun v => s v * modeWt j v) (Finset.mem_univ v₀)).trans hs
  have hne : s v₀ ≠ 0 := fun h => hv₀ (by simp [h])
  rw [hw, mul_one] at hsplit
  have h1 : s v₀ = 1 := by omega
  have hrest : ∑ v ∈ Finset.univ.erase v₀, s v * modeWt j v = 0 := by omega
  refine ⟨v₀, hj, ?_, fun v hv hvj => ?_⟩
  · have h := Finsupp.single_add_erase v₀ s
    rw [h1] at h
    exact h.symm
  · rw [Finsupp.support_erase, Finset.mem_erase] at hv
    have h0 := (Finset.sum_eq_zero_iff.mp hrest) v (Finset.mem_erase.mpr ⟨hv.1, Finset.mem_univ v⟩)
    have hwv : modeWt j v = 1 := by simp [modeWt, hvj]
    rw [hwv, mul_one] at h0
    exact (Finsupp.mem_support_iff.mp hv.2) h0

/-- A substitution fixing the variables of a monomial fixes the monomial. -/
theorem aeval_monomial_fix {g : Var n → MvPolynomial (Var n) F} {s : Var n →₀ ℕ}
    (hg : ∀ v ∈ s.support, g v = X v) (a : F) : aeval g (monomial s a) = monomial s a := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  exact Finsupp.prod_congr fun v hv => by rw [hg v hv]

theorem shiftJ_monomial (j : Fin d) (p : Var n → F) {s : Var n →₀ ℕ} (hs : Finsupp.weight (modeWt j) s = 1)
    (a : F) : shiftJ j p (monomial s a) = monomial s a + evalS {j} p (monomial s a) := by
  obtain ⟨v₀, hv₀, hs', hfree⟩ := exists_split hs
  have h1 : shiftJ j p (monomial (s.erase v₀) a) = monomial (s.erase v₀) a := by
    unfold shiftJ
    exact aeval_monomial_fix (fun v hv => by simp [hfree v hv]) a
  have h2 : evalS {j} p (monomial (s.erase v₀) a) = monomial (s.erase v₀) a := by
    unfold evalS
    exact aeval_monomial_fix (fun v hv => by simp [hfree v hv]) a
  have h3 : shiftJ j p (X v₀) = X v₀ + C (p v₀) := by simp [shiftJ, hv₀]
  have h4 : evalS {j} p (X v₀) = C (p v₀) := by simp [evalS, hv₀]
  rw [hs', monomial_single_add, pow_one, map_mul, map_mul, h1, h2, h3, h4]
  ring

/-- **A form of mode-`j` degree `1` satisfies `f(x_j + p_j) = f + f[p_j]`.** -/
theorem shiftJ_eq (j : Fin d) (p : Var n → F) {f : MvPolynomial (Var n) F}
    (hf : IsWeightedHomogeneous (modeWt j) f 1) : shiftJ j p f = f + evalS {j} p f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s hs => shiftJ_monomial j p (hf (mem_support_iff.mp hs)) _

/-! ### Scaling one mode -/

/-- The scaling `x_{j,k} ↦ t x_{j,k}` of the variables of mode `j`, from `F[x]` into `F(x)[t]`. -/
noncomputable def sigma (j : Fin d) :
    MvPolynomial (Var n) F →+* Polynomial (FractionRing (MvPolynomial (Var n) F)) :=
  eval₂Hom (Polynomial.C.comp ((algebraMap (MvPolynomial (Var n) F) _).comp C))
    fun v => Polynomial.C (algebraMap (MvPolynomial (Var n) F) _ (X v)) * Polynomial.X ^ modeWt j v

theorem sigma_monomial (j : Fin d) (s : Var n →₀ ℕ) (a : F) :
    sigma j (monomial s a) = Polynomial.C (algebraMap _ (FractionRing (MvPolynomial (Var n) F)) (monomial s a)) *
      Polynomial.X ^ Finsupp.weight (modeWt j) s := by
  rw [sigma, coe_eval₂Hom, eval₂_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, RingHom.comp_apply, map_mul, map_prod, map_pow, mul_pow, ← pow_mul,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  have hsum : ∑ v ∈ s.support, modeWt j v * s v = ∑ v ∈ s.support, s v * modeWt j v :=
    Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [hsum]
  ring

/-- **`σ g = t^i g` for `g` homogeneous of mode-`j` degree `i`.** -/
theorem sigma_homog (j : Fin d) {g : MvPolynomial (Var n) F} {i : ℕ}
    (hg : IsWeightedHomogeneous (modeWt j) g i) :
    sigma j g = Polynomial.C (algebraMap _ (FractionRing (MvPolynomial (Var n) F)) g) * Polynomial.X ^ i := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [sigma_monomial, hg (mem_support_iff.mp hs)]

/-- **The `t^i`-coefficient of `σ g` is the mode-`j` degree-`i` component of `g`.** -/
theorem coeff_sigma (j : Fin d) (g : MvPolynomial (Var n) F) (i : ℕ) :
    (sigma j g).coeff i =
      algebraMap _ (FractionRing (MvPolynomial (Var n) F)) (weightedHomogeneousComponent (modeWt j) i g) := by
  classical
  conv_lhs => rw [g.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, weightedHomogeneousComponent_apply, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sigma_monomial, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-! ### Divisibility of `det(A + t B)` -/

/-- **`t^{r − rank A}` divides `det(A + t B)`** for `r × r` matrices `A`, `B` over a field. -/
theorem X_pow_dvd_det {K : Type} [Field K] {r : ℕ} (A B : Matrix (Fin r) (Fin r) K) :
    (Polynomial.X : Polynomial K) ^ (r - A.rank) ∣
      (A.map Polynomial.C + (Polynomial.X : Polynomial K) • B.map Polynomial.C).det := by
  classical
  obtain ⟨L, L', D, hD⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal A
  have hP : (L.map Matrix.TransvectionStruct.toMatrix).prod.det = 1 := Matrix.TransvectionStruct.det_toMatrix_prod L
  have hQ : (L'.map Matrix.TransvectionStruct.toMatrix).prod.det = 1 :=
    Matrix.TransvectionStruct.det_toMatrix_prod L'
  have hrank : A.rank = (Finset.univ.filter fun i => D i ≠ 0).card := by
    rw [← Fintype.card_subtype, ← Matrix.rank_diagonal, ← hD,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by rw [hQ]; exact isUnit_one),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (by rw [hP]; exact isUnit_one)]
  have hcard : (Finset.univ.filter fun i => D i = 0).card + (Finset.univ.filter fun i => ¬ D i = 0).card = r := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  set P := (L.map Matrix.TransvectionStruct.toMatrix).prod
  set Q := (L'.map Matrix.TransvectionStruct.toMatrix).prod
  let d' : Fin r → Polynomial K := fun i => if D i = 0 then Polynomial.X else 1
  let Mt : Matrix (Fin r) (Fin r) (Polynomial K) := Matrix.of fun x y =>
    if D x = 0 then Polynomial.C ((P * B * Q) x y)
    else Polynomial.C (Matrix.diagonal D x y) + Polynomial.X * Polynomial.C ((P * B * Q) x y)
  have hfac : P.map Polynomial.C * (A.map Polynomial.C + (Polynomial.X : Polynomial K) • B.map Polynomial.C) *
      Q.map Polynomial.C = Matrix.diagonal d' * Mt := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, hD]
    ext x y
    rw [Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, smul_eq_mul]
    simp only [d', Mt, Matrix.of_apply]
    by_cases hx : D x = 0
    · have h0 : Matrix.diagonal D x y = 0 := by
        by_cases hxy : x = y
        · subst hxy
          rw [Matrix.diagonal_apply_eq, hx]
        · exact Matrix.diagonal_apply_ne _ hxy
      simp only [hx, ↓reduceIte, h0, map_zero, zero_add]
    · simp only [hx, ↓reduceIte, one_mul]
  have hPC : (P.map Polynomial.C).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hP, map_one]
  have hQC : (Q.map Polynomial.C).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hQ, map_one]
  have hdet := congrArg Matrix.det hfac
  rw [Matrix.det_mul, Matrix.det_mul, hPC, hQC, one_mul, mul_one, Matrix.det_mul, Matrix.det_diagonal] at hdet
  have hprod : ∏ i, d' i = Polynomial.X ^ (Finset.univ.filter fun i => D i = 0).card := by
    simp only [d']
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hprod] at hdet
  have hk : r - A.rank = (Finset.univ.filter fun i => D i = 0).card := by
    simp only [ne_eq] at hrank
    rw [hrank]
    omega
  rw [hk, hdet]
  exact dvd_mul_right _ _

/-! ### The order bound -/

/-- **[MZ26, proof of Lemma 5.2]**: every monomial of `det N(x_j + p_j)` has mode-`j` degree at least
`r − CR(N[p_j])`. -/
theorem order : stmt_order := by
  intro F _ d n T j r N p hj hN s hs
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hentry : ∀ x y, sigma j (shiftJ j p (N x y)) =
      Polynomial.C (algebraMap _ (FractionRing (MvPolynomial (Var n) F)) (evalS {j} p (N x y))) +
        Polynomial.X * Polynomial.C (algebraMap _ (FractionRing (MvPolynomial (Var n) F)) (N x y)) := by
    intro x y
    have h1 : IsWeightedHomogeneous (modeWt j) (N x y) 1 := by simpa [hj] using hN x y j
    have h0 : IsWeightedHomogeneous (modeWt j) (evalS {j} p (N x y)) 0 := by
      simpa using isMultilinOn_evalS (hN x y) {j} p j
    rw [shiftJ_eq j p h1, map_add, sigma_homog j h1, sigma_homog j h0]
    ring
  have hg : sigma j (shiftJ j p N.det) =
      (((pevalM {j} p N).map (algebraMap _ (FractionRing (MvPolynomial (Var n) F)))).map Polynomial.C +
        (Polynomial.X : Polynomial (FractionRing (MvPolynomial (Var n) F))) •
          (N.map (algebraMap _ (FractionRing (MvPolynomial (Var n) F)))).map Polynomial.C).det := by
    rw [show sigma j (shiftJ j p N.det) = (N.map fun f => sigma j (shiftJ j p f)).det from
      RingHom.map_det ((sigma j).comp (shiftJ j p).toRingHom) N]
    congr 1
    refine Matrix.ext fun x y => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact hentry x y
  have hdvd := X_pow_dvd_det ((pevalM {j} p N).map (algebraMap _ (FractionRing (MvPolynomial (Var n) F))))
    (N.map (algebraMap _ (FractionRing (MvPolynomial (Var n) F))))
  have hcoeff : (sigma j (shiftJ j p N.det)).coeff (Finsupp.weight (modeWt j) s) = 0 := by
    rw [hg]
    exact Polynomial.X_pow_dvd_iff.mp hdvd _ hlt
  rw [coeff_sigma] at hcoeff
  have hw := (map_eq_zero_iff _ (IsFractionRing.injective _ (FractionRing (MvPolynomial (Var n) F)))).mp hcoeff
  have h := congrArg (fun q : MvPolynomial (Var n) F => q.coeff s) hw
  simp [coeff_weightedHomogeneousComponent] at h
  exact (mem_support_iff.mp hs) h

end MZBridge
