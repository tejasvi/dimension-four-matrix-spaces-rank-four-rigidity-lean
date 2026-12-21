import Bridge.MZSIface

/-!
# Bridge: the ranks of the specializations `t_U = 0` of the Schur complement ([MZ26, Proposition 4.5])

Let `N(t) = M(p + t ⋆ x)` over `T = F[x][[t_1, …, t_d]]`, `A(t) = N(t)[f, g]` with `det A(p) ≠ 0`, and
`S(t) = N − N[:, g] A⁻¹ N[f, :]` (`schurT`).

* Over a field, the Schur complement of an invertible `r × r` block `A = N[f, g]` has rank `rank N − r`
  (`rank_schur`): it is `N` minus a matrix of rank `≤ r`, and a nonzero minor of it, bordered by `A`, is a nonzero
  `(r + k)`-minor of `N` (`det_fromBlocks₁₁`).
* `det A(t)` has constant coefficient `det A(p) ≠ 0`, so it is a unit of `T` (`isUnit_det_tau`); ring maps commute
  with the Schur complement (`map_schurM`).
* Setting `t_U = 0` is a ring map (`killHom`) with `killT U ∘ tau p = tau p ∘ evalS U p` (`kill_tau`), so
  `S(t)|_{t_U = 0}` is the Schur complement for `M[p_U]` (`killT_schurT`).
* `tau p` is injective (`tau_injective`: it takes values in polynomials in `t`, and `t = 1` followed by
  `x ↦ x − p` inverts it), so `rank_{Frac T} M₀(p + t ⋆ x) = CR(M₀)` (`rank_tau`).
-/

namespace MZSBridge

open MvPolynomial

/-! ### The Schur complement over a field -/

/-- The Schur complement `N − N[:, g] A⁻¹ N[f, :]` of `A = N[f, g]`. -/
noncomputable def schurM {R a b : Type} [CommRing R] (N : Matrix a b R) {r : ℕ} (f : Fin r → a) (g : Fin r → b) :
    Matrix a b R :=
  N - N.submatrix id g * (N.submatrix f g)⁻¹ * N.submatrix f id

theorem rank_add_le_sum {K m m' : Type} [Field K] [Fintype m] [Fintype m'] (A B : Matrix m m' K) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have h : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := LinearMap.ext fun v => Matrix.add_mulVec A B v
  rw [h]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- **Rank of a Schur complement**: `rank (N − N[:, g] A⁻¹ N[f, :]) + r = rank N` for `A = N[f, g]` invertible. -/
theorem rank_schur {K a b : Type} [Field K] [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : Matrix a b K) {r : ℕ} (f : Fin r → a) (g : Fin r → b) (hA : (N.submatrix f g).det ≠ 0) :
    (schurM N f g).rank + r = N.rank := by
  apply le_antisymm
  · obtain ⟨ρ, γ, hργ⟩ := PaperIV.exists_submatrix_det_ne_zero (schurM N f g)
    let _ := (N.submatrix f g).invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hA)
    have hsub : (schurM N f g).submatrix ρ γ =
        N.submatrix ρ γ - N.submatrix ρ g * (N.submatrix f g)⁻¹ * N.submatrix f γ := by
      ext i j
      rfl
    have hblk : N.submatrix (Sum.elim f ρ) (Sum.elim g γ) =
        Matrix.fromBlocks (N.submatrix f g) (N.submatrix f γ) (N.submatrix ρ g) (N.submatrix ρ γ) := by
      ext (i | i) (j | j) <;> rfl
    have hdet : (N.submatrix (Sum.elim f ρ) (Sum.elim g γ)).det ≠ 0 := by
      rw [hblk, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, ← hsub]
      exact mul_ne_zero hA hργ
    have h1 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    have h2 := Matrix.rank_submatrix_le N (Sum.elim f ρ) (Sum.elim g γ)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
    omega
  · have hN : N = schurM N f g + N.submatrix id g * (N.submatrix f g)⁻¹ * N.submatrix f id :=
      (sub_add_cancel _ _).symm
    have h3 := Matrix.rank_mul_le_left (N.submatrix id g * (N.submatrix f g)⁻¹) (N.submatrix f id)
    have h4 := Matrix.rank_le_card_width (N.submatrix id g * (N.submatrix f g)⁻¹)
    rw [Fintype.card_fin] at h4
    calc N.rank = _ := congrArg Matrix.rank hN
      _ ≤ _ := rank_add_le_sum _ _
      _ ≤ (schurM N f g).rank + r := by omega

/-- Ring maps commute with inverses of matrices with unit determinant. -/
theorem map_inv_of_isUnit {R S ι : Type} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι] (κ : R →+* S)
    (A : Matrix ι ι R) (h : IsUnit A.det) : A⁻¹.map κ = (A.map κ)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A h, Matrix.map_one _ (map_zero κ) (map_one κ)]

/-- Ring maps commute with Schur complements of blocks with unit determinant. -/
theorem map_schurM {R S a b : Type} [CommRing R] [CommRing S] (κ : R →+* S) (N : Matrix a b R) {r : ℕ}
    (f : Fin r → a) (g : Fin r → b) (h : IsUnit (N.submatrix f g).det) :
    (schurM N f g).map κ = schurM (N.map κ) f g := by
  unfold schurM
  rw [Matrix.map_sub κ (map_sub κ), Matrix.map_mul, Matrix.map_mul, map_inv_of_isUnit κ _ h]
  rfl

/-! ### Setting `t_U = 0` -/

section Kill

variable {σ R : Type} [CommRing R]

theorem coeff_killT_def (U : Finset σ) (φ : MvPowerSeries σ R) (e : σ →₀ ℕ) :
    MvPowerSeries.coeff e (killT U φ) = if ∀ i ∈ U, e i = 0 then MvPowerSeries.coeff e φ else 0 := rfl

theorem killT_C (U : Finset σ) (c : R) : killT U (MvPowerSeries.C c) = MvPowerSeries.C c := by
  classical
  ext e
  rw [coeff_killT_def, MvPowerSeries.coeff_C]
  by_cases he : e = 0
  · subst he
    simp
  · simp [he]

theorem killT_X [DecidableEq σ] (U : Finset σ) (i : σ) :
    killT U (MvPowerSeries.X i : MvPowerSeries σ R) = if i ∈ U then 0 else MvPowerSeries.X i := by
  ext e
  rw [coeff_killT_def, MvPowerSeries.coeff_X]
  by_cases hi : i ∈ U
  · rw [ite_eq_left hi]
    by_cases he : e = Finsupp.single i 1
    · subst he
      have : ¬ ∀ j ∈ U, (Finsupp.single i 1 : σ →₀ ℕ) j = 0 := fun h => by simpa using h i hi
      simp [this]
    · simp [he]
  · rw [ite_eq_right hi, MvPowerSeries.coeff_X]
    by_cases he : e = Finsupp.single i 1
    · subst he
      have : ∀ j ∈ U, (Finsupp.single i 1 : σ →₀ ℕ) j = 0 := fun j hj =>
        Finsupp.single_eq_of_ne (fun h => hi (h ▸ hj))
      rw [ite_eq_left this]
    · simp [he]

/-- Setting `t_i = 0` for `i ∈ U` is a ring map. -/
noncomputable def killHom (U : Finset σ) : MvPowerSeries σ R →+* MvPowerSeries σ R where
  toFun := killT U
  map_one' := by
    classical
    ext e
    rw [coeff_killT_def, MvPowerSeries.coeff_one]
    by_cases he : e = 0
    · subst he
      simp
    · simp [he]
  map_mul' φ ψ := by
    classical
    ext e
    rw [coeff_killT_def, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    by_cases hU : ∀ i ∈ U, e i = 0
    · rw [ite_eq_left hU]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_antidiagonal] at hq
      have h1 : ∀ i ∈ U, q.1 i = 0 := fun i hi => by
        have := hU i hi
        rw [← hq, Finsupp.add_apply] at this
        omega
      have h2 : ∀ i ∈ U, q.2 i = 0 := fun i hi => by
        have := hU i hi
        rw [← hq, Finsupp.add_apply] at this
        omega
      rw [coeff_killT_def, coeff_killT_def, ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right hU]
      refine (Finset.sum_eq_zero fun q hq => ?_).symm
      rw [Finset.mem_antidiagonal] at hq
      rw [coeff_killT_def, coeff_killT_def]
      by_cases h1 : ∀ i ∈ U, q.1 i = 0
      · by_cases h2 : ∀ i ∈ U, q.2 i = 0
        · exact absurd (fun i hi => by rw [← hq, Finsupp.add_apply, h1 i hi, h2 i hi]) hU
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  map_zero' := by
    ext e
    rw [coeff_killT_def]
    simp
  map_add' φ ψ := by
    ext e
    rw [coeff_killT_def, map_add, map_add, coeff_killT_def, coeff_killT_def]
    split_ifs <;> simp

theorem killT_add (U : Finset σ) (φ ψ : MvPowerSeries σ R) : killT U (φ + ψ) = killT U φ + killT U ψ :=
  map_add (killHom U) φ ψ

theorem killT_mul (U : Finset σ) (φ ψ : MvPowerSeries σ R) : killT U (φ * ψ) = killT U φ * killT U ψ :=
  map_mul (killHom U) φ ψ

end Kill

/-! ### The shift `x ↦ p + t ⋆ x` -/

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ}

/-- **`(x ↦ p + t ⋆ x)` followed by `t_U = 0` is `x_U ↦ p_U` followed by `x ↦ p + t ⋆ x`.** -/
theorem kill_tau (U : Finset (Fin d)) (p : PaperIV.Var n → F) (h : MvPolynomial (PaperIV.Var n) F) :
    killT U (tau p h) = tau p (PaperIV.evalS U p h) := by
  have : (killHom U).comp (tau (d := d) p).toRingHom = (tau p).toRingHom.comp (PaperIV.evalS U p).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
    · show killT U (tau p (C c)) = tau p (PaperIV.evalS U p (C c))
      simp only [tau, PaperIV.evalS, aeval_C, MvPowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
      exact killT_C U _
    · show killT U (tau p (X v)) = tau p (PaperIV.evalS U p (X v))
      simp only [tau, PaperIV.evalS, aeval_X]
      rw [killT_add, killT_mul, killT_C, killT_C, killT_X]
      by_cases hv : v.1 ∈ U
      · simp [hv, MvPowerSeries.algebraMap_apply]
      · simp [hv]
  exact RingHom.congr_fun this h

theorem constantCoeff_tau (p : PaperIV.Var n → F) (h : MvPolynomial (PaperIV.Var n) F) :
    MvPowerSeries.constantCoeff (tau (d := d) p h) = C (eval p h) := by
  have : MvPowerSeries.constantCoeff.comp (tau (d := d) p).toRingHom = C.comp (eval p) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
    · simp [tau, MvPowerSeries.algebraMap_apply]
    · simp [tau]
  exact RingHom.congr_fun this h

/-- `det A(t)` is a unit of `T` when `det A(p) ≠ 0`. -/
theorem isUnit_det_tau {a b : Type} (p : PaperIV.Var n → F) (M₀ : Matrix a b (MvPolynomial (PaperIV.Var n) F))
    {r : ℕ} (f : Fin r → a) (g : Fin r → b) (h : ((M₀.map (eval p)).submatrix f g).det ≠ 0) :
    IsUnit ((M₀.map (tau (d := d) p)).submatrix f g).det := by
  have e1 : ((M₀.map (tau (d := d) p)).submatrix f g).det = tau (d := d) p (M₀.submatrix f g).det :=
    (RingHom.map_det (tau (d := d) p).toRingHom (M₀.submatrix f g)).symm
  have e2 : eval p (M₀.submatrix f g).det = ((M₀.map (eval p)).submatrix f g).det :=
    RingHom.map_det (eval p) (M₀.submatrix f g)
  rw [e1, MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_tau, e2]
  exact (isUnit_iff_ne_zero.mpr h).map C

/-- `tau p` with values in polynomials in `t`. -/
noncomputable def tauP (p : PaperIV.Var n → F) :
    MvPolynomial (PaperIV.Var n) F →+* MvPolynomial (Fin d) (MvPolynomial (PaperIV.Var n) F) :=
  eval₂Hom (C.comp C) fun v => C (C (p v)) + X v.1 * C (X v)

theorem tau_eq_coe (p : PaperIV.Var n → F) (h : MvPolynomial (PaperIV.Var n) F) :
    tau (d := d) p h = ((tauP p h : MvPolynomial (Fin d) (MvPolynomial (PaperIV.Var n) F)) :
      MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)) := by
  have : (tau (d := d) p).toRingHom = coeToMvPowerSeries.ringHom.comp (tauP p) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
    · simp [tau, tauP, MvPowerSeries.algebraMap_apply, coeToMvPowerSeries.ringHom_apply]
    · simp [tau, tauP, coeToMvPowerSeries.ringHom_apply]
  exact RingHom.congr_fun this h

theorem tauP_injective (p : PaperIV.Var n → F) : Function.Injective (tauP (d := d) p) := by
  let L : MvPolynomial (Fin d) (MvPolynomial (PaperIV.Var n) F) →+* MvPolynomial (PaperIV.Var n) F :=
    (aeval fun v => (X v - C (p v) : MvPolynomial (PaperIV.Var n) F)).toRingHom.comp (eval fun _ => 1)
  have hL : L.comp (tauP p) = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
    · simp [L, tauP]
    · simp [L, tauP]
  exact Function.LeftInverse.injective (g := L) fun h => RingHom.congr_fun hL h

/-- **`x ↦ p + t ⋆ x` is injective.** -/
theorem tau_injective (p : PaperIV.Var n → F) : Function.Injective (tau (d := d) p) := fun h₁ h₂ e =>
  tauP_injective p (MvPolynomial.coe_injective _ _ (by rwa [tau_eq_coe, tau_eq_coe] at e))

/-- **`rank_{Frac T} M₀(p + t ⋆ x) = CR(M₀)`.** -/
theorem rank_tau {a b : Type} [Fintype a] [Fintype b]
    [IsDomain (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))] (p : PaperIV.Var n → F)
    (M₀ : Matrix a b (MvPolynomial (PaperIV.Var n) F)) :
    ((M₀.map (tau (d := d) p)).map (algebraMap _ (FractionRing (MvPowerSeries (Fin d)
      (MvPolynomial (PaperIV.Var n) F))))).rank = PaperIV.CR M₀ := by
  let φ := (algebraMap (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))
    (FractionRing (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)))).comp (tau (d := d) p).toRingHom
  have hφ : Function.Injective φ := (IsFractionRing.injective _ _).comp (tau_injective p)
  have hψ : (M₀.map (tau (d := d) p)).map (algebraMap _ (FractionRing (MvPowerSeries (Fin d)
      (MvPolynomial (PaperIV.Var n) F)))) =
      (M₀.map (algebraMap _ (FractionRing (MvPolynomial (PaperIV.Var n) F)))).map (IsFractionRing.lift hφ) := by
    rw [Matrix.map_map, Matrix.map_map]
    congr 1
    funext x
    simp [φ, IsFractionRing.lift_algebraMap]
  rw [hψ, PaperIV.rank_map_ringHom]
  rfl

/-! ### The specializations of the Schur complement -/

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- **The Schur complement for `M₀` has rank `CR(M₀) − r`, and `r ≤ CR(M₀)`.** -/
theorem rank_schurT [IsDomain (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))]
    (M₀ : Matrix a b (MvPolynomial (PaperIV.Var n) F)) (p : PaperIV.Var n → F) {r : ℕ} (f : Fin r → a)
    (g : Fin r → b) (h : ((M₀.map (eval p)).submatrix f g).det ≠ 0) :
    r ≤ PaperIV.CR M₀ ∧ ((schurT M₀ p f g).map (algebraMap (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))
      (FractionRing (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))))).rank = PaperIV.CR M₀ - r := by
  have hu := isUnit_det_tau (d := d) p M₀ f g h
  have hS := map_schurM (algebraMap (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))
    (FractionRing (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)))) _ f g hu
  have hA : (((M₀.map (tau (d := d) p)).map (algebraMap _ (FractionRing (MvPowerSeries (Fin d)
      (MvPolynomial (PaperIV.Var n) F))))).submatrix f g).det ≠ 0 := by
    have e : (((M₀.map (tau (d := d) p)).map (algebraMap _ (FractionRing (MvPowerSeries (Fin d)
        (MvPolynomial (PaperIV.Var n) F))))).submatrix f g).det =
        algebraMap _ (FractionRing (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)))
          ((M₀.map (tau (d := d) p)).submatrix f g).det :=
      (RingHom.map_det (algebraMap _ (FractionRing (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))))
        ((M₀.map (tau (d := d) p)).submatrix f g)).symm
    rw [e]
    exact (hu.map _).ne_zero
  have hrk := rank_schur _ f g hA
  rw [rank_tau] at hrk
  change r ≤ PaperIV.CR M₀ ∧ ((schurM (M₀.map (tau (d := d) p)) f g).map _).rank = _
  rw [hS]
  constructor <;> omega

/-- **Setting `t_U = 0` in the Schur complement for `M` gives the Schur complement for `M[p_U]`.** -/
theorem killT_schurT (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)) (p : PaperIV.Var n → F) {r : ℕ}
    (f : Fin r → a) (g : Fin r → b) (h : ((M.map (eval p)).submatrix f g).det ≠ 0) (U : Finset (Fin d)) :
    (schurT M p f g).map (killT U) = schurT (PaperIV.pevalM U p M) p f g := by
  have hu := isUnit_det_tau (d := d) p M f g h
  change (schurM (M.map (tau (d := d) p)) f g).map (killHom U) =
    schurM ((PaperIV.pevalM U p M).map (tau (d := d) p)) f g
  rw [map_schurM _ _ f g hu]
  congr 1
  exact Matrix.ext fun x y => kill_tau U p (M x y)

/-- **[MZ26, Proposition 4.5], ranks of the specializations** (`stmt_rankU`). -/
theorem rankU : stmt_rankU := by
  intro F _ d n a b _ _ _ _ _ M p r f g h U
  have h₀ : (((PaperIV.pevalM U p M).map (eval p)).submatrix f g).det ≠ 0 := by
    have e : (PaperIV.pevalM U p M).map (eval p) = M.map (eval p) :=
      Matrix.ext fun x y => PaperIV.eval_evalS U p (M x y)
    rwa [e]
  rw [killT_schurT M p f g h U]
  exact rank_schurT (PaperIV.pevalM U p M) p f g h₀

end MZSBridge
