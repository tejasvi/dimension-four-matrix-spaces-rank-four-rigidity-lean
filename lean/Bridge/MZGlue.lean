import Bridge.MZIface

/-!
# [MZ26, Lemma 5.2] from the multiplicity Schwartz–Zippel lemma

`MZ_Lemma52_of`: the two ingredients `stmt_dkss` and `stmt_order` imply the named hypothesis
`PaperIV.MZ_Lemma52`.

Let `r = CR(M)` and let `N` be an `r × r` submatrix of `M` with `det N ≠ 0`. Splitting the variables into
those of mode `j` and the others identifies `F[x]` with `R'[y]`, where `y = x_j` and `R' = F[x_i : i ≠ j]`
is a domain (`splitJ`, `phi`). Under this identification the image `f` of `det N` is nonzero and
homogeneous of degree `r` in `y`, the shift `x_j ↦ x_j + p_j` becomes `y ↦ y + p_j`, and the degree in
`x_j` of a monomial becomes its degree in `y`. Hence `stmt_order` gives
`ord f(y + p_j) ≥ r − CR(N[p_j])`, and `stmt_dkss` bounds the sum of these orders over `p_j ∈ F^{n_j}`
by `r q^{n_j − 1}`. Summing over `p ∈ Ω` and using `CR(N[p_j]) ≤ CR(M[p_j])` gives the lemma.
-/

open scoped BigOperators Matrix
open MvPolynomial PaperIV

namespace MZBridge

section Glue

variable {d : ℕ} {n : Fin d → ℕ}

/-- The variables not in mode `j`. -/
abbrev Rest (n : Fin d → ℕ) (j : Fin d) := {v : Var n // v.1 ≠ j}

/-- `Var n ≃ Fin (n j) ⊕ Rest n j`: the variables of mode `j` and the others. -/
def splitJ (j : Fin d) : Var n ≃ Fin (n j) ⊕ Rest n j where
  toFun v := if h : v.1 = j then Sum.inl (Fin.cast (congrArg n h) v.2) else Sum.inr ⟨v, h⟩
  invFun := Sum.elim (fun k => ⟨j, k⟩) Subtype.val
  left_inv := by
    rintro ⟨i, k⟩
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  right_inv := by
    rintro (k | ⟨⟨i, k⟩, h⟩)
    · simp
    · simp [h]

/-- `Ω ≃ F^{n_j} × F^{Rest n j}`. -/
def splitPt {F : Type} (j : Fin d) : (Var n → F) ≃ (Fin (n j) → F) × (Rest n j → F) :=
  ((splitJ j).arrowCongr (Equiv.refl F)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

lemma splitPt_fst {F : Type} (j : Fin d) (p : Var n → F) : (splitPt j p).1 = fun k => p ⟨j, k⟩ :=
  rfl

/-- The sum over `Ω` of a function of `p_j`. -/
lemma sum_comp_modeJ {F : Type} [Fintype F] (j : Fin d) (G : (Fin (n j) → F) → ℕ) :
    ∑ p : Var n → F, G (fun k => p ⟨j, k⟩) = Fintype.card (Rest n j → F) * ∑ p', G p' := by
  calc ∑ p : Var n → F, G (fun k => p ⟨j, k⟩)
      = ∑ x : (Fin (n j) → F) × (Rest n j → F), G x.1 :=
        Fintype.sum_equiv (splitPt j) _ _ fun p => rfl
    _ = Fintype.card (Rest n j → F) * ∑ p', G p' := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]

lemma card_Omega {F : Type} [Fintype F] (j : Fin d) :
    Fintype.card (Var n → F) = Fintype.card (Rest n j → F) * Fintype.card F ^ n j := by
  rw [Fintype.card_congr (splitPt j), Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    mul_comm]

variable {F : Type} [Field F]

/-- `F[x] ≃ R'[y]`: the variables of mode `j` become the variables `y`, the others go into the
coefficient ring `R' = F[x_i : i ≠ j]`. -/
noncomputable def phi (j : Fin d) :
    MvPolynomial (Var n) F ≃ₐ[F] MvPolynomial (Fin (n j)) (MvPolynomial (Rest n j) F) :=
  (renameEquiv F (splitJ j)).trans (sumAlgEquiv F (Fin (n j)) (Rest n j))

lemma phi_C (j : Fin d) (c : F) : phi (n := n) j (C c) = C (C c) := by
  simp [phi]

lemma phi_X_j (j : Fin d) (k : Fin (n j)) :
    phi (F := F) j (X (⟨j, k⟩ : Var n)) = X k := by
  simp [phi, splitJ]

lemma phi_X_ne (j : Fin d) (v : Var n) (h : v.1 ≠ j) : phi (F := F) j (X v) = C (X ⟨v, h⟩) := by
  simp [phi, splitJ, h]

/-- `phi` sends a monomial to a polynomial homogeneous in `y` of degree its degree in `x_j`. -/
lemma isHomogeneous_phi_monomial (j : Fin d) (s : Var n →₀ ℕ) (c : F) :
    (phi j (monomial s c)).IsHomogeneous (Finsupp.weight (modeWt j) s) := by
  have hX : ∀ v : Var n, (phi (F := F) j (X v)).IsHomogeneous (modeWt j v) := by
    rintro ⟨i, k⟩
    by_cases h : i = j
    · subst h
      rw [phi_X_j]
      simpa [modeWt] using isHomogeneous_X (MvPolynomial (Rest n i) F) k
    · rw [phi_X_ne j _ h]
      simpa [modeWt, h] using
        isHomogeneous_C (Fin (n j)) (X (⟨⟨i, k⟩, h⟩ : Rest n j) : MvPolynomial (Rest n j) F)
  rw [monomial_eq, map_mul, phi_C, Finsupp.prod, map_prod]
  have hp := IsHomogeneous.prod s.support (fun v => phi (F := F) j (X v ^ s v))
    (fun v => modeWt j v * s v) (fun v _ => by rw [map_pow]; exact (hX v).pow (s v))
  have h := (isHomogeneous_C (Fin (n j)) (C c : MvPolynomial (Rest n j) F)).mul hp
  convert h using 1
  rw [zero_add, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_eq_mul, mul_comm]

/-- A polynomial homogeneous of degree `r` in `x_j` becomes homogeneous of degree `r` in `y`. -/
lemma isHomogeneous_phi (j : Fin d) {P : MvPolynomial (Var n) F} {r : ℕ}
    (hP : IsWeightedHomogeneous (modeWt j) P r) : (phi j P).IsHomogeneous r := by
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  have h := isHomogeneous_phi_monomial j s (P.coeff s)
  rwa [hP (mem_support_iff.mp hs)] at h

/-- If every monomial of `Q` has degree at least `k` in `x_j`, every monomial of `phi Q` has degree at
least `k` in `y`. -/
lemma le_degree_of_mem_support_phi (j : Fin d) {Q : MvPolynomial (Var n) F} {k : ℕ}
    (hQ : ∀ s ∈ Q.support, k ≤ Finsupp.weight (modeWt j) s) {t : Fin (n j) →₀ ℕ}
    (ht : t ∈ (phi j Q).support) : k ≤ t.sum fun _ e => e := by
  rw [Q.as_sum, map_sum, mem_support_iff, coeff_sum] at ht
  obtain ⟨s, hs, hst⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have h1 := isHomogeneous_phi_monomial j s (Q.coeff s) hst
  have h2 := hQ s hs
  rw [← h1] at h2
  simpa [Finsupp.weight_apply] using h2

/-- `phi` turns the shift of the variables of mode `j` into the shift of `y`. -/
lemma phi_shiftJ (j : Fin d) (p : Var n → F) (P : MvPolynomial (Var n) F) :
    phi j (shiftJ j p P) = shift (fun k => p ⟨j, k⟩) (phi j P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftJ, shift, phi_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f v hf =>
    simp only [map_mul, hf]
    congr 1
    obtain ⟨i, k⟩ := v
    by_cases h : i = j
    · subst h
      simp [shiftJ, shift, phi_X_j, phi_C]
    · simp [shiftJ, shift, phi_X_ne j ⟨i, k⟩ h, h]

lemma shift_injective {m : ℕ} {R : Type} [CommRing R] [Algebra F R] (p : Fin m → F) :
    Function.Injective (shift (R := R) p) := by
  have h : (shift (R := R) (-p)).comp (shift p) = AlgHom.id R _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [shift]
  refine Function.LeftInverse.injective (g := shift (R := R) (-p)) fun f => ?_
  have := AlgHom.congr_fun h f
  rwa [AlgHom.comp_apply, AlgHom.id_apply] at this

lemma le_ord {σ R : Type} [CommSemiring R] {f : MvPolynomial σ R} (hf : f ≠ 0) {k : ℕ}
    (h : ∀ t ∈ f.support, k ≤ t.sum fun _ e => e) : k ≤ ord f := by
  obtain ⟨t, ht⟩ := exists_coeff_ne_zero hf
  refine le_csInf ⟨_, t, mem_support_iff.mpr ht, rfl⟩ ?_
  rintro b ⟨t', ht', rfl⟩
  exact h t' ht'

/-- The determinant of a matrix whose entries are `w`-homogeneous of degree `1`. -/
lemma det_isWeightedHomogeneous' {r : ℕ} (w : Var n → ℕ)
    (N : Matrix (Fin r) (Fin r) (MvPolynomial (Var n) F))
    (hN : ∀ x y, IsWeightedHomogeneous w (N x y) 1) : IsWeightedHomogeneous w N.det r := by
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod : IsWeightedHomogeneous w (∏ x, N (σ x) x) r := by
    have := IsWeightedHomogeneous.prod Finset.univ (fun x => N (σ x) x) (fun _ => 1)
      (fun x _ => hN (σ x) x)
    simpa using this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hprod
  · rw [h, Units.neg_smul, one_smul]; exact hprod.neg

/-- The commutative rank of a submatrix is at most that of the matrix. -/
lemma CR_submatrix_le {a b : Type} [Fintype b] {r : ℕ} (A : Matrix a b (MvPolynomial (Var n) F))
    (f : Fin r → a) (g : Fin r → b) : CR (A.submatrix f g) ≤ CR A := by
  obtain ⟨f', g', h⟩ := exists_submatrix_det_ne_zero
    ((A.submatrix f g).map (algebraMap (MvPolynomial (Var n) F) (FractionRing (MvPolynomial (Var n) F))))
  exact le_rank_of_submatrix_det_ne_zero _ (f ∘ f') (g ∘ g') h

/-- The counting core of [MZ26, Lemma 5.2] for an `r × r` matrix `N` with `det N ≠ 0`:
`q · r · |Ω| ≤ r · |Ω| + q · ∑_p CR(N[p_j])`. -/
theorem sum_CR_square [Fintype F] (hd : stmt_dkss) (ho : stmt_order) (T : Finset (Fin d))
    (j : Fin d) (hj : j ∈ T) {r : ℕ} (N : Matrix (Fin r) (Fin r) (MvPolynomial (Var n) F))
    (hN : ∀ x y, IsMultilinOn T (N x y)) (hdet : N.det ≠ 0) :
    r * Fintype.card (Var n → F) * Fintype.card F ≤
      r * Fintype.card (Var n → F) + Fintype.card F * ∑ p : Var n → F, CR (pevalM {j} p N) := by
  set f := phi j N.det with hf
  have hf0 : f ≠ 0 := (map_ne_zero_iff _ (phi j).injective).mpr hdet
  have hhom : f.IsHomogeneous r :=
    isHomogeneous_phi j (det_isWeightedHomogeneous' _ N fun x y => by simpa [hj] using hN x y j)
  have hD := hd F (MvPolynomial (Rest n j) F) (n j) f hf0
  rw [hhom.totalDegree hf0] at hD
  -- the pointwise bound `r ≤ ord f(y + p_j) + CR(N[p_j])`
  have hpt : ∀ p : Var n → F, r ≤ ord (shift (fun k => p ⟨j, k⟩) f) + CR (pevalM {j} p N) := by
    intro p
    have h1 : shift (fun k => p ⟨j, k⟩) f = phi j (shiftJ j p N.det) := (phi_shiftJ j p N.det).symm
    have hne : shift (fun k => p ⟨j, k⟩) f ≠ 0 :=
      (map_ne_zero_iff _ (shift_injective (R := MvPolynomial (Rest n j) F) _)).mpr hf0
    have h2 : r - CR (pevalM {j} p N) ≤ ord (shift (fun k => p ⟨j, k⟩) f) := by
      refine le_ord hne fun t ht => ?_
      rw [h1] at ht
      exact le_degree_of_mem_support_phi j (ho F d n T j r N p hj hN) ht
    omega
  have hsum : r * Fintype.card (Var n → F) ≤ ∑ p : Var n → F, ord (shift (fun k => p ⟨j, k⟩) f) +
      ∑ p : Var n → F, CR (pevalM {j} p N) := by
    rw [← Finset.sum_add_distrib]
    calc r * Fintype.card (Var n → F) = ∑ _p : Var n → F, r := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun p _ => hpt p
  have h3 : (∑ p : Var n → F, ord (shift (fun k => p ⟨j, k⟩) f)) * Fintype.card F ≤
      r * Fintype.card (Var n → F) := by
    rw [sum_comp_modeJ j (fun p' => ord (shift p' f)), card_Omega j, mul_assoc]
    calc Fintype.card (Rest n j → F) * ((∑ p', ord (shift p' f)) * Fintype.card F)
        ≤ Fintype.card (Rest n j → F) * (r * Fintype.card F ^ n j) := Nat.mul_le_mul_left _ hD
      _ = r * (Fintype.card (Rest n j → F) * Fintype.card F ^ n j) := by ring
  calc r * Fintype.card (Var n → F) * Fintype.card F
      ≤ (∑ p : Var n → F, ord (shift (fun k => p ⟨j, k⟩) f) +
          ∑ p : Var n → F, CR (pevalM {j} p N)) * Fintype.card F := Nat.mul_le_mul_right _ hsum
    _ = (∑ p : Var n → F, ord (shift (fun k => p ⟨j, k⟩) f)) * Fintype.card F +
          Fintype.card F * ∑ p : Var n → F, CR (pevalM {j} p N) := by ring
    _ ≤ _ := Nat.add_le_add_right h3 _

end Glue

/-- **[MZ26, Lemma 5.2]** from the multiplicity Schwartz–Zippel lemma (`stmt_dkss`) and the order bound
for `det N(x_j + p_j)` (`stmt_order`). -/
theorem MZ_Lemma52_of (hd : stmt_dkss) (ho : stmt_order) (F : Type) [Field F] [Fintype F]
    [DecidableEq F] {d : ℕ} (n : Fin d → ℕ) (a b : Type) [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] : PaperIV.MZ_Lemma52 F n a b := by
  intro T j M hj hM
  obtain ⟨f, g, hfg⟩ := exists_submatrix_det_ne_zero
    (M.map (algebraMap (MvPolynomial (Var n) F) (FractionRing (MvPolynomial (Var n) F))))
  have hdet : (M.submatrix f g).det ≠ 0 := by
    intro h0
    apply hfg
    change ((algebraMap (MvPolynomial (Var n) F) (FractionRing (MvPolynomial (Var n) F))).mapMatrix
      (M.submatrix f g)).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hc := sum_CR_square hd ho T j hj (M.submatrix f g) (fun x y => hM _ _) hdet
  change CR M * _ * _ ≤ CR M * _ + _ at hc
  have hS : ∑ p : Var n → F, CR (pevalM {j} p (M.submatrix f g)) ≤
      ∑ p : Var n → F, CR (pevalM {j} p M) :=
    Finset.sum_le_sum fun p _ => CR_submatrix_le (pevalM {j} p M) f g
  have hc' : CR M * Fintype.card (Var n → F) * Fintype.card F ≤
      CR M * Fintype.card (Var n → F) + Fintype.card F * ∑ p : Var n → F, CR (pevalM {j} p M) :=
    hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hS) _)
  have hR := (Nat.cast_le (α := ℝ)).mpr hc'
  push_cast at hR
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have h2 : (CR M : ℝ) * Fintype.card (Var n → F) - ∑ p : Var n → F, (CR (pevalM {j} p M) : ℝ) ≤
      (CR M : ℝ) * Fintype.card (Var n → F) / Fintype.card F := by
    rw [le_div_iff₀ hq]
    linarith
  have h3 : (1 - 1 / (Fintype.card F : ℝ)) * CR M * Fintype.card (Var n → F) =
      (CR M : ℝ) * Fintype.card (Var n → F) - (CR M : ℝ) * Fintype.card (Var n → F) / Fintype.card F := by
    ring
  rw [h3]
  linarith

end MZBridge
