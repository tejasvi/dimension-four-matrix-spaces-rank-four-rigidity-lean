import Bridge.MZIface
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# The multiplicity Schwartz–Zippel lemma [DKSS13]

Let `F` be a finite field with `q` elements and `R ⊇ F` a domain. For a nonzero `f ∈ R[y_0, …, y_{m-1}]` the
multiplicities `mult(f, p) = ord f(y + p)` at the points `p ∈ F^m` satisfy `∑_p mult(f, p) ≤ deg(f) · q^{m−1}`.

The proof is by induction on `m`, splitting off the variable `y_0`, and for fixed `m` by strong induction on
`deg f`.
* If `y_0 − s` divides `f` for some `s ∈ F`, write `f = (y_0 − s) g`. Then
  `mult(f, p) ≤ [p_0 = s] + mult(g, p)`, the indicators sum to `q^m`, and `deg g = deg f − 1`.
* Otherwise every specialisation `f(s, −)` is nonzero of degree at most `deg f`, and
  `mult(f, (s, p')) ≤ mult(f(s, −), p')`; summing the induction hypothesis over `s ∈ F` gives the bound.
-/

namespace MZBridge

open MvPolynomial

section Ord

variable {σ R : Type} [CommRing R]

theorem ord_le_of_mem {f : MvPolynomial σ R} {μ : σ →₀ ℕ} (h : μ ∈ f.support) :
    ord f ≤ μ.sum fun _ e => e :=
  Nat.sInf_le ⟨μ, h, rfl⟩

theorem exists_ord {f : MvPolynomial σ R} (hf : f ≠ 0) :
    ∃ μ ∈ f.support, (μ.sum fun _ e => e) = ord f := by
  obtain ⟨μ, hμ⟩ : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h => hf (support_eq_empty.mp h)
  have hne : ((fun s : σ →₀ ℕ => s.sum fun _ e => e) '' (f.support : Set (σ →₀ ℕ))).Nonempty :=
    ⟨_, μ, hμ, rfl⟩
  obtain ⟨ν, hν, he⟩ := Nat.sInf_mem hne
  exact ⟨ν, hν, he⟩

theorem ord_zero : ord (0 : MvPolynomial σ R) = 0 := by
  unfold ord
  rw [support_zero, Finset.coe_empty, Set.image_empty, Nat.sInf_empty]

theorem deg_add_single (μ : σ →₀ ℕ) (i : σ) :
    ((μ + Finsupp.single i 1).sum fun _ e => e) = (μ.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

/-- Multiplying by a variable raises the order by at most one. -/
theorem ord_X_mul_le {f : MvPolynomial σ R} (hf : f ≠ 0) (i : σ) : ord (X i * f) ≤ ord f + 1 := by
  obtain ⟨μ, hμ, he⟩ := exists_ord hf
  have hmem : μ + Finsupp.single i 1 ∈ (X i * f).support := by
    rw [mem_support_iff, mul_comm, coeff_mul_X]
    exact mem_support_iff.mp hμ
  have h := ord_le_of_mem hmem
  rw [deg_add_single, he] at h
  exact h

/-- Over a domain, multiplying by `X i + c` with `c ≠ 0` does not raise the order. -/
theorem ord_lin_mul_le [IsDomain R] {f : MvPolynomial σ R} (hf : f ≠ 0) (i : σ) {c : R} (hc : c ≠ 0) :
    ord ((X i + C c) * f) ≤ ord f := by
  classical
  obtain ⟨μ, hμ, he⟩ := exists_ord hf
  have h0 : (X i * f).coeff μ = 0 := by
    rw [coeff_X_mul']
    by_cases hi : i ∈ μ.support
    · rw [ite_eq_left hi]
      by_contra hne
      have h1 := ord_le_of_mem (mem_support_iff.mpr hne)
      have hle : Finsupp.single i 1 ≤ μ := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      have h2 := deg_add_single (μ - Finsupp.single i 1) i
      rw [tsub_add_cancel_of_le hle] at h2
      omega
    · exact ite_eq_right hi
  have hmem : μ ∈ ((X i + C c) * f).support := by
    rw [mem_support_iff, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0, zero_add, coeff_C_mul]
    exact mul_ne_zero hc (mem_support_iff.mp hμ)
  exact (ord_le_of_mem hmem).trans_eq he

theorem ord_fin_zero (g : MvPolynomial (Fin 0) R) : ord g = 0 := by
  by_cases hg : g = 0
  · rw [hg, ord_zero]
  · obtain ⟨μ, _, he⟩ := exists_ord hg
    rw [← he, show μ = 0 from Finsupp.ext fun i => i.elim0, Finsupp.sum_zero_index]

theorem deg_cons_zero {n : ℕ} (μ : Fin n →₀ ℕ) :
    ((Finsupp.cons 0 μ).sum fun _ e => e) = μ.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
  simp only [Finsupp.cons_zero, Finsupp.cons_succ, zero_add]

/-- Setting `y_0 = 0` does not lower the order (when the result is nonzero). -/
theorem ord_le_eval_zero {m : ℕ} (h : MvPolynomial (Fin (m + 1)) R)
    (hne : Polynomial.eval 0 (finSuccEquiv R m h) ≠ 0) :
    ord h ≤ ord (Polynomial.eval 0 (finSuccEquiv R m h)) := by
  obtain ⟨μ, hμ, he⟩ := exists_ord hne
  have hmem : Finsupp.cons 0 μ ∈ h.support := by
    rw [mem_support_iff, ← finSuccEquiv_coeff_coeff, Polynomial.coeff_zero_eq_eval_zero]
    exact mem_support_iff.mp hμ
  exact (ord_le_of_mem hmem).trans_eq ((deg_cons_zero μ).trans he)

/-- The specialisation `y_0 = c` does not raise the total degree. -/
theorem totalDegree_eval_le {m : ℕ} (f : MvPolynomial (Fin (m + 1)) R) (c : R) :
    (Polynomial.eval (C c) (finSuccEquiv R m f)).totalDegree ≤ f.totalDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_pow, totalDegree_C, add_zero]
  by_cases hi : (finSuccEquiv R m f).coeff i = 0
  · rw [hi, totalDegree_zero]
    exact Nat.zero_le _
  · exact le_trans (Nat.le_add_right _ _) (totalDegree_coeff_finSuccEquiv_add_le f i hi)

/-- If `f(c, −) = 0` then `y_0 − c` divides `f`. -/
theorem exists_factor {m : ℕ} (f : MvPolynomial (Fin (m + 1)) R) (c : R)
    (hc : Polynomial.eval (C c) (finSuccEquiv R m f) = 0) : ∃ g, f = (X 0 - C c) * g := by
  have h1 := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hc
  refine ⟨(finSuccEquiv R m).symm (finSuccEquiv R m f /ₘ (Polynomial.X - Polynomial.C (C c))), ?_⟩
  have h2 : (finSuccEquiv R m).symm (Polynomial.X - Polynomial.C (C c)) = X 0 - C c := by
    rw [AlgEquiv.symm_apply_eq, map_sub, finSuccEquiv_X_zero]
    congr 1
    simp [finSuccEquiv_apply]
  rw [← h2, ← map_mul, h1, AlgEquiv.symm_apply_apply]

theorem lin_mem_support [Nontrivial R] {m : ℕ} (c : R) :
    Finsupp.single (0 : Fin (m + 1)) 1 ∈ (X 0 - C c : MvPolynomial (Fin (m + 1)) R).support := by
  rw [mem_support_iff, coeff_sub, coeff_X, coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero),
    sub_zero]
  simp

theorem totalDegree_lin_mul [IsDomain R] {m : ℕ} (c : R) {g : MvPolynomial (Fin (m + 1)) R} (hg : g ≠ 0) :
    g.totalDegree + 1 ≤ ((X 0 - C c) * g).totalDegree := by
  have hmem := lin_mem_support (m := m) c
  have hL : (X 0 - C c : MvPolynomial (Fin (m + 1)) R) ≠ 0 := by
    intro h
    rw [h, support_zero] at hmem
    exact Finset.notMem_empty _ hmem
  rw [totalDegree_mul_of_isDomain hL hg]
  have := le_totalDegree hmem
  rw [Finsupp.sum_single_index rfl] at this
  omega

end Ord

section Shift

variable {F R : Type} [Field F] [CommRing R] [Algebra F R]

theorem shift_X {m : ℕ} (p : Fin m → F) (i : Fin m) :
    shift (R := R) p (X i) = X i + C (algebraMap F R (p i)) := by
  simp only [shift, aeval_X]

theorem shift_C {m : ℕ} (p : Fin m → F) (r : R) : shift p (C r) = C r := by
  simp only [shift, aeval_C, algebraMap_eq]

theorem shift_neg_shift {m : ℕ} (p : Fin m → F) (g : MvPolynomial (Fin m) R) :
    shift (-p) (shift p g) = g := by
  have H : (shift (R := R) (-p)).comp (shift p) = AlgHom.id R _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, shift_X, map_add, shift_C, AlgHom.id_apply, Pi.neg_apply, map_neg,
      neg_add_cancel_right]
  exact AlgHom.congr_fun H g

theorem shift_ne_zero {m : ℕ} (p : Fin m → F) {g : MvPolynomial (Fin m) R} (hg : g ≠ 0) :
    shift p g ≠ 0 := by
  intro h
  apply hg
  rw [← shift_neg_shift p g, h, map_zero]

theorem shift_lin {m : ℕ} (p : Fin (m + 1) → F) (s : F) :
    shift p (X 0 - C (algebraMap F R s)) = X 0 + C (algebraMap F R (p 0) - algebraMap F R s) := by
  rw [map_sub, shift_X, shift_C, C_sub, add_sub_assoc]

theorem eval_shift_X {m : ℕ} (s : F) (p' : Fin m → F) (i : Fin (m + 1)) :
    Polynomial.eval 0 (finSuccEquiv R m (shift (Fin.cons s p') (X i))) =
      shift p' (Polynomial.eval (C (algebraMap F R s)) (finSuccEquiv R m (X i))) := by
  induction i using Fin.cases with
  | zero => simp [shift_X, finSuccEquiv_apply]
  | succ j => simp [shift_X, finSuccEquiv_apply]

/-- Shifting by `(s, p')` and then setting `y_0 = 0` is specialising `y_0 = s` and then shifting by `p'`. -/
theorem eval_shift {m : ℕ} (s : F) (p' : Fin m → F) (g : MvPolynomial (Fin (m + 1)) R) :
    Polynomial.eval 0 (finSuccEquiv R m (shift (Fin.cons s p') g)) =
      shift p' (Polynomial.eval (C (algebraMap F R s)) (finSuccEquiv R m g)) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add g₁ g₂ h₁ h₂ => simp only [map_add, Polynomial.eval_add, h₁, h₂]
  | mul_X g i hg => simp only [map_mul, Polynomial.eval_mul, hg, eval_shift_X]

/-- Over a domain, the linear factor `y_0 − s` contributes `[p_0 = s]` to the multiplicity at `p`. -/
theorem ord_shift_lin_mul [IsDomain R] [DecidableEq F] {m : ℕ} (p : Fin (m + 1) → F) (s : F)
    {g : MvPolynomial (Fin (m + 1)) R} (hg : g ≠ 0) :
    ord (shift p ((X 0 - C (algebraMap F R s)) * g)) ≤ (if p 0 = s then 1 else 0) + ord (shift p g) := by
  have hne := shift_ne_zero p hg
  rw [map_mul, shift_lin]
  by_cases hp : p 0 = s
  · rw [ite_eq_left hp, hp, sub_self, C_0, add_zero]
    have := ord_X_mul_le hne 0
    omega
  · rw [ite_eq_right hp, zero_add]
    exact ord_lin_mul_le hne 0 (sub_ne_zero.mpr ((algebraMap F R).injective.ne hp))

end Shift

theorem sum_split {F : Type} [Fintype F] (m : ℕ) (φ : (Fin (m + 1) → F) → ℕ) :
    ∑ p, φ p = ∑ s, ∑ p' : Fin m → F, φ (Fin.cons s p') := by
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ => F) (fun x => φ (Fin.cons x.1 x.2)) φ
    fun _ => rfl).symm.trans ?_
  exact Fintype.sum_prod_type' (fun s (p' : Fin m → F) => φ (Fin.cons s p'))

theorem sum_ite_cons {F : Type} [Fintype F] [DecidableEq F] (m : ℕ) (s : F) :
    ∑ p : Fin (m + 1) → F, (if p 0 = s then 1 else 0) = Fintype.card F ^ m := by
  rw [sum_split]
  simp only [Fin.cons_zero]
  rw [Finset.sum_eq_single s (fun t _ ht => by simp [ht]) (fun h => absurd (Finset.mem_univ s) h)]
  simp

/-- The multiplicity Schwartz–Zippel lemma [DKSS13]. -/
theorem dkss : stmt_dkss := by
  intro F _ _ R _ _ _ m
  classical
  induction m with
  | zero =>
    intro f _
    simp only [ord_fin_zero, Finset.sum_const_zero, zero_mul, Nat.zero_le]
  | succ m ih =>
    have key : ∀ d (f : MvPolynomial (Fin (m + 1)) R), f.totalDegree = d → f ≠ 0 →
        (∑ p : Fin (m + 1) → F, ord (shift p f)) * Fintype.card F ≤ d * Fintype.card F ^ (m + 1) := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ihd =>
      intro f hd hf
      by_cases hdiv : ∃ s : F, Polynomial.eval (C (algebraMap F R s)) (finSuccEquiv R m f) = 0
      · obtain ⟨s, hs⟩ := hdiv
        obtain ⟨g, rfl⟩ := exists_factor f _ hs
        have hg : g ≠ 0 := right_ne_zero_of_mul hf
        have hdeg := totalDegree_lin_mul (m := m) (algebraMap F R s) hg
        have IH := ihd _ (by omega) g rfl hg
        have h1 : ∑ p : Fin (m + 1) → F, ord (shift p ((X 0 - C (algebraMap F R s)) * g)) ≤
            Fintype.card F ^ m + ∑ p : Fin (m + 1) → F, ord (shift p g) := by
          rw [← sum_ite_cons m s, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun p _ => ord_shift_lin_mul p s hg
        calc _ ≤ (Fintype.card F ^ m + ∑ p : Fin (m + 1) → F, ord (shift p g)) * Fintype.card F :=
              Nat.mul_le_mul_right _ h1
          _ = Fintype.card F ^ (m + 1) + (∑ p : Fin (m + 1) → F, ord (shift p g)) * Fintype.card F := by
              ring
          _ ≤ Fintype.card F ^ (m + 1) + g.totalDegree * Fintype.card F ^ (m + 1) :=
              Nat.add_le_add_left IH _
          _ = (g.totalDegree + 1) * Fintype.card F ^ (m + 1) := by ring
          _ ≤ d * Fintype.card F ^ (m + 1) := Nat.mul_le_mul_right _ (by omega)
      · have hs : ∀ s : F, Polynomial.eval (C (algebraMap F R s)) (finSuccEquiv R m f) ≠ 0 :=
          fun s h => hdiv ⟨s, h⟩
        have h1 : ∑ p : Fin (m + 1) → F, ord (shift p f) ≤ ∑ s : F, ∑ p' : Fin m → F,
            ord (shift p' (Polynomial.eval (C (algebraMap F R s)) (finSuccEquiv R m f))) := by
          rw [sum_split]
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun p' _ => ?_
          have hne := shift_ne_zero p' (hs s)
          rw [← eval_shift] at hne ⊢
          exact ord_le_eval_zero _ hne
        have h2 : ∀ s : F, (∑ p' : Fin m → F,
            ord (shift p' (Polynomial.eval (C (algebraMap F R s)) (finSuccEquiv R m f)))) * Fintype.card F ≤
              d * Fintype.card F ^ m := fun s =>
          (ih _ (hs s)).trans (Nat.mul_le_mul_right _ ((totalDegree_eval_le f _).trans hd.le))
        calc _ ≤ (∑ s : F, ∑ p' : Fin m → F,
              ord (shift p' (Polynomial.eval (C (algebraMap F R s)) (finSuccEquiv R m f))))
                * Fintype.card F := Nat.mul_le_mul_right _ h1
          _ = ∑ s : F, (∑ p' : Fin m → F,
              ord (shift p' (Polynomial.eval (C (algebraMap F R s)) (finSuccEquiv R m f))))
                * Fintype.card F := Finset.sum_mul _ _ _
          _ ≤ ∑ _s : F, d * Fintype.card F ^ m := Finset.sum_le_sum fun s _ => h2 s
          _ = d * Fintype.card F ^ (m + 1) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
              ring
    intro f hf
    exact key _ f rfl hf

end MZBridge
