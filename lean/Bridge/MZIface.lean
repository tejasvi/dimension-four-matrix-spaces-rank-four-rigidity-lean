import PaperIV.Thm13Part2

/-!
# Bridge: [MZ26, Lemma 5.2] in the encoding of the Paper IV formalization

The Paper IV formalization takes [MZ26, Lemma 5.2] as the named hypothesis `PaperIV.MZ_Lemma52`. Its proof in
[MZ26] has two ingredients, stated here: the multiplicity Schwartz–Zippel lemma of [DKSS13] (`stmt_dkss`), and the
bound "every monomial of `det N(x_j + p_j)` has degree at least `r − CR(N[p_j])` in the variables of mode `j`"
(`stmt_order`).
-/

namespace MZBridge

open MvPolynomial

/-- The least total degree of a monomial of `f` (`0` for `f = 0`). -/
noncomputable def ord {σ R : Type} [CommSemiring R] (f : MvPolynomial σ R) : ℕ :=
  sInf ((fun s : σ →₀ ℕ => s.sum fun _ e => e) '' (f.support : Set (σ →₀ ℕ)))

/-- The shift `f(y) ↦ f(y + p)` by a point `p ∈ F^m`, for an `F`-algebra `R`. -/
noncomputable def shift {m : ℕ} {F R : Type} [Field F] [CommRing R] [Algebra F R] (p : Fin m → F) :
    MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R :=
  aeval fun i => X i + C (algebraMap F R (p i))

/-- The multiplicity Schwartz–Zippel lemma [DKSS13] (with `S = F`), over a domain `R ⊇ F`:
`∑_{p ∈ F^m} mult(f, p) ≤ deg(f) · q^{m−1}`, stated as `(∑_p mult(f, p)) · q ≤ deg(f) · q^m`. -/
def stmt_dkss : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (R : Type) [CommRing R] [IsDomain R] [Algebra F R] (m : ℕ)
    (f : MvPolynomial (Fin m) R), f ≠ 0 →
      (∑ p : Fin m → F, ord (shift p f)) * Fintype.card F ≤ f.totalDegree * Fintype.card F ^ m

/-- The shift `x_j ↦ x_j + p_j` of the variables of mode `j`. -/
noncomputable def shiftJ {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ} (j : Fin d) (p : PaperIV.Var n → F) :
    MvPolynomial (PaperIV.Var n) F →ₐ[F] MvPolynomial (PaperIV.Var n) F :=
  aeval fun v => if v.1 = j then X v + C (p v) else X v

/-- For an `r × r` matrix `N` multilinear in the modes `T ∋ j`, every monomial of `det N(x_j + p_j)` has degree at
least `r − CR(N[p_j])` in the variables of mode `j`. -/
def stmt_order : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (T : Finset (Fin d)) (j : Fin d) (r : ℕ)
    (N : Matrix (Fin r) (Fin r) (MvPolynomial (PaperIV.Var n) F)) (p : PaperIV.Var n → F),
    j ∈ T → (∀ x y, PaperIV.IsMultilinOn T (N x y)) →
      ∀ s ∈ (shiftJ j p N.det).support,
        r - PaperIV.CR (PaperIV.pevalM {j} p N) ≤ Finsupp.weight (PaperIV.modeWt j) s

end MZBridge
