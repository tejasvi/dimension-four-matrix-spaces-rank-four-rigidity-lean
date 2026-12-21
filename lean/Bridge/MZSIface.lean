import PaperIV.Thm13Part2
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Bridge: [MZ26, Definition 4.3, Propositions 4.4 and 4.5] in the encoding of the Paper IV formalization

The differential Schur complement is computed with one formal parameter `t_i` per mode: with
`N(t) = M(p + t ⋆ x)` (`x_i ↦ p_i + t_i x_i`) and `A(t) = N(t)[f, g]`, invertible because `A(p)` is,
`[M/A]_p` is the coefficient of `t_1 ⋯ t_d` in `N − N[:, g] A⁻¹ N[f, :]` (`dschur`). Proposition 4.4 is `stmt_pr`;
Proposition 4.5 is `stmt_cr`, reduced to `stmt_domain`, `stmt_initial` and `stmt_rankU`.
-/

namespace MZSBridge

open MvPolynomial

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ}

/-- The exponent `(1, …, 1)`. -/
noncomputable def ones (d : ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

/-- The shift `x_i ↦ p_i + t_i x_i` into power series in `t = (t_1, …, t_d)` over `F[x]`. -/
noncomputable def tau (p : PaperIV.Var n → F) :
    MvPolynomial (PaperIV.Var n) F →ₐ[F] MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F) :=
  aeval fun v => MvPowerSeries.C (C (p v)) + MvPowerSeries.X v.1 * MvPowerSeries.C (X v)

/-- The Schur complement `N − N[:, g] A⁻¹ N[f, :]` of `A = N[f, g]` in `N = M(p + t ⋆ x)`. -/
noncomputable def schurT {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)) (p : PaperIV.Var n → F) {r : ℕ} (f : Fin r → a)
    (g : Fin r → b) : Matrix a b (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)) :=
  M.map (tau p) - (M.map (tau p)).submatrix id g * ((M.map (tau p)).submatrix f g)⁻¹ *
    (M.map (tau p)).submatrix f id

/-- The differential Schur complement `[M/A]_p`: the coefficient of `t_1 ⋯ t_d` in `schurT`. -/
noncomputable def dschur {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)) (p : PaperIV.Var n → F) {r : ℕ} (f : Fin r → a)
    (g : Fin r → b) : Matrix a b (MvPolynomial (PaperIV.Var n) F) :=
  (schurT M p f g).map (MvPowerSeries.coeff (ones d))

/-- Setting `t_i = 0` for `i ∈ U`: keep the coefficients of the monomials not involving `t_U`. -/
noncomputable def killT {σ R : Type} [Semiring R] (U : Finset σ) (φ : MvPowerSeries σ R) : MvPowerSeries σ R :=
  show (σ →₀ ℕ) → R from fun e => if ∀ i ∈ U, e i = 0 then MvPowerSeries.coeff e φ else 0

/-- **Proposition 4.4** (and `[M/A]_p` is an `𝓜_d`-matrix): `PR(M − [M/A]_p) ≤ 2^d r`. -/
def stmt_pr : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (a b : Type) [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)), PaperIV.IsMdMatrix M →
    ∀ (p : PaperIV.Var n → F) (r : ℕ) (f : Fin r → a) (g : Fin r → b),
      ((M.map (eval p)).submatrix f g).det ≠ 0 →
        PaperIV.IsMdMatrix (dschur M p f g) ∧ PaperIV.PR (M - dschur M p f g) ≤ 2 ^ d * r

/-- **Proposition 4.5**: `CR([M/A]_p) ≤ ∑_{S ⊆ [d]} (CR(M[p_S]) − r)`. -/
def stmt_cr : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (a b : Type) [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)), PaperIV.IsMdMatrix M →
    ∀ (p : PaperIV.Var n → F) (r : ℕ) (f : Fin r → a) (g : Fin r → b),
      ((M.map (eval p)).submatrix f g).det ≠ 0 →
        (PaperIV.CR (dschur M p f g) : ℝ) ≤
          ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, ((PaperIV.CR (PaperIV.pevalM S p M) : ℝ) - r)

/-- Multivariate power series in finitely many variables over a domain form a domain. -/
def stmt_domain : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (d : ℕ), IsDomain (MvPowerSeries (Fin d) R)

/-- For any matrix `g` of power series over a domain, the coefficient of `t_1 ⋯ t_d` has rank at most
`∑_{U ⊆ [d]} rank(g|_{t_U = 0})`. -/
def stmt_initial : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (d : ℕ) (a b : Type) [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] [IsDomain (MvPowerSeries (Fin d) R)] (g : Matrix a b (MvPowerSeries (Fin d) R)),
    ((g.map (MvPowerSeries.coeff (ones d))).map (algebraMap R (FractionRing R))).rank ≤
      ∑ U ∈ (Finset.univ : Finset (Fin d)).powerset,
        ((g.map (killT U)).map (algebraMap _ (FractionRing (MvPowerSeries (Fin d) R)))).rank

/-- Setting `t_U = 0` in the Schur complement gives the Schur complement for `M[p_U]`, of rank `CR(M[p_U]) − r`. -/
def stmt_rankU : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) (a b : Type) [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b] [IsDomain (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))]
    (M : Matrix a b (MvPolynomial (PaperIV.Var n) F)) (p : PaperIV.Var n → F) (r : ℕ) (f : Fin r → a)
    (g : Fin r → b), ((M.map (eval p)).submatrix f g).det ≠ 0 → ∀ U : Finset (Fin d),
      r ≤ PaperIV.CR (PaperIV.pevalM U p M) ∧
      (((schurT M p f g).map (killT U)).map (algebraMap (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))
        (FractionRing (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))))).rank =
        PaperIV.CR (PaperIV.pevalM U p M) - r

end MZSBridge
