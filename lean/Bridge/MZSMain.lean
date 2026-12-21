import Bridge.MZSPr
import Bridge.MZSInit
import Bridge.MZSRank
import Bridge.MZSDomain

/-!
# Bridge: `PaperIV.MZ_Schur` from Propositions 4.4 and 4.5
-/

namespace MZSBridge

/-- **Proposition 4.5** from the domain property, the coefficient-rank inequality and the ranks of the specialized
Schur complements. -/
theorem cr_of (hdom : stmt_domain) (hinit : stmt_initial) (hrank : stmt_rankU) : stmt_cr := by
  intro F _ d n a b _ _ _ _ M _ p r f g hdet
  have := hdom (MvPolynomial (PaperIV.Var n) F) d
  have h1 := hinit (MvPolynomial (PaperIV.Var n) F) d a b (schurT M p f g)
  have h2 := fun U => hrank F d n a b M p r f g hdet U
  have hle : PaperIV.CR (dschur M p f g) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, (PaperIV.CR (PaperIV.pevalM S p M) - r) := by
    refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun U _ => (h2 U).2))
  calc (PaperIV.CR (dschur M p f g) : ℝ)
      ≤ ((∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, (PaperIV.CR (PaperIV.pevalM S p M) - r) : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ = ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, ((PaperIV.CR (PaperIV.pevalM S p M) : ℝ) - r) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Nat.cast_sub (h2 U).1]

/-- **[MZ26, Definition 4.3, Propositions 4.4 and 4.5]** in the Paper IV encoding, for `F a b : Type`. -/
theorem MZ_Schur_of (hpr : stmt_pr) (hcr : stmt_cr) (F : Type) [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (n : Fin d → ℕ) (a b : Type) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] :
    PaperIV.MZ_Schur F n a b := by
  intro M hM p r f g hdet
  obtain ⟨h1, h2⟩ := hpr F d n a b M hM p r f g hdet
  exact ⟨dschur M p f g, h1, h2, hcr F d n a b M hM p r f g hdet⟩

/-- **[MZ26, Definition 4.3, Propositions 4.4 and 4.5]**, the named hypothesis `PaperIV.MZ_Schur` of the Paper IV
formalization, proved for `F a b : Type`. -/
theorem MZ_Schur_holds (F : Type) [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (n : Fin d → ℕ)
    (a b : Type) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] : PaperIV.MZ_Schur F n a b :=
  MZ_Schur_of pr (cr_of domain initial rankU) F n a b

end MZSBridge
