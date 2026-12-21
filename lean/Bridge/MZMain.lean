import Bridge.Dkss
import Bridge.Order
import Bridge.MZGlue

/-!
# Bridge: `PaperIV.MZ_Lemma52` proved
-/

namespace MZBridge

/-- **[MZ26, Lemma 5.2]**, the named hypothesis `PaperIV.MZ_Lemma52` of the Paper IV formalization, proved for
`F a b : Type`: for `M` multilinear in the modes `T ∋ j`, `E_{p_j}[CR(M[p_j])] ≥ (1 − 1/q) CR(M)`. -/
theorem MZ_Lemma52_holds (F : Type) [Field F] [Fintype F] [DecidableEq F] {d : ℕ} (n : Fin d → ℕ)
    (a b : Type) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] : PaperIV.MZ_Lemma52 F n a b :=
  MZ_Lemma52_of dkss order F n a b

end MZBridge
