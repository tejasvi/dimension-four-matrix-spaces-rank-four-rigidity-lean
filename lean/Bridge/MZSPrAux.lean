import Bridge.MZSIface
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Fintype.Powerset

/-!
# Auxiliary facts for Proposition 4.4

Call a power series `φ ∈ F[x][[t_1, …, t_d]]` *balanced* (`Bal`) if for every `e` the coefficient of `t^e` is
homogeneous of degree `e_i` in the variables `x_i` of mode `i`, for every `i`. Balanced series form a subring
(`balSub`) containing `τ_p(F[x])` (`bal_tau`), closed under `Ring.inverse` (`bal_inverse`, from the recursion for
the coefficients of an inverse), hence under determinants, adjugates and matrix inverses.

For a monomial `x^α` with `α` of multidegree `δ` (`mdeg`), the series `τ_p(x^α) = ∏ (p_v + t_{v_1} x_v)^{α_v}` is
supported on exponents `≤ δ` and has coefficient `x^α` at `t^δ` (`top_tau_monomial`); hence the coefficient of
`t_1 ⋯ t_d` in `τ_p(m)` is `m` for every `m ∈ 𝓜_d` (`coeff_ones_tau`). Finally the pairs `(e, e')` with
`e + e' = (1, …, 1)` are the pairs `(1_S, 1_{[d] \ S})` (`sum_antidiagonal_ones`).
-/

namespace MZSBridge

open MvPolynomial Finset

section Top

variable {τ S : Type} [CommRing S]

/-- `φ` is supported on exponents `≤ δ`, with coefficient `c` at `δ`. -/
def Top (δ : τ →₀ ℕ) (c : S) (φ : MvPowerSeries τ S) : Prop :=
  (∀ e, MvPowerSeries.coeff e φ ≠ 0 → e ≤ δ) ∧ MvPowerSeries.coeff δ φ = c

theorem eq_of_le_of_add_eq {e₁ e₂ δ₁ δ₂ : τ →₀ ℕ} (h₁ : e₁ ≤ δ₁) (h₂ : e₂ ≤ δ₂) (h : e₁ + e₂ = δ₁ + δ₂) :
    e₁ = δ₁ ∧ e₂ = δ₂ := by
  have key : ∀ j, e₁ j = δ₁ j ∧ e₂ j = δ₂ j := fun j => by
    have a := Finsupp.le_def.mp h₁ j
    have b := Finsupp.le_def.mp h₂ j
    have c := congrArg (fun f => f j) h
    simp only [Finsupp.add_apply] at c
    omega
  exact ⟨Finsupp.ext fun j => (key j).1, Finsupp.ext fun j => (key j).2⟩

theorem top_C (c : S) : Top (0 : τ →₀ ℕ) c (MvPowerSeries.C c) := by
  classical
  refine ⟨fun e he => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_C] at he
    by_cases h0 : e = 0
    · exact le_of_eq h0
    · exact absurd (ite_eq_right h0) he
  · rw [MvPowerSeries.coeff_C, ite_eq_left rfl]

theorem top_one : Top (0 : τ →₀ ℕ) (1 : S) 1 := by
  have h := top_C (τ := τ) (1 : S)
  rwa [map_one] at h

theorem Top.mul {δ₁ δ₂ : τ →₀ ℕ} {c₁ c₂ : S} {φ ψ : MvPowerSeries τ S} (h₁ : Top δ₁ c₁ φ)
    (h₂ : Top δ₂ c₂ ψ) : Top (δ₁ + δ₂) (c₁ * c₂) (φ * ψ) := by
  classical
  refine ⟨fun e he => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_mul] at he
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hx' : x.1 + x.2 = e := mem_antidiagonal.mp hx
    have ha : x.1 ≤ δ₁ := h₁.1 x.1 (left_ne_zero_of_mul hne)
    have hb : x.2 ≤ δ₂ := h₂.1 x.2 (right_ne_zero_of_mul hne)
    rw [← hx']
    exact Finsupp.le_def.mpr fun j => by
      rw [Finsupp.add_apply, Finsupp.add_apply]
      exact Nat.add_le_add (Finsupp.le_def.mp ha j) (Finsupp.le_def.mp hb j)
  · rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (δ₁, δ₂), h₁.2, h₂.2]
    · intro x hx hne
      by_contra hc
      have hx' : x.1 + x.2 = δ₁ + δ₂ := mem_antidiagonal.mp hx
      have ha : x.1 ≤ δ₁ := h₁.1 x.1 (left_ne_zero_of_mul hc)
      have hb : x.2 ≤ δ₂ := h₂.1 x.2 (right_ne_zero_of_mul hc)
      obtain ⟨e1, e2⟩ := eq_of_le_of_add_eq ha hb hx'
      exact hne (Prod.ext e1 e2)
    · intro h
      exact (h (mem_antidiagonal.mpr rfl)).elim

theorem Top.pow {δ : τ →₀ ℕ} {c : S} {φ : MvPowerSeries τ S} (h : Top δ c φ) :
    ∀ k : ℕ, Top (k • δ) (c ^ k) (φ ^ k)
  | 0 => by
    rw [zero_smul, pow_zero, pow_zero]
    exact top_one
  | k + 1 => by
    rw [succ_nsmul, pow_succ, pow_succ]
    exact (h.pow k).mul h

end Top

variable {F : Type} [Field F] {d : ℕ} {n : Fin d → ℕ}

section Bal

/-- The coefficient of `t^e` is homogeneous of degree `e_i` in the variables of mode `i`, for all `e`, `i`. -/
def Bal (φ : MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)) : Prop :=
  ∀ e i, IsWeightedHomogeneous (PaperIV.modeWt i) (MvPowerSeries.coeff e φ) (e i)

theorem bal_zero : Bal (0 : MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)) := by
  intro e i
  rw [map_zero]
  exact isWeightedHomogeneous_zero _ _ _

theorem bal_C {c : MvPolynomial (PaperIV.Var n) F}
    (hc : ∀ i : Fin d, IsWeightedHomogeneous (PaperIV.modeWt i) c 0) :
    Bal (MvPowerSeries.C c : MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)) := by
  intro e i
  rw [MvPowerSeries.coeff_C]
  by_cases he : e = 0
  · rw [ite_eq_left he, he, Finsupp.zero_apply]
    exact hc i
  · rw [ite_eq_right he]
    exact isWeightedHomogeneous_zero _ _ _

theorem bal_one : Bal (1 : MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)) := by
  have h := bal_C (d := d) (n := n) (F := F) (c := 1) fun i => isWeightedHomogeneous_one _ _
  rwa [map_one] at h

theorem bal_add {φ ψ : MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)} (hφ : Bal φ) (hψ : Bal ψ) :
    Bal (φ + ψ) := by
  intro e i
  rw [map_add]
  exact (hφ e i).add (hψ e i)

theorem bal_neg {φ : MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)} (hφ : Bal φ) : Bal (-φ) := by
  intro e i
  rw [map_neg]
  exact (hφ e i).neg

theorem bal_mul {φ ψ : MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)} (hφ : Bal φ) (hψ : Bal ψ) :
    Bal (φ * ψ) := by
  intro e i
  rw [MvPowerSeries.coeff_mul]
  refine IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  have h := (hφ x.1 i).mul (hψ x.2 i)
  rwa [← Finsupp.add_apply, mem_antidiagonal.mp hx] at h

/-- The subring of balanced power series. -/
noncomputable def balSub (F : Type) [Field F] (d : ℕ) (n : Fin d → ℕ) :
    Subring (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)) where
  carrier := {φ | Bal φ}
  mul_mem' := fun {a b} ha hb => bal_mul (φ := a) (ψ := b) ha hb
  one_mem' := bal_one
  add_mem' := fun {a b} ha hb => bal_add (φ := a) (ψ := b) ha hb
  zero_mem' := bal_zero
  neg_mem' := fun {a} ha => bal_neg (φ := a) ha

theorem mem_balSub {φ : MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)} :
    φ ∈ balSub F d n ↔ Bal φ :=
  Iff.rfl

/-- A unit of `F[x]` is a constant. -/
theorem homog_unit (u : (MvPolynomial (PaperIV.Var n) F)ˣ) (i : Fin d) :
    IsWeightedHomogeneous (PaperIV.modeWt i) (u : MvPolynomial (PaperIV.Var n) F) 0 := by
  have h2 := totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero
  rw [u.mul_inv, totalDegree_one] at h2
  rw [totalDegree_eq_zero_iff_eq_C.mp (by omega : (u : MvPolynomial (PaperIV.Var n) F).totalDegree = 0)]
  exact isWeightedHomogeneous_C _ _

theorem bal_inverse {φ : MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)} (hφ : Bal φ) :
    Bal (Ring.inverse φ) := by
  by_cases hu : IsUnit φ
  · obtain ⟨u, hu'⟩ := MvPowerSeries.isUnit_iff_constantCoeff.mp hu
    have hinv : Ring.inverse φ = MvPowerSeries.invOfUnit φ u := by
      calc Ring.inverse φ = (MvPowerSeries.invOfUnit φ u * φ) * Ring.inverse φ := by
            rw [MvPowerSeries.invOfUnit_mul φ u hu'.symm, one_mul]
        _ = MvPowerSeries.invOfUnit φ u := by rw [mul_assoc, Ring.mul_inverse_cancel φ hu, mul_one]
    rw [hinv]
    intro e
    induction e using WellFoundedLT.induction with
    | ind e ih =>
      intro i
      rw [MvPowerSeries.coeff_invOfUnit]
      by_cases he : e = 0
      · rw [ite_eq_left he, he, Finsupp.zero_apply]
        exact homog_unit u⁻¹ i
      · rw [ite_eq_right he, ← zero_add (e i)]
        refine (homog_unit u⁻¹ i).neg.mul (IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_)
        by_cases hlt : x.2 < e
        · rw [ite_eq_left hlt]
          have h := (hφ x.1 i).mul (ih x.2 hlt i)
          rwa [← Finsupp.add_apply, mem_antidiagonal.mp hx] at h
        · rw [ite_eq_right hlt]
          exact isWeightedHomogeneous_zero _ _ _
  · rw [Ring.inverse_non_unit φ hu]
    exact bal_zero

theorem bal_matMul {l o q : Type} [Fintype o]
    {A : Matrix l o (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))}
    {B : Matrix o q (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))}
    (hA : ∀ i j, Bal (A i j)) (hB : ∀ i j, Bal (B i j)) (i : l) (k : q) : Bal ((A * B) i k) := by
  rw [Matrix.mul_apply, ← mem_balSub]
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (mem_balSub.mpr (hA _ _)) (mem_balSub.mpr (hB _ _))

variable {m : Type} [Fintype m] [DecidableEq m]

theorem bal_det {A : Matrix m m (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))}
    (h : ∀ i j, Bal (A i j)) : Bal A.det := by
  rw [← mem_balSub, Matrix.det_apply']
  exact Subring.sum_mem _ fun σ _ => Subring.mul_mem _ (intCast_mem _ _)
    (Subring.prod_mem _ fun i _ => mem_balSub.mpr (h _ _))

theorem bal_adjugate {A : Matrix m m (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))}
    (h : ∀ i j, Bal (A i j)) (i j : m) : Bal (A.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine bal_det fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact bal_one
    · exact bal_zero
  · exact h k l

theorem bal_inv {A : Matrix m m (MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F))}
    (h : ∀ i j, Bal (A i j)) (i j : m) : Bal (A⁻¹ i j) := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  exact bal_mul (bal_inverse (bal_det h)) (bal_adjugate h i j)

end Bal

section Tau

theorem tau_X (p : PaperIV.Var n → F) (v : PaperIV.Var n) :
    tau p (X v) = MvPowerSeries.C (C (p v)) + MvPowerSeries.X v.1 * MvPowerSeries.C (X v) := by
  simp only [tau, aeval_X]

theorem tau_C (p : PaperIV.Var n → F) (a : F) : tau p (C a) = MvPowerSeries.C (C a) := by
  rw [tau, aeval_C, MvPowerSeries.algebraMap_apply, algebraMap_eq]

theorem bal_X_mul_C (v : PaperIV.Var n) :
    Bal (MvPowerSeries.X v.1 * MvPowerSeries.C (X v) : MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)) := by
  intro e i
  rw [MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_X]
  by_cases he : e = Finsupp.single v.1 1
  · rw [ite_eq_left he, one_mul, he, Finsupp.single_apply]
    exact isWeightedHomogeneous_X F (PaperIV.modeWt i) v
  · rw [ite_eq_right he, zero_mul]
    exact isWeightedHomogeneous_zero _ _ _

theorem bal_tau (p : PaperIV.Var n → F) (f : MvPolynomial (PaperIV.Var n) F) : Bal (tau p f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [tau_C]
    exact bal_C fun i => isWeightedHomogeneous_C _ _
  | add f g hf hg =>
    rw [map_add]
    exact bal_add hf hg
  | mul_X f v hf =>
    rw [map_mul, tau_X]
    exact bal_mul hf (bal_add (bal_C fun i => isWeightedHomogeneous_C _ _) (bal_X_mul_C v))

/-- The multidegree of a monomial: the number of variables of each mode. -/
noncomputable def mdeg (α : PaperIV.Var n →₀ ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => Finsupp.weight (PaperIV.modeWt i) α

theorem mdeg_apply (α : PaperIV.Var n →₀ ℕ) (i : Fin d) : mdeg α i = Finsupp.weight (PaperIV.modeWt i) α :=
  rfl

theorem mdeg_zero : mdeg (0 : PaperIV.Var n →₀ ℕ) = 0 := by
  ext i
  rw [mdeg_apply, map_zero, Finsupp.zero_apply]

theorem mdeg_add (α β : PaperIV.Var n →₀ ℕ) : mdeg (α + β) = mdeg α + mdeg β := by
  ext i
  rw [Finsupp.add_apply, mdeg_apply, mdeg_apply, mdeg_apply, map_add]

theorem mdeg_single (a : PaperIV.Var n) (b : ℕ) : mdeg (Finsupp.single a b) = b • Finsupp.single a.1 1 := by
  ext i
  rw [mdeg_apply, Finsupp.weight_single, Finsupp.smul_apply, Finsupp.single_apply]
  rfl

theorem top_tau_X (p : PaperIV.Var n → F) (v : PaperIV.Var n) :
    Top (Finsupp.single v.1 1) (X v) (tau p (X v)) := by
  have hs : (Finsupp.single v.1 1 : Fin d →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [tau_X]
  refine ⟨fun e he => ?_, ?_⟩
  · rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_X] at he
    by_cases h0 : e = 0
    · rw [h0]
      exact Finsupp.le_def.mpr fun _ => Nat.zero_le _
    · by_cases h1 : e = Finsupp.single v.1 1
      · exact le_of_eq h1
      · rw [ite_eq_right h0, ite_eq_right h1, zero_mul, add_zero] at he
        exact absurd rfl he
  · rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_X, ite_eq_right hs,
      ite_eq_left rfl, zero_add, one_mul]

theorem top_tau_monomial (p : PaperIV.Var n → F) (α : PaperIV.Var n →₀ ℕ) (c : F) :
    Top (mdeg α) (monomial α c) (tau p (monomial α c)) := by
  induction α using Finsupp.induction with
  | zero =>
    rw [mdeg_zero, ← C_apply, tau_C]
    exact top_C _
  | single_add a b f _ _ ih =>
    rw [monomial_single_add, map_mul, map_pow, mdeg_add, mdeg_single]
    exact ((top_tau_X p a).pow b).mul ih

theorem ones_apply (i : Fin d) : ones d i = 1 :=
  rfl

/-- For `m ∈ 𝓜_d`, the coefficient of `t_1 ⋯ t_d` in `m(p + t ⋆ x)` is `m`. -/
theorem coeff_ones_tau (p : PaperIV.Var n → F) {m : MvPolynomial (PaperIV.Var n) F}
    (hm : PaperIV.IsMultilinOn Finset.univ m) : MvPowerSeries.coeff (ones d) (tau p m) = m := by
  conv_lhs => rw [m.as_sum]
  conv_rhs => rw [m.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hδ : mdeg α = ones d := by
    ext i
    rw [mdeg_apply, ones_apply]
    have h := hm i (mem_support_iff.mp hα)
    rwa [ite_eq_left (Finset.mem_univ i)] at h
  rw [← hδ]
  exact (top_tau_monomial p α _).2

end Tau

section Ind

/-- The indicator exponent `1_S`. -/
noncomputable def ind (S : Finset (Fin d)) : Fin d →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

theorem ind_apply (S : Finset (Fin d)) (j : Fin d) : ind S j = if j ∈ S then 1 else 0 := by
  unfold ind
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [sum_ite_eq']

theorem ones_eq_ind : ones d = ind univ := by
  ext j
  rw [ones_apply, ind_apply, ite_eq_left (mem_univ j)]

theorem ind_add_compl (S : Finset (Fin d)) : ind S + ind (univ \ S) = ones d := by
  ext j
  rw [Finsupp.add_apply, ind_apply, ind_apply, ones_apply]
  by_cases h : j ∈ S
  · rw [ite_eq_left h, ite_eq_right fun h' => (mem_sdiff.mp h').2 h]
  · rw [ite_eq_right h, ite_eq_left (mem_sdiff.mpr ⟨mem_univ j, h⟩)]

theorem ind_support (S : Finset (Fin d)) : (ind S).support = S := by
  ext j
  rw [Finsupp.mem_support_iff, ind_apply]
  by_cases h : j ∈ S <;> simp [h]

/-- The pairs `(e, e')` with `e + e' = (1, …, 1)` are the pairs `(1_S, 1_{[d] \ S})`. -/
theorem sum_antidiagonal_ones {M : Type} [AddCommMonoid M] (h : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) → M) :
    ∑ x ∈ antidiagonal (ones d), h x = ∑ S : Finset (Fin d), h (ind S, ind (univ \ S)) := by
  symm
  refine Finset.sum_nbij' (fun S => (ind S, ind (univ \ S))) (fun x => x.1.support) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact mem_antidiagonal.mpr (ind_add_compl S)
  · intro x _
    exact mem_univ _
  · intro S _
    exact ind_support S
  · intro x hx
    have hx' := mem_antidiagonal.mp hx
    have key : ∀ j, x.1 j + x.2 j = 1 := fun j => by
      have := congrArg (fun f => f j) hx'
      simpa only [Finsupp.add_apply, ones_apply] using this
    refine Prod.ext (Finsupp.ext fun j => ?_) (Finsupp.ext fun j => ?_)
    · simp only [ind_apply, Finsupp.mem_support_iff]
      have := key j
      split_ifs <;> omega
    · simp only [ind_apply, mem_sdiff, mem_univ, true_and, Finsupp.mem_support_iff]
      have := key j
      split_ifs <;> omega
  · intro S _
    rfl

/-- The coefficient of `t^{1_S}` in a balanced series is multilinear in the modes `S`. -/
theorem isMultilinOn_coeff {φ : MvPowerSeries (Fin d) (MvPolynomial (PaperIV.Var n) F)} (hφ : Bal φ)
    (S : Finset (Fin d)) : PaperIV.IsMultilinOn S (MvPowerSeries.coeff (ind S) φ) := fun i => by
  have h := hφ (ind S) i
  rwa [ind_apply] at h

end Ind

end MZSBridge
