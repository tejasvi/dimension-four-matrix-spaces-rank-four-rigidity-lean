/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Thm13Uncond
import PaperIV.Table2
import PaperIV.RankMinor
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The extension-field bound and the small-field constants of Theorem 1.3(2) (`main.tex` lines 158–160, Table 2)

For a field extension `E/F` and an `𝓜_d`-matrix `M` over `F`, let `M_E` be `M` with its coefficients
mapped into `E`.

* `PR_le_finrank_mul_PR`: `PR_F(M) ≤ [E : F] · PR_E(M_E)` for every finite extension `E/F` (the
  extension-field argument of [MZ26, Lemma 5.7]). Proof by restriction of scalars: write each left factor of an
  `E`-decomposition in an `F`-basis `ω_1, …, ω_e` of `E` and apply an `F`-linear map `l : E → F` with `l(1) = 1`
  to the coefficients; every term `u(x_S) v(x_{[d] \ S})ᵀ` over `E` becomes `e` terms over `F`.
* `CR_baseChange`: `CR(M_E) = CR(M)`.
* `PR_le_ext_Cdq`: for finite fields `F ⊆ E` with `D_d(|E|) > 0`, `PR_F(M) ≤ [E : F] · C_d(|E|) · CR(M)`;
  `PR_le_ext`: the same with `|E| = q^e`, `q = |F|`, `e = [E : F]`.
* `PR_le_prime_ext`: over `F_p` (`ZMod p`), `PR(M) ≤ e · C_d(p^e) · CR(M)` for every `e ≥ 1` with
  `D_d(p^e) > 0` (the extension `F_{p^e}` is `GaloisField p e`).
* The rows of `main.tex` line 160 and Table 2 as inequalities: `PR_le_F2_d2`
  (`PR ≤ (84/5) CR` over `F_2`, via `F_8`), `PR_le_F3_d2` (`PR ≤ (32/3) CR` over `F_3`, via `F_9`),
  `PR_le_F2_d3` (`PR ≤ (63504/1133) CR ≈ 56.049 CR` over `F_2`, `d = 3`, via `F_64`) and `PR_le_F2_d4`
  (`PR ≤ (2122416000/14756081) CR ≈ 143.833 CR` over `F_2`, `d = 4`, via `F_256`). That these values are the
  minima of `e · C_d(q^e)` over `e` is `PaperIV.table2_d2q2_ours` etc. (`PaperIV.Table2`).
-/

open scoped BigOperators Matrix
open MvPolynomial

namespace PaperIV

/-! ### Coefficientwise application of a linear map -/

section CoefMap

variable {σ : Type*} {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Coefficientwise application of an `F`-linear map `l : E → F` to a polynomial over `E`. -/
noncomputable def coefMap (l : E →ₗ[F] F) (g : MvPolynomial σ E) : MvPolynomial σ F :=
  ∑ m ∈ g.support, monomial m (l (g.coeff m))

lemma coeff_coefMap (l : E →ₗ[F] F) (g : MvPolynomial σ E) (m : σ →₀ ℕ) :
    (coefMap l g).coeff m = l (g.coeff m) := by
  classical
  rw [coefMap, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

lemma coefMap_sum {ι : Type*} (s : Finset ι) (l : E →ₗ[F] F) (g : ι → MvPolynomial σ E) :
    coefMap l (∑ i ∈ s, g i) = ∑ i ∈ s, coefMap l (g i) := by
  ext m
  simp only [coeff_coefMap, coeff_sum, map_sum]

/-- Polynomials over `F` factor out of `coefMap l`, as `l` is `F`-linear. -/
lemma coefMap_map_mul (l : E →ₗ[F] F) (f : MvPolynomial σ F) (g : MvPolynomial σ E) :
    coefMap l (map (algebraMap F E) f * g) = f * coefMap l g := by
  classical
  ext m
  rw [coeff_coefMap, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_coefMap, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- If `l(1) = 1`, then `coefMap l` undoes the coefficient map `F → E`. -/
lemma coefMap_map (l : E →ₗ[F] F) (hl : l 1 = 1) (f : MvPolynomial σ F) :
    coefMap l (map (algebraMap F E) f) = f := by
  ext m
  rw [coeff_coefMap, coeff_map, Algebra.algebraMap_eq_smul_one, map_smul, hl, smul_eq_mul, mul_one]

lemma coefMap_isWeightedHomogeneous {M : Type*} [AddCommMonoid M] {w : σ → M} {k : M}
    (l : E →ₗ[F] F) {g : MvPolynomial σ E} (hg : IsWeightedHomogeneous w g k) :
    IsWeightedHomogeneous w (coefMap l g) k := by
  intro m hm
  apply hg
  intro h0
  apply hm
  rw [coeff_coefMap, h0, map_zero]

lemma map_isWeightedHomogeneous {M : Type*} [AddCommMonoid M] {w : σ → M} {k : M}
    {f : MvPolynomial σ F} (hf : IsWeightedHomogeneous w f k) :
    IsWeightedHomogeneous w (map (algebraMap F E) f) k := by
  intro m hm
  apply hf
  intro h0
  apply hm
  rw [coeff_map, h0, map_zero]

/-- A polynomial over `E` in an `F`-basis `ω` of `E`: `g = ∑_i ω_i · (coefficientwise i-th coordinate of g)`. -/
lemma eq_sum_basis {ι : Type*} [Fintype ι] (ω : Module.Basis ι F E) (g : MvPolynomial σ E) :
    g = ∑ i, C (ω i) * map (algebraMap F E) (coefMap (ω.coord i) g) := by
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_coefMap, Module.Basis.coord_apply]
  conv_lhs => rw [← ω.sum_repr (g.coeff m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_comm]

/-- An `F`-linear map `l : E → F` with `l(1) = 1`. -/
lemma exists_linearMap_one [FiniteDimensional F E] : ∃ l : E →ₗ[F] F, l 1 = 1 := by
  let ω := Module.finBasis F E
  have h1 : ω.repr 1 ≠ 0 := by
    intro h
    exact one_ne_zero (ω.repr.injective (h.trans (map_zero ω.repr).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h1
  rw [Finsupp.coe_zero, Pi.zero_apply] at hi
  refine ⟨(ω.repr 1 i)⁻¹ • ω.coord i, ?_⟩
  rw [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, inv_mul_cancel₀ hi]

end CoefMap

/-! ### Partition rank and commutative rank under field extension -/

section Ext

variable {d : ℕ} {n : Fin d → ℕ} {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Mapping the coefficients into `E` keeps an `𝓜_d`-matrix an `𝓜_d`-matrix. -/
lemma IsMdMatrix.baseChange {a b : Type*} {M : Matrix a b (MvPolynomial (Var n) F)} (hM : IsMdMatrix M) :
    IsMdMatrix (M.map (map (algebraMap F E))) := fun x y i =>
  map_isWeightedHomogeneous (hM x y i)

/-- **The extension-field bound** ([MZ26, Lemma 5.7]; `main.tex` lines 158–160): for a finite extension
`E/F` and an `𝓜_d`-matrix `M` over `F`, `PR_F(M) ≤ [E : F] · PR_E(M_E)`. -/
theorem PR_le_finrank_mul_PR {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [FiniteDimensional F E] {M : Matrix a b (MvPolynomial (Var n) F)} (hM : IsMdMatrix M) :
    PR M ≤ Module.finrank F E * PR (M.map (map (algebraMap F E))) := by
  classical
  obtain ⟨S, u, v, hu, hv, hsum⟩ := hasPRDecomp_PR (IsMdMatrix.baseChange (E := E) hM)
  obtain ⟨l, hl⟩ := exists_linearMap_one (F := F) (E := E)
  let ω := Module.finBasis F E
  have h : IsPRDecomp M (fun t : Fin (PR (M.map (map (algebraMap F E)))) × Fin (Module.finrank F E) => S t.1)
      (fun t x => coefMap (ω.coord t.2) (u t.1 x))
      (fun t y => coefMap l (C (ω t.2) * v t.1 y)) := by
    refine ⟨fun t x => ?_, fun t y => ?_, ?_⟩
    · intro i
      exact coefMap_isWeightedHomogeneous _ (hu t.1 x i)
    · intro i
      have h2 := (isWeightedHomogeneous_C (modeWt i) (ω t.2)).mul (hv t.1 y i)
      rw [zero_add] at h2
      exact coefMap_isWeightedHomogeneous _ h2
    · refine Matrix.ext fun x y => ?_
      rw [Matrix.sum_apply, Fintype.sum_prod_type]
      simp only [Matrix.vecMulVec_apply]
      have hxy : M x y = coefMap l ((M.map (map (algebraMap F E))) x y) := by
        rw [Matrix.map_apply, coefMap_map l hl]
      have hent : (M.map (map (algebraMap F E))) x y = ∑ t, u t x * v t y := by
        have h4 := congrFun (congrFun hsum x) y
        rw [Matrix.sum_apply] at h4
        simpa only [Matrix.vecMulVec_apply] using h4
      rw [hxy, hent, coefMap_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      conv_lhs => rw [eq_sum_basis ω (u t x)]
      rw [Finset.sum_mul, coefMap_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, mul_left_comm, coefMap_map_mul]
  have h3 := PR_le (hasPRDecomp_of_isPRDecomp h)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at h3
  exact h3

/-- **Commutative rank is unchanged by field extension**: `CR(M_E) = CR(M)`. -/
theorem CR_baseChange {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b (MvPolynomial (Var n) F)) :
    CR (M.map (map (algebraMap F E))) = CR M := by
  have hinj : Function.Injective ((algebraMap (MvPolynomial (Var n) E)
      (FractionRing (MvPolynomial (Var n) E))).comp (map (algebraMap F E))) :=
    (IsFractionRing.injective _ _).comp (map_injective _ (algebraMap F E).injective)
  let φ := IsFractionRing.lift (K := FractionRing (MvPolynomial (Var n) F)) hinj
  unfold CR
  rw [← rank_map_ringHom φ (M.map (algebraMap (MvPolynomial (Var n) F)
    (FractionRing (MvPolynomial (Var n) F))))]
  congr 1
  ext x y
  simp only [Matrix.map_apply, φ, IsFractionRing.lift_algebraMap, RingHom.comp_apply]

end Ext

/-! ### Theorem 1.3(2) over a finite field through an extension -/

section Finite

variable {d : ℕ} {n : Fin d → ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

omit [Fintype F] [DecidableEq F] in
/-- **Theorem 1.3(2) through an extension** (`main.tex` lines 158–160): for finite fields `F ⊆ E` with
`D_d(|E|) > 0`, every `𝓜_d`-matrix over `F` satisfies `PR_F(M) ≤ [E : F] · C_d(|E|) · CR(M)`. -/
theorem PR_le_ext_Cdq {E : Type} [Field E] [Algebra F E] [Fintype E] [DecidableEq E] (hd : 1 ≤ d)
    (hD : 0 < Dd d (Fintype.card E)) {M : Matrix a b (MvPolynomial (Var n) F)} (hM : IsMdMatrix M) :
    (PR M : ℝ) ≤ Module.finrank F E * Cdq d (Fintype.card E) * CR M := by
  have h1 := PR_le_finrank_mul_PR (E := E) hM
  have h2 := PR_le_Cdq_uncond hd hD (IsMdMatrix.baseChange (E := E) hM)
  rw [CR_baseChange] at h2
  have h1' : (PR M : ℝ) ≤ Module.finrank F E * (PR (M.map (map (algebraMap F E))) : ℝ) := by
    exact_mod_cast h1
  calc (PR M : ℝ) ≤ Module.finrank F E * (PR (M.map (map (algebraMap F E))) : ℝ) := h1'
    _ ≤ Module.finrank F E * (Cdq d (Fintype.card E) * CR M) := by gcongr
    _ = Module.finrank F E * Cdq d (Fintype.card E) * CR M := by ring

omit [DecidableEq F] in
/-- **Theorem 1.3(2) through an extension, with `|E| = q^e`**: for finite fields `F ⊆ E`, `q = |F|`,
`e = [E : F]` and `D_d(q^e) > 0`, `PR_F(M) ≤ e · C_d(q^e) · CR(M)`. -/
theorem PR_le_ext {E : Type} [Field E] [Algebra F E] [Fintype E] [DecidableEq E] (hd : 1 ≤ d)
    (hD : 0 < Dd d (Fintype.card F ^ Module.finrank F E)) {M : Matrix a b (MvPolynomial (Var n) F)}
    (hM : IsMdMatrix M) :
    (PR M : ℝ) ≤ Module.finrank F E * Cdq d (Fintype.card F ^ Module.finrank F E) * CR M := by
  rw [← Module.card_eq_pow_finrank] at hD ⊢
  exact PR_le_ext_Cdq hd hD hM

end Finite

section Prime

variable {d : ℕ} {n : Fin d → ℕ} {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- **Theorem 1.3(2) over `F_p` through `F_{p^e}`**: for a prime `p`, `e ≥ 1` and `D_d(p^e) > 0`, every
`𝓜_d`-matrix over `F_p` satisfies `PR(M) ≤ e · C_d(p^e) · CR(M)`. -/
theorem PR_le_prime_ext (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d)
    (hD : 0 < Dd d (p ^ e)) {M : Matrix a b (MvPolynomial (Var n) (ZMod p))} (hM : IsMdMatrix M) :
    (PR M : ℝ) ≤ e * Cdq d (p ^ e) * CR M := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hfr : Module.finrank (ZMod p) (GaloisField p e) = e := GaloisField.finrank p (by omega)
  have h := PR_le_ext (E := GaloisField p e) hd (by rw [hfr, ZMod.card]; exact hD) hM
  rw [hfr, ZMod.card] at h
  exact h

/-- **`main.tex` line 160, `F_2`** (`d = 2`, via `F_8`): `PR_{F_2}(M) ≤ (84/5) · CR(M)`. -/
theorem PR_le_F2_d2 {n : Fin 2 → ℕ} {M : Matrix a b (MvPolynomial (Var n) (ZMod 2))} (hM : IsMdMatrix M) :
    (PR M : ℝ) ≤ 84 / 5 * CR M := by
  have h := PR_le_prime_ext 2 (e := 3) (by norm_num) (by norm_num) (by norm_num [Dd]) hM
  have hc : ((3 : ℕ) : ℝ) * Cdq 2 (2 ^ 3) = 84 / 5 := by
    rw [table2_d2q2_ours.1]
    norm_num
  rw [hc] at h
  exact h

/-- **`main.tex` line 160, `F_3`** (`d = 2`, via `F_9`): `PR_{F_3}(M) ≤ (32/3) · CR(M)`. -/
theorem PR_le_F3_d2 {n : Fin 2 → ℕ} {M : Matrix a b (MvPolynomial (Var n) (ZMod 3))} (hM : IsMdMatrix M) :
    (PR M : ℝ) ≤ 32 / 3 * CR M := by
  have h := PR_le_prime_ext 3 (e := 2) (by norm_num) (by norm_num) (by norm_num [Dd]) hM
  have hc : ((2 : ℕ) : ℝ) * Cdq 2 (3 ^ 2) = 32 / 3 := by
    rw [table2_d2q3_ours.1]
    norm_num
  rw [hc] at h
  exact h

/-- **Table 2, `d = 3`, `q = 2`** (via `F_64`): `PR_{F_2}(M) ≤ (63504/1133) · CR(M)`, `63504/1133 ≈ 56.049`. -/
theorem PR_le_F2_d3 {n : Fin 3 → ℕ} {M : Matrix a b (MvPolynomial (Var n) (ZMod 2))} (hM : IsMdMatrix M) :
    (PR M : ℝ) ≤ 63504 / 1133 * CR M := by
  have h := PR_le_prime_ext 2 (e := 6) (by norm_num) (by norm_num) (by norm_num [Dd]) hM
  have hc : ((6 : ℕ) : ℝ) * Cdq 3 (2 ^ 6) = 63504 / 1133 := by
    rw [table2_d3q2_ours.1]
    norm_num
  rw [hc] at h
  exact h

/-- **Table 2, `d = 4`, `q = 2`** (via `F_256`): `PR_{F_2}(M) ≤ (2122416000/14756081) · CR(M)`,
`2122416000/14756081 ≈ 143.833`. -/
theorem PR_le_F2_d4 {n : Fin 4 → ℕ} {M : Matrix a b (MvPolynomial (Var n) (ZMod 2))} (hM : IsMdMatrix M) :
    (PR M : ℝ) ≤ 2122416000 / 14756081 * CR M := by
  have h := PR_le_prime_ext 2 (e := 8) (by norm_num) (by norm_num) (by norm_num [Dd]) hM
  have hc : ((8 : ℕ) : ℝ) * Cdq 4 (2 ^ 8) = 2122416000 / 14756081 := by
    rw [table2_d4q2_ours.1]
    norm_num
  rw [hc] at h
  exact h

end Prime

end PaperIV
