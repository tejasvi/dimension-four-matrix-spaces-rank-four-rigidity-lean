/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperIV.Cdq
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The `O_d(q^{-2})` remainder of `C_d(q)` and of [MZ26, Lemma 5.6]'s constant (`main.tex` lines 156, 520–525)

* `rem_poly`: if `G` is a real polynomial with `G(0) = 1` and `G'(0) = −a`, then with `u = 1/(q−1)`,
  `c / G(u) = c + c a / q + O(q^{-2})`: there are `K` and `q₀` with
  `|c / G(u) − (c + c a / q)| ≤ K / q²` for all `q ≥ q₀`.
* `Cdq_rem`: for every `d ≥ 1` there are `K_d` and `q₀(d)` such that, for all `q ≥ q₀(d)`,
  `|C_d(q) − (2^d + d 2^{d−1}(2^d − 2)/q)| ≤ K_d / q²`, i.e.
  `C_d(q) = 2^d + d 2^{d−1}(2^d − 2)/q + O_d(q^{-2})` (`main.tex` line 156; `C_d(q) = 2^d / G(u)` with
  `G(u) = 2^d + (1+u)^d − (2+u)^d`, `G(0) = 1`, `G'(0) = −d(2^{d−1} − 1)`).
* `CMZ_rem`: likewise `C^{MZ}_d(q) = 2^d + d 2^d (2^d − 2)/q + O_d(q^{-2})` for the constant of
  [MZ26, Lemma 5.6] (`main.tex` line 524; `G(u) = (2^d − 1) − (2^d − 2)(1+u)^d`).
* `Cdq_isBigO`, `CMZ_isBigO`: the same statements in `Asymptotics.IsBigO` form along `q → ∞`.

The leading coefficients alone, as limits, are `PaperIV.tendsto_Cdq` and `PaperIV.tendsto_CMZ`; their ratio `1/2`
is `PaperIV.leading_coeff_half`.
-/

open Polynomial Filter Asymptotics

namespace PaperIV

/-- `G(u) = 1 − a u + u² Q(u)` with `Q = divX (divX G)`, when `G(0) = 1` and `G'(0) = −a`. -/
lemma eval_eq_divX_divX (G : ℝ[X]) (a : ℝ) (h0 : G.coeff 0 = 1) (h1 : G.coeff 1 = -a) (u : ℝ) :
    G.eval u = 1 - a * u + u ^ 2 * G.divX.divX.eval u := by
  have e1 := divX_mul_X_add G
  have e2 := divX_mul_X_add G.divX
  rw [coeff_divX, zero_add, h1] at e2
  rw [h0] at e1
  have h3 : G.eval u = G.divX.eval u * u + 1 := by
    conv_lhs => rw [← e1]
    simp only [eval_add, eval_mul, eval_X, eval_C]
  have h4 : G.divX.eval u = G.divX.divX.eval u * u - a := by
    conv_lhs => rw [← e2]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    ring
  rw [h3, h4]
  ring

/-- **The `O(q^{-2})` remainder for `c / G(1/(q−1))`.** -/
lemma rem_poly (G : ℝ[X]) (a c : ℝ) (h0 : G.coeff 0 = 1) (h1 : G.coeff 1 = -a) :
    ∃ K : ℝ, ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      |c / G.eval ((q : ℝ) - 1)⁻¹ - (c + c * a / q)| ≤ K / (q : ℝ) ^ 2 := by
  have hG := eval_eq_divX_divX G a h0 h1
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (G.divX.divX.continuous.continuousOn)
  have hBnn : 0 ≤ |B| := abs_nonneg B
  have hAnn : 0 ≤ |a| := abs_nonneg a
  have hApos : 0 < |a| + |B| + 1 := by linarith
  refine ⟨8 * |c| * (a ^ 2 + |B| + |a| * |B|) + 2 * |c * a|, ⌈2 * (|a| + |B| + 1)⌉₊ + 2, fun q hq => ?_⟩
  have hceil : 2 * (|a| + |B| + 1) ≤ (⌈2 * (|a| + |B| + 1)⌉₊ : ℝ) := Nat.le_ceil _
  have hqR : ((⌈2 * (|a| + |B| + 1)⌉₊ + 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq
  push_cast at hqR
  have hq2 : (2 : ℝ) ≤ q := by linarith
  have hq1 : 2 * (|a| + |B| + 1) + 1 ≤ (q : ℝ) - 1 := by linarith
  have hqm1 : 0 < (q : ℝ) - 1 := by linarith
  have hqpos : 0 < (q : ℝ) := by linarith
  set u := ((q : ℝ) - 1)⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr hqm1
  have hAu : 2 * (|a| + |B| + 1) * u ≤ 1 := by
    rw [hu, ← div_eq_mul_inv, div_le_one hqm1]
    linarith
  have hu1 : u ≤ 1 := by nlinarith [mul_nonneg hAnn hu0.le, mul_nonneg hBnn hu0.le]
  set t := G.divX.divX.eval u with ht
  have htb : |t| ≤ |B| := by
    have h := hB u ⟨hu0.le, hu1⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_abs_self B)
  -- `G(u) ≥ 1/2`
  have hGu : G.eval u = 1 - a * u + u ^ 2 * t := hG u
  have hGlow : 1 / 2 ≤ G.eval u := by
    rw [hGu]
    have ha1 : -(|a| * u) ≤ -a * u := by
      have := le_abs_self a
      nlinarith
    have ht1 : -(u ^ 2 * |B|) ≤ u ^ 2 * t := by
      have := (abs_le.mp htb).1
      nlinarith [sq_nonneg u]
    have hu2 : u ^ 2 ≤ u := by nlinarith
    have hBu : u ^ 2 * |B| ≤ u * |B| := by nlinarith
    nlinarith
  have hGpos : 0 < G.eval u := by linarith
  -- the algebraic identity
  have key : c / G.eval u - (c + c * a * u) = c * u ^ 2 * (a ^ 2 - t - a * u * t) / G.eval u := by
    have hne : G.eval u ≠ 0 := hGpos.ne'
    rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ c hne, hGu]
    ring
  -- bound on the first part
  have hT : |a ^ 2 - t - a * u * t| ≤ a ^ 2 + |B| + |a| * |B| := by
    have hat : |a * u * t| ≤ |a| * |B| := by
      rw [abs_mul, abs_mul, abs_of_pos hu0]
      calc |a| * u * |t| ≤ |a| * 1 * |B| := by gcongr
        _ = |a| * |B| := by ring
    have h1' := abs_le.mp hat
    have h2' := abs_le.mp htb
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg a]
  have hfirst : |c * u ^ 2 * (a ^ 2 - t - a * u * t) / G.eval u| ≤
      2 * |c| * (a ^ 2 + |B| + |a| * |B|) * u ^ 2 := by
    rw [abs_div, abs_of_pos hGpos, div_le_iff₀ hGpos, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg u)]
    have hS : 0 ≤ a ^ 2 + |B| + |a| * |B| := by positivity
    calc |c| * u ^ 2 * |a ^ 2 - t - a * u * t| ≤ |c| * u ^ 2 * (a ^ 2 + |B| + |a| * |B|) := by gcongr
      _ = |c| * u ^ 2 * (a ^ 2 + |B| + |a| * |B|) * 1 := by ring
      _ ≤ |c| * u ^ 2 * (a ^ 2 + |B| + |a| * |B|) * (2 * G.eval u) := by gcongr; linarith
      _ = 2 * |c| * (a ^ 2 + |B| + |a| * |B|) * u ^ 2 * G.eval u := by ring
  -- bound on the second part
  have hsecond : |c * a * u - c * a / q| ≤ 2 * |c * a| / (q : ℝ) ^ 2 := by
    have hqq : 0 < (q : ℝ) * ((q : ℝ) - 1) := mul_pos hqpos hqm1
    have e : c * a * u - c * a / q = c * a / ((q : ℝ) * ((q : ℝ) - 1)) := by
      have hu' : u * ((q : ℝ) - 1) = 1 := by
        rw [hu]
        exact inv_mul_cancel₀ hqm1.ne'
      have hq' : (q : ℝ)⁻¹ * q = 1 := inv_mul_cancel₀ hqpos.ne'
      rw [eq_div_iff hqq.ne', div_eq_mul_inv]
      linear_combination (c * a * q) * hu' - (c * a * ((q : ℝ) - 1)) * hq'
    rw [e, abs_div, abs_of_pos hqq, div_le_div_iff₀ hqq (pow_pos hqpos 2)]
    have hq3 : (q : ℝ) ^ 2 ≤ 2 * ((q : ℝ) * ((q : ℝ) - 1)) := by nlinarith
    have hca := abs_nonneg (c * a)
    nlinarith
  -- `u² ≤ 4/q²`
  have hu2 : u ^ 2 ≤ 4 / (q : ℝ) ^ 2 := by
    have hule : u ≤ 2 / q := by
      rw [hu, inv_eq_one_div, div_le_div_iff₀ hqm1 hqpos]
      linarith
    have h2 : u ^ 2 ≤ (2 / (q : ℝ)) ^ 2 := pow_le_pow_left₀ hu0.le hule 2
    calc u ^ 2 ≤ (2 / (q : ℝ)) ^ 2 := h2
      _ = 4 / (q : ℝ) ^ 2 := by ring
  have hsplit : c / G.eval u - (c + c * a / q) =
      (c / G.eval u - (c + c * a * u)) + (c * a * u - c * a / q) := by ring
  rw [hsplit]
  calc |(c / G.eval u - (c + c * a * u)) + (c * a * u - c * a / q)|
      ≤ |c / G.eval u - (c + c * a * u)| + |c * a * u - c * a / q| := abs_add_le _ _
    _ ≤ 2 * |c| * (a ^ 2 + |B| + |a| * |B|) * u ^ 2 + 2 * |c * a| / (q : ℝ) ^ 2 := by
        rw [key]
        exact add_le_add hfirst hsecond
    _ ≤ 2 * |c| * (a ^ 2 + |B| + |a| * |B|) * (4 / (q : ℝ) ^ 2) + 2 * |c * a| / (q : ℝ) ^ 2 := by
        have hS : 0 ≤ 2 * |c| * (a ^ 2 + |B| + |a| * |B|) := by positivity
        gcongr
    _ = (8 * |c| * (a ^ 2 + |B| + |a| * |B|) + 2 * |c * a|) / (q : ℝ) ^ 2 := by ring

/-! ### `C_d(q)` -/

/-- `G(u) = 2^d + (u+1)^d − (u+2)^d`, so that `C_d(q) = 2^d / G(1/(q−1))`. -/
noncomputable def GCd (d : ℕ) : ℝ[X] := C (2 ^ d) + (X + C 1) ^ d - (X + C 2) ^ d

lemma GCd_eval (d : ℕ) (u : ℝ) : (GCd d).eval u = 2 ^ d + (1 + u) ^ d - (2 + u) ^ d := by
  simp only [GCd, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  ring

lemma GCd_coeff_zero (d : ℕ) : (GCd d).coeff 0 = 1 := by
  simp only [GCd, coeff_add, coeff_sub, coeff_C_zero, coeff_X_add_C_pow, Nat.choose_zero_right,
    Nat.cast_one, Nat.sub_zero, one_pow, mul_one]
  ring

lemma GCd_coeff_one (d : ℕ) : (GCd d).coeff 1 = -((d : ℝ) * (2 ^ (d - 1) - 1)) := by
  simp only [GCd, coeff_add, coeff_sub, coeff_C, coeff_X_add_C_pow, Nat.choose_one_right, one_pow,
    one_ne_zero, ite_false]
  ring

/-- **`C_d(q) = 2^d + d 2^{d−1}(2^d − 2)/q + O_d(q^{-2})`** (`main.tex` line 156): for every `d ≥ 1` there are
`K` and `q₀` such that `|C_d(q) − (2^d + d 2^{d−1}(2^d − 2)/q)| ≤ K / q²` for all `q ≥ q₀`. -/
theorem Cdq_rem (d : ℕ) (hd : 1 ≤ d) : ∃ K : ℝ, ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    |Cdq d q - (2 ^ d + d * 2 ^ (d - 1) * (2 ^ d - 2) / q)| ≤ K / (q : ℝ) ^ 2 := by
  obtain ⟨K, q₀, h⟩ := rem_poly (GCd d) ((d : ℝ) * (2 ^ (d - 1) - 1)) (2 ^ d) (GCd_coeff_zero d)
    (GCd_coeff_one d)
  refine ⟨K, max q₀ 2, fun q hq => ?_⟩
  have hq2 : 2 ≤ q := le_of_max_le_right hq
  have h' := h q (le_of_max_le_left hq)
  rw [GCd_eval, ← Cdq_eq d hq2] at h'
  have hc : (2 : ℝ) ^ d * ((d : ℝ) * (2 ^ (d - 1) - 1)) = d * 2 ^ (d - 1) * (2 ^ d - 2) := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [add_tsub_cancel_right, pow_succ]
    ring
  rw [hc] at h'
  exact h'

/-! ### The constant of [MZ26, Lemma 5.6] -/

/-- `G(u) = (2^d − 1) − (2^d − 2)(u+1)^d`, so that `C^{MZ}_d(q) = 2^d / G(1/(q−1))`. -/
noncomputable def GMZ (d : ℕ) : ℝ[X] := C (2 ^ d - 1) - C (2 ^ d - 2) * (X + C 1) ^ d

lemma GMZ_eval (d : ℕ) (u : ℝ) : (GMZ d).eval u = (2 ^ d - 1) - (2 ^ d - 2) * (1 + u) ^ d := by
  simp only [GMZ, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C]
  ring

lemma GMZ_coeff_zero (d : ℕ) : (GMZ d).coeff 0 = 1 := by
  simp only [GMZ, coeff_sub, coeff_C_zero, coeff_C_mul, coeff_X_add_C_pow, Nat.choose_zero_right,
    Nat.cast_one, Nat.sub_zero, one_pow, mul_one]
  ring

lemma GMZ_coeff_one (d : ℕ) : (GMZ d).coeff 1 = -((d : ℝ) * (2 ^ d - 2)) := by
  simp only [GMZ, coeff_sub, coeff_C, coeff_C_mul, coeff_X_add_C_pow, Nat.choose_one_right, one_pow,
    one_ne_zero, ite_false]
  ring

/-- **`C^{MZ}_d(q) = 2^d + d 2^d (2^d − 2)/q + O_d(q^{-2})`** (`main.tex` line 524), for the constant of
[MZ26, Lemma 5.6]: for every `d` there are `K` and `q₀` such that
`|C^{MZ}_d(q) − (2^d + d 2^d (2^d − 2)/q)| ≤ K / q²` for all `q ≥ q₀`. -/
theorem CMZ_rem (d : ℕ) : ∃ K : ℝ, ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    |CMZ d q - (2 ^ d + d * 2 ^ d * (2 ^ d - 2) / q)| ≤ K / (q : ℝ) ^ 2 := by
  obtain ⟨K, q₀, h⟩ := rem_poly (GMZ d) ((d : ℝ) * (2 ^ d - 2)) (2 ^ d) (GMZ_coeff_zero d)
    (GMZ_coeff_one d)
  refine ⟨K, max q₀ 2, fun q hq => ?_⟩
  have hq2 : 2 ≤ q := le_of_max_le_right hq
  have h' := h q (le_of_max_le_left hq)
  rw [GMZ_eval, ← CMZ_eq d hq2] at h'
  have hc : (2 : ℝ) ^ d * ((d : ℝ) * (2 ^ d - 2)) = d * 2 ^ d * (2 ^ d - 2) := by ring
  rw [hc] at h'
  exact h'

/-- `Cdq_rem` in `IsBigO` form: `C_d(q) − (2^d + d 2^{d−1}(2^d − 2)/q) = O(q^{-2})` as `q → ∞`. -/
theorem Cdq_isBigO (d : ℕ) (hd : 1 ≤ d) :
    (fun q : ℕ => Cdq d q - (2 ^ d + d * 2 ^ (d - 1) * (2 ^ d - 2) / q)) =O[atTop]
      (fun q : ℕ => ((q : ℝ) ^ 2)⁻¹) := by
  obtain ⟨K, q₀, h⟩ := Cdq_rem d hd
  refine IsBigO.of_bound K (eventually_atTop.2 ⟨q₀, fun q hq => ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg (q : ℝ)), ← div_eq_mul_inv]
  exact h q hq

/-- `CMZ_rem` in `IsBigO` form: `C^{MZ}_d(q) − (2^d + d 2^d (2^d − 2)/q) = O(q^{-2})` as `q → ∞`. -/
theorem CMZ_isBigO (d : ℕ) :
    (fun q : ℕ => CMZ d q - (2 ^ d + d * 2 ^ d * (2 ^ d - 2) / q)) =O[atTop]
      (fun q : ℕ => ((q : ℝ) ^ 2)⁻¹) := by
  obtain ⟨K, q₀, h⟩ := CMZ_rem d
  refine IsBigO.of_bound K (eventually_atTop.2 ⟨q₀, fun q hq => ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg (q : ℝ)), ← div_eq_mul_inv]
  exact h q hq

end PaperIV
