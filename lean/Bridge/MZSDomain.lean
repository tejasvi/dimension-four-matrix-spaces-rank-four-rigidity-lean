import Bridge.MZSIface

/-!
# Bridge: multivariate power series over a domain form a domain

Mathlib provides `NoZeroDivisors (MvPowerSeries σ R)` for `R` without zero divisors (via the lexicographic order of
a power series) and `Nontrivial (MvPowerSeries σ R)` for nontrivial `R`; a nontrivial ring without zero divisors
is a domain.
-/

namespace MZSBridge

/-- `MvPowerSeries (Fin d) R` is a domain when `R` is. -/
theorem domain : stmt_domain := by
  intro R _ _ d
  exact NoZeroDivisors.to_isDomain _

end MZSBridge
