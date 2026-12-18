-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Proofs.PowerTools

/-! # The equivalent real-power formulation of superpolynomial smallness -/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

/-- On the right of zero, positive integer powers suffice to test
decay faster than every positive real power. -/
theorem superPolySmall_iff_real {f : ℝ → ℝ} :
    SuperPolySmall f ↔ ∀ q : ℝ, 0 < q → ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ t ^ q := by
  constructor
  · intro h q hq
    have hn : 0 < ⌈q⌉₊ := Nat.ceil_pos.mpr hq
    filter_upwards [h _ hn, small_pos, small_lt_one] with t ht ht₀ ht₁
    apply ht.trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht₀ ht₁.le (Nat.le_ceil q)
  · intro h q hq
    simpa only [Real.rpow_natCast] using h q (by exact_mod_cast hq)

end IsingScalingLaws
