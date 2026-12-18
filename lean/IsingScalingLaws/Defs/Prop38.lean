-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Defs.Hypotheses

/-! # The rounded-scale input from the proof of Proposition 3.8

We retain the first strict exponent margin in the prediction argument.
The existence statement of Proposition 3.8 in isolation does not specify
the size of its losses. The other small-parameter conditions in the
prediction argument are not needed to convert the resulting bound.
-/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

/-- The bound before replacing the two integer radii and the observables
by their powers. The margin `Δ (α + 2κ (ν - α)) < b` is the one used
for the positive-field cost in the proof of Lemma 3.9. -/
def RoundedCorrelationUpper (ξp M : ℝ → ℝ) (A : ℕ → ℝ) (βc Δ E : ℝ) : Prop :=
  ∀ b > 0, ∃ a : ℝ, 0 < a ∧ ∃ α ∈ Set.Ioo 0 (nu E / 2), ∃ κ ∈ Set.Ioo (0 : ℝ) (1 / 10),
    Δ * (α + 2 * κ * (nu E - α)) < b ∧
    ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      let r := windowRadius E α t
      let l := ⌊(r : ℝ) ^ (1 - 2 * κ)⌋₊
      (2 / 3) * M (βc + t) ≤ M (βc + (t - t ^ (1 + a))) →
        ξp (βc + t) / (1 + Real.log (2 + ξp (βc + t))) ≤
          C * (r : ℝ) * t ^ (-b) * Real.sqrt (A l) / M (βc + t)

end IsingScalingLaws
