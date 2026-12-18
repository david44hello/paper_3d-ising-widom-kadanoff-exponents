-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Defs.Hypotheses

/-! # Local inputs for the regularity of spontaneous magnetization

Only the axial case of polynomial-distance decay is needed in the
pinning estimate. The local heating inequality combines the bound on
the change in the central mean with the boundary contribution. The
two small losses can be chosen arbitrarily small at each fixed a.
-/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

/-- The axial restriction of the bound of Lemma 3.28. -/
def PolynomialAxial (T : ℝ → ℕ → ℝ) (βc E : ℝ) : Prop :=
  ∀ ε > 0, ∀ D > nu E + ε, ∀ q : ℝ, 0 < q → ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ∀ n : ℕ, t ^ (-nu E - ε) ≤ (n : ℝ) → (n : ℝ) ≤ t ^ (-D) →
      T (βc + t) n ≤ t ^ q

/-- The two estimates before division by magnetization in the proof of
Proposition 3.29. The boundary term uses at most 26 B² sites and the
axial comparison for the two-point function. -/
def LocalHeatingBound (M : ℝ → ℝ) (T : ℝ → ℕ → ℝ) (A : ℕ → ℝ) (βc E : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ δ > 0, ∃ α ∈ Set.Ioo 0 (min δ (nu E / 2)), ∃ ε ∈ Set.Ioo (0 : ℝ) δ,
    ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      let u := t - t ^ (1 + a)
      let B := ⌈t ^ (-nu E - a / 5)⌉₊
      let r := (windowRadius E α t : ℝ)
      M (βc + t) - M (βc + u) ≤
        26 * (B : ℝ) ^ 2 * T (βc + u) B +
        C * t ^ (1 + a) * (r ^ (3 - E + ε) * Real.sqrt (A (windowRadius E α t)) +
          (B : ℝ) ^ 3 * r ^ (-E + ε) * Real.sqrt (A (windowRadius E α t)))

end IsingScalingLaws
