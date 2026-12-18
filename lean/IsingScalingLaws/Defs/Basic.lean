-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Real

/-!
# Logarithmic exponents and the critical exponents

All exponent assertions of the paper are logarithmic. As `t ↓ 0`, `f t = t ^ (a + o(1))` means:
for every `ε > 0` and all sufficiently small `t > 0`, `t ^ (a + ε) ≤ f t ≤ t ^ (a - ε)`. The two
halves are `LogLower f a` (`f t ≥ t ^ (a + o(1))`) and `LogUpper f a` (`f t ≤ t ^ (a - o(1))`);
`LogExp f a` is their conjunction. For a sequence, `PowerDecay A p` means `A n = n ^ (-p + o(1))`
as `n → ∞`.

The exponents are expressed through the spin dimension `Δ` and the least positive even dimension
`E` of the critical conformal field theory, as in Section 1 of the paper:
`ν = 1 / (3 - E)`, `γ = (3 - 2Δ) ν`, `β_mag = ν Δ`, `δ = (3 - Δ) / Δ`, `η = 2Δ - 1`, and
`α = (2 - 3ν)_+`.
-/

@[expose] public section

open Filter Topology

namespace IsingScalingLaws

/-- `f t ≤ t ^ (a - o(1))` as `t ↓ 0`. -/
def LogUpper (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ t ^ (a - ε)

/-- `f t ≥ t ^ (a + o(1))` as `t ↓ 0`. -/
def LogLower (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (a + ε) ≤ f t

/-- `f t = t ^ (a + o(1))` as `t ↓ 0`. -/
def LogExp (f : ℝ → ℝ) (a : ℝ) : Prop :=
  LogLower f a ∧ LogUpper f a

/-- `A n = n ^ (-p + o(1))` as `n → ∞`. -/
def PowerDecay (A : ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-p - ε) ≤ A n ∧ A n ≤ (n : ℝ) ^ (-p + ε)

/-- `f` is bounded above and below by positive constants for all small `t > 0`. -/
def BoundedAboveBelow (f : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), c ≤ f t ∧ f t ≤ C

/-- `f t` is smaller than every power of `t` for all small `t > 0`: `f t ≤ t ^ q` for every
positive integer `q` (equivalently, for every real `q > 0`, since `t ^ ⌈q⌉ ≤ t ^ q` for
`0 < t ≤ 1`). -/
def SuperPolySmall (f : ℝ → ℝ) : Prop :=
  ∀ q : ℕ, q > 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ t ^ q

/-- The correlation-length exponent `ν = 1 / (3 - E)`. -/
noncomputable def nu (E : ℝ) : ℝ := 1 / (3 - E)

/-- The susceptibility exponent `γ = (3 - 2Δ) ν`. -/
noncomputable def gammaExp (Δ E : ℝ) : ℝ := (3 - 2 * Δ) * nu E

/-- The spontaneous magnetization exponent `β_mag = ν Δ`. -/
noncomputable def betaMag (Δ E : ℝ) : ℝ := nu E * Δ

/-- The critical isotherm exponent `δ = (3 - Δ) / Δ`. -/
noncomputable def deltaIso (Δ : ℝ) : ℝ := (3 - Δ) / Δ

/-- The anomalous dimension `η = 2Δ - 1` (the critical two-point exponent is `p = d - 2 + η`). -/
def etaExp (Δ : ℝ) : ℝ := 2 * Δ - 1

/-- The specific-heat exponent `α = (2 - 3ν)_+`. -/
noncomputable def alphaExp (E : ℝ) : ℝ := max (2 - 3 * nu E) 0

/-- The radius `r = ⌊t ^ (-ν + a)⌋` of a window. -/
noncomputable def windowRadius (E a t : ℝ) : ℕ := ⌊t ^ (-nu E + a)⌋₊

end IsingScalingLaws
