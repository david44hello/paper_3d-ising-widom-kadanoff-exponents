-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The inputs, as explicit hypotheses

The Ising model on `ℤ³`, its Gibbs states, random-current representations and the critical
conformal field theory are not in Lean's library, and they are not built here. The paper's objects
enter as real functions of the inverse temperature `β`, with `β_c` the critical point:

* `A : ℕ → ℝ` is the averaged critical two-point function `j ↦ A_j`;
* `M : ℝ → ℝ` is the spontaneous magnetization `β ↦ ⟨σ_0⟩⁺_β`;
* `τ : ℝ → ℝ` is the surface tension;
* `ξ : ℝ → ℝ` is the correlation length below `β_c`;
* `ξp, χp : ℝ → ℝ` are the truncated correlation length `ξ'` and susceptibility `χ'` above `β_c`;
* `T : ℝ → ℕ → ℝ` is the axial truncated two-point function `(β, n) ↦ T_β(n e₁)` above `β_c`;
* `χT : ℝ → ℕ → ℝ` is the box sum `(β, R) ↦ χ_T(R) = ∑_{x ∈ Q_R} T_β(x)` above `β_c`;
* `C : ℝ → ℝ` is the specific heat below `β_c` and `S : ℝ → ℝ` the energy fluctuation `S⁺`
  above `β_c`; `u : ℝ → ℝ` is the energy per bond;
* `K : ℝ → ℕ → ℝ` is the shell sum `(β, n) ↦ ∑_{|b - b₀| = n} Cov_β(B_{b₀}, B_b)` of bond–bond
  covariances over the bonds whose base is at maximum-norm distance `n` from that of `b₀`, taken
  in `μ_β` below `β_c` and in `μ⁺_β` above it.

Each definition below is one input: a cited result, a standard property of the Ising model, or an
estimate that the paper proves with Ising-model arguments. Each is a hypothesis of the theorems
that use it; the deductions from them are proved.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingScalingLaws

/-! ## Cited inputs -/

/-- The dimension bounds `1/2 < Δ < 3/4` and `2Δ < E < 2.71` (that is, `1 < p < E < 2.71` and
`p < 3/2` with `p = 2Δ`) for the spin dimension `Δ` and the least positive even dimension `E` of
the critical three-dimensional Ising conformal field theory ([Goel, Theorem 1.1]). -/
def CriticalDims (Δ E : ℝ) : Prop :=
  1 / 2 < Δ ∧ Δ < 3 / 4 ∧ 2 * Δ < E ∧ E < 271 / 100

/-- The averaged critical two-point function satisfies `A_r = r ^ (-p + o(1))` with `p = 2Δ`
([Goel, (1.3)–(1.4)]). -/
def CriticalAverageDecay (A : ℕ → ℝ) (Δ : ℝ) : Prop :=
  PowerDecay A (2 * Δ)

/-- The spontaneous magnetization exponent `M(β_c + t) = t ^ (ν Δ + o(1))`
([GoelOrd, Theorem 1.1(i)]). -/
def MagnetizationExponent (M : ℝ → ℝ) (βc Δ E : ℝ) : Prop :=
  LogExp (fun t => M (βc + t)) (betaMag Δ E)

/-- Standard properties of the spontaneous magnetization: `β ↦ M(β)` is nondecreasing above
`β_c` (Griffiths' second inequality) and positive there. -/
def MagnetizationBasic (M : ℝ → ℝ) (βc : ℝ) : Prop :=
  MonotoneOn M (Set.Ioi βc) ∧ ∀ β > βc, 0 < M β

/-- The mean-field lower bound `M(β_c + t) ≥ c t ^ (1/2)` for small `t > 0`
([DCT, Theorem 2.1(1)]). -/
def MeanFieldLower (M : ℝ → ℝ) (βc : ℝ) : Prop :=
  ∃ c > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ^ (1 / 2 : ℝ) ≤ M (βc + t)

/-- The correlation length below `β_c`: `ξ(β_c - t) = t ^ (-ν + o(1))` ([Goel, Theorem 1.1]). -/
def DisorderedCorrelationLength (ξ : ℝ → ℝ) (βc E : ℝ) : Prop :=
  LogExp (fun t => ξ (βc - t)) (-nu E)

/-- The surface tension is nonnegative above `β_c` (`F_{L,K} ≥ 0` in Section 4). -/
def TensionNonneg (τ : ℝ → ℝ) (βc : ℝ) : Prop :=
  ∀ β > βc, 0 ≤ τ β

/-- `dτ/dβ ≥ 2 M(β)²` in the weak sense above `β_c` ([AizIII, Theorem 8.2, (8.8)]), in integrated
form: `τ(β₂) - τ(β₁) ≥ ∫_{β₁}^{β₂} 2 M(β)² dβ` for `β_c < β₁ ≤ β₂`. -/
def TensionDerivLower (τ M : ℝ → ℝ) (βc : ℝ) : Prop :=
  ∀ β₁ β₂, βc < β₁ → β₁ ≤ β₂ → (∫ β in β₁..β₂, 2 * M β ^ 2) ≤ τ β₂ - τ β₁

/-! ## Section 2: the specific heat -/

/-- Display (2.1): just below `β_c`, `C(β) = 3 ∑_b Cov_β(B_{b₀}, B_b)`, a sum of absolutely
summable nonnegative terms, grouped here by shells. -/
def FluctuationSumBelow (C : ℝ → ℝ) (K : ℝ → ℕ → ℝ) (βc : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (∀ n, 0 ≤ K (βc - t) n) ∧ Summable (K (βc - t)) ∧ C (βc - t) = 3 * ∑' n, K (βc - t) n

/-- The definition of `S⁺` in Section 2: above `β_c`, `S⁺(β) = 3 ∑_b Cov⁺_β(B_{b₀}, B_b)`, a sum
of nonnegative terms (Griffiths' second inequality), grouped here by shells. -/
def FluctuationSumAbove (S : ℝ → ℝ) (K : ℝ → ℕ → ℝ) (βc : ℝ) : Prop :=
  ∀ β > βc, (∀ n, 0 ≤ K β n) ∧ S β = 3 * ∑' n, K β n

/-- Every covariance of two bond variables is at most one, and the shell at distance `n` holds at
most `3 ((2n+1)³ - (2n-1)³) ≤ 100 (n + 1)²` bonds; stated near `β_c`, on both sides. -/
def ShellTrivialBound (K : ℝ → ℕ → ℝ) (βc : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n : ℕ,
    K (βc - t) n ≤ 100 * ((n : ℝ) + 1) ^ 2 ∧ K (βc + t) n ≤ 100 * ((n : ℝ) + 1) ^ 2

/-- The diagonal term `1 - u² ≥ c > 0` near `β_c` (Section 2, lower bound), on both sides. -/
def DiagonalLower (K : ℝ → ℕ → ℝ) (βc : ℝ) : Prop :=
  ∃ c > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), c ≤ K (βc - t) 0 ∧ c ≤ K (βc + t) 0

/-- The windowed energy law (Proposition 2.5, summed over a shell of `≍ n²` bonds): for each
`0 < κ < ν` and `ε > 0` there are `n₀` and `c, C > 0` such that for all small `t > 0`, on both sides
of `β_c`, `c n ^ (2 - 2E - ε) ≤ K(β, n) ≤ C n ^ (2 - 2E + ε)` for `n₀ ≤ n ≤ t ^ (-ν + κ)`. -/
def WindowShellLaw (K : ℝ → ℕ → ℝ) (βc E : ℝ) : Prop :=
  ∀ κ ∈ Set.Ioo 0 (nu E), ∀ ε > 0, ∃ n₀ : ℕ, ∃ c > 0, ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ≤ t ^ (-nu E + κ) →
      (c * (n : ℝ) ^ (2 - 2 * E - ε) ≤ K (βc - t) n ∧
        K (βc - t) n ≤ C * (n : ℝ) ^ (2 - 2 * E + ε)) ∧
      (c * (n : ℝ) ^ (2 - 2 * E - ε) ≤ K (βc + t) n ∧
        K (βc + t) n ≤ C * (n : ℝ) ^ (2 - 2 * E + ε))

/-- The shell bound (Lemma 2.4) at the window scale `r ≍ t ^ (-ν + κ)`, summed over a shell: for
each `0 < κ < ν` and `ε > 0` there is `C` such that for all small `t > 0`, on both sides of `β_c`,
`K(β, n) ≤ C n² r ^ (-2E + 2ε)` for every `n ≥ t ^ (-ν + κ)`. -/
def MiddleShellBound (K : ℝ → ℕ → ℝ) (βc E : ℝ) : Prop :=
  ∀ κ ∈ Set.Ioo 0 (nu E), ∀ ε > 0, ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ∀ n : ℕ, t ^ (-nu E + κ) ≤ (n : ℝ) →
      K (βc - t) n ≤ C * (n : ℝ) ^ 2 * t ^ ((nu E - κ) * (2 * E - 2 * ε)) ∧
      K (βc + t) n ≤ C * (n : ℝ) ^ 2 * t ^ ((nu E - κ) * (2 * E - 2 * ε))

/-- The far tail below `β_c` (display (2.2)): by the switching majorant
`Cov ≤ G G + G G` ([Goel, (1.8)]), `G(k e₁) ≤ e^{-k/ξ}` and reflection, every shell at distance
`n ≥ 2` has `K(β, n) ≤ C n² e^{-2(n-1)/ξ(β)}`, with `ξ(β) > 0`; stated just below `β_c`. -/
def SwitchingTailBelow (K : ℝ → ℕ → ℝ) (ξ : ℝ → ℝ) (βc : ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ξ (βc - t) ∧
    ∀ n : ℕ, 2 ≤ n →
      K (βc - t) n ≤ C * (n : ℝ) ^ 2 * Real.exp (-(2 * ((n : ℝ) - 1)) / ξ (βc - t))

/-- The far tail above `β_c` (Lemma 3.3, second part): the FKG–Lipschitz bound
`|Cov⁺(f, g)| ≤ ∑ c_i d_j T(i - j)` and `T(x) ≤ T(|x| e₁) ≤ e^{-|x|/ξ'}` give, for every shell at
distance `n ≥ 2`, `0 ≤ K(β, n) ≤ C n² e^{-(n-2)/ξ'(β)}` (each covariance is nonnegative by
Griffiths' second inequality), with `ξ'(β) > 0`. -/
def TruncatedTailAbove (K : ℝ → ℕ → ℝ) (ξp : ℝ → ℝ) (βc : ℝ) : Prop :=
  ∃ C > 0, ∀ β > βc, 0 < ξp β ∧
    ∀ n : ℕ, 2 ≤ n →
      0 ≤ K β n ∧ K β n ≤ C * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) - 2) / ξp β)

/-- The windowed energy law, Proposition 2.5, for single pairs of bonds: `Cov β i` is the covariance
`Cov(B_b, B_{b'})` of the pair `i = (b, b')` (in `μ_β` below `β_c`, in `μ⁺_β` above it) and `dist i`
is the maximum-norm distance `|b - b'|` of their bases. For each `0 < κ < ν` and `ε > 0` there are
`n₀`, `c, C > 0` and a window fraction `c₁ > 0` such that for all small `t > 0`, on both sides of
`β_c`, `c n ^ (-2E - ε) ≤ Cov ≤ C n ^ (-2E + 2ε)` for every pair at distance
`n₀ ≤ n ≤ c₁ ⌊t ^ (-ν + κ)⌋`. -/
def WindowPairLaw {ι : Type*} (dist : ι → ℕ) (Cov : ℝ → ι → ℝ) (βc E : ℝ) : Prop :=
  ∀ κ ∈ Set.Ioo 0 (nu E), ∀ ε > 0, ∃ n₀ : ℕ, ∃ c > 0, ∃ C > 0, ∃ c₁ > 0,
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : ι, n₀ ≤ dist i →
      (dist i : ℝ) ≤ c₁ * (windowRadius E κ t : ℝ) →
        (c * (dist i : ℝ) ^ (-2 * E - ε) ≤ Cov (βc - t) i ∧
          Cov (βc - t) i ≤ C * (dist i : ℝ) ^ (-2 * E + 2 * ε)) ∧
        (c * (dist i : ℝ) ^ (-2 * E - ε) ≤ Cov (βc + t) i ∧
          Cov (βc + t) i ≤ C * (dist i : ℝ) ^ (-2 * E + 2 * ε))

/-- The energy deficit below `β_c` is the integral of the specific heat (Section 2, proof of
Theorem 2.1(i)): `u(β_c) - u(β_c - t) = (1/3) ∫_0^t C(β_c - s) ds` for small `t > 0`. -/
def EnergyIntegralBelow (u C : ℝ → ℝ) (βc : ℝ) : Prop :=
  ∃ t₀ > 0, ∀ t ∈ Set.Ioo 0 t₀,
    IntervalIntegrable (fun s => C (βc - s)) volume 0 t ∧
      u βc - u (βc - t) = (∫ s in (0 : ℝ)..t, C (βc - s)) / 3

/-- The integration inequality (2.3): `u(β') - u(β) ≥ (1/3) ∫_β^{β'} S⁺(s) ds` for
`β_c ≤ β < β'` (a lower Lebesgue integral, as `S⁺` takes values in `[0, ∞]`). -/
def EnergyFatouAbove (u S : ℝ → ℝ) (βc : ℝ) : Prop :=
  ∀ β β', βc ≤ β → β < β' →
    (∫⁻ s in Set.Ioc β β', ENNReal.ofReal (S s)) ≤ ENNReal.ofReal (3 * (u β' - u β))

/-- The energy-excess bound of the proof of Proposition 2.7: for each `0 < κ < ν` and `ε > 0`
there is `C` such that for all small `t > 0`, with `n = ⌊t ^ (-ν + κ)⌋`,
`u(β_c + t) - u(β_c) ≤ C n ^ (-E + ε) + C t n ^ ((3 - 2E + 2ε)_+) log n`. -/
def EnergyExcessSplit (u : ℝ → ℝ) (βc E : ℝ) : Prop :=
  ∀ κ ∈ Set.Ioo 0 (nu E), ∀ ε > 0, ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    u (βc + t) - u βc ≤
      C * (windowRadius E κ t : ℝ) ^ (-E + ε) +
        C * t * (windowRadius E κ t : ℝ) ^ (max (3 - 2 * E + 2 * ε) 0) *
          Real.log (windowRadius E κ t)

/-! ## Section 3: the low-temperature correlation length -/

/-- The axial moment representation (proof of Proposition 3.2): above `β_c`, `ξ'(β) > 0`,
`T_β(0) ≤ 1` and `0 ≤ T_β(n e₁) ≤ T_β(0) e^{-n/ξ'(β)}` for every `n`. -/
def AxialMoment (T : ℝ → ℕ → ℝ) (ξp : ℝ → ℝ) (βc : ℝ) : Prop :=
  ∀ β > βc, 0 < ξp β ∧ T β 0 ≤ 1 ∧
    ∀ n : ℕ, 0 ≤ T β n ∧ T β n ≤ T β 0 * Real.exp (-(n : ℝ) / ξp β)

/-- The window lower bound of the proof of Proposition 3.2: for every small `a > 0` there is
`c > 0` with `T_{β_c + t}(r e₁) ≥ c A_r`, `r = ⌊t ^ (-ν + a)⌋`, for all small `t > 0`. -/
def WindowAxialLower (T : ℝ → ℕ → ℝ) (A : ℕ → ℝ) (βc E : ℝ) : Prop :=
  ∃ a₀ > 0, ∀ a ∈ Set.Ioo 0 a₀, ∃ c > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    c * A (windowRadius E a t) ≤ T (βc + t) (windowRadius E a t)

/-- The window susceptibility lower bound of the proof of Proposition 3.2: for every small
`a > 0` there is `c > 0` with `χ'(β_c + t) ≥ χ_T(r) ≥ c r³ A_r`, `r = ⌊t ^ (-ν + a)⌋`, for all
small `t > 0`. -/
def WindowSusceptibilityLower (χp : ℝ → ℝ) (A : ℕ → ℝ) (βc E : ℝ) : Prop :=
  ∃ a₀ > 0, ∀ a ∈ Set.Ioo 0 a₀, ∃ c > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    c * (windowRadius E a t : ℝ) ^ 3 * A (windowRadius E a t) ≤ χp (βc + t)

/-- The infrared bound of Lemma 3.1 (second inequality): `χ_T(R) ≤ C (R/r)² χ_T(r)` for
integers `R ≥ r ≥ 1`, above `β_c`. -/
def InfraredBound (χT : ℝ → ℕ → ℝ) (βc : ℝ) : Prop :=
  ∃ C > 0, ∀ β > βc, ∀ r R : ℕ, 1 ≤ r → r ≤ R →
    χT β R ≤ C * ((R : ℝ) / r) ^ 2 * χT β r

/-- The window box bound of the proof of Proposition 3.2: for every small `a > 0` there is `C`
with `χ_T(r) ≤ C r³ A_r`, `r = ⌊t ^ (-ν + a)⌋`, for all small `t > 0`. -/
def WindowBoxUpper (χT : ℝ → ℕ → ℝ) (A : ℕ → ℝ) (βc E : ℝ) : Prop :=
  ∃ a₀ > 0, ∀ a ∈ Set.Ioo 0 a₀, ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    χT (βc + t) (windowRadius E a t) ≤
      C * (windowRadius E a t : ℝ) ^ 3 * A (windowRadius E a t)

/-- The susceptibility outside a box (proof of Lemma 3.3): above `β_c`, by `T(x) ≤ T(|x| e₁)` and
the `24 n² + 2 ≤ 26 n²` sites at maximum-norm distance `n ≥ 1`,
`χ'(β) ≤ χ_T(R) + 26 ∑_{n > R} n² T_β(n e₁)` for every `R`. -/
def SusceptibilityTail (χp : ℝ → ℝ) (χT : ℝ → ℕ → ℝ) (T : ℝ → ℕ → ℝ) (βc : ℝ) : Prop :=
  ∀ β > βc, ∀ R : ℕ,
    χp β ≤ χT β R + 26 * ∑' n : ℕ, ((n + R + 1 : ℕ) : ℝ) ^ 2 * T β (n + R + 1)

/-- The conditional upper bound of Proposition 3.8, with its exponent losses taken arbitrarily
small as in the proof of Theorem 3.30: for every `b > 0` there are `a > 0` and `C` such that for
all small `t > 0` satisfying the regularity condition (3.7) `M(β_c + t - t^{1+a}) ≥ (2/3) M(β_c + t)`,
`ξ'(β_c + t) / (1 + log(2 + ξ'(β_c + t))) ≤ C t ^ (-ν - b)`. -/
def ConditionalCorrelationUpper (ξp M : ℝ → ℝ) (βc E : ℝ) : Prop :=
  ∀ b > 0, ∃ a : ℝ, 0 < a ∧ ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (2 / 3) * M (βc + t) ≤ M (βc + (t - t ^ (1 + a))) →
      ξp (βc + t) / (1 + Real.log (2 + ξp (βc + t))) ≤ C * t ^ (-nu E - b)

/-- Proposition 3.29: for every fixed `a > 0`, `M(β_c + t - t^{1+a}) / M(β_c + t) → 1` as
`t ↓ 0`. -/
def MagnetizationRegular (M : ℝ → ℝ) (βc : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (fun t => M (βc + (t - t ^ (1 + a))) / M (βc + t)) (𝓝[>] 0) (𝓝 1)

/-! ## Section 4: the surface tension -/

/-- Proposition 4.5: for every `a ∈ (0, ν/2)` there is `C` with `τ(β_c + t) ≤ C r⁻²`,
`r = ⌊t ^ (-ν + a)⌋`, for all small `t > 0`. -/
def TensionPatchUpper (τ : ℝ → ℝ) (βc E : ℝ) : Prop :=
  ∀ a ∈ Set.Ioo 0 (nu E / 2), ∃ C > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    τ (βc + t) ≤ C / (windowRadius E a t : ℝ) ^ 2

/-- The integrated column bound of the proof of Proposition 4.9: for `0 < a₀ < ν/4` and
`0 < η < 1/10` there is `c > 0` with
`τ(β_c + t) ≥ c t s M(β_c + t/2)² / (A_r r ^ (E + η))`, `r = ⌊t ^ (-ν + a₀)⌋`,
`s = ⌊r ^ (1 - 3η)⌋`, for all small `t > 0`. -/
def TensionColumnLower (τ M : ℝ → ℝ) (A : ℕ → ℝ) (βc E : ℝ) : Prop :=
  ∀ a₀ ∈ Set.Ioo 0 (nu E / 4), ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 10), ∃ c > 0,
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c * t * (⌊(windowRadius E a₀ t : ℝ) ^ (1 - 3 * η)⌋₊ : ℝ) * M (βc + t / 2) ^ 2 /
          (A (windowRadius E a₀ t) * (windowRadius E a₀ t : ℝ) ^ (E + η)) ≤ τ (βc + t)

end IsingScalingLaws
