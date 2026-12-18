-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingScalingLaws.Defs.Hypotheses
public import IsingScalingLaws.Defs.Prop38
public import IsingScalingLaws.Defs.LocalHeating
public import IsingScalingLaws.Proofs.Tension
public import IsingScalingLaws.Proofs.Exponents
public import IsingScalingLaws.Proofs.LowT
public import IsingScalingLaws.Proofs.PairLaw
public import IsingScalingLaws.Proofs.Prop38
public import IsingScalingLaws.Proofs.HeatingModels
public import IsingScalingLaws.Proofs.LocalHeating
public import IsingScalingLaws.Proofs.HeatBelow
public import IsingScalingLaws.Proofs.HeatAbove
public import IsingScalingLaws.Proofs.Witnesses

/-!
# The formalized results

Each theorem states one result of the paper, named by its number there. The Ising model on `ℤ³`
and the critical conformal field theory are not formalized (see `IsingScalingLaws.Defs.Hypotheses`).
The specific heat, the energy, the correlation lengths, the susceptibility, the magnetization and the
surface tension are real functions; the cited results, the standard properties of the Ising model,
and the paper's Ising-model estimates that a proof uses enter its statement as explicit hypotheses.
The paper's deductions from them, and the identities between the exponents, are proved.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace IsingScalingLaws

/-! ## Corollary 1.3 and Remark 1.4: identities and bounds for the exponents -/

/-- Corollary 1.3(a), the identities: Fisher `γ = (2 - η) ν`, Widom `γ = β_mag (δ - 1)`, and
hyperscaling `2 β_mag + γ = 3ν` and `3 (δ - 1) / (δ + 1) = 2 - η`. -/
theorem cor_1_3_a {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    gammaExp Δ E = (2 - etaExp Δ) * nu E ∧
      gammaExp Δ E = betaMag Δ E * (deltaIso Δ - 1) ∧
      2 * betaMag Δ E + gammaExp Δ E = 3 * nu E ∧
      3 * (deltaIso Δ - 1) / (deltaIso Δ + 1) = 2 - etaExp Δ :=
  cor_1_3_a_proof hdims

/-- Corollary 1.3(b): if `E ≤ 3/2` then `α = 2 - 3ν ≥ 0` and Rushbrooke
`α + 2 β_mag + γ = 2`, Griffiths `α + β_mag (1 + δ) = 2` and Josephson `3ν = 2 - α` hold; if
`E > 3/2` then `α = 0` and the three hold as the strict inequalities
`α + 2 β_mag + γ > 2`, `α + β_mag (1 + δ) > 2`, `3ν > 2 - α`. -/
theorem cor_1_3_b {Δ E : ℝ} (hdims : CriticalDims Δ E) :
    (E ≤ 3 / 2 →
      alphaExp E = 2 - 3 * nu E ∧ 0 ≤ alphaExp E ∧
        alphaExp E + 2 * betaMag Δ E + gammaExp Δ E = 2 ∧
        alphaExp E + betaMag Δ E * (1 + deltaIso Δ) = 2 ∧
        3 * nu E = 2 - alphaExp E) ∧
    (3 / 2 < E →
      alphaExp E = 0 ∧
        2 < alphaExp E + 2 * betaMag Δ E + gammaExp Δ E ∧
        2 < alphaExp E + betaMag Δ E * (1 + deltaIso Δ) ∧
        2 - alphaExp E < 3 * nu E) :=
  cor_1_3_b_proof hdims

/-- Remark 1.4 and the proof of Proposition 3.29: `ν p ≤ 1`, that is `E ≤ 3 - 2Δ`, hence `E < 2`,
from the mean-field bound `M(β_c + t) ≥ c t ^ (1/2)` and `M(β_c + t) = t ^ (ν Δ + o(1))`. -/
theorem rem_1_4_E_le_three_sub_two_delta {βc Δ E : ℝ} {M : ℝ → ℝ}
    (hdims : CriticalDims Δ E) (hM : MagnetizationExponent M βc Δ E)
    (hmf : MeanFieldLower M βc) :
    E ≤ 3 - 2 * Δ ∧ E < 2 :=
  rem_1_4_E_le_three_sub_two_delta_proof hdims hM hmf

/-! ## Section 4: the surface tension -/

/-- Proposition 4.5, exponent form: `τ(β_c + t) ≤ t ^ (2ν - o(1))`. -/
theorem prop_4_5 {βc Δ E : ℝ} {τ : ℝ → ℝ} (hdims : CriticalDims Δ E)
    (hup : TensionPatchUpper τ βc E) :
    LogUpper (fun t => τ (βc + t)) (2 * nu E) :=
  prop_4_5_proof hdims hup

/-- Proposition 4.9: for every `ε > 0`, `τ(β_c + t) ≥ t ^ (2ν + ε)` for all small `t > 0`. -/
theorem prop_4_9 {βc Δ E : ℝ} {τ M : ℝ → ℝ} {A : ℕ → ℝ} (hdims : CriticalDims Δ E)
    (hA : CriticalAverageDecay A Δ) (hM : MagnetizationExponent M βc Δ E)
    (hMb : MagnetizationBasic M βc) (hlow : TensionColumnLower τ M A βc E) :
    LogLower (fun t => τ (βc + t)) (2 * nu E) :=
  prop_4_9_proof hdims hA hM hMb hlow

/-- Theorem 4.1 (Widom's surface-tension law): `τ(β_c + t) = t ^ (2ν + o(1))`. -/
theorem thm_4_1 {βc Δ E : ℝ} {τ M : ℝ → ℝ} {A : ℕ → ℝ} (hdims : CriticalDims Δ E)
    (hA : CriticalAverageDecay A Δ) (hM : MagnetizationExponent M βc Δ E)
    (hMb : MagnetizationBasic M βc) (hup : TensionPatchUpper τ βc E)
    (hlow : TensionColumnLower τ M A βc E) :
    LogExp (fun t => τ (βc + t)) (2 * nu E) :=
  thm_4_1_proof hdims hA hM hMb hup hlow

/-- Remark 4.2: `τ(β_c + t) ≥ t ^ (1 + 2νΔ + o(1))` from `dτ/dβ ≥ 2M²`, and with Proposition 4.5
this forces `2ν ≤ 1 + 2νΔ`, that is `E ≤ 1 + 2Δ`. -/
theorem rem_4_2 {βc Δ E : ℝ} {τ M : ℝ → ℝ} (hdims : CriticalDims Δ E)
    (hM : MagnetizationExponent M βc Δ E) (hMb : MagnetizationBasic M βc)
    (hτ0 : TensionNonneg τ βc) (hderiv : TensionDerivLower τ M βc)
    (hup : TensionPatchUpper τ βc E) :
    LogLower (fun t => τ (βc + t)) (1 + 2 * betaMag Δ E) ∧ E ≤ 1 + 2 * Δ :=
  rem_4_2_proof hdims hM hMb hτ0 hderiv hup

/-! ## Section 3: the low-temperature correlation length and susceptibility -/

/-- Proposition 3.2, the lower bounds: `ξ'(β_c + t) ≥ t ^ (-ν + o(1))` and
`χ'(β_c + t) ≥ t ^ (-γ + o(1))`. -/
theorem prop_3_2 {βc Δ E : ℝ} {ξp χp : ℝ → ℝ} {T : ℝ → ℕ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ) (hax : AxialMoment T ξp βc)
    (hwin : WindowAxialLower T A βc E) (hχ : WindowSusceptibilityLower χp A βc E) :
    LogLower (fun t => ξp (βc + t)) (-nu E) ∧ LogLower (fun t => χp (βc + t)) (-gammaExp Δ E) :=
  prop_3_2_proof hdims hA hax hwin hχ

/-- Theorem 3.30, the upper bound for `ξ'`: `ξ'(β_c + t) ≤ t ^ (-ν - o(1))`, from Proposition 3.8
(the conditional bound) and Proposition 3.29 (the regularity (3.7) at every small `t`). -/
theorem thm_3_30_xi_upper {βc E : ℝ} {ξp M : ℝ → ℝ} (hMb : MagnetizationBasic M βc)
    (hcond : ConditionalCorrelationUpper ξp M βc E) (hreg : MagnetizationRegular M βc) :
    LogUpper (fun t => ξp (βc + t)) (-nu E) :=
  thm_3_30_xi_upper_proof hMb hcond hreg

/-- Lemma 3.3, the susceptibility: if `ξ'(β_c + t) ≤ t ^ (-ν - o(1))` then
`χ'(β_c + t) ≤ t ^ (-γ - o(1))`. -/
theorem lemma_3_3_chi {βc Δ E : ℝ} {ξp χp : ℝ → ℝ} {T χT : ℝ → ℕ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ) (hax : AxialMoment T ξp βc)
    (hir : InfraredBound χT βc) (hbox : WindowBoxUpper χT A βc E)
    (htail : SusceptibilityTail χp χT T βc)
    (hξ : LogUpper (fun t => ξp (βc + t)) (-nu E)) :
    LogUpper (fun t => χp (βc + t)) (-gammaExp Δ E) :=
  lemma_3_3_chi_proof hdims hA hax hir hbox htail hξ

/-- Lemma 3.3, the far bonds: if `ξ'(β_c + t) ≤ t ^ (-ν - o(1))` then for every fixed `b > 0` the
bonds at distance at least `t ^ (-ν - b)` contribute to `S⁺(β_c + t)` less than every power of `t`. -/
theorem lemma_3_3_tail {βc Δ E : ℝ} {ξp : ℝ → ℝ} {K : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hK : TruncatedTailAbove K ξp βc)
    (hξ : LogUpper (fun t => ξp (βc + t)) (-nu E)) :
    ∀ b > 0, SuperPolySmall
      (fun t => 3 * ∑' n : ℕ, if t ^ (-nu E - b) ≤ (n : ℝ) then K (βc + t) n else 0) :=
  lemma_3_3_tail_proof hdims hK hξ

/-- Theorem 1.2 (equivalently Theorem 3.30): `ξ'(β_c + t) = t ^ (-ν + o(1))` and
`χ'(β_c + t) = t ^ (-γ + o(1))`. -/
theorem thm_1_2 {βc Δ E : ℝ} {ξp χp M : ℝ → ℝ} {T χT : ℝ → ℕ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ) (hMb : MagnetizationBasic M βc)
    (hax : AxialMoment T ξp βc) (hwin : WindowAxialLower T A βc E)
    (hχ : WindowSusceptibilityLower χp A βc E) (hcond : ConditionalCorrelationUpper ξp M βc E)
    (hreg : MagnetizationRegular M βc) (hir : InfraredBound χT βc)
    (hbox : WindowBoxUpper χT A βc E) (htail : SusceptibilityTail χp χT T βc) :
    LogExp (fun t => ξp (βc + t)) (-nu E) ∧ LogExp (fun t => χp (βc + t)) (-gammaExp Δ E) :=
  thm_1_2_proof hdims hA hMb hax hwin hχ hcond hreg hir hbox htail

/-- Proposition 3.8 with the parameter margin of its proof gives the conditional upper bound in the
form that Theorem 3.30 uses: the rounded-scale bound `ξ' / L_ξ ≤ C r t ^ (-b) √A_l / m(t)` with
`Δ (α + 2κ (ν - α)) < b`, `M(β_c + t) = t ^ (ν Δ + o(1))` and `A_r = r ^ (-2Δ + o(1))` give, for
every `b > 0`, `ξ' / L_ξ ≤ C t ^ (-ν - b)` under (3.7). -/
theorem prop_3_8_bridge {βc Δ E : ℝ} {ξp M : ℝ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hM : MagnetizationExponent M βc Δ E)
    (hround : RoundedCorrelationUpper ξp M A βc Δ E) :
    ConditionalCorrelationUpper ξp M βc E :=
  prop_3_8_bridge_proof hdims hA hM hround

/-- Theorem 1.2 (equivalently Theorem 3.30), with Proposition 3.8 in its printed rounded-scale
form: `ξ'(β_c + t) = t ^ (-ν + o(1))` and `χ'(β_c + t) = t ^ (-γ + o(1))`. -/
theorem thm_1_2_rounded {βc Δ E : ℝ} {ξp χp M : ℝ → ℝ} {T χT : ℝ → ℕ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ) (hMb : MagnetizationBasic M βc)
    (hM : MagnetizationExponent M βc Δ E)
    (hax : AxialMoment T ξp βc) (hwin : WindowAxialLower T A βc E)
    (hχ : WindowSusceptibilityLower χp A βc E) (hround : RoundedCorrelationUpper ξp M A βc Δ E)
    (hreg : MagnetizationRegular M βc) (hir : InfraredBound χT βc)
    (hbox : WindowBoxUpper χT A βc E) (htail : SusceptibilityTail χp χT T βc) :
    LogExp (fun t => ξp (βc + t)) (-nu E) ∧ LogExp (fun t => χp (βc + t)) (-gammaExp Δ E) :=
  thm_1_2_rounded_proof hdims hA hMb hM hax hwin hχ hround hreg hir hbox htail

/-- Proposition 3.29 from the inputs of its proof: the on-axis case of Lemma 3.28
(`T_{β_c + t}(n e₁) ≤ t ^ q` for `t ^ (-ν - ε) ≤ n ≤ t ^ (-D)`) and the pinning and
coupling-lowering bound `M(β_c + t) - M(β_c + u) ≤ 26 B² T_{β_c + u}(B e₁) + C t ^ (1 + a) (…)`
with `u = t - t ^ (1 + a)` and `B = ⌈t ^ (-ν - a/5)⌉` give
`M(β_c + t - t ^ (1 + a)) / M(β_c + t) → 1` for every `a > 0`. -/
theorem prop_3_29_bridge {βc Δ E : ℝ} {M : ℝ → ℝ} {A : ℕ → ℝ} {T : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ)
    (hM : MagnetizationExponent M βc Δ E) (hMb : MagnetizationBasic M βc)
    (hpoly : PolynomialAxial T βc E) (hheat : LocalHeatingBound M T A βc E) :
    MagnetizationRegular M βc :=
  prop_3_29_bridge_proof hdims hA hM hMb hpoly hheat

/-- Theorem 1.2 (equivalently Theorem 3.30), with Proposition 3.8 in its printed rounded-scale
form and Proposition 3.29 replaced by the inputs of its proof. -/
theorem thm_1_2_deep {βc Δ E : ℝ} {ξp χp M : ℝ → ℝ} {T χT : ℝ → ℕ → ℝ} {A : ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hA : CriticalAverageDecay A Δ) (hMb : MagnetizationBasic M βc)
    (hM : MagnetizationExponent M βc Δ E)
    (hax : AxialMoment T ξp βc) (hwin : WindowAxialLower T A βc E)
    (hχ : WindowSusceptibilityLower χp A βc E) (hround : RoundedCorrelationUpper ξp M A βc Δ E)
    (hpoly : PolynomialAxial T βc E) (hheat : LocalHeatingBound M T A βc E)
    (hir : InfraredBound χT βc)
    (hbox : WindowBoxUpper χT A βc E) (htail : SusceptibilityTail χp χT T βc) :
    LogExp (fun t => ξp (βc + t)) (-nu E) ∧ LogExp (fun t => χp (βc + t)) (-gammaExp Δ E) :=
  thm_1_2_rounded hdims hA hMb hM hax hwin hχ hround
    (prop_3_29_bridge hdims hA hM hMb hpoly hheat) hir hbox htail

/-! ## Section 2: the specific heat -/

/-- Proposition 2.7:`u(β_c + t) - u(β_c) ≤ t ^ (1 - α - o(1))`. -/
theorem prop_2_7 {βc Δ E : ℝ} {u : ℝ → ℝ} (hdims : CriticalDims Δ E)
    (hex : EnergyExcessSplit u βc E) :
    LogUpper (fun t => u (βc + t) - u βc) (1 - alphaExp E) :=
  prop_2_7_proof hdims hex

/-- Theorem 2.1(i), the disordered side: `C(β_c - t) = t ^ (-α + o(1))` and
`u(β_c) - u(β_c - t) = t ^ (1 - α + o(1))`; if `E > 3/2`, `C(β_c - t)` stays bounded above and
below by positive constants. -/
theorem thm_2_1_i {βc Δ E : ℝ} {C u ξ : ℝ → ℝ} {K : ℝ → ℕ → ℝ} (hdims : CriticalDims Δ E)
    (hsum : FluctuationSumBelow C K βc) (htriv : ShellTrivialBound K βc) (hdiag : DiagonalLower K βc)
    (hwin : WindowShellLaw K βc E) (hmid : MiddleShellBound K βc E)
    (hfar : SwitchingTailBelow K ξ βc) (hξ : DisorderedCorrelationLength ξ βc E)
    (hint : EnergyIntegralBelow u C βc) :
    LogExp (fun t => C (βc - t)) (-alphaExp E) ∧
      LogExp (fun t => u βc - u (βc - t)) (1 - alphaExp E) ∧
      (3 / 2 < E → BoundedAboveBelow (fun t => C (βc - t))) :=
  thm_2_1_i_proof hdims hsum htriv hdiag hwin hmid hfar hξ hint

/-- Theorem 2.1(ii), the ordered side: `S⁺(β_c + t) = t ^ (-α + o(1))` and
`u(β_c + t) - u(β_c) = t ^ (1 - α + o(1))`; for each fixed `b > 0` the bonds at distance at least
`t ^ (-ν - b)` contribute to `S⁺(β_c + t)` less than every power of `t`; if `E > 3/2`, `S⁺(β_c + t)`
stays bounded above and below by positive constants. -/
theorem thm_2_1_ii {βc Δ E : ℝ} {S u ξp M : ℝ → ℝ} {K : ℝ → ℕ → ℝ}
    (hdims : CriticalDims Δ E) (hsum : FluctuationSumAbove S K βc) (htriv : ShellTrivialBound K βc)
    (hdiag : DiagonalLower K βc) (hwin : WindowShellLaw K βc E) (hmid : MiddleShellBound K βc E)
    (hfar : TruncatedTailAbove K ξp βc) (hMb : MagnetizationBasic M βc)
    (hcond : ConditionalCorrelationUpper ξp M βc E) (hreg : MagnetizationRegular M βc)
    (hfatou : EnergyFatouAbove u S βc) (hex : EnergyExcessSplit u βc E) :
    LogExp (fun t => S (βc + t)) (-alphaExp E) ∧
      LogExp (fun t => u (βc + t) - u βc) (1 - alphaExp E) ∧
      (∀ b > 0, SuperPolySmall
        (fun t => 3 * ∑' n : ℕ, if t ^ (-nu E - b) ≤ (n : ℝ) then K (βc + t) n else 0)) ∧
      (3 / 2 < E → BoundedAboveBelow (fun t => S (βc + t))) :=
  thm_2_1_ii_of hdims hsum htriv hdiag hwin hmid hfar (thm_3_30_xi_upper hMb hcond hreg) hfatou hex

/-- Theorem 2.1(iii) (equivalently Theorem 1.1(iii)), energy correlations: for fixed `κ > 0` and
`ε > 0` there is `n₀` such that for all small `t > 0`, on both sides of `β_c`, uniformly in the
pairs of bonds at distance `n`, `n ^ (-2E - ε) ≤ Cov(B_b, B_{b'}) ≤ n ^ (-2E + ε)` for
`n₀ ≤ n ≤ t ^ (-ν + κ)`. -/
theorem thm_2_1_iii {βc Δ E : ℝ} {ι : Type*} {dist : ι → ℕ} {Cov : ℝ → ι → ℝ}
    (hdims : CriticalDims Δ E) (hlaw : WindowPairLaw dist Cov βc E) :
    ∀ κ > 0, ∀ ε > 0, ∃ n₀ : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : ι, n₀ ≤ dist i →
      (dist i : ℝ) ≤ t ^ (-nu E + κ) →
        ((dist i : ℝ) ^ (-2 * E - ε) ≤ Cov (βc - t) i ∧
          Cov (βc - t) i ≤ (dist i : ℝ) ^ (-2 * E + ε)) ∧
        ((dist i : ℝ) ^ (-2 * E - ε) ≤ Cov (βc + t) i ∧
          Cov (βc + t) i ≤ (dist i : ℝ) ^ (-2 * E + ε)) :=
  thm_2_1_iii_proof hdims hlaw

/-! ## Consistency of the hypotheses (Lean-only checks)

Each bundle of hypotheses above is met by explicit functions, so no theorem above is vacuous. -/

/-- The hypotheses of Section 4 and Remark 1.4 hold together for explicit functions. -/
theorem tension_hypotheses_consistent :
    ∃ (βc Δ E : ℝ) (τ M : ℝ → ℝ) (A : ℕ → ℝ),
      CriticalDims Δ E ∧ CriticalAverageDecay A Δ ∧ MagnetizationExponent M βc Δ E ∧
        MagnetizationBasic M βc ∧ MeanFieldLower M βc ∧ TensionNonneg τ βc ∧
        TensionDerivLower τ M βc ∧ TensionPatchUpper τ βc E ∧ TensionColumnLower τ M A βc E :=
  tension_hypotheses_consistent_proof

/-- The hypotheses of Section 3 hold together for explicit functions. -/
theorem lowT_hypotheses_consistent :
    ∃ (βc Δ E : ℝ) (ξp χp M : ℝ → ℝ) (T χT : ℝ → ℕ → ℝ) (A : ℕ → ℝ),
      CriticalDims Δ E ∧ CriticalAverageDecay A Δ ∧ MagnetizationBasic M βc ∧
        MagnetizationExponent M βc Δ E ∧ AxialMoment T ξp βc ∧ WindowAxialLower T A βc E ∧
        WindowSusceptibilityLower χp A βc E ∧ ConditionalCorrelationUpper ξp M βc E ∧
        MagnetizationRegular M βc ∧ InfraredBound χT βc ∧ WindowBoxUpper χT A βc E ∧
        SusceptibilityTail χp χT T βc :=
  lowT_hypotheses_consistent_proof

/-- The hypotheses of `thm_1_2_rounded` hold together for explicit functions. -/
theorem rounded_hypotheses_consistent :
    ∃ (βc Δ E : ℝ) (ξp χp M : ℝ → ℝ) (T χT : ℝ → ℕ → ℝ) (A : ℕ → ℝ),
      CriticalDims Δ E ∧ CriticalAverageDecay A Δ ∧ MagnetizationBasic M βc ∧
        MagnetizationExponent M βc Δ E ∧ AxialMoment T ξp βc ∧ WindowAxialLower T A βc E ∧
        WindowSusceptibilityLower χp A βc E ∧ RoundedCorrelationUpper ξp M A βc Δ E ∧
        MagnetizationRegular M βc ∧ InfraredBound χT βc ∧ WindowBoxUpper χT A βc E ∧
        SusceptibilityTail χp χT T βc :=
  rounded_hypotheses_consistent_of lowT_hypotheses_consistent

/-- The hypotheses of `thm_1_2_deep` hold together for explicit functions. -/
theorem deep_hypotheses_consistent :
    ∃ (βc Δ E : ℝ) (ξp χp M : ℝ → ℝ) (T χT : ℝ → ℕ → ℝ) (A : ℕ → ℝ),
      CriticalDims Δ E ∧ CriticalAverageDecay A Δ ∧ MagnetizationBasic M βc ∧
        MagnetizationExponent M βc Δ E ∧ AxialMoment T ξp βc ∧ WindowAxialLower T A βc E ∧
        WindowSusceptibilityLower χp A βc E ∧ RoundedCorrelationUpper ξp M A βc Δ E ∧
        PolynomialAxial T βc E ∧ LocalHeatingBound M T A βc E ∧ InfraredBound χT βc ∧
        WindowBoxUpper χT A βc E ∧ SusceptibilityTail χp χT T βc :=
  heating_hypotheses_consistent_of lowT_hypotheses_consistent

/-- The hypotheses of Section 2 hold together for explicit functions, on both sides of `β_c`. -/
theorem heat_hypotheses_consistent :
    ∃ (βc Δ E : ℝ) (C S u ξ ξp M : ℝ → ℝ) (K Cov : ℝ → ℕ → ℝ),
      CriticalDims Δ E ∧ WindowPairLaw (fun n : ℕ => n) Cov βc E ∧
        FluctuationSumBelow C K βc ∧ FluctuationSumAbove S K βc ∧
        ShellTrivialBound K βc ∧ DiagonalLower K βc ∧ WindowShellLaw K βc E ∧
        MiddleShellBound K βc E ∧ SwitchingTailBelow K ξ βc ∧
        DisorderedCorrelationLength ξ βc E ∧ TruncatedTailAbove K ξp βc ∧
        MagnetizationBasic M βc ∧ ConditionalCorrelationUpper ξp M βc E ∧
        MagnetizationRegular M βc ∧ EnergyIntegralBelow u C βc ∧
        EnergyFatouAbove u S βc ∧ EnergyExcessSplit u βc E :=
  heat_hypotheses_consistent_proof

end IsingScalingLaws
